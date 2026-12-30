import Lex.FiniteLots

namespace Lex.TransportMeans

open Finset Contract FiniteLots

theorem weak_of_plan {ι κ : Type*} {I : Finset ι} {J : Finset κ} {π : ι → κ → ℝ} {v x : ι → ℝ} {w y : κ → ℝ}
    (hπ : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ π i j) (hv : ∀ i ∈ I, ∑ j ∈ J, π i j = v i) (hw : ∀ j ∈ J, ∑ i ∈ I, π i j = w j)
    (hm : ∀ j ∈ J, ∑ i ∈ I, π i j * x i ≤ w j * y j) :
    ∀ φ, Chooser φ → ∑ i ∈ I, v i * φ (x i) ≤ ∑ j ∈ J, w j * φ (y j) := by
  intro φ hφ
  have e : ∑ i ∈ I, v i * φ (x i) = ∑ j ∈ J, ∑ i ∈ I, π i j * φ (x i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi => by rw [← hv i hi, Finset.sum_mul]
  rw [e]
  refine Finset.sum_le_sum fun j hj => ?_
  rcases (Finset.sum_nonneg fun i hi => hπ i hi j hj).eq_or_lt with h0 | h0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => hπ i hi j hj).1 h0.symm
    rw [← hw j hj, ← h0, zero_mul]
    exact le_of_eq (Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_mul])
  · have h := jensen_lot (S := I) (π := fun i => π i j) (fun i hi => hπ i hi j hj) h0 hφ x
    unfold lot at h
    refine h.trans ?_
    have hj' := hw j hj
    have hmj := hm j hj
    rw [← hj'] at hmj ⊢
    refine mul_le_mul_of_nonneg_left (hφ.1 ?_) h0.le
    rw [div_le_iff₀ h0]
    linarith

theorem gain_antitone {φ : ℝ → ℝ} (hφ : Chooser φ) {f : ℝ} (hf : 0 ≤ f) : Antitone fun t => φ (t + f) - φ t := by
  intro s t hst
  rcases hf.eq_or_lt with h | h
  · simp [← h]
  · have := Chooser.secant_le' hφ (x₁ := s) (y₁ := s + f) (x₂ := t) (y₂ := t + f) (by linarith) (by linarith) hst
      (by linarith)
    have e1 : s + f - s = f := by ring
    have e2 : t + f - t = f := by ring
    rw [e1, e2] at this
    exact le_of_mul_le_mul_right this h

theorem sum_antitone_nonneg {ι : Type*} (r c : ι → ℝ) (P : Finset ι) :
    (∀ z, 0 ≤ ∑ i ∈ P with r i ≤ z, c i) → ∀ g : ℝ → ℝ, Antitone g → (∀ t, 0 ≤ g t) →
      0 ≤ ∑ i ∈ P, c i * g (r i) := by
  classical
  induction P using Finset.strongInduction with
  | H P ih =>
    intro h g hg h0
    rcases P.eq_empty_or_nonempty with he | hne
    · simp [he]
    obtain ⟨m, hm, hmax⟩ := P.exists_max_image r hne
    set P' := P.filter (fun i => r i < r m) with hP'
    have hsub : P' ⊂ P := Finset.filter_ssubset.2 ⟨m, hm, lt_irrefl _⟩
    have h' : ∀ z, 0 ≤ ∑ i ∈ P' with r i ≤ z, c i := by
      have low : ∀ z, z < r m → 0 ≤ ∑ i ∈ P' with r i ≤ z, c i := fun z hz => by
        have e : P'.filter (fun i => r i ≤ z) = P.filter (fun i => r i ≤ z) := by
          rw [hP', Finset.filter_filter]
          exact Finset.filter_congr fun i _ => ⟨fun a => a.2, fun a => ⟨a.trans_lt hz, a⟩⟩
        rw [e]; exact h z
      intro z
      rcases lt_or_ge z (r m) with hz | hz
      · exact low z hz
      · rcases P'.eq_empty_or_nonempty with he | hne'
        · simp [he]
        obtain ⟨m', hm', hmax'⟩ := P'.exists_max_image r hne'
        have e : P'.filter (fun i => r i ≤ z) = P'.filter (fun i => r i ≤ r m') :=
          Finset.filter_congr fun i hi => ⟨fun _ => hmax' i hi, fun _ => ((Finset.mem_filter.1 hi).2.le).trans hz⟩
        rw [e]; exact low _ (Finset.mem_filter.1 hm').2
    have hi := ih P' hsub h' (fun t => max (g t - g (r m)) 0)
      (fun s t hst => max_le_max_right 0 (sub_le_sub_right (hg hst) _)) (fun t => le_max_right _ _)
    have hall : 0 ≤ ∑ i ∈ P, c i := by
      have := h (r m)
      rwa [Finset.filter_true_of_mem hmax] at this
    have e1 : ∑ i ∈ P', c i * max (g (r i) - g (r m)) 0 = ∑ i ∈ P, c i * (g (r i) - g (r m)) := by
      rw [hP', Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi => ?_
      split_ifs with hlt
      · rw [max_eq_left (sub_nonneg.2 (hg hlt.le))]
      · rw [le_antisymm (hmax i hi) (not_lt.1 hlt), sub_self, mul_zero]
    rw [e1] at hi
    have e2 : ∑ i ∈ P, c i * (g (r i) - g (r m)) = ∑ i ∈ P, c i * g (r i) - (∑ i ∈ P, c i) * g (r m) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e2] at hi
    linarith [mul_nonneg hall (h0 (r m))]

theorem sum_antitone_le {ι κ : Type*} {I : Finset ι} {J : Finset κ} {v p : ι → ℝ} {w q : κ → ℝ}
    (h : ∀ z, ∑ i ∈ I with p i ≤ z, v i ≤ ∑ j ∈ J with q j ≤ z, w j) {g : ℝ → ℝ} (hg : Antitone g)
    (h0 : ∀ t, 0 ≤ g t) : ∑ i ∈ I, v i * g (p i) ≤ ∑ j ∈ J, w j * g (q j) := by
  have key := sum_antitone_nonneg (Sum.elim p q) (Sum.elim (fun i => - v i) w) (I.disjSum J) (fun z => by
    have k1 : ∑ i ∈ I, (if Sum.elim p q (Sum.inl i) ≤ z then Sum.elim (fun i => - v i) w (Sum.inl i) else 0) =
        - ∑ i ∈ I with p i ≤ z, v i := by
      rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all
    have k2 : ∑ j ∈ J, (if Sum.elim p q (Sum.inr j) ≤ z then Sum.elim (fun i => - v i) w (Sum.inr j) else 0) =
        ∑ j ∈ J with q j ≤ z, w j := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp_all
    rw [Finset.sum_filter, Finset.sum_disjSum, k1, k2]
    linarith [h z]) g hg h0
  rw [Finset.sum_disjSum] at key
  simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at key
  linarith

theorem alike_weak_one {ι κ : Type*} {I : Finset ι} {J : Finset κ} {v p : ι → ℝ} {w q : κ → ℝ} {f A : ℝ}
    (hw : ∀ j ∈ J, 0 ≤ w j) (hf : 0 ≤ f) (hfA : f ≤ A)
    (h : ∀ z, ∑ i ∈ I with p i ≤ z, v i ≤ ∑ j ∈ J with q j ≤ z, w j) :
    ∀ φ, Chooser φ → ∑ i ∈ I, v i * φ (p i + f) + ∑ j ∈ J, w j * φ (q j) ≤
      ∑ i ∈ I, v i * φ (p i) + ∑ j ∈ J, w j * φ (q j + A) := by
  intro φ hφ
  have key := sum_antitone_le h (gain_antitone hφ hf) (fun t => sub_nonneg.2 (hφ.1 (by linarith)))
  simp only [mul_sub, Finset.sum_sub_distrib] at key
  have hA : ∑ j ∈ J, w j * φ (q j + f) ≤ ∑ j ∈ J, w j * φ (q j + A) :=
    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hφ.1 (by linarith)) (hw j hj)
  linarith

theorem alike_weak {ι κ : Type*} {I : Finset ι} {J : Finset κ} {v p f : ι → ℝ} {w q A : κ → ℝ} {m : ℝ}
    (hv : ∀ i ∈ I, 0 ≤ v i) (hw : ∀ j ∈ J, 0 ≤ w j) (hm : 0 ≤ m) (hf : ∀ i ∈ I, f i ≤ m) (hA : ∀ j ∈ J, m ≤ A j)
    (h : ∀ z, ∑ i ∈ I with p i ≤ z, v i ≤ ∑ j ∈ J with q j ≤ z, w j) :
    ∀ φ, Chooser φ → ∑ i ∈ I, v i * φ (p i + f i) + ∑ j ∈ J, w j * φ (q j) ≤
      ∑ i ∈ I, v i * φ (p i) + ∑ j ∈ J, w j * φ (q j + A j) := by
  intro φ hφ
  have key := alike_weak_one hw hm le_rfl h φ hφ
  have h1 : ∑ i ∈ I, v i * φ (p i + f i) ≤ ∑ i ∈ I, v i * φ (p i + m) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ.1 (by linarith [hf i hi])) (hv i hi)
  have h2 : ∑ j ∈ J, w j * φ (q j + m) ≤ ∑ j ∈ J, w j * φ (q j + A j) :=
    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hφ.1 (by linarith [hA j hj])) (hw j hj)
  linarith

theorem class_weak_one {ι κ : Type*} {I : Finset ι} {J : Finset κ} {v x : ι → ℝ} {w y : κ → ℝ} {c h ρ : ℝ}
    (hw : ∀ j ∈ J, 0 ≤ w j) (hc : 0 ≤ c) (hch : c ≤ h) (hρ : ρ * c ≤ h)
    (hs : ∀ z, ∑ i ∈ I with x i ≤ z, v i ≤ ρ * ∑ j ∈ J with y j ≤ z, w j) :
    ∀ φ, Chooser φ → ∑ i ∈ I, v i * φ (x i) + ∑ j ∈ J, w j * φ (y j - h) ≤
      ∑ i ∈ I, v i * φ (x i - c) + ∑ j ∈ J, w j * φ (y j) := by
  intro φ hφ
  have hg : Antitone fun t => φ t - φ (t - c) := fun s t hst => by
    have := gain_antitone hφ hc (sub_le_sub_right hst c)
    simpa using this
  have key := sum_antitone_le (v := v) (p := x) (w := fun j => ρ * w j) (q := y)
    (fun z => by rw [← Finset.mul_sum]; exact hs z) hg (fun t => sub_nonneg.2 (hφ.1 (by linarith)))
  have hj : ∀ t, ρ * (φ t - φ (t - c)) ≤ φ t - φ (t - h) := fun t => by
    have h0 : 0 ≤ φ t - φ (t - c) := sub_nonneg.2 (hφ.1 (by linarith))
    rcases le_total ρ 1 with h1 | h1
    · have := hφ.1 (show t - h ≤ t - c by linarith)
      nlinarith
    · rcases hc.eq_or_lt with h2 | h2
      · rw [← h2, sub_zero, sub_self, mul_zero]; exact sub_nonneg.2 (hφ.1 (by linarith))
      · have h3 := Chooser.drop_ratio hφ t hc (le_mul_of_one_le_left hc h1)
        have h4 : ρ * (φ t - φ (t - c)) ≤ φ t - φ (t - ρ * c) := le_of_mul_le_mul_left (by linarith) h2
        have := hφ.1 (show t - h ≤ t - ρ * c by linarith)
        linarith
  have h2 : ∑ j ∈ J, ρ * w j * (φ (y j) - φ (y j - c)) ≤ ∑ j ∈ J, w j * (φ (y j) - φ (y j - h)) :=
    Finset.sum_le_sum fun j hjJ => by
      have := mul_le_mul_of_nonneg_left (hj (y j)) (hw j hjJ)
      linarith
  have h3 := key.trans h2
  simp only [mul_sub, Finset.sum_sub_distrib] at h3
  linarith

theorem class_weak {ι κ : Type*} {I : Finset ι} {J : Finset κ} {v x c : ι → ℝ} {w y H : κ → ℝ} {m h ρ : ℝ}
    (hv : ∀ i ∈ I, 0 ≤ v i) (hw : ∀ j ∈ J, 0 ≤ w j) (hm : 0 ≤ m) (hc : ∀ i ∈ I, c i ≤ m) (hH : ∀ j ∈ J, h ≤ H j)
    (hmh : m ≤ h) (hρ : ρ * m ≤ h) (hs : ∀ z, ∑ i ∈ I with x i ≤ z, v i ≤ ρ * ∑ j ∈ J with y j ≤ z, w j) :
    ∀ φ, Chooser φ → ∑ i ∈ I, v i * φ (x i) + ∑ j ∈ J, w j * φ (y j - H j) ≤
      ∑ i ∈ I, v i * φ (x i - c i) + ∑ j ∈ J, w j * φ (y j) := by
  intro φ hφ
  have key := class_weak_one hw hm hmh hρ hs φ hφ
  have h1 : ∑ i ∈ I, v i * φ (x i - m) ≤ ∑ i ∈ I, v i * φ (x i - c i) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ.1 (by linarith [hc i hi])) (hv i hi)
  have h2 : ∑ j ∈ J, w j * φ (y j - H j) ≤ ∑ j ∈ J, w j * φ (y j - h) :=
    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hφ.1 (by linarith [hH j hj])) (hw j hj)
  linarith

theorem class_iff {ι : Type*} {I : Finset ι} {u x : ι → ℝ} {V S c h : ℝ} (hu : ∀ i ∈ I, 0 ≤ u i)
    (hI : ∃ i ∈ I, 0 < u i) (hV : 0 < V) (hS : 0 < S) (hc : 0 ≤ c) :
    (∀ φ, Chooser φ → ∑ i ∈ I, V * u i * φ (x i) + ∑ i ∈ I, S * u i * φ (x i - h) ≤
      ∑ i ∈ I, V * u i * φ (x i - c) + ∑ i ∈ I, S * u i * φ (x i)) ↔ c ≤ h ∧ V * c ≤ S * h := by
  classical
  constructor
  · intro H
    have hVS : V * c ≤ S * h := by
      have hid := H id chooser_id
      have hU : 0 < ∑ i ∈ I, u i := Finset.sum_pos' hu hI
      simp only [id, mul_sub, Finset.sum_sub_distrib] at hid
      have f1 : ∑ i ∈ I, S * u i * h = (S * h) * ∑ i ∈ I, u i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have f2 : ∑ i ∈ I, V * u i * c = (V * c) * ∑ i ∈ I, u i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [f1, f2] at hid
      exact le_of_mul_le_mul_right (by linarith) hU
    refine ⟨?_, hVS⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨i₀, hi₀, hmin⟩ := (I.filter (0 < u ·)).exists_min_image x (hI.imp fun i hi => Finset.mem_filter.2 hi)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi₀
    have hk := H _ (chooser_min (x i₀ - h))
    have low : ∀ i ∈ I, 0 < u i → x i₀ ≤ x i := fun i hi hp => hmin i (Finset.mem_filter.2 ⟨hi, hp⟩)
    have e1 : ∑ i ∈ I, S * u i * min (x i) (x i₀ - h) ≤ ∑ i ∈ I, S * u i * min (x i - h) (x i₀ - h) :=
      Finset.sum_le_sum fun i hi => by
        rcases (hu i hi).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · refine mul_le_mul_of_nonneg_left ?_ (mul_pos hS h0).le
          rw [min_eq_right (by linarith [low i hi h0] : x i₀ - h ≤ x i - h)]
          exact min_le_right _ _
    have e2 : ∑ i ∈ I, V * u i * min (x i - c) (x i₀ - h) < ∑ i ∈ I, V * u i * min (x i) (x i₀ - h) := by
      refine Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (min_le_min_right _ (by linarith))
        (mul_nonneg hV.le (hu i hi))) ⟨i₀, h1, mul_lt_mul_of_pos_left ?_ (mul_pos hV h2)⟩
      have h3 : 0 ≤ h := by nlinarith [mul_nonneg hV.le hc]
      rw [min_eq_left (by linarith : x i₀ - c ≤ x i₀ - h), min_eq_right (by linarith : x i₀ - h ≤ x i₀)]
      linarith
    linarith
  · rintro ⟨h1, h2⟩
    refine class_weak_one (ρ := V / S) (fun i hi => mul_nonneg hS.le (hu i hi)) hc h1 ?_ fun z => le_of_eq ?_
    · rw [div_mul_eq_mul_div, div_le_iff₀ hS]; linarith
    · rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, div_mul_cancel₀ _ hS.ne']

theorem sum_eq_of_alike {ι κ : Type*} {I : Finset ι} {J : Finset κ} {v p : ι → ℝ} {w q : κ → ℝ}
    (h : ∀ z, ∑ i ∈ I with p i ≤ z, v i = ∑ j ∈ J with q j ≤ z, w j) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    ∑ i ∈ I, v i * φ (p i) = ∑ j ∈ J, w j * φ (q j) := by
  classical
  obtain ⟨M, hM⟩ := (I.image p ∪ J.image q).bddAbove
  have hp : ∀ i ∈ I, p i ≤ M := fun i hi =>
    hM (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem p hi)))
  have hq : ∀ j ∈ J, q j ≤ M := fun j hj =>
    hM (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem q hj)))
  have hg : Antitone fun t => max (φ M - φ t) 0 := fun s t hst => max_le_max_right 0 (sub_le_sub_left (hφ hst) _)
  have k1 := sum_antitone_le (fun z => (h z).le) hg fun t => le_max_right _ _
  have k2 := sum_antitone_le (fun z => (h z).ge) hg fun t => le_max_right _ _
  have e1 : ∑ i ∈ I, v i * max (φ M - φ (p i)) 0 = (∑ i ∈ I, v i) * φ M - ∑ i ∈ I, v i * φ (p i) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [max_eq_left (sub_nonneg.2 (hφ (hp i hi)))]; ring
  have e2 : ∑ j ∈ J, w j * max (φ M - φ (q j)) 0 = (∑ j ∈ J, w j) * φ M - ∑ j ∈ J, w j * φ (q j) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj => by rw [max_eq_left (sub_nonneg.2 (hφ (hq j hj)))]; ring
  have e3 : ∑ i ∈ I, v i = ∑ j ∈ J, w j := by
    have := h M
    rwa [Finset.filter_true_of_mem hp, Finset.filter_true_of_mem hq] at this
  rw [e1, e2, e3] at k1 k2
  linarith

theorem nearer_half_weak {ι κ : Type*} {I : Finset ι} {J : Finset κ} {v a : ι → ℝ} {w b : κ → ℝ} {P s t : ℝ}
    (hw : ∀ j ∈ J, 0 ≤ w j) (h : ∀ z, ∑ i ∈ I with a i ≤ z, v i = ∑ j ∈ J with b j ≤ z, w j)
    (hst : |s - P / 2| ≤ |t - P / 2|) :
    ∀ φ, Chooser φ → ∑ i ∈ I, v i * φ (a i - (P - t)) + ∑ j ∈ J, w j * φ (b j - t) ≤
      ∑ i ∈ I, v i * φ (a i - (P - s)) + ∑ j ∈ J, w j * φ (b j - s) := by
  intro φ hφ
  have e : ∀ r, ∑ i ∈ I, v i * φ (a i - r) = ∑ j ∈ J, w j * φ (b j - r) := fun r =>
    sum_eq_of_alike h (φ := fun z => φ (z - r)) fun x y hxy => hφ.1 (by linarith)
  rw [e, e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hw j hj)
  rcases le_total 0 (t - P / 2) with h1 | h1
  · rw [abs_of_nonneg h1, abs_le] at hst
    rw [add_comm]
    exact Chooser.two_point_spread hφ (by linarith) (by linarith) (by linarith)
  · rw [abs_of_nonpos h1, abs_le] at hst
    exact Chooser.two_point_spread hφ (by linarith) (by linarith) (by linarith)

variable {ι : Type*} {P : Finset ι} {w x y r : ι → ℝ}

theorem common_charge_weak {m : ℝ} (hm : ∑ i ∈ P, w i * r i = m * ∑ i ∈ P, w i)
    (h : ∀ z, ∑ i ∈ P with z ≤ y i, w i * r i ≤ m * ∑ i ∈ P with z ≤ y i, w i) (hw : ∀ i ∈ P, 0 ≤ w i) :
    Weak P w (fun i => y i - m) (fun i => y i - r i) := by
  classical
  refine weak_iff_caps.2 fun k => ?_
  have h1 : ∑ i ∈ P, w i * min (y i - r i) k ≤
      ∑ i ∈ P, (w i * min (y i - m) k + if k + m ≤ y i then 0 else w i * (m - r i)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    split_ifs with hk
    · rw [add_zero, min_eq_right (by linarith : k ≤ y i - m)]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hw i hi)
    · rw [min_eq_left (by linarith : y i - m ≤ k), ← mul_add]
      refine mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (by linarith)) (hw i hi)
  refine h1.trans ?_
  rw [Finset.sum_add_distrib]
  have h2 : ∑ i ∈ P, (if k + m ≤ y i then 0 else w i * (m - r i)) =
      ∑ i ∈ P, w i * (m - r i) - ∑ i ∈ P with k + m ≤ y i, w i * (m - r i) := by
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have h3 : ∀ Q : Finset ι, ∑ i ∈ Q, w i * (m - r i) = m * ∑ i ∈ Q, w i - ∑ i ∈ Q, w i * r i := fun Q => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, h3, h3, hm]
  linarith [h (k + m)]

theorem common_level_weak {e : ι → ℝ} {m : ℝ} (hm : ∑ i ∈ P, w i * e i = m * ∑ i ∈ P, w i)
    (he : ∀ i ∈ P, ∀ j ∈ P, y i < y j → e i ≤ e j) (hw : ∀ i ∈ P, 0 ≤ w i) :
    Weak P w (fun i => y i + m) (fun i => y i + e i) := by
  classical
  have key := common_charge_weak (P := P) (w := w) (y := y) (r := fun i => - e i) (m := -m)
    (by simp only [mul_neg, Finset.sum_neg_distrib, neg_mul, hm]) (fun z => by
      set U := P.filter (z ≤ y ·) with hU
      set L := P.filter (¬ z ≤ y ·) with hL
      have s1 : ∀ F : ι → ℝ, ∑ i ∈ U, F i + ∑ i ∈ L, F i = ∑ i ∈ P, F i := fun F =>
        Finset.sum_filter_add_sum_filter_not P (z ≤ y ·) F
      have hcross : (∑ i ∈ L, w i * e i) * ∑ j ∈ U, w j ≤ (∑ i ∈ L, w i) * ∑ j ∈ U, w j * e j := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
        obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
        have := mul_le_mul_of_nonneg_left (he i hi1 j hj1 ((not_le.1 hi2).trans_le hj2))
          (mul_nonneg (hw i hi1) (hw j hj1))
        linarith
      have hU0 : 0 ≤ ∑ i ∈ U, w i := Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.1 hi).1
      have hL0 : 0 ≤ ∑ i ∈ L, w i := Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.1 hi).1
      have a1 := s1 w
      have a2 := s1 fun i => w i * e i
      simp only [mul_neg, Finset.sum_neg_distrib, neg_mul, neg_le_neg_iff]
      rcases (Finset.sum_nonneg hw).eq_or_lt with h0 | h0
      · have hz : ∀ i ∈ P, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).1 h0.symm
        rw [Finset.sum_eq_zero (s := U) (f := w) fun i hi => hz i (Finset.mem_filter.1 hi).1,
          Finset.sum_eq_zero (s := U) (f := fun i => w i * e i) fun i hi => by
            rw [hz i (Finset.mem_filter.1 hi).1, zero_mul]]
        simp
      · refine le_of_mul_le_mul_right ?_ h0
        have a3 : m * (∑ i ∈ U, w i) * ∑ i ∈ P, w i = (∑ i ∈ U, w i) * ∑ i ∈ P, w i * e i := by rw [hm]; ring
        rw [a3, ← a1, ← a2]
        nlinarith) hw
  simpa only [sub_neg_eq_add] using key

theorem rising_charge_weak {m : ℝ} (hm : ∑ i ∈ P, w i * r i ≤ m * ∑ i ∈ P, w i)
    (h1 : ∀ i ∈ P, ∀ j ∈ P, y i ≤ y j → r i ≤ r j) (h2 : ∀ i ∈ P, ∀ j ∈ P, y i ≤ y j → y i - r i ≤ y j - r j)
    (hw : ∀ i ∈ P, 0 ≤ w i) : Weak P w (fun i => y i - r i) (fun i => y i - m) := by
  refine (weak_and_sup_or_same hw (fun i hi j hj hlt => ?_) ?_).1
  · by_contra hn
    have hr : r j < r i := by linarith
    have hy : y j ≤ y i := le_of_not_ge fun hle => absurd (h1 i hi j hj hle) (not_le.2 hr)
    exact absurd (h2 j hj i hi hy) (not_le.2 hlt)
  · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    linarith

theorem sure_mean_sup_iff {κ : Type*} [DecidableEq κ] (c : ι → κ) (Y : κ → ℝ) (hw : ∀ i ∈ P, 0 < w i)
    (hm : ∀ k, ∑ i ∈ P with c i = k, w i * x i ≤ Y k * ∑ i ∈ P with c i = k, w i) :
    Weak P w (fun i => Y (c i)) x ∧ (Sup P w (fun i => Y (c i)) x ↔ ∃ i ∈ P, x i ≠ Y (c i)) := by
  have hcl : ∀ k, Weak (P.filter (c · = k)) w (fun i => Y (c i)) x ∧
      (Sup (P.filter (c · = k)) w (fun i => Y (c i)) x ∨ ∀ i ∈ P.filter (c · = k), 0 < w i → Y (c i) = x i) :=
    fun k => weak_and_sup_or_same (fun i hi => (hw i (Finset.mem_filter.1 hi).1).le)
      (fun i hi j hj hlt => by
        rw [(Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2] at hlt
        exact absurd hlt (lt_irrefl _))
      (by
        refine (hm k).trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]; ring)
  have split : ∀ F : ι → ℝ, ∑ k ∈ P.image c, ∑ i ∈ P with c i = k, F i = ∑ i ∈ P, F i := fun F =>
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem c hi) F
  have hW : Weak P w (fun i => Y (c i)) x := fun φ hφ => by
    rw [← split, ← split]
    exact Finset.sum_le_sum fun k _ => (hcl k).1 φ hφ
  refine ⟨hW, fun h => ?_, fun ⟨i, hi, hne⟩ => ?_⟩
  · by_contra hn
    push Not at hn
    exact not_sup_of_same (fun i hi _ => (hn i hi).symm) h
  · have hik : i ∈ P.filter (c · = c i) := Finset.mem_filter.2 ⟨hi, rfl⟩
    obtain ⟨φ, hφ, hlt⟩ := ((hcl (c i)).2.resolve_right fun hs => hne (hs i hik (hw i hi)).symm).2
    refine ⟨hW, φ, hφ, ?_⟩
    rw [← split, ← split]
    exact Finset.sum_lt_sum (fun k _ => (hcl k).1 φ hφ) ⟨c i, Finset.mem_image_of_mem c hi, hlt⟩

theorem proportional_control_weak {p p' H c t y : ℝ} (h0 : 0 ≤ p') (hpp : p' ≤ p) (hp1 : p ≤ 1) (hH : 0 ≤ H)
    (ht : t ≤ 1) (hc : (1 - p') * c = t * ((p - p') * H)) :
    (∀ φ, Chooser φ → p * φ (y - H) + (1 - p) * φ y ≤ p' * φ (y - H) + (1 - p') * φ (y - c)) ∧
      (p' < 1 → c ≤ H) := by
  have hs : t * ((p - p') * H) ≤ (p - p') * H :=
    mul_le_of_le_one_left (mul_nonneg (sub_nonneg.2 hpp) hH) ht
  constructor
  · intro φ hφ
    have := weak_of_plan (I := (univ : Finset (Fin 2))) (J := (univ : Finset (Fin 2)))
      (π := ![![p', p - p'], ![0, 1 - p]]) (v := ![p, 1 - p]) (x := ![y - H, y]) (w := ![p', 1 - p'])
      (y := ![y - H, y - c])
      (by simp only [Fin.forall_fin_two, Finset.mem_univ, forall_const]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨⟨h0, sub_nonneg.2 hpp⟩, le_rfl, sub_nonneg.2 hp1⟩)
      (by simp only [Fin.forall_fin_two, Finset.mem_univ, forall_const, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          constructor <;> ring)
      (by simp only [Fin.forall_fin_two, Finset.mem_univ, forall_const, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          constructor <;> ring)
      (by simp only [Fin.forall_fin_two, Finset.mem_univ, forall_const, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          constructor <;> nlinarith) φ hφ
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using this
  · intro hlt
    refine le_of_mul_le_mul_left ?_ (sub_pos.2 hlt)
    nlinarith [mul_nonneg (sub_nonneg.2 hp1) hH]

section InContract

variable {W : World} {C : Contract W}

theorem onLots_of_group {l l' : C.Law} {G : Finset W.Being}
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) :
    OnLots C (C.welfare l) (C.welfare l') (C.states ×ˢ G) (fun q => C.prob q.1 * C.chance q.2)
      (fun q => C.welfare l q.1 q.2) (fun q => C.welfare l' q.1 q.2) := by
  refine ⟨fun _ => 1, fun T φ => valueP C T φ (C.welfare l) -
    ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * φ (C.welfare l q.1 q.2),
    Filter.eventually_atTop.2 ⟨G.sup W.gen, fun T hT => ⟨one_pos, fun φ => ⟨by ring, ?_⟩⟩⟩⟩
  have h := value_sub_eq_delta G hout φ fun _ hb => (Finset.le_sup hb).trans hT
  have e : delta C G φ l l' = ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * φ (C.welfare l q.1 q.2) -
      ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * φ (C.welfare l' q.1 q.2) := by
    unfold delta
    rw [← Finset.sum_sub_distrib, Finset.sum_product]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e] at h
  change valueP C T φ (C.welfare l) - valueP C T φ (C.welfare l') = _ at h
  linarith

theorem sure_law_superior_iff {l l' : C.Law} {G : Finset W.Being} {Y : W.Being → ℝ}
    (hl : ∀ s, ∀ b ∈ G, C.welfare l s b = Y b) (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b)
    (hm : ∀ b ∈ G, C.expWelfare l' b ≤ Y b * Contract.mass C) :
    C.Prefers l l' ∧ (C.Superior l l' ↔ ∃ s, ∃ b ∈ G, C.welfare l' s b ≠ Y b) := by
  classical
  have hO : OnLots C (C.welfare l) (C.welfare l') (C.states ×ˢ G) (fun q => C.prob q.1 * C.chance q.2)
      (fun q => Y q.2) (fun q => C.welfare l' q.1 q.2) := by
    obtain ⟨k, r, h⟩ := onLots_of_group hout
    refine ⟨k, r, h.mono fun T hT => ⟨hT.1, fun φ => ⟨(hT.2 φ).1.trans ?_, (hT.2 φ).2⟩⟩⟩
    congr 2
    exact Finset.sum_congr rfl fun q hq => by dsimp only; rw [hl q.1 q.2 (Finset.mem_product.1 hq).2]
  have key := sure_mean_sup_iff (P := C.states ×ˢ G) (w := fun q => C.prob q.1 * C.chance q.2)
    (x := fun q => C.welfare l' q.1 q.2) (fun q => q.2) Y (fun q _ => C.weight_pos q.1 q.2) (fun b => by
      by_cases hb : b ∈ G
      · have e : ∀ F : C.State × W.Being → ℝ, ∑ q ∈ C.states ×ˢ G with q.2 = b, F q = ∑ s ∈ C.states, F (s, b) :=
          fun F => by
            rw [Finset.sum_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_ite_eq' G b fun c => F (s, c), ite_eq_left hb]
        rw [e, e]
        have h1 := mul_le_mul_of_nonneg_left (hm b hb) (C.chance_pos b).le
        unfold expWelfare Contract.mass at h1
        rw [Finset.mul_sum] at h1
        change ∑ s ∈ C.states, C.prob s * C.chance b * C.welfare l' s b ≤
          Y b * ∑ s ∈ C.states, C.prob s * C.chance b
        rw [← Finset.sum_mul]
        calc ∑ s ∈ C.states, C.prob s * C.chance b * C.welfare l' s b
            = ∑ s ∈ C.states, C.chance b * (C.prob s * C.welfare l' s b) :=
              Finset.sum_congr rfl fun s _ => by ring
          _ ≤ _ := h1
          _ = _ := by ring
      · have e : (C.states ×ˢ G).filter (fun q => q.2 = b) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun q hq h => hb (h ▸ (Finset.mem_product.1 hq).2)
        rw [e]; simp)
  refine ⟨(prefersP_iff hO).2 key.1, (FiniteLots.superior_iff hO).trans (key.2.trans ⟨?_, ?_⟩)⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨q.1, q.2, (Finset.mem_product.1 hq).2, h⟩
  · rintro ⟨s, b, hb, h⟩
    exact ⟨(s, b), Finset.mem_product.2 ⟨C.mem_states s, hb⟩, h⟩

end InContract

end Lex.TransportMeans
