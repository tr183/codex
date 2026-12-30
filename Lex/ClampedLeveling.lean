import Lex.ExchangeMoves

namespace Lex.ClampedLeveling

open Finset Contract FiniteLots

variable {ι : Type*} {P : Finset ι} {w x lo hi : ι → ℝ} {L S : ℝ}

def clamp (L lo hi : ℝ) : ℝ := max lo (min hi L)

theorem min_le_min_clamp {L k a l h : ℝ} (hh : a ≤ h) (hk : k ≤ L) : min a k ≤ min (clamp L l h) k := by
  unfold clamp
  refine le_min ((le_min ((min_le_left _ _).trans hh) ((min_le_right _ _).trans hk)).trans (le_max_right _ _))
    (min_le_right _ _)

theorem clamp_weak (hw : ∀ i ∈ P, 0 ≤ w i) (hlo : ∀ i ∈ P, lo i ≤ x i) (hhi : ∀ i ∈ P, x i ≤ hi i)
    (hm : ∑ i ∈ P, w i * x i ≤ ∑ i ∈ P, w i * clamp L (lo i) (hi i)) :
    Weak P w (fun i => clamp L (lo i) (hi i)) x := by
  refine weak_iff_caps.2 fun k => ?_
  rcases le_total k L with hk | hk
  · exact Finset.sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left (min_le_min_clamp (hhi i hi') hk) (hw i hi')
  ·
    have key : ∑ i ∈ P, w i * (clamp L (lo i) (hi i) - min (clamp L (lo i) (hi i)) k) ≤
        ∑ i ∈ P, w i * (x i - min (x i) k) := by
      refine Finset.sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left ?_ (hw i hi')
      rcases le_total (clamp L (lo i) (hi i)) k with h | h
      · rw [min_eq_left h, sub_self]; exact sub_nonneg.2 (min_le_left _ _)
      · have e : clamp L (lo i) (hi i) ≤ max (lo i) k :=
          max_le_max le_rfl ((min_le_right _ _).trans hk)
        rcases le_total (lo i) k with h1 | h1
        · rw [max_eq_right h1] at e
          rw [min_eq_right h]
          linarith [min_le_left (x i) k]
        · rw [max_eq_left h1] at e
          rw [min_eq_right h, min_eq_right (h1.trans (hlo i hi'))]
          linarith [hlo i hi']
    simp only [mul_sub, Finset.sum_sub_distrib] at key
    show ∑ i ∈ P, w i * min (x i) k ≤ ∑ i ∈ P, w i * min (clamp L (lo i) (hi i)) k
    linarith

theorem clamp_sup (hw : ∀ i ∈ P, 0 ≤ w i) (hlo : ∀ i ∈ P, lo i ≤ x i) (hhi : ∀ i ∈ P, x i ≤ hi i)
    (hm : ∑ i ∈ P, w i * x i ≤ ∑ i ∈ P, w i * clamp L (lo i) (hi i))
    (hne : ∃ i ∈ P, 0 < w i ∧ x i ≠ clamp L (lo i) (hi i)) : Sup P w (fun i => clamp L (lo i) (hi i)) x := by
  obtain ⟨j, hj, hwj, hjne⟩ := hne

  obtain ⟨i, hi', hwi, hlt⟩ : ∃ i ∈ P, 0 < w i ∧ x i < clamp L (lo i) (hi i) := by
    by_contra hno
    push Not at hno
    refine absurd hm (not_le.2 (Finset.sum_lt_sum (fun i hi' => ?_)
      ⟨j, hj, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hno j hj hwj) (Ne.symm hjne)) hwj⟩))
    rcases (hw i hi').eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hno i hi' h) h.le
  refine ⟨clamp_weak hw hlo hhi hm, fun z => min z L, chooser_min L, Finset.sum_lt_sum (fun a ha =>
    mul_le_mul_of_nonneg_left (min_le_min_clamp (hhi a ha) le_rfl) (hw a ha)) ⟨i, hi', mul_lt_mul_of_pos_left ?_ hwi⟩⟩
  have hc : clamp L (lo i) (hi i) ≤ L := by
    unfold clamp at hlt ⊢
    rcases lt_max_iff.1 hlt with h | h
    · exact absurd h (not_lt.2 (hlo i hi'))
    · rw [max_eq_right ((hlo i hi').trans h.le)]; exact min_le_right _ _
  show min (x i) L < min (clamp L (lo i) (hi i)) L
  rw [min_eq_left hc]; exact (min_le_left _ _).trans_lt hlt

theorem clamp_lowest (hw : ∀ i ∈ P, 0 < w i) (hlo : ∀ i ∈ P, lo i ≤ x i) (hhi : ∀ i ∈ P, x i ≤ hi i)
    (hm : ∑ i ∈ P, w i * x i ≤ ∑ i ∈ P, w i * clamp L (lo i) (hi i)) {i : ι} (hi' : i ∈ P) :
    ∃ j ∈ P, x j ≤ clamp L (lo i) (hi i) := by
  by_contra hno
  push Not at hno
  obtain ⟨l, hl1, hl2⟩ := P.exists_min_image x ⟨i, hi'⟩
  have h := weak_iff_caps.1 (clamp_weak (fun a ha => (hw a ha).le) hlo hhi hm) (x l)
  refine absurd h (not_le.2 (Finset.sum_lt_sum (fun a ha => mul_le_mul_of_nonneg_left ?_ (hw a ha).le)
    ⟨i, hi', mul_lt_mul_of_pos_left ?_ (hw i hi')⟩))
  · rw [min_eq_right (hl2 a ha)]; exact min_le_right _ _
  · show min (clamp L (lo i) (hi i)) (x l) < min (x i) (x l)
    rw [min_eq_right (hl2 i hi')]; exact (min_le_left _ _).trans_lt (hno l hl1)

theorem raise_lowest_sup {a : ι → ℝ} (hw : ∀ i ∈ P, 0 ≤ w i) (ha : ∀ i ∈ P, a i ≤ x i)
    (hm : ∑ i ∈ P, w i * x i ≤ ∑ i ∈ P, w i * max (a i) L) (hne : ∃ i ∈ P, 0 < w i ∧ x i ≠ max (a i) L) :
    Sup P w (fun i => max (a i) L) x := by
  have e : ∀ i, clamp L (a i) (max (x i) L) = max (a i) L := fun i => by
    unfold clamp; rw [min_eq_right (le_max_right _ _)]
  have h := clamp_sup (lo := a) (hi := fun i => max (x i) L) (L := L) hw ha (fun i _ => le_max_left _ _)
    (by simpa only [e] using hm) (by simpa only [e] using hne)
  simpa only [e] using h

theorem lower_highest_sup {a : ι → ℝ} (hw : ∀ i ∈ P, 0 ≤ w i) (ha : ∀ i ∈ P, x i ≤ a i)
    (hm : ∑ i ∈ P, w i * x i ≤ ∑ i ∈ P, w i * min (a i) L) (hne : ∃ i ∈ P, 0 < w i ∧ x i ≠ min (a i) L) :
    Sup P w (fun i => min (a i) L) x := by
  have e : ∀ i ∈ P, clamp L (min (x i) L) (a i) = min (a i) L := fun i hi' => by
    unfold clamp; exact max_eq_right (min_le_min_right L (ha i hi'))
  have e1 : ∑ i ∈ P, w i * clamp L (min (x i) L) (a i) = ∑ i ∈ P, w i * min (a i) L :=
    Finset.sum_congr rfl fun i hi' => by rw [e i hi']
  obtain ⟨j, hj, hwj, hjne⟩ := hne
  have h := clamp_sup (lo := fun i => min (x i) L) (hi := a) (L := L) hw (fun i _ => min_le_left _ _) ha
    (by rw [e1]; exact hm) ⟨j, hj, hwj, by rw [e j hj]; exact hjne⟩
  refine ⟨fun φ hφ => (h.1 φ hφ).trans_eq (Finset.sum_congr rfl fun i hi' => by simp only [e i hi']), ?_⟩
  obtain ⟨φ, hφ, hlt⟩ := h.2
  exact ⟨φ, hφ, hlt.trans_eq (Finset.sum_congr rfl fun i hi' => by simp only [e i hi'])⟩

theorem exists_level (hw : ∀ i ∈ P, 0 ≤ w i) (hlh : ∀ i ∈ P, lo i ≤ hi i) (h0 : ∑ i ∈ P, w i * lo i ≤ S)
    (h1 : S ≤ ∑ i ∈ P, w i * hi i) : ∃ L, ∑ i ∈ P, w i * clamp L (lo i) (hi i) = S := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp only [Finset.sum_empty] at h0 h1 ⊢; exact ⟨0, le_antisymm h0 h1⟩
  obtain ⟨a, ha1, ha2⟩ := P.exists_min_image lo hP
  obtain ⟨b, hb1, hb2⟩ := P.exists_max_image hi hP
  have hab : lo a ≤ hi b := (hlh a ha1).trans (hb2 a ha1)
  have hc : Continuous fun L => ∑ i ∈ P, w i * clamp L (lo i) (hi i) :=
    by unfold clamp; fun_prop
  have hl : ∑ i ∈ P, w i * clamp (lo a) (lo i) (hi i) = ∑ i ∈ P, w i * lo i :=
    Finset.sum_congr rfl fun i hi' => by
      unfold clamp; rw [max_eq_left ((min_le_right _ _).trans (ha2 i hi'))]
  have hh : ∑ i ∈ P, w i * clamp (hi b) (lo i) (hi i) = ∑ i ∈ P, w i * hi i :=
    Finset.sum_congr rfl fun i hi' => by
      unfold clamp; rw [min_eq_left (hb2 i hi'), max_eq_right (hlh i hi')]
  obtain ⟨L, -, hL⟩ := intermediate_value_Icc hab hc.continuousOn (⟨hl.trans_le h0, h1.trans_eq hh.symm⟩ : S ∈ Set.Icc _ _)
  exact ⟨L, hL⟩

def Within (P : Finset ι) (lo hi : ι → ℝ) (S : ℝ) (x : ι → ℝ) : Prop :=
  (∀ i ∈ P, lo i ≤ x i ∧ x i ≤ hi i) ∧ ∑ i ∈ P, x i = S

theorem undominated_iff_level {c : ℝ} (hc : 0 < c) (hlh : ∀ i ∈ P, lo i ≤ hi i)
    (hS : ∑ i ∈ P, clamp L (lo i) (hi i) = S) (hx : Within P lo hi S x) :
    (¬ ∃ y, Within P lo hi S y ∧ Sup P (fun _ => c) y x) ↔ ∀ i ∈ P, x i = clamp L (lo i) (hi i) := by
  have hin : ∀ y, Within P lo hi S y → ∑ i ∈ P, c * y i ≤ ∑ i ∈ P, c * clamp L (lo i) (hi i) := fun y hy => by
    rw [← Finset.mul_sum, ← Finset.mul_sum, hy.2, hS]
  constructor
  · intro hno
    by_contra hne
    push Not at hne
    obtain ⟨i, hi', hi2⟩ := hne
    refine hno ⟨fun i => clamp L (lo i) (hi i), ⟨fun a ha => ⟨le_max_left _ _, ?_⟩, hS⟩, clamp_sup (fun _ _ => hc.le)
      (fun a ha => (hx.1 a ha).1) (fun a ha => (hx.1 a ha).2) (hin x hx) ⟨i, hi', hc, hi2⟩⟩
    exact max_le (hlh a ha) (min_le_left _ _)
  · rintro h ⟨y, hy, hyx⟩
    obtain ⟨φ, hφ, hlt⟩ := hyx.2
    refine absurd (clamp_weak (fun _ _ => hc.le) (fun a ha => (hy.1 a ha).1) (fun a ha => (hy.1 a ha).2) (hin y hy) φ hφ)
      (not_le.2 (lt_of_eq_of_lt (Finset.sum_congr rfl fun i hi' => ?_) hlt))
    rw [h i hi']

noncomputable def slope (hP : P.Nonempty) (w x y : ι → ℝ) (t : ℝ) : ℝ := by
  classical exact P.sup' hP fun i => if y i < x i ∧ t < x i then (w i)⁻¹ else 0

theorem slope_antitone (hP : P.Nonempty) (hw : ∀ i ∈ P, 0 < w i) (y : ι → ℝ) : Antitone (slope hP w x y) := by
  classical
  intro s t hst
  unfold slope
  refine Finset.sup'_mono_fun fun i hi' => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, hst.trans_lt h1.2⟩ h2
  · exact (inv_pos.2 (hw i hi')).le
  · exact le_rfl

theorem slope_nonneg (hP : P.Nonempty) (hw : ∀ i ∈ P, 0 < w i) (y : ι → ℝ) (t : ℝ) : 0 ≤ slope hP w x y t := by
  classical
  unfold slope
  obtain ⟨i, hi'⟩ := hP
  refine le_trans ?_ (Finset.le_sup' _ hi')
  split_ifs
  · exact (inv_pos.2 (hw i hi')).le
  · exact le_rfl

theorem chooser_integral {g : ℝ → ℝ} (hg : Antitone g) (h0 : ∀ t, 0 ≤ g t) : Chooser fun z => ∫ t in (0 : ℝ)..z, g t := by
  have hi : ∀ a b, IntervalIntegrable g MeasureTheory.volume a b := fun a b => hg.intervalIntegrable
  have hd : ∀ a b, (∫ t in (0 : ℝ)..b, g t) - ∫ t in (0 : ℝ)..a, g t = ∫ t in a..b, g t := fun a b =>
    intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)
  constructor
  · intro a b hab
    have := hd a b
    have h2 : 0 ≤ ∫ t in a..b, g t := intervalIntegral.integral_nonneg hab fun t _ => h0 t
    simp only; linarith
  · refine concaveOn_of_slope_anti_adjacent convex_univ fun {a b c} _ _ hab hbc => ?_
    simp only [hd]
    have h1 : g b * (b - a) ≤ ∫ t in a..b, g t := by
      have := intervalIntegral.integral_mono_on hab.le (intervalIntegrable_const (c := g b)) (hi a b) fun t ht => hg ht.2
      simpa [mul_comm] using this
    have h2 : ∫ t in b..c, g t ≤ g b * (c - b) := by
      have := intervalIntegral.integral_mono_on hbc.le (hi b c) (intervalIntegrable_const (c := g b)) fun t ht => hg ht.1
      simpa [mul_comm] using this
    exact (div_le_of_le_mul₀ (sub_pos.2 hbc).le (h0 b) h2).trans ((le_div_iff₀ (sub_pos.2 hab)).2 h1)

theorem division_kept (hw : ∀ i ∈ P, 0 < w i) (hx : Within P lo hi S x)
    (hno : ¬ ∃ i ∈ P, ∃ j ∈ P, lo i < x i ∧ x j < hi j ∧ w i ≤ w j ∧ x j < x i) {y : ι → ℝ} (hy : Within P lo hi S y)
    (hne : ∃ i ∈ P, y i ≠ x i) : ¬ Weak P w y x := by
  classical
  intro hweak
  have hP : P.Nonempty := let ⟨i, hi', _⟩ := hne; ⟨i, hi'⟩
  set g := slope hP w x y with hgdef
  have hg : Antitone g := slope_antitone hP hw y
  have hg0 : ∀ t, 0 ≤ g t := slope_nonneg hP hw y
  have hI : ∀ a b, IntervalIntegrable g MeasureTheory.volume a b := fun a b => hg.intervalIntegrable
  have hd : ∀ a b, (∫ t in (0 : ℝ)..b, g t) - ∫ t in (0 : ℝ)..a, g t = ∫ t in a..b, g t := fun a b =>
    intervalIntegral.integral_interval_sub_left (hI 0 b) (hI 0 a)
  have hup : ∀ i ∈ P, x i < y i → ∫ t in x i..y i, g t < (w i)⁻¹ * (y i - x i) := by
    intro i hi' h
    have h1 : g (x i) < (w i)⁻¹ := by
      refine (Finset.sup'_lt_iff hP).2 fun a ha => ?_
      split_ifs with h2
      · have h3 : w i < w a := by
          by_contra h3
          exact hno ⟨a, ha, i, hi', (hy.1 a ha).1.trans_lt h2.1, h.trans_le (hy.1 i hi').2, not_lt.1 h3, h2.2⟩
        exact (inv_lt_inv₀ (hw a ha) (hw i hi')).2 h3
      · exact inv_pos.2 (hw i hi')
    have h2 := intervalIntegral.integral_mono_on h.le (hI (x i) (y i)) (intervalIntegrable_const (c := g (x i)))
      fun t ht => hg ht.1
    have h3 : ∫ t in x i..y i, g t ≤ g (x i) * (y i - x i) := by simpa [mul_comm] using h2
    exact h3.trans_lt (mul_lt_mul_of_pos_right h1 (sub_pos.2 h))
  have hle : ∀ i ∈ P, w i * ((∫ t in (0 : ℝ)..y i, g t) - ∫ t in (0 : ℝ)..x i, g t) ≤ y i - x i := by
    intro i hi'
    rcases lt_trichotomy (y i) (x i) with h | h | h
    ·
      have h1 : (w i)⁻¹ * (x i - y i) ≤ ∫ t in y i..x i, g t := by
        have := intervalIntegral.integral_mono_on_of_le_Ioo h.le (intervalIntegrable_const (c := (w i)⁻¹)) (hI (y i) (x i))
          fun t ht => by
            refine le_trans ?_ (Finset.le_sup' (fun i => if y i < x i ∧ t < x i then (w i)⁻¹ else 0) hi')
            rw [ite_eq_left ⟨h, ht.2⟩]
        simpa [mul_comm] using this
      have h2 := mul_le_mul_of_nonneg_left h1 (hw i hi').le
      rw [← mul_assoc, mul_inv_cancel₀ (hw i hi').ne', one_mul] at h2
      rw [← neg_sub, hd (y i) (x i)]
      linarith
    · rw [h]; simp
    ·
      have h1 := mul_le_mul_of_nonneg_left (hup i hi' h).le (hw i hi').le
      rwa [← mul_assoc, mul_inv_cancel₀ (hw i hi').ne', one_mul, ← hd] at h1

  have hsum : ∑ i ∈ P, (y i - x i) = 0 := by rw [Finset.sum_sub_distrib, hy.2, hx.2, sub_self]
  obtain ⟨j, hj, hjlt⟩ : ∃ j ∈ P, x j < y j := by
    by_contra hall
    push Not at hall
    obtain ⟨i, hi', hi2⟩ := hne
    exact hi2 (sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonpos fun a ha => sub_nonpos.2 (hall a ha)).1 hsum i hi'))
  have hlt : ∑ i ∈ P, w i * ((∫ t in (0 : ℝ)..y i, g t) - ∫ t in (0 : ℝ)..x i, g t) < ∑ i ∈ P, (y i - x i) := by
    refine Finset.sum_lt_sum hle ⟨j, hj, ?_⟩
    have h1 := mul_lt_mul_of_pos_left (hup j hj hjlt) (hw j hj)
    rwa [← mul_assoc, mul_inv_cancel₀ (hw j hj).ne', one_mul, ← hd] at h1
  have h := hweak _ (chooser_integral hg hg0)
  simp only [mul_sub, Finset.sum_sub_distrib] at hlt hsum
  linarith

theorem division_undominated_iff (hw : ∀ i ∈ P, 0 < w i) (hx : Within P lo hi S x) :
    (¬ ∃ y, Within P lo hi S y ∧ Sup P w y x) ↔
      ¬ ∃ i ∈ P, ∃ j ∈ P, lo i < x i ∧ x j < hi j ∧ w i ≤ w j ∧ x j < x i := by
  classical
  constructor
  · rintro hno ⟨i, hi', j, hj, h1, h2, h3, h4⟩

    obtain ⟨e, he, he1, he2, he3⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ x i - lo i ∧ e ≤ hi j - x j ∧ 2 * e ≤ x i - x j :=
      ⟨min (min (x i - lo i) (hi j - x j)) ((x i - x j) / 2),
        lt_min (lt_min (sub_pos.2 h1) (sub_pos.2 h2)) (half_pos (sub_pos.2 h4)),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), by
          linarith [min_le_right (min (x i - lo i) (hi j - x j)) ((x i - x j) / 2)]⟩
    have hij : i ≠ j := fun e => by rw [e] at h4; exact lt_irrefl _ h4
    set y : ι → ℝ := fun a => x a + (if a = j then e else 0) - if a = i then e else 0 with hy
    have yi : y i = x i - e := by simp only [hy, ite_eq_right hij, ite_true, add_zero]
    have yj : y j = x j + e := by simp only [hy, ite_eq_right hij.symm, ite_true, sub_zero]
    have yo : ∀ a, a ≠ i → a ≠ j → y a = x a := fun a ha hb => by
      simp only [hy, ite_eq_right ha, ite_eq_right hb, add_zero, sub_zero]
    have hs : ∀ v : ι → ℝ, ∑ a ∈ P, v a * y a = ∑ a ∈ P, v a * x a + v j * e - v i * e := fun v => by
      simp only [hy, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', ite_eq_left hj, ite_eq_left hi']
    refine hno ⟨y, ⟨fun a ha => ?_, ?_⟩, ExchangeMoves.exchange_sup (fun a ha => (hw a ha).le) ?_ ?_
      (Or.inr ⟨j, hj, hw j hj, by rw [yj]; linarith, fun a _ hlt => ?_⟩)⟩
    · by_cases ha1 : a = i
      · rw [ha1, yi]; exact ⟨by linarith, by linarith [(hx.1 i hi').2]⟩
      by_cases ha2 : a = j
      · rw [ha2, yj]; exact ⟨by linarith [(hx.1 j hj).1], by linarith⟩
      rw [yo a ha1 ha2]; exact hx.1 a ha
    · have := hs fun _ => 1
      simp only [one_mul] at this
      rw [this, hx.2]; ring
    · intro a _ b _ hg hl
      have ha2 : a = j := by
        by_contra ha2
        by_cases ha1 : a = i
        · rw [ha1, yi] at hg; linarith
        · rw [yo a ha1 ha2] at hg; exact lt_irrefl _ hg
      have hb1 : b = i := by
        by_contra hb1
        by_cases hb2 : b = j
        · rw [hb2, yj] at hl; linarith
        · rw [yo b hb1 hb2] at hl; exact lt_irrefl _ hl
      rw [ha2, hb1, yi, yj]
      exact ⟨by linarith, by linarith⟩
    · rw [hs w]
      nlinarith [mul_le_mul_of_nonneg_right h3 he.le]
    · have hb1 : a = i := by
        by_contra hb1
        by_cases hb2 : a = j
        · rw [hb2, yj] at hlt; linarith
        · rw [yo a hb1 hb2] at hlt; exact lt_irrefl _ hlt
      rw [hb1, yi]; linarith
  · rintro hno ⟨y, hy, hsup⟩
    refine division_kept hw hx hno hy ?_ hsup.1
    by_contra hall
    push Not at hall
    exact not_sup_of_same (fun i hi' _ => hall i hi') hsup

section Numbers

example : Sup Finset.univ ![1, 1, 1] (fun i => clamp 5 (![0, 0, 0] i) (![4, 10, 2] i)) ![3, 6, 2] := by
  refine clamp_sup ?_ ?_ ?_ ?_ ⟨0, mem_univ _, by norm_num, by norm_num [clamp]⟩
  · intro i _; fin_cases i <;> norm_num
  · intro i _; fin_cases i <;> norm_num
  · intro i _; fin_cases i <;> norm_num
  · norm_num [clamp, Fin.sum_univ_three]

example : Sup Finset.univ ![1, 1, 1] (fun i => max (![0, 3, 9] i) 4) ![5, 3, 9] := by
  refine raise_lowest_sup ?_ ?_ ?_ ⟨0, mem_univ _, by norm_num, by norm_num⟩
  · intro i _; fin_cases i <;> norm_num
  · intro i _; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three]

example : Sup Finset.univ ![1, 1, 1] (fun i => min (![9, 5, 1] i) 5) ![7, 4, 0] := by
  refine lower_highest_sup ?_ ?_ ?_ ⟨0, mem_univ _, by norm_num, by norm_num⟩
  · intro i _; fin_cases i <;> norm_num
  · intro i _; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three]

example : ∃ y, Within Finset.univ ![0, 0, 0] ![7, 5, 4] 13 y ∧ Sup Finset.univ ![1, 1 / 2, 1] y ![6, 4, 3] := by
  have h := (division_undominated_iff (P := Finset.univ) (w := ![1, 1 / 2, 1]) (x := ![6, 4, 3]) (lo := ![0, 0, 0])
    (hi := ![7, 5, 4]) (S := 13) (fun i _ => by fin_cases i <;> norm_num) ⟨fun i _ => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_three]⟩).not
  rw [not_not, not_not] at h
  exact h.2 ⟨0, mem_univ _, 2, mem_univ _, by norm_num, by norm_num, by norm_num, by norm_num⟩

example : ¬ ∃ y, Within Finset.univ ![0, 0] ![14, 8] 18 y ∧ Sup Finset.univ ![1, 1 / 2] y ![12, 6] := by
  refine (division_undominated_iff (fun i _ => by fin_cases i <;> norm_num)
    ⟨fun i _ => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩).2 ?_
  rintro ⟨i, -, j, -, h⟩
  revert h
  fin_cases i <;> fin_cases j <;> norm_num

example {x : Fin 2 → ℝ} (hx : Within Finset.univ ![0, 0] ![4, 10] 10 x) :
    (¬ ∃ y, Within Finset.univ ![0, 0] ![4, 10] 10 y ∧ Sup Finset.univ (fun _ => 1) y x) ↔ x 0 = 4 ∧ x 1 = 6 := by
  rw [undominated_iff_level (L := 6) one_pos (fun i _ => by fin_cases i <;> norm_num)
    (by norm_num [clamp, Fin.sum_univ_two]) hx]
  constructor
  · intro h
    have h0 := h 0 (mem_univ _)
    have h1 := h 1 (mem_univ _)
    norm_num [clamp] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ i -
    fin_cases i
    · norm_num [clamp, h0]
    · norm_num [clamp, h1]

example : ∃ L, ∑ i, ![(1 : ℝ), 1 / 2, 1] i * clamp L (![0, 0, 0] i) (![4, 10, 2] i) = 8 :=
  exists_level (fun i _ => by fin_cases i <;> norm_num) (fun i _ => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three])

example : ∃ j ∈ (Finset.univ : Finset (Fin 3)), (![3, 6, 2] : Fin 3 → ℝ) j ≤ clamp 5 (![0, 0, 0] 2) (![4, 10, 2] 2) := by
  refine clamp_lowest (w := ![1, 1, 1]) (lo := ![0, 0, 0]) (hi := ![4, 10, 2]) (fun i _ => by fin_cases i <;> norm_num)
    (fun i _ => by fin_cases i <;> norm_num) (fun i _ => by fin_cases i <;> norm_num) ?_ (mem_univ _)
  norm_num [clamp, Fin.sum_univ_three]

end Numbers

end Lex.ClampedLeveling
