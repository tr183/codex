import Lex.AttackersLoss

namespace Lex.ForceFormula

open Finset FiniteLots Contract AttackersLoss

section Trade

variable {p q a a' b b' : ℝ}

theorem trade_weak (hp : 0 < p) (hq : 0 < q) (ha : a < a') (hb : b < b') :
    Weak univ ![p, q] ![a', b] ![a, b'] ↔ a ≤ b ∧ q * (b' - b) ≤ p * (min a' b' - a) := by
  rw [weak_iff_caps]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro H
    have low : a ≤ b := by
      by_contra hlt
      rw [not_le] at hlt
      have h := H a
      rw [min_self, min_eq_right ha.le, min_eq_left hlt.le] at h
      linarith [mul_lt_mul_of_pos_left (lt_min hb hlt) hq]
    refine ⟨low, ?_⟩
    have h := H b'
    rw [min_self, min_eq_left (low.trans hb.le), min_eq_left hb.le] at h
    linarith
  · rintro ⟨low, tot⟩ k
    rcases le_total k b with h1 | h1
    · rw [min_eq_right h1, min_eq_right (h1.trans hb.le)]
      linarith [mul_le_mul_of_nonneg_left (min_le_min_right k ha.le) hp.le]
    · rw [min_eq_left h1, min_eq_left (low.trans h1)]
      rcases le_total b' k with h2 | h2
      · rw [min_eq_left h2]
        linarith [mul_le_mul_of_nonneg_left (min_le_min_left a' h2) hp.le]
      · rw [min_eq_right h2]
        rcases le_total a' k with h3 | h3
        · rw [min_eq_left h3]; rw [min_eq_left (h3.trans h2)] at tot
          linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right h2 b) hq.le]
        · rw [min_eq_right h3]
          have h4 : q * (b' - b) ≤ p * (b' - a) := tot.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_right _ _) a) hp.le)
          have h5 : 0 ≤ (b' - b) * (p * (k - a) - q * (k - b)) := by
            have e : (b' - b) * (p * (k - a) - q * (k - b)) = (k - b) * (p * (b' - a) - q * (b' - b)) + (b' - k) * (p * (b - a)) := by ring
            rw [e]
            exact add_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h4)) (mul_nonneg (sub_nonneg.2 h2) (mul_nonneg hp.le (sub_nonneg.2 low)))
          linarith [nonneg_of_mul_nonneg_right h5 (sub_pos.2 hb)]

theorem sup_of_mean {ι : Type*} {P : Finset ι} {w x y : ι → ℝ} (h : Weak P w x y) (hm : ∑ i ∈ P, w i * y i < ∑ i ∈ P, w i * x i) : Sup P w x y :=
  ⟨h, id, chooser_id, hm⟩

end Trade

variable {e v m f A x y z : ℝ}

noncomputable def who (e v m : ℝ) : Fin 4 → ℝ := ![1 - e + m, e, v, 1 - e - v]

noncomputable def allowed (x y z f : ℝ) : Fin 4 → ℝ := ![x, y - f, y - f, z]

noncomputable def full (x y z f : ℝ) : Fin 4 → ℝ := ![x, y - f, y - f, z - f]

noncomputable def barred (x y z A : ℝ) : Fin 4 → ℝ := ![x - A, y, y, z]

noncomputable abbrev shot : ℝ := 22 / 100 + 78 / 100 * (191 / 17791)

theorem total_iff : ∑ i, who e v m i * barred x y z A i ≤ ∑ i, who e v m i * allowed x y z f i ↔ (e + v) * f ≤ (1 - e + m) * A := by
  simp only [Fin.sum_univ_four, who, barred, allowed, Matrix.cons_val]
  constructor <;> intro h <;> linarith

theorem full_total_iff : ∑ i, who e v m i * barred x y z A i ≤ ∑ i, who e v m i * full x y z f i ↔ f ≤ (1 - e + m) * A := by
  simp only [Fin.sum_univ_four, who, barred, full, Matrix.cons_val]
  constructor <;> intro h <;> linarith

theorem allowed_pair : Weak univ (who e v m) (allowed x y z f) (barred x y z A) ↔ Weak univ ![1 - e + m, e + v] ![x, y - f] ![x - A, y] := by
  refine forall₂_congr fun φ _ => ?_
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, who, barred, allowed, Matrix.cons_val]
  constructor <;> intro h <;> linarith

theorem barred_pair : Weak univ (who e v m) (barred x y z A) (allowed x y z f) ↔ Weak univ ![e + v, 1 - e + m] ![y, x - A] ![y - f, x] := by
  refine forall₂_congr fun φ _ => ?_
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, who, barred, allowed, Matrix.cons_val]
  constructor <;> intro h <;> linarith

theorem allowed_iff (hs : 0 < e + v) (hp : 0 < 1 - e + m) (hf : 0 < f) (hA : 0 < A) :
    Weak univ (who e v m) (allowed x y z f) (barred x y z A) ↔ x - A ≤ y - f ∧ (e + v) * f ≤ (1 - e + m) * (min x y - (x - A)) := by
  rw [allowed_pair, trade_weak hp hs (by linarith) (by linarith), sub_sub_cancel]

theorem allowed_iff_level (hs : 0 < e + v) (hp : 0 < 1 - e + m) (hf : 0 < f) (hA : 0 < A) :
    Weak univ (who e v m) (allowed x x z f) (barred x x z A) ↔ f ≤ A ∧ (e + v) * f ≤ (1 - e + m) * A := by
  rw [allowed_iff hs hp hf hA, min_self, sub_sub_cancel, sub_le_sub_iff_left]

theorem formula_iff (hs : 0 < e + v) (hp : 0 < 1 - e + m) (hf : 0 < f) (hA : 0 < A) (hxy : x ≤ y) (hl : x - A ≤ y - f) :
    Weak univ (who e v m) (allowed x y z f) (barred x y z A) ↔ (e + v) * f ≤ (1 - e + m) * A := by
  rw [allowed_iff hs hp hf hA, min_eq_left hxy, sub_sub_cancel, and_iff_right hl]

theorem formula_of_milder (hs : 0 ≤ e + v) (h : e + v ≤ 1 - e + m) (hA : 0 ≤ A) (hfA : f ≤ A) : (e + v) * f ≤ (1 - e + m) * A :=
  (mul_le_mul_of_nonneg_left hfA hs).trans (mul_le_mul_of_nonneg_right h hA)

theorem barred_iff (hs : 0 < e + v) (hp : 0 < 1 - e + m) (hf : 0 < f) (hA : 0 < A) :
    Weak univ (who e v m) (barred x y z A) (allowed x y z f) ↔ y - f ≤ x - A ∧ (1 - e + m) * A ≤ (e + v) * (min y x - (y - f)) := by
  rw [barred_pair, trade_weak hs hp (by linarith) (by linarith), sub_sub_cancel]

theorem barred_iff_level (hs : 0 < e + v) (hp : 0 < 1 - e + m) (hf : 0 < f) (hA : 0 < A) :
    Weak univ (who e v m) (barred x x z A) (allowed x x z f) ↔ A ≤ f ∧ (1 - e + m) * A ≤ (e + v) * f := by
  rw [barred_iff hs hp hf hA, min_self, sub_sub_cancel, sub_le_sub_iff_left]

theorem divided (hs : 0 < e + v) (hp : 0 < 1 - e + m) (hA : 0 < A) (hf : A < f) (h : (e + v) * f < (1 - e + m) * A) :
    ¬ Weak univ (who e v m) (allowed x x z f) (barred x x z A) ∧ ¬ Weak univ (who e v m) (barred x x z A) (allowed x x z f) := by
  rw [allowed_iff_level hs hp (hA.trans hf) hA, barred_iff_level hs hp (hA.trans hf) hA]
  exact ⟨fun h' => absurd h'.1 (not_le.2 hf), fun h' => absurd h'.2 (not_le.2 h)⟩

theorem allowed_sup_iff (hs : 0 < e + v) (hp : 0 < 1 - e + m) (hf : 0 < f) (hA : 0 < A) :
    Sup univ (who e v m) (allowed x x z f) (barred x x z A) ↔ (f ≤ A ∧ (e + v) * f ≤ (1 - e + m) * A) ∧ ¬ (f = A ∧ e + v = 1 - e + m) := by
  rw [sup_iff_not_weak, allowed_iff_level hs hp hf hA, barred_iff_level hs hp hf hA]
  refine and_congr_right fun ⟨h1, h2⟩ => not_congr ⟨fun ⟨h3, h4⟩ => ?_, fun ⟨h3, h4⟩ => ?_⟩
  · have h5 := le_antisymm h1 h3
    subst h5
    exact ⟨rfl, mul_right_cancel₀ hA.ne' (le_antisymm h2 h4)⟩
  · rw [h3, h4]; exact ⟨le_rfl, le_rfl⟩

theorem barred_sup_iff (hs : 0 < e + v) (hp : 0 < 1 - e + m) (hf : 0 < f) (hA : 0 < A) :
    Sup univ (who e v m) (barred x x z A) (allowed x x z f) ↔ (A ≤ f ∧ (1 - e + m) * A ≤ (e + v) * f) ∧ ¬ (f = A ∧ e + v = 1 - e + m) := by
  rw [sup_iff_not_weak, allowed_iff_level hs hp hf hA, barred_iff_level hs hp hf hA]
  refine and_congr_right fun ⟨h1, h2⟩ => not_congr ⟨fun ⟨h3, h4⟩ => ?_, fun ⟨h3, h4⟩ => ?_⟩
  · have h5 := le_antisymm h3 h1
    subst h5
    exact ⟨rfl, mul_right_cancel₀ hA.ne' (le_antisymm h4 h2)⟩
  · rw [h3, h4]; exact ⟨le_rfl, le_rfl⟩

theorem full_iff_level (hp : 0 < 1 - e + m) (hf : 0 < f) (hA : 0 < A) :
    Weak univ (who e v m) (full x x x f) (barred x x x A) ↔ f ≤ A ∧ f ≤ (1 - e + m) * A := by
  have e1 : Weak univ (who e v m) (full x x x f) (barred x x x A) ↔ Weak univ ![1 - e + m, 1] ![x, x - f] ![x - A, x] := by
    refine forall₂_congr fun φ _ => ?_
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, who, barred, full, Matrix.cons_val]
    constructor <;> intro h <;> linarith
  rw [e1, trade_weak hp one_pos (by linarith) (by linarith), min_self, sub_sub_cancel, sub_sub_cancel, one_mul, sub_le_sub_iff_left]

theorem in_contract {W : World} {C : Contract W} {l l' : C.Law} (h : OnLots C (C.welfare l) (C.welfare l') univ (who e v m) (allowed x x z f) (barred x x z A))
    (hs : 0 < e + v) (hp : 0 < 1 - e + m) (hf : 0 < f) (hA : 0 < A) : C.Prefers l l' ↔ f ≤ A ∧ (e + v) * f ≤ (1 - e + m) * A :=
  (prefersP_iff h).trans (allowed_iff_level hs hp hf hA)

theorem rape : (1 / 20 + 1 / 20 : ℝ) * (22 / 100 + 78 / 100 * (191 / 17791)) < (1 - 1 / 20 + 0) * (561 / 17791) ∧
    ¬ Weak univ (who (1 / 20) (1 / 20) 0) (allowed x x z (22 / 100 + 78 / 100 * (191 / 17791))) (barred x x z (561 / 17791)) ∧
    ¬ Weak univ (who (1 / 20) (1 / 20) 0) (barred x x z (561 / 17791)) (allowed x x z (22 / 100 + 78 / 100 * (191 / 17791))) := by
  have h : (1 / 20 + 1 / 20 : ℝ) * (22 / 100 + 78 / 100 * (191 / 17791)) < (1 - 1 / 20 + 0) * (561 / 17791) := by norm_num
  exact ⟨h, divided (by norm_num) (by norm_num) (by norm_num) (by norm_num) h⟩

section Many

variable {ι κ : Type*} {J : Finset κ} {I : Finset ι} {p : κ → ℝ} {q : ι → ℝ} {X a : κ → ℝ} {Y g : ι → ℝ}

theorem many_iff (hp : ∀ j ∈ J, 0 ≤ p j) (hq : ∀ i ∈ I, 0 ≤ q i) (ha : ∀ j ∈ J, 0 < a j) (hg : ∀ i ∈ I, 0 < g i) (hpos : 0 < ∑ j ∈ J, p j * a j)
    (h1 : ∀ j ∈ J, ∀ i ∈ I, X j ≤ Y i) (h2 : ∀ j ∈ J, ∀ i ∈ I, X j - a j ≤ Y i - g i) :
    Weak (J.disjSum I) (Sum.elim p q) (Sum.elim X fun i => Y i - g i) (Sum.elim (fun j => X j - a j) Y) ↔ ∑ i ∈ I, q i * g i ≤ ∑ j ∈ J, p j * a j := by
  constructor
  · intro h
    have := h.mean
    simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, mul_sub, sum_sub_distrib] at this
    linarith
  · intro h φ hφ
    simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr]
    set D : κ → ℝ := fun j => φ (X j) - φ (X j - a j) with hD
    set E : ι → ℝ := fun i => φ (Y i) - φ (Y i - g i) with hE
    have pair : ∀ j ∈ J, ∀ i ∈ I, a j * E i ≤ g i * D j := fun j hj i hi => by
      have := (trade_weak (hg i hi) (ha j hj) (show X j - a j < X j by linarith [ha j hj]) (show Y i - g i < Y i by linarith [hg i hi])).2
        ⟨h2 j hj i hi, by rw [min_eq_left (h1 j hj i hi)]; linarith⟩ φ hφ
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      simp only [hD, hE]; linarith
    have hDn : 0 ≤ ∑ j ∈ J, p j * D j := sum_nonneg fun j hj => mul_nonneg (hp j hj) (sub_nonneg.2 (hφ.1 (by linarith [ha j hj])))
    have key : (∑ j ∈ J, p j * a j) * (∑ i ∈ I, q i * E i) ≤ (∑ j ∈ J, p j * a j) * ∑ j ∈ J, p j * D j := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h hDn)
      rw [sum_mul_sum, mul_comm (∑ i ∈ I, q i * g i), sum_mul_sum]
      refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
      have := mul_le_mul_of_nonneg_left (pair j hj i hi) (mul_nonneg (hp j hj) (hq i hi))
      linarith
    have := le_of_mul_le_mul_left key hpos
    simp only [hD, hE, mul_sub, sum_sub_distrib] at this
    linarith

end Many

theorem standing_iff {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hs : 0 < e + v) (hp : 0 < 1 - e + m) (hf : 0 < f) (hA : 0 < A) (hxy : x ≤ y) (hl : x - A ≤ y - f) :
    Weak univ ![σ * (1 - e + m), τ * (e + v)] ![x, y - f] ![x - A, y] ↔ (e + v) * f ≤ σ / τ * ((1 - e + m) * A) := by
  rw [trade_weak (mul_pos hσ hp) (mul_pos hτ hs) (by linarith) (by linarith), sub_sub_cancel, min_eq_left hxy, sub_sub_cancel, and_iff_right hl,
    div_mul_eq_mul_div, le_div_iff₀ hτ]
  constructor <;> intro h <;> linarith

theorem no_limit (hm : 0 ≤ m) (hA : 0 < A) (f : ℝ) : Sup univ (who 0 0 m) (allowed x y z f) (barred x y z A) := by
  refine sup_of_mean (allowed_pair.2 fun φ hφ => ?_) (not_le.1 fun hc => ?_)
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, sub_zero, zero_mul]
    exact mul_le_mul_of_nonneg_left (hφ.1 (by linarith)) (by linarith)
  · simp only [Fin.sum_univ_four, who, barred, allowed, Matrix.cons_val] at hc
    nlinarith [mul_pos (show 0 < 1 + m by linarith) hA]

theorem bound_of_share {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ e + v) (hp : 0 ≤ 1 - e + m) (hA : 0 ≤ A) (hf : (1 - e + m) * A / δ < f) :
    (1 - e + m) * A < (e + v) * f ∧ ¬ Weak univ (who e v m) (allowed x y z f) (barred x y z A) := by
  have h1 : (1 - e + m) * A < f * δ := (div_lt_iff₀ hδ).1 hf
  have h0 : 0 ≤ f := (div_nonneg (mul_nonneg hp hA) hδ.le).trans hf.le
  have h2 : (1 - e + m) * A < (e + v) * f := h1.trans_le (by nlinarith)
  exact ⟨h2, fun hw => absurd (total_iff.1 hw.mean) (not_le.2 h2)⟩

theorem bound_iff (he : 0 ≤ e) (he1 : e ≤ 1) (hv : 0 ≤ v) (hm : 0 ≤ m) (hA : 0 < A) :
    (∃ K, ∀ f, K < f → ¬ Weak univ (who e v m) (allowed x y z f) (barred x y z A)) ↔ 0 < e + v := by
  constructor
  · rintro ⟨K, hK⟩
    by_contra hc
    have e0 : e = 0 := by linarith
    have v0 : v = 0 := by linarith
    subst e0 v0
    exact hK (K + 1) (lt_add_one K) (no_limit hm hA (K + 1)).1
  · exact fun h => ⟨_, fun f hf => (bound_of_share h le_rfl (by linarith) hA.le hf).2⟩

theorem all_shares_iff {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hf : 0 ≤ f) (hA : 0 ≤ A) :
    (∀ e v, 0 ≤ e → 0 ≤ v → a ≤ e + v → e + v ≤ b → (e + v) * f ≤ (1 - e + m) * A) ↔ b * f ≤ (1 - b + m) * A := by
  constructor
  · intro h
    have := h b 0 (h0.trans hab) le_rfl (by linarith) (by linarith)
    rwa [add_zero] at this
  · intro h e v _ hv _ hb
    calc (e + v) * f ≤ b * f := mul_le_mul_of_nonneg_right hb hf
      _ ≤ (1 - b + m) * A := h
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hA

theorem no_share_iff {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hf : 0 ≤ f) (hA : 0 ≤ A) :
    (∀ e v, 0 ≤ e → 0 ≤ v → a ≤ e + v → e + v ≤ b → (1 - e + m) * A < (e + v) * f) ↔ (1 + m) * A < a * f := by
  constructor
  · intro h
    have := h 0 a le_rfl h0 (by linarith) (by linarith)
    rwa [zero_add, sub_zero] at this
  · intro h e v he _ ha _
    calc (1 - e + m) * A ≤ (1 + m) * A := mul_le_mul_of_nonneg_right (by linarith) hA
      _ < a * f := h
      _ ≤ _ := mul_le_mul_of_nonneg_right ha hf

theorem doubt_iff {q : ℝ} (hf : 0 < f) (hA : 0 < A) : (1 - q) * f ≤ q * A ↔ f / (f + A) ≤ q := by
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

section Ante

variable {β : Type*} {P : Finset β} {w c : β → ℝ}

theorem ante_iff {t : ℝ} (ht : 0 < t) (hw : ∀ b ∈ P, 0 ≤ w b) {j : β} (hj : j ∈ P) (hwj : 0 < w j) :
    Weak P w (fun b => c b + t * (1 - e + m) * A - t * (e + v) * f) c ↔ (e + v) * f ≤ (1 - e + m) * A := by
  constructor
  · intro h
    have h1 := h.mean
    have h2 : ∑ b ∈ P, w b * (c b + t * (1 - e + m) * A - t * (e + v) * f) = ∑ b ∈ P, w b * c b + (∑ b ∈ P, w b) * (t * ((1 - e + m) * A - (e + v) * f)) := by
      rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun b _ => by ring
    rw [h2] at h1
    have h3 := nonneg_of_mul_nonneg_right (show 0 ≤ (∑ b ∈ P, w b) * (t * ((1 - e + m) * A - (e + v) * f)) by linarith) (sum_pos' hw ⟨j, hj, hwj⟩)
    linarith [nonneg_of_mul_nonneg_right h3 ht]
  · intro h φ hφ
    refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hφ.1 ?_) (hw b hb)
    have := mul_le_mul_of_nonneg_left h ht.le
    linarith

theorem ante_lowest {s h : β → ℝ} (hw : ∀ b ∈ P, 0 ≤ w b) {j : β} (hj : j ∈ P) (hwj : 0 < w j) (hlow : ∀ b ∈ P, c j ≤ c b) (hlose : s j * A < h j * f) :
    ¬ Weak P w (fun b => c b + s b * A - h b * f) c := fun H => by
  refine absurd (weak_iff_caps.1 H (c j)) (not_le.2 (sum_lt_sum (fun b hb => mul_le_mul_of_nonneg_left ?_ (hw b hb)) ⟨j, hj, mul_lt_mul_of_pos_left ?_ hwj⟩))
  · rw [min_eq_right (hlow b hb)]; exact min_le_right _ _
  · rw [min_self]; exact (min_le_left _ _).trans_lt (by linarith)

end Ante

def gain (e v m f A : ℝ) : ℝ := (1 - e + m) * A - (e + v) * f

theorem finer_total {r e₁ v₁ e₂ v₂ : ℝ} (h0 : 0 < r) (h1 : r < 1) (h : (e₁ + v₁) * f < (1 - e₁ + m) * A) (h' : (1 - e₂ + m) * A < (e₂ + v₂) * f) :
    0 < r * gain e₁ v₁ m f A ∧ r * gain e₁ v₁ m f A + (1 - r) * gain e₂ v₂ m f A < r * gain e₁ v₁ m f A := by
  unfold gain
  refine ⟨mul_pos h0 (sub_pos.2 h), ?_⟩
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h')]

end Lex.ForceFormula
