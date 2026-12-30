import Lex.BareCaseFacts

namespace Lex.BareCourtFacts

open Finset Contract Filter BareAnyTwo BareVerdicts BareCaseFacts

variable {W : World} {C : Contract W} {l l' : C.Law}

open Classical in

theorem heavier_idle {base h h' : C.State → W.Being → ℝ} {cv cv' : W.Being → C.State → Prop} {H L : ℝ} (hL : 0 ≤ L) (hlt : L < H)
    (hl : ∀ s b, C.welfare l s b = base s b - h s b - if cv b s then H else 0)
    (hl' : ∀ s b, C.welfare l' s b = base s b - h' s b - if cv' b s then L else 0) (hprev : ∀ s b, h' s b ≤ h s b)
    (hconv : ∀ b s, cv' b s → cv b s) (hsome : ∃ b, 0 < pr C (cv b)) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  refine nothing_prevented hl hl' hprev (fun s b => ?_) ?_
  · by_cases h1 : cv' b s
    · rw [ite_eq_left h1, ite_eq_left (hconv b s h1)]; exact hlt.le
    · rw [ite_eq_right h1]; split_ifs <;> linarith
  · obtain ⟨b, hb⟩ := hsome
    obtain ⟨s, h1⟩ : ∃ s, cv b s := by
      by_contra hno
      push Not at hno
      unfold pr at hb
      rw [Finset.sum_eq_zero fun s _ => by rw [ite_eq_right (hno s), mul_zero]] at hb
      exact absurd hb (lt_irrefl _)
    refine ⟨s, b, ?_⟩
    rw [ite_eq_left h1]; split_ifs <;> linarith

theorem convicted_innocent {cv off : W.Being → C.State → Prop}
    (h : (∃ b, 0 < pr C fun s => cv b s ∧ ¬ off b s) ∨ ∃ b, 0 < pr C fun s => cv b s ∧ off b s) : ∃ b, 0 < pr C (cv b) := by
  rcases h with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact ⟨b, by rw [pr_split (cv b) (off b)]; linarith [pr_nonneg (C := C) fun s => cv b s ∧ off b s]⟩
  · exact ⟨b, by rw [pr_split (cv b) (off b)]; linarith [pr_nonneg (C := C) fun s => cv b s ∧ ¬ off b s]⟩

theorem one_table_iff {S : Finset W.Being} {act : C.State → Prop} {u v : W.Being → ℝ} (hsome : ∃ s, act s)
    (h1 : ∀ s, act s → ∀ x ∈ S, C.welfare l s x = v x ∧ C.welfare l' s x = u x) (h0 : ∀ s, ¬ act s → ∀ x ∈ S, C.welfare l' s x = C.welfare l s x)
    (ho : ∀ s x, x ∉ S → C.welfare l' s x = C.welfare l s x) :
    C.Prefers l' l ↔ ∀ k, ∑ x ∈ S, C.chance x * min (v x) k ≤ ∑ x ∈ S, C.chance x * min (u x) k := by
  classical
  have e : ∀ k, ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * min (C.welfare l' i.1 i.2) k -
      ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * min (C.welfare l i.1 i.2) k =
      pr C act * (∑ x ∈ S, C.chance x * min (u x) k - ∑ x ∈ S, C.chance x * min (v x) k) := fun k => by
    unfold pr
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : act s
    · rw [ite_eq_left hs, mul_one, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx => by rw [(h1 s hs x hx).1, (h1 s hs x hx).2]; ring
    · rw [ite_eq_right hs, mul_zero, zero_mul]
      exact Finset.sum_eq_zero fun x hx => by dsimp only; rw [h0 s hs x hx, sub_self]
  have hp : 0 < pr C act := by
    obtain ⟨s, hs⟩ := hsome
    refine Finset.sum_pos' (fun s _ => mul_nonneg (C.prob_pos s).le (by split_ifs <;> norm_num)) ⟨s, C.mem_states s, ?_⟩
    rw [ite_eq_left hs, mul_one]; exact C.prob_pos s
  refine (prefersP_iff_caps (S := S) ho).trans (forall_congr' fun k => ?_)
  rw [← sub_nonneg, e, mul_nonneg_iff_of_pos_left hp, sub_nonneg]

theorem fine_passes_iff {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y) {act : C.State → Prop} (hsome : ∃ s, act s) {a b δ ε : ℝ}
    (hx : ∀ s, act s → C.welfare l s x = a ∧ C.welfare l' s x = a - δ) (hy : ∀ s, act s → C.welfare l s y = b ∧ C.welfare l' s y = b + ε)
    (h0 : ∀ s, ¬ act s → C.welfare l' s x = C.welfare l s x ∧ C.welfare l' s y = C.welfare l s y)
    (ho : ∀ s z, z ≠ x → z ≠ y → C.welfare l' s z = C.welfare l s z) : C.Prefers l' l ↔ δ ≤ ε ∧ min a b ≤ min (a - δ) (b + ε) := by
  classical
  rw [one_table_iff (S := {x, y}) (act := act) (u := fun z => if z = x then a - δ else b + ε) (v := fun z => if z = x then a else b) hsome
    (fun s hs z hz => ?_) (fun s hs z hz => ?_) fun s z hz => ?_]
  · have hc := C.chance_pos y
    have e : ∀ (p q k : ℝ), ∑ z ∈ ({x, y} : Finset W.Being), C.chance z * min (if z = x then p else q) k = C.chance y * (min p k + min q k) :=
      fun p q k => by rw [Finset.sum_pair hxy, ite_eq_left rfl, ite_eq_right hxy.symm, hch]; ring
    simp only [e]
    simp only [mul_le_mul_iff_right₀ hc]
    constructor
    · intro h
      constructor
      · have := h (max (max a b) (max (a - δ) (b + ε)))
        rw [min_eq_left ((le_max_left a b).trans (le_max_left _ _)), min_eq_left ((le_max_right a b).trans (le_max_left _ _)),
          min_eq_left ((le_max_left (a - δ) (b + ε)).trans (le_max_right _ _)), min_eq_left ((le_max_right (a - δ) (b + ε)).trans (le_max_right _ _))] at this
        linarith
      · have := h (min a b)
        rw [min_eq_right (min_le_left a b), min_eq_right (min_le_right a b)] at this
        have h1 := min_le_right (a - δ) (min a b)
        have h2 := min_le_right (b + ε) (min a b)
        have h3 := min_le_left (a - δ) (min a b)
        have h4 := min_le_left (b + ε) (min a b)
        exact le_min (by linarith) (by linarith)
    · rintro ⟨h1, h2⟩ k
      rcases le_min_iff.1 h2 with ⟨h3, h4⟩
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab] at h3 h4
        rcases le_total a k with h5 | h5 <;> rcases le_total b k with h6 | h6 <;> rcases le_total (a - δ) k with h7 | h7 <;>
          rcases le_total (b + ε) k with h8 | h8 <;> simp only [min_eq_left, min_eq_right, h5, h6, h7, h8] <;> linarith
      · rw [min_eq_right hab] at h3 h4
        rcases le_total a k with h5 | h5 <;> rcases le_total b k with h6 | h6 <;> rcases le_total (a - δ) k with h7 | h7 <;>
          rcases le_total (b + ε) k with h8 | h8 <;> simp only [min_eq_left, min_eq_right, h5, h6, h7, h8] <;> linarith
  · rcases Finset.mem_insert.1 hz with rfl | hz
    · rw [ite_eq_left rfl, ite_eq_left rfl]; exact hx s hs
    · rw [Finset.mem_singleton.1 hz, ite_eq_right hxy.symm, ite_eq_right hxy.symm]; exact hy s hs
  · rcases Finset.mem_insert.1 hz with rfl | hz
    · exact (h0 s hs).1
    · rw [Finset.mem_singleton.1 hz]; exact (h0 s hs).2
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hz; exact ho s z hz.1 hz.2

theorem independent_bench {p q r : ℝ} (hp : 1 / 2 < p) (hq : 1 / 2 < q) (hr : 1 / 2 < r) (hp1 : p < 1) (hq1 : q ≤ 1) (hr1 : r ≤ 1) :
    p * (1 - q) * (1 - r) + (1 - p) * q * (1 - r) + (1 - p) * (1 - q) * r < p * q * (1 - r) + p * (1 - q) * r + (1 - p) * q * r := by
  have ha : 0 < 2 * p - 1 := by linarith
  have hb : 0 < 2 * q - 1 := by linarith
  have hc : 0 < 2 * r - 1 := by linarith
  have h1 : (2 * p - 1) * (2 * q - 1) * (2 * r - 1) < 2 * q - 1 := by nlinarith [mul_pos ha hb, mul_pos hb hc, mul_pos ha hc]
  have h2 : (2 * p - 1) * (2 * q - 1) * (2 * r - 1) < 2 * r - 1 := by nlinarith [mul_pos ha hb, mul_pos hb hc, mul_pos ha hc]
  have h3 : (2 * p - 1) * (2 * q - 1) * (2 * r - 1) ≤ 2 * p - 1 := by nlinarith [mul_pos ha hb, mul_pos hb hc, mul_pos ha hc]
  nlinarith

theorem standard_ratio {a b k : ℝ} (hb : 0 < b) (hk : 0 ≤ k) (h : a = k * b) : a / (a + b) = k / (k + 1) := by
  subst h
  rw [div_eq_div_iff (by nlinarith [mul_nonneg hk hb.le]) (by linarith)]; ring

theorem standard_rises {a a' b : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (h : a < a') : a / (a + b) < a' / (a' + b) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

example : (3 : ℝ) / (3 + 1) = 3 / 4 := by norm_num

section Numbers

open SmallTable

noncomputable def twoSanctions (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ := if b = 2 ∧ s = 0 then (if l then 8 else 5) else 10

example : (mk twoSanctions).Superior true false := by
  classical
  refine (heavier_idle (C := mk twoSanctions) (l := false) (l' := true) (base := fun _ _ => 10) (h := fun _ _ => 0) (h' := fun _ _ => 0)
    (cv := fun (b : Fin 5) (s : Fin 3) => b = 2 ∧ s = 0) (cv' := fun (b : Fin 5) (s : Fin 3) => b = 2 ∧ s = 0) (H := 5) (L := 2) (by norm_num) (by norm_num)
    (fun s b => ?_) (fun s b => ?_) (fun _ _ => le_rfl) (fun _ _ h => h)
    (convicted_innocent (off := fun _ _ => False) (Or.inl ⟨(2 : Fin 5), ?_⟩))).1
  · show twoSanctions false s b = _
    by_cases h : b = 2 ∧ s = 0
    · unfold twoSanctions; rw [ite_eq_left h, ite_eq_left h]; norm_num
    · unfold twoSanctions; rw [ite_eq_right h, ite_eq_right h]; norm_num
  · show twoSanctions true s b = _
    by_cases h : b = 2 ∧ s = 0
    · unfold twoSanctions; rw [ite_eq_left h, ite_eq_left h]; norm_num
    · unfold twoSanctions; rw [ite_eq_right h, ite_eq_right h]; norm_num
  · show 0 < ∑ s : Fin 3, (1 : ℝ) * _
    rw [Fin.sum_univ_three]; norm_num

noncomputable def fines (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if s = 0 then (if b = 2 then (if l then 4 else 6) else if b = 3 then (if l then 7 else 5) else 9) else 9

example : ¬ (mk fines).Prefers true false := by
  rw [fine_passes_iff (C := mk fines) (l := false) (l' := true) (x := (2 : Fin 5)) (y := (3 : Fin 5)) (by decide) rfl (act := fun s : Fin 3 => s = 0) ⟨(0 : Fin 3), rfl⟩
    (a := 6) (b := 5) (δ := 2) (ε := 2) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) fun s z h2 h3 => ?_]
  · norm_num
  · show fines false s 2 = 6 ∧ fines true s 2 = 6 - 2
    rw [show s = (0 : Fin 3) from hs]; norm_num [fines]
  · show fines false s 3 = 5 ∧ fines true s 3 = 5 + 2
    rw [show s = (0 : Fin 3) from hs]; norm_num [fines]
  · show fines true s 2 = fines false s 2 ∧ fines true s 3 = fines false s 3
    unfold fines; rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right hs, ite_eq_right hs]; exact ⟨rfl, rfl⟩
  · show fines true s z = fines false s z
    unfold fines; rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h3, ite_eq_right h3]

end Numbers

end Lex.BareCourtFacts

#print axioms Lex.BareCourtFacts.heavier_idle
#print axioms Lex.BareCourtFacts.convicted_innocent
#print axioms Lex.BareCourtFacts.one_table_iff
#print axioms Lex.BareCourtFacts.fine_passes_iff
#print axioms Lex.BareCourtFacts.independent_bench
#print axioms Lex.BareCourtFacts.standard_ratio
#print axioms Lex.BareCourtFacts.standard_rises
