import Lex.BareEqualCost
import Lex.VeilRanked

namespace Lex.BareBailIn

open Finset Contract Filter Classical

variable {W : World} {C : Contract W} {l l' : C.Law} {G : Finset W.Being} {fail : C.State → Prop}

theorem lottery_le {φ : ℝ → ℝ} (hφ : Chooser φ) {p g c L L' : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hL' : 0 ≤ L') (hLL : L' ≤ L) (hc : c ≤ p * (L - L')) :
    (1 - p) * φ g + p * φ (g - L) ≤ (1 - p) * φ (g - c) + p * φ (g - c - L') := by
  rcases le_or_gt c 0 with hc0 | hc0
  · exact add_le_add (mul_le_mul_of_nonneg_left (hφ.1 (by linarith)) (sub_nonneg.2 h1)) (mul_le_mul_of_nonneg_left (hφ.1 (by linarith)) h0)
  · have h2 : c ≤ L - L' := hc.trans (mul_le_of_le_one_left (sub_nonneg.2 hLL) h1)
    have hlt : g - L < g := by linarith
    have a1 := BareEqualCost.line_le hφ hlt (x := g - c) (by linarith) (by linarith)
    have a2 := BareEqualCost.line_le hφ hlt (x := g - c - L') (by linarith) (by linarith)
    set m := (φ g - φ (g - L)) / (g - (g - L)) with hm
    have hm0 : 0 ≤ m := div_nonneg (sub_nonneg.2 (hφ.1 hlt.le)) (sub_pos.2 hlt).le
    have hmL : m * L = φ g - φ (g - L) := by
      rw [hm, show g - (g - L) = L by ring]; exact div_mul_cancel₀ _ (by linarith : L ≠ 0)
    have b1 := mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 h1)
    have b2 := mul_le_mul_of_nonneg_left a2 h0
    have b3 := mul_le_mul_of_nonneg_left hc hm0
    nlinarith

theorem limit_each {g c L L' : W.Being → ℝ} (hl : ∀ s, ∀ b ∈ G, C.welfare l s b = g b - if fail s then L b else 0)
    (hl' : ∀ s, ∀ b ∈ G, C.welfare l' s b = g b - c b - if fail s then L' b else 0) (ho : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hL' : ∀ b ∈ G, 0 ≤ L' b) (hLL : ∀ b ∈ G, L' b ≤ L b) (hc : ∀ b ∈ G, mass C * c b ≤ (∑ s ∈ C.states with fail s, C.prob s) * (L b - L' b))
    (hlt : ∃ b ∈ G, mass C * c b < (∑ s ∈ C.states with fail s, C.prob s) * (L b - L' b)) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hp0 : 0 ≤ ∑ s ∈ C.states with fail s, C.prob s := Finset.sum_nonneg fun s _ => (C.prob_pos s).le
  have hpm : ∑ s ∈ C.states with fail s, C.prob s ≤ mass C := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => (C.prob_pos s).le
  have hm : 0 < mass C := by
    obtain ⟨b, hb, h⟩ := hlt
    refine lt_of_le_of_ne (hp0.trans hpm) fun h0 => ?_
    rw [← h0, zero_mul, le_antisymm (h0 ▸ hpm) hp0, zero_mul] at h
    exact lt_irrefl _ h
  have two : ∀ (φ : ℝ → ℝ) (k : C.Law) (b : W.Being) (x y : ℝ), (∀ s, C.welfare k s b = x - if fail s then y else 0) →
      Contract.expect C φ k b = mass C * ((1 - (∑ s ∈ C.states with fail s, C.prob s) / mass C) * φ x + (∑ s ∈ C.states with fail s, C.prob s) / mass C * φ (x - y)) := fun φ k b x y h => by
    have e : mass C * ((1 - (∑ s ∈ C.states with fail s, C.prob s) / mass C) * φ x + (∑ s ∈ C.states with fail s, C.prob s) / mass C * φ (x - y)) =
        mass C * φ x + (∑ s ∈ C.states with fail s, C.prob s) * (φ (x - y) - φ x) := by field_simp; ring
    rw [e, Finset.sum_filter, Finset.sum_mul]
    unfold Contract.expect mass
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [h s]; by_cases hf : fail s <;> simp only [hf, ite_true, ite_false, sub_zero] <;> ring
  have h01 : 0 ≤ (∑ s ∈ C.states with fail s, C.prob s) / mass C ∧ (∑ s ∈ C.states with fail s, C.prob s) / mass C ≤ 1 := ⟨div_nonneg hp0 hm.le, (div_le_one hm).2 hpm⟩
  have hs : C.Superior l' l := by
    refine superior_of_expect (fun φ hφ b => ?_) ?_
    · by_cases hb : b ∈ G
      · rw [two φ l b _ _ fun s => hl s b hb, two φ l' b _ _ fun s => hl' s b hb]
        refine mul_le_mul_of_nonneg_left (lottery_le hφ h01.1 h01.2 (hL' b hb) (hLL b hb) ?_) hm.le
        rw [div_mul_eq_mul_div, le_div_iff₀ hm]; linarith [hc b hb]
      · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (ho s b hb)) (C.prob_pos s).le
    · obtain ⟨b, hb, h⟩ := hlt
      refine ⟨b, ?_⟩
      rw [two id l b _ _ fun s => hl s b hb, two id l' b _ _ fun s => hl' s b hb]
      refine mul_lt_mul_of_pos_left ?_ hm
      have : c b < (∑ s ∈ C.states with fail s, C.prob s) / mass C * (L b - L' b) := by rw [div_mul_eq_mul_div, lt_div_iff₀ hm]; linarith
      simp only [id]; linarith
  exact ⟨hs, fun hf hj => hj.2 l' hf hs⟩

theorem failed_all {K x : ℕ → ℝ} (h : ∀ i, K (i + 1) < x i) (n : ℕ) : CoreInstances.failed K x n = n + 1 := by
  have hf : ∀ i, Finance.Fails K x i := fun i => by
    induction i with
    | zero => trivial
    | succ i ih => exact ⟨ih, h i⟩
  unfold CoreInstances.failed
  rw [Finset.filter_true_of_mem fun i _ => hf i, Finset.card_range]; push_cast; ring

theorem failed_one {K x : ℕ → ℝ} (h : ∀ i, ¬ Finance.Fails K x (i + 1)) (n : ℕ) : CoreInstances.failed K x n = 1 := by
  unfold CoreInstances.failed
  have e : (Finset.range (n + 1)).filter (Finance.Fails K x) = {0} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hi⟩
      cases i with
      | zero => rfl
      | succ i => exact absurd hi (h i)
    · rintro rfl; exact ⟨Nat.succ_pos n, trivial⟩
  rw [e, Finset.card_singleton, Nat.cast_one]

theorem bail_in_superior {g c lam : W.Being → ℝ} {K xU x E : ℕ → ℝ} {ℓ : ℝ} {n : ℕ} (hspr : ∀ i, K (i + 1) < xU i) (hℓ : ℓ ≤ 1) (hK : ∀ i, 0 ≤ K (i + 1))
    (hE : ∀ i, E i ≤ ℓ * K (i + 1)) (hx : ∀ i, x i ≤ E i) (hl : ∀ s, ∀ b ∈ G, C.welfare l s b = g b - if fail s then lam b * CoreInstances.failed K xU n else 0)
    (hl' : ∀ s, ∀ b ∈ G, C.welfare l' s b = g b - c b - if fail s then lam b * CoreInstances.failed K x n else 0) (ho : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hlam : ∀ b ∈ G, 0 ≤ lam b) (hc : ∀ b ∈ G, mass C * c b ≤ (∑ s ∈ C.states with fail s, C.prob s) * (lam b * n))
    (hlt : ∃ b ∈ G, mass C * c b < (∑ s ∈ C.states with fail s, C.prob s) * (lam b * n)) :
    (∀ i, ¬ Finance.Fails K x (i + 1)) ∧ C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have h1 := (VeilRanked.containment_from_large_exposure hℓ hK hE hx).2
  have e : ∀ b, lam b * CoreInstances.failed K xU n - lam b * CoreInstances.failed K x n = lam b * n := fun b => by rw [failed_all hspr, failed_one h1]; ring
  refine ⟨h1, limit_each (L := fun b => lam b * CoreInstances.failed K xU n) (L' := fun b => lam b * CoreInstances.failed K x n) hl hl' ho (fun b hb => ?_) (fun b hb => ?_)
    (fun b hb => by rw [e]; exact hc b hb) (hlt.imp fun b hb => ⟨hb.1, by rw [e]; exact hb.2⟩)⟩
  · rw [failed_one h1, mul_one]; exact hlam b hb
  · rw [failed_one h1, failed_all hspr]; nlinarith [hlam b hb, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

section Numbers

open SmallTable

noncomputable def tab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then (if s = 0 then 90 else 96) else (if s = 0 then 76 else 100)) else if b = 1 then (if l then (if s = 0 then 35 else 38) else (if s = 0 then 28 else 40)) else 10

noncomputable def level (b : Fin 5) : ℝ := if b = 0 then 100 else 40

noncomputable def price (b : Fin 5) : ℝ := if b = 0 then 4 else 2

noncomputable def each (b : Fin 5) : ℝ := if b = 0 then 6 else 3

theorem tab_l (s : Fin 3) (b : Fin 5) (hb : b = 0 ∨ b = 1) : tab false s b = level b - if s = 0 then each b * 4 else 0 := by
  unfold tab level each; rcases hb with rfl | rfl <;> fin_cases s <;> norm_num

theorem tab_l' (s : Fin 3) (b : Fin 5) (hb : b = 0 ∨ b = 1) : tab true s b = level b - price b - if s = 0 then each b * 1 else 0 := by
  unfold tab level each price; rcases hb with rfl | rfl <;> fin_cases s <;> norm_num

example : (mk tab).Superior true false := by
  have hsum : (∑ s ∈ @Finset.filter (Fin 3) (fun s => s = 0) (fun _ => Classical.propDecidable _) Finset.univ, (1 : ℝ)) = 1 := by
    rw [show @Finset.filter (Fin 3) (fun s => s = 0) (fun _ => Classical.propDecidable _) Finset.univ = {0} by ext s; simp]; simp
  have hmass : mass (mk tab) = 3 := by unfold mass; show ∑ _s : Fin 3, (1 : ℝ) = 3; norm_num
  have h5 : CoreInstances.failed (fun _ => 5) (fun _ => 8) 3 = 4 := by rw [failed_all fun _ => by norm_num]; norm_num
  have h1 : CoreInstances.failed (fun _ => 5) (fun _ => 3) 3 = 1 := failed_one (fun i h => by have := h.2; norm_num at this) 3
  refine (bail_in_superior (C := mk tab) (G := ({0, 1} : Finset (Fin 5))) (fail := fun s => s = (0 : Fin 3)) (l := false) (l' := true) (g := level) (c := price) (lam := each) (K := fun _ => 5) (xU := fun _ => 8)
    (x := fun _ => 3) (E := fun _ => 4) (ℓ := 4 / 5) (n := 3) (fun _ => by norm_num) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun s b hb => ?_) (fun s b hb => ?_)
    (fun s b hb => ?_) (fun b _ => ?_) (fun b hb => ?_) ⟨(0 : Fin 5), by decide, ?_⟩).2.1
  · rw [h5]
    rw [Finset.mem_insert, Finset.mem_singleton] at hb
    exact (tab_l s b hb).trans (by congr)
  · rw [h1]
    rw [Finset.mem_insert, Finset.mem_singleton] at hb
    exact (tab_l' s b hb).trans (by congr)
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    show tab false s b ≤ tab true s b
    simp [tab, hb.1, hb.2]
  · unfold each; split_ifs <;> norm_num
  · rw [hmass]
    rw [Finset.mem_insert, Finset.mem_singleton] at hb
    refine le_of_le_of_eq ?_ (congrArg (· * (each b * (3 : ℕ))) hsum.symm)
    rcases hb with rfl | rfl <;> norm_num [price, each]
  · rw [hmass]
    refine lt_of_lt_of_eq ?_ (congrArg (· * (each 0 * (3 : ℕ))) hsum.symm)
    norm_num [price, each]

end Numbers

end Lex.BareBailIn

#print axioms Lex.BareBailIn.limit_each
#print axioms Lex.BareBailIn.bail_in_superior
