/-
Lex.AppealsOscillating: how many layers of review where review over-corrects (Article K15(4)).

`Lex.Courts` derives the number of layers of review (Article K15(1)) where each layer is worth a fixed fraction
`0 < 1 - r - e' < 1` of the one before (`Courts.appeal_layers`). This module treats the other case, `r + e' ≥ 1`
(Article K15(4)(b) is `r + e' > 1`), and names the floor statement of Article K15(4)(a).

- The rate after `n` layers alternates around the level `e' / (r + e')` (`errAfter_alternates`), and the value of the
  layers alternates in sign: the first, third, fifth ... layer lowers the rate, every other layer raises it
  (`drop_errAfter_alternates`). One layer gives the lowest rate of all (`errAfter_osc_bounds`).
- The veil's number of layers, every chooser (`appeal_layers_oscillating`, `appeal_layers_oscillating_iff`): with the
  first layer helping, progressive funding, something at stake and layers costing something, exactly the numbers `n`
  with `min k K ≤ n ≤ 1` are justified, `k ≤ 1` the first layer not worth its cost. So the first-unworthwhile-layer
  rule still gives the floor, but the ceiling is one layer, not the feasible `K`: every second or further layer is
  beaten by one layer (fewer wrong decisions and less cost). Explicitly: one layer is always justified; no layer is
  justified as well exactly when the first layer is worth less than its cost. Where the first layer does not help, no
  review at all is the only justified number (`appeal_none_oscillating`).
- The utilitarian's number: `k`, that is one layer if the first is worth its cost and none otherwise
  (`util_best_first`, `util_best_first_lt`).
- General form, any rates in which one rung is best and no rung is worse than none (`Ladder.justified_iff_first_best`),
  and the dominance it rests on: fewer rungs with no more wrong decisions are superior (`Ladder.superior_fewer`).
- Article K15(4)(a): with `0 < 1 - r - e' < 1` and the first layer helping, the rate falls with every layer, stays
  above `e' / (r + e')` and tends to it (`errAfter_floor`).
- Model: `e = 2/5`, `r = 9/10`, `e' = 1/5` (the level `2/11`; one layer gives `4/25 = 0.16`, two `23/125 = 0.184`).
  In a two-individual court model (every axiom holding) with zero, one or two layers feasible and a layer costing `τ`
  of a wrong decision, the justified numbers are one, and zero as well when `τ > 6/25` (`model_osc_layers`).
-/
import Lex.Courts

open Finset

namespace Lex.AppealsOscillating

open Lex.Courts

variable {W : World} {C : Contract W}

/-! ## 1. Dominance on a ladder -/

section Dominance

open Classical

/-- A being whose welfare is `w` less `L` in the states `E` can expect, valued by any `φ`, `φ w` less the step
`φ w - φ (w - L)` times the chance of `E`. -/
theorem expect_ite_phi {l : C.Law} {b : W.Being} {w L : ℝ} {E : C.State → W.Being → Prop} (φ : ℝ → ℝ)
    (h : ∀ s, C.welfare l s b = w - if E s b then L else 0) :
    C.expect φ l b = (∑ s ∈ C.states, C.prob s) * φ w - (φ w - φ (w - L)) * mass C E b := by
  unfold Contract.expect mass
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h s]
  split_ifs
  · ring
  · rw [sub_zero]; ring

namespace Ladder

variable {Lad : Courts.Ladder C}

/-- A party can expect no less, by any chooser's lights, under a rung count with no higher rate of wrong decisions. -/
theorem expect_party_le {φ : ℝ → ℝ} (hφ : Chooser φ) {m n : ℕ} (hm : m ≤ Lad.K) (hn : n ≤ Lad.K)
    (hE : Lad.E m ≤ Lad.E n) {b : W.Being} (hb : b ∈ Lad.parties) :
    C.expect φ (Lad.lay n) b ≤ C.expect φ (Lad.lay m) b := by
  rw [expect_ite_phi φ (fun s => Lad.party n hn s b hb), expect_ite_phi φ (fun s => Lad.party m hm s b hb),
    Lad.wrong_mass n hn b hb, Lad.wrong_mass m hm b hb]
  have h1 : 0 ≤ φ (Lad.w b) - φ (Lad.w b - Lad.L b) :=
    sub_nonneg.2 (hφ.1 (by linarith [Lad.L_nonneg b hb]))
  have h2 : Lad.E m * Lad.case b ≤ Lad.E n * Lad.case b := mul_le_mul_of_nonneg_right hE (Lad.case_nonneg b hb)
  have := mul_le_mul_of_nonneg_left h2 h1
  linarith

/-- **Fewer rungs and no more wrong decisions: every chooser weakly prefers them.** -/
theorem prefers_fewer {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ Lad.K) (hE : Lad.E m ≤ Lad.E n) :
    C.Prefers (Lad.lay m) (Lad.lay n) := by
  have hm := hmn.trans hn
  refine Contract.prefers_of_expect fun φ hφ b => ?_
  by_cases hb : b ∈ Lad.parties
  · exact expect_party_le hφ hm hn hE hb
  by_cases hj : b ∈ Lad.payers
  · refine Contract.expect_mono (fun s => ?_) hφ
    rw [Lad.payer n hn s b hj, Lad.payer m hm s b hj]
    have := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hmn : (m : ℝ) ≤ n) (Lad.tax_nonneg s b)
    linarith
  · refine le_of_eq ?_
    unfold Contract.expect
    exact Finset.sum_congr rfl fun s _ => by rw [Lad.other n hn s b hb hj, Lad.other m hm s b hb hj]

/-- **Fewer rungs and no more wrong decisions are superior**, whoever pays, when a rung costs something: every
chooser weakly prefers them, the utilitarian strictly (the further rungs cost something and prevent nothing). -/
theorem superior_fewer {m n : ℕ} (hmn : m < n) (hn : n ≤ Lad.K) (hE : Lad.E m ≤ Lad.E n)
    (hV : 0 ≤ Lad.stake) (hB : 0 < Lad.perRung) : C.Superior (Lad.lay m) (Lad.lay n) := by
  refine ⟨prefers_fewer hmn.le hn hE, id, chooser_id, ?_⟩
  refine (Lad.reform m n hmn.le hn).eventually_value_id_sub.mono fun T hT => ?_
  rw [Courts.Ladder.reform_gain, Courts.Ladder.reform_burden] at hT
  have h1 := mul_le_mul_of_nonneg_right (sub_nonpos.2 hE) hV
  rw [zero_mul] at h1
  have h2 : (0 : ℝ) < (n : ℝ) - m := sub_pos.2 (Nat.cast_lt.2 hmn)
  have h3 := mul_pos h2 hB
  linarith

/-- **The veil's number of rungs when one rung is best, for every chooser.** Under progressive funding, with
something at stake and each rung costing something, suppose one rung gives the fewest wrong decisions of all
(`E 1 ≤ E n` for `n ≥ 1`), no number of rungs gives more than none (`E n ≤ E 0`), and the first rung helps. Let `k` be
the first rung not worth its cost. Then the court system with `n ≤ K` rungs is justified exactly when
`min k K ≤ n ≤ 1`. Every number above one is beaten by one rung; the floor is the monotone case's. -/
theorem justified_iff_first_best (hp : Lad.Progressive) (hV : 0 < Lad.stake) (hB : 0 < Lad.perRung)
    (h1 : ∀ n ≤ Lad.K, 1 ≤ n → Lad.E 1 ≤ Lad.E n) (h0 : ∀ n ≤ Lad.K, Lad.E n ≤ Lad.E 0)
    (hD : 0 < drop Lad.E 0) {k : ℕ} (hk1 : ∀ j < k, Lad.perRung ≤ Lad.stake * drop Lad.E j)
    (hk2 : Lad.stake * drop Lad.E k < Lad.perRung) {n : ℕ} (hn : n ≤ Lad.K) :
    C.Justified (Lad.lay n) ↔ min k Lad.K ≤ n ∧ n ≤ 1 := by
  constructor
  · intro hj
    have hn1 : n ≤ 1 := by
      by_contra h
      have h1K : 1 ≤ Lad.K := by omega
      exact hj.2 _ (Lad.feasible_lay 1 h1K) (superior_fewer (by omega) hn (h1 n hn (by omega)) hV.le hB)
    refine ⟨?_, hn1⟩
    rcases Nat.lt_or_ge n 1 with h | h
    · obtain rfl : n = 0 := by omega
      by_contra hne
      have hlt : 0 < min k Lad.K := by omega
      rw [lt_min_iff] at hlt
      have h1K : 1 ≤ Lad.K := hlt.2
      have hk := hk1 0 hlt.1
      have hg := Courts.Ladder.reform_gain (Lad := Lad) (Nat.zero_le 1) h1K
      have hb := Courts.Ladder.reform_burden (Lad := Lad) (Nat.zero_le 1) h1K
      refine hj.2 _ (Lad.feasible_lay 1 h1K) ((Lad.reform 0 1 (Nat.zero_le 1) h1K).superior_of_le
        (Courts.Ladder.reform_progressive hp _ h1K)
        (Reform.lowers_of_rates _ (Courts.Ladder.reform_rates _ h1K) (h0 1 h1K) Lad.case_nonneg) ?_ ?_)
      · rw [hg, hb]
        unfold drop at hk
        push_cast
        linarith
      · rw [hg]
        unfold drop at hD
        exact mul_pos hD hV
    · obtain rfl : n = 1 := by omega
      by_contra hne
      have hlt : 1 < min k Lad.K := by omega
      rw [lt_min_iff] at hlt
      have hk := hk1 1 hlt.1
      have h12 := h1 2 (by omega) (by omega)
      unfold drop at hk
      have := mul_le_mul_of_nonneg_left (sub_nonpos.2 h12) hV.le
      rw [mul_zero] at this
      linarith
  · rintro ⟨hkn, hn1⟩
    refine ⟨Lad.feasible_lay n hn, fun l' hl' hsup => ?_⟩
    obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · obtain rfl : m = 0 := by omega
      obtain rfl : n = 1 := by omega
      refine (Lad.reform 0 1 (Nat.zero_le 1) hn).not_superior_back
        (Courts.Ladder.reform_progressive hp _ hn) ?_ hsup
      rw [Courts.Ladder.reform_gain]
      unfold drop at hD
      exact mul_pos hD hV
    · exact Contract.superior_irrefl _ hsup
    · refine (Lad.reform n m hnm.le hm).not_superior ?_ hsup
      rw [Courts.Ladder.reform_gain, Courts.Ladder.reform_burden]
      rcases Nat.lt_or_ge n 1 with h | h
      · obtain rfl : n = 0 := by omega
        have hk0 : k = 0 := by
          rcases le_total k Lad.K with hkK | hkK
          · rw [min_eq_left hkK] at hkn; omega
          · rw [min_eq_right hkK] at hkn; omega
        subst hk0
        have hE1 := h1 m hm (by omega)
        have hmr : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        have e1 := mul_le_mul_of_nonneg_right (show Lad.E 0 - Lad.E m ≤ Lad.E 0 - Lad.E 1 by linarith) hV.le
        have e2 := mul_le_mul_of_nonneg_right hmr hB.le
        unfold drop at hk2
        push_cast
        linarith
      · obtain rfl : n = 1 := by omega
        have hE1 := h1 m hm (by omega)
        have e1 := mul_le_mul_of_nonneg_right (sub_nonpos.2 hE1) hV.le
        rw [zero_mul] at e1
        have h2 : (0 : ℝ) < (m : ℝ) - ((1 : ℕ) : ℝ) := sub_pos.2 (Nat.cast_lt.2 hnm)
        have := mul_pos h2 hB
        linarith

/-- **Where no rung lowers the rate, none is the only justified number** (every chooser): if no number of rungs
gives fewer wrong decisions than none and a rung costs something, the court system with `n ≤ K` rungs is justified
exactly when `n = 0`. -/
theorem justified_iff_none_best (hV : 0 ≤ Lad.stake) (hB : 0 < Lad.perRung)
    (h0 : ∀ n ≤ Lad.K, Lad.E 0 ≤ Lad.E n) {n : ℕ} (hn : n ≤ Lad.K) :
    C.Justified (Lad.lay n) ↔ n = 0 := by
  constructor
  · intro hj
    by_contra hne
    exact hj.2 _ (Lad.feasible_lay 0 (Nat.zero_le _))
      (superior_fewer (Nat.pos_of_ne_zero hne) hn (h0 n hn) hV hB)
  · rintro rfl
    refine ⟨Lad.feasible_lay 0 hn, fun l' hl' hsup => ?_⟩
    obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact Contract.superior_irrefl _ hsup
    · refine (Lad.reform 0 m (Nat.zero_le m) hm).not_superior ?_ hsup
      rw [Courts.Ladder.reform_gain, Courts.Ladder.reform_burden]
      have e1 := mul_le_mul_of_nonneg_right (sub_nonpos.2 (h0 m hm)) hV
      rw [zero_mul] at e1
      have h2 : (0 : ℝ) < (m : ℝ) - ((0 : ℕ) : ℝ) := by
        rw [Nat.cast_zero, sub_zero]; exact_mod_cast hm0
      have := mul_pos h2 hB
      linarith

end Ladder

end Dominance

/-! ## 2. The utilitarian when one rung is best -/

/-- **The first rung not worth its cost is at most the second** when the second rung raises the rate and rungs cost
something. -/
theorem first_le_one {E : ℕ → ℝ} {V B : ℝ} (hV : 0 ≤ V) (hB : 0 < B) (h12 : E 1 ≤ E 2) {k : ℕ}
    (hk1 : ∀ j < k, B ≤ V * drop E j) : k ≤ 1 := by
  by_contra h
  have hk := hk1 1 (by omega)
  unfold drop at hk
  have := mul_le_mul_of_nonneg_left (sub_nonpos.2 h12) hV
  rw [mul_zero] at this
  linarith

/-- **The utilitarian's best number when one rung is best.** With each unit of error costing `V ≥ 0`, each rung
costing `B > 0`, one rung giving the fewest wrong decisions, the total cost `V E n + B n` is least
at `k`, the first rung not worth its cost: one rung if the first is worth its cost, none otherwise. -/
theorem util_best_first {E : ℕ → ℝ} {V B : ℝ} (hV : 0 ≤ V) (hB : 0 < B) (h1 : ∀ n, 1 ≤ n → E 1 ≤ E n)
    {k : ℕ} (hk1 : ∀ j < k, B ≤ V * drop E j) (hk2 : V * drop E k < B) (n : ℕ) :
    V * E k + B * k ≤ V * E n + B * n := by
  have hk := first_le_one hV hB (h1 2 (by norm_num)) hk1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases Nat.lt_or_ge k 1 with h | h
  · obtain rfl : k = 0 := by omega
    unfold drop at hk2
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · have e1 := mul_le_mul_of_nonneg_left (h1 n hn0) hV
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      have e2 := mul_le_mul_of_nonneg_left hn1 hB.le
      push_cast
      nlinarith
  · obtain rfl : k = 1 := by omega
    have hk0 := hk1 0 (by norm_num)
    unfold drop at hk0
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · push_cast
      linarith
    · have e1 := mul_le_mul_of_nonneg_left (h1 n hn0) hV
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      have e2 := mul_le_mul_of_nonneg_left hn1 hB.le
      push_cast
      linarith

/-- **Two or more rungs are a strict loss for the utilitarian** when one rung is best. -/
theorem util_best_first_lt {E : ℕ → ℝ} {V B : ℝ} (hV : 0 ≤ V) (hB : 0 < B) (h1 : ∀ n, 1 ≤ n → E 1 ≤ E n)
    {k : ℕ} (hk1 : ∀ j < k, B ≤ V * drop E j) (hk2 : V * drop E k < B) {n : ℕ}
    (hn : 2 ≤ n) : V * E k + B * k < V * E n + B * n := by
  have h := util_best_first hV hB h1 hk1 hk2 1
  have e1 := mul_le_mul_of_nonneg_left (h1 n (by omega)) hV
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have e2 := mul_lt_mul_of_pos_left hn1 hB
  push_cast at h
  linarith

/-! ## 3. Appeals that over-correct: `r + e' ≥ 1` -/

variable {e r e' : ℝ}

/-- Powers of a number in `[-1, 0]` stay at or below one, and from the first on at or above the number itself. -/
theorem pow_bounds {ρ : ℝ} (h1 : -1 ≤ ρ) (h0 : ρ ≤ 0) (n : ℕ) : ρ ^ n ≤ 1 ∧ (1 ≤ n → ρ ≤ ρ ^ n) := by
  have ha : |ρ| ≤ 1 := by rw [abs_of_nonpos h0]; linarith
  have hb := abs_nonneg ρ
  refine ⟨(le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ hb ha), fun hn => ?_⟩
  have h2 : |ρ ^ n| ≤ |ρ| := by rw [abs_pow]; exact pow_le_of_le_one hb ha (by omega)
  have h3 := neg_abs_le (ρ ^ n)
  rw [abs_of_nonpos h0] at h2
  linarith

/-- The gap between the first-instance rate and the level `e' / (r + e')` is the first layer's value divided by
`r + e'`. -/
theorem gap_eq (h : r + e' ≠ 0) : e - e' / (r + e') = (e * r - (1 - e) * e') / (r + e') := by
  field_simp
  ring

/-- **Bounds in the over-correcting case.** If `-1 ≤ 1 - r - e' ≤ 0` (that is `1 ≤ r + e' ≤ 2`) and the first layer
does not raise the rate, no number of layers gives more wrong decisions than none, and one layer gives the fewest. -/
theorem errAfter_osc_bounds (hρ1 : -1 ≤ 1 - r - e') (hρ0 : 1 - r - e' ≤ 0) (hD : 0 ≤ e * r - (1 - e) * e')
    (n : ℕ) : errAfter e r e' n ≤ errAfter e r e' 0 ∧ (1 ≤ n → errAfter e r e' 1 ≤ errAfter e r e' n) := by
  have hs : r + e' ≠ 0 := by intro h; linarith
  have hpos : 0 < r + e' := by linarith
  have hδ : 0 ≤ e - e' / (r + e') := by rw [gap_eq hs]; exact div_nonneg hD hpos.le
  obtain ⟨p1, p2⟩ := pow_bounds hρ1 hρ0 n
  rw [errAfter_eq hs n, errAfter_eq hs 0, errAfter_eq hs 1, pow_zero, pow_one]
  refine ⟨?_, fun hn => ?_⟩
  · have := mul_le_mul_of_nonneg_right p1 hδ
    linarith
  · have := mul_le_mul_of_nonneg_right (p2 hn) hδ
    linarith

/-- **Where the first layer does not help, no number of layers helps** in the over-correcting case: no number of
layers gives fewer wrong decisions than none. -/
theorem errAfter_osc_none (hρ1 : -1 ≤ 1 - r - e') (hρ0 : 1 - r - e' ≤ 0) (hD : e * r - (1 - e) * e' ≤ 0)
    (n : ℕ) : errAfter e r e' 0 ≤ errAfter e r e' n := by
  have hs : r + e' ≠ 0 := by intro h; linarith
  have hpos : 0 < r + e' := by linarith
  have hδ : e - e' / (r + e') ≤ 0 := by rw [gap_eq hs]; exact div_nonpos_of_nonpos_of_nonneg hD hpos.le
  rw [errAfter_eq hs n, errAfter_eq hs 0, pow_zero]
  have := mul_le_mul_of_nonpos_right (pow_bounds hρ1 hρ0 n).1 hδ
  linarith

/-- **Article K15(4)(b): the rate alternates around the level.** Where `r + e' > 1` and the first instance errs
more often than the level `e' / (r + e')` (equivalently, the first layer helps), an even number of layers leaves the
rate above the level and an odd number brings it below. -/
theorem errAfter_alternates (hρ : 1 - r - e' < 0) (hD : 0 < e * r - (1 - e) * e') (j : ℕ) :
    e' / (r + e') < errAfter e r e' (2 * j) ∧ errAfter e r e' (2 * j + 1) < e' / (r + e') := by
  have hs : r + e' ≠ 0 := by intro h; linarith
  have hpos : 0 < r + e' := by linarith
  have hδ : 0 < e - e' / (r + e') := by rw [gap_eq hs]; exact div_pos hD hpos
  have hsq : 0 < (1 - r - e') ^ 2 := by rw [sq]; exact mul_pos_of_neg_of_neg hρ hρ
  rw [errAfter_eq hs, errAfter_eq hs, show (1 - r - e') ^ (2 * j + 1) = ((1 - r - e') ^ 2) ^ j * (1 - r - e') by
    rw [pow_succ, pow_mul], show (1 - r - e') ^ (2 * j) = ((1 - r - e') ^ 2) ^ j from pow_mul _ _ _]
  refine ⟨by have := mul_pos (pow_pos hsq j) hδ; linarith, ?_⟩
  have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos hsq j) hρ) hδ
  linarith

/-- **Article K15(4)(b): the layers' values alternate in sign.** Where `r + e' > 1` and the first layer helps, the
first, third, fifth ... layer lowers the rate and the second, fourth ... raises it: `Δ[2j] > 0 > Δ[2j+1]`. -/
theorem drop_errAfter_alternates (hρ : 1 - r - e' < 0) (hD : 0 < e * r - (1 - e) * e') (j : ℕ) :
    0 < drop (errAfter e r e') (2 * j) ∧ drop (errAfter e r e') (2 * j + 1) < 0 := by
  have hsq : 0 < (1 - r - e') ^ 2 := by rw [sq]; exact mul_pos_of_neg_of_neg hρ hρ
  rw [drop_errAfter, drop_errAfter, show (1 - r - e') ^ (2 * j + 1) = ((1 - r - e') ^ 2) ^ j * (1 - r - e') by
    rw [pow_succ, pow_mul], show (1 - r - e') ^ (2 * j) = ((1 - r - e') ^ 2) ^ j from pow_mul _ _ _]
  exact ⟨mul_pos hD (pow_pos hsq j), mul_neg_of_pos_of_neg hD (mul_neg_of_pos_of_neg (pow_pos hsq j) hρ)⟩

/-- **The rate tends to the level** `e' / (r + e')` whenever `|1 - r - e'| < 1`, in either case of Article K15(4). -/
theorem errAfter_tendsto (hρ : |1 - r - e'| < 1) :
    Filter.Tendsto (errAfter e r e') Filter.atTop (nhds (e' / (r + e'))) := by
  have hs : r + e' ≠ 0 := by
    intro h
    rw [show 1 - r - e' = 1 - (r + e') by ring, h, sub_zero, abs_one] at hρ
    exact lt_irrefl _ hρ
  have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hρ).mul_const (e - e' / (r + e'))
  rw [zero_mul] at h
  have h2 := h.const_add (e' / (r + e'))
  rw [add_zero] at h2
  refine h2.congr fun n => ?_
  rw [errAfter_eq hs n]

/-- **Article K15(4)(a): the floor.** Where `0 < 1 - r - e' < 1` and the first layer lowers the rate, the rate falls
with every layer, stays above `e' / (r + e')` (the errors review itself makes) whatever the number of layers, and
tends to it. -/
theorem errAfter_floor (hρ0 : 0 < 1 - r - e') (hρ1 : 1 - r - e' < 1) (hD : 0 < e * r - (1 - e) * e') :
    StrictAnti (errAfter e r e') ∧ (∀ n, e' / (r + e') < errAfter e r e' n) ∧
      Filter.Tendsto (errAfter e r e') Filter.atTop (nhds (e' / (r + e'))) := by
  have hpos : 0 < r + e' := by linarith
  have hs : r + e' ≠ 0 := hpos.ne'
  have hδ : 0 < e - e' / (r + e') := by rw [gap_eq hs]; exact div_pos hD hpos
  refine ⟨errAfter_strictAnti hD hρ0, fun n => ?_, errAfter_tendsto (by rw [abs_of_pos hρ0]; exact hρ1)⟩
  rw [errAfter_eq hs n]
  have := mul_pos (pow_pos hρ0 n) hδ
  linarith

/-- In the over-correcting case the first layer not worth its cost is the first or the second. -/
theorem exists_first_osc {V B : ℝ} (hV : 0 ≤ V) (hB : 0 < B) (hρ0 : 1 - r - e' ≤ 0)
    (hD : 0 ≤ e * r - (1 - e) * e') :
    ∃ k ≤ 1, (∀ j < k, B ≤ V * drop (errAfter e r e') j) ∧ V * drop (errAfter e r e') k < B := by
  obtain ⟨k, hk1, hk2⟩ := exists_first (g := fun j => V * drop (errAfter e r e') j) (B := B) ⟨1, by
    show V * drop (errAfter e r e') 1 < B
    rw [drop_errAfter, pow_one]
    have := mul_nonpos_iff.2 (Or.inl ⟨hD, hρ0⟩)
    have := mul_nonpos_iff.2 (Or.inl ⟨hV, this⟩)
    linarith⟩
  refine ⟨k, ?_, hk1, hk2⟩
  by_contra h
  have := hk1 1 (by omega)
  rw [drop_errAfter, pow_one] at this
  have h1 := mul_nonpos_iff.2 (Or.inl ⟨hD, hρ0⟩)
  have h2 := mul_nonpos_iff.2 (Or.inl ⟨hV, h1⟩)
  linarith

/-- **Article K15(4)(b): the veil's number of layers where review over-corrects, for every chooser.** In a ladder
whose rate of wrong decisions is the appeal recursion, with `1 ≤ r + e' ≤ 2` (`-1 ≤ 1 - r - e' ≤ 0`), the first layer
helping strictly, progressive funding, something at stake and each layer costing something, the first layer not worth
its cost is `k ≤ 1`, and the court system with `n ≤ K` layers is justified exactly when `min k K ≤ n ≤ 1`. The rule
of Article K15(1) still gives the floor; the ceiling is one layer, not `K`. -/
theorem appeal_layers_oscillating (Lad : Courts.Ladder C) (hE : Lad.E = errAfter e r e') (hp : Lad.Progressive)
    (hD : 0 < e * r - (1 - e) * e') (hρ1 : -1 ≤ 1 - r - e') (hρ0 : 1 - r - e' ≤ 0) (hV : 0 < Lad.stake)
    (hB : 0 < Lad.perRung) :
    ∃ k ≤ 1, (∀ j < k, Lad.perRung ≤ Lad.stake * drop (errAfter e r e') j) ∧
      Lad.stake * drop (errAfter e r e') k < Lad.perRung ∧
      ∀ n ≤ Lad.K, (C.Justified (Lad.lay n) ↔ min k Lad.K ≤ n ∧ n ≤ 1) := by
  obtain ⟨k, hk, hk1, hk2⟩ := exists_first_osc hV.le hB hρ0 hD.le
  refine ⟨k, hk, hk1, hk2, fun n hn => ?_⟩
  have hb := errAfter_osc_bounds hρ1 hρ0 hD.le
  refine Ladder.justified_iff_first_best hp hV hB (fun m _ hm => by rw [hE]; exact (hb m).2 hm)
    (fun m _ => by rw [hE]; exact (hb m).1) (by rw [hE, drop_errAfter_zero]; exact hD)
    (by rw [hE]; exact hk1) (by rw [hE]; exact hk2) hn

/-- **Article K15(4)(b), explicitly.** Under the premises of `appeal_layers_oscillating`, with at least one layer
feasible: one layer is always justified; no layer is justified as well exactly when the first layer's value times the
stake is less than a layer's cost; two or more layers are never justified. -/
theorem appeal_layers_oscillating_iff (Lad : Courts.Ladder C) (hE : Lad.E = errAfter e r e')
    (hp : Lad.Progressive) (hD : 0 < e * r - (1 - e) * e') (hρ1 : -1 ≤ 1 - r - e') (hρ0 : 1 - r - e' ≤ 0)
    (hV : 0 < Lad.stake) (hB : 0 < Lad.perRung) (hK : 1 ≤ Lad.K) {n : ℕ} (hn : n ≤ Lad.K) :
    C.Justified (Lad.lay n) ↔ n = 1 ∨ (n = 0 ∧ Lad.stake * (e * r - (1 - e) * e') < Lad.perRung) := by
  obtain ⟨k, hk, hk1, hk2, hj⟩ := appeal_layers_oscillating Lad hE hp hD hρ1 hρ0 hV hB
  rw [hj n hn]
  rcases Nat.lt_or_ge k 1 with h | h
  · obtain rfl : k = 0 := by omega
    rw [drop_errAfter_zero] at hk2
    constructor
    · rintro ⟨-, h2⟩
      rcases Nat.lt_or_ge n 1 with h3 | h3
      · exact Or.inr ⟨by omega, hk2⟩
      · exact Or.inl (by omega)
    · rintro (rfl | ⟨rfl, -⟩) <;> exact ⟨by simp, by norm_num⟩
  · obtain rfl : k = 1 := by omega
    have := hk1 0 (by norm_num)
    rw [drop_errAfter_zero] at this
    rw [min_eq_left hK]
    constructor
    · rintro ⟨h1, h2⟩; left; omega
    · rintro (rfl | ⟨rfl, h⟩)
      · exact ⟨le_rfl, le_rfl⟩
      · linarith

/-- **Where review over-corrects and the first layer does not help, no review is the only justified number**
(every chooser, whoever pays): with `1 ≤ r + e' ≤ 2`, `e r ≤ (1 - e) e'`, and layers costing something. -/
theorem appeal_none_oscillating (Lad : Courts.Ladder C) (hE : Lad.E = errAfter e r e')
    (hD : e * r - (1 - e) * e' ≤ 0) (hρ1 : -1 ≤ 1 - r - e') (hρ0 : 1 - r - e' ≤ 0) (hV : 0 ≤ Lad.stake)
    (hB : 0 < Lad.perRung) {n : ℕ} (hn : n ≤ Lad.K) : C.Justified (Lad.lay n) ↔ n = 0 :=
  Ladder.justified_iff_none_best hV hB (fun m _ => by rw [hE]; exact errAfter_osc_none hρ1 hρ0 hD m) hn

/-- **The utilitarian's number where review over-corrects.** With `1 ≤ r + e' ≤ 2` and the first layer not raising
the rate, the total cost `V E n + B n` is least at the first layer not worth its cost (`k ≤ 1`), and every number of
two or more layers is strictly worse. -/
theorem util_best_oscillating {V B : ℝ} (hV : 0 ≤ V) (hB : 0 < B) (hρ1 : -1 ≤ 1 - r - e') (hρ0 : 1 - r - e' ≤ 0)
    (hD : 0 ≤ e * r - (1 - e) * e') :
    ∃ k ≤ 1, (∀ j < k, B ≤ V * drop (errAfter e r e') j) ∧ V * drop (errAfter e r e') k < B ∧
      (∀ n, V * errAfter e r e' k + B * k ≤ V * errAfter e r e' n + B * n) ∧
      ∀ n, 2 ≤ n → V * errAfter e r e' k + B * k < V * errAfter e r e' n + B * n := by
  obtain ⟨k, hk, hk1, hk2⟩ := exists_first_osc hV hB hρ0 hD
  have hb := errAfter_osc_bounds hρ1 hρ0 hD
  exact ⟨k, hk, hk1, hk2, util_best_first hV hB (fun n hn => (hb n).2 hn) hk1 hk2,
    fun n hn => util_best_first_lt hV hB (fun n hn => (hb n).2 hn) hk1 hk2 hn⟩

/-! ## 4. The model: `e = 2/5`, `r = 9/10`, `e' = 1/5` -/

/-- The numbers of the example: the level is `2/11`; no layer `2/5`, one `4/25` (below the level), two `23/125`
(above it); the first layer is worth `6/25`, the second `-3/125`. -/
theorem example_numbers :
    (1 / 5 : ℝ) / (9 / 10 + 1 / 5) = 2 / 11 ∧ errAfter (2 / 5 : ℝ) (9 / 10) (1 / 5) 0 = 2 / 5 ∧
      errAfter (2 / 5 : ℝ) (9 / 10) (1 / 5) 1 = 4 / 25 ∧ errAfter (2 / 5 : ℝ) (9 / 10) (1 / 5) 2 = 23 / 125 ∧
      (4 / 25 : ℝ) < 2 / 11 ∧ (2 / 11 : ℝ) < 23 / 125 ∧
      drop (errAfter (2 / 5 : ℝ) (9 / 10) (1 / 5)) 0 = 6 / 25 ∧
      drop (errAfter (2 / 5 : ℝ) (9 / 10) (1 / 5)) 1 = -3 / 125 := by
  refine ⟨by norm_num, rfl, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩ <;>
    norm_num [drop, errAfter]

section Model

open Classical

/-- The luck of a case in the model: chances 4/25, 3/125, 27/125, 3/5. -/
noncomputable def luckO : Fin 4 → ℝ := ![4 / 25, 3 / 125, 27 / 125, 3 / 5]

theorem luckO_pos (z : Fin 4) : 0 < luckO z := by fin_cases z <;> norm_num [luckO]

/-- With `m` layers of review the case of luck `z` is decided wrongly when `z = 0` (always), `z = 1` (unless there is
exactly one layer) or `z = 2` (only with no layer). -/
def wrongO (m : ℕ) (z : Fin 4) : Prop := (z : ℕ) = 0 ∨ ((z : ℕ) = 1 ∧ m ≠ 1) ∨ ((z : ℕ) = 2 ∧ m = 0)

/-- Suffering in the model: the litigant `0` suffers `1`, and `1` more when its case goes wrong; the taxpayer `1`
pays `τ` per layer. -/
noncomputable def σO (τ : ℝ) (m : ℕ) (s : Fin 2 × Fin 4) (b : Fin 2) : ℝ :=
  if b = 0 then 1 + (if wrongO m s.2 then 1 else 0) else m * τ

theorem σO_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) (s : Fin 2 × Fin 4) (b : Fin 2) : 0 ≤ σO τ m s b := by
  unfold σO
  split_ifs <;> positivity

/-- The over-correcting appeal model: zero, one or two layers of review are feasible. Every axiom holds (`court`). -/
noncomputable abbrev CO (τ : ℝ) (hτ : 0 ≤ τ) : Contract two :=
  court 3 luckO luckO_pos ℕ {m | m ≤ 2} (σO τ) (σO_nonneg hτ)

theorem mass_CO {τ : ℝ} {hτ : 0 ≤ τ} {m : ℕ} (hm : m ≤ 2) (b : Fin 2) :
    mass (CO τ hτ) (fun s _ => wrongO m s.2) b = errAfter (2 / 5) (9 / 10) (1 / 5) m := by
  interval_cases m <;>
    simp [mass, Fintype.sum_prod_type, Fin.sum_univ_four, luckO, wrongO, errAfter] <;> norm_num

theorem total_CO {τ : ℝ} {hτ : 0 ≤ τ} (x : ℝ) : ∑ s ∈ (CO τ hτ).states, (CO τ hτ).prob s * x = x := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_four, luckO]
  ring

/-- The ladder of the model: its rate of wrong decisions is the appeal recursion with `e = 2/5`, `r = 9/10`,
`e' = 1/5`. -/
noncomputable def LO (τ : ℝ) (hτ : 0 ≤ τ) : Courts.Ladder (CO τ hτ) where
  lay m := m
  K := 2
  feasible_lay _ hm := hm
  only_lay l hl := ⟨l, hl, rfl⟩
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  case _ := 1
  case_nonneg _ _ := zero_le_one
  E := errAfter (2 / 5) (9 / 10) (1 / 5)
  wrong m s _ := wrongO m s.2
  wrong_mass m hm b _ := (mass_CO hm b).trans (mul_one _).symm
  party m _ s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σO τ m s 0 = _
    simp only [σO]
    split_ifs <;> norm_num at *
  tax _ _ := τ
  tax_nonneg _ _ := hτ
  payer m _ s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σO τ m s 1 = -σO τ 0 s 1 - m * τ
    simp [σO]
  other _ _ _ _ hb hj := (not_mem01 hb hj).elim

theorem LO_progressive {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2) : (LO τ hτ).Progressive := by
  intro s j hj
  rw [Finset.mem_singleton.1 hj]
  show (-1 : ℝ) ≤ -σO τ 2 s 1
  simp only [σO]
  norm_num
  linarith

theorem LO_stake {τ : ℝ} (hτ : 0 ≤ τ) : (LO τ hτ).stake = 1 := by
  simp [Courts.Ladder.stake, LO]

theorem LO_perRung {τ : ℝ} (hτ : 0 ≤ τ) : (LO τ hτ).perRung = τ := by
  unfold Courts.Ladder.perRung
  rw [show (LO τ hτ).payers = {1} from rfl, Finset.sum_singleton]
  show 1 * _ = τ
  rw [one_mul]
  exact total_CO τ

/-- **The over-correcting model, every chooser.** With `e = 2/5`, `r = 9/10`, `e' = 1/5`, zero, one or two layers
feasible, a wrong decision costing the litigant `1` and a layer costing the taxpayer `τ` (`0 < τ ≤ 1/2`), the
justified numbers of layers are exactly one, and also none when `τ > 6/25`, the first layer's value. Two layers are
never justified. -/
theorem model_osc_layers {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 2) {n : ℕ} (hn : n ≤ 2) :
    (CO τ hτ.le).Justified n ↔ n = 1 ∨ (n = 0 ∧ 6 / 25 < τ) := by
  have h := appeal_layers_oscillating_iff (LO τ hτ.le) rfl (LO_progressive hτ.le hτ1) (by norm_num) (by norm_num)
    (by norm_num) (by rw [LO_stake]; norm_num) (by rw [LO_perRung]; exact hτ) (by show 1 ≤ 2; norm_num) hn
  rw [LO_stake, LO_perRung] at h
  refine h.trans ?_
  norm_num

/-- In the model with layers costing `1/8`: exactly one layer is justified. -/
theorem model_osc_cheap {n : ℕ} (hn : n ≤ 2) : (CO (1 / 8) (by norm_num)).Justified n ↔ n = 1 := by
  rw [model_osc_layers (by norm_num) (by norm_num) hn]
  norm_num

/-- In the model with layers costing `1/4`: none or one layer is justified, two not. -/
theorem model_osc_dear {n : ℕ} (hn : n ≤ 2) : (CO (1 / 4) (by norm_num)).Justified n ↔ n ≤ 1 := by
  rw [model_osc_layers (by norm_num) (by norm_num) hn]
  norm_num
  omega

end Model


end Lex.AppealsOscillating
