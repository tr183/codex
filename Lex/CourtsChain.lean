/-
Lex.CourtsChain: chains of review whose levels differ (full review, review of the cases appealed, a summary level that
confirms or remits), their costs, and the veil's choice among them (Constitution Article 12a(2); Chapter 2, Articles
K9(1a), K9(2), K10(1a), K10(3)).

`Lex.Courts` and `Lex.AppealsOscillating` treat a chain in which every layer reviews every case with the same rates.
This module adds:

1. Review that hurts (Article K10(3)). With `D = e r - (1 - e) e'` (the first layer's fall in wrong decisions) and
   `ρ = 1 - r - e'`, the rate after `n` layers is `e - D (1 + ρ + ... + ρⁿ⁻¹)` (`errAfter_eq_geom`). No number of
   layers gives fewer wrong decisions than none exactly when `D ≤ 0` and, unless `D = 0`, `ρ ≥ -1`
   (`errAfter_never_below_iff`); `ρ ≥ -1` holds whenever `r` and `e'` are chances. Where `D < 0` and `ρ > -1`,
   every positive number of layers is strictly worse than none (`errAfter_harm_lt`), and where moreover `ρ > 0`
   each layer is worse than the one before (`errAfter_strictMono_of_harm`). The veil, every chooser: no review is the
   only justified number (`appeal_none_of_harm`, `appeal_none_of_harm_rates`). With the theorems of `Lex.Courts` and
   `Lex.AppealsOscillating`, every sign of `D` and `ρ` is covered.

2. Stages (Articles K9(1a), K10(1a)). A stage maps the chance `x` that the decision entering it is wrong to
   `x (1 - r) + (1 - x) e'`, at an expected cost `c₀ + c₁ x`. Three kinds of level are stages:
   - full review of every case (`Stage.full`), the layer of `Lex.Courts` (`errAfter_eq_chain`);
   - review of the cases appealed (`Stage.selected`): a wrong decision is appealed with chance `aw`, a right one with
     chance `ar`; it is full review with the rates `aw r` and `ar e'` (`Stage.selected_apply`);
   - a summary level that confirms or remits (`Stage.remand`): it remits a wrong decision with chance `rs` and a right
     one with chance `es`, and the remitted case is decided anew, wrongly with chance `e₀`. It is full review with the
     rates `rs (1 - e₀)` and `es e₀` (`Stage.remand_apply`): it lowers the error exactly when
     `x rs (1 - e₀) > (1 - x) es e₀` (`Stage.remand_lowers_iff`). Where the new decision is sent back to the same level
     until it is confirmed, the same holds with `e₀` replaced by the chance that the repeated procedure ends wrong
     (`Stage.remandLoop`, `Stage.loopErr_step`, `Stage.loopErr_unique`).
   A stage lowers the error exactly when the error entering it is above its own level `e' / (r + e')`
   (`Stage.apply_lt_iff`); below that level it raises it (`Stage.lt_apply_iff`, and `summary_can_raise`).
   In a chain, adding a stage changes the final error by its own change times the product of the later stages'
   slopes `1 - r - e'` (`insert_err`), and the later stages' costs by a known multiple (`insert_cost`): a stage that
   helps where it sits lowers the final error when the later slopes multiply to a positive number
   (`insert_lowers_iff_of_pos`), and raises it when they multiply to a negative one, as below a level that
   over-corrects (`insert_lowers_iff_of_neg`; `insert_raises_example`).

3. Policies (`PolicyLadder`). The feasible laws are any family of procedures `π`, each with its rate of wrong decisions
   `E π` and its cost `cost π`, charged to payers (`tax` per unit of cost, state by state). Under progressive funding,
   with something at stake and cost charged: one procedure is superior to another exactly when it is cheaper and no
   worse, or no cheaper, strictly more accurate and its extra cost at most the fall in wrong decisions times the stake
   (`PolicyLadder.superior_iff`); the justified procedures are exactly those that no cheaper procedure matches in
   accuracy and that no dearer procedure improves on by at least its extra cost (`PolicyLadder.justified_iff`).
   A justified procedure exists whenever there are finitely many (`PolicyLadder.exists_justified`); the utilitarian's
   best, taken the most accurate among ties, is justified (`PolicyLadder.justified_of_util_best`). Two procedures,
   one with an extra stage that costs something: the one with the stage is justified exactly when the stage lowers the
   final error, and the one without exactly when the fall is worth less than the extra cost (`PolicyLadder.two_justified`,
   `PolicyLadder.add_stage_justified`). The ladder of `Lex.Courts` is such a family (`LadderPolicy.toPolicy`), which
   gives one exact theorem for any rates of error, with no monotonicity assumed (`LadderPolicy.justified_iff_rates`):
   `n` rungs are justified exactly when every fewer rungs err strictly more and every more rungs that err less improve
   by less than their extra cost. The floor theorems of `Lex.Courts`, `Lex.AppealsOscillating` and
   `Lex.CorrelatedBenches` are cases of it.

4. The costed appeal chain (`chain_model`). Two levels above the first instance, each reviewing in full or deciding
   summarily (confirm or remit): four procedures FF, FS, SF, SS, every level open in each. In a two-individual court
   model in which every axiom holds, with full review over-correcting (`r = 9/10`, `e' = 1/5`), only FS (full review
   at the first level, a summary level above) is justified (`chain_model_justified`): FF and SF are beaten by FS
   (cheaper and more accurate), and SS, the cheapest, is beaten by FS (its extra cost is below the fall in wrong
   decisions).

What is not modelled: a remand that sends a case more than one level down, delay, the effect of costs on a losing
appellant on who appeals (Article 12a(3)), and interim effect (Article 12a(4)). The rates and costs of a procedure are
inputs: the module derives the veil's choice from them, not them.
-/
import Lex.AppealsOscillating

open Finset

namespace Lex.CourtsChain

open Lex.Courts

variable {W : World} {C : Contract W}

/-! ## 1. Review that hurts at every layer -/

section Harm

variable {e r e' : ℝ}

/-- **The rate after `n` layers, as a geometric sum.** With `D = e r - (1 - e) e'` and `ρ = 1 - r - e'`, the rate of
wrong decisions after `n` layers of review is `e - D (1 + ρ + ... + ρⁿ⁻¹)`, whatever the rates. -/
theorem errAfter_eq_geom (n : ℕ) :
    errAfter e r e' n = e - (e * r - (1 - e) * e') * ∑ i ∈ range n, (1 - r - e') ^ i := by
  induction n with
  | zero => simp [errAfter]
  | succ n ih =>
    have h := drop_errAfter (e := e) (r := r) (e' := e') n
    unfold drop at h
    rw [sum_range_succ]
    linear_combination ih - h

/-- A geometric sum of a ratio at least `-1` is never negative. -/
theorem geom_nonneg {ρ : ℝ} (hρ : -1 ≤ ρ) (n : ℕ) : 0 ≤ ∑ i ∈ range n, ρ ^ i := by
  rcases le_or_gt 0 ρ with h0 | h0
  · exact sum_nonneg fun i _ => pow_nonneg h0 i
  · have h := mul_neg_geom_sum ρ n
    have h1 := (AppealsOscillating.pow_bounds hρ h0.le n).1
    by_contra hneg
    have := mul_neg_of_pos_of_neg (show 0 < 1 - ρ by linarith) (not_le.1 hneg)
    linarith

/-- A geometric sum of one or more terms of a ratio above `-1` is positive. -/
theorem geom_pos {ρ : ℝ} (hρ : -1 < ρ) {n : ℕ} (hn : 1 ≤ n) : 0 < ∑ i ∈ range n, ρ ^ i := by
  rcases le_or_gt 0 ρ with h0 | h0
  · have := single_le_sum (f := fun i => ρ ^ i) (fun i _ => pow_nonneg h0 i) (mem_range.2 (show 0 < n by omega))
    simp only [pow_zero] at this
    linarith
  · have h := mul_neg_geom_sum ρ n
    have ha : |ρ| < 1 := by rw [abs_of_neg h0]; linarith
    have h1 : ρ ^ n < 1 :=
      lt_of_le_of_lt (le_abs_self _) (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg ρ) ha (by omega))
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - ρ by linarith) (not_lt.1 hneg)
    linarith

/-- **Article K10(3): when no number of layers helps, exactly.** No number of layers of review gives fewer wrong
decisions than none if and only if the first layer does not lower the rate (`e r ≤ (1 - e) e'`) and, unless it leaves
the rate unchanged, `1 - r - e' ≥ -1` (true whenever `r` and `e'` are chances). Where `1 - r - e' < -1` and the first
layer raises the rate, two layers lower it. -/
theorem errAfter_never_below_iff :
    (∀ n, errAfter e r e' 0 ≤ errAfter e r e' n) ↔
      e * r - (1 - e) * e' ≤ 0 ∧ (e * r - (1 - e) * e' = 0 ∨ -1 ≤ 1 - r - e') := by
  constructor
  · intro h
    have h1 := h 1
    have h2 := h 2
    rw [errAfter_eq_geom 1] at h1
    rw [errAfter_eq_geom 2] at h2
    simp only [errAfter, sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add] at h1 h2
    have hD : e * r - (1 - e) * e' ≤ 0 := by linarith
    refine ⟨hD, ?_⟩
    rcases hD.lt_or_eq with hlt | heq
    · right
      by_contra hρ
      have := mul_pos_of_neg_of_neg hlt (show 1 + (1 - r - e') < 0 by linarith)
      linarith
    · exact Or.inl heq
  · rintro ⟨hD, h | hρ⟩ n
    · rw [errAfter_eq_geom n, h, zero_mul, sub_zero]; rfl
    · rw [errAfter_eq_geom n]
      have := mul_nonpos_of_nonpos_of_nonneg hD (geom_nonneg hρ n)
      show e ≤ _
      linarith

/-- **Article K10(3): review that makes more errors than it catches hurts at every number of layers.** Where
`e r < (1 - e) e'` and `1 - r - e' > -1`, every positive number of layers gives strictly more wrong decisions than
none. -/
theorem errAfter_harm_lt (hD : e * r - (1 - e) * e' < 0) (hρ : -1 < 1 - r - e') {n : ℕ} (hn : 1 ≤ n) :
    errAfter e r e' 0 < errAfter e r e' n := by
  rw [errAfter_eq_geom n]
  have := mul_neg_of_neg_of_pos hD (geom_pos hρ hn)
  show e < _
  linarith

/-- **Article K10(3): where review hurts and `0 < 1 - r - e'`, each layer is worse than the one before.** -/
theorem errAfter_strictMono_of_harm (hD : e * r - (1 - e) * e' < 0) (hρ : 0 < 1 - r - e') :
    StrictMono (errAfter e r e') := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have h := drop_errAfter (e := e) (r := r) (e' := e') n
  unfold drop at h
  have := mul_neg_of_neg_of_pos hD (pow_pos hρ n)
  linarith

/-- **Article K10(3), the veil, every chooser: where the first layer does not lower errors, no review is the only
justified number of full layers** (whoever pays), whenever `1 - r - e' ≥ -1` and a layer costs something. This
covers the case `0 ≤ 1 - r - e' < 1` that `AppealsOscillating.appeal_none_oscillating` leaves out. -/
theorem appeal_none_of_harm (Lad : Courts.Ladder C) (hE : Lad.E = errAfter e r e')
    (hD : e * r - (1 - e) * e' ≤ 0) (hρ : -1 ≤ 1 - r - e') (hV : 0 ≤ Lad.stake) (hB : 0 < Lad.perRung)
    {n : ℕ} (hn : n ≤ Lad.K) : C.Justified (Lad.lay n) ↔ n = 0 :=
  AppealsOscillating.Ladder.justified_iff_none_best hV hB
    (fun m _ => by rw [hE]; exact errAfter_never_below_iff.2 ⟨hD, Or.inr hρ⟩ m) hn

/-- **The same, for rates that are chances** (`r ≤ 1`, `e' ≤ 1`): where the first layer does not lower errors, no
review is the only justified number of full layers. -/
theorem appeal_none_of_harm_rates (Lad : Courts.Ladder C) (hE : Lad.E = errAfter e r e')
    (hD : e * r - (1 - e) * e' ≤ 0) (hr : r ≤ 1) (he' : e' ≤ 1) (hV : 0 ≤ Lad.stake) (hB : 0 < Lad.perRung)
    {n : ℕ} (hn : n ≤ Lad.K) : C.Justified (Lad.lay n) ↔ n = 0 :=
  appeal_none_of_harm Lad hE hD (by linarith) hV hB hn

end Harm

/-! ## 2. Stages: levels that differ -/

/-- **A stage of review.** A wrong decision entering the stage leaves it right with chance `r`; a right decision
leaves it wrong with chance `e'`; the stage's expected cost per case is `c₀ + c₁ x`, `x` the chance that the decision
entering it is wrong. -/
structure Stage where
  r : ℝ
  e' : ℝ
  c₀ : ℝ
  c₁ : ℝ

namespace Stage

variable (S : Stage) {x y : ℝ}

/-- The chance that the decision leaving the stage is wrong. -/
def apply (x : ℝ) : ℝ := x * (1 - S.r) + (1 - x) * S.e'

/-- The stage's slope: how a change in the error entering it carries through. -/
def slope : ℝ := 1 - S.r - S.e'

/-- The stage's expected cost per case. -/
def cost (x : ℝ) : ℝ := S.c₀ + S.c₁ * x

theorem apply_eq (x : ℝ) : S.apply x = S.e' + S.slope * x := by unfold apply slope; ring

/-- **What a stage is worth**: it lowers the error by `x r - (1 - x) e'`, the errors it corrects less those it makes. -/
theorem sub_apply (x : ℝ) : x - S.apply x = x * S.r - (1 - x) * S.e' := by unfold apply; ring

/-- The change a stage makes is `r + e'` times the distance of the error entering it from the stage's level
`e' / (r + e')`. -/
theorem sub_apply_level (h : S.r + S.e' ≠ 0) (x : ℝ) :
    x - S.apply x = (S.r + S.e') * (x - S.e' / (S.r + S.e')) := by
  rw [sub_apply]
  field_simp
  ring

/-- **A stage lowers the error exactly when the error entering it is above the stage's level** `e' / (r + e')`. -/
theorem apply_lt_iff (h : 0 < S.r + S.e') : S.apply x < x ↔ S.e' / (S.r + S.e') < x := by
  have := S.sub_apply_level h.ne' x
  constructor
  · intro hx
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.2 (not_lt.1 hc))
    linarith
  · intro hx
    have := mul_pos h (sub_pos.2 hx)
    linarith

/-- **A stage raises the error exactly when the error entering it is below the stage's level.** -/
theorem lt_apply_iff (h : 0 < S.r + S.e') : x < S.apply x ↔ x < S.e' / (S.r + S.e') := by
  have := S.sub_apply_level h.ne' x
  constructor
  · intro hx
    by_contra hc
    have := mul_nonneg h.le (sub_nonneg.2 (not_lt.1 hc))
    linarith
  · intro hx
    have := mul_neg_of_pos_of_neg h (sub_neg.2 hx)
    linarith

/-- **Full review** of every case, at cost `c` per case: the layer of `Lex.Courts`. -/
def full (r e' c : ℝ) : Stage := ⟨r, e', c, 0⟩

/-- **Review of the cases appealed.** A wrong decision is appealed with chance `aw`, a right one with chance `ar`; an
appealed case is reviewed in full (catch chance `r`, false-reversal chance `e'`) at cost `c`. -/
def selected (r e' aw ar c : ℝ) : Stage := ⟨aw * r, ar * e', c * ar, c * (aw - ar)⟩

/-- Review of the cases appealed is a stage: a wrong decision stays wrong if it is not appealed or the review misses
it, a right one becomes wrong if it is appealed and wrongly reversed; the cost is paid on the appeals brought. -/
theorem selected_apply (r e' aw ar c x : ℝ) :
    (selected r e' aw ar c).apply x = x * ((1 - aw) + aw * (1 - r)) + (1 - x) * (ar * e') ∧
      (selected r e' aw ar c).cost x = c * (x * aw + (1 - x) * ar) := by
  constructor <;> simp only [selected, apply, cost] <;> ring

/-- **Selection lowers the error** exactly when the wrong decisions appealed and corrected outnumber the right ones
appealed and reversed: `x aw r > (1 - x) ar e'`. -/
theorem selected_lowers_iff (r e' aw ar c x : ℝ) :
    (selected r e' aw ar c).apply x < x ↔ (1 - x) * (ar * e') < x * (aw * r) := by
  simp only [selected, Stage.apply]
  constructor <;> intro h <;> linarith

/-- **A summary level that confirms or remits** (Article K10(1a)). It remits a wrong decision with chance `rs` and a
right one with chance `es`; it does not put its own decision in place of the one under appeal. A remitted case is
decided anew, wrongly with chance `e₀`. Each case costs `cs` to decide summarily and each new decision `ct`. -/
def remand (rs es e₀ cs ct : ℝ) : Stage := ⟨rs * (1 - e₀), es * e₀, cs + ct * es, ct * (rs - es)⟩

/-- **A summary level is a stage**, with catch chance `rs (1 - e₀)` and false-reversal chance `es e₀`: a decision
ends wrong if it is wrong and confirmed, or remitted and decided wrongly anew; the cost is the summary decision and the
new decisions on the cases remitted. -/
theorem remand_apply (rs es e₀ cs ct x : ℝ) :
    (remand rs es e₀ cs ct).apply x = x * (1 - rs) + (x * rs + (1 - x) * es) * e₀ ∧
      (remand rs es e₀ cs ct).cost x = cs + ct * (x * rs + (1 - x) * es) := by
  constructor <;> simp only [remand, apply, cost] <;> ring

/-- **Article K10(1a): when a summary level lowers the rate of wrong decisions.** Exactly when the wrong decisions it
remits and that are decided rightly anew outnumber the right decisions it remits and that are decided wrongly anew:
`x rs (1 - e₀) > (1 - x) es e₀`. So a summary level is accuracy-neutral only on the knife-edge
`x rs (1 - e₀) = (1 - x) es e₀`. -/
theorem remand_lowers_iff (rs es e₀ cs ct x : ℝ) :
    (remand rs es e₀ cs ct).apply x < x ↔ (1 - x) * (es * e₀) < x * (rs * (1 - e₀)) := by
  simp only [remand, Stage.apply]
  constructor <;> intro h <;> linarith

/-- The chance that a fresh decision is remitted: it is wrong with chance `e₀`. -/
def remit0 (rs es e₀ : ℝ) : ℝ := e₀ * rs + (1 - e₀) * es

/-- **A remitted case sent back until it is confirmed**: the chance that it ends wrong. -/
noncomputable def loopErr (rs es e₀ : ℝ) : ℝ := e₀ * (1 - rs) / (1 - remit0 rs es e₀)

/-- The expected cost of a remitted case sent back until it is confirmed: each round a new decision and a new summary
decision. -/
noncomputable def loopCost (rs es e₀ cs ct : ℝ) : ℝ := (ct + cs) / (1 - remit0 rs es e₀)

/-- **The first-step equation of the repeated remand.** A fresh decision ends wrong if it is wrong and confirmed, or
remitted and then (afresh) ends wrong. -/
theorem loopErr_step {rs es e₀ : ℝ} (h : remit0 rs es e₀ ≠ 1) :
    loopErr rs es e₀ = e₀ * (1 - rs) + remit0 rs es e₀ * loopErr rs es e₀ := by
  have h1 : 1 - remit0 rs es e₀ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  unfold loopErr
  field_simp
  ring

/-- **`loopErr` is the only solution of the first-step equation.** -/
theorem loopErr_unique {rs es e₀ q : ℝ} (h : remit0 rs es e₀ ≠ 1)
    (hq : q = e₀ * (1 - rs) + remit0 rs es e₀ * q) : q = loopErr rs es e₀ := by
  have h1 : 1 - remit0 rs es e₀ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  unfold loopErr
  rw [eq_div_iff h1]
  linarith

/-- The first-step equation of the repeated remand's cost. -/
theorem loopCost_step {rs es e₀ cs ct : ℝ} (h : remit0 rs es e₀ ≠ 1) :
    loopCost rs es e₀ cs ct = ct + cs + remit0 rs es e₀ * loopCost rs es e₀ cs ct := by
  have h1 : 1 - remit0 rs es e₀ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  unfold loopCost
  field_simp
  ring

/-- **A summary level whose remitted cases come back to it until it confirms them** is the summary level of `remand`
with `e₀` replaced by `loopErr` and the cost of a new decision by `loopCost`. -/
noncomputable def remandLoop (rs es e₀ cs ct : ℝ) : Stage :=
  remand rs es (loopErr rs es e₀) cs (loopCost rs es e₀ cs ct)

theorem remandLoop_apply (rs es e₀ cs ct x : ℝ) :
    (remandLoop rs es e₀ cs ct).apply x = x * (1 - rs) + (x * rs + (1 - x) * es) * loopErr rs es e₀ ∧
      (remandLoop rs es e₀ cs ct).cost x = cs + loopCost rs es e₀ cs ct * (x * rs + (1 - x) * es) :=
  remand_apply _ _ _ _ _ _

end Stage

/-! ### Chains of stages -/

/-- The chance that the final decision is wrong after a chain of stages, from a first-instance error `x`. -/
def chainErr : ℝ → List Stage → ℝ
  | x, [] => x
  | x, S :: l => chainErr (S.apply x) l

/-- The expected cost of a chain of stages per case. -/
def chainCost : ℝ → List Stage → ℝ
  | _, [] => 0
  | x, S :: l => S.cost x + chainCost (S.apply x) l

/-- The product of the slopes of a chain. -/
def slopeProd : List Stage → ℝ
  | [] => 1
  | S :: l => S.slope * slopeProd l

/-- How the expected cost of a chain changes with the error entering it. -/
def costSlope : List Stage → ℝ
  | [] => 0
  | S :: l => S.c₁ + S.slope * costSlope l

theorem chainErr_sub (l : List Stage) (x y : ℝ) : chainErr x l - chainErr y l = slopeProd l * (x - y) := by
  induction l generalizing x y with
  | nil => simp [chainErr, slopeProd]
  | cons S l ih =>
    simp only [chainErr, slopeProd]
    rw [ih, S.apply_eq, S.apply_eq]
    ring

theorem chainCost_sub (l : List Stage) (x y : ℝ) : chainCost x l - chainCost y l = costSlope l * (x - y) := by
  induction l generalizing x y with
  | nil => simp [chainCost, costSlope]
  | cons S l ih =>
    have h := ih (S.apply x) (S.apply y)
    have h2 : S.apply x - S.apply y = S.slope * (x - y) := by rw [S.apply_eq, S.apply_eq]; ring
    simp only [chainCost, costSlope, Stage.cost]
    linear_combination h + costSlope l * h2

theorem chainErr_append (l₁ l₂ : List Stage) (x : ℝ) : chainErr x (l₁ ++ l₂) = chainErr (chainErr x l₁) l₂ := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons S l ih => exact ih _

theorem chainCost_append (l₁ l₂ : List Stage) (x : ℝ) :
    chainCost x (l₁ ++ l₂) = chainCost x l₁ + chainCost (chainErr x l₁) l₂ := by
  induction l₁ generalizing x with
  | nil => simp [chainCost, chainErr]
  | cons S l ih =>
    simp only [List.cons_append, chainCost, chainErr]
    rw [ih]
    ring

/-- **The homogeneous chain of `Lex.Courts` is a chain of equal full-review stages.** -/
theorem errAfter_eq_chain (e r e' c : ℝ) (n : ℕ) :
    errAfter e r e' n = chainErr e (List.replicate n (Stage.full r e' c)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', chainErr_append, ← ih]
    simp only [errAfter, chainErr, Stage.apply, Stage.full]

/-- **Adding a stage to a chain: the final error.** Inserting `S` where the error entering it is
`y = chainErr x pre` changes the final error by `S`'s own change at `y` times the product of the later stages'
slopes. -/
theorem insert_err (pre post : List Stage) (S : Stage) (x : ℝ) :
    chainErr x (pre ++ S :: post) - chainErr x (pre ++ post) =
      slopeProd post * (S.apply (chainErr x pre) - chainErr x pre) := by
  rw [chainErr_append, chainErr_append]
  exact chainErr_sub post _ _

/-- **Adding a stage to a chain: the cost.** The stage's own cost, and the later stages' costs changed by their cost
slope times the change the stage makes. -/
theorem insert_cost (pre post : List Stage) (S : Stage) (x : ℝ) :
    chainCost x (pre ++ S :: post) - chainCost x (pre ++ post) =
      S.cost (chainErr x pre) + costSlope post * (S.apply (chainErr x pre) - chainErr x pre) := by
  rw [chainCost_append, chainCost_append]
  simp only [chainCost]
  have := chainCost_sub post (S.apply (chainErr x pre)) (chainErr x pre)
  linarith

/-- **Replacing one stage by another at the same place** changes the final error by the difference of the two
stages' outputs times the product of the later slopes (for instance, full review in place of a summary level). -/
theorem replace_err (pre post : List Stage) (S S' : Stage) (x : ℝ) :
    chainErr x (pre ++ S' :: post) - chainErr x (pre ++ S :: post) =
      slopeProd post * (S'.apply (chainErr x pre) - S.apply (chainErr x pre)) := by
  rw [chainErr_append, chainErr_append]
  exact chainErr_sub post _ _

/-- **A stage that helps where it sits helps the chain** when the later stages' slopes multiply to a positive number
(for instance, when no later stage over-corrects). -/
theorem insert_lowers_iff_of_pos {pre post : List Stage} {S : Stage} {x : ℝ} (h : 0 < slopeProd post) :
    chainErr x (pre ++ S :: post) < chainErr x (pre ++ post) ↔ S.apply (chainErr x pre) < chainErr x pre := by
  have := insert_err pre post S x
  constructor
  · intro hl
    by_contra hc
    have := mul_nonneg h.le (sub_nonneg.2 (not_lt.1 hc))
    linarith
  · intro hl
    have := mul_neg_of_pos_of_neg h (sub_neg.2 hl)
    linarith

/-- **Below a level that over-corrects, a stage that helps where it sits hurts the chain**: when the later slopes
multiply to a negative number, adding the stage lowers the final error exactly when the stage raises the error where
it sits. -/
theorem insert_lowers_iff_of_neg {pre post : List Stage} {S : Stage} {x : ℝ} (h : slopeProd post < 0) :
    chainErr x (pre ++ S :: post) < chainErr x (pre ++ post) ↔ chainErr x pre < S.apply (chainErr x pre) := by
  have := insert_err pre post S x
  constructor
  · intro hl
    by_contra hc
    have := mul_nonneg_of_nonpos_of_nonpos h.le (sub_nonpos.2 (not_lt.1 hc))
    linarith
  · intro hl
    have := mul_neg_of_neg_of_pos h (sub_pos.2 hl)
    linarith

/-! ## 3. Policies: a costed family of procedures -/

section PolicyDef

open Classical

/-- **A costed family of court procedures** (premises G and I made concrete for a choice among procedures: which
levels review in full, which decide summarily, how cases are remitted). `lay π` is the law with procedure `π`, the
rest of the law unchanged; the contract chooses among the `lay π`. With procedure `π` a party's case is decided
wrongly in the states `wrong π`, whose chance is `E π` per unit of the party's cases; a wrong decision costs the party
`L b` (the other side's gain is a windfall from a court's error and is not counted, as in `Lex.Courts`). The procedure
costs `cost π`, charged to the payers at `tax s j` per unit, state by state; nothing else changes. -/
structure PolicyLadder (C : Contract W) (P : Type*) where
  lay : P → C.Law
  feasible_lay : ∀ π, lay π ∈ C.feasible
  only_lay : ∀ l ∈ C.feasible, ∃ π, l = lay π
  parties : Finset W.Being
  payers : Finset W.Being
  disjoint : Disjoint parties payers
  t : ℝ
  w : W.Being → ℝ
  L : W.Being → ℝ
  w_le : ∀ b ∈ parties, w b ≤ t
  L_nonneg : ∀ b ∈ parties, 0 ≤ L b
  case : W.Being → ℝ
  case_nonneg : ∀ b ∈ parties, 0 ≤ case b
  E : P → ℝ
  wrong : P → C.State → W.Being → Prop
  wrong_mass : ∀ π, ∀ b ∈ parties, mass C (wrong π) b = E π * case b
  party : ∀ π s, ∀ b ∈ parties, C.welfare (lay π) s b = w b - if wrong π s b then L b else 0
  cost : P → ℝ
  base : C.State → W.Being → ℝ
  tax : C.State → W.Being → ℝ
  tax_nonneg : ∀ s b, 0 ≤ tax s b
  payer : ∀ π s, ∀ j ∈ payers, C.welfare (lay π) s j = base s j - cost π * tax s j
  other : ∀ π π' s b, b ∉ parties → b ∉ payers → C.welfare (lay π) s b = C.welfare (lay π') s b

end PolicyDef

namespace PolicyLadder

variable {P : Type*} (Pl : PolicyLadder C P)

/-- What is at stake in the parties' cases, behind the veil. -/
noncomputable def stake : ℝ := ∑ b ∈ Pl.parties, C.chance b * Pl.L b * Pl.case b

/-- What a unit of cost costs the payers, behind the veil. -/
noncomputable def perUnit : ℝ := ∑ j ∈ Pl.payers, C.chance j * ∑ s ∈ C.states, C.prob s * Pl.tax s j

/-- **Premise: progressive funding.** Under every procedure the payers stay at or above the level `t` that no party
exceeds. -/
def Progressive : Prop := ∀ π s, ∀ j ∈ Pl.payers, Pl.t ≤ C.welfare (Pl.lay π) s j

/-- Going from a procedure to one that costs no less is a court reform. -/
noncomputable def reform (π π' : P) (h : Pl.cost π ≤ Pl.cost π') : Reform C (Pl.lay π) (Pl.lay π') where
  parties := Pl.parties
  payers := Pl.payers
  disjoint := Pl.disjoint
  t := Pl.t
  w := Pl.w
  L := Pl.L
  w_le := Pl.w_le
  L_nonneg := Pl.L_nonneg
  wrong := Pl.wrong π
  wrong' := Pl.wrong π'
  party_l := Pl.party π
  party_l' := Pl.party π'
  cost s j := (Pl.cost π' - Pl.cost π) * Pl.tax s j
  cost_nonneg s j := mul_nonneg (sub_nonneg.2 h) (Pl.tax_nonneg s j)
  payer_l' s j hj := by rw [Pl.payer π' s j hj, Pl.payer π s j hj]; ring
  other s b hb hj := Pl.other π' π s b hb hj

variable {Pl}

theorem reform_progressive (hp : Pl.Progressive) {π π' : P} (h : Pl.cost π ≤ Pl.cost π') :
    (Pl.reform π π' h).Progressive :=
  fun s j hj => hp π' s j hj

theorem reform_rates {π π' : P} (h : Pl.cost π ≤ Pl.cost π') :
    ∀ b ∈ (Pl.reform π π' h).parties, mass C (Pl.reform π π' h).wrong b = Pl.E π * Pl.case b ∧
      mass C (Pl.reform π π' h).wrong' b = Pl.E π' * Pl.case b :=
  fun b hb => ⟨Pl.wrong_mass π b hb, Pl.wrong_mass π' b hb⟩

theorem reform_gain {π π' : P} (h : Pl.cost π ≤ Pl.cost π') :
    (Pl.reform π π' h).gain = (Pl.E π - Pl.E π') * Pl.stake := by
  rw [Reform.gain_rates _ (reform_rates h)]
  rfl

theorem reform_burden {π π' : P} (h : Pl.cost π ≤ Pl.cost π') :
    (Pl.reform π π' h).burden = (Pl.cost π' - Pl.cost π) * Pl.perUnit := by
  unfold Reform.burden perUnit
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show C.chance j * ∑ s ∈ C.states, C.prob s * ((Pl.cost π' - Pl.cost π) * Pl.tax s j) = _
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- A party can expect no less, by any chooser's lights, under a procedure with no higher rate of wrong decisions. -/
theorem expect_party_le {φ : ℝ → ℝ} (hφ : Chooser φ) {π π' : P} (hE : Pl.E π' ≤ Pl.E π) {b : W.Being}
    (hb : b ∈ Pl.parties) : C.expect φ (Pl.lay π) b ≤ C.expect φ (Pl.lay π') b := by
  rw [AppealsOscillating.expect_ite_phi φ (fun s => Pl.party π s b hb),
    AppealsOscillating.expect_ite_phi φ (fun s => Pl.party π' s b hb), Pl.wrong_mass π b hb, Pl.wrong_mass π' b hb]
  have h1 : 0 ≤ φ (Pl.w b) - φ (Pl.w b - Pl.L b) := sub_nonneg.2 (hφ.1 (by linarith [Pl.L_nonneg b hb]))
  have h2 : Pl.E π' * Pl.case b ≤ Pl.E π * Pl.case b := mul_le_mul_of_nonneg_right hE (Pl.case_nonneg b hb)
  have := mul_le_mul_of_nonneg_left h2 h1
  linarith

/-- **A procedure that costs no more and errs no more is weakly preferred by every chooser.** -/
theorem prefers_of_le {π π' : P} (hc : Pl.cost π' ≤ Pl.cost π) (hE : Pl.E π' ≤ Pl.E π) :
    C.Prefers (Pl.lay π') (Pl.lay π) := by
  refine Contract.prefers_of_expect fun φ hφ b => ?_
  by_cases hb : b ∈ Pl.parties
  · exact expect_party_le hφ hE hb
  by_cases hj : b ∈ Pl.payers
  · refine Contract.expect_mono (fun s => ?_) hφ
    rw [Pl.payer π s b hj, Pl.payer π' s b hj]
    have := mul_le_mul_of_nonneg_right hc (Pl.tax_nonneg s b)
    linarith
  · refine le_of_eq ?_
    unfold Contract.expect
    exact Finset.sum_congr rfl fun s _ => by rw [Pl.other π π' s b hb hj]

/-- **When one procedure is superior to another, exactly, for every chooser.** Under progressive funding, with
something at stake and cost charged to someone, `π'` is superior to `π` if and only if either it is cheaper and errs
no more, or it costs no less, errs strictly less, and its extra cost is at most the fall in wrong decisions times the
stake. -/
theorem superior_iff (hp : Pl.Progressive) (hV : 0 < Pl.stake) (hB : 0 < Pl.perUnit) (π π' : P) :
    C.Superior (Pl.lay π') (Pl.lay π) ↔
      (Pl.cost π' < Pl.cost π ∧ Pl.E π' ≤ Pl.E π) ∨
      (Pl.cost π ≤ Pl.cost π' ∧ Pl.E π' < Pl.E π ∧
        (Pl.cost π' - Pl.cost π) * Pl.perUnit ≤ (Pl.E π - Pl.E π') * Pl.stake) := by
  constructor
  · intro hs
    rcases lt_or_ge (Pl.cost π') (Pl.cost π) with hc | hc
    · left
      refine ⟨hc, ?_⟩
      by_contra hE
      exact (Pl.reform π' π hc.le).not_superior_back (reform_progressive hp hc.le)
        (by rw [reform_gain]; exact mul_pos (sub_pos.2 (not_le.1 hE)) hV) hs
    · right
      have hE : Pl.E π' < Pl.E π := by
        by_contra hE
        exact Contract.superior_irrefl _
          (Contract.superior_of_superior_of_prefers hs (prefers_of_le hc (not_lt.1 hE)))
      refine ⟨hc, hE, ?_⟩
      obtain ⟨hpr, -⟩ := hs
      obtain ⟨T, h1, h2⟩ := ((hpr id chooser_id).and (Pl.reform π π' hc).eventually_value_id_sub).exists
      rw [reform_gain, reform_burden] at h2
      linarith
  · rintro (⟨hc, hE⟩ | ⟨hc, hE, hle⟩)
    · refine ⟨prefers_of_le hc.le hE, id, chooser_id, ?_⟩
      refine (Pl.reform π' π hc.le).eventually_value_id_sub.mono fun T hT => ?_
      rw [reform_gain, reform_burden] at hT
      have h1 := mul_le_mul_of_nonneg_right (sub_nonpos.2 hE) hV.le
      rw [zero_mul] at h1
      have h3 := mul_pos (sub_pos.2 hc) hB
      linarith
    · exact (Pl.reform π π' hc).superior_of_le (reform_progressive hp hc)
        (Reform.lowers_of_rates _ (reform_rates hc) hE.le Pl.case_nonneg)
        (by rw [reform_gain, reform_burden]; exact hle)
        (by rw [reform_gain]; exact mul_pos (sub_pos.2 hE) hV)

/-- **The veil's choice of procedure, exactly, for every chooser** (Articles K9(1a), K10). Under progressive funding,
with something at stake and cost charged to someone, the procedure `π` is justified if and only if every cheaper
procedure errs strictly more, and every procedure that costs no less and errs strictly less improves on `π` by less
than its extra cost: `(E π - E π') · stake < (cost π' - cost π) · perUnit`. -/
theorem justified_iff (hp : Pl.Progressive) (hV : 0 < Pl.stake) (hB : 0 < Pl.perUnit) (π : P) :
    C.Justified (Pl.lay π) ↔
      (∀ π', Pl.cost π' < Pl.cost π → Pl.E π < Pl.E π') ∧
      (∀ π', Pl.cost π ≤ Pl.cost π' → Pl.E π' < Pl.E π →
        (Pl.E π - Pl.E π') * Pl.stake < (Pl.cost π' - Pl.cost π) * Pl.perUnit) := by
  constructor
  · rintro ⟨-, hj⟩
    refine ⟨fun π' hc => ?_, fun π' hc hE => ?_⟩
    · by_contra h
      exact hj _ (Pl.feasible_lay π') ((superior_iff hp hV hB π π').2 (Or.inl ⟨hc, not_lt.1 h⟩))
    · by_contra h
      exact hj _ (Pl.feasible_lay π') ((superior_iff hp hV hB π π').2 (Or.inr ⟨hc, hE, not_lt.1 h⟩))
  · rintro ⟨h1, h2⟩
    refine ⟨Pl.feasible_lay π, fun l' hl' hs => ?_⟩
    obtain ⟨π', rfl⟩ := Pl.only_lay l' hl'
    rcases (superior_iff hp hV hB π π').1 hs with ⟨hc, hE⟩ | ⟨hc, hE, hle⟩
    · exact absurd hE (not_le.2 (h1 π' hc))
    · exact absurd hle (not_le.2 (h2 π' hc hE))

/-- **A justified procedure exists** whenever there are finitely many procedures and at least one. -/
theorem exists_justified [Finite P] [Nonempty P] : ∃ π, C.Justified (Pl.lay π) := by
  have hfin : C.feasible.Finite :=
    (Set.finite_range Pl.lay).subset fun l hl => by
      obtain ⟨π, rfl⟩ := Pl.only_lay l hl
      exact ⟨π, rfl⟩
  obtain ⟨l, hl⟩ := Contract.exists_justified hfin ⟨_, Pl.feasible_lay (Classical.arbitrary P)⟩
  obtain ⟨π, rfl⟩ := Pl.only_lay l hl.1
  exact ⟨π, hl⟩

/-- **The utilitarian's procedure is justified**, taken the most accurate among ties: if `π` minimizes the expected
harm of wrong decisions plus the expected cost, and no procedure with the same total errs less, `π` is justified. -/
theorem justified_of_util_best (hp : Pl.Progressive) (hV : 0 < Pl.stake) (hB : 0 < Pl.perUnit) {π : P}
    (hbest : ∀ π', Pl.stake * Pl.E π + Pl.perUnit * Pl.cost π ≤ Pl.stake * Pl.E π' + Pl.perUnit * Pl.cost π')
    (hlow : ∀ π', Pl.stake * Pl.E π' + Pl.perUnit * Pl.cost π' = Pl.stake * Pl.E π + Pl.perUnit * Pl.cost π →
      Pl.E π ≤ Pl.E π') :
    C.Justified (Pl.lay π) := by
  refine (justified_iff hp hV hB π).2 ⟨fun π' hc => ?_, fun π' hc hE => ?_⟩
  · by_contra hE
    have h1 := mul_le_mul_of_nonneg_left (not_lt.1 hE) hV.le
    have h2 := mul_lt_mul_of_pos_left hc hB
    have := hbest π'
    linarith
  · by_contra hle
    have h := hbest π'
    have heq : Pl.stake * Pl.E π' + Pl.perUnit * Pl.cost π' = Pl.stake * Pl.E π + Pl.perUnit * Pl.cost π := by
      linarith [not_lt.1 hle]
    exact absurd (hlow π' heq) (not_le.2 hE)

/-- **Two procedures, one with an extra stage that costs something** (Articles K9(1a), K10(1a)). Where the feasible
procedures are `π` and the dearer `π'`: `π'` is justified exactly when it errs less, whatever it costs, and `π` is
justified exactly when the fall in wrong decisions `π'` brings, times the stake, is less than its extra cost. So
every chooser requires `π'` (it alone is justified) exactly when its extra cost is at most that fall times the stake;
where it errs no less, `π` alone is justified. -/
theorem two_justified (hp : Pl.Progressive) (hV : 0 < Pl.stake) (hB : 0 < Pl.perUnit) {π π' : P}
    (hP : ∀ x : P, x = π ∨ x = π') (hc : Pl.cost π < Pl.cost π') :
    (C.Justified (Pl.lay π') ↔ Pl.E π' < Pl.E π) ∧
      (C.Justified (Pl.lay π) ↔ (Pl.E π - Pl.E π') * Pl.stake < (Pl.cost π' - Pl.cost π) * Pl.perUnit) := by
  have hcd : 0 < (Pl.cost π' - Pl.cost π) * Pl.perUnit := mul_pos (sub_pos.2 hc) hB
  constructor
  · rw [justified_iff hp hV hB]
    constructor
    · rintro ⟨h1, -⟩
      exact h1 π hc
    · intro hE
      refine ⟨fun x hx => ?_, fun x hx hx' => ?_⟩
      · rcases hP x with rfl | rfl
        · exact hE
        · exact absurd hx (lt_irrefl _)
      · rcases hP x with rfl | rfl
        · exact absurd hx (not_le.2 hc)
        · exact absurd hx' (lt_irrefl _)
  · rw [justified_iff hp hV hB]
    constructor
    · rintro ⟨-, h2⟩
      rcases lt_or_ge (Pl.E π') (Pl.E π) with hE | hE
      · exact h2 π' hc.le hE
      · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hE) hV.le
        linarith
    · intro h
      refine ⟨fun x hx => ?_, fun x hx hx' => ?_⟩
      · rcases hP x with rfl | rfl
        · exact absurd hx (lt_irrefl _)
        · exact absurd hx (not_lt.2 hc.le)
      · rcases hP x with rfl | rfl
        · exact absurd hx' (lt_irrefl _)
        · exact h

/-- **Adding a stage to a chain, for every chooser** (Articles K9(1a), K10(1a)). Where the feasible procedures are
a chain without and with the stage `S` (inserted where the error entering it is `y = chainErr x pre`), the stage
costs something net, and the later stages' slopes multiply to a positive number: the chain with the stage is
justified exactly when `S` lowers the error where it sits, and the chain without it exactly when the fall in final
error (that change times the later slopes) times the stake is less than the extra cost. -/
theorem add_stage_justified (hp : Pl.Progressive) (hV : 0 < Pl.stake) (hB : 0 < Pl.perUnit) {π π' : P}
    (hP : ∀ x : P, x = π ∨ x = π') (hc : Pl.cost π < Pl.cost π') {pre post : List Stage} {S : Stage} {x : ℝ}
    (hEπ : Pl.E π = chainErr x (pre ++ post)) (hEπ' : Pl.E π' = chainErr x (pre ++ S :: post))
    (hpos : 0 < slopeProd post) :
    (C.Justified (Pl.lay π') ↔ S.apply (chainErr x pre) < chainErr x pre) ∧
      (C.Justified (Pl.lay π) ↔ slopeProd post * (chainErr x pre - S.apply (chainErr x pre)) * Pl.stake <
        (Pl.cost π' - Pl.cost π) * Pl.perUnit) := by
  obtain ⟨h1, h2⟩ := two_justified hp hV hB hP hc
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · rw [hEπ, hEπ']
    exact insert_lowers_iff_of_pos hpos
  · have := insert_err pre post S x
    rw [hEπ, hEπ', show chainErr x (pre ++ post) - chainErr x (pre ++ S :: post) =
      slopeProd post * (chainErr x pre - S.apply (chainErr x pre)) by linarith]

end PolicyLadder

/-! ### The ladder of `Lex.Courts` is a family of procedures -/

namespace LadderPolicy

variable (Lad : Courts.Ladder C)

/-- The ladder of `Lex.Courts` (`0, ..., K` rungs, each costing the payers `tax`) as a family of procedures: the
procedure with `n` rungs costs `n` units. -/
noncomputable def toPolicy : PolicyLadder C {n : ℕ // n ≤ Lad.K} where
  lay π := Lad.lay π.1
  feasible_lay π := Lad.feasible_lay π.1 π.2
  only_lay l hl := by
    obtain ⟨n, hn, h⟩ := Lad.only_lay l hl
    exact ⟨⟨n, hn⟩, h⟩
  parties := Lad.parties
  payers := Lad.payers
  disjoint := Lad.disjoint
  t := Lad.t
  w := Lad.w
  L := Lad.L
  w_le := Lad.w_le
  L_nonneg := Lad.L_nonneg
  case := Lad.case
  case_nonneg := Lad.case_nonneg
  E π := Lad.E π.1
  wrong π := Lad.wrong π.1
  wrong_mass π := Lad.wrong_mass π.1 π.2
  party π := Lad.party π.1 π.2
  cost π := (π.1 : ℝ)
  base s j := C.welfare (Lad.lay 0) s j
  tax := Lad.tax
  tax_nonneg := Lad.tax_nonneg
  payer π := Lad.payer π.1 π.2
  other π π' s b hb hj := (Lad.other π.1 π.2 s b hb hj).trans (Lad.other π'.1 π'.2 s b hb hj).symm

variable {Lad}

theorem toPolicy_progressive (hp : Lad.Progressive) : (toPolicy Lad).Progressive := by
  intro π s j hj
  have h1 := hp s j hj
  show Lad.t ≤ C.welfare (Lad.lay π.1) s j
  rw [Lad.payer π.1 π.2 s j hj]
  rw [Lad.payer Lad.K le_rfl s j hj] at h1
  have : (π.1 : ℝ) * Lad.tax s j ≤ Lad.K * Lad.tax s j :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 π.2) (Lad.tax_nonneg s j)
  linarith

/-- **The veil's number of rungs for any rates, exactly, for every chooser** (Articles K8, K10; one theorem for
the ladder results of `Lex.Courts`, `Lex.AppealsOscillating` and `Lex.CorrelatedBenches`). Under progressive funding,
with something at stake and each rung costing something, and with no assumption on how the rate of wrong decisions
`E` moves with the number of rungs: the court system with `n ≤ K` rungs is justified if and only if every smaller
number of rungs errs strictly more, and every larger number that errs less improves on `n` by less than the cost of
its extra rungs. -/
theorem justified_iff_rates (hp : Lad.Progressive) (hV : 0 < Lad.stake) (hB : 0 < Lad.perRung) {n : ℕ}
    (hn : n ≤ Lad.K) :
    C.Justified (Lad.lay n) ↔
      (∀ m < n, Lad.E n < Lad.E m) ∧
      (∀ m ≤ Lad.K, n < m → Lad.E m < Lad.E n → (Lad.E n - Lad.E m) * Lad.stake < ((m : ℝ) - n) * Lad.perRung) := by
  have h := PolicyLadder.justified_iff (Pl := toPolicy Lad) (toPolicy_progressive hp) hV hB ⟨n, hn⟩
  refine h.trans ⟨fun ⟨h1, h2⟩ => ⟨fun m hm => ?_, fun m hm hnm hE => ?_⟩, fun ⟨h1, h2⟩ => ⟨fun π' hc => ?_,
    fun π' hc hE => ?_⟩⟩
  · exact h1 ⟨m, hm.le.trans hn⟩ (show (m : ℝ) < n by exact_mod_cast hm)
  · exact h2 ⟨m, hm⟩ (show (n : ℝ) ≤ m by exact_mod_cast hnm.le) hE
  · exact h1 π'.1 (by exact_mod_cast (show (π'.1 : ℝ) < n from hc))
  · have hc' : n ≤ π'.1 := by exact_mod_cast (show (n : ℝ) ≤ π'.1 from hc)
    rcases hc'.lt_or_eq with hlt | heq
    · exact h2 π'.1 π'.2 hlt hE
    · exact absurd hE (by show ¬ Lad.E π'.1 < Lad.E n; rw [← heq]; exact lt_irrefl _)

end LadderPolicy

/-! ## 4. The costed appeal chain: full or summary review at each of two levels -/

section ChainModel

/-- Full review in the model: it catches a wrong decision with chance `9/10` and reverses a right one with chance
`1/5` (it over-corrects: `r + e' > 1`), at a cost of `1/20` per case. -/
noncomputable def fullM : Stage := Stage.full (9 / 10) (1 / 5) (1 / 20)

/-- A summary level in the model: it remits a wrong decision with chance `1/2` and a right one with chance `1/8`; the
case is decided anew, wrongly with chance `2/5`; a summary decision costs `1/100` and a new decision `1/10`. -/
noncomputable def sumM : Stage := Stage.remand (1 / 2) (1 / 8) (2 / 5) (1 / 100) (1 / 10)

/-- The four procedures of a chain of two levels above the first instance: each level reviews in full (F) or decides
summarily, confirming or remitting (S). Every level is open in each. -/
inductive Pol where
  | FF
  | FS
  | SF
  | SS
  deriving DecidableEq

theorem Pol.forall_iff {p : Pol → Prop} : (∀ π, p π) ↔ p .FF ∧ p .FS ∧ p .SF ∧ p .SS :=
  ⟨fun h => ⟨h _, h _, h _, h _⟩, fun ⟨a, b, c, d⟩ π => by cases π <;> assumption⟩

/-- The stages of each procedure, the lower level first. -/
noncomputable def Pol.stages : Pol → List Stage
  | .FF => [fullM, fullM]
  | .FS => [fullM, sumM]
  | .SF => [sumM, fullM]
  | .SS => [sumM, sumM]

/-- The rate of wrong decisions of each procedure, from a first-instance error of `2/5`. -/
noncomputable def Pol.err (π : Pol) : ℝ := chainErr (2 / 5) π.stages

/-- The expected cost of each procedure per case. -/
noncomputable def Pol.cost (π : Pol) : ℝ := chainCost (2 / 5) π.stages

/-- **The numbers of the costed chain.** Rates of wrong decisions: FS `0.154`, SF `0.169`, FF `0.184`, SS `0.2515`;
expected costs per case: FS `0.0785`, SF `0.0875`, FF `0.1`, SS `0.071625`. -/
theorem chain_numbers :
    Pol.FS.err = 77 / 500 ∧ Pol.SF.err = 169 / 1000 ∧ Pol.FF.err = 23 / 125 ∧ Pol.SS.err = 503 / 2000 ∧
      Pol.FS.cost = 157 / 2000 ∧ Pol.SF.cost = 7 / 80 ∧ Pol.FF.cost = 1 / 10 ∧ Pol.SS.cost = 573 / 8000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Pol.err, Pol.cost, Pol.stages, chainErr, chainCost, fullM, sumM, Stage.full, Stage.remand,
      Stage.apply, Stage.cost]

/-- **A summary level can raise the rate of wrong decisions**: the model's summary level takes an error of `1/10`,
below its level `1/7`, to `0.115`. So that a summary level leaves the rate of wrong decisions unchanged is not a
theorem; it depends on the rates. -/
theorem summary_can_raise : (1 / 10 : ℝ) < sumM.apply (1 / 10) ∧ sumM.e' / (sumM.r + sumM.e') = 1 / 7 := by
  constructor <;> norm_num [sumM, Stage.remand, Stage.apply]

/-- **Below a level that over-corrects, a helpful summary level hurts the chain.** The model's summary level lowers
the first-instance error (`2/5` to `0.31`), yet a summary level followed by full review (SF) errs more (`0.169`) than
full review alone (`0.16`): the full level's slope is `-1/10` (`insert_lowers_iff_of_neg`). -/
theorem insert_raises_example :
    sumM.apply (2 / 5) < 2 / 5 ∧ slopeProd [fullM] < 0 ∧
      chainErr (2 / 5) [fullM] < chainErr (2 / 5) [sumM, fullM] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [sumM, fullM, Stage.remand, Stage.full, Stage.apply, Stage.slope, slopeProd, chainErr]

/-- Which cases each procedure decides wrongly, by the luck of the case: the procedures in order of accuracy. -/
def Pol.rank : Pol → ℕ
  | .FS => 0
  | .SF => 1
  | .FF => 2
  | .SS => 3

/-- The luck of a case in the model: chances `0.154, 0.015, 0.015, 0.0675, 0.7485`. -/
noncomputable def luck5 : Fin 5 → ℝ := ![77 / 500, 3 / 200, 3 / 200, 27 / 400, 1497 / 2000]

theorem luck5_pos (z : Fin 5) : 0 < luck5 z := by fin_cases z <;> norm_num [luck5]

/-- Under procedure `π` the case of luck `z` is decided wrongly when `z ≤ rank π`. -/
abbrev wrongM (π : Pol) (z : Fin 5) : Prop := (z : ℕ) ≤ π.rank

theorem Pol.cost_nonneg (π : Pol) : 0 ≤ π.cost ∧ π.cost ≤ 1 := by
  obtain ⟨-, -, -, -, h5, h6, h7, h8⟩ := chain_numbers
  cases π
  · rw [h7]; norm_num
  · rw [h5]; norm_num
  · rw [h6]; norm_num
  · rw [h8]; norm_num

/-- Suffering in the model: the litigant `0` suffers `1`, and `1` more when its case goes wrong; the taxpayer `1`
pays the procedure's cost. -/
noncomputable def σM (π : Pol) (s : Fin 2 × Fin 5) (b : Fin 2) : ℝ :=
  if b = 0 then 1 + (if wrongM π s.2 then 1 else 0) else π.cost

theorem σM_nonneg (π : Pol) (s : Fin 2 × Fin 5) (b : Fin 2) : 0 ≤ σM π s b := by
  unfold σM
  split_ifs
  · norm_num
  · norm_num
  · exact (Pol.cost_nonneg π).1

/-- **The costed appeal-chain model.** Two individuals, a litigant and a taxpayer; the four procedures are the
feasible laws. Every axiom holds (`Courts.court`). -/
noncomputable abbrev CM : Contract two :=
  court 4 luck5 luck5_pos Pol Set.univ σM σM_nonneg

theorem mass_CM (π : Pol) (b : Fin 2) : mass CM (fun s _ => wrongM π s.2) b = π.err := by
  obtain ⟨h1, h2, h3, h4, -⟩ := chain_numbers
  cases π
  · rw [h3]
    simp [mass, Fintype.sum_prod_type, Fin.sum_univ_five, luck5, wrongM, Pol.rank]
    norm_num
  · rw [h1]
    simp [mass, Fintype.sum_prod_type, luck5, wrongM, Pol.rank]
    norm_num
  · rw [h2]
    simp [mass, Fintype.sum_prod_type, Fin.sum_univ_five, luck5, wrongM, Pol.rank]
    norm_num
  · rw [h4]
    simp [mass, Fintype.sum_prod_type, Fin.sum_univ_five, luck5, wrongM, Pol.rank]
    norm_num

/-- The costed chain as a family of procedures: the litigant's rate of wrong decisions is the chain's, the taxpayer
pays the chain's expected cost. -/
noncomputable def PM : PolicyLadder CM Pol where
  lay π := π
  feasible_lay _ := Set.mem_univ _
  only_lay l _ := ⟨l, rfl⟩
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
  E := Pol.err
  wrong π s _ := wrongM π s.2
  wrong_mass π b _ := (mass_CM π b).trans (mul_one _).symm
  party π s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σM π s 0 = _
    simp only [σM]
    split_ifs <;> norm_num at *
  cost := Pol.cost
  base _ _ := 0
  tax _ _ := 1
  tax_nonneg _ _ := zero_le_one
  payer π s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σM π s 1 = 0 - π.cost * 1
    simp [σM]
  other _ _ _ _ hb hj := (not_mem01 hb hj).elim

theorem PM_E : PM.E = Pol.err := rfl

theorem PM_cost : PM.cost = Pol.cost := rfl

theorem PM_progressive : PM.Progressive := by
  intro π s j hj
  rw [Finset.mem_singleton.1 hj]
  show (-1 : ℝ) ≤ -σM π s 1
  simp only [σM]
  norm_num
  exact (Pol.cost_nonneg π).2

theorem PM_stake : PM.stake = 1 := by
  simp [PolicyLadder.stake, PM]

theorem PM_perUnit : PM.perUnit = 1 := by
  unfold PolicyLadder.perUnit
  rw [show PM.payers = {1} from rfl, Finset.sum_singleton]
  show (1 : ℝ) * ∑ s ∈ CM.states, CM.prob s * 1 = 1
  simp [Fintype.sum_prod_type, Fin.sum_univ_five, luck5]
  norm_num

/-- **The costed appeal-chain witness, every chooser** (Const. Art. 12a; Articles K9(1a), K10(1a), K10(3)(b)). In the
model, where full review over-corrects, only FS is justified: full review at the first level, a summary level that
confirms or remits above it. FF and SF are beaten by FS, which is cheaper and errs less; SS, the cheapest, is beaten
by FS, whose extra cost (`0.006875`) is below the fall in wrong decisions (`0.0975`) times the stake. Every level of
appeal is open under each procedure. -/
theorem chain_model_justified (π : Pol) : CM.Justified π ↔ π = .FS := by
  have h := PolicyLadder.justified_iff (Pl := PM) PM_progressive (by rw [PM_stake]; norm_num)
    (by rw [PM_perUnit]; norm_num) π
  refine h.trans ?_
  rw [PM_stake, PM_perUnit]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := chain_numbers
  show (∀ π', Pol.cost π' < Pol.cost π → Pol.err π < Pol.err π') ∧
      (∀ π', Pol.cost π ≤ Pol.cost π' → Pol.err π' < Pol.err π →
        (Pol.err π - Pol.err π') * 1 < (Pol.cost π' - Pol.cost π) * 1) ↔ π = .FS
  cases π <;> simp only [Pol.forall_iff, h1, h2, h3, h4, h5, h6, h7, h8] <;> norm_num

/-- **Every chooser requires the summary level above full review, in the model**: FS is superior to SS (whose
summary level at the first level leaves more wrong decisions than full review there), to FF and to SF. -/
theorem chain_model_FS_superior :
    CM.Superior Pol.FS Pol.SS ∧ CM.Superior Pol.FS Pol.FF ∧ CM.Superior Pol.FS Pol.SF := by
  have hV : 0 < PM.stake := by rw [PM_stake]; norm_num
  have hB : 0 < PM.perUnit := by rw [PM_perUnit]; norm_num
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := chain_numbers
  refine ⟨(PolicyLadder.superior_iff PM_progressive hV hB Pol.SS Pol.FS).2 ?_,
    (PolicyLadder.superior_iff PM_progressive hV hB Pol.FF Pol.FS).2 ?_,
    (PolicyLadder.superior_iff PM_progressive hV hB Pol.SF Pol.FS).2 ?_⟩ <;>
  · rw [PM_stake, PM_perUnit, PM_E, PM_cost]
    simp only [h1, h2, h3, h4, h5, h6, h7, h8]
    norm_num

end ChainModel

end Lex.CourtsChain

