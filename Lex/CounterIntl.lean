/-
Lex.CounterIntl: counterexamples to the reach of two international rules (Chapter 7). Each section keeps the premise
the article names and shows the rule as worded failing.

"Clean" means a model without the veil.

1. Movers and bad actors (Article I4(5)). G2 gives every actor the same chance of being bad
   (`International.mover_risk_same`, `Contract.same_chance`): the chance of a fixed being, unconditioned on what it
   does. Who moves is not fixed: it can turn on being bad. Two beings, two equally likely states; in each exactly one
   being is bad, and a being moves exactly where it is bad (flight). Each being is bad with chance 1/2, so the content
   of G2 holds (`selection_equal_prior`), yet every being that moves is bad and every being that stays is good
   (`selection_movers_bad`): the chance that a mover is bad, given that it moves, is 1, and a resident's 0. "The
   chance that a mover will turn out a bad actor is the same as a resident's" holds for traits fixed before birth,
   not for the act of moving.
2. A tariff where a harm is not charged (Article I3(2)). `International.TradeLaws.not_justified` assumes that free
   trade gives the group more in total than the restriction in every state; the article conditions (2) only on
   compensation being feasible. In a small importing polity (demand `a − p`, home supply `p`, world price 0), the
   tariff `t` costs `t²` of surplus (`International.tariff_loss`'s figure), but where each unit consumed harms others
   by `e > 0` and no charge on consumption is feasible, total welfare is `a²/2 − t² − e(a − t)`, which the tariff
   `e/2` raises above free trade by `e²/4` (`tariff_raises_total`). Free trade is then beaten in total; with transfers
   (`Contract.Transfers`) the tariff law, compensated, is preferred by every chooser, and (2)'s ban fails. Where the
   charge on consumption of Article I3(4) is feasible, it beats every tariff (`charge_beats_tariff`).
-/
import Mathlib

namespace Lex.CounterIntl

/-! ## 1. Selection: who moves can carry information G2 does not cover -/

/-- In state `s`, being `b` is bad exactly where `s = b`: in each state one being is bad. -/
def bad (s b : Fin 2) : Bool := decide (s = b)

/-- A being moves exactly where it is bad. -/
def moves (s b : Fin 2) : Bool := bad s b

/-- The two states are equally likely. -/
noncomputable def prob (_ : Fin 2) : ℝ := 1 / 2

/-- **The content of G2 holds** (clean): each being is bad with chance 1/2, the same for both, and whatever turns only
on whether one being is bad has the same expectation as what turns on whether the other is (the form of
`Contract.same_chance`). -/
theorem selection_equal_prior (A B : ℝ) :
    (∑ s : Fin 2, prob s * (if bad s 0 then 1 else 0)) = 1 / 2 ∧
      (∑ s : Fin 2, prob s * (if bad s 1 then 1 else 0)) = 1 / 2 ∧
      (∑ s : Fin 2, prob s * (if bad s 0 then A else B)) =
        ∑ s : Fin 2, prob s * (if bad s 1 then A else B) := by
  simp only [Fin.sum_univ_two, bad, prob]
  refine ⟨by norm_num, by norm_num, ?_⟩
  simp
  ring

/-- **Yet movers are bad and residents good** (clean): the expected number of movers equals the expected number of bad
movers (each 1), and the expected number of bad residents is 0. Given that a being moves, it is bad with chance 1;
given that it stays, with chance 0. -/
theorem selection_movers_bad :
    (∑ s : Fin 2, ∑ b : Fin 2, prob s * (if moves s b then 1 else 0)) = 1 ∧
      (∑ s : Fin 2, ∑ b : Fin 2, prob s * (if moves s b && bad s b then 1 else 0)) = 1 ∧
      (∑ s : Fin 2, ∑ b : Fin 2, prob s * (if !moves s b && bad s b then 1 else 0)) = 0 ∧
      (∑ s : Fin 2, ∑ b : Fin 2, prob s * (if !moves s b then 1 else 0)) = 1 := by
  simp only [Fin.sum_univ_two, moves, bad, prob]
  norm_num

/-! ## 2. A tariff that raises the total where a harm is left uncharged -/

/-- Total welfare in a small importing polity at the tariff `t` (world price 0, demand `a − p`, home supply `p`):
consumers' surplus `(a − t)²/2`, producers' `t²/2`, revenue `t(a − 2t)`, less the harm `e` per unit consumed. -/
noncomputable def totalT (a e t : ℝ) : ℝ := (a - t) ^ 2 / 2 + t ^ 2 / 2 + t * (a - 2 * t) - e * (a - t)

/-- The tariff costs `t²` of surplus, as `International.tariff_loss` has it, and saves `e·t` of harm. -/
theorem totalT_eq (a e t : ℝ) : totalT a e t = totalT a e 0 - t ^ 2 + e * t := by
  unfold totalT; ring

/-- **A tariff raises the total where the harm of consumption is not charged** (clean). With `e > 0` and imports
remaining (`e < a`), the tariff `e/2` gives the group `e²/4` more in total than free trade, so the premise of
`International.TradeLaws` (free trade gives more in total) fails, though transfers are as feasible as before. -/
theorem tariff_raises_total {a e : ℝ} (he : 0 < e) (hea : e < a) :
    totalT a e 0 < totalT a e (e / 2) ∧ totalT a e (e / 2) - totalT a e 0 = e ^ 2 / 4 ∧
      0 < a - 2 * (e / 2) := by
  refine ⟨?_, ?_, by linarith⟩
  · rw [totalT_eq a e (e / 2)]; nlinarith
  · rw [totalT_eq a e (e / 2)]; ring

/-- Total welfare at free trade with a charge `c` on each unit consumed (home or imported): consumption `a − c`, home
output 0 at the world price, revenue `c(a − c)`, harm `e(a − c)`. -/
noncomputable def totalC (a e c : ℝ) : ℝ := (a - c) ^ 2 / 2 + c * (a - c) - e * (a - c)

/-- **Where the charge is feasible it beats every tariff** (clean): the charge `e` on consumption gives
`a²/2 − e·a + e²/2`, more than every tariff when `e > 0`. -/
theorem charge_beats_tariff {a e : ℝ} (he : 0 < e) (t : ℝ) : totalT a e t < totalC a e e := by
  rw [totalT_eq]
  unfold totalT totalC
  nlinarith [sq_nonneg (t - e / 2), sq_nonneg e]

end Lex.CounterIntl
