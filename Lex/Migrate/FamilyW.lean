import Lex.Family
import Lex.Migrate.ReachA

namespace Lex.Migrate.FamilyW

open Contract Lex.Family Lex.Migrate.ReachA

variable {W : World} {C : Contract W} {lam : ℝ}

theorem DivorceRules.not_justified_reach [DecidableEq W.Being] {x y : W.Being} {lM lU : C.Law} {L : C.State → ℝ}
    (h : DivorceRules C x y lM lU) (hxy : x ≠ y) (hT : CostlyTransfers C {x, y} lam) (hlam : 1 ≤ lam)
    (hlU : lU ∈ C.feasible) (hL : ∀ s, lossOf C {x, y} lM lU s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ (C.welfare lU s x + C.welfare lU s y) - (C.welfare lM s x + C.welfare lM s y))
    (hstr : ∃ s, (lam - 1) * L s < (C.welfare lU s x + C.welfare lU s y) - (C.welfare lM s x + C.welfare lM s y)) :
    ¬ C.Justified lM :=
  pair_reach (g := fun s => (C.welfare lU s x + C.welfare lU s y) - (C.welfare lM s x + C.welfare lM s y)) hxy hT hlam
    hlU h.rest (fun s => by ring) hL hcov hstr

theorem compensation_required_reach [DecidableEq W.Being] {lN lC : C.Law} {x y : W.Being} {gain L : C.State → ℝ}
    (hxy : x ≠ y) (hT : CostlyTransfers C {x, y} lam) (hlam : 1 ≤ lam) (hlC : lC ∈ C.feasible)
    (htot : ∀ s, C.welfare lC s x + C.welfare lC s y = C.welfare lN s x + C.welfare lN s y + gain s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lC s b)
    (hL : ∀ s, lossOf C {x, y} lN lC s ≤ L s) (hcov : ∀ s, (lam - 1) * L s ≤ gain s)
    (hstr : ∃ s, (lam - 1) * L s < gain s) : ¬ C.Justified lN :=
  pair_reach hxy hT hlam hlC hrest htot hL hcov hstr

theorem decider_duty_reach [DecidableEq W.Being] {lO lD : C.Law} {x y : W.Being} {gain L : C.State → ℝ}
    (hxy : x ≠ y) (hT : CostlyTransfers C {x, y} lam) (hlam : 1 ≤ lam) (hlD : lD ∈ C.feasible)
    (htot : ∀ s, C.welfare lD s x + C.welfare lD s y = C.welfare lO s x + C.welfare lO s y + gain s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lO s b ≤ C.welfare lD s b)
    (hL : ∀ s, lossOf C {x, y} lO lD s ≤ L s) (hcov : ∀ s, (lam - 1) * L s ≤ gain s)
    (hstr : ∃ s, (lam - 1) * L s < gain s) : ¬ C.Justified lO :=
  pair_reach hxy hT hlam hlD hrest htot hL hcov hstr

end Lex.Migrate.FamilyW
