import Lex.CulturalProperty
import Lex.Migrate.ReachA

namespace Lex.Migrate.CulturalPropertyW

open Contract Lex.CulturalProperty Lex.Migrate.ReachA

variable {W : World} {C : Contract W} {lam : ℝ}

theorem stolenWork_owner_wins_reach [Nonempty C.State] [DecidableEq W.Being] {o bu : W.Being}
    (hT : CostlyTransfers C {o, bu} lam) (hlam : 1 ≤ lam) {lKeep lReturn : C.Law} (hR : lReturn ∈ C.feasible)
    {κ : C.State → ℝ} {k a L M : ℝ}
    (hout : ∀ s c, c ∉ ({o, bu} : Finset W.Being) → C.welfare lKeep s c ≤ C.welfare lReturn s c)
    (hK : ∀ s, total C {o, bu} lKeep s = κ s - PropertyII.borne a L)
    (hRt : ∀ s, total C {o, bu} lReturn s = κ s - PropertyII.borne k L)
    (hM : ∀ s, lossOf C {o, bu} lKeep lReturn s ≤ M)
    (hcov : (lam - 1) * M < PropertyII.borne a L - PropertyII.borne k L) : ¬ C.Justified lKeep :=
  not_justified_of_gain_reach hT hlam hR hout (fun s => by rw [hK s, hRt s]; ring) hM hcov

theorem costlyBan_not_justified_reach [Nonempty C.State] {G : Finset W.Being} (hT : CostlyTransfers C G lam)
    (hlam : 1 ≤ lam) {lB lO : C.Law} (hO : lO ∈ C.feasible) {κ : C.State → ℝ} {vf vd g M : ℝ}
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lO s b)
    (hB : ∀ s, total C G lB s = κ s + (vd + g)) (hOt : ∀ s, total C G lO s = κ s + optionSurplus vf vd g)
    (hM : ∀ s, lossOf C G lB lO s ≤ M) (hcov : (lam - 1) * M < optionSurplus vf vd g - (vd + g)) :
    ¬ C.Justified lB :=
  not_justified_of_total_costly hT hlam hO hout hB hOt hM hcov

end Lex.Migrate.CulturalPropertyW
