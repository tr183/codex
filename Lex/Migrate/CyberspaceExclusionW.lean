import Lex.Cyberspace
import Lex.Migrate.PropertyW

namespace Lex.Migrate.CyberspaceExclusionW

open Lex.Contract

variable {W : World} {C : Contract W}

theorem nonrival_exclusion_rejected_W {ι : Type*} [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law}
    {U : Finset ι} {θ : ι → ℝ} {p : ℝ} {κ : C.State → ℝ} {lam M : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlo : lo ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lx s = κ s + Property.excluded θ U p)
    (ho : ∀ s, Contract.total C G lo s = κ s + ∑ i ∈ U, θ i)
    (hM : ∀ s, lossOf C G lx lo s ≤ M) (hcov : max (lam - 1) 0 * M < ∑ i ∈ U, θ i - Property.excluded θ U p) :
    ¬ C.Justified lx :=
  PropertyW.exclusion_not_justified_W hT hlam hlo hout hx ho hM hcov

end Lex.Migrate.CyberspaceExclusionW
