/-
Lex.Bounded.CostBenefit: the results of `Lex.CostBenefit` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.CostBenefit` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.CostBenefit
import Lex.BoundedTransfers

open Finset


namespace Lex.CostBenefit.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **With compensation the unweighted test decides (every chooser), given transfers within reach.** Under the one transfers
premise for the group `G` the measure affects: if the measure gives `G` at least the status quo's total in every state
and more in some, and leaves no one outside `G` worse off, the status quo is not justified. (The gain, shared out by
lump-sum transfers, is better for some and worse for none: core's `not_justified_of_redistribution`.) -/
theorem cba_compensated {G : Finset W.Being} {l l' : C.Law} (hT : BoundedTransfers C G) (hl : l ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare l s b)
    (hge : ∀ s, total C G l' s ≤ total C G l s) (hgt : ∃ s, total C G l' s < total C G l s) :
    ¬ C.Justified l' :=
  Contract.BoundedTransfers.not_justified_of_redistribution hT hl hout hge hgt

end Lex.CostBenefit.Bounded

namespace Lex.CostBenefit.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **The veil rejects the quota where marginal cost is steeper** (every chooser, given transfers within reach). Under the one
transfers premise for the group `G` the instrument affects, if the group's total is `κ s` plus the quota's net benefit
under `lQ` and `κ s` plus the price's under the feasible `lP`, marginal cost is strictly steeper than marginal benefit,
some state has a shock, and nobody outside `G` is worse off under `lP`, then `lQ` is not justified. -/
theorem quota_not_justified {G : Finset W.Being} {lQ lP : C.Law} {κ θ : C.State → ℝ} {b₀ β c₀ γ : ℝ}
    (hT : BoundedTransfers C G) (hP : lP ∈ C.feasible) (hγ : 0 < γ) (hβ : 0 ≤ β) (hβγ : β < γ)
    (hout : ∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lP s b)
    (hQ : ∀ s, total C G lQ s = κ s + wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ))
    (hPt : ∀ s, total C G lP s = κ s + wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)))
    (hθ : ∃ s, θ s ≠ 0) : ¬ C.Justified lQ := by
  refine Contract.BoundedTransfers.not_justified_of_redistribution hT hP hout (fun s => ?_) ?_
  · rw [hQ, hPt]
    linarith [prices_ge (b₀ := b₀) (c₀ := c₀) hγ hβ hβγ.le (θ s)]
  · obtain ⟨s, hs⟩ := hθ
    refine ⟨s, ?_⟩
    rw [hQ, hPt]
    have h1 := prices_ge (b₀ := b₀) (c₀ := c₀) hγ hβ hβγ.le (θ s)
    have h2 := price_sub_quota_ne (b₀ := b₀) (c₀ := c₀) hγ.ne' (by linarith) hs hβγ.ne
    have h3 : wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ) < wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)) :=
      lt_of_le_of_ne h1 fun e => h2 (by rw [e]; ring)
    linarith

end Lex.CostBenefit.Bounded

namespace Lex.CostBenefit.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **The veil rejects the price where marginal benefit is steeper** (every chooser, given transfers within reach): the mirror of
`quota_not_justified`, for thresholds and the floor. -/
theorem price_not_justified {G : Finset W.Being} {lQ lP : C.Law} {κ θ : C.State → ℝ} {b₀ β c₀ γ : ℝ}
    (hT : BoundedTransfers C G) (hQf : lQ ∈ C.feasible) (hγ : 0 < γ) (hβγ : γ < β)
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lQ s b)
    (hQ : ∀ s, total C G lQ s = κ s + wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ))
    (hPt : ∀ s, total C G lP s = κ s + wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)))
    (hθ : ∃ s, θ s ≠ 0) : ¬ C.Justified lP := by
  refine Contract.BoundedTransfers.not_justified_of_redistribution hT hQf hout (fun s => ?_) ?_
  · rw [hQ, hPt]
    linarith [quota_ge (b₀ := b₀) (c₀ := c₀) hγ hβγ.le (θ s)]
  · obtain ⟨s, hs⟩ := hθ
    refine ⟨s, ?_⟩
    rw [hQ, hPt]
    have h1 := quota_ge (b₀ := b₀) (c₀ := c₀) hγ hβγ.le (θ s)
    have h2 := price_sub_quota_ne (b₀ := b₀) (c₀ := c₀) hγ.ne' (by linarith) hs hβγ.ne'
    have h3 : wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)) < wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ) :=
      lt_of_le_of_ne h1 fun e => h2 (by rw [e]; ring)
    linarith

end Lex.CostBenefit.Bounded

