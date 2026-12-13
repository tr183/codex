/-
Lex.Bounded.Cyberspace: the results of `Lex.Cyberspace` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Cyberspace` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Cyberspace
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.Cyberspace.Bounded
variable {X : Type*}

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(c) A minimum standard beats liability alone where liability cannot reach efficient security (every
chooser).** Under S with the social costs of the seller's care under liability (`xA`) and at the standard (`xs`,
efficient), and transfers for `G`: if the care chosen under liability is not efficient (as with untraceable harm), the
law with liability alone is not justified. -/
theorem standard_beats_liability [Nonempty C.State] {c π : X → ℝ} {H : ℝ} {xA xs : X} {G : Finset W.Being}
    {lL lS : C.Law} {κ : C.State → ℝ}
    (h : Contract.SocialCost C G lL lS κ (Torts.socialCost c π H xA) (Torts.socialCost c π H xs))
    (hT : Contract.BoundedTransfers C G) (hf : lS ∈ C.feasible) (hs : Torts.EfficientCare c π H xs)
    (hne : ¬ Torts.EfficientCare c π H xA) : ¬ C.Justified lL := by
  refine h.not_justified_bt hT hf ?_
  obtain ⟨y, hy⟩ := not_forall.1 hne
  exact lt_of_le_of_lt (hs y) (not_le.1 hy)

end Lex.Cyberspace.Bounded

namespace Lex.Cyberspace.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(007.22) A digital services tax on gross revenue is not justified (every chooser)** under S and transfers, where
the activities it shuts down (`turnover_shuts`) lose the surplus `σ > 0` and a profit tax (`lP`), which shuts none
(`profit_tax_keeps`), is feasible. -/
theorem dst_not_justified [Nonempty C.State] {G : Finset W.Being} {lD lP : C.Law} {κ : C.State → ℝ} {σ : ℝ}
    (h : Contract.SocialCost C G lD lP κ σ 0) (hT : Contract.BoundedTransfers C G) (hf : lP ∈ C.feasible) (hσ : 0 < σ) :
    ¬ C.Justified lD :=
  h.not_justified_bt hT hf hσ

end Lex.Cyberspace.Bounded

