/-
Lex.Bounded.Health: the results of `Lex.Health` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Health` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Health
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.Health.Bounded
open Contract (not_superior_of_floor superior_of_floor not_superior_of_lt not_superior_of_le not_justified_of_better
  superior_of_paretoBetter superior_irrefl total Transfers)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Behind the veil, liability alone is rejected where it cannot deter and approval costs less** (every chooser,
given transfers within reach). The group `G` the regime affects has the total `κ s - p₀ (h + k)` under liability, where the
seller does not test, and `κ s - costApprove …` under approval; nobody outside `G` is worse off under approval. -/
theorem liability_rejected [Nonempty C.State] {G : Finset W.Being} {lL lA : C.Law} {κ : C.State → ℝ}
    {c p₀ p₁ h k r e lag : ℝ} (hT : BoundedTransfers C G) (hA : lA ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lL s b ≤ C.welfare lA s b)
    (hL : ∀ s, total C G lL s = κ s - p₀ * (h + k)) (hAp : ∀ s, total C G lA s = κ s - costApprove c p₁ h r e lag)
    (hcost : c + (r + e + lag) < (p₀ - p₁) * h + p₀ * k) : ¬ C.Justified lL := by
  refine Contract.costlier_not_justified_bt hT hA hout hL hAp ?_
  simp only [costApprove, CostBenefit.costReg]
  linarith

end Lex.Health.Bounded

namespace Lex.Health.Bounded
open Contract (not_superior_of_floor superior_of_floor not_superior_of_lt not_superior_of_le not_justified_of_better
  superior_of_paretoBetter superior_irrefl total Transfers)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Behind the veil, approval is rejected where liability deters and the office costs more than the suits it saves**
(every chooser, given transfers within reach). Under liability the seller tests itself (total `κ s - (c + p₁ (h + k))`). -/
theorem approval_rejected_of_deters [Nonempty C.State] {G : Finset W.Being} {lL lA : C.Law} {κ : C.State → ℝ}
    {c p₁ h k r e lag : ℝ} (hT : BoundedTransfers C G) (hL' : lL ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lA s b ≤ C.welfare lL s b)
    (hL : ∀ s, total C G lL s = κ s - (c + p₁ * (h + k))) (hAp : ∀ s, total C G lA s = κ s - costApprove c p₁ h r e lag)
    (hk : p₁ * k < r + e + lag) : ¬ C.Justified lA := by
  refine Contract.costlier_not_justified_bt hT hL' hout hAp hL ?_
  simp only [costApprove, CostBenefit.costReg]
  linarith

end Lex.Health.Bounded

namespace Lex.Health.Bounded
open Contract (not_superior_of_floor superior_of_floor not_superior_of_lt not_superior_of_le not_justified_of_better
  superior_of_paretoBetter superior_irrefl total Transfers)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

open Classical in
/-- **A package that omits a treatment above the threshold is rejected** (every chooser, given transfers within reach). The group
`G` covered has the total `κ s` plus the package's net benefit; the threshold package is feasible; nobody outside `G`
is worse off under it. -/
theorem omission_not_justified [Nonempty C.State] {G : Finset W.Being} {lS lP : C.Law} {κ : C.State → ℝ}
    {ι : Type*} {U S : Finset ι} {g c : ι → ℝ} {k : ℝ} {i : ι}
    (hT : BoundedTransfers C G) (hP : lP ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lP s b)
    (hS : S ⊆ U) (hiU : i ∈ U) (hiS : i ∉ S) (hpos : 0 < g i - k * c i)
    (hlS : ∀ s, total C G lS s = κ s + ∑ j ∈ S, (g j - k * c j))
    (hlP : ∀ s, total C G lP s = κ s + ∑ j ∈ U.filter (fun j => 0 ≤ g j - k * c j), (g j - k * c j)) :
    ¬ C.Justified lS := by
  have h1 := package_add (S := S) (g := g) (c := c) (k := k) hiS hpos
  have h2 := package_optimal U (insert i S) (Finset.insert_subset hiU hS) g c k
  exact Contract.costlier_not_justified_bt (κ := κ) (x := -∑ j ∈ S, (g j - k * c j))
    (y := -∑ j ∈ U.filter (fun j => 0 ≤ g j - k * c j), (g j - k * c j)) hT hP hout
    (fun s => by rw [hlS s]; ring) (fun s => by rw [hlP s]; ring) (by linarith)

end Lex.Health.Bounded

