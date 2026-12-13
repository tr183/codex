/-
Lex.Bounded.Litigation: the results of `Lex.Litigation` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Litigation` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Litigation
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.Litigation.Bounded
open Contract (superior_of_paretoBetter not_justified_of_superior not_justified_of_better prefers_of_expect
  superior_of_expect expect_le_of_floor mass sum_ite_prop act_ne_of_lt exists_bad Transfers Redistributable
  not_justified_of_redistribution not_justified_of_surplus total superior_of_pair PairNoBetter value_eq_states
  subset_upto not_superior_of_lt not_superior_of_floorOn two_point Waste Selects prefers_of_sure superior_of_sure
  Abuse WrongedOnly welfare_eq_of_windfall)

open Selection

variable {W : World} {C : Contract W}

variable {ι : Type*}

open Lex.Contract (BoundedTransfers)

/-- **(003.44) The veil rejects a fee that leaves suits mismatched (every chooser, given transfers within reach).** Where the group
of plaintiffs, defendants, those the suits protect and the taxpayers gets a common part plus the social value of the
suits brought (`Selects`), a law whose fee leads some case of positive weight to be decided against its social value
is not justified, if a law with the corrective fee is feasible and transfers within the group are. -/
theorem suit_fee_not_justified {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w : ι → ℝ} {κ : C.State → ℝ}
    {J Δ cp cd cs : ι → ℝ} {τ : ℝ} {l l' : C.Law} [Nonempty C.State]
    (h : Lex.Contract.Selects C G I w (fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) κ l (suesWith J cp τ))
    (h' : Lex.Contract.Selects C G I w (fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) κ l'
      (Lex.Selection.best fun i => socialValue (Δ i) (cp i) (cd i) (cs i)))
    (hw : ∀ i ∈ I, 0 ≤ w i) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {i₀ : ι} (hi : i₀ ∈ I)
    (hw₀ : 0 < w i₀) (hm : Lex.Selection.Mismatch (fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) (suesWith J cp τ) i₀)
    (hT : BoundedTransfers C G) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  h.not_justified_bt h' hw hout hi hw₀ hm hT hf

end Lex.Litigation.Bounded

namespace Lex.Litigation.Bounded
open Contract (superior_of_paretoBetter not_justified_of_superior not_justified_of_better prefers_of_expect
  superior_of_expect expect_le_of_floor mass sum_ite_prop act_ne_of_lt exists_bad Transfers Redistributable
  not_justified_of_redistribution not_justified_of_surplus total superior_of_pair PairNoBetter value_eq_states
  subset_upto not_superior_of_lt not_superior_of_floorOn two_point Waste Selects prefers_of_sure superior_of_sure
  Abuse WrongedOnly welfare_eq_of_windfall)

open Selection

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(003.48) The veil requires collective redress where it is worth its cost (every chooser, given transfers within reach).** In a
class of cases where no individual suit is brought (the law without collective redress decides every case "no suit")
and the collective action has positive social value in some case of positive weight (its deterrence exceeds its
costs), the law without collective redress is not justified, if a law that brings the collective action exactly
where it has positive value is feasible and transfers within the group are. -/
theorem collective_required {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ} {κ : C.State → ℝ}
    {lI lA : C.Law} [Nonempty C.State] (hI : Lex.Contract.Selects C G I w v κ lI fun _ => false)
    (hA : Lex.Contract.Selects C G I w v κ lA (Lex.Selection.best v)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lA s b) {i₀ : ι} (hi : i₀ ∈ I) (hw₀ : 0 < w i₀)
    (hv : 0 < v i₀) (hT : BoundedTransfers C G) (hf : lA ∈ C.feasible) : ¬ C.Justified lI :=
  hI.not_justified_bt hA hw hout hi hw₀ (Or.inr ⟨rfl, hv⟩) hT hf

end Lex.Litigation.Bounded

namespace Lex.Litigation.Bounded
open Contract (superior_of_paretoBetter not_justified_of_superior not_justified_of_better prefers_of_expect
  superior_of_expect expect_le_of_floor mass sum_ite_prop act_ne_of_lt exists_bad Transfers Redistributable
  not_justified_of_redistribution not_justified_of_surplus total superior_of_pair PairNoBetter value_eq_states
  subset_upto not_superior_of_lt not_superior_of_floorOn two_point Waste Selects prefers_of_sure superior_of_sure
  Abuse WrongedOnly welfare_eq_of_windfall)

open Selection

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(003.49) The veil rejects a ban on contingency fees and funding where it blocks suits worth bringing (every
chooser, given transfers within reach).** In a class of claims whose holders cannot pay a lawyer in advance, a ban decides every
case "no suit"; if some claim of positive weight has positive social value (Shavell's test, section 2), the ban is not
justified where the law permitting contingency fees and funding (which brings the claims worth bringing) is feasible
and transfers within the group are. -/
theorem ban_not_justified {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ} {κ : C.State → ℝ}
    {lB lC : C.Law} [Nonempty C.State] (hB : Lex.Contract.Selects C G I w v κ lB fun _ => false)
    (hC : Lex.Contract.Selects C G I w v κ lC (Lex.Selection.best v)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lC s b) {i₀ : ι} (hi : i₀ ∈ I) (hw₀ : 0 < w i₀)
    (hv : 0 < v i₀) (hT : BoundedTransfers C G) (hf : lC ∈ C.feasible) : ¬ C.Justified lB :=
  collective_required hB hC hw hout hi hw₀ hv hT hf

end Lex.Litigation.Bounded

namespace Lex.Litigation.Bounded
open Contract (superior_of_paretoBetter not_justified_of_superior not_justified_of_better prefers_of_expect
  superior_of_expect expect_le_of_floor mass sum_ite_prop act_ne_of_lt exists_bad Transfers Redistributable
  not_justified_of_redistribution not_justified_of_surplus total superior_of_pair PairNoBetter value_eq_states
  subset_upto not_superior_of_lt not_superior_of_floorOn two_point Waste Selects prefers_of_sure superior_of_sure
  Abuse WrongedOnly welfare_eq_of_windfall)

open Selection

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(003.54) The veil rejects a limitation rule that allows suits of negative value or bars suits of positive value
(every chooser, given transfers within reach).** Over the times `range N`, a law whose rule mismatches some time of positive weight
is not justified where the law allowing suits exactly where they have positive value (a period, by
`best_is_period`) is feasible and transfers within the group are. -/
theorem limitation_not_justified {G : Finset W.Being} {N : ℕ} {w D : ℕ → ℝ} {κ : C.State → ℝ} {lX lP : C.Law}
    {d : ℕ → Bool} [Nonempty C.State] (hX : Lex.Contract.Selects C G (Finset.range N) w D κ lX d)
    (hP : Lex.Contract.Selects C G (Finset.range N) w D κ lP (Lex.Selection.best D)) (hw : ∀ i ∈ Finset.range N, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lP s b) {t₀ : ℕ} (ht : t₀ < N) (hw₀ : 0 < w t₀)
    (hm : Lex.Selection.Mismatch D d t₀) (hT : BoundedTransfers C G) (hf : lP ∈ C.feasible) : ¬ C.Justified lX :=
  hX.not_justified_bt hP hw hout (Finset.mem_range.2 ht) hw₀ hm hT hf

end Lex.Litigation.Bounded

