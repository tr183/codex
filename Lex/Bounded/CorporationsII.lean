/-
Lex.Bounded.CorporationsII: the results of `Lex.CorporationsII` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.CorporationsII` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.CorporationsII
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.CorporationsII.Bounded
open Contract (Alloc gated Waste Choice Sorting)
open Corporations (EfficientCare cappedCost)

variable {W : World} {C : Contract W}

variable {G : Finset W.Being} {lU lM : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {g : C.State → ι → ℝ} {maj : C.State → ι → Prop}

open Lex.Contract (BoundedTransfers)

/-- **Majority for fundamental changes is rejected (every chooser, given transfers within reach).** The items are the fundamental
changes proposed; `g s i` is the partners' total gain from change `i`. Under unanimity with side payments a change is
made exactly when it raises the total (`unanimity_adopts_iff`), so that law is the efficient allocation; a majority
rule that makes some change lowering the total is then not justified. -/
theorem majorityFundamental_not_justified (hM : Alloc C G lM I base g maj)
    (hU : Alloc C G lU I base g fun s i => 0 < g s i)
    (hout : ∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lU s b)
    (herr : ∃ s, ∃ i ∈ I, maj s i ∧ g s i < 0) (hT : Contract.BoundedTransfers C G) (hf : lU ∈ C.feasible) :
    ¬ C.Justified lM := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact Contract.Alloc.not_justified_bt hM hU hout ⟨s, i, hi, Or.inl ⟨h1, h2⟩⟩ hT hf

end Lex.CorporationsII.Bounded

namespace Lex.CorporationsII.Bounded
open Contract (Alloc gated Waste Choice Sorting)
open Corporations (EfficientCare cappedCost)

variable {W : World} {C : Contract W}

variable {G : Finset W.Being} {lN lK lS : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {d : C.State → ι → ℝ} {slack : C.State → ℝ}

open Lex.Contract (BoundedTransfers)

/-- **The law without a solvency test is rejected (every chooser, given transfers within reach).** The items are the
distributions proposed; distribution `i` in state `s` is `d s i`, and the entity's slack (assets less debts) is
`slack s`. The solvency test sorts: distributions within the slack are of no negative value (the owners' better use of
funds), those beyond it of no positive value (stripping). If some distribution beyond the slack destroys value, the
law that lets every distribution through is not justified where the test is feasible. -/
theorem noTest_not_justified (hS : Lex.Contract.Sorting v fun s i => d s i ≤ slack s)
    (hN : Alloc C G lN I base v fun _ _ => True) (hE : Alloc C G lS I base v fun s i => d s i ≤ slack s)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lS s b)
    (herr : ∃ s, ∃ i ∈ I, slack s < d s i ∧ v s i < 0) (hT : Contract.BoundedTransfers C G) (hf : lS ∈ C.feasible) :
    ¬ C.Justified lN := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact hS.all_not_justified_bt hN hE hout ⟨s, i, hi, not_le.2 h1, h2⟩ hT hf

end Lex.CorporationsII.Bounded

namespace Lex.CorporationsII.Bounded
open Contract (Alloc gated Waste Choice Sorting)
open Corporations (EfficientCare cappedCost)

variable {W : World} {C : Contract W}

variable {G : Finset W.Being} {lN lK lS : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {d : C.State → ι → ℝ} {slack : C.State → ℝ}

open Lex.Contract (BoundedTransfers)

/-- **The legal-capital rule is rejected (every chooser, given transfers within reach).** It allows a distribution only within the
slack less the stated capital `K`. If some distribution within the slack but beyond `slack - K` is of positive
value, the capital rule errs against the solvency test and is not justified where the test is feasible. -/
theorem capitalRule_not_justified {K : ℝ} (hS : Lex.Contract.Sorting v fun s i => d s i ≤ slack s)
    (hX : Alloc C G lK I base v fun s i => d s i ≤ slack s - K)
    (hE : Alloc C G lS I base v fun s i => d s i ≤ slack s)
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lS s b)
    (herr : ∃ s, ∃ i ∈ I, slack s - K < d s i ∧ d s i ≤ slack s ∧ 0 < v s i) (hT : Contract.BoundedTransfers C G)
    (hf : lS ∈ C.feasible) : ¬ C.Justified lK := by
  obtain ⟨s, i, hi, h1, h2, h3⟩ := herr
  exact hS.not_justified_bt hX hE hout ⟨s, i, hi, Or.inr ⟨h2, not_le.2 h1, h3⟩⟩ hT hf

end Lex.CorporationsII.Bounded

namespace Lex.CorporationsII.Bounded
open Contract (Alloc gated Waste Choice Sorting)
open Corporations (EfficientCare cappedCost)

variable {W : World} {C : Contract W}

variable {G : Finset W.Being} {lN lK lS : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {d : C.State → ι → ℝ} {slack : C.State → ℝ}

variable {t val debt assets : C.State → ι → ℝ}

open Lex.Contract (BoundedTransfers)

/-- **The law without avoidance of fraudulent transfers is rejected (every chooser, given transfers within reach).** The items are
transfers to insiders: `t` given, `val` received, `assets` and `debt` of the transferor. The avoidance test (a transfer
stands unless it is for less than equivalent value and leaves the transferor unable to pay: `transfer_harm_iff`)
sorts; if some transfer that fails it destroys value, the law that lets every transfer stand is not justified. -/
theorem noAvoidance_not_justified
    (hS : Lex.Contract.Sorting v fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i))
    (hN : Alloc C G lN I base v fun _ _ => True)
    (hE : Alloc C G lS I base v fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lS s b)
    (herr : ∃ s, ∃ i ∈ I, (val s i < t s i ∧ assets s i - t s i + val s i < debt s i) ∧ v s i < 0)
    (hT : Contract.BoundedTransfers C G) (hf : lS ∈ C.feasible) : ¬ C.Justified lN := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact hS.all_not_justified_bt hN hE hout ⟨s, i, hi, not_not.2 h1, h2⟩ hT hf

end Lex.CorporationsII.Bounded

namespace Lex.CorporationsII.Bounded
open Contract (Alloc gated Waste Choice Sorting)
open Corporations (EfficientCare cappedCost)

variable {W : World} {C : Contract W}

variable {G : Finset W.Being} {lN lK lS : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {d : C.State → ι → ℝ} {slack : C.State → ℝ}

variable {t val debt assets : C.State → ι → ℝ}

open Lex.Contract (BoundedTransfers)

/-- **Avoiding every insider transfer is rejected too (every chooser, given transfers within reach)**: a rule that avoids every
transfer to an insider errs where an insider transfer that passes the test is of positive value (a loan, a sale at
value, a rescue). -/
theorem overAvoidance_not_justified
    (hS : Lex.Contract.Sorting v fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i))
    (hX : Alloc C G lK I base v fun _ _ => False)
    (hE : Alloc C G lS I base v fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i))
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lS s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i) ∧ 0 < v s i)
    (hT : Contract.BoundedTransfers C G) (hf : lS ∈ C.feasible) : ¬ C.Justified lK :=
  hS.none_not_justified_bt hX hE hout herr hT hf

end Lex.CorporationsII.Bounded

namespace Lex.CorporationsII.Bounded
open Contract (Alloc gated Waste Choice Sorting)
open Corporations (EfficientCare cappedCost)

variable {W : World} {C : Contract W}

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {unver : C.State → ι → Prop}

open Lex.Contract (BoundedTransfers)

/-- **A ban on the non-profit form is rejected (every chooser, given transfers within reach).** The items are the activities
(sectors, causes); `v s i` is what the non-profit form adds over the best for-profit form, and `unver s i` says that
quality there cannot be verified and the slack is small. Hansmann's test sorts (`np_gain_iff`, `fp_beats_np`): where it
passes the non-profit adds value, elsewhere it does not. If some activity passes and the form adds value, the ban is
not justified where Hansmann's rule is feasible. -/
theorem nonprofitBan_not_justified (hS : Lex.Contract.Sorting v unver) (hX : Alloc C G lX I base v fun _ _ => False)
    (hE : Alloc C G lE I base v unver) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, unver s i ∧ 0 < v s i) (hT : Contract.BoundedTransfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX :=
  hS.none_not_justified_bt hX hE hout herr hT hf

end Lex.CorporationsII.Bounded

namespace Lex.CorporationsII.Bounded
open Contract (Alloc gated Waste Choice Sorting)
open Corporations (EfficientCare cappedCost)

variable {W : World} {C : Contract W}

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {unver : C.State → ι → Prop}

open Lex.Contract (BoundedTransfers)

/-- **A mandate of the non-profit form is rejected too (every chooser, given transfers within reach)**: it errs where quality is
verifiable and the non-profit's slack loses value (`fp_beats_np`). So the non-profit form, and any privilege it
carries, is justified where quality cannot be verified, and only there. -/
theorem nonprofitMandate_not_justified (hS : Lex.Contract.Sorting v unver) (hX : Alloc C G lX I base v fun _ _ => True)
    (hE : Alloc C G lE I base v unver) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ unver s i ∧ v s i < 0) (hT : Contract.BoundedTransfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX :=
  hS.all_not_justified_bt hX hE hout herr hT hf

end Lex.CorporationsII.Bounded

namespace Lex.CorporationsII.Bounded
open Contract (Alloc gated Waste Choice Sorting)
open Corporations (EfficientCare cappedCost)

variable {W : World} {C : Contract W}

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {unver : C.State → ι → Prop}

variable {cheaper : C.State → ι → Prop}

open Lex.Contract (BoundedTransfers)

/-- **A law that confines ownership to investors is rejected (every chooser, given transfers within reach).** The items are firms;
`v s i` is what ownership by the cheapest patron class saves over investor ownership (`ownership_efficient_iff`), and
`cheaper s i` says that some other class is the cheaper owner there. If in some firm another class is cheaper and
saves something, the investor-only law is not justified where free choice of the owner class is feasible. -/
theorem investorOnly_not_justified (hS : Lex.Contract.Sorting v cheaper) (hX : Alloc C G lX I base v fun _ _ => False)
    (hE : Alloc C G lE I base v cheaper) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, cheaper s i ∧ 0 < v s i) (hT : Contract.BoundedTransfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX :=
  hS.none_not_justified_bt hX hE hout herr hT hf

end Lex.CorporationsII.Bounded

namespace Lex.CorporationsII.Bounded
open Contract (Alloc gated Waste Choice Sorting)
open Corporations (EfficientCare cappedCost)

variable {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ} {passes : C.State → ι → Prop}

open Lex.Contract (BoundedTransfers)

/-- **Mandatory codetermination everywhere is rejected (every chooser, given transfers within reach).** The items are firms;
`v s i` is what the workers' voice adds (the loss it avoids, less its decision cost), and `passes s i` is the
codetermination test (the workers bear an uncovered residual stake and the voice avoids more than it costs). The test
sorts; where some firm fails it and the voice costs something (at-will workers without specific investment, B55),
the mandate is not justified. -/
theorem codeterminationMandate_not_justified (hS : Lex.Contract.Sorting v passes) (hX : Alloc C G lX I base v fun _ _ => True)
    (hE : Alloc C G lE I base v passes) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ passes s i ∧ v s i < 0) (hT : Contract.BoundedTransfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX :=
  hS.all_not_justified_bt hX hE hout herr hT hf

end Lex.CorporationsII.Bounded

namespace Lex.CorporationsII.Bounded
open Contract (Alloc gated Waste Choice Sorting)
open Corporations (EfficientCare cappedCost)

variable {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ} {passes : C.State → ι → Prop}

open Lex.Contract (BoundedTransfers)

/-- **A ban on codetermination is rejected too (every chooser, given transfers within reach)**: it errs where some firm passes the
test and the voice adds value (workers with uncovered firm-specific stakes, decisions no contract can fix). -/
theorem codeterminationBan_not_justified (hS : Lex.Contract.Sorting v passes) (hX : Alloc C G lX I base v fun _ _ => False)
    (hE : Alloc C G lE I base v passes) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, passes s i ∧ 0 < v s i) (hT : Contract.BoundedTransfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX :=
  hS.none_not_justified_bt hX hE hout herr hT hf

end Lex.CorporationsII.Bounded

