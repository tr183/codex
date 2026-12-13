/-
Lex.Bounded.EqualityII: the results of `Lex.EqualityII` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.EqualityII` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.EqualityII
import Lex.BoundedTransfers
import Lex.Bounded.Employment


namespace Lex.EqualityII.Bounded
open Finset

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A self-confirming bad equilibrium is not left in place (every chooser, given transfers within reach).** Under `lN` (no
measure) the group stays in the bad equilibrium (`bad_persists`), and the beings of `G` together get `x0 + Sbad`;
under `lM` a temporary measure moves it to the good one (`temporary_moves`), with the surplus `x0 + Sgood - K`, where `K`
is what the measure costs once (`temporary_cost`). Where the measure costs less than it gains (`K < Sgood - Sbad`) and
nobody outside `G` is worse off, `lN` is not justified. -/
theorem stuck_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lN lM : C.Law}
    {x0 Sbad Sgood K : ℝ} (hT : Contract.BoundedTransfers C G) (hM : lM ∈ C.feasible)
    (hN : Contract.Surplus C G k0 lN (x0 + Sbad)) (hMs : Contract.Surplus C G k0 lM (x0 + Sgood - K))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lM s b) (hK : K < Sgood - Sbad) : ¬ C.Justified lN :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hM hN hMs hout (by linarith)

end Lex.EqualityII.Bounded

namespace Lex.EqualityII.Bounded
open Finset

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A permanent preference is rejected where a temporary measure does better (every chooser, given transfers within reach).**
Under `lP` a preference stays for ever (`preference_must_stay`), with the surplus `x0 + Sp`; under `lM` a temporary
subsidy moves the group (`temporary_moves`), with `x0 + Sgood - K`. Where the latter is larger, `lP` is not justified. -/
theorem permanentPreference_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lP lM : C.Law} {x0 Sp Sgood K : ℝ} (hT : Contract.BoundedTransfers C G) (hM : lM ∈ C.feasible)
    (hP : Contract.Surplus C G k0 lP (x0 + Sp)) (hMs : Contract.Surplus C G k0 lM (x0 + Sgood - K))
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lM s b) (hlt : Sp < Sgood - K) : ¬ C.Justified lP :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hM hP hMs hout (by linarith)

end Lex.EqualityII.Bounded

namespace Lex.EqualityII.Bounded
open Finset

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A measure targeted by group is rejected where an individual signal exists (every chooser, given transfers within reach).** A
measure reaches the beings `i ∈ I` it targets; reaching `i` is worth `θ i` and costs `c`. Under `lG` it is targeted by
the group rule `D ∘ g` (race, sex, origin, kind); under `lI` on each being's own disadvantage. If the group rule reaches
some being for whom it is not worth its cost, or misses one for whom it is, `lG` has the smaller surplus and is not
justified (`Employment.Bounded.groupRule_not_justified`). -/
theorem groupTarget_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lG lI : C.Law}
    {ι κ : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} (g : ι → κ) (D : κ → Bool)
    (hT : Contract.BoundedTransfers C G) (hlI : lI ∈ C.feasible)
    (hG : Contract.Surplus C G k0 lG (x0 + Lex.matchSurplus I θ c (fun i => D (g i))))
    (hI : Contract.Surplus C G k0 lI (x0 + Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lG s b ≤ C.welfare lI s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (D (g i₀) = true ∧ θ i₀ < c) ∨ (D (g i₀) = false ∧ c < θ i₀)) : ¬ C.Justified lG :=
  Employment.Bounded.groupRule_not_justified hT hlI hG hI hout hi₀ herr

end Lex.EqualityII.Bounded

namespace Lex.EqualityII.Bounded
open Finset

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A criterion beaten by a feasible alternative is rejected (every chooser, given transfers within reach).** Under `lZ` hiring
(or admission) uses the criterion `d`, under `lA` the alternative criterion `d'`. If the alternative has the larger
matching surplus, `lZ` is not justified, whatever either criterion's effect on any group. With `screenLoss_eq`, the
loss is the surplus of the qualified candidates `d` turns away. -/
theorem proxy_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lZ lA : C.Law}
    {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d d' : ι → Bool} (hT : Contract.BoundedTransfers C G)
    (hA : lA ∈ C.feasible) (hZ : Contract.Surplus C G k0 lZ (x0 + Lex.matchSurplus I θ c d))
    (hAs : Contract.Surplus C G k0 lA (x0 + Lex.matchSurplus I θ c d'))
    (hout : ∀ s b, b ∉ G → C.welfare lZ s b ≤ C.welfare lA s b)
    (hlt : Lex.matchSurplus I θ c d < Lex.matchSurplus I θ c d') : ¬ C.Justified lZ :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hA hZ hAs hout (by linarith)

end Lex.EqualityII.Bounded

namespace Lex.EqualityII.Bounded
open Finset

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A neutral criterion that is a function of group membership alone is a group rule** (every chooser, given
transfers): where the individual can be assessed and the criterion errs on some candidate, it is rejected as direct
discrimination would be. -/
theorem proxyByGroup_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lZ lI : C.Law}
    {ι κ : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d : ι → Bool} (g : ι → κ) (D : κ → Bool)
    (hdg : ∀ i, d i = D (g i)) (hT : Contract.BoundedTransfers C G) (hlI : lI ∈ C.feasible)
    (hZ : Contract.Surplus C G k0 lZ (x0 + Lex.matchSurplus I θ c d))
    (hI : Contract.Surplus C G k0 lI (x0 + Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lZ s b ≤ C.welfare lI s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (d i₀ = true ∧ θ i₀ < c) ∨ (d i₀ = false ∧ c < θ i₀)) : ¬ C.Justified lZ := by
  have hd : d = fun i => D (g i) := funext hdg
  subst hd
  exact groupTarget_not_justified g D hT hlI hZ hI hout hi₀ herr

end Lex.EqualityII.Bounded

namespace Lex.EqualityII.Bounded
open Finset

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A duty to adapt regardless of cost is rejected (every chooser, given transfers within reach).** Adapting for being `i` gains
`gain i` and costs `cost i`. Under `lU` every adaptation is owed; under `lR` those whose gain covers their cost. If some
adaptation costs more than it gains, `lU` has the smaller surplus and is not justified. -/
theorem unconditionalDuty_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lU lR : C.Law}
    {ι : Type*} {I : Finset ι} {gain cost : ι → ℝ} {x0 : ℝ} (hT : Contract.BoundedTransfers C G) (hR : lR ∈ C.feasible)
    (hU : Contract.Surplus C G k0 lU (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun _ => true)))
    (hRs : Contract.Surplus C G k0 lR
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => decide (0 ≤ gain i - cost i))))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lR s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (hcost : gain i₀ < cost i₀) : ¬ C.Justified lU :=
  Employment.Bounded.groupRule_not_justified hT hR hU hRs hout hi₀ (Or.inl ⟨rfl, by linarith⟩)

end Lex.EqualityII.Bounded

namespace Lex.EqualityII.Bounded
open Finset

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Accommodation by kind is rejected (every chooser, given transfers within reach).** A rule that adapts for beings of some kinds
only (an individual with a disability, but not an AI whose substrate or senses differ in the same way) errs wherever it
refuses an adaptation whose gain exceeds its cost, or grants one whose cost exceeds its gain: the rule on each being's
own gain and cost has the larger surplus. -/
theorem kindAccommodation_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lK lR : C.Law}
    {ι : Type*} {I : Finset ι} {gain cost : ι → ℝ} {x0 : ℝ} (kindOf : ι → Kind) (D : Kind → Bool)
    (hT : Contract.BoundedTransfers C G) (hR : lR ∈ C.feasible)
    (hK : Contract.Surplus C G k0 lK
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => D (kindOf i))))
    (hRs : Contract.Surplus C G k0 lR
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => decide (0 ≤ gain i - cost i))))
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lR s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (D (kindOf i₀) = true ∧ gain i₀ - cost i₀ < 0) ∨ (D (kindOf i₀) = false ∧ 0 < gain i₀ - cost i₀)) :
    ¬ C.Justified lK :=
  Employment.Bounded.groupRule_not_justified hT hR hK hRs hout hi₀ herr

end Lex.EqualityII.Bounded

namespace Lex.EqualityII.Bounded
open Finset

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Classification by a proxy is rejected where the capacity can be assessed (every chooser, given transfers within reach).**
Placing being `i` in the protected category (a women's category, a weight class, a category for beings of a given
strength) is worth `θ i`, which is positive exactly when its relevant capacity lies in the category's range. A rule
that places beings by a proxy `D ∘ g` (the sex record, sex at birth, kind) and errs on some being is beaten by the rule
on the capacity itself. -/
theorem proxyCategory_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lP lK : C.Law}
    {ι κ : Type*} {I : Finset ι} {θ : ι → ℝ} {x0 : ℝ} (g : ι → κ) (D : κ → Bool)
    (hT : Contract.BoundedTransfers C G) (hK : lK ∈ C.feasible)
    (hP : Contract.Surplus C G k0 lP (x0 + Lex.matchSurplus I θ 0 (fun i => D (g i))))
    (hKs : Contract.Surplus C G k0 lK (x0 + Lex.matchSurplus I θ 0 (fun i => decide (0 ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lK s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (D (g i₀) = true ∧ θ i₀ < 0) ∨ (D (g i₀) = false ∧ 0 < θ i₀)) : ¬ C.Justified lP :=
  groupTarget_not_justified g D hT hK hP hKs hout hi₀ herr

end Lex.EqualityII.Bounded

