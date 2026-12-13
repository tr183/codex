/-
Lex.Bounded.QuickWins: the results of `Lex.QuickWins` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.QuickWins` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.QuickWins
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.QuickWins.Bounded
open Contract

variable {W : World} {C : Contract W}

open TradeII

open Lex.Contract (BoundedTransfers)

/-- **Rebating is not justified where both charge** (every chooser, given transfers within reach; X33(2)(a)). Where the law
rebating the home charge and the law keeping it differ, for the group concerned, only in the surplus of the export
market, and the market abroad charges `f > 0`, the rebate is not justified. -/
theorem rebate_not_justified [Nonempty C.State] {G : Finset W.Being} {lR lK : C.Law} {κ : C.State → ℝ}
    {c h f : ℝ} (hT : Contract.BoundedTransfers C G) (hlK : lK ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lR s x ≤ C.welfare lK s x)
    (hR : ∀ s, total C G lR s = κ s + mWorld c h 0 f) (hK : ∀ s, total C G lK s = κ s + mWorld c h h f)
    (hh : 0 < h) (hf : 0 < f) : ¬ C.Justified lR :=
  BoundedTransfers.not_justified_of_total hT hlK hout hR hK ((keep_better_iff hh).2 hf)

end Lex.QuickWins.Bounded

namespace Lex.QuickWins.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **One verifier is not justified where a second is worth its cost** (every chooser, given transfers within reach; M33(3)).
With misuse attempted with chance `π`, harm `H`, the second verifier's cost `c` below `π (1 - p)(e - j) H`, the law
with one verifier is not justified. -/
theorem one_verifier_not_justified [Nonempty C.State] {G : Finset W.Being} {l1 l2 : C.Law} {κ : C.State → ℝ}
    {π H c p e j : ℝ} (hT : Contract.BoundedTransfers C G) (hl2 : l2 ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare l1 s x ≤ C.welfare l2 s x)
    (h1 : ∀ s, total C G l1 s = κ s + -(π * missChance p e * H))
    (h2 : ∀ s, total C G l2 s = κ s + (-c - π * missChance p j * H))
    (hc : c < π * ((1 - p) * (e - j)) * H) : ¬ C.Justified l1 := by
  refine BoundedTransfers.not_justified_of_total hT hl2 hout h1 h2 ?_
  have key : π * missChance p e * H - π * missChance p j * H = π * ((1 - p) * (e - j)) * H := by
    unfold missChance
    ring
  linarith

end Lex.QuickWins.Bounded

namespace Lex.QuickWins.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A second verifier is not justified where it costs more than it saves** (every chooser, given transfers within reach). -/
theorem two_verifiers_not_justified [Nonempty C.State] {G : Finset W.Being} {l1 l2 : C.Law} {κ : C.State → ℝ}
    {π H c p e j : ℝ} (hT : Contract.BoundedTransfers C G) (hl1 : l1 ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare l2 s x ≤ C.welfare l1 s x)
    (h1 : ∀ s, total C G l1 s = κ s + -(π * missChance p e * H))
    (h2 : ∀ s, total C G l2 s = κ s + (-c - π * missChance p j * H))
    (hc : π * ((1 - p) * (e - j)) * H < c) : ¬ C.Justified l2 := by
  refine BoundedTransfers.not_justified_of_total hT hl1 hout h2 h1 ?_
  have key : π * missChance p e * H - π * missChance p j * H = π * ((1 - p) * (e - j)) * H := by
    unfold missChance
    ring
  linarith

end Lex.QuickWins.Bounded

namespace Lex.QuickWins.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Cover of one's own intentional harm is not justified** (every chooser, given transfers within reach; V63). Where the act
adds `g - h` to the group's total when done and nothing otherwise, damages equal to the harm deter it uninsured
(`g + μ ≤ h`), the actor has some gain or malice (`0 < g + μ`), and the act is worth less than its harm (`g < h`), the
law allowing full cover of the damages for it is not justified against the law excluding such cover. -/
theorem cover_not_justified [Nonempty C.State] {G : Finset W.Being} {lI lX : C.Law} {κ : C.State → ℝ}
    {g μ h : ℝ} (hT : Contract.BoundedTransfers C G) (hlX : lX ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lI s x ≤ C.welfare lX s x)
    (hI : ∀ s, total C G lI s = κ s + (if 0 < keeps g μ h 1 then g - h else 0))
    (hX : ∀ s, total C G lX s = κ s + (if 0 < keeps g μ h 0 then g - h else 0))
    (hdet : g + μ ≤ h) (hpos : 0 < g + μ) (hlt : g < h) : ¬ C.Justified lI := by
  have e1 : (if 0 < keeps g μ h 1 then g - h else 0) = g - h := ite_eq_left (insured_acts h hpos)
  have e0 : (if 0 < keeps g μ h 0 then g - h else 0) = 0 :=
    ite_eq_right (not_lt.2 ((deterred_iff g μ h 0).2 (by linarith)))
  refine BoundedTransfers.not_justified_of_total hT hlX hout (κ := κ) (x := g - h) (y := 0) (fun s => ?_) (fun s => ?_)
    (by linarith)
  · rw [hI, e1]
  · rw [hX, e0]

end Lex.QuickWins.Bounded

namespace Lex.QuickWins.Bounded
open Contract

variable {W : World} {C : Contract W}

open Corporations (divert)

open Lex.Contract (BoundedTransfers)

/-- **No liability for failing to file is not justified** (every chooser, given transfers within reach; V148). Where, without
liability, the delay costs the creditors `D` and gives the manager `g D`, and with liability that deters it no delay
occurs, the law without liability is not justified when the delay costs the creditors more than it gives the manager
(`g < 1`) and `D > 0`. -/
theorem noLiability_not_justified [Nonempty C.State] {G : Finset W.Being} {lN lL : C.Law} {κ : C.State → ℝ}
    {g D : ℝ} (hT : Contract.BoundedTransfers C G) (hlL : lL ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lN s x ≤ C.welfare lL s x)
    (hN : ∀ s, total C G lN s = κ s + (g * D - D)) (hL : ∀ s, total C G lL s = κ s + 0)
    (hg : g < 1) (hD : 0 < D) : ¬ C.Justified lN :=
  BoundedTransfers.not_justified_of_total hT hlL hout hN hL (by nlinarith)

end Lex.QuickWins.Bounded

namespace Lex.QuickWins.Bounded
open Contract

variable {W : World} {C : Contract W}

open IP

open Lex.Contract (BoundedTransfers)

/-- **The prize loses where `d (1 - q) < ex π`** (every chooser, given transfers within reach; V71(1)). The funding office is bad
with chance `q < 1` and then withholds the prize, so the least prize that induces creation is `(C - u)/(1 - q)`
(`IP.Work.leastPrize`). Premise: the group's total in every state is `κ s` plus the work's surplus under the
instrument (`IP.Work.prizeSurplus` for the prize, `IP.Work.surplus` at the least sufficient term for the right): what
a bad funder withholds is a transfer within the group, and the excess burden of the prize is borne whatever the
funder does. -/
theorem prize_not_justified [Nonempty C.State] {G : Finset W.Being} {lP lR : C.Law} {κ : C.State → ℝ}
    {w : Work} {ex q : ℝ} (hT : Contract.BoundedTransfers C G) (hlR : lR ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lP s x ≤ C.welfare lR s x)
    (hP : ∀ s, total C G lP s = κ s + w.prizeSurplus ex q (w.leastPrize q))
    (hR : ∀ s, total C G lR s = κ s + w.surplus w.least)
    (hπ : 0 < w.prof) (hq : q < 1) (hu : w.own < w.cost) (hcond : w.dwl * (1 - q) < ex * w.prof) :
    ¬ C.Justified lP :=
  BoundedTransfers.not_justified_of_total hT hlR hout hP hR ((Work.right_better_iff (w := w) hπ hq hu).2 hcond)

end Lex.QuickWins.Bounded

namespace Lex.QuickWins.Bounded
open Contract

variable {W : World} {C : Contract W}

open IP

open Lex.Contract (BoundedTransfers)

/-- **The exclusive right loses where `ex π < d (1 - q)`** (every chooser, given transfers within reach; V71(1)), under the same
premise. -/
theorem right_not_justified [Nonempty C.State] {G : Finset W.Being} {lP lR : C.Law} {κ : C.State → ℝ}
    {w : Work} {ex q : ℝ} (hT : Contract.BoundedTransfers C G) (hlP : lP ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lR s x ≤ C.welfare lP s x)
    (hP : ∀ s, total C G lP s = κ s + w.prizeSurplus ex q (w.leastPrize q))
    (hR : ∀ s, total C G lR s = κ s + w.surplus w.least)
    (hπ : 0 < w.prof) (hq : q < 1) (hu : w.own < w.cost) (hcond : ex * w.prof < w.dwl * (1 - q)) :
    ¬ C.Justified lR :=
  BoundedTransfers.not_justified_of_total hT hlP hout hR hP ((Work.prize_better_iff (w := w) hπ hq hu).2 hcond)

end Lex.QuickWins.Bounded

