/-
Lex.Bounded.Securities: the results of `Lex.Securities` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Securities` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Securities
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.Securities.Bounded
open Contract (gated gated_le Alloc Waste Choice)

variable {ι : Type*}

variable {W : World} {C : Contract W} {G : Finset W.Being} {lM lD : C.Law} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ}

open Lex.Contract (BoundedTransfers)

/-- **Merit review is rejected where disclosure is feasible (every chooser, given transfers within reach).** Under merit review
(`lM`) the issues in `A` that investors would fund go ahead; under mandatory disclosure (`lD`) every issue of positive
value does. If the regulator stops some issue of positive value in some state, merit review is not justified. Under
G the regulator may be bad or captured (`Lex.MarketFailures`' capture test), which only adds to the stops. -/
theorem merit_not_justified {A : Finset ι} (hM : Lex.Contract.Alloc C G lM I base v fun s i => i ∈ A ∧ 0 < v s i)
    (hD : Lex.Contract.Alloc C G lD I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lD s b)
    (hstop : ∃ s, ∃ i ∈ I, i ∉ A ∧ 0 < v s i) (hT : Contract.BoundedTransfers C G) (hf : lD ∈ C.feasible) :
    ¬ C.Justified lM := by
  refine Contract.Alloc.not_justified_bt hM hD hout ?_ hT hf
  obtain ⟨s, i, hi, hA, hv⟩ := hstop
  exact ⟨s, i, hi, Or.inr ⟨fun h => hA h.1, hv⟩⟩

end Lex.Securities.Bounded

namespace Lex.Securities.Bounded
open Contract (gated gated_le Alloc Waste Choice)

variable {ι : Type*}

variable {W : World} {C : Contract W} {G : Finset W.Being} {lM lD : C.Law} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ}

open Lex.Contract (BoundedTransfers)

/-- **No disclosure is rejected where disclosure is feasible (every chooser, given transfers within reach).** `Lex.MarketFailures`'
lemons result (`MarketFailures.nondisclosure_not_justified`), with its premise TU given by the one transfers premise:
when only the bad issues trade under silence (costly verification, or naive investors, as above), mandatory disclosure
restores the gains from trade in good issues. -/
theorem voluntary_not_justified {ln ld : C.Law} {lam sG bG bB sB N κ : ℝ} [Nonempty C.State]
    (hT : Contract.BoundedTransfers C G) (hld : ld ∈ C.feasible)
    (hno : ∀ s, Contract.total C G ln s = N * ((1 - lam) * (bB - sB)) + κ)
    (hdis : ∀ s, Contract.total C G ld s = N * (lam * (bG - sG) + (1 - lam) * (bB - sB)) + κ)
    (hout : ∀ s c, c ∉ G → C.welfare ln s c ≤ C.welfare ld s c) (hN : 0 < N) (hlam : 0 < lam)
    (hG : sG < bG) : ¬ C.Justified ln :=
  by
  have h := mul_lt_mul_of_pos_left (MarketFailures.disclosure_gain (bB := bB) (sB := sB) hlam hG) hN
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine Contract.BoundedTransfers.not_justified_of_redistribution hT hld hout (fun s => ?_) ⟨s0, ?_⟩ <;>
    rw [hno, hdis] <;> linarith

end Lex.Securities.Bounded

namespace Lex.Securities.Bounded
open Contract (gated gated_le Alloc Waste Choice)

variable {W : World} {C : Contract W}

variable {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}

open Lex.Contract (BoundedTransfers)

/-- **Defences are rejected in favour of board neutrality (every chooser, given transfers within reach).** Bids are the items:
under neutrality (`lN`) a bid goes ahead exactly when it adds value `v s i`; under defences (`lD`) it goes ahead only
when the manager lets it (`allow`). If the manager stops some bid of positive value somewhere, defences are not
justified. -/
theorem defence_not_justified {lD lN : C.Law} {v : C.State → ι → ℝ} {allow : C.State → ι → Prop}
    (hD : Lex.Contract.Alloc C G lD I base v fun s i => allow s i ∧ 0 < v s i) (hN : Lex.Contract.Alloc C G lN I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lN s b)
    (hstop : ∃ s, ∃ i ∈ I, ¬ allow s i ∧ 0 < v s i) (hT : Contract.BoundedTransfers C G) (hf : lN ∈ C.feasible) :
    ¬ C.Justified lD := by
  refine Contract.Alloc.not_justified_bt hD hN hout ?_ hT hf
  obtain ⟨s, i, hi, ha, hv⟩ := hstop
  exact ⟨s, i, hi, Or.inr ⟨fun h => ha h.1, hv⟩⟩

end Lex.Securities.Bounded

namespace Lex.Securities.Bounded
open Contract (gated gated_le Alloc Waste Choice)

variable {W : World} {C : Contract W}

variable {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}

open Lex.Contract (BoundedTransfers)

/-- **Without dilution or squeeze-out, value-creating bids fail and the law is rejected (every chooser, given
transfers).** Under the free-rider law (`lF`) no bid succeeds (`gh_bid_fails`); under a dilution right (`lR`) a bid
goes ahead exactly when its gain net of the bidder's cost is positive (`dilution_exists_iff`). Where some bid's net
gain is positive, the free-rider law is not justified. -/
theorem freeRider_not_justified {lF lR : C.Law} {v : C.State → ι → ℝ}
    (hF : Lex.Contract.Alloc C G lF I base v fun _ _ => False) (hR : Lex.Contract.Alloc C G lR I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lR s b)
    (hgain : ∃ s, ∃ i ∈ I, 0 < v s i) (hT : Contract.BoundedTransfers C G) (hf : lR ∈ C.feasible) :
    ¬ C.Justified lF := by
  refine Contract.Alloc.not_justified_bt hF hR hout ?_ hT hf
  obtain ⟨s, i, hi, hv⟩ := hgain
  exact ⟨s, i, hi, Or.inr ⟨not_false, hv⟩⟩

end Lex.Securities.Bounded

namespace Lex.Securities.Bounded
open Contract (gated gated_le Alloc Waste Choice)

variable {W : World} {C : Contract W}

variable {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}

open Lex.Contract (BoundedTransfers)

/-- **The market rule is rejected in favour of the fair-exit rule (every chooser, given transfers within reach).** The deals of
`I` in each state (`deal s i`) go ahead under the market rule (`lM`) when `MRGo`, under the fair-exit rule (`lX`) when
`FXGo`. If in some state the market rule lets through a deal that lowers the total (a looting buyer), the market rule
is not justified. -/
theorem mr_not_justified {lM lX : C.Law} {deal : C.State → ι → Deal} (hp : ∀ s, ∀ i ∈ I, (deal s i).Proper)
    (hM : Lex.Contract.Alloc C G lM I base (fun s i => (deal s i).gain)
      fun s i => MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hX : Lex.Contract.Alloc C G lX I base (fun s i => (deal s i).gain)
      fun s i => FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hout : ∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lX s b)
    (hloot : ∃ s, ∃ i ∈ I, MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧
      (deal s i).gain < 0)
    (hT : Contract.BoundedTransfers C G) (hf : lX ∈ C.feasible) : ¬ C.Justified lM := by
  refine Contract.Alloc.not_justified_of_bt hM hX hout (fun s i hi hm hx => ?_) (fun s i hi hx hm => ?_) ?_ hT hf
  · obtain ⟨-, h1, -, -⟩ := hp s i hi
    have : ¬ EffGo (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB := fun he =>
      hx ((fx_iff h1).2 ⟨hm, he⟩)
    rw [Deal.effGo_iff] at this
    linarith
  · obtain ⟨-, h1, -, -⟩ := hp s i hi
    exact absurd ((fx_iff h1).1 hx).1 hm
  · obtain ⟨s, i, hi, hm, hg⟩ := hloot
    obtain ⟨-, h1, -, -⟩ := hp s i hi
    refine ⟨s, i, hi, Or.inl ⟨hm, fun hx => ?_, hg⟩⟩
    have := (Deal.effGo_iff _).1 (fx_efficient h1 hx)
    linarith

end Lex.Securities.Bounded

namespace Lex.Securities.Bounded
open Contract (gated gated_le Alloc Waste Choice)

variable {W : World} {C : Contract W}

variable {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}

open Lex.Contract (BoundedTransfers)

/-- **The equal opportunity rule is rejected in favour of the fair-exit rule (every chooser, given transfers within reach).** If in
some state the equal opportunity rule blocks a deal of positive gain that the fair-exit rule allows, it is not
justified. -/
theorem eor_not_justified {lE lX : C.Law} {deal : C.State → ι → Deal} (hp : ∀ s, ∀ i ∈ I, (deal s i).Proper)
    (hE : Lex.Contract.Alloc C G lE I base (fun s i => (deal s i).gain)
      fun s i => EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hX : Lex.Contract.Alloc C G lX I base (fun s i => (deal s i).gain)
      fun s i => FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hout : ∀ s b, b ∉ G → C.welfare lE s b ≤ C.welfare lX s b)
    (hblock : ∃ s, ∃ i ∈ I, FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧
      ¬ EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧ 0 < (deal s i).gain)
    (hT : Contract.BoundedTransfers C G) (hf : lX ∈ C.feasible) : ¬ C.Justified lE := by
  refine Contract.Alloc.not_justified_of_bt hE hX hout (fun s i hi he hx => ?_) (fun s i hi hx _ => ?_) ?_ hT hf
  · obtain ⟨h0, h1, hbI, hbB⟩ := hp s i hi
    exact absurd (eor_fx h0 h1 hbI hbB he) hx
  · obtain ⟨-, h1, -, -⟩ := hp s i hi
    exact (Deal.effGo_iff _).1 (fx_efficient h1 hx)
  · obtain ⟨s, i, hi, hx, he, hg⟩ := hblock
    exact ⟨s, i, hi, Or.inr ⟨hx, he, hg⟩⟩

end Lex.Securities.Bounded

namespace Lex.Securities.Bounded
open Contract (gated gated_le Alloc Waste Choice)

variable {W : World} {C : Contract W}

variable {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}

open Lex.Contract (BoundedTransfers)

/-- **Territorial resolution is rejected where a single procedure is feasible (every chooser, given transfers within reach).** The
banks are the items: under territorial resolution (`lT`) no going concern is kept; under a single procedure (`lS`) it
is kept exactly when it adds value, `V − aH − aF > 0`. If it adds value for some bank in some state, territorial
resolution is not justified. -/
theorem single_procedure_not_justified {lT lS : C.Law} {v : C.State → ι → ℝ}
    (hTr : Lex.Contract.Alloc C G lT I base v fun _ _ => False) (hS : Lex.Contract.Alloc C G lS I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lS s b) (hgain : ∃ s, ∃ i ∈ I, 0 < v s i)
    (hT : Contract.BoundedTransfers C G) (hf : lS ∈ C.feasible) : ¬ C.Justified lT := by
  refine Contract.Alloc.not_justified_bt hTr hS hout ?_ hT hf
  obtain ⟨s, i, hi, hv⟩ := hgain
  exact ⟨s, i, hi, Or.inr ⟨not_false, hv⟩⟩

end Lex.Securities.Bounded

