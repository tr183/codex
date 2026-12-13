/-
Lex.Bounded.SecuritiesII: the results of `Lex.SecuritiesII` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.SecuritiesII` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.SecuritiesII
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.SecuritiesII.Bounded
open Contract (Alloc gated Burns)

variable {ι : Type*}

open Lex.Contract (BoundedTransfers)

/-- **(Veil) The circular class action is rejected (every chooser, given transfers within reach).** Let `lX` enforce a disclosure
duty by damages the issuer pays to its own holders, and `lE` by individual sanctions, gatekeeper liability and public
enforcement at the same deterrence; if the investors' total under `lX` is their total under `lE` less the litigation
cost (premise `Burns`: the damages only move value among them, `classNet_sum`), and the cost is positive somewhere,
`lX` is not justified where `lE` is feasible. -/
theorem circular_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law}
    {L : C.State → ℝ} (h : Lex.Contract.Burns C G lX lE L) (hT : Contract.BoundedTransfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX :=
  h.not_justified_bt hT hf

end Lex.SecuritiesII.Bounded

namespace Lex.SecuritiesII.Bounded
open Contract (Alloc gated Burns)

variable {W : World} {C : Contract W} {G : Finset W.Being} {lP lT : C.Law} {ι : Type*} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ}

open Lex.Contract (BoundedTransfers)

/-- **(Veil) The wealth proxy is rejected where a capacity test is feasible (every chooser, given transfers within reach).** Items
are investors; access adds `v s i`. Under the proxy (`lP`) the wealthy (`Rich`) have access; under the test (`lT`)
those who can judge (`Able`), whose access never loses (`v ≥ 0`), while others' access never gains (`v ≤ 0`). If the
proxy errs somewhere (it admits one who cannot judge and loses, or excludes one who can and would gain), it is not
justified. -/
theorem proxy_not_justified {Rich Able : ι → Prop}
    (hP : Alloc C G lP I base v fun _ i => Rich i) (hTt : Alloc C G lT I base v fun _ i => Able i)
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lT s b)
    (hable : ∀ s, ∀ i ∈ I, Able i → 0 ≤ v s i) (hunable : ∀ s, ∀ i ∈ I, ¬ Able i → v s i ≤ 0)
    (herr : ∃ s, ∃ i ∈ I, (Rich i ∧ ¬ Able i ∧ v s i < 0) ∨ (Able i ∧ ¬ Rich i ∧ 0 < v s i))
    (hT : Contract.BoundedTransfers C G) (hf : lT ∈ C.feasible) : ¬ C.Justified lP :=
  Alloc.not_justified_of_bt hP hTt hout (fun s i hi _ hA => hunable s i hi hA) (fun s i hi hA _ => hable s i hi hA)
    herr hT hf

end Lex.SecuritiesII.Bounded

namespace Lex.SecuritiesII.Bounded
open Contract (Alloc gated Burns)

variable {W : World} {C : Contract W} {G : Finset W.Being} {lK lI : C.Law} {ι : Type*} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ}

open Lex.Contract (BoundedTransfers)

/-- **(Veil) An auditor under the issuer's control is rejected where an independent one is feasible (every chooser,
given transfers within reach).** Items are possible misstatements, each of no positive value to the group (`v ≤ 0`: it misdirects
capital). Under the captured auditor (`lK`) every misstatement made (`Made`) reaches investors; under the independent
one (`lI`) only those it misses (`Made ∧ Missed`). If the independent auditor catches some misstatement of negative
value somewhere, the captured auditor is not justified. -/
theorem captured_audit_not_justified {Made Missed : C.State → ι → Prop}
    (hK : Alloc C G lK I base v fun s i => Made s i) (hI : Alloc C G lI I base v fun s i => Made s i ∧ Missed s i)
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lI s b) (hv : ∀ s, ∀ i ∈ I, v s i ≤ 0)
    (hcatch : ∃ s, ∃ i ∈ I, Made s i ∧ ¬ Missed s i ∧ v s i < 0)
    (hT : Contract.BoundedTransfers C G) (hf : lI ∈ C.feasible) : ¬ C.Justified lK := by
  refine Alloc.not_justified_of_bt hK hI hout (fun s i hi _ _ => hv s i hi) (fun s i _ h hn => absurd h.1 hn) ?_ hT hf
  obtain ⟨s, i, hi, hm, hn, hlt⟩ := hcatch
  exact ⟨s, i, hi, Or.inl ⟨hm, fun h => hn h.2, hlt⟩⟩

end Lex.SecuritiesII.Bounded

namespace Lex.SecuritiesII.Bounded
open Contract (Alloc gated Burns)

variable {ι κ : Type*}

variable {W : World} {C : Contract W} {G : Finset W.Being} {I : Finset ι} {base : C.State → ℝ}

open Lex.Contract (BoundedTransfers)

/-- **(Veil) Voluntary clearing is rejected where it leaves a trade of positive social value uncleared (every chooser,
given transfers within reach).** Items are trades; clearing trade `i` adds `priv + ext − cost` (its gain to the parties, its gain
to third parties, its cost). Under the voluntary rule (`lV`) the parties clear when `cost < priv`; under the rule by
value (`lM`) a trade is cleared when it adds value. If some trade with `priv ≤ cost < priv + ext` exists, `lV` is not
justified. -/
theorem voluntary_clearing_not_justified {lV lM : C.Law} {priv ext cost : C.State → ι → ℝ}
    (hV : Alloc C G lV I base (fun s i => priv s i + ext s i - cost s i) fun s i => cost s i < priv s i)
    (hM : Alloc C G lM I base (fun s i => priv s i + ext s i - cost s i)
      fun s i => 0 < priv s i + ext s i - cost s i)
    (hout : ∀ s b, b ∉ G → C.welfare lV s b ≤ C.welfare lM s b)
    (herr : ∃ s, ∃ i ∈ I, priv s i ≤ cost s i ∧ cost s i < priv s i + ext s i)
    (hT : Contract.BoundedTransfers C G) (hf : lM ∈ C.feasible) : ¬ C.Justified lV := by
  refine Alloc.not_justified_bt hV hM hout ?_ hT hf
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact ⟨s, i, hi, Or.inr ⟨not_lt.2 h1, by linarith⟩⟩

end Lex.SecuritiesII.Bounded

namespace Lex.SecuritiesII.Bounded
open Contract (Alloc gated Burns)

variable {ι κ : Type*}

variable {W : World} {C : Contract W} {G : Finset W.Being} {I : Finset ι} {base : C.State → ℝ}

open Lex.Contract (BoundedTransfers)

/-- **(Veil) A blanket mandate is rejected where it clears a trade of negative value (every chooser, given
transfers).** -/
theorem blanket_mandate_not_justified {lB lM : C.Law} {v : C.State → ι → ℝ}
    (hB : Alloc C G lB I base v fun _ _ => True) (hM : Alloc C G lM I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lM s b) (herr : ∃ s, ∃ i ∈ I, v s i < 0)
    (hT : Contract.BoundedTransfers C G) (hf : lM ∈ C.feasible) : ¬ C.Justified lB := by
  refine Alloc.not_justified_bt hB hM hout ?_ hT hf
  obtain ⟨s, i, hi, h⟩ := herr
  exact ⟨s, i, hi, Or.inl ⟨trivial, h⟩⟩

end Lex.SecuritiesII.Bounded

namespace Lex.SecuritiesII.Bounded
open Contract (Alloc gated Burns)

variable {ι κ : Type*}

variable {W : World} {C : Contract W} {G : Finset W.Being} {I : Finset ι} {base : C.State → ℝ}

open Lex.Contract (BoundedTransfers)

/-- **(Veil) Continuous trading that burns the race is rejected (every chooser, given transfers within reach).** If the traders'
total under continuous trading is their total under frequent batch auctions less what the race costs (premise `Burns`:
the batch auction moves the same value and spares the race), and the race costs something somewhere, continuous
trading is not justified where batch auctions are feasible. -/
theorem race_not_justified {lC lB : C.Law} {L : C.State → ℝ} (h : Lex.Contract.Burns C G lC lB L)
    (hT : Contract.BoundedTransfers C G) (hf : lB ∈ C.feasible) : ¬ C.Justified lC :=
  h.not_justified_bt hT hf

end Lex.SecuritiesII.Bounded

