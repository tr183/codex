/-
Lex.Bounded.Antitrust: the results of `Lex.Antitrust` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Antitrust` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Antitrust
import Lex.BoundedTransfers

open Finset


namespace Lex.Antitrust.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(a) The veil requires a deterring sanction on cartels (every chooser, given transfers within reach).** Under `lVoid`
cartel agreements are only void, so a cartel whose gain (`cartel_gain`) exceeds its expected cost forms and sells
the monopoly output `QM`; under `lFine` a deterring fine (with leniency, `leniency_deters_any_p`) keeps output at the
efficient `QE`, at the enforcement cost `E`. Where `E` is below the deadweight loss `(a - c)²/(8 b)`, `lVoid` is not
justified. -/
theorem cartel_fine_required [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lVoid lFine : C.Law}
    {a b c QM QE E : ℝ} (hT : Contract.BoundedTransfers C G) (hlF : lFine ∈ C.feasible)
    (hV : Contract.Surplus C G k0 lVoid ((a - c) * QM - b * QM ^ 2 / 2))
    (hF : Contract.Surplus C G k0 lFine ((a - c) * QE - b * QE ^ 2 / 2 - E))
    (hout : ∀ s x, x ∉ G → C.welfare lVoid s x ≤ C.welfare lFine s x) (hb : 0 < b) (hac : c < a)
    (hQM : 2 * b * QM = a - c) (hQE : b * QE = a - c) (hE : E < (a - c) ^ 2 / (8 * b)) :
    ¬ C.Justified lVoid := by
  obtain ⟨-, -, -, h4, h5, -⟩ := MarketFailures.linear_monopoly hb hac hQM hQE
  exact Contract.BoundedTransfers.not_justified_of_surplus hT hlF hV hF hout (by linarith)

end Lex.Antitrust.Bounded

namespace Lex.Antitrust.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(a) The veil rejects a ban on vertical integration or maximum resale prices where they end double
marginalization (every chooser, given transfers within reach between the two firms).** Under `lSep` the two firms' owners (the
group `G`) get `κ s + πS`, under `lInt` `κ s + πI` with `πS < πI` (`spengler`), and every other being (the buyers,
whose surplus rises) is no worse off under `lInt`. A fixed fee between the firms shares the gain, so `lSep` is not
justified. -/
theorem separation_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lSep lInt : C.Law}
    {πS πI : ℝ} (hT : Contract.BoundedTransfers C G) (hI : lInt ∈ C.feasible) (hS : Contract.Surplus C G k0 lSep πS)
    (hIs : Contract.Surplus C G k0 lInt πI) (hout : ∀ s b, b ∉ G → C.welfare lSep s b ≤ C.welfare lInt s b)
    (hlt : πS < πI) : ¬ C.Justified lSep :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hI hS hIs hout hlt

end Lex.Antitrust.Bounded

namespace Lex.Antitrust.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(b) Decision 7, the welfare standard: total surplus, given transfers within reach (every chooser).** Under `lBlock` the
market's surplus is `x`; under `lMerge` it is `y > x` (`williamson_iff`). Where the transfers of Const. Art. 129 share
the gain among the market's beings (its buyers, the merging firms' owners, the rivals), blocking the merger is not
justified, though the buyers lose from the price rise: the veil's standard is total surplus, not the buyers' surplus. -/
theorem blocking_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lBlock lMerge : C.Law}
    {x y : ℝ} (hT : Contract.BoundedTransfers C G) (hM : lMerge ∈ C.feasible) (hB : Contract.Surplus C G k0 lBlock x)
    (hMs : Contract.Surplus C G k0 lMerge y) (hout : ∀ s b, b ∉ G → C.welfare lBlock s b ≤ C.welfare lMerge s b)
    (hxy : x < y) : ¬ C.Justified lBlock :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hM hB hMs hout hxy

end Lex.Antitrust.Bounded

namespace Lex.Antitrust.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **The veil rejects the subsidy race (every chooser, given transfers within reach).** Under `lRace` the market's beings (the
polities' residents and the firm's owners) get `x + B/(1 + λ)`, under `lDisc` (aid disciplined at a level that reaches
every polity) `x + B`. With `λ > 0`, `B > 0`, `lRace` is not justified. -/
theorem subsidy_race_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lRace lDisc : C.Law}
    {x B lam : ℝ} (hT : Contract.BoundedTransfers C G) (hD : lDisc ∈ C.feasible)
    (hR : Contract.Surplus C G k0 lRace (x + B / (1 + lam))) (hDs : Contract.Surplus C G k0 lDisc (x + B))
    (hout : ∀ s b, b ∉ G → C.welfare lRace s b ≤ C.welfare lDisc s b) (hlam : 0 < lam) (hB : 0 < B) :
    ¬ C.Justified lRace :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hD hR hDs hout (by
    have : B / (1 + lam) < B := div_lt_self hB (by linarith)
    linarith)

end Lex.Antitrust.Bounded

