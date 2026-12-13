/-
Lex.Bounded.Employment: the results of `Lex.Employment` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Employment` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Employment
import Lex.BoundedTransfers
import Lex.Bounded.Lineages

open Finset


namespace Lex.Employment.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **At will is rejected where a worker's specific investment is held up (every chooser, given transfers within reach).** Under
`lA` (at will) the match's surplus is `x0 + gainAt β g k 0`; under `lP` (dismissal only for cause or with severance tied
to tenure at `(1 - β) g`, at the procedural cost `D`) it is `x0 + gainAt β g k ((1 - β) g) - D`. Where the investment
is held up at will (`β g < k`) and worth more than the procedure costs (`D < g - k`), at will is not justified. -/
theorem atWill_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lA lP : C.Law}
    {β g k D x0 : ℝ} (hT : Contract.BoundedTransfers C G) (hlP : lP ∈ C.feasible)
    (hA : Contract.Surplus C G k0 lA (x0 + gainAt β g k 0)) (hP : Contract.Surplus C G k0 lP (x0 + (gainAt β g k ((1 - β) * g) - D)))
    (hout : ∀ s b, b ∉ G → C.welfare lA s b ≤ C.welfare lP s b) (hβ1 : β ≤ 1) (hg : 0 ≤ g) (hD : 0 ≤ D)
    (hheld : β * g < k) (hgain : D < g - k) : ¬ C.Justified lA :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlP hA hP hout (by
    have := (protection_better_iff hβ1 hg hD).2 ⟨hheld, hgain⟩
    linarith)

end Lex.Employment.Bounded

namespace Lex.Employment.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Without held-up specific investment, dismissal protection is rejected: at will is the default (every chooser,
given transfers within reach; Epstein 1984).** Where the worker invests at will anyway (`k ≤ β g`) or the investment is not worth
its cost (`g < k`), and the procedure costs anything (`D > 0`), the protection law is not justified. -/
theorem protection_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lA lP : C.Law}
    {β g k D x0 : ℝ} (hT : Contract.BoundedTransfers C G) (hlA : lA ∈ C.feasible)
    (hA : Contract.Surplus C G k0 lA (x0 + gainAt β g k 0)) (hP : Contract.Surplus C G k0 lP (x0 + (gainAt β g k ((1 - β) * g) - D)))
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lA s b) (hβ1 : β ≤ 1) (hg : 0 ≤ g) (hD : 0 < D)
    (hno : k ≤ β * g ∨ g < k) : ¬ C.Justified lP :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlA hP hA hout (by
    have := protection_worse hβ1 hg hD hno
    linarith)

end Lex.Employment.Bounded

namespace Lex.Employment.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Training repayment clauses: refusing to enforce them is rejected (every chooser, given transfers within reach).** Under `lN`
no clause binding a trained worker is enforced, so no employer pays for general training (`no_training`) and the
surplus is `x0`; under `lR` a clause that the worker can always end by repaying the training cost is enforced (a
reversible commitment, exit by damages, which the rule against enforced irreversible surrender allows), the training happens (`repayment_restores`) and the
surplus is `x0 + (a - t)`. Where the training is worth its cost (`t < a`), `lN` is not justified. -/
theorem noRepayment_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lN lR : C.Law}
    {a t x0 : ℝ} (hT : Contract.BoundedTransfers C G) (hlR : lR ∈ C.feasible) (hN : Contract.Surplus C G k0 lN x0)
    (hR : Contract.Surplus C G k0 lR (x0 + (a - t))) (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lR s b)
    (hat : t < a) : ¬ C.Justified lN :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlR hN hR hout (by linarith)

end Lex.Employment.Bounded

namespace Lex.Employment.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Hiring by group is rejected where individual assessment is feasible (every chooser, given transfers within reach).** Under
`lG` candidates are hired by a group rule `d`, under `lI` on their own productivity; where the group rule errs on some
candidate, `lG` has the lower surplus (`individual_beats_group_strict`) and is not justified. -/
theorem groupRule_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lG lI : C.Law}
    {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d : ι → Bool} (hT : Contract.BoundedTransfers C G)
    (hlI : lI ∈ C.feasible) (hG : Contract.Surplus C G k0 lG (x0 + Lex.matchSurplus I θ c d))
    (hI : Contract.Surplus C G k0 lI (x0 + Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lG s b ≤ C.welfare lI s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (d i₀ = true ∧ θ i₀ < c) ∨ (d i₀ = false ∧ c < θ i₀)) : ¬ C.Justified lG :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlI hG hI hout (by
    have := Lex.individual_beats_group_strict hi₀ herr
    linarith)

end Lex.Employment.Bounded

namespace Lex.Employment.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

open Classical in
/-- **Unpaid work is not justified, given transfers within reach (every chooser).** If paying the AI raises the pair's surplus
(I1), unpaid work is not justified under the transfers premise for the controller and the AI, whatever their standing
(`Lineages.Bounded.ownership_beaten_by_contract`, restated for employment). -/
theorem unpaid_not_justified [Nonempty C.State] {o a : W.Being} {k0 : C.State → ℝ} {lU lP : C.Law} {x y : ℝ}
    (hT : Contract.BoundedTransfers C {o, a}) (hlP : lP ∈ C.feasible) (hU : Contract.Surplus C {o, a} k0 lU x)
    (hP : Contract.Surplus C {o, a} k0 lP y) (hout : ∀ s b, b ∉ ({o, a} : Finset W.Being) → C.welfare lU s b ≤ C.welfare lP s b)
    (hxy : x < y) : ¬ C.Justified lU :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlP hU hP hout hxy

end Lex.Employment.Bounded

namespace Lex.Employment.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **An unregulated monopsony is rejected where a minimum wage in the band is feasible (every chooser, given
transfers).** Under `lM` the labour market's surplus is the monopsony's; under `lW` the minimum wage `m` above the
monopsony wage and at most the marginal revenue product sets employment at `Lm` (`minimum_wage`). Then `lM` is not
justified (`minimum_wage_surplus`). -/
theorem monopsony_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lM lW : C.Law}
    {a b p m Lm LM : ℝ} (hT : Contract.BoundedTransfers C G) (hlW : lW ∈ C.feasible)
    (hM : Contract.Surplus C G k0 lM ((p - a) * LM - b * LM ^ 2 / 2)) (hW : Contract.Surplus C G k0 lW ((p - a) * Lm - b * Lm ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lM s x ≤ C.welfare lW s x) (hb : 0 < b) (hmp : m ≤ p)
    (hmM : a + p < 2 * m) (hLm : b * Lm = m - a) (hLM : 2 * b * LM = p - a) : ¬ C.Justified lM :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlW hM hW hout ((minimum_wage_surplus hb hmp hmM.le hLm hLM).2.2.2 hmM)

end Lex.Employment.Bounded

namespace Lex.Employment.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A minimum wage in a competitive labour market is rejected (every chooser, given transfers within reach).** Under `lW` a
minimum wage above the market wage cuts employment to `Ld`; under `lF` the market clears at `Ls`
(`competitive_minimum_wage`). `lW` is not justified: the safety net, not the wage floor, does the redistribution. -/
theorem minimumWage_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lF lW : C.Law}
    {a b c p Ls Ld m : ℝ} (hT : Contract.BoundedTransfers C G) (hlF : lF ∈ C.feasible)
    (hW : Contract.Surplus C G k0 lW ((p - a) * Ld - (b + c) * Ld ^ 2 / 2))
    (hF : Contract.Surplus C G k0 lF ((p - a) * Ls - (b + c) * Ls ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lW s x ≤ C.welfare lF s x) (hb : 0 < b) (hc : 0 < c)
    (hs : p - c * Ls = a + b * Ls) (hm : a + b * Ls < m) (hd : p - c * Ld = m) : ¬ C.Justified lW :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlF hW hF hout (competitive_minimum_wage hb hc hs hm hd).2

end Lex.Employment.Bounded

namespace Lex.Employment.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **The labour exemption is not general: a union cartel facing competitive employers is rejected (every chooser,
given transfers within reach).** Under `lU` a union may fix the wage against competitive employers (`union_cartel`: employment
`LU`); under `lB` the cartel ban applies to it (employment `L*`). `lU` is not justified. -/
theorem cartel_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lU lB : C.Law}
    {a c p LU Lstar : ℝ} (hT : Contract.BoundedTransfers C G) (hlB : lB ∈ C.feasible)
    (hU : Contract.Surplus C G k0 lU ((p - a) * LU - c * LU ^ 2 / 2))
    (hB : Contract.Surplus C G k0 lB ((p - a) * Lstar - c * Lstar ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lU s x ≤ C.welfare lB s x) (hc : 0 < c) (hap : a < p)
    (hLU : 2 * c * LU = p - a) (hL : c * Lstar = p - a) : ¬ C.Justified lU := by
  obtain ⟨-, -, -, h4, h5, h6⟩ := union_cartel hc hap hLU hL
  exact Contract.BoundedTransfers.not_justified_of_surplus hT hlB hU hB hout (by linarith)

end Lex.Employment.Bounded

namespace Lex.Employment.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Where employers hold monopsony power, banning the union is rejected (every chooser, given transfers within reach).** Under
`lB` the union is banned as a cartel and the employer pays the monopsony wage; under `lU` the union sets the wage `w`
in the band (bilateral monopoly, `union_bilateral`). `lB` is not justified: the labour exemption from the cartel ban
is derived where employers hold monopsony power, and only there. -/
theorem unionBan_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lB lU : C.Law}
    {a b p w Lw LM : ℝ} (hT : Contract.BoundedTransfers C G) (hlU : lU ∈ C.feasible)
    (hB : Contract.Surplus C G k0 lB ((p - a) * LM - b * LM ^ 2 / 2)) (hU : Contract.Surplus C G k0 lU ((p - a) * Lw - b * Lw ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lB s x ≤ C.welfare lU s x) (hb : 0 < b) (hwp : w ≤ p)
    (hwM : a + p < 2 * w) (hLw : b * Lw = w - a) (hLM : 2 * b * LM = p - a) : ¬ C.Justified lB :=
  monopsony_not_justified hT hlU hB hU hout hb hwp hwM hLw hLM

end Lex.Employment.Bounded

namespace Lex.Employment.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Without disclosure the market's safety is rejected where disclosure lets workers price the risk (every
chooser, given transfers within reach).** Under `lN` workers cannot see the risk, the employer chooses `x` (`uninformed_choice`), and
the surplus is `x0` less the social cost of risk at `x`; under `lD` the risk is disclosed, workers demand the
compensating differential, and the employer chooses `xs` (`rosen`). If `xs` costs society strictly less, `lN` is not
justified. -/
theorem nondisclosure_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lN lD : C.Law}
    {X : Type*} {cs π : X → ℝ} {H x0 : ℝ} {x xs : X} (hT : Contract.BoundedTransfers C G) (hlD : lD ∈ C.feasible)
    (hN : Contract.Surplus C G k0 lN (x0 - (cs x + π x * H))) (hDs : Contract.Surplus C G k0 lD (x0 - (cs xs + π xs * H)))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lD s b) (heff : cs xs + π xs * H < cs x + π x * H) :
    ¬ C.Justified lN :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlD hN hDs hout (by linarith)

end Lex.Employment.Bounded

namespace Lex.Employment.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A uniform safety standard is rejected where disclosure works and employers differ (every chooser, given
transfers).** Employers `i ∈ E` differ in their costs of safety `cs i`; under `lS` all must meet the standard `xbar`;
under `lD` the risk is disclosed and each chooses its own efficient level `xo i` (`rosen`). If the standard costs
society strictly more in total, `lS` is not justified. Standards remain where the risk cannot be disclosed or workers
cannot judge it: there `lD` is not feasible. -/
theorem standard_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lS lD : C.Law}
    {X ι : Type*} {E : Finset ι} {cs π : ι → X → ℝ} {H x0 : ℝ} {xbar : X} {xo : ι → X}
    (hT : Contract.BoundedTransfers C G) (hlD : lD ∈ C.feasible)
    (hS : Contract.Surplus C G k0 lS (x0 - ∑ i ∈ E, (cs i xbar + π i xbar * H)))
    (hDs : Contract.Surplus C G k0 lD (x0 - ∑ i ∈ E, (cs i (xo i) + π i (xo i) * H)))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lD s b)
    (heff : ∑ i ∈ E, (cs i (xo i) + π i (xo i) * H) < ∑ i ∈ E, (cs i xbar + π i xbar * H)) :
    ¬ C.Justified lS :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlD hS hDs hout (by linarith)

end Lex.Employment.Bounded

