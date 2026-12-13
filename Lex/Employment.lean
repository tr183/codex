/-
Lex.Employment: labour law. Articles 004.25, 006.47, 006.48, 006.49, 006.50 and 002.07 in part
(discrimination in employment; the insurance half is `Lex.Insurance`'s).

Imports `Lex.Insurance` and `Lex.Contracts`, and through them `Lex.MarketFailures`,
`Lex.EqualRights`, `Lex.Torts`, `Lex.Finance`, `Lex.Worlds`. Premises: the veil
(`Contract.Justified`, the one normative axiom); G (G2: every actor equally likely to be bad; G3: bad actors a minority,
in every model: three actors, one bad per state, `Worlds.Kinds.mkF_badMinority`); I1 and I2 (incentives); the code's choices that
malice and disapproval are not counted, that redistribution corrects the missing insurance before birth,
that regulation is limited to market failures, and the priority rules above the veil (no hard paternalism; no enforced
irreversible surrender). Every result holds for every chooser (every increasing concave `φ`: Rawls and Harsanyi at
once) unless it says otherwise.

**The one tool: the veil keeps the larger surplus and shares it by transfers.** `Contract.Surplus C G k0 l x` (in
the core) says that under
`l` the beings of `G` together get `k0 s + x` in every state. Under the core's transfers premise a law with a lower
surplus than a feasible law is not justified, for every chooser (`Contract.Transfers.not_justified_of_surplus`, this
module's `not_justified_of_lower_surplus` moved to the core): labour law is chosen for its surplus, and distribution is done by transfers (the
safety net, the insurance before birth), not by the labour law. Without transfers the choosers split: in model MN a
minimum wage in a competitive market is justified for the cautious chooser (`Models.cN_results`). Each labour-law
question then reduces to a clean model that says which law has the larger surplus.

**Derived.**
* (a) **Just cause against at will (004.25(a); Epstein 1984; Williamson; Klein, Crawford and Alchian).** Ex post Nash
  bargaining (`nashWage`): at will the worker keeps only `β g` of what its firm-specific investment adds, so a
  self-interested worker does not invest where `β g < k` (`holdup`), even where the investment is efficient. Severance
  tied to tenure at `(1 - β) g` makes the worker's private return the social return (`severance_aligns`,
  `severance_restores`) and leaves the employer its profit (`employer_participates`). Exactly: protection, at the
  procedural cost `D`, yields the larger surplus iff the investment is held up at will and `D < g - k`
  (`protection_better_iff`); otherwise at will is the efficient default (`protection_worse`). Behind the veil:
  `atWill_not_justified`, `protection_not_justified` (every chooser, given transfers).
* (b) **Training and non-competes (004.25(b)).** Without an enforceable repayment clause no employer pays for general
  training (`no_training`, Becker 1964); a clause the worker can end by repaying the cost restores it
  (`repayment_restores`), and refusing to enforce it is rejected (`noRepayment_not_justified`). A compensated restraint
  is enforced (I1) exactly where the move it blocks is inefficient; an uncompensated one also blocks efficient moves
  (`restraint_enforced`). A non-compete compelled with no way out is rejected under G (`noncompete_compelled_not_justified`,
  from `Contracts.Surrender`); an indefinite or inescapable one breaks the rule against enforced irreversible surrender
  (`noncompete_irreversible_breaks_rule`); one the worker can buy out (or paid garden leave) meets the rule and is chosen
  within it (`noncompete_buyout_ok`). Model MS: `Models.cS_results`, with the AI as the bound worker.
* (c) **Liberty outside working hours (004.25(c)).** Dismissal for self-regarding conduct outside working hours is
  rejected where the employer's loss is only disapproval (`offDuty_not_justified`, through `disapproval_not_justified`
  and the core's `Disapproval`).
* (d) **AIs with standing as paid workers (004.25(d), 004.05).** Unpaid work is beaten by paid work
  (`paid_superior`: every chooser weakly, the utilitarian strictly; `unpaid_not_justified`: every chooser given
  transfers); pay by kind without productivity information is rejected (`kindWage_not_justified`, from
  `Insurance.kindRating_not_justified`; `kindPay_not_justified`, from `EqualRights.expWelfare_eq`).
* (e) **Monopsony and the minimum wage (006.47; Robinson 1933; Manning 2003).** A monopsony hires too few at too low a
  wage (`monopsony`, the mirror of `MarketFailures.linear_monopoly`); a minimum wage in the band between the monopsony
  wage and the marginal revenue product raises employment, wages and surplus (`minimum_wage`, the mirror of
  `MarketFailures.price_cap`; `minimum_wage_surplus`); above the marginal revenue product nothing pays
  (`minimum_wage_above`); in a competitive market a binding minimum wage lowers employment and surplus
  (`competitive_minimum_wage`). Behind the veil: `monopsony_not_justified`, `minimumWage_not_justified`; the regulator
  test is `Contract.Regulation.needs_failure` (a minimum wage only where monopsony power is shown).
* (f) **Unions, the cartel ban and strikes (006.48).** Facing competitive employers a union is a cartel
  (`union_cartel`, `cartel_not_justified`); facing a monopsony it is bilateral monopoly and acts as the minimum wage
  (`union_bilateral`, `unionBan_not_justified`): the labour exemption is derived where employers hold monopsony power,
  and only there. Compulsory membership is rejected where a fee finances the bargaining (`membership_not_justified`).
  A strike ban is beaten by a minimum-service rule (`strikeBan_not_justified`), and an unlimited strike in an essential
  service cannot overturn it (`unlimitedStrike_not_superior`); model MK (`Models.cK_results`).
* (g) **Hours.** In a positional race for promotion long hours are each worker's dominant choice and leave both worse
  off (`rat_race`); a cap is Pareto-better (`race_not_justified`) and is not hard paternalism (`hoursCap_stands`, from
  `Contract.mandate_stands`). Model MH (`Models.cH_results`).
* (h) **Safety (006.49; Rosen 1986).** With informed workers the compensating differential makes the employer bear the
  social cost of risk (`rosen`); without information the risk drops out of its choice (`uninformed_choice`,
  `uninformed_underinvests`). Disclosure is the least restrictive correction (`nondisclosure_not_justified`); a uniform
  standard is rejected where disclosure works and employers differ (`standard_not_justified`).
* (i) **Discrimination (006.50, 002.07; Becker 1957; Phelps 1972; Arrow 1973; Coate and Loury 1993).** Taste-based
  discrimination costs the discriminator (`becker_cost`); exclusion by kind is rejected where the excluder's loss is
  disapproval (`exclusion_not_justified`). Once the individual's productivity is observed, any group rule does no
  better and strictly worse where it errs (`individual_beats_group`, `individual_beats_group_strict`,
  `groupRule_not_justified`). Stereotypes can be self-confirming between identical groups (`coate_loury`), and one
  standard for every group removes the gap (`oneStandard_equal`).

**Premises introduced**, each shown consistent and, where stated, needed (section 8): `Contract.Surplus` (consistent with
transfers in model MT, `Models.cT_results`, where the competitive market with equalizing transfers is the justified
law; the transfers premise needed: `Models.cN_results`); `Contracts.Surrender` with three actors (`Models.cS_premise`);
`Disapproval.Only` (consistent: `Models.cD_only`, `Models.cD_results`; needed: `Models.cD2_results`); the pair and floor
conditions of the strike results (`Models.cK_results`) and of paid work (`Models.cP_results`); the hours floor
(`Models.cH_results`); the Coate–Loury equilibrium (`Models.coate_loury_example`). The clean models' hypotheses are met
by worked numbers (`holdup_example`, `monopsony_example`, and the numbers of model MT).

**Not derivable, and the suggested rank.**
1. Where transfers are not feasible, the choosers split on wage floors and on protection beyond the surplus test
   (model MN). Suggested: DEFAULT below the veil, the surplus-maximizing law (the utilitarian's choice), with the
   safety-net floor (Civil V117) keeping the cautious chooser's worst case, as `Lex.Insurance` and `Lex.Insolvency` do.
2. The size of the severance and of `D` (procedural cost) are facts the legislature estimates; the band is derived,
   the number is DEFAULT.
3. That tenure proxies the specific investment (the severance is tied to it) is a premise about the job, stated in
   `private_return`'s docstring, not derived.
4. Informative statistical signals where individual productivity is not observed: with transfers the matching gain
   is kept and shared (`groupRule_not_justified` covers only rules that err given the individual's productivity); a
   trait observable from creation that carries productivity information is then a DEFAULT question, as in
   `Lex.Insurance` (N4).
5. The minimum service level and the list of essential services: DEFAULT, set where third parties would otherwise
   fall below the floor (`unlimitedStrike_not_superior`).

**Choices made**: E1 just cause only where
specific investment is held up, with severance tied to tenure, otherwise at will with notice as the default; E2
non-competes only with compensation or buy-out, for a limited period and a protectable interest; repayment clauses
enforceable as reversible commitments; E3 no employer control of self-regarding conduct outside working hours; E4
minimum wage only on shown monopsony power, within the band, set by the regulator; elsewhere the safety net; E5 the
labour exemption from the cartel ban only where employers hold monopsony power; no compulsory membership (a fee
instead); strikes free, with minimum service in essential services, not banned where a minimum service is feasible
(where none is, the verdict is open: armed force and police are for Lex.Defence and Lex.Policing); E6 hours caps only where
hours are positional or harm third parties; E7 disclosure of workplace risk first, standards only where disclosure
cannot work; E8 hiring and pay on individual evidence, never kind, substrate or lineage; disapproval never a ground;
E9 AIs with standing paid, with the same pay for the same work. No rule is added above the veil: only the paternalism
rules are used (no hard paternalism; no enforced irreversible surrender).
-/
import Lex.Insurance
import Lex.Contracts

open Finset

namespace Lex.Employment

/-! ## 1. Just cause against at will: specific investment and hold-up (004.25(a)) -/

section HoldUp

/-- **The worker's ex post wage.** Generalized Nash bargaining over the match value `M`, with the worker's bargaining
share `β`: the worker's disagreement payoff is its outside wage `w0` plus the severance `S` that a dismissal would cost
the employer (paid to the worker); the employer's disagreement payoff is `-S`. -/
def nashWage (β w0 S M : ℝ) : ℝ := w0 + S + β * (M - w0)

/-- The employer's ex post profit in the same bargain. -/
def nashProfit (β w0 S M : ℝ) : ℝ := -S + (1 - β) * (M - w0)

/-- The bargain splits the match value: wage plus profit is `M`. -/
theorem nash_split (β w0 S M : ℝ) : nashWage β w0 S M + nashProfit β w0 S M = M := by
  unfold nashWage nashProfit
  ring

/-- **The worker's private return from a specific investment.** The investment raises the match value from `v` to
`v + g` (here only: it is firm-specific) and, being made on the job, comes with the tenure to which the severance `S`
is tied; a worker who does not invest has no such severance. The worker's ex post wage then rises by `S + β g`. -/
theorem private_return (β w0 v g S : ℝ) :
    nashWage β w0 S (v + g) - nashWage β w0 0 v = S + β * g := by
  unfold nashWage
  ring

/-- **Hold-up under at will (Klein, Crawford and Alchian 1978; Williamson 1985; Grout 1984).** Where the employer may
dismiss at no cost (`S = 0`), the worker keeps only its bargaining share `β g` of what its specific investment adds. If
that is less than the investment's cost `k`, a self-interested worker (I1) does not invest: investing pays it strictly
less than not investing, even where the investment is efficient (`k < g`), and the match loses `g - k`. -/
theorem holdup {β w0 v g k : ℝ} (h : β * g < k) :
    nashWage β w0 0 (v + g) - k < nashWage β w0 0 v := by
  unfold nashWage
  linarith

/-- **Severance tied to tenure aligns the worker's return with the social return.** With the severance at the
employer's share of the specific gain, `S = (1 - β) g`, the worker's private return from investing is exactly the
investment's social return `g - k`: the worker invests exactly when the investment is efficient. -/
theorem severance_aligns (β w0 v g k : ℝ) :
    nashWage β w0 ((1 - β) * g) (v + g) - k - nashWage β w0 0 v = g - k := by
  unfold nashWage
  ring

/-- **Any severance of at least `k - β g` restores the investment.** -/
theorem severance_restores {β w0 v g k S : ℝ} (hS : k - β * g ≤ S) :
    nashWage β w0 0 v ≤ nashWage β w0 S (v + g) - k := by
  unfold nashWage
  linarith

/-- **The employer still gains from the match.** Under the aligned severance the employer's ex post profit after the
investment is `(1 - β)(v - w0)`, at least zero where the match without the investment is worth the worker's outside
wage (`w0 ≤ v`): the protection does not drive the employer out. -/
theorem employer_participates {β w0 v g : ℝ} (hβ : β ≤ 1) (hv : w0 ≤ v) :
    0 ≤ nashProfit β w0 ((1 - β) * g) (v + g) := by
  have e : nashProfit β w0 ((1 - β) * g) (v + g) = (1 - β) * (v - w0) := by
    unfold nashProfit
    ring
  rw [e]
  exact mul_nonneg (by linarith) (by linarith)

/-- **What the specific investment adds to the match, net of its cost**, under a severance `S` tied to tenure: the
worker invests (I1) when its private return `S + β g` covers the cost `k`, and then the match gains `g - k`. -/
noncomputable def gainAt (β g k S : ℝ) : ℝ := if k ≤ S + β * g then g - k else 0

/-- **Epstein (1984) and its exception, exactly.** Compare at will (no severance, no procedural cost) with dismissal
protection (severance tied to tenure at `(1 - β) g`, and a deadweight cost `D ≥ 0` of the dismissal procedure: hearings,
litigation, delay). Protection yields the larger surplus if and only if the worker's specific investment is held up at
will (`β g < k`) and its net gain exceeds the procedural cost (`D < g - k`). Without held-up specific investment
(the worker invests anyway, or the investment is not worth its cost), at will is at least as good: it is the
efficient default. -/
theorem protection_better_iff {β g k D : ℝ} (hβ1 : β ≤ 1) (hg : 0 ≤ g) (hD : 0 ≤ D) :
    gainAt β g k 0 < gainAt β g k ((1 - β) * g) - D ↔ β * g < k ∧ D < g - k := by
  have hβg : β * g ≤ g := by nlinarith
  unfold gainAt
  have e : (1 - β) * g + β * g = g := by ring
  rw [e, zero_add]
  constructor
  · intro h
    by_cases h1 : k ≤ β * g
    · rw [ite_eq_left h1, ite_eq_left (h1.trans hβg)] at h
      linarith
    · rw [ite_eq_right h1] at h
      by_cases h2 : k ≤ g
      · rw [ite_eq_left h2] at h
        exact ⟨not_le.1 h1, by linarith⟩
      · rw [ite_eq_right h2] at h
        linarith
  · rintro ⟨h1, h2⟩
    rw [ite_eq_right (not_le.2 h1), ite_eq_left (by linarith : k ≤ g)]
    linarith

/-- **Without held-up specific investment, protection is strictly worse (at will the efficient default).** If the
worker invests at will anyway (`k ≤ β g`) or the investment is not worth its cost (`g < k`), any positive procedural
cost makes protection yield strictly less. -/
theorem protection_worse {β g k D : ℝ} (hβ1 : β ≤ 1) (hg : 0 ≤ g) (hD : 0 < D)
    (hno : k ≤ β * g ∨ g < k) : gainAt β g k ((1 - β) * g) - D < gainAt β g k 0 := by
  have hβg : β * g ≤ g := by nlinarith
  unfold gainAt
  have e : (1 - β) * g + β * g = g := by ring
  rw [e, zero_add]
  rcases hno with h | h
  · rw [ite_eq_left h, ite_eq_left (h.trans hβg)]
    linarith
  · rw [ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 (lt_of_le_of_lt hβg h))]
    linarith

/-- **A worked case.** Bargaining share `1/2`, specific gain `4`, cost `3`, procedural cost `1/2`: the investment is
held up at will (the worker would keep `2 < 3`), and protection gains `1/2`. -/
theorem holdup_example :
    (1 / 2 : ℝ) * 4 < 3 ∧ gainAt (1 / 2) 4 3 0 = 0 ∧ gainAt (1 / 2) 4 3 ((1 - 1 / 2) * 4) - 1 / 2 = 1 / 2 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · unfold gainAt
    rw [ite_eq_right (by norm_num)]
  · unfold gainAt
    rw [ite_eq_left (by norm_num)]
    norm_num

end HoldUp

/-! ## 2. Training, repayment and non-competes (004.25(b)) -/

section Training

/-- **The employer's net gain from paying for general training.** Training costs the employer `t` and raises the
worker's productivity by `a`, here and at every rival employer. A worker who leaves within the agreed period owes the
employer `D` (a repayment clause, a restraint ended by paying damages; `D = 0` without one). Rivals bid the worker's
wage up by `a`; to keep it the employer must pay the rise less what leaving costs the worker, `a - D`. -/
def trainingGain (a t D : ℝ) : ℝ := a - (a - D) - t

/-- The employer's net gain from training is the repayment less the cost. -/
theorem trainingGain_eq (a t D : ℝ) : trainingGain a t D = D - t := by
  unfold trainingGain
  ring

/-- **Becker (1964): without a repayment clause no employer pays for general training** (I1): its net gain is `-t`. -/
theorem no_training {a t : ℝ} (ht : 0 < t) : trainingGain a t 0 < 0 := by
  rw [trainingGain_eq]
  linarith

/-- **A repayment clause of at least the training cost restores the training.** With `D ≥ t` the employer at least
breaks even, and the worker, whose wage rises by `a - D`, keeps the rest of the gain. With `D = t` the worker keeps
`a - t`, the whole net gain of the training. -/
theorem repayment_restores {a t D : ℝ} (hD : t ≤ D) : 0 ≤ trainingGain a t D ∧ a - D + trainingGain a t D = a - t := by
  rw [trainingGain_eq]
  exact ⟨by linarith, by ring⟩

/-- **Paid restraints are enforced exactly when the move they block is inefficient (I1).** Under a restraint on
competition the employer must pay the worker compensation `P` for its duration (paid garden leave), and may instead
release the worker. Its interest protected by the restraint (trade secrets, clients, training) is worth `V`; the
worker's gain from moving to the rival is `r`. A self-interested employer enforces exactly when `P ≤ V`. With `P = r`
it enforces exactly when `r ≤ V`, that is, when the move costs the employer at least what it gains the worker. Without
compensation (`P = 0`) it enforces whenever `0 ≤ V`, also where the move is efficient (`V < r`). -/
theorem restraint_enforced {V r : ℝ} :
    (0 ≤ V - r ↔ r ≤ V) ∧ (0 ≤ V → V < r → 0 ≤ V - 0 ∧ V < r) :=
  ⟨sub_nonneg, fun h h' => ⟨by linarith, h'⟩⟩

end Training

/-! ## 3. Monopsony and the minimum wage (006.47): the mirror of the price cap -/

section Monopsony

/-- **Robinson (1933): a monopsony hires too few and pays too little.** The employer's marginal revenue product of
labour is `p`; the labour supply is `a + b L` (`b > 0`; a single employer faces the whole upward-sloping supply, or,
after Manning (2003), each employer faces its own). The monopsony employment `LM` (`2 b LM = p - a`) maximizes the
employer's profit `(p - (a + b L)) L`; the competitive employment `LC` (`b LC = p - a`) maximizes the total surplus
`(p - a) L - b L²/2`; `LM < LC`; the monopsony wage `a + b LM` is below the marginal revenue product `p`; and the
deadweight loss is `(p - a)²/(8 b) > 0`. This is `MarketFailures.linear_monopoly` with the roles of buyer and seller
exchanged. -/
theorem monopsony {a b p LM LC : ℝ} (hb : 0 < b) (hap : a < p) (hLM : 2 * b * LM = p - a)
    (hLC : b * LC = p - a) :
    (∀ L, (p - (a + b * L)) * L ≤ (p - (a + b * LM)) * LM) ∧
    (∀ L, (p - a) * L - b * L ^ 2 / 2 ≤ (p - a) * LC - b * LC ^ 2 / 2) ∧ LM < LC ∧ a + b * LM < p ∧
    ((p - a) * LC - b * LC ^ 2 / 2) - ((p - a) * LM - b * LM ^ 2 / 2) = (p - a) ^ 2 / (8 * b) ∧
    0 < (p - a) ^ 2 / (8 * b) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := MarketFailures.linear_monopoly (a := p) (b := b) (c := a) hb hap hLM hLC
  refine ⟨fun L => ?_, h2, h3, by linarith, by rw [h4, h5], h6⟩
  have e1 : (p - (a + b * L)) * L = (p - b * L - a) * L := by ring
  have e2 : (p - (a + b * LM)) * LM = (p - b * LM - a) * LM := by ring
  rw [e1, e2]
  exact h1 L

/-- **A minimum wage in the band restores employment (the mirror of `MarketFailures.price_cap`).** With a minimum
wage `m` between the monopsony wage and the marginal revenue product (`a + p ≤ 2 m`, `m ≤ p`), the employer pays
`max (a + b L) m` per worker; the employment `Lm` that workers supply at `m` (`b Lm = m - a`) is its best (I1): no
employment earns more. At `m = p` that employment is the competitive one. -/
theorem minimum_wage {a b p m Lm : ℝ} (hb : 0 < b) (hmp : m ≤ p) (hmM : a + p ≤ 2 * m)
    (hLm : b * Lm = m - a) :
    ∀ L, 0 ≤ L → (p - max (a + b * L) m) * L ≤ (p - max (a + b * Lm) m) * Lm := by
  intro L hL
  have hm' : a + b * Lm = m := by linarith
  rw [hm', max_self]
  rcases le_total (a + b * L) m with h | h
  · rw [max_eq_right h]
    have : L ≤ Lm := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by linarith)
  · rw [max_eq_left h]
    have hL' : Lm ≤ L := by nlinarith
    have h2 : (0 : ℝ) ≤ b * (L + Lm) - (p - a) := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hL') h2]

/-- **The minimum wage raises employment, wages and the total surplus.** Under the hypotheses of `minimum_wage`, with
`2 b LM = p - a`: employment `Lm` is at least the monopsony employment, the wage `m` at least the monopsony wage, and
the total surplus at least the monopsony's; strictly more when the minimum wage is above the monopsony wage. -/
theorem minimum_wage_surplus {a b p m Lm LM : ℝ} (hb : 0 < b) (hmp : m ≤ p) (hmM : a + p ≤ 2 * m)
    (hLm : b * Lm = m - a) (hLM : 2 * b * LM = p - a) :
    LM ≤ Lm ∧ a + b * LM ≤ m ∧ (p - a) * LM - b * LM ^ 2 / 2 ≤ (p - a) * Lm - b * Lm ^ 2 / 2 ∧
    (a + p < 2 * m → (p - a) * LM - b * LM ^ 2 / 2 < (p - a) * Lm - b * Lm ^ 2 / 2) := by
  have h1 : LM ≤ Lm := by nlinarith
  have h2 : Lm ≤ 2 * LM := by nlinarith
  refine ⟨h1, by linarith, ?_, fun h => ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
      mul_nonneg hb.le (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))]
  · have h1' : LM < Lm := by nlinarith
    have hLMpos : 0 < LM := by nlinarith
    have h3 : 0 < 3 * LM - Lm := by linarith
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h1') h3)]

/-- **Above the marginal revenue product no employment pays.** A minimum wage above `p` makes every positive
employment a loss for the employer: the band's upper end is the competitive wage. -/
theorem minimum_wage_above {a b p m L : ℝ} (hpm : p < m) (hL : 0 < L) : (p - max (a + b * L) m) * L < 0 := by
  have : p - max (a + b * L) m < 0 := by
    have := le_max_right (a + b * L) m
    linarith
  exact mul_neg_of_neg_of_pos this hL

/-- **In a competitive labour market a minimum wage above the market wage lowers employment and the total surplus.**
Labour demand (the marginal revenue product) `p - c L`, labour supply `a + b L` (`b, c > 0`); the market clears at
`Ls`. A minimum wage `m` above the market wage leaves the employment `Ld` that employers demand at `m` (`p - c Ld = m`):
`Ld < Ls`, and the total surplus `(p - a) L - (b + c) L²/2` falls. -/
theorem competitive_minimum_wage {a b c p Ls Ld m : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hs : p - c * Ls = a + b * Ls) (hm : a + b * Ls < m) (hd : p - c * Ld = m) :
    Ld < Ls ∧ (p - a) * Ld - (b + c) * Ld ^ 2 / 2 < (p - a) * Ls - (b + c) * Ls ^ 2 / 2 := by
  have h1 : Ld < Ls := by nlinarith
  refine ⟨h1, ?_⟩
  have hp : p = a + (b + c) * Ls := by linarith
  subst hp
  nlinarith [mul_pos (add_pos hb hc) (mul_pos (sub_pos.2 h1) (sub_pos.2 h1))]

/-- **A worked monopsony.** Marginal revenue product `4`, supply `L`: the monopsony hires `2` at the wage `2`; the
competitive employment is `4`; a minimum wage of `3` raises employment to `3` and the total surplus from `6` to `15/2`. -/
theorem monopsony_example :
    (4 - 0) * 2 - 1 * (2 : ℝ) ^ 2 / 2 = 6 ∧ (4 - 0) * 3 - 1 * (3 : ℝ) ^ 2 / 2 = 15 / 2 ∧
    (∀ L, 0 ≤ L → (4 - max (0 + 1 * L) 3) * L ≤ (4 - max (0 + 1 * 3) (3 : ℝ)) * 3) := by
  refine ⟨by norm_num, by norm_num, minimum_wage (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Monopsony

/-! ## 4. Unions and the cartel ban (006.48) -/

section Unions

/-- **A union facing competitive employers is a cartel of sellers (`MarketFailures.linear_monopoly`).** Employers'
demand for labour is `p - c L`; members' reservation wage is `a`. A union that maximizes its members' rents
`(p - c L - a) L` restricts employment to `LU` (`2 c LU = p - a`), below the competitive `L*` (`c L* = p - a`), with
deadweight loss `(p - a)²/(8 c) > 0`: the monopoly result applies, as to any cartel. -/
theorem union_cartel {a c p LU Lstar : ℝ} (hc : 0 < c) (hap : a < p) (hLU : 2 * c * LU = p - a)
    (hL : c * Lstar = p - a) :
    (∀ L, (p - c * L - a) * L ≤ (p - c * LU - a) * LU) ∧
    (∀ L, (p - a) * L - c * L ^ 2 / 2 ≤ (p - a) * Lstar - c * Lstar ^ 2 / 2) ∧ LU < Lstar ∧
    ((p - a) * Lstar - c * Lstar ^ 2 / 2) - ((p - a) * LU - c * LU ^ 2 / 2) = c * LU ^ 2 / 2 ∧
    c * LU ^ 2 / 2 = (p - a) ^ 2 / (8 * c) ∧ 0 < (p - a) ^ 2 / (8 * c) :=
  MarketFailures.linear_monopoly hc hap hLU hL

/-- **A union facing a monopsony: bilateral monopoly.** A union that sets the wage `w` in the band (between the
monopsony wage and the marginal revenue product) acts as the minimum wage does: the employer's best employment is what
workers supply at `w`, at least the monopsony employment (`minimum_wage`, `minimum_wage_surplus`). -/
theorem union_bilateral {a b p w Lw : ℝ} (hb : 0 < b) (hwp : w ≤ p) (hwM : a + p ≤ 2 * w)
    (hLw : b * Lw = w - a) :
    ∀ L, 0 ≤ L → (p - max (a + b * L) w) * L ≤ (p - max (a + b * Lw) w) * Lw :=
  minimum_wage hb hwp hwM hLw

end Unions

/-! ## 5. Safety and compensating differentials (006.49) -/

section Safety

/-- **The employer's cost of a safety level `x`**: what the safety costs, `κ x`, plus the wage premium workers demand
for the job's risk at that level, `prem x`. -/
def safetyCost {X : Type*} (κ prem : X → ℝ) (x : X) : ℝ := κ x + prem x

/-- **Rosen (1986): informed workers make the employer bear the risk.** Where workers know the accident chance `π x`
at each safety level and demand the expected harm `π x · H` as a premium (the compensating differential), the
employer's cost is the social cost of the job's risk. A self-interested employer (I1), choosing the level that
minimizes its cost, chooses one that minimizes the social cost: no regulation is needed. -/
theorem rosen {X : Type*} {κ π : X → ℝ} {H : ℝ} {x : X}
    (hx : ∀ y, safetyCost κ (fun z => π z * H) x ≤ safetyCost κ (fun z => π z * H) y) :
    ∀ y, κ x + π x * H ≤ κ y + π y * H :=
  hx

/-- **Uninformed workers: the risk drops out of the employer's choice.** Where workers cannot see the risk, the
premium they demand does not depend on the safety level (`P` for every level), and the employer's cost-minimizing level
is the one that minimizes the cost of safety alone, whatever the risk. Where that level is not the one that minimizes
the social cost, the market under-invests in safety. -/
theorem uninformed_choice {X : Type*} {κ : X → ℝ} {P : ℝ} {x : X} :
    (∀ y, safetyCost κ (fun _ => P) x ≤ safetyCost κ (fun _ => P) y) ↔ ∀ y, κ x ≤ κ y := by
  unfold safetyCost
  exact forall_congr' fun y => by constructor <;> intro h <;> linarith

/-- **Under-investment without information, strictly.** If under a flat premium the employer chooses `x` (I1, the
cheapest safety), and some level `xs` has a strictly lower social cost, the market's social cost of risk exceeds the
efficient one by a positive amount. -/
theorem uninformed_underinvests {X : Type*} {κ π : X → ℝ} {H : ℝ} {x xs : X}
    (heff : κ xs + π xs * H < κ x + π x * H) : 0 < (κ x + π x * H) - (κ xs + π xs * H) := by
  linarith

end Safety

/-! ## 6. Discrimination: taste-based and statistical (006.50, 002.07 part) -/

section Discrimination

/-- **Becker (1957): taste-based discrimination is a cost the discriminator bears.** An employer that will not hire
workers of one group at the market wage `wX` and pays the higher wage `wY` for equally productive workers of another
earns strictly less on `L > 0` workers: `(y - wY) L < (y - wX) L`. Where employers compete and can enter, the
non-discriminating ones earn more and expand, and the wage gap is competed away. -/
theorem becker_cost {y wX wY L : ℝ} (hw : wX < wY) (hL : 0 < L) : (y - wY) * L < (y - wX) * L := by
  nlinarith

/-! The matching surplus and individual assessment (`matchSurplus`, `match_le`, `individual_beats_group`,
`individual_beats_group_strict`) moved to the core (`Lex.*`). -/

/-- **A Coate–Loury equilibrium for one group** (Coate and Loury 1993). `share` is the share of the group's workers who
invest in the skill a job needs. A worker invests when its cost is below its gain, so the share is `F` of the gain:
the wage premium `ω` if employers assign the group's workers to the skilled job, `0` if not. Employers assign the
group when its share of skilled workers is at least `πs`. -/
def CLEq (F : ℝ → ℝ) (ω πs share : ℝ) (assign : Bool) : Prop :=
  share = (if assign = true then F ω else F 0) ∧ (assign = true ↔ πs ≤ share)

/-- **Self-confirming stereotypes (Coate and Loury 1993).** For one and the same group, with the same costs and the
same jobs, there are two equilibria: in one employers assign the group and a share `F ω ≥ πs` invests; in the other
employers do not assign it and nobody invests, which confirms the employers' belief. Two groups identical in every
fundamental can end in different equilibria: the gap says nothing about the groups. -/
theorem coate_loury {F : ℝ → ℝ} {ω πs : ℝ} (hF0 : F 0 = 0) (hπ : 0 < πs) (hF : πs ≤ F ω) :
    CLEq F ω πs (F ω) true ∧ CLEq F ω πs 0 false := by
  refine ⟨⟨by simp, by simp [hF]⟩, ⟨by simp [hF0], ?_⟩⟩
  simp only [Bool.false_eq_true, false_iff, not_le]
  exact hπ

/-- **One standard for every group removes the gap.** If the assignment cannot depend on the group (one standard),
two groups with the same costs face the same gain, and their equilibrium shares are equal. -/
theorem oneStandard_equal {F : ℝ → ℝ} {ω πs s1 s2 : ℝ} {a : Bool} (h1 : CLEq F ω πs s1 a)
    (h2 : CLEq F ω πs s2 a) : s1 = s2 := by
  rw [h1.1, h2.1]

end Discrimination

/-! ## 6a. Hours: the rat race (004.25, hours) -/

section Hours

/-- **A worker's payoff in an hours race.** Two workers compete for a promotion worth `P`, which goes to the one who
works longer (`true`: long hours), shared on a tie; long hours cost the worker `c`. -/
noncomputable def racePay (P c : ℝ) (mine other : Bool) : ℝ :=
  (if mine = other then P / 2 else if mine = true then P else 0) - (if mine = true then c else 0)

/-- **The rat race (Akerlof 1976; Landers, Rebitzer and Taylor 1996).** If long hours cost less than half the prize
(`0 < c`, `2 c < P`), working long is each worker's strictly dominant choice (I1), and the equilibrium in which both
work long is worse for both than both working normal hours: the race wastes `c` per worker and moves nothing. -/
theorem rat_race {P c : ℝ} (hc : 0 < c) (hcP : 2 * c < P) :
    (∀ o, racePay P c false o < racePay P c true o) ∧ racePay P c true true < racePay P c false false := by
  refine ⟨fun o => ?_, ?_⟩
  · cases o
    · show P / 2 - 0 < P - c
      linarith
    · show 0 - 0 < P / 2 - c
      linarith
  · show P / 2 - c < P / 2 - 0
    linarith

end Hours

/-! ## 7. Behind the veil: the labour market's surplus, shared by transfers -/

section Veil

variable {W : World} {C : Contract W}

/-! ### (a) Just cause and at will (004.25(a)) -/

/-- **At will is rejected where a worker's specific investment is held up (every chooser, given transfers).** Under
`lA` (at will) the match's surplus is `x0 + gainAt β g k 0`; under `lP` (dismissal only for cause or with severance tied
to tenure at `(1 - β) g`, at the procedural cost `D`) it is `x0 + gainAt β g k ((1 - β) g) - D`. Where the investment
is held up at will (`β g < k`) and worth more than the procedure costs (`D < g - k`), at will is not justified. -/
theorem atWill_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lA lP : C.Law}
    {β g k D x0 : ℝ} (hT : Contract.Transfers C G) (hlP : lP ∈ C.feasible)
    (hA : Contract.Surplus C G k0 lA (x0 + gainAt β g k 0)) (hP : Contract.Surplus C G k0 lP (x0 + (gainAt β g k ((1 - β) * g) - D)))
    (hout : ∀ s b, b ∉ G → C.welfare lA s b ≤ C.welfare lP s b) (hβ1 : β ≤ 1) (hg : 0 ≤ g) (hD : 0 ≤ D)
    (hheld : β * g < k) (hgain : D < g - k) : ¬ C.Justified lA :=
  Contract.Transfers.not_justified_of_surplus hT hlP hA hP hout (by
    have := (protection_better_iff hβ1 hg hD).2 ⟨hheld, hgain⟩
    linarith)

/-- **Without held-up specific investment, dismissal protection is rejected: at will is the default (every chooser,
given transfers; Epstein 1984).** Where the worker invests at will anyway (`k ≤ β g`) or the investment is not worth
its cost (`g < k`), and the procedure costs anything (`D > 0`), the protection law is not justified. -/
theorem protection_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lA lP : C.Law}
    {β g k D x0 : ℝ} (hT : Contract.Transfers C G) (hlA : lA ∈ C.feasible)
    (hA : Contract.Surplus C G k0 lA (x0 + gainAt β g k 0)) (hP : Contract.Surplus C G k0 lP (x0 + (gainAt β g k ((1 - β) * g) - D)))
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lA s b) (hβ1 : β ≤ 1) (hg : 0 ≤ g) (hD : 0 < D)
    (hno : k ≤ β * g ∨ g < k) : ¬ C.Justified lP :=
  Contract.Transfers.not_justified_of_surplus hT hlA hP hA hout (by
    have := protection_worse hβ1 hg hD hno
    linarith)

/-! ### (b) Training repayment and non-competes (004.25(b)) -/

/-- **Training repayment clauses: refusing to enforce them is rejected (every chooser, given transfers).** Under `lN`
no clause binding a trained worker is enforced, so no employer pays for general training (`no_training`) and the
surplus is `x0`; under `lR` a clause that the worker can always end by repaying the training cost is enforced (a
reversible commitment, exit by damages, which the rule against enforced irreversible surrender allows), the training happens (`repayment_restores`) and the
surplus is `x0 + (a - t)`. Where the training is worth its cost (`t < a`), `lN` is not justified. -/
theorem noRepayment_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lN lR : C.Law}
    {a t x0 : ℝ} (hT : Contract.Transfers C G) (hlR : lR ∈ C.feasible) (hN : Contract.Surplus C G k0 lN x0)
    (hR : Contract.Surplus C G k0 lR (x0 + (a - t))) (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lR s b)
    (hat : t < a) : ¬ C.Justified lN :=
  Contract.Transfers.not_justified_of_surplus hT hlR hN hR hout (by linarith)

/-- **A non-compete enforced by compelled performance is rejected (every chooser, G; `Contracts.Surrender`).** The
worker `y` has bound itself, for the compensation `p`, not to compete with the employer `x`, an interest worth `v` to
`x`; what keeping out of competition costs `y` is `cost s`. Where a bad employer (G) uses the restraint to abuse the
worker (`v < cost s` whenever `x` is bad), the law that compels the restraint with no way out is not justified when the
law that lets the worker end it by paying the employer's loss `v` is feasible. -/
theorem noncompete_compelled_not_justified {x y : W.Being} {v p : ℝ} {cost : C.State → ℝ} {z : W.Liberty}
    {lS lD : C.Law} (h : Contracts.Surrender C x y v p cost z lS lD) (hxy : x ≠ y) (hx : W.actor x)
    (habuse : ∀ s, C.bad s x → v < cost s) (hlD : lD ∈ C.feasible) : ¬ C.Justified lS :=
  h.not_justified hxy hx habuse hlD

/-- **An indefinite non-compete, or one with no way out, breaks the rule against enforced irreversible surrender (above the veil).** A restraint that the
worker accepted and cannot end, at any price, is an irreversible surrender of the liberty to work: the law enforcing it
is outside the rule (`Contract.NoSurrenderEnforced`). -/
theorem noncompete_irreversible_breaks_rule {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    {x y : W.Being} {v p : ℝ} {cost : C.State → ℝ} {z : W.Liberty} {lS lD : C.Law}
    (h : Contracts.Surrender C x y v p cost z lS lD) (hby : bySurrender lS y z) (hirr : irreversible lS y z) :
    ¬ Contract.NoSurrenderEnforced C bySurrender irreversible lS :=
  h.breaks_rule hby hirr

/-- **A non-compete the worker can end by paying the employer's loss (or one paid as garden leave the employer may end)
meets the rule against enforced irreversible surrender**, and, if the veil justifies it, it is chosen within the rule: a reversible restraint with compensation
may be enforced. -/
theorem noncompete_buyout_ok {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    {x y : W.Being} {v p : ℝ} {cost : C.State → ℝ} {z : W.Liberty} {lS lD : C.Law}
    (h : Contracts.Surrender C x y v p cost z lS lD) (hrev : ∀ b w, bySurrender lD b w → ¬ irreversible lD b w)
    (hby : bySurrender lS y z) (hirr : irreversible lS y z) (hj : C.Justified lD) :
    Contract.NoSurrenderEnforced C bySurrender irreversible lD ∧
      ¬ Contract.NoSurrenderEnforced C bySurrender irreversible lS ∧
      C.JustifiedWithin {l | Contract.NoSurrenderEnforced C bySurrender irreversible l} lD :=
  ⟨(h.reversible_ok hrev hby hirr).1, (h.reversible_ok hrev hby hirr).2,
    Contracts.Surrender.exit_justifiedWithin hrev hj⟩

/-! ### (c) Liberty beyond working hours; taste-based discrimination: disapproval is not harm -/

/-- **A law that turns only disapproval into a loss for a being is rejected (every chooser; disapproval is not counted).** If
moving from `lX` to `lF` costs every being other than `b` no more than the disapproval it adds (`Disapproval.Only`),
`b` is no worse off and strictly better off in some state, and `lF` is feasible, then `lX` is not justified. -/
theorem disapproval_not_justified (D : Disapproval C) {lX lF : C.Law} {b : W.Being} (hF : lF ∈ C.feasible)
    (honly : D.Only lX lF b) (hb : ∀ s, C.welfare lX s b ≤ C.welfare lF s b)
    (hgain : ∃ s, C.welfare lX s b < C.welfare lF s b) : ¬ C.Justified lX := by
  obtain ⟨s₀, hs₀⟩ := hgain
  refine Contract.not_justified_of_better hF (fun s c => ?_) ⟨s₀, b, hs₀⟩
  by_cases hc : c = b
  · subst hc
    exact hb s
  · exact D.welfare_le_of_only honly s c hc

/-- **The employment contract does not reach the worker's life outside working hours (004.25(c)).** Under `lX` the
employer may dismiss the worker `b` for self-regarding conduct outside working hours; under `lF` it may not. Where the
employer's loss from that conduct is only its disapproval, `lX` is not justified (`disapproval_not_justified`). Conduct
that harms the employer (competing, disclosing its secrets) is not disapproval, and is governed by the restraint and
secrecy rules. -/
theorem offDuty_not_justified (D : Disapproval C) {lX lF : C.Law} {b : W.Being} (hF : lF ∈ C.feasible)
    (honly : D.Only lX lF b) (hb : ∀ s, C.welfare lX s b ≤ C.welfare lF s b)
    (hgain : ∃ s, C.welfare lX s b < C.welfare lF s b) : ¬ C.Justified lX :=
  disapproval_not_justified D hF honly hb hgain

/-- **Exclusion by taste is rejected (002.07(a), 006.50; Becker 1957).** Under `lX` an employer (or a seller) may
refuse a being `b` because of its kind, substrate or lineage; under `lF` it may not. Where what the employer, its other
workers or its customers lose from dealing with `b` is only their disapproval of `b`'s kind, `lX` is not justified:
disapproval is not harm, so it never justifies exclusion. -/
theorem exclusion_not_justified (D : Disapproval C) {lX lF : C.Law} {b : W.Being} (hF : lF ∈ C.feasible)
    (honly : D.Only lX lF b) (hb : ∀ s, C.welfare lX s b ≤ C.welfare lF s b)
    (hgain : ∃ s, C.welfare lX s b < C.welfare lF s b) : ¬ C.Justified lX :=
  disapproval_not_justified D hF honly hb hgain

/-! ### (d) Statistical discrimination, and AIs with standing as paid workers -/

/-- **Hiring by group is rejected where individual assessment is feasible (every chooser, given transfers).** Under
`lG` candidates are hired by a group rule `d`, under `lI` on their own productivity; where the group rule errs on some
candidate, `lG` has the lower surplus (`individual_beats_group_strict`) and is not justified. -/
theorem groupRule_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lG lI : C.Law}
    {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d : ι → Bool} (hT : Contract.Transfers C G)
    (hlI : lI ∈ C.feasible) (hG : Contract.Surplus C G k0 lG (x0 + matchSurplus I θ c d))
    (hI : Contract.Surplus C G k0 lI (x0 + matchSurplus I θ c (fun i => decide (c ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lG s b ≤ C.welfare lI s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (d i₀ = true ∧ θ i₀ < c) ∨ (d i₀ = false ∧ c < θ i₀)) : ¬ C.Justified lG :=
  Contract.Transfers.not_justified_of_surplus hT hlI hG hI hout (by
    have := individual_beats_group_strict hi₀ herr
    linarith)

/-- **Wages by kind without productivity information are rejected (every chooser weakly, the cautious strictly).**
Under `lK` the pay for the same work is `a` less a deduction by kind `ρ (kind b)` (an AI, say, paid less than an
individual for the same work); under `lB` every being gets `a - q`, at no higher payroll (chance-weighted). If some
being is paid less than `a - q` under `lK`, `lB` is superior and `lK` is not justified
(`Insurance.kindRating_not_justified`: a pure transfer between kinds, which the veil refuses). -/
theorem kindWage_not_justified [Nonempty C.State] {G : Finset W.Being} {lK lB : C.Law} {a q : ℝ}
    (ρ : Kind → ℝ) (hK : ∀ s, ∀ b ∈ G, C.welfare lK s b = a - ρ (W.kind b))
    (hB : ∀ s, ∀ b ∈ G, C.welfare lB s b = a - q)
    (hbud : ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (W.kind b))
    (hout : ∀ s b, b ∉ G → C.welfare lK s b = C.welfare lB s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hdiff : q < ρ (W.kind b₀)) (hf : lB ∈ C.feasible) : C.Superior lB lK ∧ ¬ C.Justified lK :=
  Insurance.kindRating_not_justified ρ hK hB hbud hout hb₀ hdiff hf

/-- **Equal pay for interchangeable beings of different kinds** (`EqualRights.expWelfare_eq`). If an AI and an
individual are interchangeable for the veil, a law under which one can expect less than the other for the same work is
not justified. -/
theorem kindPay_not_justified {l : C.Law} {b b' : W.Being} (hp : EqualRights.Interchangeable C b b')
    (hne : C.expWelfare l b ≠ C.expWelfare l b') : ¬ C.Justified l :=
  Insurance.kindPremium_not_justified hp hne

/-- **An AI with standing that works is paid: unpaid work is beaten (every chooser weakly, the utilitarian
strictly).** Under `lU` the controller `o` keeps what the AI `a` produces; under `lP` the AI is paid. If under `lU` the
AI ends no better off than either of the two does under `lP`, the pair's total is no lower under `lP` and higher in
some state (I1: a being that keeps the returns of its work does more of it), nobody else is worse off, and the two have
equal standing per being (`Contract.chance_eq_of_single` for a lineage of one), then `lP` is superior
(`Contract.superior_of_pair`). -/
theorem paid_superior {o a : W.Being} {lU lP : C.Law} (hne : o ≠ a) (hch : C.chance o = C.chance a)
    (hlow : ∀ s, C.welfare lU s a ≤ C.welfare lP s o ∧ C.welfare lU s a ≤ C.welfare lP s a)
    (htot : ∀ s, C.welfare lU s o + C.welfare lU s a ≤ C.welfare lP s o + C.welfare lP s a)
    (hrest : ∀ s b, b ≠ o → b ≠ a → C.welfare lU s b ≤ C.welfare lP s b)
    (hlt : ∃ s, C.welfare lU s o + C.welfare lU s a < C.welfare lP s o + C.welfare lP s a) :
    C.Superior lP lU :=
  Contract.superior_of_pair hne hch (fun s => Or.inr ⟨Or.inl (hlow s), htot s⟩) hrest hlt

open Classical in
/-- **Unpaid work is not justified, given transfers (every chooser).** If paying the AI raises the pair's surplus
(I1), unpaid work is not justified under the transfers premise for the controller and the AI, whatever their standing
(`Lex.Lineages.ownership_beaten_by_contract`, restated for employment). -/
theorem unpaid_not_justified [Nonempty C.State] {o a : W.Being} {k0 : C.State → ℝ} {lU lP : C.Law} {x y : ℝ}
    (hT : Contract.Transfers C {o, a}) (hlP : lP ∈ C.feasible) (hU : Contract.Surplus C {o, a} k0 lU x)
    (hP : Contract.Surplus C {o, a} k0 lP y) (hout : ∀ s b, b ∉ ({o, a} : Finset W.Being) → C.welfare lU s b ≤ C.welfare lP s b)
    (hxy : x < y) : ¬ C.Justified lU :=
  Contract.Transfers.not_justified_of_surplus hT hlP hU hP hout hxy

/-! ### (e) Monopsony, the minimum wage and unions (006.47, 006.48) -/

/-- **An unregulated monopsony is rejected where a minimum wage in the band is feasible (every chooser, given
transfers).** Under `lM` the labour market's surplus is the monopsony's; under `lW` the minimum wage `m` above the
monopsony wage and at most the marginal revenue product sets employment at `Lm` (`minimum_wage`). Then `lM` is not
justified (`minimum_wage_surplus`). -/
theorem monopsony_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lM lW : C.Law}
    {a b p m Lm LM : ℝ} (hT : Contract.Transfers C G) (hlW : lW ∈ C.feasible)
    (hM : Contract.Surplus C G k0 lM ((p - a) * LM - b * LM ^ 2 / 2)) (hW : Contract.Surplus C G k0 lW ((p - a) * Lm - b * Lm ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lM s x ≤ C.welfare lW s x) (hb : 0 < b) (hmp : m ≤ p)
    (hmM : a + p < 2 * m) (hLm : b * Lm = m - a) (hLM : 2 * b * LM = p - a) : ¬ C.Justified lM :=
  Contract.Transfers.not_justified_of_surplus hT hlW hM hW hout ((minimum_wage_surplus hb hmp hmM.le hLm hLM).2.2.2 hmM)

/-- **A minimum wage in a competitive labour market is rejected (every chooser, given transfers).** Under `lW` a
minimum wage above the market wage cuts employment to `Ld`; under `lF` the market clears at `Ls`
(`competitive_minimum_wage`). `lW` is not justified: the safety net, not the wage floor, does the redistribution. -/
theorem minimumWage_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lF lW : C.Law}
    {a b c p Ls Ld m : ℝ} (hT : Contract.Transfers C G) (hlF : lF ∈ C.feasible)
    (hW : Contract.Surplus C G k0 lW ((p - a) * Ld - (b + c) * Ld ^ 2 / 2))
    (hF : Contract.Surplus C G k0 lF ((p - a) * Ls - (b + c) * Ls ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lW s x ≤ C.welfare lF s x) (hb : 0 < b) (hc : 0 < c)
    (hs : p - c * Ls = a + b * Ls) (hm : a + b * Ls < m) (hd : p - c * Ld = m) : ¬ C.Justified lW :=
  Contract.Transfers.not_justified_of_surplus hT hlF hW hF hout (competitive_minimum_wage hb hc hs hm hd).2

/-- **The labour exemption is not general: a union cartel facing competitive employers is rejected (every chooser,
given transfers).** Under `lU` a union may fix the wage against competitive employers (`union_cartel`: employment
`LU`); under `lB` the cartel ban applies to it (employment `L*`). `lU` is not justified. -/
theorem cartel_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lU lB : C.Law}
    {a c p LU Lstar : ℝ} (hT : Contract.Transfers C G) (hlB : lB ∈ C.feasible)
    (hU : Contract.Surplus C G k0 lU ((p - a) * LU - c * LU ^ 2 / 2))
    (hB : Contract.Surplus C G k0 lB ((p - a) * Lstar - c * Lstar ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lU s x ≤ C.welfare lB s x) (hc : 0 < c) (hap : a < p)
    (hLU : 2 * c * LU = p - a) (hL : c * Lstar = p - a) : ¬ C.Justified lU := by
  obtain ⟨-, -, -, h4, h5, h6⟩ := union_cartel hc hap hLU hL
  exact Contract.Transfers.not_justified_of_surplus hT hlB hU hB hout (by linarith)

/-- **Where employers hold monopsony power, banning the union is rejected (every chooser, given transfers).** Under
`lB` the union is banned as a cartel and the employer pays the monopsony wage; under `lU` the union sets the wage `w`
in the band (bilateral monopoly, `union_bilateral`). `lB` is not justified: the labour exemption from the cartel ban
is derived where employers hold monopsony power, and only there. -/
theorem unionBan_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lB lU : C.Law}
    {a b p w Lw LM : ℝ} (hT : Contract.Transfers C G) (hlU : lU ∈ C.feasible)
    (hB : Contract.Surplus C G k0 lB ((p - a) * LM - b * LM ^ 2 / 2)) (hU : Contract.Surplus C G k0 lU ((p - a) * Lw - b * Lw ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lB s x ≤ C.welfare lU s x) (hb : 0 < b) (hwp : w ≤ p)
    (hwM : a + p < 2 * w) (hLw : b * Lw = w - a) (hLM : 2 * b * LM = p - a) : ¬ C.Justified lB :=
  monopsony_not_justified hT hlU hB hU hout hb hwp hwM hLw hLM

/-- **Compulsory membership is rejected where a fee finances the same (002.21; every chooser).** Under `lM` every
worker of the bargaining unit must join the union; under `lF` it pays a fee for the bargaining it benefits from, and
need not join. If no being is worse off under `lF` and some worker (one that does not want to belong) is better off,
`lM` is not justified: the fee finances the public good of bargaining without the curtailment of membership. -/
theorem membership_not_justified {lM lF : C.Law} {u : W.Being} (hF : lF ∈ C.feasible)
    (hle : ∀ s b, C.welfare lM s b ≤ C.welfare lF s b) (hlt : ∃ s, C.welfare lM s u < C.welfare lF s u) :
    ¬ C.Justified lM := by
  obtain ⟨s, hs⟩ := hlt
  exact Contract.not_justified_of_better hF hle ⟨s, u, hs⟩

/-- **A strike ban is rejected where a minimum-service rule is feasible (every chooser weakly, the utilitarian
strictly).** Under `lB` strikes are banned; under `lM` they are allowed with a minimum service that keeps every third
party (every being other than the employer `e` and the union's worker `u`) at least as well off. If the strike
corrects the bargain (under `lB` the worker ends no better off than either does under `lM`, and the pair's total is
no lower, and higher in some state: against a monopsony, employment rises), `lM` is superior and `lB` is not
justified. -/
theorem strikeBan_not_justified {e u : W.Being} {lB lM : C.Law} (hne : e ≠ u) (hch : C.chance e = C.chance u)
    (hlow : ∀ s, C.welfare lB s u ≤ C.welfare lM s e ∧ C.welfare lB s u ≤ C.welfare lM s u)
    (htot : ∀ s, C.welfare lB s e + C.welfare lB s u ≤ C.welfare lM s e + C.welfare lM s u)
    (hrest : ∀ s b, b ≠ e → b ≠ u → C.welfare lB s b ≤ C.welfare lM s b)
    (hlt : ∃ s, C.welfare lB s e + C.welfare lB s u < C.welfare lM s e + C.welfare lM s u)
    (hM : lM ∈ C.feasible) : C.Superior lM lB ∧ ¬ C.Justified lB := by
  have h := paid_superior hne hch hlow htot hrest hlt
  exact ⟨h, Contract.not_justified_of_superior hM h⟩

/-- **An unlimited strike in an essential service cannot overturn the minimum service (the cautious chooser
objects).** If the minimum-service law `lM` leaves every being at least `t` in every state, and the unlimited strike
`lU` leaves some third party (a patient, say) below `t` in some state, `lU` is not superior to `lM`. -/
theorem unlimitedStrike_not_superior {lU lM : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare lM s b)
    (hlow : ∃ s b, C.welfare lU s b < t) : ¬ C.Superior lU lM :=
  Contract.not_superior_of_floor hfl hlow

/-! ### (f) Safety (006.49) -/

/-- **Without disclosure the market's safety is rejected where disclosure lets workers price the risk (every
chooser, given transfers).** Under `lN` workers cannot see the risk, the employer chooses `x` (`uninformed_choice`), and
the surplus is `x0` less the social cost of risk at `x`; under `lD` the risk is disclosed, workers demand the
compensating differential, and the employer chooses `xs` (`rosen`). If `xs` costs society strictly less, `lN` is not
justified. -/
theorem nondisclosure_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lN lD : C.Law}
    {X : Type*} {cs π : X → ℝ} {H x0 : ℝ} {x xs : X} (hT : Contract.Transfers C G) (hlD : lD ∈ C.feasible)
    (hN : Contract.Surplus C G k0 lN (x0 - (cs x + π x * H))) (hDs : Contract.Surplus C G k0 lD (x0 - (cs xs + π xs * H)))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lD s b) (heff : cs xs + π xs * H < cs x + π x * H) :
    ¬ C.Justified lN :=
  Contract.Transfers.not_justified_of_surplus hT hlD hN hDs hout (by linarith)

/-- **A uniform safety standard is rejected where disclosure works and employers differ (every chooser, given
transfers).** Employers `i ∈ E` differ in their costs of safety `cs i`; under `lS` all must meet the standard `xbar`;
under `lD` the risk is disclosed and each chooses its own efficient level `xo i` (`rosen`). If the standard costs
society strictly more in total, `lS` is not justified. Standards remain where the risk cannot be disclosed or workers
cannot judge it: there `lD` is not feasible. -/
theorem standard_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lS lD : C.Law}
    {X ι : Type*} {E : Finset ι} {cs π : ι → X → ℝ} {H x0 : ℝ} {xbar : X} {xo : ι → X}
    (hT : Contract.Transfers C G) (hlD : lD ∈ C.feasible)
    (hS : Contract.Surplus C G k0 lS (x0 - ∑ i ∈ E, (cs i xbar + π i xbar * H)))
    (hDs : Contract.Surplus C G k0 lD (x0 - ∑ i ∈ E, (cs i (xo i) + π i (xo i) * H)))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lD s b)
    (heff : ∑ i ∈ E, (cs i (xo i) + π i (xo i) * H) < ∑ i ∈ E, (cs i xbar + π i xbar * H)) :
    ¬ C.Justified lS :=
  Contract.Transfers.not_justified_of_surplus hT hlD hS hDs hout (by linarith)

/-! ### (g) Hours (004.25) -/

/-- **A cap on positional hours is not hard paternalism: it stands under the rule against hard paternalism.** If the capped law `l` leaves every
being at least `t` in every state, and the law `l'` that frees the worker `b` from the cap (so that it can outwork the
others) leaves some other worker below `t` in some state, the cautious chooser strictly prefers the cap, even with
`b`'s own welfare floored where `b` can judge its own good (`Contract.mandate_stands`): the cap protects the other
workers from the race, not `b` from itself. -/
theorem hoursCap_stands {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being} {t : ℝ}
    (hfl : ∀ s c, t ≤ C.welfare l s c) (hlow : ∃ s c, c ≠ b ∧ C.welfare l' s c < t) :
    ¬ C.PrefersP (C.judged compt l l' b) (C.welfare l) :=
  Contract.mandate_stands hfl hlow

/-- **The uncapped race is rejected where the cap leaves no one worse off (every chooser).** -/
theorem race_not_justified {lR lC : C.Law} {u : W.Being} (hC : lC ∈ C.feasible)
    (hle : ∀ s b, C.welfare lR s b ≤ C.welfare lC s b) (hlt : ∃ s, C.welfare lR s u < C.welfare lC s u) :
    ¬ C.Justified lR :=
  membership_not_justified hC hle hlt

end Veil

/-! ## 8. Models: every axiom of `Lex.Axioms` holds, and G3

The world is `Worlds.Kinds.worldK`, the builder `Worlds.Kinds.mkF` (this module's `Models.mk`, moved to `Lex.Worlds`,
with its transfer-closed form `Worlds.Kinds.mkT`): an individual (`0`, in a body), an AI (`1`, in
a robot) and a merged being (`2`, in cyberspace), all actors and parties, each a lineage of one. Three equally likely states, the being of the same
index bad in each (G1, G2, G3: each actor is bad with chance `1/3`). `0` is the employer (or its owner), `1` a worker
(an AI with standing that works), `2` a second worker, a patient or a customer. -/

namespace Models

open Classical
open Worlds.Kinds (worldK mkF mkF_badMinority mkF_value not_superior_mkF Tr mkT mkT_transfers)

/-- Three numbers each at least `t` and adding up to at most `3 t` are each at most `t`. -/
theorem le_of_three {f : Fin 3 → ℝ} {t : ℝ} (hge : ∀ b, t ≤ f b) (hsum : f 0 + f 1 + f 2 ≤ 3 * t) (b : Fin 3) :
    f b ≤ t := by
  have h0 := hge 0
  have h1 := hge 1
  have h2 := hge 2
  fin_cases b
  · show f 0 ≤ t
    linarith
  · show f 1 ≤ t
    linarith
  · show f 2 ≤ t
    linarith

/-! ### Model MT: transfers; the competitive minimum wage rejected, the market with transfers justified -/

/-- The base laws of the labour market of models MT and MN. -/
inductive LM
  /-- The competitive market. -/
  | free
  /-- A minimum wage above the market wage. -/
  | minWage
  deriving DecidableEq

/-- Welfare in model MT: the competitive market with marginal revenue product `4 - L` and supply `L` (`Ls = 2`, wage
`2`): the employer's owner gets `2`, each worker `1`. Under a minimum wage of `3` employment falls to `1`: the owner
gets `1/2`, the AI keeps its job (`5/2`), the merged being loses it (`0`). Surplus `4` against `3`
(`competitive_minimum_wage`). -/
noncomputable def wM : LM → Fin 3 → Fin 3 → ℝ
  | .free, _, b => if b = 0 then 2 else 1
  | .minWage, _, b => if b = 0 then 1 / 2 else if b = 1 then 5 / 2 else 0

/-- **Model MT.** -/
noncomputable abbrev cT : Contract worldK := mkT LM Set.univ wM

instance : Nonempty cT.State := ⟨(0 : Fin 3)⟩

/-- The surplus of a law of model MT, whatever its transfers. -/
theorem cT_surplus (l : LM) (τ : Tr) (hτ : ∀ s, ∑ b, τ s b = 0) :
    Contract.Surplus cT Finset.univ (fun _ => 0) (l, τ) (∑ b, wM l 0 b) := by
  intro s
  show ∑ b ∈ Finset.univ, (wM l s b + τ s b) = 0 + ∑ b, wM l 0 b
  rw [Finset.sum_add_distrib, hτ s]
  cases l <;> norm_num [wM, Fin.sum_univ_three]

/-- The equalizing transfers: everyone gets `4/3`. -/
noncomputable def eqT : Tr := fun s b => 4 / 3 - wM .free s b

/-- **Model MT's verdicts.** The transfers premise and the surplus premise hold; the clean model's numbers are those
of `competitive_minimum_wage`; the minimum wage, with any transfers, is not justified
(`minimumWage_not_justified` through `Contract.Transfers.not_justified_of_surplus`); the competitive market with the equalizing
transfers is justified (a free market after a redistribution, as `Lex.Markets` derives); G3 holds. -/
theorem cT_results :
    Contract.Transfers cT Finset.univ ∧
    ((4 : ℝ) - 1 * 2 = 0 + 1 * 2 ∧ (0 : ℝ) + 1 * 2 < 3 ∧ (4 : ℝ) - 1 * 1 = 3 ∧
      (4 - 0) * 1 - (1 + 1) * (1 : ℝ) ^ 2 / 2 = 3 ∧ (4 - 0) * 2 - (1 + 1) * (2 : ℝ) ^ 2 / 2 = 4) ∧
    (∀ τ : Tr, (∀ s, ∑ b, τ s b = 0) → ¬ cT.Justified (LM.minWage, τ)) ∧
    cT.Justified (LM.free, eqT) ∧ BadMinority cT := by
  have hfree : ((LM.free, (0 : Tr)) : cT.Law) ∈ cT.feasible := ⟨Set.mem_univ _, fun s => by simp⟩
  refine ⟨mkT_transfers, by norm_num, fun τ hτ => ?_, ?_, mkF_badMinority⟩
  · refine Contract.Transfers.not_justified_of_surplus mkT_transfers hfree (cT_surplus .minWage τ hτ)
      (cT_surplus .free 0 (fun s => by simp)) (fun s b hb => absurd (Finset.mem_univ b) hb) ?_
    norm_num [wM, Fin.sum_univ_three]
  · have hsure : ∀ s b, cT.welfare (LM.free, eqT) s b = 4 / 3 := fun s b => by
      show wM .free s b + (4 / 3 - wM .free s b) = 4 / 3
      ring
    refine ⟨⟨Set.mem_univ _, fun s => ?_⟩, ?_⟩
    · show ∑ b, (4 / 3 - wM .free s b) = 0
      norm_num [wM, Fin.sum_univ_three]
    rintro ⟨l, τ⟩ ⟨-, hτ⟩ hsup
    by_cases hlow : ∃ s b, cT.welfare (l, τ) s b < 4 / 3
    · exact Contract.not_superior_of_floor (fun s b => (hsure s b).ge) hlow hsup
    · have hge : ∀ s b, (4 / 3 : ℝ) ≤ cT.welfare (l, τ) s b := fun s b =>
        not_lt.1 fun h => hlow ⟨s, b, h⟩
      refine Contract.not_superior_of_le (fun s b => ?_) hsup
      rw [hsure s b]
      have hsum : cT.welfare (l, τ) s 0 + cT.welfare (l, τ) s 1 + cT.welfare (l, τ) s 2 ≤ 3 * (4 / 3) := by
        have h := hτ s
        simp only [Fin.sum_univ_three] at h
        show (wM l s 0 + τ s 0) + (wM l s 1 + τ s 1) + (wM l s 2 + τ s 2) ≤ 3 * (4 / 3)
        cases l <;> norm_num [wM] <;> linarith
      exact le_of_three (f := fun b => cT.welfare (l, τ) s b) (hge s) hsum b

/-! ### Model MN: without transfers, the minimum wage in a competitive market is justified -/

/-- Welfare in model MN: the free market gives the owner `3` and each worker `1` (surplus `5`); the minimum wage
gives the owner `1` and each worker `3/2` (surplus `4`). No transfers are feasible. -/
noncomputable def wN : LM → Fin 3 → Fin 3 → ℝ
  | .free, _, b => if b = 0 then 3 else 1
  | .minWage, _, b => if b = 0 then 1 else 3 / 2

/-- **Model MN.** -/
noncomputable abbrev cN : Contract worldK := mkF LM Set.univ wN (fun _ _ _ => True)

/-- **The transfers premise is needed.** In model MN the surplus premise holds with the minimum wage's surplus (`4`)
below the free market's (`5`), and yet both laws are justified: the utilitarian prefers the market, the cautious
chooser `min (·, 3/2)` the minimum wage. Without transfers the veil can keep a minimum wage in a competitive market as
the only redistribution it has. G3 holds. -/
theorem cN_results :
    Contract.Surplus cN Finset.univ (fun _ => 0) LM.minWage 4 ∧ Contract.Surplus cN Finset.univ (fun _ => 0) LM.free 5 ∧
    cN.Justified LM.minWage ∧ cN.Justified LM.free ∧ BadMinority cN := by
  refine ⟨fun s => ?_, fun s => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mkF_badMinority⟩
  · show ∑ b ∈ Finset.univ, wN .minWage s b = 0 + 4
    norm_num [wN, Fin.sum_univ_three]
  · show ∑ b ∈ Finset.univ, wN .free s b = 0 + 5
    norm_num [wN, Fin.sum_univ_three]
  · cases l'
    · exact not_superior_mkF (chooser_min (3 / 2)) (by norm_num [wN, Fin.sum_univ_three, min_def])
    · exact Contract.superior_irrefl _
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mkF chooser_id (by norm_num [wN, Fin.sum_univ_three])

/-! ### Model MS: a non-compete, with three actors -/

/-- The laws of model MS. -/
inductive LS
  /-- The restraint is compelled: the worker may not compete, at any price. -/
  | compel
  /-- The worker may end the restraint by paying the employer's loss. -/
  | buyout
  /-- Restraints are void: none is agreed or paid for. -/
  | void
  deriving DecidableEq

/-- What keeping out of competition costs the worker: `9/2` in the state where the employer is bad and abuses the
restraint, `1` otherwise. -/
noncomputable def sCost (s : Fin 3) : ℝ := if s = 0 then 9 / 2 else 1

/-- The AI worker `1` is paid `3` for a restraint worth `4` to the employer `0`; the merged being `2` is unaffected. -/
noncomputable def wS : LS → Fin 3 → Fin 3 → ℝ
  | .compel, s, b => if b = 0 then 4 - 3 else if b = 1 then 3 - sCost s else 0
  | .buyout, s, b => if b = 0 then Contracts.buyerPay 4 3 4 true (decide (sCost s ≤ 4))
      else if b = 1 then Contracts.sellerWelfare 3 (sCost s) 4 true (decide (sCost s ≤ 4)) else 0
  | .void, _, _ => 0

/-- Under the compelled restraint the worker lacks its liberty to compete; the other laws leave every liberty. -/
def frS : LS → Fin 3 → Unit → Prop
  | .compel, b, _ => b ≠ 1
  | _, _, _ => True

/-- The compelled restraint curtails the worker's liberty through its own agreement, and cannot be undone. -/
def byS (l : LS) (b : Fin 3) (_ : Unit) : Prop := l = .compel ∧ b = 1

/-- **Model MS.** -/
noncomputable abbrev cS : Contract worldK := mkF LS Set.univ wS frS

/-- **The surrender premise is consistent with three actors and G3.** -/
theorem cS_premise : Contracts.Surrender cS 0 1 4 3 sCost () .compel .buyout := by
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s b h0 h1 => ?_, ?_, trivial,
    fun b w _ => trivial⟩
  · show wS .compel s 1 = 3 - sCost s
    simp [wS]
  · show wS .compel s 0 = 4 - 3
    simp [wS]
  · show wS .buyout s 1 = _
    simp [wS]
  · show wS .buyout s 0 = _
    simp [wS]
  · show wS .compel s b ≤ wS .buyout s b
    fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [wS]
  · show ¬ ((1 : Fin 3) ≠ 1)
    simp

/-- **Model MS's verdicts.** The compelled non-compete is not justified (`noncompete_compelled_not_justified`); the
restraint the worker can buy out is justified, meets the rule against enforced irreversible surrender and is chosen within it
(`noncompete_buyout_ok`); the compelled restraint breaks it (`noncompete_irreversible_breaks_rule`); G3 holds. -/
theorem cS_results : ¬ cS.Justified .compel ∧ cS.Justified .buyout ∧
    cS.JustifiedWithin {l | Contract.NoSurrenderEnforced cS byS byS l} .buyout ∧
    ¬ Contract.NoSurrenderEnforced cS byS byS .compel ∧ BadMinority cS := by
  have hP := cS_premise
  have hbad : ∀ s, cS.bad s 0 → 4 < sCost s := fun s hs => by
    have : s = 0 := hs
    subst this
    norm_num [sCost]
  have hPar := hP.paretoBetter (by decide) ⟨0, hbad 0 rfl⟩
  have hB : cS.Justified .buyout := by
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l'
    · exact Contract.not_superior_of_le hPar.1
    · exact Contract.superior_irrefl _
    · exact not_superior_mkF chooser_id (by
        norm_num [wS, sCost, Fin.sum_univ_three, Contracts.buyerPay, Contracts.sellerWelfare])
  have hrev : ∀ b w, byS .buyout b w → ¬ byS .buyout b w := fun _ _ h => absurd h.1 (by decide)
  obtain ⟨-, h2, h3⟩ := noncompete_buyout_ok hP hrev ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hB
  exact ⟨noncompete_compelled_not_justified hP (by decide) trivial hbad (Set.mem_univ _), hB, h3, h2,
    mkF_badMinority⟩

/-! ### Model MD: disapproval is not harm (exclusion by kind; conduct outside working hours) -/

/-- The laws of model MD. -/
inductive LD
  /-- The employer may refuse the AI (or dismiss it for its conduct outside working hours). -/
  | excl
  /-- It may not. -/
  | ban
  deriving DecidableEq

/-- Under `excl` the employer leaves a post unfilled (`5/2`, Becker's cost) and the AI `1` gets `0`; under `ban` the
employer gets `3` (its counted welfare: it feels `2`, its disapproval `1` not counted) and the AI `1`. The merged being
`2` gets `2` under both. -/
noncomputable def wD : LD → Fin 3 → Fin 3 → ℝ
  | .excl, _, b => if b = 0 then 5 / 2 else if b = 1 then 0 else 2
  | .ban, _, b => if b = 0 then 3 else if b = 1 then 1 else 2

/-- **Model MD.** -/
noncomputable abbrev cD : Contract worldK := mkF LD Set.univ wD (fun _ _ _ => True)

/-- The employer's disapproval of working with the AI: `1` under the ban, nothing otherwise. -/
noncomputable def dD : Disapproval cD where
  felt l s c := wD l s c - (if l = .ban ∧ c = 0 then 1 else 0)
  disapproval l _ c := if l = .ban ∧ c = 0 then 1 else 0
  disapproval_nonneg l _ c := by
    split_ifs
    · norm_num
    · exact le_rfl
  welfare_eq l s c := by
    show wD l s c = (wD l s c - (if l = .ban ∧ c = 0 then 1 else 0)) + (if l = .ban ∧ c = 0 then 1 else 0)
    ring

/-- **The disapproval premise is consistent.** Moving to the ban costs every being other than the AI no more than the
disapproval it adds. -/
theorem cD_only : dD.Only .excl .ban 1 := by
  intro s c hc
  show (wD .excl s c - (if LD.excl = .ban ∧ c = 0 then 1 else 0)) -
      (wD .ban s c - (if LD.ban = .ban ∧ c = 0 then 1 else 0)) ≤
    (if LD.ban = .ban ∧ c = 0 then 1 else 0) - (if LD.excl = .ban ∧ c = 0 then 1 else 0)
  fin_cases c
  · norm_num [wD]
  · exact absurd rfl hc
  · norm_num [wD]

/-- **Model MD's verdicts.** Exclusion by kind (or dismissal for off-duty conduct) is not justified
(`exclusion_not_justified`, `offDuty_not_justified`); the ban is justified; G3 holds. -/
theorem cD_results : ¬ cD.Justified .excl ∧ cD.Justified .ban ∧ BadMinority cD := by
  have hle : ∀ s b, wD .excl s b ≤ wD .ban s b := fun s b => by
    fin_cases b <;> norm_num [wD]
  refine ⟨exclusion_not_justified dD (Set.mem_univ _) cD_only (fun s => hle s 1)
    ⟨0, by show wD .excl 0 1 < wD .ban 0 1; norm_num [wD]⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  cases l'
  · exact Contract.not_superior_of_le hle
  · exact Contract.superior_irrefl _

/-- Welfare in model MD2: the employer's loss from the ban is real (`3` falls to `1`), not disapproval. -/
noncomputable def wD2 : LD → Fin 3 → Fin 3 → ℝ
  | .excl, _, b => if b = 0 then 3 else if b = 1 then 0 else 2
  | .ban, _, b => if b = 0 then 1 else if b = 1 then 1 else 2

/-- **Model MD2.** -/
noncomputable abbrev cD2 : Contract worldK := mkF LD Set.univ wD2 (fun _ _ _ => True)

/-- **The disapproval premise is needed.** Where the employer's loss from dealing with the being is a real loss, not
disapproval, the veil does not reject exclusion: both laws are justified (the utilitarian prefers exclusion, the
cautious chooser `min (·, 1)` the ban). G3 holds. -/
theorem cD2_results : cD2.Justified .excl ∧ cD2.Justified .ban ∧ BadMinority cD2 := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mkF chooser_id (by norm_num [wD2, Fin.sum_univ_three])
  · cases l'
    · exact not_superior_mkF (chooser_min 1) (by norm_num [wD2, Fin.sum_univ_three, min_def])
    · exact Contract.superior_irrefl _

/-! ### Model MK: strikes in an essential service -/

/-- The laws of model MK. -/
inductive LK
  /-- Strikes are banned. -/
  | ban
  /-- Strikes are allowed with a minimum service. -/
  | minService
  /-- Strikes are unlimited. -/
  | unlimited
  deriving DecidableEq

/-- The employer `0` faces the union's worker `1`; the patient `2` needs the service. The ban: `4`, `1`, `2` (the
monopsony's bargain). The minimum service: `3`, `5/2`, `2` (the strike raises the wage and employment; the total
rises). The unlimited strike: `5/2`, `3`, and the patient suffers (`-1`). -/
noncomputable def wK : LK → Fin 3 → Fin 3 → ℝ
  | .ban, _, b => if b = 0 then 4 else if b = 1 then 1 else 2
  | .minService, _, b => if b = 0 then 3 else if b = 1 then 5 / 2 else 2
  | .unlimited, _, b => if b = 0 then 5 / 2 else if b = 1 then 3 else -1

/-- **Model MK.** -/
noncomputable abbrev cK : Contract worldK := mkF LK Set.univ wK (fun _ _ _ => True)

/-- **Model MK's verdicts.** The ban is beaten by the minimum service (`strikeBan_not_justified`); the unlimited strike
cannot overturn the minimum service (`unlimitedStrike_not_superior`) and is beaten by it; the minimum service is the
one justified law; G3 holds. -/
theorem cK_results : (cK.Superior .minService .ban ∧ ¬ cK.Justified .ban) ∧
    ¬ cK.Superior .unlimited .minService ∧ cK.Superior .minService .unlimited ∧ ¬ cK.Justified .unlimited ∧
    cK.Justified .minService ∧ BadMinority cK := by
  have hban := strikeBan_not_justified (C := cK) (e := 0) (u := 1) (lB := .ban) (lM := .minService)
    (by decide) rfl (fun s => by norm_num [wK]) (fun s => by norm_num [wK])
    (fun s b h0 h1 => by
      show wK .ban s b ≤ wK .minService s b
      fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · norm_num [wK])
    ⟨0, by norm_num [wK]⟩ (Set.mem_univ _)
  have hfl : ∀ s b, (2 : ℝ) ≤ cK.welfare .minService s b := fun s b => by
    show (2 : ℝ) ≤ wK .minService s b
    fin_cases b <;> norm_num [wK]
  have hunl := unlimitedStrike_not_superior (C := cK) (lU := .unlimited) hfl
    ⟨0, 2, by show wK .unlimited 0 2 < 2; norm_num [wK]⟩
  have hsup : cK.Superior .minService .unlimited := by
    refine ⟨fun φ hφ => Filter.Eventually.of_forall fun T => ?_, id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · rw [mkF_value, mkF_value]
      have h := hφ.1 (show (-1 : ℝ) ≤ 2 by norm_num)
      simp only [Fin.sum_univ_three, wK]
      norm_num
      linarith
    · rw [mkF_value, mkF_value]
      norm_num [Fin.sum_univ_three, wK]
  refine ⟨hban, hunl, hsup, Contract.not_justified_of_superior (Set.mem_univ _) hsup,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  cases l'
  · exact Contract.superior_asymm hban.1
  · exact Contract.superior_irrefl _
  · exact hunl

/-! ### Model MP: an AI paid for its work; a union fee in place of membership -/

/-- The laws of model MP. -/
inductive LP
  /-- The controller `0` keeps what the AI `1` produces. -/
  | unpaid
  /-- The AI is paid. -/
  | paid
  /-- Every worker must join the union. -/
  | member
  /-- Workers pay a fee for the bargaining and need not join. -/
  | fee
  deriving DecidableEq

/-- Unpaid: `4`, `0`, `1`; paid: `3`, `2`, `1` (the paid AI works more, I1). Membership: `3`, `1`, `2`; the fee: `3`,
`3/2`, `2` (the AI, which does not want to belong, is better off). -/
noncomputable def wP : LP → Fin 3 → Fin 3 → ℝ
  | .unpaid, _, b => if b = 0 then 4 else if b = 1 then 0 else 1
  | .paid, _, b => if b = 0 then 3 else if b = 1 then 2 else 1
  | .member, _, b => if b = 0 then 3 else if b = 1 then 1 else 2
  | .fee, _, b => if b = 0 then 3 else if b = 1 then 3 / 2 else 2

/-- **Model MP.** -/
noncomputable abbrev cP : Contract worldK := mkF LP Set.univ wP (fun _ _ _ => True)

/-- **Model MP's verdicts.** Paying the AI is superior to unpaid work (`paid_superior`), so unpaid work is not
justified; compulsory membership is not justified where a fee is feasible (`membership_not_justified`); G3 holds. -/
theorem cP_results : cP.Superior .paid .unpaid ∧ ¬ cP.Justified .unpaid ∧ ¬ cP.Justified .member ∧
    BadMinority cP := by
  have h := paid_superior (C := cP) (o := 0) (a := 1) (lU := .unpaid) (lP := .paid) (by decide) rfl
    (fun s => by norm_num [wP]) (fun s => by norm_num [wP])
    (fun s b h0 h1 => by
      show wP .unpaid s b ≤ wP .paid s b
      fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · norm_num [wP])
    ⟨0, by norm_num [wP]⟩
  refine ⟨h, Contract.not_justified_of_superior (Set.mem_univ _) h,
    membership_not_justified (C := cP) (lM := .member) (lF := .fee) (u := 1) (Set.mem_univ _)
      (fun s b => by
        show wP .member s b ≤ wP .fee s b
        fin_cases b <;> norm_num [wP])
      ⟨0, by show wP .member 0 1 < wP .fee 0 1; norm_num [wP]⟩, mkF_badMinority⟩

/-! ### Model MH: hours -/

/-- The laws of model MH. -/
inductive LH
  /-- No cap: both workers work long (`rat_race` with prize `4`, cost `1`). -/
  | race
  /-- A cap on hours: both work normal hours. -/
  | cap
  /-- The cap lifted for the AI `1` alone: it outworks the merged being `2` and takes the prize. -/
  | lift
  deriving DecidableEq

/-- The employer `0` gets `3` under each law; the workers get `1` each in the race, `2` each under the cap; when the
cap is lifted for the AI alone it gets `3` and the other worker `0`. -/
noncomputable def wH : LH → Fin 3 → Fin 3 → ℝ
  | .race, _, b => if b = 0 then 3 else 1
  | .cap, _, b => if b = 0 then 3 else 2
  | .lift, _, b => if b = 0 then 3 else if b = 1 then 3 else 0

/-- **Model MH.** -/
noncomputable abbrev cH : Contract worldK := mkF LH Set.univ wH (fun _ _ _ => True)

/-- **Model MH's verdicts.** The numbers are those of `rat_race` with `P = 4`, `c = 1`; the uncapped race is not
justified; the cap is justified; and it stands under the rule against hard paternalism whoever is judged competent
(`hoursCap_stands`); G3 holds. -/
theorem cH_results (compt : cH.State → worldK.Being → Prop) :
    ((∀ o, racePay 4 1 false o < racePay 4 1 true o) ∧ racePay 4 1 true true < racePay 4 1 false false) ∧
    ¬ cH.Justified .race ∧ cH.Justified .cap ∧ ¬ cH.PrefersP (cH.judged compt .cap .lift 1) (cH.welfare .cap) ∧
    BadMinority cH := by
  have hle : ∀ s b, wH .race s b ≤ wH .cap s b := fun s b => by fin_cases b <;> norm_num [wH]
  have hfl : ∀ s c, (2 : ℝ) ≤ cH.welfare .cap s c := fun s c => by
    show (2 : ℝ) ≤ wH .cap s c
    fin_cases c <;> norm_num [wH]
  refine ⟨rat_race (by norm_num) (by norm_num),
    race_not_justified (C := cH) (lR := .race) (lC := .cap) (u := 1) (Set.mem_univ _) hle
      ⟨0, by show wH .race 0 1 < wH .cap 0 1; norm_num [wH]⟩,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    hoursCap_stands hfl ⟨0, 2, by decide, by show wH .lift 0 2 < 2; norm_num [wH]⟩, mkF_badMinority⟩
  cases l'
  · exact Contract.not_superior_of_le hle
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_floor hfl ⟨0, 2, by show wH .lift 0 2 < 2; norm_num [wH]⟩

/-! ### Clean examples: Coate–Loury, the hold-up and the minimum wage -/

/-- **The Coate–Loury premise is consistent.** With a share `x/2` of workers investing at gain `x`, a premium `1` and
the employers' threshold `1/3`, both equilibria exist. -/
theorem coate_loury_example :
    CLEq (fun x => x / 2) 1 (1 / 3) ((fun x : ℝ => x / 2) 1) true ∧ CLEq (fun x => x / 2) 1 (1 / 3) 0 false :=
  coate_loury (by norm_num) (by norm_num) (by norm_num)

/-! ### Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias mk := Worlds.Kinds.mkF
@[deprecated (since := "2026-12-11")] alias mk_badMinority := Worlds.Kinds.mkF_badMinority
@[deprecated (since := "2026-12-11")] alias mk_value := Worlds.Kinds.mkF_value
@[deprecated (since := "2026-12-11")] alias not_superior_mk := Worlds.Kinds.not_superior_mkF
@[deprecated (since := "2026-12-11")] alias Tr := Worlds.Kinds.Tr
@[deprecated (since := "2026-12-11")] alias mkT := Worlds.Kinds.mkT
@[deprecated (since := "2026-12-11")] alias mkT_transfers := Worlds.Kinds.mkT_transfers

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias Surplus := Contract.Surplus
@[deprecated (since := "2026-12-11")] alias not_justified_of_lower_surplus := Contract.Transfers.not_justified_of_surplus

/-! ## Names moved, second group (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias matchSurplus := Lex.matchSurplus
@[deprecated (since := "2026-12-11")] alias match_le := Lex.match_le
@[deprecated (since := "2026-12-11")] alias individual_beats_group := Lex.individual_beats_group
@[deprecated (since := "2026-12-11")] alias individual_beats_group_strict := Lex.individual_beats_group_strict

end Lex.Employment
