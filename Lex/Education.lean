/-
Lex.Education: education. Articles 006.46 and 002.29
in part (education; the safety net and social insurance are Lex.SocialInsurance's, health care Lex.Health's). The
core shapes it uses are `Contract.Pool` (was `Insurance.Pool`),
`Contract.GuardianCheck` (was `Family.GuardianCheck`) and `Contract.Regulation` (was `MarketFailures.Regulation`), and
its models are built over `Worlds.Kinds` (was `Insurance.Models`) and `Worlds.Small` (was `Family.Small`).

Imports `Lex.SocialInsurance` (with it `Lex.Employment`, `Lex.Insurance`, `Lex.MarketFailures`, `Lex.Freedom` and
their imports) and `Lex.Family`.

Premises: the veil (`Contract.Justified`, the one normative axiom); G (G2; G3 in every model: three actors, one bad per
state); I1 (beings follow their own interest); the adopted premises that malice is not counted, that redistribution corrects
the missing insurance before birth, that regulation is limited to market failures (the capture test), and the
paternalism rules (guardianship for beings that cannot judge their own good; no hard paternalism over competent
beings). These are the only rules above the veil used; none is added. "Every chooser" means every increasing concave
`φ` (Rawls and Harsanyi at once); each result says where it holds only for some choosers.

**Derived.**
* **(006.46(a)) Basic education from the insurance before birth.** Behind the veil one may be born to parents who
  cannot (Loury: a credit constraint) or will not (G: a bad parent; I1: `Family.weiss_willis`) invest in one's
  education. A credit-constrained investment falls short of the efficient one and loses exactly `(R - w)² / 2`
  (`netReturn_le`, `constrained_best`, `loury_loss`); with diminishing returns, equal investment in two children yields
  at least the output of any unequal split of the same total, strictly where returns are strictly concave
  (`equal_split`, `equal_split_strict`: Loury 1981, equity and efficiency coincide). Hence a sure basic education for
  every child, at a level no lower than the mean of what the parents would give (`Contract.Pool`), is superior to
  private provision for every chooser, the cautious strictly (`basic_education_superior`,
  `private_not_justified`; model E1). The mean condition is needed (model E2: the choosers split).
* **(006.46(b)) Loans.** A private lender who cannot take the borrower's future (the rule: no enforced surrender of
  liberty) and faces default by bad borrowers (G) breaks even only at `(1 + r) / (1 - p)`, above the social return
  (`lender_rate`): credit-constrained students underinvest. A **fair income-contingent loan** (Chapman), repaying the
  share `θ` of income with the same expected repayment as a fixed-repayment loan, is weakly preferred by every chooser
  (`icl_ge_mortgage`) and strictly by every strictly concave one (`icl_gt_mortgage`); the fairness condition is
  needed (`icl_unfair_worse`). Model L1: the income-contingent loan is the only justified law among none, a fixed
  loan and itself. **Free tuition financed from general revenue** moves money from those who do not study (and earn
  less) to graduates (who earn more): the move is regressive, and with no net gain it is rejected by every chooser
  (`freeTuition_regressive`, `freeTuition_not_justified`; model F1). Exact: by `Contract.superior_iff_of_regressive`
  the verdict turns on the net gain, so a subsidy is justified only up to the external benefit that makes the net gain
  positive.
* **(006.46(c)) Compulsory schooling is guardianship.** A child cannot judge its own good; under G its parent may be
  bad. A duty of basic education, checked on evidence, is superior to the parent's unchecked choice
  (`compulsory_superior`, `parentalAbsolute_not_justified`, from `Contract.GuardianCheck`); for a ward the duty is not
  hard paternalism (`compulsory_not_paternalism`). The duty ends with capacity: compelling schooling of a being that
  can judge its own good, protecting no one else, breaks the freedom clause (`compulsion_ends_with_capacity`), so
  compulsion is limited to the basic level. **Home instruction.** A ban on home instruction against home instruction
  checked by examination: the utilitarian prefers the ban exactly when the expected harm the examination misses,
  `p m H`, exceeds the expected loss to good families, `(1 - p) q g` (`ban_iff`). Where the examination misses
  nothing the ban is not justified (model S1); where it misses some, the choosers split (model S2) and the cascade's
  freedom step keeps the less restrictive law.
* **(006.46(d)) Public finance need not mean public provision.** Public provision is a regulation of the education
  market and must pass the capture test (`provision_capture_test`, `provision_needs_failure`, from
  `Contract.Regulation`); models V2 (a thin market: the test passes, the choosers split) and V3 (the test fails:
  provision not justified). **Sorting (Epple and Romano 1998).** With linear peer effects, sorting students by
  ability conserves total achievement (`peer_total`) while it raises the able and lowers the rest
  (`sorting_helps_high`, `sorting_hurts_low`): it is a regressive transfer, rejected by every chooser
  (`selection_not_justified`; model V1, where vouchers with open admission are the only justified law).
* **(006.46(e)) Immature AIs.** Training an AI that cannot yet judge its own good is guardianship, not ownership
  (`Family.fiduciary_not_owner`); a developer is checked as any guardian (`training_checked`, `training_unchecked_not_justified`;
  model A1, where the ward is an AI); guardianship ends with capacity (`training_ends_with_capacity`). Nothing in
  §§1–5 mentions kind: every result holds for children, immature AIs and copies in training alike.

**Not derivable, with the suggested rank.** (1) The level of basic education and the subsidy to higher education:
facts (returns, externalities), the legislature's estimates, DEFAULT below the veil. (2) A ban on home instruction
against examined home instruction where the examination misses some neglect (model S2): the veil splits; the cascade's
freedom step (step 2) keeps examined home instruction unless the expected protection of children strictly exceeds the
families' loss (`ban_iff`). (3) Public provision against vouchers in thin markets (model V2): the veil splits; DEFAULT
vouchers, provision where the capture test passes and the legislature so decides.

**Choices made**: E1 basic education free at the point
of use for every being that cannot yet judge its own good, kind-blind, financed from general revenue; E2 higher
education by income-contingent loans collected with the income tax, subsidy only to the measured external benefit, no
general free tuition; E3 a duty of basic education, not of school attendance: home instruction allowed under
examination of outcomes, attendance ordered on evidence of failure; E4 no absolute parental right over schooling; E5
public finance by vouchers to any accredited provider, public provision only where the capture test passes; E6
voucher-funded places admit by lottery when oversubscribed, without selection by ability or fee top-ups; E7 an
immature AI's developer is its fiduciary guardian, with a duty to train it to capacity, checked by a court on
evidence; E8 compulsion ends at capacity, age a rebuttable proxy (`Family.test_preferred`, `Family.proxy_preferred`).
-/
import Lex.SocialInsurance
import Lex.Family

open Finset Filter Topology

namespace Lex.Education

open Contract (netGain Regressive)

/-! ## 1. Credit constraints and the returns to education (Loury 1981) -/

section Returns

/-- The net return to an investment `e` in education whose marginal return falls from `R`: `R e - e² / 2`. -/
noncomputable def netReturn (R e : ℝ) : ℝ := R * e - e ^ 2 / 2

/-- **The efficient investment is `R`.** No investment returns more net than `R`. -/
theorem netReturn_le (R e : ℝ) : netReturn R e ≤ netReturn R R := by
  unfold netReturn
  nlinarith [sq_nonneg (e - R)]

/-- **A credit-constrained family invests all it can and no more than it can.** If the family can finance at most
`w ≤ R`, its best investment is `w`: every feasible `e ≤ w` returns no more. -/
theorem constrained_best {R w e : ℝ} (hw : w ≤ R) (he : e ≤ w) : netReturn R e ≤ netReturn R w := by
  unfold netReturn
  nlinarith [mul_nonneg (sub_nonneg.2 he) (by linarith : (0 : ℝ) ≤ R - (w + e) / 2)]

/-- **(006.46(a), (b)) Loury's loss.** A family constrained to `w` loses exactly `(R - w)² / 2` against the efficient
investment: positive whenever `w < R`. Behind the veil one may be born into the constrained family. -/
theorem loury_loss (R w : ℝ) : netReturn R R - netReturn R w = (R - w) ^ 2 / 2 := by
  unfold netReturn
  ring

/-- The loss is strict below the efficient investment. -/
theorem loury_loss_pos {R w : ℝ} (hw : w < R) : netReturn R w < netReturn R R := by
  have h := loury_loss R w
  have : 0 < (R - w) ^ 2 / 2 := by positivity
  linarith

/-- **(006.46(a)) Equity and efficiency coincide (Loury 1981).** With diminishing returns (`f` concave), equal
investment in two children yields at least the output of any split of the same total. -/
theorem equal_split {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f) (a b : ℝ) :
    f a + f b ≤ 2 * f ((a + b) / 2) := by
  have h := hf.2 (Set.mem_univ a) (Set.mem_univ b) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : 1 / 2 * a + 1 / 2 * b = (a + b) / 2 := by ring
  rw [e] at h
  linarith

/-- **Strictly, where returns are strictly concave and the split is unequal.** -/
theorem equal_split_strict {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ Set.univ f) {a b : ℝ} (hab : a ≠ b) :
    f a + f b < 2 * f ((a + b) / 2) := by
  have h := hf.2 (Set.mem_univ a) (Set.mem_univ b) hab (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : 1 / 2 * a + 1 / 2 * b = (a + b) / 2 := by ring
  rw [e] at h
  linarith

/-- **(006.46(b)) Why private credit fails.** Human capital cannot be pledged (the rule: a contract surrendering
liberty is not enforced), so a lender recovers only from borrowers who repay; under G a share `p > 0` of borrowers is
bad and does not. To break even at the social return `1 + r > 0` the lender must charge `(1 + r) / (1 - p)`, which
exceeds it: education financed by such credit is dearer than its social cost, and constrained students underinvest
(`constrained_best`). -/
theorem lender_rate {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr : 0 < 1 + r) :
    (1 - p) * ((1 + r) / (1 - p)) = 1 + r ∧ 1 + r < (1 + r) / (1 - p) := by
  have h1 : 0 < 1 - p := by linarith
  refine ⟨by field_simp, ?_⟩
  rw [lt_div_iff₀ h1]
  nlinarith

end Returns

/-! ## 2. Basic education from the insurance before birth (006.46(a), 002.29) -/

section Basic

variable {W : World} {C : Contract W}

/-- **(006.46(a)) Basic education is part of the insurance before birth** (every chooser weakly; the cautious chooser
`min (·, v)` strictly). Under `lP` each child's education depends on its parents: on their means (Loury) and on
whether they are good (G). Under `lB` every child in `G` receives the sure level `v`, financed from general revenue.
If `v` is no lower than the mean of what the children would receive privately (the `mean` field of the pool: by
`equal_split`, equalizing investment raises the mean where returns diminish) and some child would fall below `v`,
public finance of basic education is superior to private provision. -/
theorem basic_education_superior {G : Finset W.Being} {lP lB : C.Law} {v : ℝ} (h : Contract.Pool C G lP lB v)
    {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G) (hlow : C.welfare lP s₀ b₀ < v) : C.Superior lB lP :=
  h.superior hb₀ hlow

/-- **(006.46(a)) Leaving basic education to the parents is not justified** where public finance is feasible. -/
theorem private_not_justified {G : Finset W.Being} {lP lB : C.Law} {v : ℝ} (h : Contract.Pool C G lP lB v)
    {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G) (hlow : C.welfare lP s₀ b₀ < v) (hlB : lB ∈ C.feasible) :
    ¬ C.Justified lP :=
  Contract.not_justified_of_superior hlB (basic_education_superior h hb₀ hlow)

end Basic

/-! ## 3. Loans that insure (006.46(b); Chapman 2006) -/

section Loans

/-- **(006.46(b)) A fair income-contingent loan beats a fixed-repayment loan (every chooser).** A graduate earns `yL`
with weight `p` or `yH ≥ yL` with weight `q`. A fixed-repayment ("mortgage") loan takes `K` in both; an income-contingent
loan takes the share `θ ∈ [0, 1]` of income, with the same expected repayment (`θ (p yL + q yH) = (p + q) K`). The
graduate keeps more when it earns little and less when it earns much, with the same mean: every chooser weakly prefers
the income-contingent loan. -/
theorem icl_ge_mortgage {φ : ℝ → ℝ} (hφ : Chooser φ) {p q yL yH K θ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : 0 < p + q) (hy : yL ≤ yH) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hfair : θ * (p * yL + q * yH) = (p + q) * K) :
    p * φ (yL - K) + q * φ (yH - K) ≤ p * φ ((1 - θ) * yL) + q * φ ((1 - θ) * yH) := by
  have hL : θ * yL ≤ K := by
    have : (p + q) * (θ * yL) ≤ (p + q) * K := by
      rw [← hfair]; nlinarith [mul_nonneg (mul_nonneg hθ0 hq) (sub_nonneg.2 hy)]
    exact le_of_mul_le_mul_left this hpq
  have hH : K ≤ θ * yH := by
    have : (p + q) * K ≤ (p + q) * (θ * yH) := by
      rw [← hfair]; nlinarith [mul_nonneg (mul_nonneg hθ0 hp) (sub_nonneg.2 hy)]
    exact le_of_mul_le_mul_left this hpq
  have hmid : (1 - θ) * yL ≤ (1 - θ) * yH := mul_le_mul_of_nonneg_left hy (sub_nonneg.2 hθ1)
  exact Contract.two_contract hφ hp hq (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)

/-- **Strictly, for every strictly concave chooser**, where both outcomes have positive weight, the incomes differ and
the share is in `(0, 1)`. -/
theorem icl_gt_mortgage {φ : ℝ → ℝ} (hmono : Monotone φ) (hφ : StrictConcaveOn ℝ Set.univ φ) {p q yL yH K θ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hy : yL < yH) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hfair : θ * (p * yL + q * yH) = (p + q) * K) :
    p * φ (yL - K) + q * φ (yH - K) < p * φ ((1 - θ) * yL) + q * φ ((1 - θ) * yH) := by
  have hpq : 0 < p + q := by linarith
  have hL : θ * yL < K := by
    have : (p + q) * (θ * yL) < (p + q) * K := by
      rw [← hfair]; nlinarith [mul_pos (mul_pos hθ0 hq) (sub_pos.2 hy)]
    exact lt_of_mul_lt_mul_left this hpq.le
  have hH : K < θ * yH := by
    have : (p + q) * K < (p + q) * (θ * yH) := by
      rw [← hfair]; nlinarith [mul_pos (mul_pos hθ0 hp) (sub_pos.2 hy)]
    exact lt_of_mul_lt_mul_left this hpq.le
  have hmid : (1 - θ) * yL ≤ (1 - θ) * yH := mul_le_mul_of_nonneg_left hy.le (by linarith)
  exact Contract.two_contract_strict hmono hφ hp hq (by nlinarith) hmid (by nlinarith) (by nlinarith)

/-- **The fairness condition is needed.** If the income-contingent loan collects more in expectation than the fixed
loan (`θ (p yL + q yH) > (p + q) K`), the utilitarian strictly prefers the fixed loan. -/
theorem icl_unfair_worse {p q yL yH K θ : ℝ} (hunfair : (p + q) * K < θ * (p * yL + q * yH)) :
    p * ((1 - θ) * yL) + q * ((1 - θ) * yH) < p * (yL - K) + q * (yH - K) := by
  nlinarith

variable {W : World} {C : Contract W}

/-- **(006.46(b)) Free tuition from general revenue is regressive.** Under `lI` graduates repay their education by an
income-contingent loan; under `lF` tuition is free and paid by a tax on all. Suppose the beings in `N` (those who do not
study, or study and earn little) pay the tax `τ ≥ 0` under `lF` and nothing under `lI`, and end at or below `m` under
`lI`; the beings in `Gr` (graduates who earn enough to repay) save the repayment `c ≥ 0` under `lF` and end at or above
`m` under `lI`; nobody else is affected. Then the move from income-contingent loans to free tuition is regressive at
`m`: it takes from the worse off to give to the better off. (`SocialInsurance.screen_regressive`, read the other way.) -/
theorem freeTuition_regressive {N Gr : Finset W.Being} {lI lF : C.Law} {τ c m : ℝ}
    (hN : ∀ s, ∀ b ∈ N, C.welfare lI s b = C.welfare lF s b + τ)
    (hGr : ∀ s, ∀ b ∈ Gr, b ∉ N → C.welfare lI s b = C.welfare lF s b - c)
    (hout : ∀ s b, b ∉ N → b ∉ Gr → C.welfare lI s b = C.welfare lF s b)
    (hτ : 0 ≤ τ) (hc : 0 ≤ c) (hNm : ∀ s, ∀ b ∈ N, C.welfare lI s b ≤ m)
    (hGm : ∀ s, ∀ b ∈ Gr, b ∉ N → m ≤ C.welfare lI s b) : Regressive C lF lI m :=
  SocialInsurance.screen_regressive (v := τ + c) (fun s b hb => by rw [hN s b hb]; ring) hGr hout
    (by linarith) hc hNm hGm

/-- **(006.46(b)) Free tuition is rejected where it gains nothing on net (every chooser; the cautious strictly).** If
the move from income-contingent loans `lI` to free tuition `lF` is regressive at some `m`, someone loses, and the
veil-weighted net gain is eventually not positive (the tax only moves the repayment onto others; any deadweight loss
makes it negative), free tuition is not justified. The condition is exact (`Contract.superior_iff_of_regressive`): a
subsidy is justified only up to an external benefit that makes the net gain positive. -/
theorem freeTuition_not_justified {lI lF : C.Law} {m : ℝ} (hlI : lI ∈ C.feasible) (hR : Regressive C lF lI m)
    (hloss : ∃ s b, C.welfare lF s b < C.welfare lI s b) (hnet : ∀ᶠ T in atTop, netGain C lF lI T ≤ 0) :
    ¬ C.Justified lF :=
  Contract.not_justified_of_regressive hlI hR hloss hnet

end Loans

/-! ## 4. Compulsory schooling as guardianship (006.46(c)) -/

section Compulsory

variable {W : World} {C : Contract W}

/-- **(006.46(c)) A duty of basic education, checked on evidence, is superior to the parent's unchecked choice**
(every chooser weakly, the utilitarian strictly; `Contract.GuardianCheck`). Under `lF` the guardian `k` (a parent, or
the developer of an AI in training) decides alone; under `lE` a duty of basic education is enforced where there is
evidence that the ward `t` is not being educated. The ward is never worse off, and strictly better off in every state
in which the guardian is bad (G2 supplies one); nobody else is worse off (a bad guardian's gain from neglect is not
counted: it is a gain from harming another). -/
theorem compulsory_superior {k t : W.Being} {lF lE : C.Law} (h : Contract.GuardianCheck C k t lF lE) (hk : W.actor k) :
    C.Superior lE lF :=
  h.superior hk

/-- **(006.46(c)) No absolute parental right over schooling.** Where the checked duty is feasible, the law leaving
education wholly to the guardian is not justified. -/
theorem parentalAbsolute_not_justified {k t : W.Being} {lF lE : C.Law} (h : Contract.GuardianCheck C k t lF lE)
    (hk : W.actor k) (hlE : lE ∈ C.feasible) : ¬ C.Justified lF :=
  h.not_justified hk hlE

/-- **(006.46(c)) For a ward, compulsory education is not hard paternalism** (the rule is the veil's own verdict;
`SocialInsurance.ward_stands`). If `b` cannot judge its own good in any state, the rule judges the lift of the duty
(`l'`) by what it actually gives `b`; if some chooser strictly prefers the duty `l` to its lift, the duty stands. -/
theorem compulsory_not_paternalism {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being}
    (hb : ∀ s, ¬ compt s b) {φ : ℝ → ℝ} (hφ : Chooser φ) (h : ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l) :
    ¬ Contract.PrefersP C (Contract.judged C compt l l' b) (C.welfare l) :=
  SocialInsurance.ward_stands hb hφ h

/-- **(006.46(c)) Compulsion ends with capacity; hence only a basic level is compulsory** (every chooser;
`Family.guardianship_ends`). Once a being can judge its own good in every state, a duty of schooling that protects no
one else (every other being does as well under its lift) and costs the being something breaks the freedom clause
(`Contract.ExAnteFreedom`). Compulsion therefore reaches only as far as the being's lack of capacity: the basic level
needed to judge one's own good. -/
theorem compulsion_ends_with_capacity {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b)
    (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c)
    (hgain : ∃ s, C.welfare l s b < C.welfare (lift l b x) s b) : ¬ Contract.ExAnteFreedom C compt lift l :=
  Family.guardianship_ends hb hx hf hothers hgain

end Compulsory

section HomeInstruction

/-- **(006.46(c)) A ban on home instruction against home instruction under examination: the weighing.** A guardian is
bad with chance `p`; a bad guardian's neglect harms the ward by `H`, and the examination misses it with chance `m`. A
good guardian's family gains `g` from home instruction with chance `q`. Against examined home instruction, the ban
gives the ward the expected welfare `p (m (-H)) + (1 - p) (q g)` against the ban's `0` (school for all): the
utilitarian prefers the ban exactly when the expected harm the examination misses exceeds the expected loss to good
families. -/
theorem ban_iff {p m H q g : ℝ} :
    p * (m * (-H)) + (1 - p) * (q * g) < 0 ↔ (1 - p) * (q * g) < p * (m * H) := by
  constructor <;> intro h <;> nlinarith

/-- **Where the examination misses nothing, the ban only costs.** With `m = 0` and good families gaining (`p < 1`,
`0 < q`, `0 < g`), examined home instruction gives the ward a strictly higher expected welfare than the ban (`0`). -/
theorem exam_better_of_perfect {p q g H : ℝ} (hp : p < 1) (hq : 0 < q) (hg : 0 < g) :
    0 < p * (0 * (-H)) + (1 - p) * (q * g) := by
  have : 0 < (1 - p) * (q * g) := mul_pos (by linarith) (mul_pos hq hg)
  simpa using this

end HomeInstruction

/-! ## 5. Vouchers against public provision (006.46(d)) -/

section Provision

variable {W : World} {C : Contract W}

open Classical in
/-- **(006.46(d)) Public provision must pass the capture test** (`Contract.Regulation.capture_test`; Chapter 5,
Article M2). Read the voucher market (public finance, plural providers) as the market law `lV` and public provision as
the regulation `lP`: the beings of `G` get `base + m` under vouchers and `base + y s` under provision, which falls
short of the best attainable `S*` by `Rgood` when the provider `r` is good and by `Rbad` when it is bad (captured by
producers, or serving itself). If public provision is justified, its expected shortfall, capture included, is at most
the voucher market's: `P(bad) Rbad + P(good) Rgood ≤ S* - m` (in mass units). -/
theorem provision_capture_test {G : Finset W.Being} {lV lP : C.Law} {base : W.Being → ℝ} {m : ℝ}
    {y : C.State → ℝ} (hR : Contract.Regulation C G lV lP base m y) (h : C.Justified lP)
    (hlV : lV ∈ C.feasible) (hG : G.Nonempty) {r : W.Being} {Sstar Rgood Rbad : ℝ}
    (hgood : ∀ s, ¬ C.bad s r → y s = Sstar - Rgood) (hbadr : ∀ s, C.bad s r → y s = Sstar - Rbad) :
    (∑ s ∈ C.states.filter (C.bad · r), C.prob s) * Rbad +
      (∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s) * Rgood ≤
      (∑ s ∈ C.states, C.prob s) * (Sstar - m) :=
  hR.capture_test h hlV hG hgood hbadr

/-- **(006.46(d)) Public provision needs a failing voucher market.** If the provider is an actor (so bad with positive
chance, G) and does strictly worse than the best attainable when bad, a justified public provision implies that the
voucher market falls short of the best attainable (`Contract.Regulation.needs_failure`). -/
theorem provision_needs_failure {G : Finset W.Being} {lV lP : C.Law} {base : W.Being → ℝ} {m : ℝ}
    {y : C.State → ℝ} (hR : Contract.Regulation C G lV lP base m y) (h : C.Justified lP)
    (hlV : lV ∈ C.feasible) (hG : G.Nonempty) {r : W.Being} (hr : W.actor r) {Sstar : ℝ}
    (hle : ∀ s, y s ≤ Sstar) (hcap : ∀ s, C.bad s r → y s < Sstar) : m < Sstar :=
  hR.needs_failure h hlV hG hr hle hcap

end Provision

section Sorting

/-- **(006.46(d)) Linear peer effects: sorting conserves the total (Epple and Romano 1998).** A student of ability
`a` achieves `a + β ā`, with `ā` the mean ability of its school. Two students of abilities `aH`, `aL` achieve together
the same whether they are mixed in one school or sorted into two. -/
theorem peer_total (aH aL β : ℝ) :
    (aH + β * ((aH + aL) / 2)) + (aL + β * ((aH + aL) / 2)) = (aH + β * aH) + (aL + β * aL) := by
  ring

/-- **Sorting lowers the less able** (`β > 0`, `aL < aH`). -/
theorem sorting_hurts_low {aH aL β : ℝ} (hβ : 0 < β) (ha : aL < aH) :
    aL + β * aL < aL + β * ((aH + aL) / 2) := by
  nlinarith

/-- **Sorting raises the more able** by exactly what it takes from the less able. -/
theorem sorting_helps_high {aH aL β : ℝ} (hβ : 0 < β) (ha : aL < aH) :
    aH + β * ((aH + aL) / 2) < aH + β * aH := by
  nlinarith

variable {W : World} {C : Contract W}

/-- **(006.46(d)) Selection by ability in publicly financed places is rejected (every chooser; the cautious
strictly).** Under `lO` voucher-funded schools admit by lottery; under `lS` they select by ability (or by a fee top-up
that sorts by means). By `peer_total` the move from `lO` to `lS` gains the able what it takes from the rest, so it is
regressive at the level `m` separating them, and gains nothing on net: `lS` is not justified. -/
theorem selection_not_justified {lO lS : C.Law} {m : ℝ} (hlO : lO ∈ C.feasible) (hR : Regressive C lS lO m)
    (hloss : ∃ s b, C.welfare lS s b < C.welfare lO s b) (hnet : ∀ᶠ T in atTop, netGain C lS lO T ≤ 0) :
    ¬ C.Justified lS :=
  Contract.not_justified_of_regressive hlO hR hloss hnet

end Sorting

/-! ## 6. Training of immature AIs (006.46(e), 004.71) -/

section Training

variable {W : World} {C : Contract W}

/-- **(006.46(e)) A developer training an AI that cannot yet judge its own good is checked as any guardian**
(every chooser weakly, the utilitarian strictly; `Contract.GuardianCheck`). The statement is `compulsory_superior`'s: it
mentions no kind, so the duty of education and its check are the same for a child and an AI in training. -/
theorem training_checked {k t : W.Being} {lU lC : C.Law} (h : Contract.GuardianCheck C k t lU lC) (hk : W.actor k) :
    C.Superior lC lU :=
  compulsory_superior h hk

/-- **(006.46(e)) Unchecked training is not justified** where the check is feasible. -/
theorem training_unchecked_not_justified {k t : W.Being} {lU lC : C.Law} (h : Contract.GuardianCheck C k t lU lC)
    (hk : W.actor k) (hlC : lC ∈ C.feasible) : ¬ C.Justified lU :=
  parentalAbsolute_not_justified h hk hlC

/-- **(006.46(e)) Training under guardianship ends with capacity** (every chooser). Once the AI can judge its own good,
further training it does not want, protecting no one else, breaks the freedom clause; its values are then its own
(mental integrity: `Lex.PersonalRights`). -/
theorem training_ends_with_capacity {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b)
    (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c)
    (hgain : ∃ s, C.welfare l s b < C.welfare (lift l b x) s b) : ¬ Contract.ExAnteFreedom C compt lift l :=
  compulsion_ends_with_capacity hb hx hf hothers hgain

end Training

/-! ## 7. Models

Models E1, E2, L1, F1, A1, V1, V2 and V3 are contracts over `Worlds.Kinds.worldK` (an individual in a body, an AI
in a robot, a merged being in cyberspace; all actors and parties, each a lineage of one), built by
`Worlds.Kinds.mk` (three equally likely states; in state `s` the being of index `s` is bad). Models S1 and S2 are
contracts over `Worlds.Small.world` (two adult individuals `0`, `1`, an adult AI `2`, a child `3` who is not an actor,
and a dolphin `4` of standing `1/2`), built by `Worlds.Small.mk` (six states; in state `s` the adult `s.1` is bad). So
every axiom of `Lex.Axioms` holds in each, and G3 holds (`Worlds.Kinds.mk_badMinority`,
`Worlds.Small.badMinority_mk`). -/

namespace Models

open Classical
open Worlds.Kinds (worldK mk mk_value mk_badMinority upto_univ)

/-! ### Models E1 and E2: basic education

In state `s` the being of index `s` is born to parents who do not invest in its education (bad, or without means):
it gets `2`; the others get `10`. Public finance gives every being a sure level. -/

/-- The laws of models E1 and E2. -/
inductive LE
  /-- Education left to the parents. -/
  | priv
  /-- Basic education financed from general revenue. -/
  | basic

/-- Welfare in model E1: public finance equalizes investment and, returns diminishing (`equal_split`), raises the mean
to `8 > 22/3`. -/
noncomputable def wE1 : LE → Fin 3 → Fin 3 → ℝ
  | .priv, s, b => if s = b then 2 else 10
  | .basic, _, _ => 8

/-- **Model E1.** -/
noncomputable abbrev cE1 : Contract worldK := mk LE Set.univ wE1

/-- In model E1 public finance is a pool at `8` (the premise of `basic_education_superior` holds). -/
theorem e1_pool : Contract.Pool cE1 Finset.univ .priv .basic 8 := by
  refine ⟨fun s b _ => by show wE1 .basic s b = 8; rfl, ?_, fun s b hb => absurd (Finset.mem_univ b) hb⟩
  show ∑ b ∈ (Finset.univ : Finset (Fin 3)), ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) * 1 * (wE1 .priv s b - 8) ≤ 0
  simp [Fin.sum_univ_three, wE1]
  norm_num

/-- **Model E1's verdicts.** Basic education financed from general revenue is justified and leaving it to the parents
is not (`private_not_justified`). G3 holds. -/
theorem e1_results : cE1.Justified .basic ∧ ¬ cE1.Justified .priv ∧ BadMinority cE1 := by
  have hfl : ∀ s b, (8 : ℝ) ≤ cE1.welfare .basic s b := fun s b => by show (8 : ℝ) ≤ wE1 .basic s b; simp [wE1]
  have hlow : cE1.welfare .priv 0 0 < 8 := by show wE1 .priv 0 0 < 8; norm_num [wE1]
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ?_, mk_badMinority⟩
  · cases l' with
    | priv => exact Contract.not_superior_of_floor hfl ⟨0, 0, hlow⟩
    | basic => exact Contract.superior_irrefl _
  · exact private_not_justified e1_pool (Finset.mem_univ _) hlow (Set.mem_univ _)

/-- Welfare in model E2: public finance at a level `6` below the private mean `22/3` (no efficiency gain). -/
noncomputable def wE2 : LE → Fin 3 → Fin 3 → ℝ
  | .priv, s, b => if s = b then 2 else 10
  | .basic, _, _ => 6

/-- **Model E2.** -/
noncomputable abbrev cE2 : Contract worldK := mk LE Set.univ wE2

/-- **The mean condition of the pool is needed.** In model E2 public finance at a level below the private mean is not
superior to private provision (the utilitarian objects), and private provision is not superior to it (the cautious
chooser objects): both laws are justified, and the choosers split. -/
theorem e2_results : cE2.Justified .priv ∧ cE2.Justified .basic ∧ ¬ cE2.Superior .basic .priv ∧
    BadMinority cE2 := by
  have hu : ¬ cE2.Superior .basic .priv :=
    Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
      rw [mk_value, mk_value]
      norm_num [Fin.sum_univ_three, wE2])
  have hfl : ∀ s b, (6 : ℝ) ≤ cE2.welfare .basic s b := fun s b => by show (6 : ℝ) ≤ wE2 .basic s b; simp [wE2]
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, hu, mk_badMinority⟩
  · cases l' with
    | priv => exact Contract.superior_irrefl _
    | basic => exact hu
  · cases l' with
    | priv => exact Contract.not_superior_of_floor hfl ⟨0, 0, by show wE2 .priv 0 0 < 6; norm_num [wE2]⟩
    | basic => exact Contract.superior_irrefl _

/-! ### Model L1: loans

Every being studies at the cost `3`. In state `s` the being of index `s` earns `6` after study (chance `1/3`), the
others `15`. Without a loan nobody can study and every being earns `4`. A fixed loan repays `3`; the
income-contingent loan repays a quarter of income (fair: `1/4 · 12 = 3`). -/

/-- The laws of model L1. -/
inductive LL
  /-- No loans: nobody can finance study. -/
  | none
  /-- A fixed-repayment loan. -/
  | mort
  /-- An income-contingent loan. -/
  | icl

/-- Welfare in model L1. -/
noncomputable def wL1 : LL → Fin 3 → Fin 3 → ℝ
  | .none, _, _ => 4
  | .mort, s, b => if s = b then 3 else 12
  | .icl, s, b => if s = b then 9 / 2 else 45 / 4

/-- **Model L1.** -/
noncomputable abbrev cL1 : Contract worldK := mk LL Set.univ wL1

/-- **In model L1 the income-contingent loan is superior to the fixed loan** (every chooser weakly, by
`icl_ge_mortgage` with `p = 1`, `q = 2`, `yL = 6`, `yH = 15`, `K = 3`, `θ = 1/4`; the cautious `min (·, 9/2)`
strictly). -/
theorem l1_icl_superior : cL1.Superior .icl .mort := by
  refine ⟨fun φ hφ => Filter.Eventually.of_forall fun T => ?_, fun x => min x (9 / 2), chooser_min _,
    Filter.Eventually.of_forall fun T => ?_⟩
  · rw [mk_value, mk_value]
    have key := icl_ge_mortgage hφ (p := 1) (q := 2) (yL := 6) (yH := 15) (K := 3) (θ := 1 / 4) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at key
    simp [Fin.sum_univ_three, wL1]
    linarith
  · rw [mk_value, mk_value]
    norm_num [Fin.sum_univ_three, wL1, min_def]

/-- **Model L1's verdicts.** The income-contingent loan is the only justified law: it beats the fixed loan (above) and
no loans (Pareto: its worst outcome `9/2` exceeds `4`). The fixed loan does not beat no loans for every chooser: its
low outcome `3` is below `4`. G3 holds. -/
theorem l1_results : cL1.Justified .icl ∧ ¬ cL1.Justified .mort ∧ ¬ cL1.Justified .none ∧
    ¬ cL1.Superior .mort .none ∧ BadMinority cL1 := by
  have hle : ∀ s b, cL1.welfare .none s b ≤ cL1.welfare .icl s b := fun s b => by
    show wL1 .none s b ≤ wL1 .icl s b
    simp only [wL1]
    split_ifs <;> norm_num
  have hfl : ∀ s b, (4 : ℝ) ≤ cL1.welfare .none s b := fun s b => by show (4 : ℝ) ≤ wL1 .none s b; simp [wL1]
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, Contract.not_justified_of_superior (Set.mem_univ _) l1_icl_superior,
    Contract.not_justified_of_better (Set.mem_univ LL.icl) hle
      ⟨0, 0, by show wL1 .none 0 0 < wL1 .icl 0 0; norm_num [wL1]⟩,
    Contract.not_superior_of_floor hfl ⟨0, 0, by show wL1 .mort 0 0 < 4; norm_num [wL1]⟩, mk_badMinority⟩
  cases l' with
  | none => exact Contract.not_superior_of_le hle
  | mort => exact Contract.superior_asymm l1_icl_superior
  | icl => exact Contract.superior_irrefl _

/-! ### Model F1: free tuition

In state `s` the being of index `s` does not study and earns `4`; the others study (cost `3` each) and earn `12`.
Under income-contingent loans the graduates repay `3`; under free tuition the cost `6` is paid by a tax of `2` on every
being. -/

/-- The laws of model F1. -/
inductive LF
  /-- Income-contingent loans. -/
  | icl
  /-- Free tuition from general revenue. -/
  | free

/-- Welfare in model F1. -/
noncomputable def wF1 : LF → Fin 3 → Fin 3 → ℝ
  | .icl, s, b => if s = b then 4 else 9
  | .free, s, b => if s = b then 2 else 10

/-- **Model F1.** -/
noncomputable abbrev cF1 : Contract worldK := mk LF Set.univ wF1

/-- In model F1 the move from income-contingent loans to free tuition is regressive at `4`. -/
theorem f1_regressive : Regressive cF1 .free .icl 4 := by
  intro s b
  show Contract.Sorted 4 (wF1 .free s b) (wF1 .icl s b)
  unfold Contract.Sorted
  simp only [wF1]
  split_ifs <;> norm_num

/-- In model F1 free tuition gains nothing on net: it only moves the cost from graduates to all. -/
theorem f1_net (T : ℕ) : netGain cF1 .free .icl T ≤ 0 := by
  show ∑ s ∈ (Finset.univ : Finset (Fin 3)), ∑ b ∈ worldK.upto T, (1 : ℝ) * 1 * (wF1 .free s b - wF1 .icl s b) ≤ 0
  rw [upto_univ]
  simp [Fin.sum_univ_three, wF1]
  norm_num

/-- **Model F1's verdicts.** Free tuition is not justified (`freeTuition_not_justified`); income-contingent loans
are, and are superior to free tuition. G3 holds. -/
theorem f1_results : cF1.Justified .icl ∧ ¬ cF1.Justified .free ∧ cF1.Superior .icl .free ∧ BadMinority cF1 := by
  have hloss : ∃ s b, cF1.welfare .free s b < cF1.welfare .icl s b :=
    ⟨0, 0, by show wF1 .free 0 0 < wF1 .icl 0 0; norm_num [wF1]⟩
  have hsup : cF1.Superior .icl .free :=
    (Contract.superior_iff_of_regressive f1_regressive hloss).2 (Filter.Eventually.of_forall f1_net)
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩,
    freeTuition_not_justified (Set.mem_univ _) f1_regressive hloss (Filter.Eventually.of_forall f1_net), hsup,
    mk_badMinority⟩
  cases l' with
  | icl => exact Contract.superior_irrefl _
  | free => exact Contract.superior_asymm hsup

/-! ### Model A1: an AI in training

Being `0` (an individual) develops being `1` (an AI in a robot) and is its guardian while it cannot judge its own
good. In state `0` the developer is bad and, unchecked, keeps the AI dependent (welfare `1` against `6`); its gain from
doing so is a gain from harming another and is not counted. -/

/-- The laws of model A1. -/
inductive LA
  /-- Training left to the developer. -/
  | unchecked
  /-- A duty to train to capacity, checked by a court on evidence. -/
  | checked

/-- Welfare in model A1. -/
noncomputable def wA1 : LA → Fin 3 → Fin 3 → ℝ
  | .unchecked, s, b => if b = 1 then (if s = 0 then 1 else 6) else 5
  | .checked, _, b => if b = 1 then 6 else 5

/-- **Model A1.** -/
noncomputable abbrev cA1 : Contract worldK := mk LA Set.univ wA1

/-- In model A1 the check on the developer is a `Contract.GuardianCheck` (its premises hold, with an AI ward). -/
theorem a1_check : Contract.GuardianCheck cA1 0 1 .unchecked .checked := by
  refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
  · show wA1 .unchecked s 1 ≤ wA1 .checked s 1
    simp only [wA1, ite_true]
    split_ifs <;> norm_num
  · have h0 : s = 0 := hs
    subst h0
    show wA1 .unchecked 0 1 < wA1 .checked 0 1
    norm_num [wA1]
  · show wA1 .unchecked s c ≤ wA1 .checked s c
    simp [wA1, hc]

/-- **Model A1's verdicts.** The ward is an AI; unchecked training is not justified (`training_unchecked_not_justified`)
and the checked duty is. G3 holds. -/
theorem a1_results : worldK.kind 1 = .ai ∧ ¬ cA1.Justified .unchecked ∧ cA1.Justified .checked ∧
    BadMinority cA1 := by
  have hle : ∀ s b, cA1.welfare .unchecked s b ≤ cA1.welfare .checked s b := fun s b => by
    show wA1 .unchecked s b ≤ wA1 .checked s b
    simp only [wA1]
    split_ifs <;> norm_num
  refine ⟨rfl, training_unchecked_not_justified a1_check trivial (Set.mem_univ _),
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  cases l' with
  | unchecked => exact Contract.not_superior_of_le hle
  | checked => exact Contract.superior_irrefl _

/-! ### Model V1: vouchers, selection and provision

In state `s` the being of index `s` is the less able student (ability `2`; the others `8`); peer effects are linear
with `β = 1/2` (`peer_total`). Mixed in one school, the able achieve `11` and the less able `5`; sorted, `12` and `3`.
Under public provision the provider (being `2`) is bad in state `2` and quality falls by `3` for all. Vouchers with
open admission keep the mixed outcome. -/

/-- The laws of model V1. -/
inductive LV
  /-- Public provision. -/
  | prov
  /-- Vouchers; schools select by ability. -/
  | selective
  /-- Vouchers; schools admit by lottery. -/
  | openAd

/-- Welfare in model V1. -/
noncomputable def wV1 : LV → Fin 3 → Fin 3 → ℝ
  | .prov, s, b => if s = 2 then (if s = b then 2 else 8) else (if s = b then 5 else 11)
  | .selective, s, b => if s = b then 3 else 12
  | .openAd, s, b => if s = b then 5 else 11

/-- **Model V1.** -/
noncomputable abbrev cV1 : Contract worldK := mk LV Set.univ wV1

/-- In model V1 the move from open admission to selection is regressive at `5`. -/
theorem v1_regressive : Regressive cV1 .selective .openAd 5 := by
  intro s b
  show Contract.Sorted 5 (wV1 .selective s b) (wV1 .openAd s b)
  unfold Contract.Sorted
  simp only [wV1]
  split_ifs <;> norm_num

/-- In model V1 selection gains nothing on net (`peer_total`). -/
theorem v1_net (T : ℕ) : netGain cV1 .selective .openAd T ≤ 0 := by
  show ∑ s ∈ (Finset.univ : Finset (Fin 3)), ∑ b ∈ worldK.upto T,
    (1 : ℝ) * 1 * (wV1 .selective s b - wV1 .openAd s b) ≤ 0
  rw [upto_univ]
  simp [Fin.sum_univ_three, wV1]
  norm_num

/-- **Model V1's verdicts.** Vouchers with open admission are the only justified law: selection is rejected
(`selection_not_justified`), and public provision, whose capture costs something and gains nothing here, is Pareto-worse.
G3 holds. -/
theorem v1_results : cV1.Justified .openAd ∧ ¬ cV1.Justified .selective ∧ ¬ cV1.Justified .prov ∧
    BadMinority cV1 := by
  have hloss : ∃ s b, cV1.welfare .selective s b < cV1.welfare .openAd s b :=
    ⟨0, 0, by show wV1 .selective 0 0 < wV1 .openAd 0 0; norm_num [wV1]⟩
  have hsup : cV1.Superior .openAd .selective :=
    (Contract.superior_iff_of_regressive v1_regressive hloss).2 (Filter.Eventually.of_forall v1_net)
  have hle : ∀ s b, cV1.welfare .prov s b ≤ cV1.welfare .openAd s b := fun s b => by
    show wV1 .prov s b ≤ wV1 .openAd s b
    simp only [wV1]
    split_ifs <;> norm_num
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩,
    selection_not_justified (Set.mem_univ _) v1_regressive hloss (Filter.Eventually.of_forall v1_net),
    Contract.not_justified_of_better (Set.mem_univ LV.openAd) hle
      ⟨2, 0, by show wV1 .prov 2 0 < wV1 .openAd 2 0; norm_num [wV1]⟩, mk_badMinority⟩
  cases l' with
  | prov => exact Contract.not_superior_of_le hle
  | selective => exact Contract.superior_asymm hsup
  | openAd => exact Contract.superior_irrefl _

/-! ### Models V2 and V3: the capture test

A thin market (one school within reach): vouchers give every being `6`. A public school gives `8` when its provider
(being `2`) is good and less when it is bad (state `2`): `4` in model V2, `0` in model V3. -/

/-- The laws of models V2 and V3. -/
inductive LP
  /-- Vouchers in a thin market. -/
  | vouchers
  /-- Public provision. -/
  | prov

/-- Welfare in model V2. -/
noncomputable def wV2 : LP → Fin 3 → Fin 3 → ℝ
  | .vouchers, _, _ => 6
  | .prov, s, _ => if s = 2 then 4 else 8

/-- **Model V2.** -/
noncomputable abbrev cV2 : Contract worldK := mk LP Set.univ wV2

/-- In model V2 public provision is a regulation of the voucher market (the premise of `provision_capture_test`). -/
theorem v2_regulation :
    Contract.Regulation cV2 Finset.univ .vouchers .prov (fun _ => 0) 6 (fun s => if s = 2 then 4 else 8) :=
  ⟨fun s b _ => by show wV2 .vouchers s b = 0 + 6; norm_num [wV2],
   fun s b _ => by show wV2 .prov s b = 0 + (if s = 2 then 4 else 8); simp [wV2],
   fun s b hb => absurd (Finset.mem_univ b) hb⟩

/-- **Model V2's verdicts.** In a thin market both laws are justified: the utilitarian prefers provision, the cautious
`min (·, 6)` vouchers. G3 holds. -/
theorem v2_results : cV2.Justified .prov ∧ cV2.Justified .vouchers ∧ BadMinority cV2 := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  · cases l' with
    | vouchers =>
      exact Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
        rw [mk_value, mk_value]
        norm_num [Fin.sum_univ_three, wV2])
    | prov => exact Contract.superior_irrefl _
  · cases l' with
    | vouchers => exact Contract.superior_irrefl _
    | prov =>
      exact Contract.not_superior_of_lt (chooser_min 6) (Filter.Eventually.of_forall fun T => by
        rw [mk_value, mk_value]
        norm_num [Fin.sum_univ_three, wV2, min_def])

/-- **The capture test's premises hold in model V2, beside a justified provision** (consistency): the provider `2`
falls short of `S* = 8` by `Rgood = 0` when good and by `Rbad = 4` when bad; `provision_capture_test` then gives
`1 · 4 + 2 · 0 ≤ 3 · (8 - 6)`, which holds. -/
theorem v2_test_premises : cV2.Justified .prov ∧
    (∀ s, ¬ cV2.bad s 2 → (if s = 2 then (4 : ℝ) else 8) = 8 - 0) ∧
    (∀ s, cV2.bad s 2 → (if s = 2 then (4 : ℝ) else 8) = 8 - 4) :=
  ⟨v2_results.1, fun s hs => by
    have h : s ≠ 2 := fun h => hs h
    simp [h], fun s hs => by
    have h : s = 2 := hs
    simp [h]; norm_num⟩

/-- Welfare in model V3. -/
noncomputable def wV3 : LP → Fin 3 → Fin 3 → ℝ
  | .vouchers, _, _ => 6
  | .prov, s, _ => if s = 2 then 0 else 8

/-- **Model V3.** -/
noncomputable abbrev cV3 : Contract worldK := mk LP Set.univ wV3

/-- **Model V3's verdicts: the capture test bites.** Capture costs `8` in state `2`; the expected shortfall
`1 · 8 + 2 · 0` exceeds the voucher market's `3 · (8 - 6)`, so public provision is not justified
(`provision_capture_test`), and vouchers are. G3 holds. -/
theorem v3_results : ¬ cV3.Justified .prov ∧ cV3.Justified .vouchers ∧ BadMinority cV3 := by
  have hreg : Contract.Regulation cV3 Finset.univ .vouchers .prov (fun _ => 0) 6
      (fun s => if s = 2 then 0 else 8) :=
    ⟨fun s b _ => by show wV3 .vouchers s b = 0 + 6; norm_num [wV3],
     fun s b _ => by show wV3 .prov s b = 0 + (if s = 2 then 0 else 8); simp [wV3],
     fun s b hb => absurd (Finset.mem_univ b) hb⟩
  have hnot : ¬ cV3.Justified .prov := by
    intro hj
    have h := provision_capture_test hreg hj (Set.mem_univ _) Finset.univ_nonempty (r := 2) (Sstar := 8)
      (Rgood := 0) (Rbad := 8) (fun s hs => by
        have h : s ≠ 2 := fun h => hs h
        simp [h]) (fun s hs => by
        have h : s = 2 := hs
        simp [h])
    simp only [Finset.sum_filter, Fin.sum_univ_three] at h
    norm_num at h
  have hfl : ∀ s b, (6 : ℝ) ≤ cV3.welfare .vouchers s b := fun s b => by
    show (6 : ℝ) ≤ wV3 .vouchers s b; simp [wV3]
  refine ⟨hnot, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  cases l' with
  | vouchers => exact Contract.superior_irrefl _
  | prov => exact Contract.not_superior_of_floor hfl ⟨2, 0, by show wV3 .prov 2 0 < 6; norm_num [wV3]⟩

end Models

/-! ### Models S1 and S2: compulsory schooling and home instruction

Over `Worlds.Small.world`: the child `3` is the ward of the adult individual `0`, who is bad in the states `(0, j)`.
The second coordinate `j` says whether home instruction suits the child better (`j = 1`). Every being other than the
child gets `5` under every law. -/

namespace SchoolModels

open Classical

/-- The laws of models S1 and S2. -/
inductive LS
  /-- The parent decides alone (an absolute parental right). -/
  | free
  /-- A duty of basic education; home instruction allowed under examination. -/
  | exam
  /-- School attendance required; home instruction banned. -/
  | school

/-- The child's welfare in model S1: the examination catches every neglecting parent. -/
noncomputable def childS1 : LS → Worlds.Small.S → ℝ
  | .free, s => if s.1 = 0 then 1 else if s.2 = 1 then 9 else 7
  | .exam, s => if s.1 = 0 then 7 else if s.2 = 1 then 9 else 7
  | .school, _ => 7

/-- Welfare in model S1. -/
noncomputable def wS1 (l : LS) (s : Worlds.Small.S) (b : Worlds.Small.B) : ℝ := if b = 3 then childS1 l s else 5

/-- **Model S1.** -/
noncomputable abbrev cS1 : Contract Worlds.Small.world := Worlds.Small.mk LS Set.univ wS1 (fun _ _ _ => True)

/-- In model S1 the duty of basic education is a `Contract.GuardianCheck` of the parent `0` over the child `3`. -/
theorem s1_check : Contract.GuardianCheck cS1 0 3 .free .exam := by
  refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
  · show wS1 .free s 3 ≤ wS1 .exam s 3
    simp only [wS1, ite_true, childS1]
    split_ifs <;> norm_num
  · change Worlds.Small.bad s 0 at hs
    obtain ⟨i, j⟩ := s
    show wS1 .free (i, j) 3 < wS1 .exam (i, j) 3
    fin_cases i <;> fin_cases j <;> simp_all [Worlds.Small.bad, wS1, childS1]
  · show wS1 .free s c ≤ wS1 .exam s c
    simp [wS1, hc]

/-- **Model S1's verdicts.** Where the examination misses nothing, the duty of basic education with examined home
instruction is the only justified law: the parent's absolute right is rejected (`parentalAbsolute_not_justified`) and
so is the ban on home instruction (Pareto: it costs children who learn better at home and protects no one more). G3
holds. -/
theorem s1_results : cS1.Justified .exam ∧ ¬ cS1.Justified .free ∧ ¬ cS1.Justified .school ∧ BadMinority cS1 := by
  have hfree : ∀ s b, cS1.welfare .free s b ≤ cS1.welfare .exam s b := fun s b => by
    show wS1 .free s b ≤ wS1 .exam s b
    simp only [wS1, childS1]
    split_ifs <;> norm_num
  have hschool : ∀ s b, cS1.welfare .school s b ≤ cS1.welfare .exam s b := fun s b => by
    show wS1 .school s b ≤ wS1 .exam s b
    simp only [wS1, childS1]
    split_ifs <;> norm_num
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩,
    parentalAbsolute_not_justified s1_check (by decide) (Set.mem_univ _),
    Contract.not_justified_of_better (Set.mem_univ LS.exam) hschool
      ⟨((1 : Fin 3), (1 : Fin 2)), 3, by show wS1 .school _ 3 < wS1 .exam _ 3; norm_num [wS1, childS1]⟩,
    Worlds.Small.badMinority_mk⟩
  cases l' with
  | free => exact Contract.not_superior_of_le hfree
  | exam => exact Contract.superior_irrefl _
  | school => exact Contract.not_superior_of_le hschool

/-- The child's welfare in model S2: the examination misses a neglecting parent when `j = 0`; home instruction gives
`11` where it suits. -/
noncomputable def childS2 : LS → Worlds.Small.S → ℝ
  | .free, s => if s.1 = 0 then 1 else if s.2 = 1 then 11 else 7
  | .exam, s => if s.1 = 0 then (if s.2 = 1 then 7 else 1) else if s.2 = 1 then 11 else 7
  | .school, _ => 7

/-- Welfare in model S2. -/
noncomputable def wS2 (l : LS) (s : Worlds.Small.S) (b : Worlds.Small.B) : ℝ := if b = 3 then childS2 l s else 5

/-- **Model S2.** -/
noncomputable abbrev cS2 : Contract Worlds.Small.world := Worlds.Small.mk LS Set.univ wS2 (fun _ _ _ => True)

/-- **Model S2's verdicts: the veil splits on banning home instruction.** Where the examination misses some neglect,
both examined home instruction (the utilitarian's choice: the expected gain to children who learn better at home
exceeds the expected harm missed, `ban_iff`) and the ban (the cautious `min (·, 7)`'s choice) are justified; the
parent's absolute right is not. The cascade's freedom step decides between the two. G3 holds. -/
theorem s2_results : cS2.Justified .exam ∧ cS2.Justified .school ∧ ¬ cS2.Justified .free ∧
    BadMinority cS2 := by
  have hfree : ∀ s b, cS2.welfare .free s b ≤ cS2.welfare .exam s b := fun s b => by
    show wS2 .free s b ≤ wS2 .exam s b
    simp only [wS2, childS2]
    split_ifs <;> norm_num
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    Contract.not_justified_of_better (Set.mem_univ LS.exam) hfree
      ⟨((0 : Fin 3), (1 : Fin 2)), 3, by show wS2 .free _ 3 < wS2 .exam _ 3; norm_num [wS2, childS2]⟩,
    Worlds.Small.badMinority_mk⟩
  · cases l' with
    | free => exact Contract.not_superior_of_le hfree
    | exam => exact Contract.superior_irrefl _
    | school =>
      refine Worlds.Small.not_superior_mk ⟨id, chooser_id, ?_⟩
      unfold Worlds.Small.V
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wS2, childS2]
      norm_num
  · cases l' with
    | free =>
      refine Worlds.Small.not_superior_mk ⟨fun x => min x 7, chooser_min 7, ?_⟩
      unfold Worlds.Small.V
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wS2, childS2, min_def]
      norm_num
    | exam =>
      refine Worlds.Small.not_superior_mk ⟨fun x => min x 7, chooser_min 7, ?_⟩
      unfold Worlds.Small.V
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wS2, childS2, min_def]
      norm_num
    | school => exact Contract.superior_irrefl _

end SchoolModels

end Lex.Education
