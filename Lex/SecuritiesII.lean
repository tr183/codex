/-
Lex.SecuritiesII: private enforcement of securities law, offerings and exemptions, auditors, funds and pension plans,
derivatives and market infrastructure. `Burns` is in the core (`Contract.Burns`), and
`Alloc`, `gated`, `netGain_nonpos`, `Waste` and `Choice` are cited by their core names (`Contract.*`).
Articles 006.65, 006.66, 006.67, 006.68 and 006.69.

Imports `Lex.Securities` (its `Alloc`, `gated`, `netGain_nonpos` are the core's; through it come
`Lex.Insolvency`'s model builders, `Lex.Finance`, `Lex.MarketFailures`, `Lex.Sanctions`),
`Lex.Obligations` (fiduciary duty), `Lex.Bottlenecks` (no single operator)
and `Lex.Litigation` (the private and social value of suits).
Lex.Securities' results (mandatory disclosure, insider trading, takeovers) are used, not re-derived.

Premises: the veil (`Contract.Justified`, the one normative axiom); G and G3 (every model has three actors and one bad
actor per state); I (I1, I2); the core's one transfers premise (`Contract.Transfers`), read as prices, fees, damages
and side payments moving value among issuers, investors, managers, auditors, plan members and traders. Every result
holds for every chooser (every increasing concave `φ`: Rawls and Harsanyi at once) unless it says otherwise.

**Tool** (section 1; in the core, `Contract.Burns`, beside `Waste`). `Burns`: a law under which a group has its total under
another law less a cost that is never negative and positive somewhere. It is `Waste` (`Burns.waste`), rejected by every
chooser given transfers (`Burns.not_justified`), by the utilitarian without them (`Burns.not_superior`).

**Derived.**
* (006.65) **Private enforcement.** Inflation is a transfer from buyers to sellers; it nets to the issuer's own gain
  `δ N` on what it sold (`inflation_sum`, `secondary_zero_sum`, `issuer_gain_eq`). Fraud on the market: the buyer's
  loss does not depend on reading (`loss_indep_of_reading`); loss causation (`price_drop_decomp`). Circularity (Coffee
  2006): a class action against the issuer sums to minus its cost (`classNet_sum`); a diversified investor pays itself
  and loses the cost (`classNet_diversified`, `classNet_diversified_neg`). Issuer-paid damages deter a manager only
  through its stake `α` (`issuer_deters_iff`): `1/α` times the individual sanction (`individual_deters_iff`,
  `issuer_damages_eq`, `issuer_damages_gt`); I1 (`selfish_misstates`, `liable_refrains`). Veil: the circular class
  action is rejected (`circular_not_justified`, through `Burns`). Private suits follow private gain
  (`private_exceeds_social`, Litigation's `private_sub_social`).
* (006.66) **Offerings.** Registration pays above `c/ι` (`register_iff`); caps bound crowdfunding losses
  (`cap_bounds_loss`, `cap_share_bounds_loss`); an issuer's choice of regime errs exactly by third-party costs
  (`issuer_choice_errs_iff`, `issuer_choice_right`). Veil: the wealth proxy is rejected where a capacity test is
  feasible (`proxy_not_justified`, through `Alloc`).
* (006.67) **Auditors.** An independent check lowers the slip to `p e` (`slip_independent`, `slip_independent_lt`);
  common control raises it to `p` (`slip_common_mono`, `slip_captured`). Acquiescence pays iff fees exceed expected
  liability (`acquiesce_pays_iff`); liability `(A + N)/q` deters (`gatekeeper_deters`); other services raise the bar by
  `N/q` (`nonaudit_raises_bar`). Rotation: the error `a/t + b t` is least at `b s² = a` (`rotation_gap`,
  `rotation_optimal`) and strictly higher at every other term (`rotation_strict`). Veil: the captured auditor is
  rejected (`captured_audit_not_justified`, through `Alloc`).
* (006.68) **Funds and pensions.** Fees compound (`fee_compounds`); shrouding is a zero-sum transfer from the naive
  (`shrouded_naive_pays`, `shrouded_soph_gains`, `shrouded_zero_sum`) rejected where the naive are no better off
  (`shrouded_not_justified`, core's regressive comparison). Diversification and sure pensions (`sure_ge_risky`, every
  chooser); prudence by portfolio (`hedge_sure`, `hedge_spread`). Conflicted transactions: independent approval beats
  a ban iff `(1 − π) e₂ d < π (1 − e₁) g` (`approval_beats_ban_iff`); self-approval is never better
  (`self_approval_worse`). Insured plans are puts (`insured_plan_risk_iff`, `funded_plan_deters`: Finance's algebra).
* (006.69) **Derivatives.** One counterparty nets at least as well as bilateral or per-class clearing
  (`ccp_le_bilateral`, `ccp_le_classes`); a single-class counterparty can raise exposure (`class_ccp_can_raise`).
  Veil: voluntary clearing (`voluntary_clearing_not_justified`) and a blanket mandate
  (`blanket_mandate_not_justified`) are rejected in favour of clearing by value. Margin (`margin_deters_iff`); several
  clearing houses under T⁺ (`split_clearing`). Budish–Cramton–Shim: the spread breaks even (`bcs_breakeven`), is
  positive in continuous trading (`bcs_spread_pos`), zero in a batch auction (`batch_spread_zero`); free entry spends
  the prize (`race_dissipates`); continuous trading that burns the race is rejected (`race_not_justified`).

**Premises introduced**, each consistent with every axiom and G3 in a model of section 7, and needed where shown:
* `Burns`: consistent (`Models.burns_consistent`); the positive cost is needed (`Models.burns_cost_needed`: with no
  cost the law is justified); transfers are needed (`Insolvency.Models.transfers_needed`).
* The premises of `proxy_not_justified`, `captured_audit_not_justified` and `voluntary_clearing_not_justified`:
  consistent (`Models.proxy_consistent`, `Models.audit_consistent`, `Models.clearing_consistent`); the error clause of
  `Alloc` is needed (`Securities.Models.alloc_needed`).
* The regressive clause of `shrouded_not_justified`: consistent (`Models.shrouded_consistent`); needed
  (`Models.shrouded_needed`: where the naive are richer, shrouding is justified).

**Not derivable, and the rank suggested** (all below the veil; no rule above the veil is added).
1. Shrouded fees where the naive are the richer: the veil keeps shrouding (`Models.shrouded_needed`). DEFAULT: one
   all-in number (Lex.Simplicity; restricting manipulation by others is protection, the paternalism rule).
2. Without transfers, every `Alloc` and `Burns` result holds for the utilitarian only. DEFAULT: the efficient rules.
3. Numbers: the registration threshold, the capacity test, crowdfunding caps, the audit term, clearing classes, margin
   levels, the batch interval. DEFAULTs for the legislature (cascade step 6) within the derived bounds.
4. Several clearing houses rest on T⁺ per share, adopted only for force and computation; for clearing it is a
   DEFAULT (interoperable houses where links keep netting).
5. Between defined-benefit and defined-contribution plans the veil does not choose once both are funded and priced:
   freedom (cascade step 2) leaves the choice to the parties.

**Choices made**: no issuer-paid damages for misstatements
in trading markets (circular), individual liability and gatekeeper liability with public enforcement instead, issuer
restitution only of its own gain in its offerings; exemptions by a capacity test, not wealth; independent auditors,
no other services to audit clients, a fixed term, public oversight; one all-in fee; independent approval of conflicted
transactions; clearing by class where it adds value, netting kept across classes; margin for non-banks; frequent batch
auctions as the default market design.
-/

import Lex.Securities
import Lex.Obligations
import Lex.Bottlenecks
import Lex.Litigation

open Finset Filter

namespace Lex.SecuritiesII

open Contract (Alloc gated Burns)

/-! ## 1. Tools: a law that burns a cost

Several results below compare two laws that move the same value among the same beings, one of which also spends a
cost that buys nothing: the litigation cost of damages an issuer pays to its own diversified holders, the cost of a
race for speed among traders. `Burns` is that shape; it is the core's `Waste` with the cost written out, so every
chooser rejects the law that burns, given transfers (`Burns.not_justified`), and the utilitarian without them
(`Burns.not_superior`). Written here, it moved to the core (`Contract.Burns`, with `.waste`,
`.not_justified`, `.not_superior`). -/

/-! ## 2. (006.65) Private enforcement: circularity, fraud on the market, loss causation, who pays

A misstatement inflates the price of an issuer's shares by `δ` per share. Buyers during the inflation pay `δ` too
much; sellers receive it. In a secondary market the shares change hands but are not created, so the buyers' losses
are the sellers' gains (`inflation_sum` with no issuance): the inflation is a transfer among traders, and the issuer
gains only on the shares it sells itself (`issuer_gain_eq`). The buyer's loss does not depend on whether it read the
statement, because it paid the market price (`loss_indep_of_reading`: fraud on the market, Basic v. Levinson), and
only the part of a later fall that removes the inflation was caused by the misstatement (`price_drop_decomp`: loss
causation, Dura).

Who pays. Under a class action against the issuer, damages `D` go to the class and are paid, with the litigation cost
`L`, by the issuer's holders. A diversified investor holds about the same share of the issuer as of the class, so it
pays itself and loses the litigation cost (`classNet_diversified`, Coffee 2006); across all investors the transfer
sums to `−L` (`classNet_sum`). Issuer-paid damages deter a manager only through its stake `α` in the issuer
(`issuer_deters_iff`: damages `g/(qα)` are needed, `1/α` times the individual sanction `g/q` of
`individual_deters_iff`). So the sanction falls on the beings who misstate (disgorgement and the least deterring
fine, `Obligations.least_fine_iff`) and on gatekeepers (section 4), with public enforcement; the issuer restores only
what it took in its own offerings. Where the damages move value only among the same holders, the class action burns
its cost (`Burns`) and is rejected (`circular_not_justified`, every chooser given transfers). Private suits are
brought when the plaintiff gains, not when society does (`Litigation.private_sub_social`). -/

section PrivateEnforcement

variable {ι : Type*}

/-- The inflation paid, net, by trader `i` who bought `n i` shares net during the inflation (negative if it sold). -/
def inflationPaid (δ : ℝ) (n : ι → ℝ) (i : ι) : ℝ := δ * n i

/-- **The inflation is a transfer to whoever sold** (Easterbrook and Fischel). If the traders' net purchases sum to
the issuer's net issuance `N`, the net inflation they pay sums to `δ N`: the issuer's gain. With no issuance (a
secondary market) the buyers' losses are exactly the sellers' gains. -/
theorem inflation_sum (S : Finset ι) {δ N : ℝ} {n : ι → ℝ} (hN : ∑ i ∈ S, n i = N) :
    ∑ i ∈ S, inflationPaid δ n i = δ * N := by
  unfold inflationPaid
  rw [← Finset.mul_sum, hN]

/-- **In a secondary market the misstatement moves money only among traders.** -/
theorem secondary_zero_sum (S : Finset ι) {δ : ℝ} {n : ι → ℝ} (hN : ∑ i ∈ S, n i = 0) :
    ∑ i ∈ S, inflationPaid δ n i = 0 := by
  rw [inflation_sum S hN, mul_zero]

/-- **The issuer gains only on what it sells.** An issuer that sells `N` new shares at a price inflated by `δ` gains
`δ N` from the buyers; restitution of `δ N` to them undoes exactly that transfer. -/
theorem issuer_gain_eq (S : Finset ι) {δ N : ℝ} {n : ι → ℝ} (hN : ∑ i ∈ S, n i = N) :
    ∑ i ∈ S, inflationPaid δ n i - δ * N = 0 := by
  rw [inflation_sum S hN, sub_self]

/-- **Fraud on the market: reliance does not change the loss.** A buyer who pays the market price `V + δ` for shares
worth `V` loses `δ` a share whether or not it read the statement (`read` plays no part): it relied on the price. -/
theorem loss_indep_of_reading (V δ n : ℝ) (read : Bool) :
    (fun _ : Bool => ((V + δ) - V) * n) read = δ * n := by
  simp only
  ring

/-- **Loss causation.** A buyer at value `V₀` with inflation `δ₀` who sells at value `V₁` with inflation `δ₁` loses
`(V₀ − V₁) + (δ₀ − δ₁)` a share: only the second part, the inflation that left the price, was caused by the
misstatement; the first is the market's. -/
theorem price_drop_decomp (V₀ V₁ δ₀ δ₁ : ℝ) : (V₀ + δ₀) - (V₁ + δ₁) = (V₀ - V₁) + (δ₀ - δ₁) := by ring

/-- What investor `i` gains, net, from a class action: it receives its share `b i` of the damages `D` as a member of
the class and pays its share `h i` of the damages and of the litigation cost `L` as a holder of the issuer. -/
def classNet (h b : ι → ℝ) (D L : ℝ) (i : ι) : ℝ := b i * D - h i * (D + L)

/-- **Circularity (Coffee 2006): the class action, summed over investors, is a loss of its cost.** If the holders'
shares and the class shares each sum to one, the investors together lose exactly the litigation cost `L`. -/
theorem classNet_sum (S : Finset ι) {h b : ι → ℝ} {D L : ℝ} (hh : ∑ i ∈ S, h i = 1) (hb : ∑ i ∈ S, b i = 1) :
    ∑ i ∈ S, classNet h b D L i = -L := by
  unfold classNet
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hh, hb]
  ring

/-- **A diversified investor pays itself and loses the cost.** An investor whose share of the class equals its share
of the issuer gets back what it pays in damages and loses its share of the litigation cost. -/
theorem classNet_diversified {h b : ι → ℝ} {D L : ℝ} {i : ι} (hbi : b i = h i) :
    classNet h b D L i = -(h i * L) := by
  unfold classNet
  rw [hbi]
  ring

/-- **Strictly**, whenever the investor holds a positive share and the suit costs something. -/
theorem classNet_diversified_neg {h b : ι → ℝ} {D L : ℝ} {i : ι} (hbi : b i = h i) (hpos : 0 < h i) (hL : 0 < L) :
    classNet h b D L i < 0 := by
  rw [classNet_diversified hbi]
  have := mul_pos hpos hL
  linarith

/-- **Issuer-paid damages deter only through the manager's stake.** A manager who gains `g` from a misstatement,
found out with chance `q`, and holds the share `α` of an issuer that pays damages `D`, bears `q α D`: it is deterred
exactly when `D ≥ g/(qα)`. -/
theorem issuer_deters_iff {g q α D : ℝ} (hq : 0 < q) (hα : 0 < α) : g ≤ q * (α * D) ↔ g / (q * α) ≤ D := by
  rw [div_le_iff₀ (mul_pos hq hα)]
  constructor <;> intro h <;> linarith

/-- **An individual sanction deters at `g/q`** (Sanctions' and Obligations' odds rule): a manager liable itself for `F`
is deterred exactly when `F ≥ g/q`. -/
theorem individual_deters_iff {g q F : ℝ} (hq : 0 < q) : g ≤ q * F ↔ g / q ≤ F := by
  rw [div_le_iff₀ hq]
  constructor <;> intro h <;> linarith

/-- **Issuer damages must be `1/α` times the individual sanction.** The damages that deter through a stake `α` are the
individual sanction that deters, divided by `α`; for `α < 1` strictly more, and without bound as `α → 0`. -/
theorem issuer_damages_eq (g q α : ℝ) : g / (q * α) = (g / q) / α := by
  rw [div_div]

/-- **Strictly more where the manager holds less than the whole issuer** (and the sanction needed is positive). -/
theorem issuer_damages_gt {g q α : ℝ} (hq : 0 < q) (hg : 0 < g) (hα : 0 < α) (hα1 : α < 1) :
    g / q < g / (q * α) := by
  rw [issuer_damages_eq]
  exact lt_div_iff₀ hα |>.2 (by nlinarith [div_pos hg hq])

/-- **(Veil) The circular class action is rejected (every chooser, given transfers).** Let `lX` enforce a disclosure
duty by damages the issuer pays to its own holders, and `lE` by individual sanctions, gatekeeper liability and public
enforcement at the same deterrence; if the investors' total under `lX` is their total under `lE` less the litigation
cost (premise `Burns`: the damages only move value among them, `classNet_sum`), and the cost is positive somewhere,
`lX` is not justified where `lE` is feasible. -/
theorem circular_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law}
    {L : C.State → ℝ} (h : Burns C G lX lE L) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX :=
  h.not_justified hT hf

/-- **Private suits follow private gain** (`Litigation.private_sub_social`, Shavell 1982, 1997): the plaintiff's gain
exceeds the suit's social value by the defendant's and the court's costs less the deterrence created. So the number of
private securities suits is no measure of their worth; where the deterrence comes from individual and public
sanctions, a private suit that only shifts money has negative social value. -/
theorem private_exceeds_social (J Δ cp cd cs : ℝ) :
    Litigation.privateGain J cp - Litigation.socialValue Δ cp cd cs = J + cd + cs - Δ :=
  Litigation.private_sub_social J Δ cp cd cs

/-- **(I1) A manager misstates when it pays.** If misstating (`a`) pays the manager `g > 0` more than telling the
truth (`a'`) after the sanctions it bears itself, a self-interested manager does not tell the truth. -/
theorem selfish_misstates {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action}
    {p g : ℝ} (h : Contract.Choice C l s b a a' p g) (hb : W.actor b) (hs : C.selfish s b) (hg : 0 < g) :
    C.act l s b ≠ a' :=
  h.takes hb hs hg

/-- **(I1) A manager liable itself refrains.** If the sanctions it bears make misstating cost it something (`g < 0`),
a self-interested manager does not misstate: this is what individual liability buys and issuer liability, through a
small stake, does not (`issuer_damages_gt`). -/
theorem liable_refrains {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action}
    {p g : ℝ} (h : Contract.Choice C l s b a a' p g) (hb : W.actor b) (hs : C.selfish s b) (hg : g < 0) :
    C.act l s b ≠ a :=
  h.declines hb hs hg

end PrivateEnforcement


/-! ## 3. (006.66) Offerings and exemptions

Disclosure at issue is the unravelling result of `Lex.Securities` applied before trading. What is left is who must
register and who may buy without it.

* **Size.** Registration costs a fixed `c` and is worth `ι` a unit of the issue: it pays exactly for issues of at
  least `c/ι` (`register_iff`), so small issues are exempt by a threshold, and above it the full set applies.
* **Who may buy an unregistered issue.** An investor gains from access when it can judge the issue itself (its value
  from access `v ≥ 0`) and loses when it cannot (`v ≤ 0`). A wealth proxy (accredited investors) lets in some who
  cannot judge and keeps out some who can; a test of the capacity to judge (Choi 2000) corrects both errors. Through
  `Alloc` the proxy is rejected where the test is feasible (`proxy_not_justified`, every chooser given transfers). The
  test is of capacity, never of kind (Const. Art. 13), so an AI or merged investor passes by the same test.
* **Crowdfunding.** A cap `κ` on what one investor may put into one small issue bounds its loss at `κ`
  (`cap_bounds_loss`); a cap at the share `θ` of wealth bounds the loss at `θ w`.
* **Choice of regime** (Romano 1998). Where investors price the regime, an issuer's choice maximizes their value, and
  it is the social choice unless the regimes differ in what they cost third parties (`issuer_choice_errs_iff`). So
  issuers may choose among regimes above a floor that removes the third-party costs (the standard set, and the
  rules on run-prone claims of `Lex.Securities`).
* **Tokens.** An offering is judged by what it is (a claim on others' effort or on a pool), never by its form: the
  results above name no form, and form rules are evaded (`Securities.selfish_relabels`). -/

section Offerings

/-- **Register exactly the issues large enough.** With a fixed cost `c` and a value `ι > 0` per unit of the issue,
registration pays for an issue of size `S` exactly when `S ≥ c/ι`. -/
theorem register_iff {ι c S : ℝ} (hι : 0 < ι) : c ≤ ι * S ↔ c / ι ≤ S := by
  rw [div_le_iff₀ hι, mul_comm]

/-- **A cap bounds the loss.** An investor who puts `min x κ` into an issue and can lose at most what it put in loses
at most `κ`. -/
theorem cap_bounds_loss {x κ loss : ℝ} (hloss : loss ≤ min x κ) : loss ≤ κ :=
  hloss.trans (min_le_right x κ)

/-- **A cap at a share of wealth bounds the loss at that share.** -/
theorem cap_share_bounds_loss {x θ w loss : ℝ} (hloss : loss ≤ min x (θ * w)) : loss ≤ θ * w :=
  cap_bounds_loss hloss

/-- **An issuer's choice of regime errs exactly by the third-party cost.** If investors price the regime, an issuer
prefers regime 1 when its value to investors `V₁` is at least `V₂`; the choice is wrong (regime 2 is better counting
third-party costs `e₁`, `e₂`) exactly when `e₁ − e₂ > V₁ − V₂`. -/
theorem issuer_choice_errs_iff {V₁ V₂ e₁ e₂ : ℝ} : V₁ - e₁ < V₂ - e₂ ↔ V₁ - V₂ < e₁ - e₂ := by
  constructor <;> intro h <;> linarith

/-- **Without third-party costs the issuer chooses right.** If the regimes cost third parties the same, the issuer's
choice is the social choice. -/
theorem issuer_choice_right {V₁ V₂ e : ℝ} (h : V₂ ≤ V₁) : V₂ - e ≤ V₁ - e := by linarith

variable {W : World} {C : Contract W} {G : Finset W.Being} {lP lT : C.Law} {ι : Type*} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ}

/-- **(Veil) The wealth proxy is rejected where a capacity test is feasible (every chooser, given transfers).** Items
are investors; access adds `v s i`. Under the proxy (`lP`) the wealthy (`Rich`) have access; under the test (`lT`)
those who can judge (`Able`), whose access never loses (`v ≥ 0`), while others' access never gains (`v ≤ 0`). If the
proxy errs somewhere (it admits one who cannot judge and loses, or excludes one who can and would gain), it is not
justified. -/
theorem proxy_not_justified {Rich Able : ι → Prop}
    (hP : Alloc C G lP I base v fun _ i => Rich i) (hTt : Alloc C G lT I base v fun _ i => Able i)
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lT s b)
    (hable : ∀ s, ∀ i ∈ I, Able i → 0 ≤ v s i) (hunable : ∀ s, ∀ i ∈ I, ¬ Able i → v s i ≤ 0)
    (herr : ∃ s, ∃ i ∈ I, (Rich i ∧ ¬ Able i ∧ v s i < 0) ∨ (Able i ∧ ¬ Rich i ∧ 0 < v s i))
    (hT : Contract.Transfers C G) (hf : lT ∈ C.feasible) : ¬ C.Justified lP :=
  Alloc.not_justified_of hP hTt hout (fun s i hi _ hA => hunable s i hi hA) (fun s i hi hA _ => hable s i hi hA)
    herr hT hf

end Offerings

/-! ## 4. (006.67) Gatekeepers: auditors

An auditor is a second check on disclosure (Kraakman 1986; Coffee 2006). A misstatement reaches investors only if the
issuer makes it (chance `p`) and the auditor misses it (chance `e`): `p e` (`slip_independent`), less than `p` when the
auditor catches anything. The check is worth this only if the auditor's miss is independent of the issuer's intent:
under common control (an auditor paid by and dependent on those it audits, V102) it misses with a share `ρ` of the
misstatements for sure, and the slip `p (ρ + (1 − ρ) e)` rises with `ρ` to `p` (`slip_common_mono`, `slip_captured`).
The same holds for those who oversee auditors: oversight by the profession itself is common control.

An auditor acquiesces when its fees `A` (audit) and `N` (other services from the same client) exceed its expected
liability `q L` (`acquiesce_pays_iff`); the liability that deters is `(A + N)/q` (`gatekeeper_deters`), so other
services for an audit client raise the liability needed by `N/q` (`nonaudit_raises_bar`). Rotation: the error of an
auditor in its `t`-th year is `a/t` (it learns) plus `b t` (it grows close to the client); the error is least at the
term `s` with `b s² = a` (`rotation_optimal`) and strictly higher at any other term (`rotation_strict`), so a fixed
term beats both yearly change and tenure without limit. -/

section Auditors

/-- **An independent check lowers the slip.** If the issuer misstates with chance `p ≥ 0` and the auditor misses with
chance `e ≤ 1` independently, a misstatement slips through with chance `p e ≤ p`. -/
theorem slip_independent {p e : ℝ} (hp : 0 ≤ p) (he : e ≤ 1) : p * e ≤ p := by nlinarith

/-- **Strictly**, where the issuer may misstate and the auditor catches anything. -/
theorem slip_independent_lt {p e : ℝ} (hp : 0 < p) (he : e < 1) : p * e < p := by nlinarith

/-- The chance a misstatement slips past an auditor under common control in the share `ρ` of cases. -/
def slip (p ρ e : ℝ) : ℝ := p * (ρ + (1 - ρ) * e)

/-- **Common control raises the slip.** For `p ≥ 0` and `e ≤ 1`, the slip rises with the share `ρ` of cases in which
the auditor is under the issuer's control. -/
theorem slip_common_mono {p e ρ ρ' : ℝ} (hp : 0 ≤ p) (he : e ≤ 1) (hρ : ρ ≤ ρ') : slip p ρ e ≤ slip p ρ' e := by
  unfold slip
  have : (ρ + (1 - ρ) * e) ≤ (ρ' + (1 - ρ') * e) := by nlinarith
  exact mul_le_mul_of_nonneg_left this hp

/-- **A captured auditor checks nothing**: with `ρ = 1` the slip is the issuer's own chance of misstating. -/
theorem slip_captured (p e : ℝ) : slip p 1 e = p := by
  unfold slip
  ring

/-- **Acquiescing pays exactly when the fees exceed the expected liability.** -/
theorem acquiesce_pays_iff {A N q L : ℝ} : 0 < A + N - q * L ↔ q * L < A + N := sub_pos

/-- **Liability at the odds deters the gatekeeper**: with detection chance `q > 0` and liability at least `(A + N)/q`,
acquiescing does not pay. -/
theorem gatekeeper_deters {A N q L : ℝ} (hq : 0 < q) (hL : (A + N) / q ≤ L) : A + N - q * L ≤ 0 := by
  rw [div_le_iff₀ hq] at hL
  linarith [mul_comm L q]

/-- **Other services for an audit client raise the liability needed by `N/q`.** -/
theorem nonaudit_raises_bar (A N q : ℝ) : (A + N) / q = A / q + N / q := add_div A N q

/-- The error of an auditor at tenure `t`: learning lowers it (`a/t`), closeness to the client raises it (`b t`). -/
noncomputable def tenureError (a b t : ℝ) : ℝ := a / t + b * t

/-- **Rotation: the best term.** For `a, b > 0`, the term `s > 0` with `b s² = a` has the least error among all terms
`t > 0`: the error exceeds it by `b (t − s)²/t`. -/
theorem rotation_gap {a b s t : ℝ} (ht : 0 < t) (hsa : b * s ^ 2 = a) :
    tenureError a b t - tenureError a b s = b * (t - s) ^ 2 / t := by
  unfold tenureError
  rw [← hsa]
  field_simp
  ring

/-- **The best term is best.** -/
theorem rotation_optimal {a b s t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) (hsa : b * s ^ 2 = a) :
    tenureError a b s ≤ tenureError a b t := by
  have h := rotation_gap ht hsa
  have : 0 ≤ b * (t - s) ^ 2 / t := div_nonneg (mul_nonneg hb (sq_nonneg _)) ht.le
  linarith

/-- **Every other term is strictly worse**: both yearly rotation and tenure without limit, where `b > 0`. -/
theorem rotation_strict {a b s t : ℝ} (hb : 0 < b) (ht : 0 < t) (hsa : b * s ^ 2 = a) (hts : t ≠ s) :
    tenureError a b s < tenureError a b t := by
  have h := rotation_gap ht hsa
  have : 0 < b * (t - s) ^ 2 / t := div_pos (mul_pos hb (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hts))))) ht
  linarith

variable {W : World} {C : Contract W} {G : Finset W.Being} {lK lI : C.Law} {ι : Type*} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ}

/-- **(Veil) An auditor under the issuer's control is rejected where an independent one is feasible (every chooser,
given transfers).** Items are possible misstatements, each of no positive value to the group (`v ≤ 0`: it misdirects
capital). Under the captured auditor (`lK`) every misstatement made (`Made`) reaches investors; under the independent
one (`lI`) only those it misses (`Made ∧ Missed`). If the independent auditor catches some misstatement of negative
value somewhere, the captured auditor is not justified. -/
theorem captured_audit_not_justified {Made Missed : C.State → ι → Prop}
    (hK : Alloc C G lK I base v fun s i => Made s i) (hI : Alloc C G lI I base v fun s i => Made s i ∧ Missed s i)
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lI s b) (hv : ∀ s, ∀ i ∈ I, v s i ≤ 0)
    (hcatch : ∃ s, ∃ i ∈ I, Made s i ∧ ¬ Missed s i ∧ v s i < 0)
    (hT : Contract.Transfers C G) (hf : lI ∈ C.feasible) : ¬ C.Justified lK := by
  refine Alloc.not_justified_of hK hI hout (fun s i hi _ _ => hv s i hi) (fun s i _ h hn => absurd h.1 hn) ?_ hT hf
  obtain ⟨s, i, hi, hm, hn, hlt⟩ := hcatch
  exact ⟨s, i, hi, Or.inl ⟨hm, fun h => hn h.2, hlt⟩⟩

end Auditors


/-! ## 5. (006.68) Asset managers, funds and pension plans

A fund manager or plan trustee invests for others: an agent (Bhattacharya and Pfleiderer 1985) and a trustee
(Langbein 1995), so the fiduciary duties of `Lex.Obligations` and `Lex.Succession` apply unchanged
(`Obligations.fiduciary_deterred_iff`, `Obligations.least_fine_iff`). What this section adds:

* **Fees.** A fee `f` a year compounds: over `T ≥ 1` years a higher fee leaves strictly less (`fee_compounds`). A fee
  split into a headline and an add-on that only naive investors pay (shrouding; Gabaix and Laibson 2006) is, under
  competition, a transfer from the naive to the sophisticated: the naive pay `(1 − θ) a` above cost, the
  sophisticated `θ a` below it, and the transfer nets to zero (`shrouded_naive_pays`, `shrouded_soph_gains`,
  `shrouded_zero_sum`). One all-in number removes it. Where the naive are no better off than the sophisticated, the
  shrouded law is regressive and rejected by every chooser (`shrouded_not_justified`); model SH0 shows the clause is
  needed.
* **The prudent investor.** Every chooser prefers the mean of two payoffs for sure to either at even chance
  (`sure_ge_risky`), so diversification is the duty; and prudence is judged for the portfolio, not the item: an asset
  as risky as another alone can make the portfolio sure (`hedge_sure`, `hedge_spread`).
* **Conflicts.** A transaction between the plan and its trustee is good with chance `π` (value `g`) and bad otherwise
  (loss `d`). Approval by an independent fiduciary that errs with chances `e₁`, `e₂` beats a ban exactly when
  `(1 − π) e₂ d < π (1 − e₁) g` (`approval_beats_ban_iff`); approval by the conflicted trustee (`e₂ = 1`) is never
  better than independent approval (`self_approval_worse`).
* **Defined benefit and defined contribution.** A sure pension at the mean of a risky one is preferred by every
  chooser (`sure_ge_risky` again), so pooling investment risk is worth something; but a promise insured by a third
  party is a put, and a sponsor whose stake in the plan is below `k*` gains from excess risk, exactly as an insured
  bank (`insured_plan_risk_iff`, Finance's `riskGain_pos_iff` read for plans: the funding surplus is the sponsor's
  stake). So defined-benefit plans are funded and their insurance priced on funding and risk; defined-contribution
  plans enrol by an opt-out default (`SocialInsurance.optOut_ge_mandate`, Madrian and Shea). -/

section Funds

/-- **Fees compound.** With fees `f₂ < f₁ < 1` a year, what is left of a sum after `T ≥ 1` years is strictly less
under the higher fee. -/
theorem fee_compounds {f₁ f₂ : ℝ} {T : ℕ} (h12 : f₂ < f₁) (h1 : f₁ < 1) (hT : T ≠ 0) :
    (1 - f₁) ^ T < (1 - f₂) ^ T :=
  pow_lt_pow_left₀ (by linarith) (by linarith) hT

/-- **Shrouding: the naive pay above cost.** Under competition the headline price is `c − θ a` (the add-on `a`, paid
by the share `θ` of naive investors, subsidizes it); the naive pay `(1 − θ) a` above cost. -/
theorem shrouded_naive_pays (c θ a : ℝ) : (c - θ * a) + a - c = (1 - θ) * a := by ring

/-- **The sophisticated pay `θ a` below cost.** -/
theorem shrouded_soph_gains (c θ a : ℝ) : c - (c - θ * a) = θ * a := by ring

/-- **Shrouding is a transfer that nets to zero**: the naive share's excess equals the sophisticated share's discount,
and the provider breaks even. -/
theorem shrouded_zero_sum (c θ a : ℝ) :
    θ * ((c - θ * a) + a - c) - (1 - θ) * (c - (c - θ * a)) = 0 ∧ (c - θ * a) + θ * a = c := by
  constructor <;> ring

variable {W : World} {C : Contract W}

/-- **(Veil) Shrouded fees are rejected where the naive are no better off (every chooser).** If moving from the
all-in price `lA` to shrouding `lS` takes only from positions at or below `m` (the naive) and gives only to positions
at or above `m` (the sophisticated), someone loses, the move touches only a finite group `G`, and the gains there are
at most the losses (`shrouded_zero_sum`), shrouding is not justified where the all-in price is feasible. -/
theorem shrouded_not_justified {G : Finset W.Being} {lS lA : C.Law} {m : ℝ} (hA : lA ∈ C.feasible)
    (hR : Contract.Regressive C lS lA m) (hloss : ∃ s b, C.welfare lS s b < C.welfare lA s b)
    (hout : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lA s b)
    (hG : ∀ s, ∑ b ∈ G, C.chance b * (C.welfare lS s b - C.welfare lA s b) ≤ 0) : ¬ C.Justified lS :=
  Contract.not_justified_of_regressive hA hR hloss (Contract.netGain_nonpos hout hG)

/-- **Every chooser prefers the mean for sure** to either of two payoffs at even chance: diversification across two
assets whose payoffs are swapped between states, and a sure pension at the mean of a risky one. It is the core's
two-point Jensen inequality (`Contract.jensen2`) at `p = 1/2`. -/
theorem sure_ge_risky {φ : ℝ → ℝ} (hφ : Chooser φ) (a b : ℝ) : (φ a + φ b) / 2 ≤ φ ((a + b) / 2) := by
  have h := Contract.jensen2 hφ (a := a) (b := b) (p := 1 / 2) (by norm_num) (by norm_num)
  calc (φ a + φ b) / 2 = 1 / 2 * φ a + (1 - 1 / 2) * φ b := by ring
    _ ≤ φ (1 / 2 * a + (1 - 1 / 2) * b) := h
    _ = φ ((a + b) / 2) := by congr 1; ring

/-- **A hedge makes the portfolio sure.** If asset `B` pays `k − A s` in each state, half of each pays `k/2` in every
state. -/
theorem hedge_sure (A : Bool → ℝ) (k : ℝ) (s : Bool) : (A s + (k - A s)) / 2 = k / 2 := by ring

/-- **The hedge alone is as risky as the asset it hedges**: an item-by-item test of prudence that rejects an asset for
its spread rejects the asset that makes the portfolio sure. -/
theorem hedge_spread (A : Bool → ℝ) (k : ℝ) : |(k - A true) - (k - A false)| = |A true - A false| := by
  rw [show (k - A true) - (k - A false) = -(A true - A false) by ring, abs_neg]

/-- The value of approving a plan's conflicted transactions: a share `π` is good (value `g`), approved with chance
`1 − e₁`; the rest is bad (loss `d`), approved with chance `e₂`. A ban is worth `0`. -/
def approvalValue (π g d e₁ e₂ : ℝ) : ℝ := π * (1 - e₁) * g - (1 - π) * e₂ * d

/-- **Independent approval beats a ban exactly when the approved good outweighs the approved bad.** -/
theorem approval_beats_ban_iff {π g d e₁ e₂ : ℝ} :
    0 < approvalValue π g d e₁ e₂ ↔ (1 - π) * e₂ * d < π * (1 - e₁) * g := by
  unfold approvalValue
  exact sub_pos

/-- **Self-approval is never better than independent approval.** A conflicted trustee approves every bad transaction
(`e₂ = 1`); an independent approver with `e₂ ≤ 1` does at least as well. -/
theorem self_approval_worse {π g d e₁ e₂ : ℝ} (hπ : π ≤ 1) (hd : 0 ≤ d) (he : e₂ ≤ 1) :
    approvalValue π g d e₁ 1 ≤ approvalValue π g d e₁ e₂ := by
  unfold approvalValue
  have : (1 - π) * e₂ * d ≤ (1 - π) * 1 * d :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by linarith)) hd
  linarith

/-- **An insured plan is a put (Finance, read for pensions).** A sponsor whose stake in a plan whose promises a third
party insures is the share `k` of its assets gains from an excess risk (paying `Rh` with chance `θ`, against `Rs`
safe) exactly when `k < k*`: the algebra of `Finance.riskGain_pos_iff`, with the plan's funding surplus in the place
of the bank's equity and the insurer in the place of the deposit guarantor. -/
theorem insured_plan_risk_iff {θ Rh Rs k : ℝ} (hθ : θ < 1) :
    0 < Finance.riskGain θ Rh Rs k ↔ k < Finance.kStar θ Rh Rs :=
  Finance.riskGain_pos_iff hθ

/-- **Funding at `k*` removes the gain from excess risk** (`Finance.riskGain_nonpos_iff`, read for plans). -/
theorem funded_plan_deters {θ Rh Rs k : ℝ} (hθ : θ < 1) :
    Finance.riskGain θ Rh Rs k ≤ 0 ↔ Finance.kStar θ Rh Rs ≤ k :=
  Finance.riskGain_nonpos_iff hθ

end Funds

/-! ## 6. (006.69) Derivatives and market infrastructure

* **Netting.** A participant's exposure to one central counterparty for all its trades is at most its bilateral
  exposure (`ccp_le_bilateral`) and at most its exposure to one counterparty per class (`ccp_le_classes`). But a
  counterparty for one class, which strips that class out of bilateral netting, can raise exposure (Duffie and Zhu
  2011; `class_ccp_can_raise`). So clearing reaches across classes, by one counterparty or by counterparties linked so
  that each participant's positions across them are netted.
* **The clearing mandate.** Parties clear a trade when their own gain exceeds the cost; the gain to third parties
  (less contagion when one fails) is left out. Through `Alloc`: the voluntary rule is rejected where it leaves a trade
  of positive social value uncleared (`voluntary_clearing_not_justified`), and so is a blanket mandate that clears a
  trade of negative value (`blanket_mandate_not_justified`, bespoke trades). Clearing is required by class, for
  classes where it adds value.
* **Margin** is the capital rule for those who are not banks: a trader whose losses beyond its collateral fall on its
  counterparties holds a put, and gains from excess risk exactly when its margin is below `k*` (`margin_deters_iff`,
  Finance's algebra read for margin).
* **The clearing house as a bottleneck.** Where the harm a failing operator does grows faster than its share (T⁺ in its
  per-share form), more independent operators lower the expected harm (`split_clearing`, Bottlenecks'
  `split_operators`); linked so that netting is kept, they lose no netting.
* **Speed.** In continuous trading a public jump of size `J` starts a race; a liquidity provider is picked off with
  chance `π = N/(N + 1)` and recovers the loss by a spread `s` with `λI s = λJ π (J − s)` (`bcs_breakeven`), positive
  (`bcs_spread_pos`); in a frequent batch auction no one is picked off and the spread is zero (`batch_spread_zero`,
  Budish, Cramton and Shim 2015). Under free entry the race's prize `R` is spent on speed (`race_dissipates`). Where the
  batch auction moves the same value and spares the race, continuous trading burns its cost and is rejected
  (`race_not_justified`, through `Burns`). -/

section Derivatives

variable {ι κ : Type*}

/-- **One central counterparty nets at least as well as bilateral netting.** With exposures `x j k` to counterparty `j`
in class `k`, the net exposure to one counterparty for everything is at most the sum of the bilateral net exposures. -/
theorem ccp_le_bilateral (J : Finset ι) (K : Finset κ) (x : ι → κ → ℝ) :
    |∑ j ∈ J, ∑ k ∈ K, x j k| ≤ ∑ j ∈ J, |∑ k ∈ K, x j k| :=
  Finset.abs_sum_le_sum_abs _ _

/-- **And at least as well as one counterparty per class.** -/
theorem ccp_le_classes (J : Finset ι) (K : Finset κ) (x : ι → κ → ℝ) :
    |∑ j ∈ J, ∑ k ∈ K, x j k| ≤ ∑ k ∈ K, |∑ j ∈ J, x j k| := by
  rw [Finset.sum_comm]
  exact Finset.abs_sum_le_sum_abs _ _

/-- **A counterparty for one class can raise exposure (Duffie and Zhu).** One bilateral counterparty, two classes,
positions `1` and `−1`: bilateral netting leaves `0`; clearing the first class centrally leaves `1` there and `1`
bilaterally. -/
theorem class_ccp_can_raise : |(1 : ℝ) + -1| < |(1 : ℝ)| + |(-1 : ℝ)| := by norm_num

variable {W : World} {C : Contract W} {G : Finset W.Being} {I : Finset ι} {base : C.State → ℝ}

/-- **(Veil) Voluntary clearing is rejected where it leaves a trade of positive social value uncleared (every chooser,
given transfers).** Items are trades; clearing trade `i` adds `priv + ext − cost` (its gain to the parties, its gain
to third parties, its cost). Under the voluntary rule (`lV`) the parties clear when `cost < priv`; under the rule by
value (`lM`) a trade is cleared when it adds value. If some trade with `priv ≤ cost < priv + ext` exists, `lV` is not
justified. -/
theorem voluntary_clearing_not_justified {lV lM : C.Law} {priv ext cost : C.State → ι → ℝ}
    (hV : Alloc C G lV I base (fun s i => priv s i + ext s i - cost s i) fun s i => cost s i < priv s i)
    (hM : Alloc C G lM I base (fun s i => priv s i + ext s i - cost s i)
      fun s i => 0 < priv s i + ext s i - cost s i)
    (hout : ∀ s b, b ∉ G → C.welfare lV s b ≤ C.welfare lM s b)
    (herr : ∃ s, ∃ i ∈ I, priv s i ≤ cost s i ∧ cost s i < priv s i + ext s i)
    (hT : Contract.Transfers C G) (hf : lM ∈ C.feasible) : ¬ C.Justified lV := by
  refine Alloc.not_justified hV hM hout ?_ hT hf
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact ⟨s, i, hi, Or.inr ⟨not_lt.2 h1, by linarith⟩⟩

/-- **(Veil) A blanket mandate is rejected where it clears a trade of negative value (every chooser, given
transfers).** -/
theorem blanket_mandate_not_justified {lB lM : C.Law} {v : C.State → ι → ℝ}
    (hB : Alloc C G lB I base v fun _ _ => True) (hM : Alloc C G lM I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lM s b) (herr : ∃ s, ∃ i ∈ I, v s i < 0)
    (hT : Contract.Transfers C G) (hf : lM ∈ C.feasible) : ¬ C.Justified lB := by
  refine Alloc.not_justified hB hM hout ?_ hT hf
  obtain ⟨s, i, hi, h⟩ := herr
  exact ⟨s, i, hi, Or.inl ⟨trivial, h⟩⟩

/-- **Margin deters excess risk exactly at `k*`** (`Finance.riskGain_nonpos_iff`, read for margin: a trader whose
collateral is the share `k` of its position, its counterparties bearing what it cannot pay). -/
theorem margin_deters_iff {θ Rh Rs k : ℝ} (hθ : θ < 1) :
    Finance.riskGain θ Rh Rs k ≤ 0 ↔ Finance.kStar θ Rh Rs ≤ k :=
  Finance.riskGain_nonpos_iff hθ

/-- **Several clearing houses lower the expected harm of a failure under T⁺** (`Bottlenecks.split_operators`): if the
harm `h x` an operator with share `x` does when it fails grows faster than `x`, then `k' > k` independent operators,
each failing with chance `p`, do less expected harm than `k`. -/
theorem split_clearing {h : ℝ → ℝ} (hT : StrictMonoOn (fun x => h x / x) (Set.Ioc 0 1)) {k k' : ℕ} (hk : 0 < k)
    (hkk : k < k') {p : ℝ} (hp : 0 < p) : (k' : ℝ) * (p * h (1 / k')) < k * (p * h (1 / k)) :=
  Bottlenecks.split_operators hT hk hkk hp

/-- The spread in continuous trading (Budish, Cramton and Shim): investors arrive at rate `lI`, public jumps of size
`J` at rate `lJ`, and the provider is picked off a jump with chance `π`. -/
noncomputable def bcsSpread (lI lJ π J : ℝ) : ℝ := lJ * π * J / (lI + lJ * π)

/-- **The spread breaks even**: what investors pay, `lI s`, equals what the provider loses to snipers,
`lJ π (J − s)`. -/
theorem bcs_breakeven {lI lJ π J : ℝ} (hI : 0 < lI) (hJ : 0 ≤ lJ) (hπ : 0 ≤ π) :
    lI * bcsSpread lI lJ π J = lJ * π * (J - bcsSpread lI lJ π J) := by
  have hd : 0 < lI + lJ * π := by nlinarith
  unfold bcsSpread
  field_simp
  ring

/-- **Continuous trading has a positive spread** wherever jumps happen and snipers win some. -/
theorem bcs_spread_pos {lI lJ π J : ℝ} (hI : 0 < lI) (hJ : 0 < lJ) (hπ : 0 < π) (hJump : 0 < J) :
    0 < bcsSpread lI lJ π J := by
  unfold bcsSpread
  have : 0 < lJ * π := mul_pos hJ hπ
  exact div_pos (mul_pos this hJump) (by linarith)

/-- **In a batch auction no one is picked off, and the spread is zero.** -/
theorem batch_spread_zero (lI lJ J : ℝ) : bcsSpread lI lJ 0 J = 0 := by
  simp [bcsSpread]

/-- **Free entry spends the prize.** If `N > 0` racers each win `R/N` and spend `c` on speed and earn nothing net,
they spend `R` together. -/
theorem race_dissipates {N R c : ℝ} (hN : 0 < N) (h : R / N - c = 0) : N * c = R := by
  have : R / N = c := by linarith
  rw [← this]
  field_simp

/-- **(Veil) Continuous trading that burns the race is rejected (every chooser, given transfers).** If the traders'
total under continuous trading is their total under frequent batch auctions less what the race costs (premise `Burns`:
the batch auction moves the same value and spares the race), and the race costs something somewhere, continuous
trading is not justified where batch auctions are feasible. -/
theorem race_not_justified {lC lB : C.Law} {L : C.State → ℝ} (h : Burns C G lC lB L)
    (hT : Contract.Transfers C G) (hf : lB ∈ C.feasible) : ¬ C.Justified lC :=
  h.not_justified hT hf

end Derivatives


/-! ## 7. Models: the premises are consistent with every axiom, G3 included, and needed

Every model is a contract over `Finance.Models.world` built with `Lex.Insolvency`'s builders: three equally likely
states, one bad actor in each, so bad actors are a minority (G3, `Insolvency.Models.mk3u_badMinority`). `mkT` adds
every budget-balanced scheme of transfers to two base laws, so the one transfers premise holds
(`Insolvency.Models.mkT_transfers`). Reused from earlier modules: the error clause of `Alloc` is needed
(`Securities.Models.alloc_needed`); transfers are needed for the every-chooser form of `Waste`, hence of `Burns`
(`Insolvency.Models.transfers_needed`). -/

namespace Models

open Insolvency.Models (B mk3u mkT mkT_transfers mkT_zero_feasible mk3u_badMinority TLaw)
open Securities.Models (gated_pos gated_neg)

/-! ### Model CI: a law that burns a cost (sections 2 and 6) -/

/-- The base of model CI. Under the law without the cost (`true`) everyone has `10`; under the law that burns it
(`false`) being `0` loses one unit in state `0` (the litigation cost of a circular class action, or a race for
speed). -/
noncomputable def baseC : Bool → Fin 3 → B → ℝ
  | true, _, _ => 10
  | false, s, b => if s = 0 ∧ b = 0 then 9 else 10

/-- The cost burnt in model CI. -/
noncomputable def costC : Fin 3 → ℝ := fun s => if s = 0 then 1 else 0

/-- **Model CI: premise `Burns` is consistent, with transfers and G3; the law that burns is rejected.** -/
theorem burns_consistent :
    Burns (mkT baseC) Finset.univ (false, 0) (true, 0) costC ∧ Contract.Transfers (mkT baseC) Finset.univ ∧
    ¬ (mkT baseC).Justified (false, 0) ∧ BadMinority (mkT baseC) := by
  have hB : Burns (mkT baseC) Finset.univ (false, 0) (true, 0) costC := by
    refine ⟨fun _ b hb => absurd (Finset.mem_univ b) hb, fun s => ?_, fun s => ?_, ⟨0, ?_⟩⟩
    · show ∑ b, (baseC false s b + (0 : Fin 3 → B → ℝ) s b) =
        ∑ b, (baseC true s b + (0 : Fin 3 → B → ℝ) s b) - costC s
      fin_cases s <;> norm_num [baseC, costC, Fin.sum_univ_three]
    · unfold costC
      split_ifs <;> norm_num
    · norm_num [costC]
  exact ⟨hB, mkT_transfers baseC, circular_not_justified hB (mkT_transfers baseC) (mkT_zero_feasible baseC true),
    mk3u_badMinority⟩

/-- **The positive cost is needed.** In model AL₀ of `Lex.Securities` both laws give everyone `10`: every clause of
`Burns` holds with the cost `0` except that it is positive somewhere, transfers and G3 hold, and the law is justified.
Without a cost the veil does not reject issuer liability or continuous trading. -/
theorem burns_cost_needed :
    (∀ s, Contract.total (mkT Securities.Models.baseA0) Finset.univ (false, 0) s =
      Contract.total (mkT Securities.Models.baseA0) Finset.univ (true, 0) s - 0) ∧
    Contract.Transfers (mkT Securities.Models.baseA0) Finset.univ ∧
    (mkT Securities.Models.baseA0).Justified (false, 0) ∧ BadMinority (mkT Securities.Models.baseA0) := by
  refine ⟨fun s => ?_, mkT_transfers _, Securities.Models.alloc_needed.2.2.1, mk3u_badMinority⟩
  show ∑ b, (Securities.Models.baseA0 false s b + (0 : Fin 3 → B → ℝ) s b) =
    ∑ b, (Securities.Models.baseA0 true s b + (0 : Fin 3 → B → ℝ) s b) - 0
  simp [Securities.Models.baseA0]

/-! ### Model PX: the wealth proxy against a capacity test (section 3) -/

/-- The value of access in model PX: the one investor is wealthy but cannot judge the issue; access costs it `3` in
state `0`. -/
noncomputable def vP : Fin 3 → Unit → ℝ := fun s _ => if s = 0 then -3 else 0

/-- The base of model PX. Under the test (`true`) the investor is kept out and everyone has `10`; under the proxy
(`false`) it is let in and being `0` loses `3` in state `0`. -/
noncomputable def baseP : Bool → Fin 3 → B → ℝ
  | true, _, _ => 10
  | false, s, b => if s = 0 ∧ b = 0 then 7 else 10

/-- **Model PX: the premises of `proxy_not_justified` are consistent, with transfers and G3; the proxy is
rejected.** -/
theorem proxy_consistent :
    Alloc (mkT baseP) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) vP (fun _ _ => True) ∧
    Alloc (mkT baseP) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vP (fun _ _ => False) ∧
    ¬ (mkT baseP).Justified (false, 0) ∧ BadMinority (mkT baseP) := by
  have hP : Alloc (mkT baseP) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) vP
      (fun _ _ => True) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseP false s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated True (vP s i)
    fin_cases s <;> simp +decide [baseP, vP, gated, Fin.sum_univ_three] <;> norm_num
  have hT : Alloc (mkT baseP) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vP
      (fun _ _ => False) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseP true s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated False (vP s i)
    simp [baseP, gated]
    norm_num
  refine ⟨hP, hT, ?_, mk3u_badMinority⟩
  refine proxy_not_justified (Rich := fun _ => True) (Able := fun _ => False) hP hT
    (fun _ b hb => absurd (Finset.mem_univ b) hb) (fun _ _ _ h => h.elim) (fun s _ _ _ => ?_)
    ⟨0, (), Finset.mem_univ _, Or.inl ⟨trivial, not_false, by norm_num [vP]⟩⟩ (mkT_transfers baseP)
    (mkT_zero_feasible baseP true)
  unfold vP
  split_ifs <;> norm_num

/-- **Model PX read for auditors: the premises of `captured_audit_not_justified` are consistent, with transfers and
G3.** The one possible misstatement is made in every state and costs being `0` three units in state `0` when it
reaches investors; the captured auditor lets it through, the independent one catches it. -/
theorem audit_consistent :
    Alloc (mkT baseP) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vP
      (fun _ _ => True ∧ False) ∧
    ¬ (mkT baseP).Justified (false, 0) ∧ BadMinority (mkT baseP) := by
  have hI : Alloc (mkT baseP) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vP
      (fun _ _ => True ∧ False) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseP true s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated (True ∧ False) (vP s i)
    simp [baseP, gated]
    norm_num
  refine ⟨hI, captured_audit_not_justified (Made := fun _ _ => True) (Missed := fun _ _ => False)
    proxy_consistent.1 hI (fun _ b hb => absurd (Finset.mem_univ b) hb) (fun s _ _ => ?_)
    ⟨0, (), Finset.mem_univ _, trivial, not_false, by norm_num [vP]⟩ (mkT_transfers baseP)
    (mkT_zero_feasible baseP true), mk3u_badMinority⟩
  unfold vP
  split_ifs <;> norm_num

/-! ### Model CL: voluntary clearing against clearing by value (section 6) -/

/-- The trade's gain to the parties in model CL: `1` in state `0`. -/
noncomputable def privC : Fin 3 → Unit → ℝ := fun s _ => if s = 0 then 1 else 0

/-- Its gain to third parties: `3` in state `0`. -/
noncomputable def extC : Fin 3 → Unit → ℝ := fun s _ => if s = 0 then 3 else 0

/-- Its cost of clearing: `2` in state `0`. -/
noncomputable def costCl : Fin 3 → Unit → ℝ := fun s _ => if s = 0 then 2 else 0

/-- The base of model CL. Under clearing by value (`true`) the trade is cleared in state `0`, adding `2` to being `0`;
under voluntary clearing (`false`) it is never cleared and everyone has `10`. -/
noncomputable def baseCl : Bool → Fin 3 → B → ℝ
  | true, s, b => if s = 0 ∧ b = 0 then 12 else 10
  | false, _, _ => 10

/-- **Model CL: the premises of `voluntary_clearing_not_justified` are consistent, with transfers and G3; voluntary
clearing is rejected.** -/
theorem clearing_consistent :
    Alloc (mkT baseCl) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun s i => privC s i + extC s i - costCl s i) (fun s i => costCl s i < privC s i) ∧
    Alloc (mkT baseCl) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun s i => privC s i + extC s i - costCl s i) (fun s i => 0 < privC s i + extC s i - costCl s i) ∧
    ¬ (mkT baseCl).Justified (false, 0) ∧ BadMinority (mkT baseCl) := by
  have hV : Alloc (mkT baseCl) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun s i => privC s i + extC s i - costCl s i) (fun s i => costCl s i < privC s i) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseCl false s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated (costCl s i < privC s i) (privC s i + extC s i - costCl s i)
    fin_cases s <;> norm_num [baseCl, privC, costCl, gated]
  have hM : Alloc (mkT baseCl) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun s i => privC s i + extC s i - costCl s i) (fun s i => 0 < privC s i + extC s i - costCl s i) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseCl true s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit),
        gated (0 < privC s i + extC s i - costCl s i) (privC s i + extC s i - costCl s i)
    fin_cases s <;> simp +decide [baseCl, privC, extC, costCl, gated, Fin.sum_univ_three] <;> norm_num
  refine ⟨hV, hM, voluntary_clearing_not_justified hV hM (fun _ b hb => absurd (Finset.mem_univ b) hb)
    ⟨0, (), Finset.mem_univ _, by norm_num [privC, costCl], by norm_num [privC, extC, costCl]⟩
    (mkT_transfers baseCl) (mkT_zero_feasible baseCl true), mk3u_badMinority⟩

/-! ### Models SH and SH₀: shrouded fees (section 5) -/

/-- Welfare in model SH. Being `0` is a sophisticated investor, being `1` a naive one (no better off), being `2` is
not in the market. Under the all-in price (`true`) they have `6`, `4`, `5`; under shrouding (`false`) the naive pay
one unit more and the sophisticated one unit less. -/
noncomputable def wSH : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 0 then 6 else if b = 1 then 4 else 5
  | false, _, b => if b = 0 then 7 else if b = 1 then 3 else 5

/-- **Model SH.** -/
noncomputable abbrev cSH : Contract Finance.Models.world := mk3u Bool Set.univ wSH

/-- **Model SH: shrouding is regressive and rejected; the all-in price is justified; G3 holds.** -/
theorem shrouded_consistent : Contract.Regressive cSH false true 5 ∧ ¬ cSH.Justified false ∧
    cSH.Justified true ∧ BadMinority cSH := by
  have hR : Contract.Regressive cSH false true 5 := by
    intro s b
    show Contract.Sorted 5 (wSH false s b) (wSH true s b)
    unfold Contract.Sorted
    fin_cases b <;> norm_num [wSH]
  refine ⟨hR, shrouded_not_justified (G := Finset.univ) (Set.mem_univ _) hR
    ⟨0, 1, by show wSH false 0 1 < wSH true 0 1; norm_num [wSH]⟩
    (fun _ b hb => absurd (Finset.mem_univ b) hb) (fun s => ?_), ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mk3u_badMinority⟩
  · show ∑ b, (1 : ℝ) * (wSH false s b - wSH true s b) ≤ 0
    norm_num [wSH, Fin.sum_univ_three]
  · cases l'
    · refine Contract.not_superior_of_floor (t := 4) (fun s b => ?_) ⟨0, 1, ?_⟩
      · show (4 : ℝ) ≤ wSH true s b
        fin_cases b <;> norm_num [wSH]
      · show wSH false 0 1 < 4
        norm_num [wSH]
    · exact Contract.superior_irrefl _

/-- Welfare in model SH₀: as model SH, but the naive investor (being `1`) is the richer one: under the all-in price
`4`, `6`, `5`; under shrouding it pays one unit to the sophisticated, `5`, `5`, `5`. -/
noncomputable def wSH0 : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 0 then 4 else if b = 1 then 6 else 5
  | false, _, _ => 5

/-- **Model SH₀.** -/
noncomputable abbrev cSH0 : Contract Finance.Models.world := mk3u Bool Set.univ wSH0

/-- **The regressive clause is needed.** In model SH₀ shrouding moves the same unit from the naive to the
sophisticated, but the naive are the richer: the move is not regressive, G3 holds, and shrouding is justified (no
chooser can prefer the all-in price weakly while the cautious chooser strictly prefers shrouding). The all-in number
then rests on the simplicity default, not on the veil. -/
theorem shrouded_needed : ¬ Contract.Regressive cSH0 false true 5 ∧ cSH0.Justified false ∧ BadMinority cSH0 := by
  refine ⟨fun hR => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk3u_badMinority⟩
  · have h := (hR 0 1).2
    have h1 : wSH0 false 0 1 < wSH0 true 0 1 := by norm_num [wSH0]
    have h2 := h h1
    norm_num [wSH0] at h2
  · cases l'
    · exact Contract.superior_irrefl _
    · refine Contract.not_superior_of_floor (t := 5) (fun s b => ?_) ⟨0, 0, ?_⟩
      · show (5 : ℝ) ≤ wSH0 false s b
        norm_num [wSH0]
      · show wSH0 true 0 0 < 5
        norm_num [wSH0]

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias Burns := Contract.Burns
@[deprecated (since := "2026-12-11")] alias Burns.waste := Contract.Burns.waste
@[deprecated (since := "2026-12-11")] alias Burns.not_justified := Contract.Burns.not_justified
@[deprecated (since := "2026-12-11")] alias Burns.not_superior := Contract.Burns.not_superior

end Lex.SecuritiesII
