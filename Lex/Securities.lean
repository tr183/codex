/-
Lex.Securities: securities markets, takeovers, run-prone non-banks and cross-border bank resolution. Articles
004.55, 006.52, 006.53 and 008.27. Moved to the core: the tools of section 1 (`Contract.gated`, `Contract.Alloc`, `Contract.netGain_nonpos`) and premise
IT, now `Contract.RegressiveTransfer` (the old names are deprecated aliases at the end).

Imports `Lex.Insolvency` (its model builders; `Waste` and `Choice` are now `Contract.Waste`,
`Contract.Choice`), `Lex.MarketFailures`
(lemons and disclosure) and `Lex.Sanctions` (disgorgement and fines), which bring
in `Lex.Finance` (Diamond–Dybvig), `Lex.Corporations` and `Lex.Criminal`. Premises:
the veil (`Contract.Justified`, the one normative axiom); G and G3 (every model has three actors and one bad actor per
state); I (I1, I2); the core's one transfers premise (`Contract.Transfers`), read here as prices, terms and side
payments moving value among issuers, investors, bidders, holders and creditors. Every result holds for every chooser
(every increasing concave `φ`: Rawls and Harsanyi at once) unless it says otherwise.

**Tools** (section 1; in the core). An allocation (`Contract.Alloc`): a law decides which items go
ahead (issues, bids, transfers of control, going concerns), each adding its value (`gated`). A rule that corrects another's errors
(stops only what has no positive value, lets through only what has no negative value) makes the other waste
(`Alloc.waste_of`, giving `Contract.Waste`): every chooser rejects the erring rule given transfers
(`Alloc.not_justified_of`), the utilitarian without them (`Alloc.not_superior_of`). The efficient rule corrects every
rule (`Alloc.waste`, `Alloc.not_justified`). `Contract.netGain_nonpos`: a move confined to a finite group with
chance-weighted gains at most the losses has a net gain that is eventually not positive.

**Derived.**
* (a) **Disclosure** (006.52(a)). Free disclosure unravels: the only stable pool is one of equal qualities (`unravel`,
  `unravel_discloses`; Grossman 1981, Milgrom 1981). It fails with costly verification (`costly_pool_stable`,
  `costly_example`) and with naive investors (`naive_silence`). Merit review stops issues of positive value
  (`merit_le_disclosure`) and is rejected where disclosure is feasible (`merit_not_justified`, given transfers); no
  disclosure is rejected too (`voluntary_not_justified`, MarketFailures' lemons with Transfers). So: mandatory
  disclosure of a standard set, no merit review.
* (b) **Grossman–Stiglitz** (006.52(b)). Fully revealing prices leave no equilibrium (`gs_paradox`); with noise an
  interior equilibrium exists (`gs_interior`, by the intermediate value theorem); information gathering earns its cost
  (`research_rewarded`); parity of information leaves no one informed (`parity_no_research`). Kronman's rule (Lex.ContractsII)
  carries over: trading on information gathered at cost is allowed.
* (c) **Insider trading** (006.52(c)). Glosten–Milgrom: ask and bid break even and are unique (`gmAsk_breakeven`,
  `gmAsk_unique`, `gmBid_breakeven`); the spread is `μ (vH − vL)` (`gm_spread`, `spread_strictMono`,
  `spread_zero_iff`); outsiders lose what insiders gain (`outsider_loss`, `insider_gain`, `gm_zero_sum`); outsiders
  drop out (`participation_anti`, `trade_lost`). Under G an insider creates bad news to trade on
  (`selfish_creates_bad_news`, I1); disgorgement and a fine deter at `(1 − p) g ≤ p F` (`ban_deters_iff`). Premise IT
  (`Contract.RegressiveTransfer`, was `InsiderTrades`: a regressive transfer, zero-sum or worse): the ban is superior
  (`Contract.RegressiveTransfer.superior`; every chooser, `min (·, m)` strictly) and trading on undisclosed fiduciary
  information is not justified (`Contract.RegressiveTransfer.not_justified`).
* (d) **Manipulation** (006.52(d)). True information moves prices toward value, false signals away
  (`toward_value`, `false_signal_away`); manipulation is zero-sum between manipulator and buyers
  (`manipulation_zero_sum`); I1 (`selfish_manipulates`, `sanctioned_refrains`). Manipulation is fraud (V40).
* (e) **Rating agencies** (006.52(e)). Inflation pays iff the fee exceeds expected liability (`inflate_pays_iff`);
  liability at the odds deters (`liability_deters`); shopping biases ratings by half the disagreement
  (`shopping_bias`, `shopping_bias_pos`); disclosing the conflict leaves the gain from naive investors
  (`conflict_disclosure_insufficient`).
* (f) **Takeovers** (004.55). Grossman–Hart free-riding (`gh_no_profit`, `gh_bid_fails`); dilution or squeeze-out
  restores bids with holders no worse off (`dilution_band`, `dilution_exists_iff`); the free-rider law is rejected
  (`freeRider_not_justified`). Managers defend (`selfish_defends`); defences are rejected in favour of board neutrality
  (`defence_not_justified`). Bebchuk's rules: the fair-exit rule (`FXGo`: the minority is offered its pre-bid value)
  allows exactly the efficient transfers the market rule allows (`fx_iff`, `fx_efficient`, `fx_minority`) and every
  transfer the equal opportunity rule allows (`eor_efficient`, `eor_fx`); the market rule loots (`mr_inefficient`,
  `mr_minority_loss`), the equal opportunity rule blocks (`eor_blocks_efficient`); both are rejected in favour of
  fair exit (`mr_not_justified`, `eor_not_justified`; every chooser given transfers).
* (g) **Run-prone non-banks** (006.53). A par claim on demand backed by assets fetching `λ` of par is Finance's
  deposit with `c₁ = 1/λ`: illiquid issuers are run-prone (`run_of_illiquid`), fully backed ones are not
  (`no_run_of_backed`), and the kind of issuer is irrelevant (`runEq_kind_blind`); form rules are evaded
  (`selfish_relabels`) and rejected where a function rule is feasible (`formRule_not_justified`, Finance's RunRisk).
* (h) **Cross-border banking** (008.27). No polity alone is able (`national_not_able`, core L1); subsidiarity puts
  resolution at a level reaching every part (`subsidiary_reaches`); a sharing rule exists iff the single procedure
  adds value (`share_exists_iff`); under G an unenforceable sharing invites ring-fencing (`ringfence_under_G`), an
  enforceable one does not (`cooperate_enforced`); territorial resolution is rejected (`single_procedure_not_justified`).

**Premises introduced**, each consistent with every axiom and G3 in a model of section 10, and needed where shown:
* `Alloc` with the error clause: consistent (`Models.alloc_consistent`); the error is needed
  (`Models.alloc_needed`: with no error the rule is justified, transfers included). Transfers are needed for the
  every-chooser form (`Insolvency.Models.transfers_needed`, for `Contract.Waste`, through which every `Alloc` result
  passes).
* IT `Contract.RegressiveTransfer` (was `InsiderTrades`): consistent (`Models.insider_consistent`); the zero-sum
  clause is needed (`Models.insider_split`: with a net gain both laws are justified, the choosers split).
* The deal premises of `mr_not_justified` and `eor_not_justified`: consistent (`Models.mb_consistent`,
  `Models.eo_consistent`).
* Reused: `Finance.RunRisk` (consistent, `Finance.Models.dd_runRisk`); `Contract.Choice` (consistent,
  `Insolvency.Models.choice_consistent`). Numbers: `Models.stablecoin_runs`, `Models.backed_no_run`.

**Not derivable, and the rank suggested** (all below the veil; no rule above the veil is added).
1. Insider trading with a net gain (Manne): the choosers split (`Models.insider_split`). DEFAULT: the ban (choice
   below), the alternative being issuer-authorized, pre-disclosed insider trading, which the freedom step would keep.
2. Without transfers, every `Alloc` result holds for the utilitarian only (`Alloc.not_superior_of`). DEFAULT: the
   efficient rules (disclosure, neutrality, fair exit, single resolution).
3. The control threshold for the fair-exit duty, the squeeze-out threshold, the dilution level within
   `[c, vPost − vPre]`, the content of the standard disclosure set, the rating agencies' standard of care: DEFAULTs
   for the legislature (step 6), within the derived bounds.
4. Full backing or capital with a lender of last resort for run-prone issuers: both are function rules; DEFAULT full
   liquid backing for payment tokens (the simpler rule, Lex.Simplicity), Finance's package for deposit-takers.

**Choices made**: the insider ban reaches information
obtained through a position of trust (fiduciary or misappropriated), not information gathered at cost, and is kept as
a DEFAULT where its zero-sum clause fails; the fair-exit rule (an offer at the pre-bid value) instead of the equal
opportunity rule at the control price; board neutrality with a right to seek competing bids; private benefits of
control read as diversion; rating agencies liable for negligence; regulation of run-prone liabilities by function;
one resolution procedure at the level reaching every part, ring-fencing as the fallback.
-/

import Lex.Insolvency
import Lex.MarketFailures
import Lex.Sanctions

open Finset Filter

namespace Lex.Securities

open Contract (gated gated_le Alloc Waste Choice)

/-! ## 1. Tools: allocations, and the rule that corrects an allocation's errors

Many securities rules decide which of a finite list of things go ahead: which issues are financed, whether a bid for
control succeeds, whether a bank's going concern is kept together. In each state each item `i` adds `v s i` (its
net value, of any sign) to the total of the group `G` it concerns (issuers, investors, bidders, holders, creditors)
when it goes ahead, and nothing when it does not. A rule is then described by which items go ahead in which states
(`go`). The efficient rule lets an item go ahead exactly when it adds value. A rule `E` corrects a rule `X` when
everything `X` lets through and `E` stops is of no positive value, and everything `E` lets through and `X` stops is of
no negative value: then `E` gives the group at least `X`'s total in every state (`Contract.Alloc.waste_of`), and,
where it corrects an error somewhere, the veil rejects `X` for every chooser given transfers
(`Contract.Alloc.not_justified_of`), and the utilitarian rejects it without them (`Contract.Alloc.not_superior_of`).

These tools, written here, moved verbatim to the core: `Contract.gated`,
`Contract.gated_le`, `Contract.gated_lt`, `Contract.Alloc` with `waste_of`, `not_justified_of`, `not_superior_of`,
`waste`, `not_justified` and `total_eq_of_agree`, and `Contract.netGain_nonpos`. The old names are deprecated aliases
(end of the module). -/

/-! ## 2. (006.52(a)) Disclosure: unravelling, its failure, and the mandatory standard set

Issuers know the quality `q i` of what they sell; investors do not. An issuer may disclose (verifiably) or stay
silent; investors price the silent ones at the average quality of the issuers who stay silent (the pool). Grossman
(1981) and Milgrom (1981): if disclosure is free, every issuer above the pool's average discloses, so the only pool no
one wants to leave is one of equal qualities, and the market unravels to full disclosure (`unravel`,
`unravel_discloses`). It fails when disclosure costs something (`costly_pool_stable`, `costly_example`: a pool of
unequal qualities that nobody leaves) and when some investors are naive (`naive_silence`: the worst issuer gains by
silence). Mandatory disclosure of a standard set is the correction: against merit review, which stops some issues of
positive value, it wastes nothing (`merit_not_justified`, through `Alloc`); against no disclosure at all, `Lex.
MarketFailures`' lemons result applies (`voluntary_not_justified`). -/

section Disclosure

variable {ι : Type*}

/-- The price of the pool: the average quality of the issuers who stay silent. -/
noncomputable def poolPrice (q : ι → ℝ) (P : Finset ι) : ℝ := (∑ i ∈ P, q i) / P.card

/-- The members of the pool fall short of its price, in total, by exactly as much as they exceed it. -/
theorem sum_sub_poolPrice {q : ι → ℝ} {P : Finset ι} (hP : P.Nonempty) :
    ∑ i ∈ P, (poolPrice q P - q i) = 0 := by
  have hc : (P.card : ℝ) ≠ 0 := by exact_mod_cast hP.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, poolPrice]
  field_simp
  ring

/-- **Unravelling (Grossman 1981; Milgrom 1981).** If disclosure is free and no member of the pool gains by disclosing
(each is worth at most the pool's price), every member is worth exactly the price: the only stable pool is one of
equal qualities. -/
theorem unravel {q : ι → ℝ} {P : Finset ι} (hP : P.Nonempty) (hstay : ∀ i ∈ P, q i ≤ poolPrice q P) :
    ∀ i ∈ P, q i = poolPrice q P := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => sub_nonneg.2 (hstay i hi)).1 (sum_sub_poolPrice hP)
  intro i hi
  linarith [hz i hi]

/-- **Unravelling, the other way round.** In a pool of unequal qualities some issuer is worth strictly more than the
price, so it gains by disclosing, for free. -/
theorem unravel_discloses {q : ι → ℝ} {P : Finset ι} {i j : ι} (hi : i ∈ P) (hj : j ∈ P) (hne : q i ≠ q j) :
    ∃ k ∈ P, poolPrice q P < q k := by
  by_contra h
  push Not at h
  have hu := unravel ⟨i, hi⟩ h
  exact hne ((hu i hi).trans (hu j hj).symm)

/-- **With a disclosure cost `c`, a pool is stable exactly when no member is worth more than the price plus the
cost.** -/
theorem costly_pool_stable {q : ι → ℝ} {P : Finset ι} {c : ℝ} :
    (∀ i ∈ P, q i - c ≤ poolPrice q P) ↔ ∀ i ∈ P, q i ≤ poolPrice q P + c :=
  forall₂_congr fun _ _ => sub_le_iff_le_add

/-- **Unravelling fails with costly verification.** Two issuers of quality `0` and `1`, a disclosure cost of `1`: the
pool of both has price `1/2`, neither gains by disclosing, and yet their qualities differ. -/
theorem costly_example :
    poolPrice (fun b : Bool => if b then (1 : ℝ) else 0) Finset.univ = 1 / 2 ∧
      (∀ b ∈ (Finset.univ : Finset Bool), (if b then (1 : ℝ) else 0) - 1 ≤
        poolPrice (fun b : Bool => if b then (1 : ℝ) else 0) Finset.univ) ∧
      (if true then (1 : ℝ) else 0) ≠ (if false then (1 : ℝ) else 0) := by
  have hp : poolPrice (fun b : Bool => if b then (1 : ℝ) else 0) Finset.univ = 1 / 2 := by
    simp [poolPrice]
  refine ⟨hp, fun b _ => ?_, by norm_num⟩
  rw [hp]
  cases b <;> norm_num

/-- **Unravelling fails with naive investors.** If a share `θ` of investors take silence at the prior mean `μ` and
the rest infer the worst quality `q₀`, the price of silence is `θ μ + (1 - θ) q₀`, and the worst issuer gains
`θ (μ - q₀)` by staying silent: strictly, when some investors are naive and the worst is below the mean. -/
theorem naive_silence {θ μ q₀ : ℝ} (hθ : 0 < θ) (hq : q₀ < μ) :
    θ * μ + (1 - θ) * q₀ - q₀ = θ * (μ - q₀) ∧ 0 < θ * μ + (1 - θ) * q₀ - q₀ := by
  refine ⟨by ring, ?_⟩
  nlinarith [mul_pos hθ (sub_pos.2 hq)]

/-- **Merit review loses value, disclosure does not.** If investors fund an issue exactly when it is of positive
value once its facts are disclosed, and a merit regulator admits only the issues in `A`, the total value financed
under merit review is at most that under disclosure, and strictly less when the regulator stops some issue of positive
value. -/
theorem merit_le_disclosure (I A : Finset ι) (v : ι → ℝ) :
    ∑ i ∈ I, gated (i ∈ A ∧ 0 < v i) (v i) ≤ ∑ i ∈ I, gated (0 < v i) (v i) :=
  Finset.sum_le_sum fun _ _ => gated_le (fun h h' => absurd h.2 h') (fun h _ => h.le)

variable {W : World} {C : Contract W} {G : Finset W.Being} {lM lD : C.Law} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ}

/-- **Merit review is rejected where disclosure is feasible (every chooser, given transfers).** Under merit review
(`lM`) the issues in `A` that investors would fund go ahead; under mandatory disclosure (`lD`) every issue of positive
value does. If the regulator stops some issue of positive value in some state, merit review is not justified. Under
G the regulator may be bad or captured (`Lex.MarketFailures`' capture test), which only adds to the stops. -/
theorem merit_not_justified {A : Finset ι} (hM : Alloc C G lM I base v fun s i => i ∈ A ∧ 0 < v s i)
    (hD : Alloc C G lD I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lD s b)
    (hstop : ∃ s, ∃ i ∈ I, i ∉ A ∧ 0 < v s i) (hT : Contract.Transfers C G) (hf : lD ∈ C.feasible) :
    ¬ C.Justified lM := by
  refine Contract.Alloc.not_justified hM hD hout ?_ hT hf
  obtain ⟨s, i, hi, hA, hv⟩ := hstop
  exact ⟨s, i, hi, Or.inr ⟨fun h => hA h.1, hv⟩⟩

/-- **No disclosure is rejected where disclosure is feasible (every chooser, given transfers).** `Lex.MarketFailures`'
lemons result (`MarketFailures.nondisclosure_not_justified`), with its premise TU given by the one transfers premise:
when only the bad issues trade under silence (costly verification, or naive investors, as above), mandatory disclosure
restores the gains from trade in good issues. -/
theorem voluntary_not_justified {ln ld : C.Law} {lam sG bG bB sB N κ : ℝ} [Nonempty C.State]
    (hT : Contract.Transfers C G) (hld : ld ∈ C.feasible)
    (hno : ∀ s, Contract.total C G ln s = N * ((1 - lam) * (bB - sB)) + κ)
    (hdis : ∀ s, Contract.total C G ld s = N * (lam * (bG - sG) + (1 - lam) * (bB - sB)) + κ)
    (hout : ∀ s c, c ∉ G → C.welfare ln s c ≤ C.welfare ld s c) (hN : 0 < N) (hlam : 0 < lam)
    (hG : sG < bG) : ¬ C.Justified ln :=
  MarketFailures.nondisclosure_not_justified (Contract.Transfers.tu hT) hld hno hdis hout hN hlam hG

end Disclosure

/-! ## 3. (006.52(b)) Prices cannot reveal costly information (Grossman and Stiglitz 1980)

A share `x ∈ [0, 1]` of traders pay `c > 0` to learn the value; `g x` is what being informed is worth when a share `x`
is. In equilibrium, if anyone is informed it pays (`c ≤ g x`), and if anyone is not, informing would not pay
(`g x ≤ c`). If prices revealed everything as soon as anyone is informed, information would be worth nothing once
anyone has it: then there is no equilibrium at all (`gs_paradox`). With noise in prices (`g` continuous, falling from
above `c` to below it) an equilibrium exists with a positive share informed (`gs_interior`), and in every equilibrium
with informed traders information earns at least its cost (`research_rewarded`). So some private information gathering
must be rewarded: a rule of parity of information, which forbids trading on any information others lack, leaves no
one informed (`parity_no_research`). This is Kronman's rule (Lex.ContractsII: buyers owe no disclosure of
information acquired at cost), here in securities markets. -/

section GrossmanStiglitz

/-- An equilibrium share of informed traders: in `[0, 1]`, information pays if anyone has it, and does not if anyone
lacks it. -/
def GSEq (g : ℝ → ℝ) (c x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1 ∧ (0 < x → c ≤ g x) ∧ (x < 1 → g x ≤ c)

/-- **The Grossman–Stiglitz paradox.** If information costs something, is worth more than its cost when no one has
it, and is worth nothing as soon as anyone has it (prices then reveal it fully), there is no equilibrium. -/
theorem gs_paradox {g : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hrev : ∀ x, 0 < x → g x = 0) (h0 : c < g 0) :
    ¬ ∃ x, GSEq g c x := by
  rintro ⟨x, h0x, hx1, hpos, hlt⟩
  rcases h0x.lt_or_eq with hx | hx
  · have := hpos hx
    rw [hrev x hx] at this
    linarith
  · subst hx
    have := hlt (by norm_num)
    linarith

/-- **With noisy prices an equilibrium exists, with some traders informed and some not.** If the worth of information
varies continuously with the share informed, exceeds its cost when no one is informed and falls short of it when all
are, some share strictly between `0` and `1` is an equilibrium, where information earns exactly its cost. -/
theorem gs_interior {g : ℝ → ℝ} {c : ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) (h0 : c < g 0) (h1 : g 1 < c) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, g x = c ∧ GSEq g c x := by
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' zero_le_one hg ⟨h1.le, h0.le⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    linarith
  have hx1 : x ≠ 1 := by
    rintro rfl
    linarith
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩, hgx, hx.1, hx.2, fun _ => hgx.ge,
    fun _ => hgx.le⟩

/-- **Information gathering must be rewarded.** In every equilibrium in which some traders are informed, being
informed earns at least its cost, which is positive. -/
theorem research_rewarded {g : ℝ → ℝ} {c x : ℝ} (hc : 0 < c) (h : GSEq g c x) (hx : 0 < x) : 0 < g x :=
  hc.trans_le (h.2.2.1 hx)

/-- **Parity of information leaves no one informed.** If no one may trade on information others lack, being informed
is worth nothing (`g = 0`), and with a positive cost the only equilibrium has no informed traders: prices then carry no
information gathered at cost. -/
theorem parity_no_research {c x : ℝ} (hc : 0 < c) (h : GSEq (fun _ => 0) c x) : x = 0 := by
  rcases h.1.lt_or_eq with hx | hx
  · have := h.2.2.1 hx
    linarith
  · exact hx.symm

end GrossmanStiglitz

/-! ## 4. (006.52(c)) Insider trading (Glosten and Milgrom 1985; Leland 1992)

A dealer quotes an ask and a bid for an asset worth `vL` or `vH` (each with chance one half). A trader arrives: with
chance `μ` an insider who knows the value (and buys when it is `vH`, sells when it is `vL`), otherwise an outsider who
buys or sells with chance one half each, for reasons of its own (a need for cash, a saving to place). The dealer breaks
even on each side: the ask is the expected value given a buy, the bid given a sale (`gmAsk_breakeven`,
`gmAsk_unique`, `gmBid_breakeven`). The spread is `μ (vH − vL)` (`gm_spread`): zero without insiders, and growing with
their share (`spread_strictMono`). Each outsider loses half the spread on every trade (`outsider_loss`); what insiders
gain is exactly what outsiders lose (`gm_zero_sum`): insider trading is a transfer from outsiders, collected through
the spread. Outsiders whose reasons to trade are worth less than their loss stop trading (`participation_anti`,
`trade_lost`): liquidity falls. (Leland 1992 finds that insider trading also makes prices more informative and can
raise investment, while outsiders and liquidity traders lose; the net effect on total welfare is ambiguous. The veil
therefore decides through who loses, below.)

Under G, an insider who may trade on bad news it controls can create it: when the trading gain exceeds its share of
the value destroyed, a self-interested insider destroys value (`selfish_creates_bad_news`, I1). A ban with
disgorgement and a fine deters exactly when `(1 − p) g ≤ p F` (`ban_deters_iff`, from `Lex.Sanctions`).

Behind the veil (premise IT, `Contract.RegressiveTransfer`, written here as `InsiderTrades` and moved to the core
under a neutral name): outsiders trade when a need for cash or a windfall to place strikes
them, so the transfer takes from positions at or below some level and gives to insiders at or above it (a regressive
move, the core's `Contract.Regressive`), and it is zero-sum or worse. Then the ban is superior for every chooser
(`Contract.RegressiveTransfer.superior`), and trading on undisclosed fiduciary information is not justified
(`Contract.RegressiveTransfer.not_justified`). The ban covers information obtained through a position of trust
(fiduciary or misappropriated), not information gathered at cost by the trader (section 3: that must be rewarded). Where insider
trading adds a net gain (Manne's argument: faster prices), the choosers split (model IT₀, `Models.insider_split`); the
ban is then a DEFAULT, not a theorem. -/

section Insider

/-- The ask: what the asset is worth given that the arriving trader buys. -/
noncomputable def gmAsk (vL vH μ : ℝ) : ℝ := vL + (vH - vL) * (1 + μ) / 2

/-- The bid: what the asset is worth given that the arriving trader sells. -/
noncomputable def gmBid (vL vH μ : ℝ) : ℝ := vL + (vH - vL) * (1 - μ) / 2

/-- **The dealer breaks even on buys.** A buy comes with chance `μ + (1 − μ)/2` when the value is `vH` (the insider,
or an outsider) and `(1 − μ)/2` when it is `vL` (an outsider): at the ask the dealer's expected profit is zero. -/
theorem gmAsk_breakeven (vL vH μ : ℝ) :
    (μ + (1 - μ) / 2) * (gmAsk vL vH μ - vH) + ((1 - μ) / 2) * (gmAsk vL vH μ - vL) = 0 := by
  unfold gmAsk
  ring

/-- **The ask is the only break-even price on buys.** -/
theorem gmAsk_unique {vL vH μ a : ℝ} (h : (μ + (1 - μ) / 2) * (a - vH) + ((1 - μ) / 2) * (a - vL) = 0) :
    a = gmAsk vL vH μ := by
  unfold gmAsk
  linear_combination h

/-- **The dealer breaks even on sales.** -/
theorem gmBid_breakeven (vL vH μ : ℝ) :
    (μ + (1 - μ) / 2) * (vL - gmBid vL vH μ) + ((1 - μ) / 2) * (vH - gmBid vL vH μ) = 0 := by
  unfold gmBid
  ring

/-- **The spread is the insiders' share times the range of values.** -/
theorem gm_spread (vL vH μ : ℝ) : gmAsk vL vH μ - gmBid vL vH μ = μ * (vH - vL) := by
  unfold gmAsk gmBid
  ring

/-- **The spread grows with the insiders' share** (when the value is uncertain). -/
theorem spread_strictMono {vL vH : ℝ} (hv : vL < vH) : StrictMono fun μ => gmAsk vL vH μ - gmBid vL vH μ := by
  intro a b hab
  simp only [gm_spread]
  exact mul_lt_mul_of_pos_right hab (sub_pos.2 hv)

/-- **No insiders, no spread** (when the value is uncertain): the spread is zero exactly when the insiders' share
is. -/
theorem spread_zero_iff {vL vH μ : ℝ} (hv : vL < vH) : gmAsk vL vH μ - gmBid vL vH μ = 0 ↔ μ = 0 := by
  rw [gm_spread, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (sub_pos.2 hv).ne'
  · intro h
    exact Or.inl h

/-- **An outsider who buys loses half the spread**: it pays the ask for an asset whose expected value is the mean. -/
theorem outsider_loss (vL vH μ : ℝ) : gmAsk vL vH μ - (vL + vH) / 2 = μ * (vH - vL) / 2 := by
  unfold gmAsk
  ring

/-- **An insider who buys a good asset gains** `(1 − μ)(vH − vL)/2`. -/
theorem insider_gain (vL vH μ : ℝ) : vH - gmAsk vL vH μ = (1 - μ) * (vH - vL) / 2 := by
  unfold gmAsk
  ring

/-- **Insiders gain what outsiders lose.** Per arriving trader, the insiders' expected gain (chance `μ`) equals the
outsiders' expected loss (chance `1 − μ`): the dealer breaks even, so insider trading is a transfer from outsiders. -/
theorem gm_zero_sum (vL vH μ : ℝ) :
    μ * (vH - gmAsk vL vH μ) = (1 - μ) * (gmAsk vL vH μ - (vL + vH) / 2) := by
  unfold gmAsk
  ring

/-- **Fewer outsiders trade as insiders multiply.** An outsider trades when its reason to trade is worth at least its
expected loss; whoever trades at a higher insiders' share also trades at a lower one. -/
theorem participation_anti {vL vH μ μ' x : ℝ} (hv : vL ≤ vH) (hμ : μ ≤ μ') (h : μ' * (vH - vL) / 2 ≤ x) :
    μ * (vH - vL) / 2 ≤ x := by
  have : μ * (vH - vL) ≤ μ' * (vH - vL) := mul_le_mul_of_nonneg_right hμ (sub_nonneg.2 hv)
  linarith

/-- **Some trades are lost.** With insiders present and the value uncertain, an outsider whose reason to trade is worth
`μ (vH − vL)/4` trades when there are no insiders (it loses nothing) and does not trade when there are. -/
theorem trade_lost {vL vH μ : ℝ} (hv : vL < vH) (hμ : 0 < μ) :
    (0 : ℝ) * (vH - vL) / 2 ≤ μ * (vH - vL) / 4 ∧ μ * (vH - vL) / 4 < μ * (vH - vL) / 2 := by
  have h := mul_pos hμ (sub_pos.2 hv)
  constructor <;> linarith

/-- **A ban with disgorgement deters exactly when the fine covers the gain at the odds** (`Lex.Sanctions`'
`confiscation_deters_iff`): an insider who gains `g` and on detection (chance `p`) gives up the gain and pays `F` is
deterred iff `(1 − p) g ≤ p F`. -/
theorem ban_deters_iff {p g F : ℝ} : g ≤ p * (g + F) ↔ (1 - p) * g ≤ p * F :=
  Sanctions.confiscation_deters_iff

variable {W : World} {C : Contract W}

/-- **Under G an insider creates the bad news it trades on** (I1). If destroying value (`a`) pays an insider more than
refraining (`a'`), because its trading gain exceeds its own share of the loss, a self-interested insider does not
refrain. The value destroyed is malice where the insider is bad, and a loss to every other holder either way. -/
theorem selfish_creates_bad_news {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p g : ℝ}
    (h : Choice C l s b a a' p g) (hb : W.actor b) (hs : C.selfish s b) (hg : 0 < g) : C.act l s b ≠ a' :=
  h.takes hb hs hg

end Insider

/-! ## 5. (006.52(d)) Manipulation is fraud

A manipulator who sends a false signal (a false statement, a wash trade, an order never meant to execute) moves the
price away from the value (`false_signal_away`), while a trade on true information moves it toward the value
(`toward_value`). What the manipulator gains, the buyers at the false price lose (`manipulation_zero_sum`); the false
price also directs capital to the wrong issues, which is waste under `Alloc` (section 1). Under I1 a self-interested
manipulator manipulates whenever unsanctioned manipulation pays (`selfish_manipulates`), and a sanction with
disgorgement deters exactly at `ban_deters_iff`. So the rule bans false signals (fraud, V40), and nothing else: a trade
that moves the price, on true information or for one's own needs, is not manipulation. -/

section Manipulation

/-- **A trade on true information moves the price toward the value**: a new price between the old one and the value
is no further from the value. -/
theorem toward_value {p p' v : ℝ} (h : min p v ≤ p' ∧ p' ≤ max p v) : |p' - v| ≤ |p - v| := by
  rcases le_total p v with hpv | hpv
  · rw [min_eq_left hpv, max_eq_right hpv] at h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hpv, max_eq_left hpv] at h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- **A false signal moves the price away from the value**: false good news that lifts an overpriced asset higher. -/
theorem false_signal_away {p p' v : ℝ} (hv : v ≤ p) (hp : p < p') : |p - v| < |p' - v| := by
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  linarith

/-- **The manipulator gains what the buyers lose.** Selling `q` units at the false price `p'` for an asset worth `v`,
the manipulator's gain over the value is exactly the buyers' loss. -/
theorem manipulation_zero_sum (q p' v : ℝ) : q * (p' - v) + q * (v - p') = 0 := by ring

variable {W : World} {C : Contract W}

/-- **Unsanctioned manipulation is chosen** (I1): if manipulating (`a`) pays more than trading honestly (`a'`), a
self-interested trader does not trade honestly. -/
theorem selfish_manipulates {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p g : ℝ}
    (h : Choice C l s b a a' p g) (hb : W.actor b) (hs : C.selfish s b) (hg : 0 < g) : C.act l s b ≠ a' :=
  h.takes hb hs hg

/-- **A sanction that takes the gain and more stops it** (I1): if under the ban manipulating costs a self-interested
trader something against honest trading, it does not manipulate. -/
theorem sanctioned_refrains {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p g : ℝ}
    (h : Choice C l s b a a' p g) (hb : W.actor b) (hs : C.selfish s b) (hg : g < 0) : C.act l s b ≠ a :=
  h.declines hb hs hg

end Manipulation

/-! ## 6. (006.52(e)) Rating agencies paid by issuers

An agency paid by the issuer it rates has a stake in the rating (the logic of K-9: who judges must not gain from the
verdict). It inflates when the fee for a better rating exceeds its expected liability (`inflate_pays_iff`); liability
at the odds deters (`liability_deters`). Issuers that can shop among agencies publish the best rating, which is biased
upward by half the disagreement (`shopping_bias`, `shopping_bias_pos`). Disclosure of the conflict does not suffice
where some investors are naive: the issuer's gain from inflation survives it (`conflict_disclosure_insufficient`). So:
disclosure of the conflict and of the fee, and liability for negligent (not merely wrong) ratings. -/

section Ratings

/-- **Inflation pays exactly when the fee exceeds the expected liability.** -/
theorem inflate_pays_iff {f p L : ℝ} : 0 < f - p * L ↔ p * L < f := sub_pos

/-- **Liability at the odds deters**: with detection chance `p > 0` and liability at least `f / p`, inflating does not
pay. -/
theorem liability_deters {f p L : ℝ} (hp : 0 < p) (hL : f / p ≤ L) : f - p * L ≤ 0 := by
  rw [div_le_iff₀ hp] at hL
  linarith [mul_comm L p]

/-- **Rating shopping biases ratings upward by half the disagreement.** With two ratings `a` and `b`, the published
(best) one exceeds their mean by `|a − b|/2`. -/
theorem shopping_bias (a b : ℝ) : max a b - (a + b) / 2 = |a - b| / 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]
    ring

/-- **The bias is strict whenever the agencies disagree.** -/
theorem shopping_bias_pos {a b : ℝ} (h : a ≠ b) : (a + b) / 2 < max a b := by
  have h1 := shopping_bias a b
  have h2 : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 h)
  linarith

/-- **Disclosing the conflict is not enough with naive investors.** If a share `θ > 0` of the investors in an issue of
size `Q > 0` take the rating at face value and the rest discount it, an inflation `d > 0` raises the issuer's proceeds
by `θ d Q > 0`, which the issuer will pay for, whatever the disclosure. -/
theorem conflict_disclosure_insufficient {θ d Q : ℝ} (hθ : 0 < θ) (hd : 0 < d) (hQ : 0 < Q) :
    0 < θ * d * Q := by positivity

end Ratings

/-! ## 7. (004.55) Takeovers: free-riding, board neutrality, mandatory bids

**Free-riding (Grossman and Hart 1980).** A bid raises the value of a share from `vPre` to `vPost`; it costs the
bidder `c > 0`. A small holder, whose decision does not decide the bid, tenders only at a price of at least `vPost`
(what its share is worth if the bid succeeds), so the bidder cannot profit (`gh_no_profit`, `gh_bid_fails`):
value-creating bids fail. A right of dilution `φ` after the takeover (or a squeeze-out at a fair price) lets them
succeed, and some such right leaves the holders no worse off than before the bid exactly when the gain covers the cost
(`dilution_exists_iff`, `dilution_band`).

**Board neutrality (Easterbrook and Fischel 1981).** A manager who loses private benefits `b` on a takeover and owns a
share `α` of a gain `g` defends when `α g < b` (`selfish_defends`, I1). Defences then stop bids of positive value;
under neutrality the holders decide, and the bid goes ahead when it adds value. With the manager's private benefits
read as diversion (a transfer the bid ends), neutrality is the efficient rule and defence errs, so by `Alloc` the
defended law is not justified (`defence_not_justified`). Seeking a competing bid is not a defence: it frustrates
nothing.

**Mandatory bids (Bebchuk 1994).** A controller holds a share `α` and enjoys private benefits `bI`; under it a share
is worth `vI`. A buyer would make it `vB` and enjoy `bB`. A transfer is efficient when `vI + bI ≤ vB + bB` (`EffGo`).
* The market rule (sale of the block at any price, `MRGo`): the transfer happens when the block is worth more to the
  buyer, `α vI + bI ≤ α vB + bB`. It allows inefficient transfers at the minority's expense (`mr_inefficient`,
  `mr_minority_loss`).
* The equal opportunity rule (a mandatory bid at the control price, `EORGo`, the EU's): the transfer happens when
  `vI + bI/α ≤ vB + bB`. Every such transfer is efficient (`eor_efficient`), but efficient ones are blocked
  (`eor_blocks_efficient`).
* The fair-exit rule (`FXGo`): the block may be sold at any price, but the buyer must offer the minority the value of
  its shares before the bid, `vI`. It allows exactly the efficient transfers the market rule allows (`fx_iff`), every
  transfer the equal opportunity rule allows (`eor_fx`), and the minority never ends below `vI` (`fx_minority`).
So the fair-exit rule corrects both: against the market rule and against the equal opportunity rule, by `Alloc`, the
veil rejects each where it errs (`mr_not_justified`, `eor_not_justified`; every chooser given transfers). -/

section Takeovers

/-- **Free-riding: a bid that holders tender into cannot profit.** At any price a small holder accepts (`vPost ≤ p`),
the bidder's profit per share, `vPost − p − c`, is negative. -/
theorem gh_no_profit {vPost p c : ℝ} (htender : vPost ≤ p) (hc : 0 < c) : vPost - p - c < 0 := by linarith

/-- **Value-creating bids fail without dilution**: no price is both accepted and profitable. -/
theorem gh_bid_fails {vPost c : ℝ} (hc : 0 < c) : ¬ ∃ p, vPost ≤ p ∧ 0 ≤ vPost - p - c := by
  rintro ⟨p, hp, hpr⟩
  linarith

/-- **Dilution lets value-creating bids succeed, holders no worse off.** With a right to take `φ` per share after the
takeover, holders tender at `vPost − φ`; with `c ≤ φ ≤ vPost − vPre`, the bidder profits and holders get at least
their value before the bid. -/
theorem dilution_band {vPre vPost c φ : ℝ} (hc : c ≤ φ) (hφ : φ ≤ vPost - vPre) :
    0 ≤ vPost - (vPost - φ) - c ∧ vPre ≤ vPost - φ := by
  constructor <;> linarith

/-- **Some dilution right works exactly when the gain covers the cost.** -/
theorem dilution_exists_iff {vPre vPost c : ℝ} : (∃ φ, c ≤ φ ∧ φ ≤ vPost - vPre) ↔ c ≤ vPost - vPre := by
  constructor
  · rintro ⟨φ, h1, h2⟩
    linarith
  · intro h
    exact ⟨c, le_rfl, h⟩

/-- Efficient transfer of control: the total value, private benefits included, does not fall. -/
def EffGo (vI bI vB bB : ℝ) : Prop := vI + bI ≤ vB + bB

/-- The market rule: the block goes where it is worth more. -/
def MRGo (α vI bI vB bB : ℝ) : Prop := α * vI + bI ≤ α * vB + bB

/-- The equal opportunity rule: the buyer must pay every holder the control price. -/
def EORGo (α vI bI vB bB : ℝ) : Prop := vI + bI / α ≤ vB + bB

/-- The fair-exit rule: the buyer must offer the minority its value before the bid, which the minority takes when the
buyer would make its shares worth less. -/
def FXGo (α vI bI vB bB : ℝ) : Prop := α * vI + bI + (1 - α) * max (vI - vB) 0 ≤ α * vB + bB

/-- **The fair-exit rule allows exactly the efficient transfers the market rule allows.** -/
theorem fx_iff {α vI bI vB bB : ℝ} (h1 : α ≤ 1) :
    FXGo α vI bI vB bB ↔ MRGo α vI bI vB bB ∧ EffGo vI bI vB bB := by
  unfold FXGo MRGo EffGo
  rcases le_total vI vB with h | h
  · rw [max_eq_right (by linarith)]
    have : 0 ≤ (1 - α) * (vB - vI) := mul_nonneg (by linarith) (by linarith)
    constructor
    · intro hx
      constructor <;> nlinarith
    · rintro ⟨hx, -⟩
      linarith
  · rw [max_eq_left (by linarith)]
    have : 0 ≤ (1 - α) * (vI - vB) := mul_nonneg (by linarith) (by linarith)
    constructor
    · intro hx
      constructor <;> nlinarith
    · rintro ⟨-, hx⟩
      nlinarith

/-- **Every transfer the fair-exit rule allows is efficient.** -/
theorem fx_efficient {α vI bI vB bB : ℝ} (h1 : α ≤ 1) (h : FXGo α vI bI vB bB) :
    EffGo vI bI vB bB :=
  ((fx_iff h1).1 h).2

/-- **Under the fair-exit rule the minority never ends below its value before the bid**: it keeps shares worth `vB`
or sells at `vI`, whichever is more. -/
theorem fx_minority (vI vB : ℝ) : vI ≤ max vB vI := le_max_right _ _

/-- **Every transfer the equal opportunity rule allows is efficient** (private benefits nonnegative, `0 < α ≤ 1`). -/
theorem eor_efficient {α vI bI vB bB : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (hbI : 0 ≤ bI)
    (h : EORGo α vI bI vB bB) : EffGo vI bI vB bB := by
  unfold EORGo at h
  unfold EffGo
  have : bI ≤ bI / α := by
    rw [le_div_iff₀ h0]
    nlinarith
  linarith

/-- **The fair-exit rule allows every transfer the equal opportunity rule allows.** -/
theorem eor_fx {α vI bI vB bB : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (hbI : 0 ≤ bI) (hbB : 0 ≤ bB)
    (h : EORGo α vI bI vB bB) : FXGo α vI bI vB bB := by
  refine (fx_iff h1).2 ⟨?_, eor_efficient h0 h1 hbI h⟩
  unfold EORGo at h
  unfold MRGo
  have h2 : α * (vI + bI / α) ≤ α * (vB + bB) := mul_le_mul_of_nonneg_left h h0.le
  rw [mul_add, mul_div_cancel₀ _ h0.ne'] at h2
  nlinarith

/-- **The market rule allows inefficient transfers.** With `α = 1/2`, `vI = 10`, `bI = 0`, `vB = 8`, `bB = 3/2`, the
block is worth more to the buyer (`5 ≤ 11/2`), but the total falls (`10 > 19/2`). -/
theorem mr_inefficient : MRGo (1 / 2) 10 0 8 (3 / 2) ∧ ¬ EffGo 10 0 8 (3 / 2) := by
  unfold MRGo EffGo
  norm_num

/-- **Under the market rule the minority loses** whenever the buyer makes its shares worth less. -/
theorem mr_minority_loss {vI vB : ℝ} (h : vB < vI) : vB - vI < 0 := by linarith

/-- **The equal opportunity rule blocks efficient transfers.** With `α = 1/2`, `vI = vB = 10`, `bI = 2`, `bB = 3`, the
transfer raises the total (`12 ≤ 13`) and the fair-exit rule allows it, but the control price is too high
(`14 > 13`). -/
theorem eor_blocks_efficient :
    EffGo 10 2 10 3 ∧ FXGo (1 / 2) 10 2 10 3 ∧ ¬ EORGo (1 / 2) 10 2 10 3 := by
  unfold EffGo FXGo EORGo
  norm_num

variable {W : World} {C : Contract W}

/-- **A self-interested manager defends against a bid that would cost it more in private benefits than it gains as a
holder** (I1). -/
theorem selfish_defends {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p g : ℝ}
    (h : Choice C l s b a a' p g) (hb : W.actor b) (hs : C.selfish s b) (hg : 0 < g) : C.act l s b ≠ a' :=
  h.takes hb hs hg

variable {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}

/-- **Defences are rejected in favour of board neutrality (every chooser, given transfers).** Bids are the items:
under neutrality (`lN`) a bid goes ahead exactly when it adds value `v s i`; under defences (`lD`) it goes ahead only
when the manager lets it (`allow`). If the manager stops some bid of positive value somewhere, defences are not
justified. -/
theorem defence_not_justified {lD lN : C.Law} {v : C.State → ι → ℝ} {allow : C.State → ι → Prop}
    (hD : Alloc C G lD I base v fun s i => allow s i ∧ 0 < v s i) (hN : Alloc C G lN I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lN s b)
    (hstop : ∃ s, ∃ i ∈ I, ¬ allow s i ∧ 0 < v s i) (hT : Contract.Transfers C G) (hf : lN ∈ C.feasible) :
    ¬ C.Justified lD := by
  refine Contract.Alloc.not_justified hD hN hout ?_ hT hf
  obtain ⟨s, i, hi, ha, hv⟩ := hstop
  exact ⟨s, i, hi, Or.inr ⟨fun h => ha h.1, hv⟩⟩

/-- **Without dilution or squeeze-out, value-creating bids fail and the law is rejected (every chooser, given
transfers).** Under the free-rider law (`lF`) no bid succeeds (`gh_bid_fails`); under a dilution right (`lR`) a bid
goes ahead exactly when its gain net of the bidder's cost is positive (`dilution_exists_iff`). Where some bid's net
gain is positive, the free-rider law is not justified. -/
theorem freeRider_not_justified {lF lR : C.Law} {v : C.State → ι → ℝ}
    (hF : Alloc C G lF I base v fun _ _ => False) (hR : Alloc C G lR I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lR s b)
    (hgain : ∃ s, ∃ i ∈ I, 0 < v s i) (hT : Contract.Transfers C G) (hf : lR ∈ C.feasible) :
    ¬ C.Justified lF := by
  refine Contract.Alloc.not_justified hF hR hout ?_ hT hf
  obtain ⟨s, i, hi, hv⟩ := hgain
  exact ⟨s, i, hi, Or.inr ⟨not_false, hv⟩⟩

/-- The parameters of a transfer of control in each state: `α`, `vI`, `bI`, `vB`, `bB`. -/
structure Deal where
  α : ℝ
  vI : ℝ
  bI : ℝ
  vB : ℝ
  bB : ℝ

/-- The value a transfer adds to the total: `vB + bB − vI − bI`. -/
def Deal.gain (d : Deal) : ℝ := d.vB + d.bB - d.vI - d.bI

/-- A deal is proper: `0 < α ≤ 1` and private benefits are not negative. -/
def Deal.Proper (d : Deal) : Prop := 0 < d.α ∧ d.α ≤ 1 ∧ 0 ≤ d.bI ∧ 0 ≤ d.bB

/-- A transfer is efficient exactly when its gain is not negative. -/
theorem Deal.effGo_iff (d : Deal) : EffGo d.vI d.bI d.vB d.bB ↔ 0 ≤ d.gain := by
  unfold EffGo Deal.gain
  constructor <;> intro h <;> linarith

/-- **The market rule is rejected in favour of the fair-exit rule (every chooser, given transfers).** The deals of
`I` in each state (`deal s i`) go ahead under the market rule (`lM`) when `MRGo`, under the fair-exit rule (`lX`) when
`FXGo`. If in some state the market rule lets through a deal that lowers the total (a looting buyer), the market rule
is not justified. -/
theorem mr_not_justified {lM lX : C.Law} {deal : C.State → ι → Deal} (hp : ∀ s, ∀ i ∈ I, (deal s i).Proper)
    (hM : Alloc C G lM I base (fun s i => (deal s i).gain)
      fun s i => MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hX : Alloc C G lX I base (fun s i => (deal s i).gain)
      fun s i => FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hout : ∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lX s b)
    (hloot : ∃ s, ∃ i ∈ I, MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧
      (deal s i).gain < 0)
    (hT : Contract.Transfers C G) (hf : lX ∈ C.feasible) : ¬ C.Justified lM := by
  refine Contract.Alloc.not_justified_of hM hX hout (fun s i hi hm hx => ?_) (fun s i hi hx hm => ?_) ?_ hT hf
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

/-- **The equal opportunity rule is rejected in favour of the fair-exit rule (every chooser, given transfers).** If in
some state the equal opportunity rule blocks a deal of positive gain that the fair-exit rule allows, it is not
justified. -/
theorem eor_not_justified {lE lX : C.Law} {deal : C.State → ι → Deal} (hp : ∀ s, ∀ i ∈ I, (deal s i).Proper)
    (hE : Alloc C G lE I base (fun s i => (deal s i).gain)
      fun s i => EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hX : Alloc C G lX I base (fun s i => (deal s i).gain)
      fun s i => FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hout : ∀ s b, b ∉ G → C.welfare lE s b ≤ C.welfare lX s b)
    (hblock : ∃ s, ∃ i ∈ I, FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧
      ¬ EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧ 0 < (deal s i).gain)
    (hT : Contract.Transfers C G) (hf : lX ∈ C.feasible) : ¬ C.Justified lE := by
  refine Contract.Alloc.not_justified_of hE hX hout (fun s i hi he hx => ?_) (fun s i hi hx _ => ?_) ?_ hT hf
  · obtain ⟨h0, h1, hbI, hbB⟩ := hp s i hi
    exact absurd (eor_fx h0 h1 hbI hbB he) hx
  · obtain ⟨-, h1, -, -⟩ := hp s i hi
    exact (Deal.effGo_iff _).1 (fx_efficient h1 hx)
  · obtain ⟨s, i, hi, hx, he, hg⟩ := hblock
    exact ⟨s, i, hi, Or.inr ⟨hx, he, hg⟩⟩

end Takeovers

/-! ## 8. (006.53) Run-prone liabilities outside banks: regulate by function, not form

Any issuer of liabilities redeemable at par on demand, backed by assets that fetch only a share `λ` of par if sold at
once, is a bank in the sense of Diamond and Dybvig, whatever it is called: a bank, a money market fund, a stablecoin
issuer. A par claim backed by assets worth `λ` per unit of par is `Lex.Finance`'s deposit with `c₁ = 1/λ`. Then:
a run is an equilibrium when the liquidation value falls short of what all but one holder are owed
(`run_of_illiquid`, from `Finance.run_best`); full backing by liquid assets (`λ ≥ 1`) makes waiting dominant, so there
is no run (`no_run_of_backed`, from `Finance.wait_dominant`); and whether a run is possible depends on the balance
sheet alone, not on the issuer's kind (`runEq_kind_blind`). A rule by form (only banks are backed or insured) is
evaded under I1 by relabelling (`selfish_relabels`), and leaves the run-prone non-bank's holders exposed: by
`Lex.Finance`'s premise RunRisk, which mentions no form, the form rule is rejected where a function rule (backing, or
capital with a lender of last resort) is feasible (`formRule_not_justified`; every chooser). This is the M36
principle (rules attach to function, not form) applied to finance. -/

section RunProne

/-- The kinds of issuer of demand liabilities. -/
inductive IssuerKind
  | bank
  | moneyFund
  | stablecoin
  | other

/-- An issuer of par liabilities on demand: its kind, the number of holders `N` (each owed `1` at par), the share `lam`
of par its assets fetch if sold at once, and their return `R` if held to the end. -/
structure Issuer where
  kind : IssuerKind
  N : ℝ
  lam : ℝ
  R : ℝ

/-- A run is an equilibrium: when all other holders redeem, a holder who waits gets less than one who redeems (in
`Lex.Finance`'s game, with `c₁ = 1/lam`). -/
def Issuer.RunEq (I : Issuer) : Prop :=
  Finance.late I.N I.R (1 / I.lam) (I.N - 1) < Finance.early I.N (1 / I.lam) I.N

/-- **An illiquid issuer is run-prone, whatever its kind.** If its assets fetch less at once than what all but one
holder are owed (`lam N < N − 1`), a run is an equilibrium. -/
theorem run_of_illiquid (I : Issuer) (hN : 1 < I.N) (hl : 0 < I.lam) (h : I.lam * I.N < I.N - 1) : I.RunEq := by
  refine Finance.run_best hN ?_
  rw [mul_one_div, lt_div_iff₀ hl]
  linarith [mul_comm I.lam I.N]

/-- **Full liquid backing removes the run.** If the assets fetch at least par at once (`lam ≥ 1`) and earn `R > 1`
held to the end, waiting is strictly better than redeeming for a holder who does not need the cash, whatever the
others do. -/
theorem no_run_of_backed (I : Issuer) (hl : 1 ≤ I.lam) (hR : 1 < I.R) {k : ℝ} (hk : 0 ≤ k) (hkN : k + 1 ≤ I.N) :
    Finance.early I.N (1 / I.lam) (k + 1) < Finance.late I.N I.R (1 / I.lam) k :=
  Finance.wait_dominant (by positivity) ((div_le_one (by linarith)).2 hl) hR hk hkN

/-- **Function, not form.** Two issuers with the same balance sheet are alike run-prone or not, whatever their kinds. -/
theorem runEq_kind_blind (I J : Issuer) (hN : I.N = J.N) (hl : I.lam = J.lam) (hR : I.R = J.R) :
    I.RunEq ↔ J.RunEq := by
  unfold Issuer.RunEq
  rw [hN, hl, hR]

variable {W : World} {C : Contract W}

/-- **A rule by form is evaded** (I1): if the unregulated label (`a`) saves an issuer the cost `k > 0` of the rule, a
self-interested issuer does not take the regulated label (`a'`). -/
theorem selfish_relabels {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p k : ℝ}
    (h : Choice C l s b a a' p k) (hb : W.actor b) (hs : C.selfish s b) (hk : 0 < k) : C.act l s b ≠ a' :=
  h.takes hb hs hk

/-- **The rule by form is rejected where the rule by function is feasible (every chooser).** If, under the form rule
`lu`, the holders `G` of a non-bank's run-prone par liabilities face a run in some state, while under the function rule
`lg` they are paid as promised (`Finance.RunRisk`, which names no kind of issuer), the form rule is not justified. -/
theorem formRule_not_justified {G : Finset W.Being} {imp : C.State → W.Being → Prop} {run : C.State → Prop}
    {lu lg : C.Law} {u : ℝ → ℝ} {c₁ c₂ : ℝ} (h : Finance.RunRisk C G imp run lu lg u c₁ c₂) (hu : StrictMono u)
    (h1 : 1 < c₁) (h12 : c₁ ≤ c₂) (hrun : ∃ s, run s) (hG : G.Nonempty) (hlg : lg ∈ C.feasible) :
    ¬ C.Justified lu :=
  h.uninsured_not_justified hu h1 h12 hrun hG hlg

end RunProne

/-! ## 9. (008.27) Cross-border banking: one resolution reaching every part

A bank with parts in several polities is a task that affects beings in all of them. A level of government can handle
a task only if it reaches everyone the task affects (core axiom L1): so no polity alone is able to resolve the bank
(`national_not_able`), and every subsidiary assignment puts its resolution at a level reaching all its parts
(`subsidiary_reaches`). Kept together, the bank is worth `V`; resolved country by country, each host seizes the local
assets, `aH` at home and `aF` abroad. A single procedure adds `V − aH − aF` (`single_procedure_not_justified`, by
`Alloc`), and a sharing rule leaving each polity's creditors at least their local assets exists exactly when the
single procedure adds value (`share_exists_iff`). Under G the home authority may favour its own creditors; a host that
cannot enforce the sharing then ring-fences (`ringfence_under_G`), while an enforceable commitment (a treaty tribunal,
Lex.Treaties) makes cooperation at least as good (`cooperate_enforced`). So: one procedure at the level reaching
all parts, home and host coordinating under a binding sharing rule; ring-fencing as the fallback where cooperation
cannot be enforced. -/

section CrossBorder

variable {W : World} {C : Contract W}

/-- **No polity alone can resolve a bank with parts beyond its reach** (core L1, `able_scope`). -/
theorem national_not_able {j : C.Level} {t : C.Task} {b : W.Being} (hb : b ∈ C.affected t) (hnot : b ∉ C.scope j) :
    ¬ C.able j t :=
  fun h => hnot (C.able_scope j t h hb)

/-- **A subsidiary law gives the resolution to a level reaching every being it affects.** -/
theorem subsidiary_reaches {l : C.Law} (h : C.Subsidiary l) (t : C.Task) : C.affected t ⊆ C.scope (C.assigned l t) :=
  C.able_scope _ _ (h t).1

/-- **A sharing rule exists exactly when the single procedure adds value.** With the going-concern value `V > 0` and
local assets `aH`, `aF`, some share `σ` gives the host's creditors at least `aF` and the home's at least `aH` iff
`aH + aF ≤ V`. -/
theorem share_exists_iff {V aH aF : ℝ} (hV : 0 < V) :
    (∃ σ, aF ≤ σ * V ∧ aH ≤ (1 - σ) * V) ↔ aH + aF ≤ V := by
  constructor
  · rintro ⟨σ, h1, h2⟩
    linarith
  · intro h
    refine ⟨aF / V, by rw [div_mul_cancel₀ _ hV.ne'], ?_⟩
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hV.ne']
    linarith

/-- **Under G a host that cannot enforce the sharing ring-fences.** If the home authority is bad with chance `π > 0`
and then leaves the host's creditors `x < aF`, a sharing rule worth exactly `aF` to them when honoured is worth less
than ring-fencing in expectation. -/
theorem ringfence_under_G {π aF x : ℝ} (hπ : 0 < π) (hx : x < aF) : (1 - π) * aF + π * x < aF := by
  nlinarith

/-- **An enforceable commitment makes cooperation at least as good.** If the sharing is honoured whatever the home
authority is (a tribunal enforces it), cooperating gives the host's creditors `σ V`, at least `aF` under the rule. -/
theorem cooperate_enforced {π σ V aF : ℝ} (h : aF ≤ σ * V) : aF ≤ (1 - π) * (σ * V) + π * (σ * V) := by
  linarith

variable {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}

/-- **Territorial resolution is rejected where a single procedure is feasible (every chooser, given transfers).** The
banks are the items: under territorial resolution (`lT`) no going concern is kept; under a single procedure (`lS`) it
is kept exactly when it adds value, `V − aH − aF > 0`. If it adds value for some bank in some state, territorial
resolution is not justified. -/
theorem single_procedure_not_justified {lT lS : C.Law} {v : C.State → ι → ℝ}
    (hTr : Alloc C G lT I base v fun _ _ => False) (hS : Alloc C G lS I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lS s b) (hgain : ∃ s, ∃ i ∈ I, 0 < v s i)
    (hT : Contract.Transfers C G) (hf : lS ∈ C.feasible) : ¬ C.Justified lT := by
  refine Contract.Alloc.not_justified hTr hS hout ?_ hT hf
  obtain ⟨s, i, hi, hv⟩ := hgain
  exact ⟨s, i, hi, Or.inr ⟨not_false, hv⟩⟩

end CrossBorder

/-! ## 10. Models: the premises are consistent with every axiom, G3 included, and needed

Every model is a contract over `Finance.Models.world` (three individuals of the present generation on Earth, all of
them actors and parties), built with `Lex.Insolvency`'s builders: three equally likely states, one bad actor in each,
so that bad actors are a minority (G3, `Insolvency.Models.mk3u_badMinority`). `mkT` adds every budget-balanced scheme
of transfers to two base laws, so that the one transfers premise holds (`Insolvency.Models.mkT_transfers`). Every
result of sections 2–9 that rejects a law by the veil passes through `Waste` or the core's regressive moves; that
transfers are needed for the every-chooser form of `Waste` is `Insolvency.Models.transfers_needed`. -/

namespace Models

open Insolvency.Models (B mk3u mkT mkT_transfers mkT_zero_feasible mk3u_badMinority TLaw)

/-- An item that goes ahead adds its value. -/
theorem gated_pos {p : Prop} {x : ℝ} (h : p) : gated p x = x := by
  simp [gated, h]

/-- An item that does not go ahead adds nothing. -/
theorem gated_neg {p : Prop} {x : ℝ} (h : ¬ p) : gated p x = 0 := by
  simp [gated, h]

/-! ### Model AL: an allocation that errs, rejected (sections 1, 2, 7, 9) -/

/-- The value of the one item (an issue, a bid, a going concern) in model AL: `3` in state `0`, `−3` in state `1`,
`0` in state `2`. -/
noncomputable def vA : Fin 3 → Unit → ℝ := fun s _ => if s = 0 then 3 else if s = 1 then -3 else 0

/-- The base of model AL. Under the efficient rule (`true`) the item goes ahead in state `0` and adds `3` to being
`0`; under the erring rule (`false`) it goes ahead in state `1` only and costs being `0` three units there. -/
noncomputable def baseA : Bool → Fin 3 → B → ℝ
  | true, s, b => if s = 0 ∧ b = 0 then 13 else 10
  | false, s, b => if s = 1 ∧ b = 0 then 7 else 10

/-- **Model AL: allocations, with transfers and G3; the erring rule is rejected.** -/
theorem alloc_consistent :
    Alloc (mkT baseA) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) vA (fun s _ => s = 1) ∧
    Alloc (mkT baseA) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vA
      (fun s i => 0 < vA s i) ∧
    Contract.Transfers (mkT baseA) Finset.univ ∧ ¬ (mkT baseA).Justified (false, 0) ∧ BadMinority (mkT baseA) := by
  have hX : Alloc (mkT baseA) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) vA
      (fun s _ => s = 1) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseA false s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated (s = 1) (vA s i)
    fin_cases s <;> simp +decide [baseA, vA, gated, Fin.sum_univ_three] <;> norm_num
  have hE : Alloc (mkT baseA) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vA
      (fun s i => 0 < vA s i) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseA true s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated (0 < vA s i) (vA s i)
    fin_cases s <;> simp +decide [baseA, vA, gated, Fin.sum_univ_three] <;> norm_num
  refine ⟨hX, hE, mkT_transfers baseA, ?_, mk3u_badMinority⟩
  exact Contract.Alloc.not_justified hX hE (fun _ b hb => absurd (Finset.mem_univ b) hb)
    ⟨1, (), Finset.mem_univ _, Or.inl ⟨rfl, by norm_num [vA]⟩⟩ (mkT_transfers baseA) (mkT_zero_feasible baseA true)

/-- The base of model AL₀: both rules give everyone `10` in every state (no error). -/
noncomputable def baseA0 : Bool → Fin 3 → B → ℝ := fun _ _ _ => 10

/-- **The error is needed** (that the rule lets through an item of negative value or stops one of positive value
somewhere). In model AL₀ both rules are allocations of the same items, the transfers premise and G3 hold, the items
are worth nothing, and the rule rejected in model AL is justified, against every feasible law, transfers included. -/
theorem alloc_needed :
    Alloc (mkT baseA0) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) (fun _ _ => 0)
      (fun s _ => s = 1) ∧
    Contract.Transfers (mkT baseA0) Finset.univ ∧ (mkT baseA0).Justified (false, 0) ∧ BadMinority (mkT baseA0) := by
  have hX : Alloc (mkT baseA0) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) (fun _ _ => 0)
      (fun s _ => s = 1) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseA0 false s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated (s = 1) ((fun _ _ => (0 : ℝ)) s i)
    simp only [baseA0, gated]
    simp
    norm_num
  refine ⟨hX, mkT_transfers baseA0, ⟨mkT_zero_feasible baseA0 false, fun l' hl' => ?_⟩, mk3u_badMinority⟩
  by_cases hneg : ∃ s b, l'.2 s b < 0
  · obtain ⟨s, b, hsb⟩ := hneg
    refine Contract.not_superior_of_floor (t := 10) (fun s b => ?_) ⟨s, b, ?_⟩
    · show (10 : ℝ) ≤ baseA0 false s b + (0 : Fin 3 → B → ℝ) s b
      simp [baseA0]
    · show baseA0 l'.1 s b + l'.2 s b < 10
      simp only [baseA0]
      linarith
  · push Not at hneg
    have hz : ∀ s b, l'.2 s b = 0 := fun s b =>
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hneg s b).1 (hl' s) b (Finset.mem_univ b)
    refine Contract.not_superior_of_le fun s b => ?_
    show baseA0 l'.1 s b + l'.2 s b ≤ baseA0 false s b + (0 : Fin 3 → B → ℝ) s b
    simp [baseA0, hz s b]

/-! ### Model IT: insider trading as a regressive transfer (section 4) -/

/-- Welfare in model IT. Being `0` is an insider, being `1` an outsider who trades when a need strikes (it is worse
off), being `2` is not in the market. Under the ban (`true`) they get `6`, `4` and `5` in every state. Allowing insider
trading (`false`), in state `0` the insider gains `2` from the outsider, whose loss is the same `2`; nothing changes in
the other states. -/
noncomputable def wIT : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 0 then 6 else if b = 1 then 4 else 5
  | false, s, b => if s = 0 then (if b = 0 then 8 else if b = 1 then 2 else 5)
      else (if b = 0 then 6 else if b = 1 then 4 else 5)

/-- **Model IT.** -/
noncomputable abbrev cIT : Contract Finance.Models.world := mk3u Bool Set.univ wIT

/-- **Premise IT is consistent, with G3; allowing insider trading is rejected and the ban is justified.** -/
theorem insider_consistent : Contract.RegressiveTransfer cIT Finset.univ false true 5 ∧ ¬ cIT.Justified false ∧
    cIT.Justified true ∧ BadMinority cIT := by
  have hIT : Contract.RegressiveTransfer cIT Finset.univ false true 5 := by
    refine ⟨fun s b => ?_, fun _ b hb => absurd (Finset.mem_univ b) hb, fun s => ?_, ⟨0, 1, ?_⟩⟩
    · show Contract.Sorted 5 (wIT false s b) (wIT true s b)
      unfold Contract.Sorted
      fin_cases s <;> fin_cases b <;> norm_num [wIT]
    · show ∑ b, (1 : ℝ) * (wIT false s b - wIT true s b) ≤ 0
      fin_cases s <;> norm_num [wIT, Fin.sum_univ_three]
    · show wIT false 0 1 < wIT true 0 1
      norm_num [wIT]
  refine ⟨hIT, hIT.not_justified (Set.mem_univ _), ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk3u_badMinority⟩
  cases l'
  · exact Contract.superior_asymm hIT.superior
  · exact Contract.superior_irrefl _

/-- Welfare in model IT₀ (Manne's case). As model IT, but allowing insider trading also makes prices more informative,
so in state `0` the outsider loses only `1` while the insider gains `2`: a net gain. -/
noncomputable def wIT0 : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 0 then 6 else if b = 1 then 4 else 5
  | false, s, b => if s = 0 then (if b = 0 then 8 else if b = 1 then 3 else 5)
      else (if b = 0 then 6 else if b = 1 then 4 else 5)

/-- **Model IT₀.** -/
noncomputable abbrev cIT0 : Contract Finance.Models.world := mk3u Bool Set.univ wIT0

/-- **The zero-sum clause is needed: with a net gain the choosers split.** In model IT₀ the move is still regressive
at `5` and G3 holds, but its net gain is positive; then both laws are justified: the utilitarian prefers allowing
insider trading, the cautious chooser the ban. The ban is then a DEFAULT below the veil, not a theorem. -/
theorem insider_split : Contract.Regressive cIT0 false true 5 ∧
    (∑ b, cIT0.chance b * (cIT0.welfare false 0 b - cIT0.welfare true 0 b)) = 1 ∧
    cIT0.Justified false ∧ cIT0.Justified true ∧ BadMinority cIT0 := by
  have hW : Waste cIT0 Finset.univ true false := by
    refine ⟨fun _ b hb => absurd (Finset.mem_univ b) hb, fun s => ?_, ⟨0, ?_⟩⟩
    · show ∑ b, wIT0 true s b ≤ ∑ b, wIT0 false s b
      fin_cases s <;> norm_num [wIT0, Fin.sum_univ_three]
    · show ∑ b, wIT0 true 0 b < ∑ b, wIT0 false 0 b
      simp [wIT0, Fin.sum_univ_three]
      norm_num
  refine ⟨fun s b => ?_, ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mk3u_badMinority⟩
  · show Contract.Sorted 5 (wIT0 false s b) (wIT0 true s b)
    unfold Contract.Sorted
    fin_cases s <;> fin_cases b <;> norm_num [wIT0]
  · show ∑ b, (1 : ℝ) * (wIT0 false 0 b - wIT0 true 0 b) = 1
    simp [wIT0, Fin.sum_univ_three]
    norm_num
  · cases l'
    · exact Contract.superior_irrefl _
    · exact hW.not_superior (w0 := 1) fun _ _ => rfl
  · cases l'
    · refine Contract.not_superior_of_floor (t := 4) (fun s b => ?_) ⟨0, 1, ?_⟩
      · show (4 : ℝ) ≤ wIT0 true s b
        fin_cases b <;> norm_num [wIT0]
      · show wIT0 false 0 1 < 4
        norm_num [wIT0]
    · exact Contract.superior_irrefl _

/-! ### Models MB and EO: the market rule and the equal opportunity rule against fair exit (section 7) -/

/-- The looting deal: `α = 1/2`, `vI = 10`, `bI = 0`, `vB = 8`, `bB = 3/2` (`mr_inefficient`). -/
noncomputable def dLoot : Deal := ⟨1 / 2, 10, 0, 8, 3 / 2⟩

/-- The blocked deal: `α = 1/2`, `vI = vB = 10`, `bI = 2`, `bB = 3` (`eor_blocks_efficient`). -/
noncomputable def dBlock : Deal := ⟨1 / 2, 10, 2, 10, 3⟩

/-- The base of model MB. Under fair exit (`true`) the looting deal never happens: everyone gets `10`. Under the
market rule (`false`) it happens in every state: the buyer (being `1`) gains `1/2`, the minority (being `2`) loses
`1`. -/
noncomputable def baseMB : Bool → Fin 3 → B → ℝ
  | true, _, _ => 10
  | false, _, b => if b = 1 then 21 / 2 else if b = 2 then 9 else 10

/-- **The premises of `mr_not_justified` are consistent, with transfers and G3, and the market rule is rejected in a
model.** -/
theorem mb_consistent :
    Alloc (mkT baseMB) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun _ _ => dLoot.gain) (fun _ _ => MRGo dLoot.α dLoot.vI dLoot.bI dLoot.vB dLoot.bB) ∧
    Alloc (mkT baseMB) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun _ _ => dLoot.gain) (fun _ _ => FXGo dLoot.α dLoot.vI dLoot.bI dLoot.vB dLoot.bB) ∧
    dLoot.Proper ∧ ¬ (mkT baseMB).Justified (false, 0) ∧ BadMinority (mkT baseMB) := by
  have hm : MRGo dLoot.α dLoot.vI dLoot.bI dLoot.vB dLoot.bB := mr_inefficient.1
  have hx : ¬ FXGo dLoot.α dLoot.vI dLoot.bI dLoot.vB dLoot.bB := fun h =>
    mr_inefficient.2 (fx_efficient (by norm_num [dLoot]) h)
  have hg : dLoot.gain = -1 / 2 := by norm_num [Deal.gain, dLoot]
  have hp : dLoot.Proper := by norm_num [Deal.Proper, dLoot]
  have hM : Alloc (mkT baseMB) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun _ _ => dLoot.gain) (fun _ _ => MRGo dLoot.α dLoot.vI dLoot.bI dLoot.vB dLoot.bB) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseMB false s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated (MRGo dLoot.α dLoot.vI dLoot.bI dLoot.vB dLoot.bB) dLoot.gain
    rw [gated_pos hm, hg]
    simp [baseMB, Fin.sum_univ_three]
    norm_num
  have hX : Alloc (mkT baseMB) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun _ _ => dLoot.gain) (fun _ _ => FXGo dLoot.α dLoot.vI dLoot.bI dLoot.vB dLoot.bB) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseMB true s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated (FXGo dLoot.α dLoot.vI dLoot.bI dLoot.vB dLoot.bB) dLoot.gain
    rw [gated_neg hx]
    simp [baseMB]
    norm_num
  refine ⟨hM, hX, hp, ?_, mk3u_badMinority⟩
  exact mr_not_justified (deal := fun _ _ => dLoot) (fun _ _ _ => hp) hM hX
    (fun _ b hb => absurd (Finset.mem_univ b) hb) ⟨0, (), Finset.mem_univ _, hm, by rw [hg]; norm_num⟩
    (mkT_transfers baseMB) (mkT_zero_feasible baseMB true)

/-- The base of model EO. Under the equal opportunity rule (`false`) the efficient deal is blocked: everyone gets
`10`. Under fair exit (`true`) it goes ahead in every state and the buyer (being `1`) gains the whole `1`. -/
noncomputable def baseEO : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 1 then 11 else 10
  | false, _, _ => 10

/-- **The premises of `eor_not_justified` are consistent, with transfers and G3, and the equal opportunity rule is
rejected in a model.** -/
theorem eo_consistent :
    Alloc (mkT baseEO) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun _ _ => dBlock.gain) (fun _ _ => EORGo dBlock.α dBlock.vI dBlock.bI dBlock.vB dBlock.bB) ∧
    Alloc (mkT baseEO) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun _ _ => dBlock.gain) (fun _ _ => FXGo dBlock.α dBlock.vI dBlock.bI dBlock.vB dBlock.bB) ∧
    dBlock.Proper ∧ ¬ (mkT baseEO).Justified (false, 0) ∧ BadMinority (mkT baseEO) := by
  have he : ¬ EORGo dBlock.α dBlock.vI dBlock.bI dBlock.vB dBlock.bB := eor_blocks_efficient.2.2
  have hx : FXGo dBlock.α dBlock.vI dBlock.bI dBlock.vB dBlock.bB := eor_blocks_efficient.2.1
  have hg : dBlock.gain = 1 := by norm_num [Deal.gain, dBlock]
  have hp : dBlock.Proper := by norm_num [Deal.Proper, dBlock]
  have hE : Alloc (mkT baseEO) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun _ _ => dBlock.gain) (fun _ _ => EORGo dBlock.α dBlock.vI dBlock.bI dBlock.vB dBlock.bB) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseEO false s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit),
        gated (EORGo dBlock.α dBlock.vI dBlock.bI dBlock.vB dBlock.bB) dBlock.gain
    rw [gated_neg he]
    simp [baseEO]
    norm_num
  have hX : Alloc (mkT baseEO) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun _ _ => dBlock.gain) (fun _ _ => FXGo dBlock.α dBlock.vI dBlock.bI dBlock.vB dBlock.bB) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseEO true s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit),
        gated (FXGo dBlock.α dBlock.vI dBlock.bI dBlock.vB dBlock.bB) dBlock.gain
    rw [gated_pos hx, hg]
    simp [baseEO, Fin.sum_univ_three]
    norm_num
  refine ⟨hE, hX, hp, ?_, mk3u_badMinority⟩
  exact eor_not_justified (deal := fun _ _ => dBlock) (fun _ _ _ => hp) hE hX
    (fun _ b hb => absurd (Finset.mem_univ b) hb) ⟨0, (), Finset.mem_univ _, hx, he, by rw [hg]; norm_num⟩
    (mkT_transfers baseEO) (mkT_zero_feasible baseEO true)

/-! ### Run-prone issuers in numbers (section 8) -/

/-- **A stablecoin and a bank with the same balance sheet are alike run-prone.** Ten holders, assets that fetch
`4/5` of par at once and `3/2` held to the end: a run is an equilibrium for both, whatever they are called. -/
theorem stablecoin_runs :
    (Issuer.mk .stablecoin 10 (4 / 5) (3 / 2)).RunEq ∧ (Issuer.mk .bank 10 (4 / 5) (3 / 2)).RunEq := by
  have h := run_of_illiquid (Issuer.mk .stablecoin 10 (4 / 5) (3 / 2)) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h, (runEq_kind_blind _ _ rfl rfl rfl).1 h⟩

/-- **The same stablecoin, fully backed, has no run**: with assets fetching par at once, waiting beats redeeming for
every holder who does not need the cash, whatever the others do. -/
theorem backed_no_run {k : ℝ} (hk : 0 ≤ k) (hkN : k + 1 ≤ 10) :
    Finance.early 10 (1 / 1) (k + 1) < Finance.late 10 (3 / 2) (1 / 1) k :=
  no_run_of_backed (Issuer.mk .stablecoin 10 1 (3 / 2)) le_rfl (by norm_num) hk hkN

end Models

/-! ## Names moved to the core (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias gated := Contract.gated
@[deprecated (since := "2026-12-11")] alias gated_le := Contract.gated_le
@[deprecated (since := "2026-12-11")] alias gated_lt := Contract.gated_lt
@[deprecated (since := "2026-12-11")] alias Alloc := Contract.Alloc
@[deprecated (since := "2026-12-11")] alias Alloc.waste_of := Contract.Alloc.waste_of
@[deprecated (since := "2026-12-11")] alias Alloc.not_justified_of := Contract.Alloc.not_justified_of
@[deprecated (since := "2026-12-11")] alias Alloc.not_superior_of := Contract.Alloc.not_superior_of
@[deprecated (since := "2026-12-11")] alias Alloc.waste := Contract.Alloc.waste
@[deprecated (since := "2026-12-11")] alias Alloc.not_justified := Contract.Alloc.not_justified
@[deprecated (since := "2026-12-11")] alias Alloc.total_eq_of_agree := Contract.Alloc.total_eq_of_agree
@[deprecated (since := "2026-12-11")] alias netGain_nonpos := Contract.netGain_nonpos
@[deprecated (since := "2026-12-11")] alias InsiderTrades := Contract.RegressiveTransfer
@[deprecated (since := "2026-12-11")] alias InsiderTrades.superior := Contract.RegressiveTransfer.superior
@[deprecated (since := "2026-12-11")] alias InsiderTrades.not_justified := Contract.RegressiveTransfer.not_justified

end Lex.Securities
