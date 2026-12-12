/-
Lex.Contracts: contract law (the civil-law chapter).

Premises: the veil (`Contract.Justified`, the one normative axiom); G (some actors are bad, they cannot be told
apart ex ante, and each is bad with the same chance); I (I1: a self-interested actor takes its best response; I2:
actors are mostly self-interested). The paternalism rules: no hard paternalism over competent
beings; contracts that surrender liberty irreversibly are not enforced (`Contract.NoSurrenderEnforced`: only
an irreversible surrender goes unenforced; a reversible commitment, exit with damages, may be enforced), and
non-enforcement is not coercion; restricting manipulation by others is protection.

**What is derived** (every chooser unless marked).

(a) Enforcement.
- The clean game. `breach_pays` and `spe_no_enforcement`: without enforcement the trust game has exactly one
  subgame-perfect equilibrium, "no trust, breach", so there is no trade. `spe_enforced`: with damages above the
  seller's cost plus any malice gain, the only equilibrium is "trust, perform", the efficient trade. `spe_totals`.
- In the axiom system. `seller_breaches` (I1, I2): a self-interested seller that owes no damages does not perform,
  and there is a state in which it is self-interested. Under the premise `Trade`: `Trade.no_trade` (no damages, no
  trade, in every state), `Trade.restitution`, `Trade.deterred`.
- The veil. `enforcement_paretoBetter` and `not_justified_no_enforcement`: enforcing promises at least by
  restitution is better for some being and worse for none than not enforcing them, whatever the bad sellers' malice.
  Under G the buyer cannot tell the sellers apart, and G2 gives a state with a good seller.
  `enforcement_paretoBetter_expectation`: enforcement by expectation damages beats non-enforcement too, if malice
  feeds on harm (`expectation_deters`). Under G, `expectation_paretoBetter_restitution`: expectation damages beat
  restitution, because restitution leaves the victim of a breach harmed, which a bad seller enjoys, while expectation
  damages leave no harm.
(b) Remedies.
- Clean. `performs_iff` and `efficient_breach`: under expectation damages the seller breaches exactly when its cost
  exceeds the buyer's value. `pair_le_max`, `joint_le_expectation`. `expectation_unique`: expectation damages are the
  only damages measure that gives the efficient decision for every cost. `reliance_fails`, `no_damages_fails` and
  `specific_fails`: each of the other remedies fails in some case.
- The veil. `expectation_paretoBetter_specific`: expectation damages beat specific performance without renegotiation
  (no further premise). `remedy_not_justified` and `justified_remedy_efficient`: where the parties can share a gain
  (`Compensable`), every chooser rejects each remedy that misallocates in some state, and every justified remedy
  breaches as expectation damages do; `justified_remedy_efficient_of_transfers` gets the compensation from the one
  transfers premise (`compensable_of_transfers`). `expectation_not_beaten` (UTILITARIAN ONLY, without compensation): no remedy
  that misallocates is superior to expectation damages, when buyer and seller have equal standing.
(c) Consent defects.
- Clean. `fraud`, `duress`, and `fraud_unravels`: enforcing fraud can make honest trade collapse, and voidability
  never makes the buyer worse off.
- The veil. `ConsentDefect.prefers`: every chooser weakly prefers voidability, given equal standing.
  `ConsentDefect.superior` and `ConsentDefect.not_justified`: if the defect costs anything, voidability is superior,
  and enforcing contracts induced by fraud or duress is not justified. G2 supplies the state in which the
  perpetrator is bad.
(d) Standard terms.
- Clean. `informed_agree`: informed parties agree on a term exactly when it gains the drafter at least what it costs
  the reader. `termGain_le_veil`, `enforce_all_loses`, `enforce_none_loses`. The lemons result, restated for hidden
  terms: `terms_unravel`, `terms_trade_iff`, `terms_restored`.
- The veil. `ExploitativeTerm.superior` and `ExploitativeTerm.not_justified`: enforcing unread exploitative terms is
  rejected, given equal standing and that the term does not make the reader the richer. `efficientTerm_paretoBetter`:
  refusing efficient terms whose gain the price shares is rejected.
(e) Contracts that surrender liberty.
- `Surrender.paretoBetter` and `Surrender.not_justified`: compelled performance of a surrender is beaten by exit with
  expectation damages wherever exit is efficient in some state; G supplies such a state, in which a bad counterparty
  abuses the bound being. `holdout`: renegotiation does not rescue compelled performance, because a bad counterparty
  holds out.
- `Surrender.freer`: not enforcing the surrender curtails no liberty, so non-enforcement is not coercion.
  `Surrender.breaks_rule`: compelled performance breaks the rule when the surrender is irreversible.
  `Surrender.reversible_ok`, `Surrender.exit_justifiedWithin`: a law that enforces only reversible commitments (exit
  with expectation damages) meets the rule, and if justified is chosen within it, so ordinary contracts enforced by
  damages remain enforceable. (Core: `justifiedWithin_of_justified`, `not_freestJustified_of_freer`,
  `freestJustified_of_free`.)

**Premises introduced** (each a `structure … : Prop`, a `def … : Prop`, or a hypothesis):
- `Trade` (the play of (a): I1 for the seller, and I1 ex ante for the buyer under G2): consistent
  (`Small.trust_trade`). That malice feeds on harm (`hharm`) is needed for expectation damages
  (`Small.trust_world_malice`) and consistent (`Small.trust_world`).
- `Plays` and `ExpectationPlays` (the play of (b)): consistent (`Small.rem_expectation`, `Small.rem_restitution`,
  `Small.rem_specific`).
- `Compensable` (the pair can share a gain: TU for two beings; the core's `Contract.Compensable`, which follows from the
  one transfers premise `Contract.Transfers C {bu, se}`, `compensable_of_transfers`): needed
  (`Small.remedies_without_compensation`) and consistent (`Small.remedies_with_compensation`).
- Equal standing of the two parties (`C.chance x = C.chance y`): derived for two individuals (`chance_eq_of_human`).
- `ConsentDefect`: consistent (`Small.fraud_world`).
- `ExploitativeTerm`: consistent (`Small.terms_world`); its field `weaker` is needed (`Small.terms_weaker_needed`).
- `Surrender`: consistent (`Small.sur_premise`).

**Not derivable, with the suggested priority rules.**
1. Without compensation the choosers disagree on the default remedy (`Small.remedies_without_compensation`: the
   utilitarian chooses expectation damages, `min (·, 0)` chooses restitution). Suggested: a tie-break below the veil
   (`JustifiedTieBreak`), with expectation damages as the default remedy. Reason: they are the utilitarian's choice,
   and every chooser's once price and insurance can share the risk (`justified_remedy_efficient`); parties may
   contract around a default.
2. Where a surrender is irreversible (the being has no exit it can use), neither the veil
   (`Small.irreversible_world`) nor the cascade's freedom step, in its strict form
   (`Small.irreversible_weighedStrict`; the weak form too, `Small.irreversible_weighed`), decides between compelled
   performance and non-enforcement. The rule ABOVE the veil, `JustifiedWithin {l | NoSurrenderEnforced C bySurrender
   irreversible l}` (adopted: no enforced irreversible surrender). Non-enforcement is then the freest
   justified law. It curtails no liberty and never blocks an ordinary contract (`Surrender.reversible_ok`).
3. Whether exiting a contract that surrenders liberty owes expectation damages or nothing: both are justified
   (`Small.surrender_world`). This is left to the legislator.

Restated here because this module may import only `Lex.Axioms`: `Small.mk` (from `Lex.Freedom`) and the lemons result
(from `Lex.MarketFailures`). The tools once restated here (`chooser_incr`, the pair tools, `exists_selfish`,
`NoSurrenderEnforced`, ...) are the core's (§0). Every small world satisfies every axiom of `Lex.Axioms`
by construction (`Small.mk`).
-/
import Lex.Axioms

open Finset Filter

namespace Lex.Contracts

open Contract (PairNoBetter prefers_of_pair value_id_lt_of_total superior_of_pair not_superior_of_lt act_ne_of_lt
  exists_selfish exists_good exists_bad Compensable Transfers NoSurrenderEnforced justifiedWithin_of_justified
  not_freestJustified_of_freer freestJustified_of_free)

/-! ## 0. Tools: moved to the core

All in namespace `Lex.Contract`: `chooser_incr`, `spread_le`, `sum_pair_le`, `sum_pair_lt`; the pair tools
`PairNoBetter` (with `.phi`, `.total`), `eventually_mem_pair`, `prefers_of_pair`, `value_id_lt_of_total`,
`superior_of_pair`; `not_superior_of_lt` (was `not_superior_of_value_lt`); `copies_human`, `chance_eq_of_single`,
`chance_eq_of_human`; `act_ne_of_lt` (I1 at work), `exists_selfish` (I2 at work), `exists_good`, `exists_bad` (G2 at
work); `Compensable` (§2), which follows from the one transfers premise (`Transfers.compensable`,
`compensable_of_transfers`); `NoSurrenderEnforced`, now with "irreversible" (§5), `justifiedWithin_of_justified`,
`not_freestJustified_of_freer`, `freestJustified_of_free`. -/

/-! ## 1. (a) Enforcement: the sequential trust game -/

section TrustGame

/-- **The seller's payoff by its own lights**, once the buyer has paid the price `p` (`true`: perform, `false`:
breach). Performing costs it `c`; breaching costs it the damages `D` the law makes it pay the buyer, and brings a bad
seller its malice gain `μ` (zero for a good seller). With no enforcement, `D = 0`. -/
def sellerPay (p c D μ : ℝ) : Bool → ℝ
  | true => p - c
  | false => p - D + μ

/-- **The buyer's welfare** (first argument: does it trust; second: does the seller perform). If it trusts it pays
`p` first, and gets `v` if the seller performs and the damages `D` if not; if it does not trust, nothing happens. -/
def buyerPay (v p D : ℝ) : Bool → Bool → ℝ
  | true, true => v - p
  | true, false => D - p
  | false, _ => 0

/-- **The seller's welfare**, what the veil counts: its malice gain is left out (adopted: malice is not counted). -/
def sellerWelfare (p c D : ℝ) : Bool → Bool → ℝ
  | true, true => p - c
  | true, false => p - D
  | false, _ => 0

/-- **A subgame-perfect equilibrium of the trust game** (one seller type): after trust the seller's choice is a best
response by its own payoff (I1), and the buyer's choice is a best response to it. -/
def SPE (v p c D μ : ℝ) (trust perform : Bool) : Prop :=
  (∀ q, sellerPay p c D μ q ≤ sellerPay p c D μ perform) ∧
    ∀ t, buyerPay v p D t perform ≤ buyerPay v p D trust perform

/-- **(a) Without enforcement a self-interested seller breaches.** Once paid, breaching brings it `p + μ`,
performing `p - c`: with a positive cost, breach pays strictly more, for a good seller and a bad one alike. -/
theorem breach_pays {p c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) : sellerPay p c 0 μ true < sellerPay p c 0 μ false := by
  simp only [sellerPay]
  linarith

/-- **(a) Backward induction without enforcement: no trade.** If performing costs the seller something (`0 < c`)
and the buyer must pay first (`0 < p`), the trust game without enforcement has exactly one subgame-perfect
equilibrium: the seller would breach, so the buyer does not trust. The gains from trade are lost. -/
theorem spe_no_enforcement {v p c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (hp : 0 < p) (t q : Bool) :
    SPE v p c 0 μ t q ↔ t = false ∧ q = false := by
  constructor
  · rintro ⟨hs, hb⟩
    have hq : q = false := by
      cases q
      · rfl
      · have := hs false
        simp only [sellerPay] at this
        linarith
    subst hq
    refine ⟨?_, rfl⟩
    cases t
    · rfl
    · have := hb false
      simp only [buyerPay] at this
      linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun q => ?_, fun t => ?_⟩
    · cases q <;> simp only [sellerPay] <;> linarith
    · cases t <;> simp only [buyerPay] <;> linarith

/-- **(a) With enforcement the efficient trade is the equilibrium.** If the damages a breaching seller owes exceed
its cost of performing plus any malice gain (`c + μ < D`), and the trade is worth more to the buyer than the price
(`p < v`), the trust game has exactly one subgame-perfect equilibrium: the buyer trusts and the seller performs. -/
theorem spe_enforced {v p c D μ : ℝ} (hD : c + μ < D) (hv : p < v) (t q : Bool) :
    SPE v p c D μ t q ↔ t = true ∧ q = true := by
  constructor
  · rintro ⟨hs, hb⟩
    have hq : q = true := by
      cases q
      · have := hs true
        simp only [sellerPay] at this
        linarith
      · rfl
    subst hq
    refine ⟨?_, rfl⟩
    cases t
    · have := hb true
      simp only [buyerPay] at this
      linarith
    · rfl
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun q => ?_, fun t => ?_⟩
    · cases q <;> simp only [sellerPay] <;> linarith
    · cases t <;> simp only [buyerPay] <;> linarith

/-- **(a) What the two equilibria give the pair.** Without enforcement the pair gets nothing; with enforcement it
gets the gains from trade `v - c`. -/
theorem spe_totals (v p c D : ℝ) :
    buyerPay v p 0 false false + sellerWelfare p c 0 false false = 0 ∧
      buyerPay v p D true true + sellerWelfare p c D true true = v - c := by
  simp only [buyerPay, sellerWelfare]
  constructor <;> ring

variable {W : World} {C : Contract W}

/-- **(a) I1 and I2 in the axiom system: without enforcement a self-interested seller does not perform.** If, under
the law `l`, performing (`perf`) brings the seller `p - c` and breaching (`brch`) `p + μ s` with `c > 0` and
`μ ≥ 0` (no damages), then in every state in which it follows its self-interest it does not perform, and by I2 there
is such a state. -/
theorem seller_breaches {l : C.Law} {se : W.Being} (hse : W.actor se) {perf brch : C.Action} {p c : ℝ}
    {μ : C.State → ℝ} (hperf : ∀ s, C.payoffIf l s se perf = p - c)
    (hbrch : ∀ s, C.payoffIf l s se brch = p + μ s) (hc : 0 < c) (hμ : ∀ s, 0 ≤ μ s) :
    (∀ s, C.selfish s se → C.act l s se ≠ perf) ∧ ∃ s, C.act l s se ≠ perf := by
  have h : ∀ s, C.selfish s se → C.act l s se ≠ perf := fun s hs =>
    act_ne_of_lt hse hs (a' := brch) (by rw [hperf, hbrch]; linarith [hμ s])
  obtain ⟨s, hs⟩ := exists_selfish (C := C) hse
  exact ⟨h, s, h s hs⟩

/-- **Premise: the trade of (a), played as I1 says.** Under the law `l`, a buyer `bu` and a seller `se` can trade:
the seller can deliver, at cost `c`, what is worth `v` to the buyer, for a price `p` the buyer pays first. A seller
that breaches owes the buyer the damages `dmg l`; `μ l s` is the seller's malice gain from breaching under `l` in the
state `s` (malice is what a bad actor gains from harming others, so it may depend on how much the law leaves the
buyer harmed). The seller's choice `perf l s` is its best response by its own payoff (I1). The buyer's choice
`trust l` is its best response ex ante, by its expected payoff, since it cannot tell whether the seller is bad (G2).
The two beings' welfare under `l` is what that play gives them. -/
structure Trade (C : Contract W) (bu se : W.Being) (v p c : ℝ) (dmg : C.Law → ℝ) (μ : C.Law → C.State → ℝ)
    (trust : C.Law → Bool) (perf : C.Law → C.State → Bool) (l : C.Law) : Prop where
  seller_best : ∀ s q, sellerPay p c (dmg l) (μ l s) q ≤ sellerPay p c (dmg l) (μ l s) (perf l s)
  buyer_best : ∀ t, ∑ s ∈ C.states, C.prob s * buyerPay v p (dmg l) t (perf l s) ≤
    ∑ s ∈ C.states, C.prob s * buyerPay v p (dmg l) (trust l) (perf l s)
  welfare_bu : ∀ s, C.welfare l s bu = buyerPay v p (dmg l) (trust l) (perf l s)
  welfare_se : ∀ s, C.welfare l s se = sellerWelfare p c (dmg l) (trust l) (perf l s)

variable {bu se : W.Being} {v p c : ℝ} {dmg : C.Law → ℝ} {μ : C.Law → C.State → ℝ} {trust : C.Law → Bool}
  {perf : C.Law → C.State → Bool}

/-- The states have positive total chance, given an actor (G2 gives a state). -/
theorem prob_sum_pos {b : W.Being} (hb : W.actor b) : 0 < ∑ s ∈ C.states, C.prob s := by
  obtain ⟨s, -⟩ := exists_bad (C := C) hb
  exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, C.mem_states s⟩

/-- The buyer's expected payoff from not trusting is nothing. -/
theorem sum_buyerPay_false (l : C.Law) :
    ∑ s ∈ C.states, C.prob s * buyerPay v p (dmg l) false (perf l s) = 0 :=
  Finset.sum_eq_zero fun s _ => by simp only [buyerPay, mul_zero]

/-- **(a) No enforcement, no trade (backward induction in the axiom system).** Under a law that awards no damages,
the seller breaches in every state (I1), so the buyer, who would lose its price, does not trust, and both get
nothing, in every state. -/
theorem Trade.no_trade {l : C.Law} (h : Trade C bu se v p c dmg μ trust perf l) (hse : W.actor se)
    (hD : dmg l = 0) (hc : 0 < c) (hp : 0 < p) (hμ : ∀ s, 0 ≤ μ l s) :
    trust l = false ∧ ∀ s, C.welfare l s bu = 0 ∧ C.welfare l s se = 0 := by
  have hq : ∀ s, perf l s = false := fun s => by
    have hs := h.seller_best s false
    rw [hD] at hs
    cases hperf : perf l s
    · rfl
    · rw [hperf] at hs
      simp only [sellerPay] at hs
      linarith [hμ s]
  have ht : trust l = false := by
    cases htr : trust l
    · rfl
    · have hb := h.buyer_best false
      rw [htr] at hb
      have e2 : ∑ s ∈ C.states, C.prob s * buyerPay v p (dmg l) true (perf l s) =
          -p * ∑ s ∈ C.states, C.prob s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hq s, hD]
        simp only [buyerPay]
        ring
      rw [sum_buyerPay_false, e2] at hb
      nlinarith [prob_sum_pos (C := C) hse]
  refine ⟨ht, fun s => ⟨?_, ?_⟩⟩
  · rw [h.welfare_bu, ht]
    simp only [buyerPay]
  · rw [h.welfare_se, ht]
    simp only [sellerWelfare]

/-- **(a) Enforcement by restitution: trade, and nobody below no trade.** Under a law that makes a breaching seller
give back the price (`dmg l = p`), a good seller (no malice) performs (I1), so the buyer, which cannot tell good
sellers from bad ones (G2) but never loses by trusting, trusts; every outcome is at least what no trade gives. -/
theorem Trade.restitution {l : C.Law} (h : Trade C bu se v p c dmg μ trust perf l) (hse : W.actor se)
    (hD : dmg l = p) (hcp : c < p) (hpv : p < v) (hμg : ∀ s, ¬ C.bad s se → μ l s = 0) :
    trust l = true ∧ (∀ s, ¬ C.bad s se → perf l s = true) ∧
      ∀ s, 0 ≤ C.welfare l s bu ∧ 0 ≤ C.welfare l s se := by
  have hgood : ∀ s, ¬ C.bad s se → perf l s = true := fun s hs => by
    have h1 := h.seller_best s true
    rw [hD, hμg s hs] at h1
    cases hperf : perf l s
    · rw [hperf] at h1
      simp only [sellerPay] at h1
      linarith
    · rfl
  have hnn : ∀ q, 0 ≤ buyerPay v p (dmg l) true q := fun q => by
    rw [hD]; cases q <;> simp only [buyerPay] <;> linarith
  have ht : trust l = true := by
    cases htr : trust l
    · have hb := h.buyer_best true
      rw [htr, sum_buyerPay_false] at hb
      obtain ⟨s₀, hs₀⟩ := exists_good (C := C) hse
      have hpos : 0 < ∑ s ∈ C.states, C.prob s * buyerPay v p (dmg l) true (perf l s) := by
        refine Finset.sum_pos' (fun s _ => mul_nonneg (C.prob_pos s).le (hnn _)) ⟨s₀, C.mem_states s₀, ?_⟩
        rw [hgood s₀ hs₀, hD]
        simp only [buyerPay]
        exact mul_pos (C.prob_pos s₀) (by linarith)
      linarith
    · rfl
  refine ⟨ht, hgood, fun s => ⟨?_, ?_⟩⟩
  · rw [h.welfare_bu, ht]
    exact hnn _
  · rw [h.welfare_se, ht, hD]
    cases perf l s <;> simp only [sellerWelfare] <;> linarith

/-- **(a) Enforcement that deters every breach.** If the damages exceed the seller's cost plus its malice gain in
every state (`c + μ l s < dmg l`), every seller performs (I1), the buyer trusts, and the buyer gets `v - p` and the
seller `p - c` in every state. -/
theorem Trade.deterred {l : C.Law} (h : Trade C bu se v p c dmg μ trust perf l) (hse : W.actor se)
    (hpv : p < v) (hdet : ∀ s, c + μ l s < dmg l) :
    trust l = true ∧ (∀ s, perf l s = true) ∧ ∀ s, C.welfare l s bu = v - p ∧ C.welfare l s se = p - c := by
  have hq : ∀ s, perf l s = true := fun s => by
    have h1 := h.seller_best s true
    cases hperf : perf l s
    · rw [hperf] at h1
      simp only [sellerPay] at h1
      linarith [hdet s]
    · rfl
  have ht : trust l = true := by
    cases htr : trust l
    · have hb := h.buyer_best true
      rw [htr, sum_buyerPay_false] at hb
      have e2 : ∑ s ∈ C.states, C.prob s * buyerPay v p (dmg l) true (perf l s) =
          (v - p) * ∑ s ∈ C.states, C.prob s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hq s]
        simp only [buyerPay]
        ring
      rw [e2] at hb
      nlinarith [prob_sum_pos (C := C) hse]
    · rfl
  refine ⟨ht, hq, fun s => ⟨?_, ?_⟩⟩
  · rw [h.welfare_bu, ht, hq s]
    simp only [buyerPay]
  · rw [h.welfare_se, ht, hq s]
    simp only [sellerWelfare]

/-- **(a) The veil prefers enforcing promises: no enforcement is not justified (every chooser).** A buyer and a
seller can trade with gains (`0 < c < p < v`), the seller is an actor that may be bad (G), and the play under each
law is as I1 says (`Trade`). Compare the law `lN` that does not enforce the promise (no damages) with the law `lE`
that does, at least by restitution (a breaching seller gives back the price). Under `lN` nobody trades
(`Trade.no_trade`); under `lE` the buyer trusts, every good seller performs, and every outcome is at least what no
trade gives (`Trade.restitution`); in a state where the seller is good (G2) the buyer gains `v - p`. If no other being
is worse off under `lE`, `lE` is better for some being and worse for none, so every chooser prefers it and the
contract under the veil rejects `lN`. This holds whatever the bad sellers' malice: a bad seller may still breach,
but restitution leaves no one below no trade. -/
theorem enforcement_paretoBetter {lN lE : C.Law} (hN : Trade C bu se v p c dmg μ trust perf lN)
    (hE : Trade C bu se v p c dmg μ trust perf lE) (hse : W.actor se) (hc : 0 < c)
    (hcp : c < p) (hpv : p < v) (hμ : ∀ s, 0 ≤ μ lN s) (hμg : ∀ s, ¬ C.bad s se → μ lE s = 0)
    (hdN : dmg lN = 0) (hdE : dmg lE = p)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lN s b ≤ C.welfare lE s b) : C.ParetoBetter lE lN := by
  obtain ⟨-, hN0⟩ := hN.no_trade hse hdN hc (by linarith) hμ
  obtain ⟨htE, hgood, hE0⟩ := hE.restitution hse hdE hcp hpv hμg
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b = bu
    · subst hb; rw [(hN0 s).1]; exact (hE0 s).1
    · by_cases hb' : b = se
      · subst hb'; rw [(hN0 s).2]; exact (hE0 s).2
      · exact hrest s b hb hb'
  · obtain ⟨s₀, hs₀⟩ := exists_good (C := C) hse
    refine ⟨s₀, bu, ?_⟩
    rw [(hN0 s₀).1, hE.welfare_bu, htE, hgood s₀ hs₀]
    simp only [buyerPay]
    linarith

/-- **(a) The contract under the veil rejects a law that does not enforce promises**, when a law that enforces them
(at least by restitution) is feasible (every chooser; `enforcement_paretoBetter`). -/
theorem not_justified_no_enforcement {lN lE : C.Law} (hN : Trade C bu se v p c dmg μ trust perf lN)
    (hE : Trade C bu se v p c dmg μ trust perf lE) (hlE : lE ∈ C.feasible) (hse : W.actor se)
    (hc : 0 < c) (hcp : c < p) (hpv : p < v) (hμ : ∀ s, 0 ≤ μ lN s) (hμg : ∀ s, ¬ C.bad s se → μ lE s = 0)
    (hdN : dmg lN = 0) (hdE : dmg lE = p)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lN s b ≤ C.welfare lE s b) : ¬ C.Justified lN := fun h =>
  h.2 lE hlE (Contract.superior_of_paretoBetter
    (enforcement_paretoBetter hN hE hse hc hcp hpv hμ hμg hdN hdE hrest))

/-- **(a) Enforcement that deters every breach beats no enforcement (every chooser).** If the damages exceed the
seller's cost plus its malice gain in every state (`c + μ lE s < dmg lE`), every seller performs, the buyer trusts,
and both gain in every state (`Trade.deterred`). -/
theorem enforcement_paretoBetter_deterred {lN lE : C.Law} (hN : Trade C bu se v p c dmg μ trust perf lN)
    (hE : Trade C bu se v p c dmg μ trust perf lE) (hse : W.actor se) (hc : 0 < c)
    (hcp : c < p) (hpv : p < v) (hμ : ∀ s, 0 ≤ μ lN s) (hdN : dmg lN = 0) (hdet : ∀ s, c + μ lE s < dmg lE)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lN s b ≤ C.welfare lE s b) : C.ParetoBetter lE lN := by
  obtain ⟨-, hN0⟩ := hN.no_trade hse hdN hc (by linarith) hμ
  obtain ⟨-, -, hE1⟩ := hE.deterred hse hpv hdet
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b = bu
    · subst hb; rw [(hN0 s).1, (hE1 s).1]; linarith
    · by_cases hb' : b = se
      · subst hb'; rw [(hN0 s).2, (hE1 s).2]; linarith
      · exact hrest s b hb hb'
  · obtain ⟨s₀, -⟩ := exists_good (C := C) hse
    exact ⟨s₀, bu, by rw [(hN0 s₀).1, (hE1 s₀).1]; linarith⟩

/-- **(a) Expectation damages leave a bad seller no malice to gain.** Malice is what a bad actor gains from harming
others. If a bad seller's malice gain from breaching is at most `κ` times the harm the breach does the buyer (its
loss against performance, `v - D`), then under expectation damages (`D = v`) a breach harms the buyer not at all,
so every seller, good or bad, whose cost is below the value (`c < v`) is deterred: `c + μ < D`. -/
theorem expectation_deters {v c κ μ D : ℝ} (hD : D = v) (hμ : μ ≤ κ * (v - D)) (hc : c < v) : c + μ < D := by
  rw [hD, sub_self, mul_zero] at hμ
  rw [hD]
  linarith

/-- **(a) Expectation damages beat no enforcement, whatever the sellers' types (every chooser).** If a bad seller's
malice gain is at most `κ` times the harm its breach does (`expectation_deters`), every seller performs under
expectation damages and both parties gain in every state. -/
theorem enforcement_paretoBetter_expectation {lN lE : C.Law} (hN : Trade C bu se v p c dmg μ trust perf lN)
    (hE : Trade C bu se v p c dmg μ trust perf lE) (hse : W.actor se) (hc : 0 < c)
    (hcp : c < p) (hpv : p < v) (hμ : ∀ s, 0 ≤ μ lN s) (hdN : dmg lN = 0) (hdE : dmg lE = v) (κ : ℝ)
    (hharm : ∀ s, μ lE s ≤ κ * (v - dmg lE))
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lN s b ≤ C.welfare lE s b) : C.ParetoBetter lE lN :=
  enforcement_paretoBetter_deterred hN hE hse hc hcp hpv hμ hdN
    (fun s => expectation_deters hdE (hharm s) (by linarith)) hrest

/-- **(a) Under G, expectation damages beat restitution (every chooser).** Restitution leaves the victim of a breach
harmed (it loses `v - p` against performance), which gives a bad seller malice to gain, so in some states it may
breach; expectation damages leave no harm, so no seller breaches (`expectation_deters`). If under restitution some
seller breaches in some state, expectation damages are better for some being and worse for none. -/
theorem expectation_paretoBetter_restitution {lR lE : C.Law} (hR : Trade C bu se v p c dmg μ trust perf lR)
    (hE : Trade C bu se v p c dmg μ trust perf lE) (hse : W.actor se) (hcp : c < p) (hpv : p < v)
    (hμg : ∀ s, ¬ C.bad s se → μ lR s = 0) (hdR : dmg lR = p) (hdE : dmg lE = v) (κ : ℝ)
    (hharm : ∀ s, μ lE s ≤ κ * (v - dmg lE)) (hbreach : ∃ s, perf lR s = false)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lR s b ≤ C.welfare lE s b) : C.ParetoBetter lE lR := by
  obtain ⟨htR, -, -⟩ := hR.restitution hse hdR hcp hpv hμg
  obtain ⟨-, -, hE1⟩ := hE.deterred hse hpv (fun s => expectation_deters hdE (hharm s) (by linarith))
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b = bu
    · subst hb
      rw [hR.welfare_bu, htR, hdR, (hE1 s).1]
      cases perf lR s <;> simp only [buyerPay] <;> linarith
    · by_cases hb' : b = se
      · subst hb'
        rw [hR.welfare_se, htR, hdR, (hE1 s).2]
        cases perf lR s <;> simp only [sellerWelfare] <;> linarith
      · exact hrest s b hb hb'
  · obtain ⟨s, hs⟩ := hbreach
    refine ⟨s, bu, ?_⟩
    rw [hR.welfare_bu, htR, hdR, hs, (hE1 s).1]
    simp only [buyerPay]
    linarith

end TrustGame

/-! ## 2. (b) Remedies: efficient breach -/

section Remedies

/-- **(b) Under damages `D` a good seller performs exactly when its cost is at most `D`** (it has been paid;
performing costs it `c`, breaching costs it `D`; I1, ties go to performance). -/
theorem performs_iff {p c D : ℝ} : sellerPay p c D 0 false ≤ sellerPay p c D 0 true ↔ c ≤ D := by
  simp only [sellerPay]
  constructor <;> intro h <;> linarith

/-- **(b) Efficient breach.** Under expectation damages (`D = v`, the value of performance to the buyer) a seller
strictly prefers to breach exactly when its cost exceeds that value: it breaches exactly when performing would
waste. -/
theorem efficient_breach {p c v : ℝ} : sellerPay p c v 0 true < sellerPay p c v 0 false ↔ v < c := by
  simp only [sellerPay]
  constructor <;> intro h <;> linarith

open Classical in
/-- The pair's joint welfare from the contract, in the state where performing costs `c`, when the seller performs
exactly when `c ≤ D` (its best response under damages `D`): `v - c` if it performs, nothing if it breaches (the
damages only move welfare between the two). -/
noncomputable def joint (v c D : ℝ) : ℝ := if c ≤ D then v - c else 0

open Classical in
/-- The joint welfare is what buyer and seller get, added up, when the seller best-responds to damages `D`. -/
theorem joint_eq (v p c D : ℝ) :
    buyerPay v p D true (decide (c ≤ D)) + sellerWelfare p c D true (decide (c ≤ D)) = joint v c D := by
  unfold joint
  by_cases h : c ≤ D
  · rw [decide_eq_true h, ite_eq_left h]
    simp only [buyerPay, sellerWelfare]
    ring
  · rw [decide_eq_false h, ite_eq_right h]
    simp only [buyerPay, sellerWelfare]
    ring

/-- **What any play gives the pair is at most `max (v - c) 0`**: `v - c` if the seller performs, nothing if it
breaches (damages only move welfare between the two) or if there is no contract. -/
theorem pair_le_max (v p c D : ℝ) (t q : Bool) :
    buyerPay v p D t q + sellerWelfare p c D t q ≤ max (v - c) 0 := by
  have h1 := le_max_left (v - c) 0
  have h2 := le_max_right (v - c) 0
  cases t <;> cases q <;> simp only [buyerPay, sellerWelfare] <;> linarith

/-- Under expectation damages the pair gets `max (v - c) 0`: the most any play can give it. -/
theorem joint_expectation (v c : ℝ) : joint v c v = max (v - c) 0 := by
  unfold joint
  by_cases h : c ≤ v
  · rw [ite_eq_left h, max_eq_left (by linarith)]
  · rw [ite_eq_right h, max_eq_right (by linarith)]

/-- **(b) No damages measure gives the pair more than expectation damages, in any state.** -/
theorem joint_le_expectation (v c D : ℝ) : joint v c D ≤ joint v c v := by
  rw [joint_expectation]
  unfold joint
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- **(b) A damages measure misallocates when the cost lies between it and the buyer's value.** If `D < c < v`
the seller breaches although performing is efficient; if `v < c ≤ D` it performs although performing wastes. In
both cases the pair gets strictly less than under expectation damages. -/
theorem joint_lt_expectation {v c D : ℝ} (h : D < c ∧ c < v ∨ v < c ∧ c ≤ D) : joint v c D < joint v c v := by
  unfold joint
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_right (not_le.2 h1), ite_eq_left h2.le]
    linarith
  · rw [ite_eq_left h2, ite_eq_right (not_le.2 h1)]
    linarith

/-- **(b) Expectation damages are the only damages that make breach efficient in every case.** A damages measure
`D` gives the pair what expectation damages give it, whatever the cost turns out to be, exactly when `D = v`. -/
theorem expectation_unique {v D : ℝ} : (∀ c, joint v c D = joint v c v) ↔ D = v := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := joint_lt_expectation (v := v) (c := (D + v) / 2) (D := D) (Or.inl ⟨by linarith, by linarith⟩)
      rw [h] at this
      exact lt_irrefl _ this
    · have := joint_lt_expectation (v := v) (c := (D + v) / 2) (D := D) (Or.inr ⟨by linarith, by linarith⟩)
      rw [h] at this
      exact lt_irrefl _ this
  · rintro rfl _
    rfl

/-- **(b) Reliance damages fail.** Reliance damages put the buyer back where it stood before the contract: its
price back and its reliance spending `r` (`D = p + r`). When the contract promised the buyer a net gain
(`p + r < v`), a seller whose cost lies between `p + r` and `v` breaches although performing is efficient. -/
theorem reliance_fails {v p r : ℝ} (h : p + r < v) :
    ∃ c, p + r < c ∧ c < v ∧ joint v c (p + r) < joint v c v :=
  ⟨(p + r + v) / 2, by linarith, by linarith, joint_lt_expectation (Or.inl ⟨by linarith, by linarith⟩)⟩

/-- **(b) No damages fail.** With no damages (`D = 0`) a seller whose cost is positive but below the buyer's value
breaches although performing is efficient (and by (a) the buyer then does not contract at all). -/
theorem no_damages_fails {v : ℝ} (hv : 0 < v) : ∃ c, 0 < c ∧ c < v ∧ joint v c 0 < joint v c v :=
  ⟨v / 2, by linarith, by linarith, joint_lt_expectation (Or.inl ⟨by linarith, by linarith⟩)⟩

/-- **(b) Specific performance without renegotiation fails.** If performance is compelled the pair gets `v - c`
whatever the cost; when the cost exceeds the buyer's value it wastes `c - v`, which expectation damages avoid. -/
theorem specific_fails {v c : ℝ} (h : v < c) : v - c < joint v c v := by
  rw [joint_expectation, max_eq_right (by linarith)]
  linarith

/-- Compelled performance never gives the pair more than expectation damages. -/
theorem specific_le (v c : ℝ) : v - c ≤ joint v c v := by
  rw [joint_expectation]
  exact le_max_left _ _

/-- Under expectation damages the buyer gets `v - p` whether the seller performs or not: they make it whole. -/
theorem buyerPay_expectation (v p : ℝ) (q : Bool) : buyerPay v p v true q = v - p := by
  cases q <;> rfl

open Classical in
/-- **Exit with expectation damages, in one state** (used in (b) and (e)). A being paid `p` for a performance worth
`v` to the other side, whose performance costs the being `c`: compelled, it gets `p - c`; free to breach (exit)
paying expectation damages, it gets at least that (it breaches exactly when `c > v`, `efficient_breach`, and then
gets `p - v`), and the other side gets `v - p` either way. -/
theorem exit_ge (v p c : ℝ) :
    p - c ≤ sellerWelfare p c v true (decide (c ≤ v)) ∧ buyerPay v p v true (decide (c ≤ v)) = v - p := by
  refine ⟨?_, buyerPay_expectation v p _⟩
  by_cases h : c ≤ v
  · rw [decide_eq_true h]
    exact le_rfl
  · rw [decide_eq_false h]
    simp only [sellerWelfare]
    linarith [not_le.1 h]

variable {W : World} {C : Contract W}

/-- **Premise: a play of the contract of (b).** Under the law `l` the buyer `bu` and the seller `se` get what some
play of their contract gives them: the buyer has paid the price `p` (or not contracted, `t = false`); the seller
performs or not in each state (`q s`); a breaching seller owes the damages `D`. The seller's cost `cost s` comes with
the state, so it is revealed only after contracting. Every remedy is of this form: expectation damages (`D = v`),
reliance or restitution damages, specific performance without renegotiation (`q s = true` in every state), no
damages (`D = 0`). -/
def Plays (C : Contract W) (bu se : W.Being) (v p : ℝ) (cost : C.State → ℝ) (l : C.Law) (D : ℝ) (t : Bool)
    (q : C.State → Bool) : Prop :=
  ∀ s, C.welfare l s bu = buyerPay v p D t (q s) ∧ C.welfare l s se = sellerWelfare p (cost s) D t (q s)

open Classical in
/-- **Premise: expectation damages in force.** Under `lE` the pair has contracted at the price `p`, a breaching
seller owes the buyer `v`, and the seller performs exactly when its cost is at most `v` (its best response,
`performs_iff`; ties go to performance). -/
def ExpectationPlays (C : Contract W) (bu se : W.Being) (v p : ℝ) (cost : C.State → ℝ) (lE : C.Law) : Prop :=
  Plays C bu se v p cost lE v true fun s => decide (cost s ≤ v)

/-- **(b) Expectation damages give the pair the most, in every state:** at least what any other play gives it,
under any remedy and at any price. -/
theorem pair_le_expectation {lX lE : C.Law} {bu se : W.Being} {v pX pE D : ℝ} {cost : C.State → ℝ} {t : Bool}
    {q : C.State → Bool} (hX : Plays C bu se v pX cost lX D t q) (hE : ExpectationPlays C bu se v pE cost lE)
    (s : C.State) : C.welfare lX s bu + C.welfare lX s se ≤ C.welfare lE s bu + C.welfare lE s se := by
  rw [(hX s).1, (hX s).2, (hE s).1, (hE s).2, joint_eq, joint_expectation]
  exact pair_le_max v pX (cost s) D t (q s)

/-- **(b) Expectation damages beat specific performance without renegotiation, for every chooser.** Under `lS`
performance is compelled (the pair contracted at `p`; the seller performs in every state); under `lE` expectation
damages are in force at the same price. The buyer gets `v - p` under both (expectation damages make it whole); the
seller gets `p - c` under `lS` and `p - min c v` under `lE`. If the cost exceeds the buyer's value in some state, and
no other being is worse off, `lE` is better for some being and worse for none. -/
theorem expectation_paretoBetter_specific {lS lE : C.Law} {bu se : W.Being} {v p : ℝ} {cost : C.State → ℝ}
    (hbs : bu ≠ se) (hS : Plays C bu se v p cost lS 0 true fun _ => true)
    (hE : ExpectationPlays C bu se v p cost lE)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lS s b ≤ C.welfare lE s b) (hc : ∃ s, v < cost s) :
    C.ParetoBetter lE lS := by
  classical
  have hbu : ∀ s, C.welfare lS s bu ≤ C.welfare lE s bu := fun s => by
    rw [(hS s).1, (hE s).1]
    dsimp only
    rw [buyerPay_expectation]
    exact le_rfl
  have hse : ∀ s, C.welfare lS s se ≤ C.welfare lE s se := fun s => by
    rw [(hS s).2, (hE s).2]
    dsimp only
    exact (exit_ge v p (cost s)).1
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b = bu
    · subst hb; exact hbu s
    · by_cases hb' : b = se
      · subst hb'; exact hse s
      · exact hrest s b hb hb'
  · obtain ⟨s, hs⟩ := hc
    refine ⟨s, se, ?_⟩
    rw [(hS s).2, (hE s).2]
    dsimp only
    rw [decide_eq_false (not_le.2 hs)]
    simp only [sellerWelfare]
    linarith

/-! The premise `Compensable C bu se lX lE lC` (the parties can share a gain: transferable welfare for the pair, TU
restated for two beings) is the core's `Contract.Compensable`. -/

open Classical in
/-- **The pair can share a gain under the one transfers premise.** If lump-sum transfers between `bu` and `se` can be
added to every feasible law (`Contract.Transfers C {bu, se}`), then for every feasible `lE` and every `lX` some law
`lC` gives each of the two its welfare under `lX` plus half of what `lE` adds to their total, and every other being its
welfare under `lE` (`Compensable`). -/
theorem compensable_of_transfers {bu se : W.Being} (h : Transfers C {bu, se}) (hne : bu ≠ se) {lX lE : C.Law}
    (hlE : lE ∈ C.feasible) : ∃ lC, Compensable C bu se lX lE lC :=
  h.compensable hne hlE

/-- **The veil rejects a law that gives a pair less, under compensation (every chooser).** If `lE` gives the pair at
least `lX`'s total in every state and more in some, gives no other being less, and the gain can be shared
(`Compensable`), then `lX` is not justified. -/
theorem not_justified_of_total {lX lE lC : C.Law} {bu se : W.Being}
    (htot : ∀ s, C.welfare lX s bu + C.welfare lX s se ≤ C.welfare lE s bu + C.welfare lE s se)
    (hlt : ∃ s, C.welfare lX s bu + C.welfare lX s se < C.welfare lE s bu + C.welfare lE s se)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lX s b ≤ C.welfare lE s b)
    (hcomp : Compensable C bu se lX lE lC) : ¬ C.Justified lX := by
  intro hj
  refine hj.2 lC hcomp.1 (Contract.superior_of_paretoBetter ⟨fun s b => ?_, ?_⟩)
  · obtain ⟨h1, h2, h3⟩ := hcomp.2 s
    have := htot s
    by_cases hb : b = bu
    · subst hb; rw [h1]; linarith
    · by_cases hb' : b = se
      · subst hb'; rw [h2]; linarith
      · rw [h3 b hb hb']; exact hrest s b hb hb'
  · obtain ⟨s, hs⟩ := hlt
    obtain ⟨h1, -, -⟩ := hcomp.2 s
    exact ⟨s, bu, by rw [h1]; linarith⟩

/-- **(b) Under compensation, every chooser rejects every remedy that misallocates in some state.** A law under which
the pair plays its contract with any other remedy (`Plays`: reliance, restitution, no damages, specific performance
without renegotiation, at any price) and gets strictly less than under expectation damages in some state is not
justified, if the gain can be shared and no other being is worse off under expectation damages. -/
theorem remedy_not_justified {lX lE lC : C.Law} {bu se : W.Being} {v pX pE D : ℝ} {cost : C.State → ℝ}
    {t : Bool} {q : C.State → Bool} (hX : Plays C bu se v pX cost lX D t q)
    (hE : ExpectationPlays C bu se v pE cost lE)
    (hlt : ∃ s, C.welfare lX s bu + C.welfare lX s se < C.welfare lE s bu + C.welfare lE s se)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lX s b ≤ C.welfare lE s b)
    (hcomp : Compensable C bu se lX lE lC) : ¬ C.Justified lX :=
  not_justified_of_total (pair_le_expectation hX hE) hlt hrest hcomp

/-- **(b) Under compensation, every justified remedy breaches exactly as expectation damages do (every chooser).**
If the gain over a remedy law `lX` can be shared (`Compensable`) and no other being is worse off under expectation
damages, a justified `lX` gives the pair, in every state, what expectation damages give it: the seller performs where
performing is efficient and breaches where it wastes. How the gain is shared (who bears the cost risk) is left to the
price and to insurance; the breach rule is that of expectation damages. -/
theorem justified_remedy_efficient {lX lE lC : C.Law} {bu se : W.Being} {v pX pE D : ℝ} {cost : C.State → ℝ}
    {t : Bool} {q : C.State → Bool} (hj : C.Justified lX) (hX : Plays C bu se v pX cost lX D t q)
    (hE : ExpectationPlays C bu se v pE cost lE)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lX s b ≤ C.welfare lE s b)
    (hcomp : Compensable C bu se lX lE lC) :
    ∀ s, C.welfare lX s bu + C.welfare lX s se = C.welfare lE s bu + C.welfare lE s se := by
  by_contra h
  push Not at h
  obtain ⟨s, hs⟩ := h
  exact remedy_not_justified hX hE ⟨s, lt_of_le_of_ne (pair_le_expectation hX hE s) hs⟩ hrest hcomp hj

open Classical in
/-- **(b) Under the one transfers premise, every justified remedy breaches exactly as expectation damages do (every
chooser).** As `justified_remedy_efficient`, with the compensation supplied by lump-sum transfers between buyer and
seller (`Contract.Transfers C {bu, se}`) and expectation damages feasible. -/
theorem justified_remedy_efficient_of_transfers {lX lE : C.Law} {bu se : W.Being} {v pX pE D : ℝ}
    {cost : C.State → ℝ} {t : Bool} {q : C.State → Bool} (hj : C.Justified lX) (hX : Plays C bu se v pX cost lX D t q)
    (hE : ExpectationPlays C bu se v pE cost lE) (hlE : lE ∈ C.feasible) (htr : Transfers C {bu, se})
    (hbs : bu ≠ se) (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lX s b ≤ C.welfare lE s b) :
    ∀ s, C.welfare lX s bu + C.welfare lX s se = C.welfare lE s bu + C.welfare lE s se :=
  let ⟨_, hcomp⟩ := compensable_of_transfers (lX := lX) htr hbs hlE
  justified_remedy_efficient hj hX hE hrest hcomp

/-- **(b) Without compensation: the utilitarian chooser prefers expectation damages, so no remedy that misallocates
beats them.** If buyer and seller have equal standing (equal chance; two individuals, `chance_eq_of_human`), the
utilitarian chooser strictly prefers expectation damages to every remedy under which the pair gets less in some
state, so no such remedy is superior to expectation damages. -/
theorem expectation_not_beaten {lX lE : C.Law} {bu se : W.Being} {v pX pE D : ℝ} {cost : C.State → ℝ}
    {t : Bool} {q : C.State → Bool} (hbs : bu ≠ se) (hch : C.chance bu = C.chance se)
    (hX : Plays C bu se v pX cost lX D t q) (hE : ExpectationPlays C bu se v pE cost lE)
    (hlt : ∃ s, C.welfare lX s bu + C.welfare lX s se < C.welfare lE s bu + C.welfare lE s se)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lX s b ≤ C.welfare lE s b) : ¬ C.Superior lX lE :=
  not_superior_of_lt chooser_id (value_id_lt_of_total hbs hch (pair_le_expectation hX hE) hlt hrest)

open Classical in
/-- **(b) When a damages measure misallocates, in the axiom system.** If the seller best-responds to damages `D`
(it performs iff its cost is at most `D`) and in some state its cost lies strictly between `D` and `v` (or
`v < c ≤ D`), the pair gets strictly less than under expectation damages there. -/
theorem damages_misallocate {lX lE : C.Law} {bu se : W.Being} {v pX pE D : ℝ} {cost : C.State → ℝ}
    (hX : Plays C bu se v pX cost lX D true fun s => decide (cost s ≤ D))
    (hE : ExpectationPlays C bu se v pE cost lE)
    (hc : ∃ s, D < cost s ∧ cost s < v ∨ v < cost s ∧ cost s ≤ D) :
    ∃ s, C.welfare lX s bu + C.welfare lX s se < C.welfare lE s bu + C.welfare lE s se := by
  obtain ⟨s, hs⟩ := hc
  refine ⟨s, ?_⟩
  rw [(hX s).1, (hX s).2, (hE s).1, (hE s).2, joint_eq, joint_eq]
  exact joint_lt_expectation hs

end Remedies

/-! ## 3. (c) Consent defects: fraud and duress -/

section Consent

/-- **(c) Fraud, in the trade.** A bad actor can, by misrepresenting, induce a victim to pay `p` for what is worth
`v₀ < p` to the victim and costs the fraudster `c₀` to deliver, at an effort `k > 0`. Enforced, the fraud gives the
victim `v₀ - p < 0`, and the pair together `v₀ - c₀ - k`, no more than without the contract whenever what was
delivered is worth no more to the victim than it cost (`v₀ ≤ c₀ + k`): a transfer, with no gain in efficiency.
Voidable, the victim avoids the contract (I1: `v₀ - p < 0`), so the fraud brings the fraudster `-k < 0` and harms
nobody, which leaves even a bad actor no malice to gain: a self-interested actor does not commit it. -/
theorem fraud {p v₀ c₀ k : ℝ} (hv : v₀ < p) (hk : 0 < k) (hng : v₀ ≤ c₀ + k) :
    v₀ - p < 0 ∧ (v₀ - p) + (p - c₀ - k) ≤ 0 ∧ -k < 0 :=
  ⟨by linarith, by linarith, by linarith⟩

/-- **(c) Enforcing fraud unravels honest trade (G).** Buyers cannot tell honest sellers from fraudsters (G2); a
share `π < 1` of sellers are bad and, if fraud is enforced, deliver what is worth `v₀ < p` instead of `v > p`. A
buyer's expected gain from buying at `p` is `(1 - π)(v - p) + π (v₀ - p)` under enforcement, and `(1 - π)(v - p)`
under voidability (a defrauded buyer avoids the contract). Voidability never gives the buyer less, and under it
honest trade is always worth entering; under enforcement it is not once `π` is large enough, and then honest trade
collapses. -/
theorem fraud_unravels {π v v₀ p : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π < 1) (hv₀ : v₀ < p) (hvp : p < v) :
    (1 - π) * (v - p) + π * (v₀ - p) ≤ (1 - π) * (v - p) ∧ 0 < (1 - π) * (v - p) := by
  constructor
  · nlinarith
  · exact mul_pos (by linarith) (by linarith)

/-- **(c) Duress.** A bad actor threatens a harm `h` unless the victim agrees to transfer `t`. A self-interested
victim agrees exactly when `t ≤ h` (I1). Enforced, the threat moves `t` from the victim to the threatener, whose
threat costs it `k > 0`: the pair together loses `k`. Voidable, the victim avoids the transfer afterwards, so the
threat brings the threatener `-k < 0`: a self-interested actor does not make it. (A harm carried out is a separate
wrong, for criminal law.) -/
theorem duress {h t k : ℝ} (hk : 0 < k) : ((-h ≤ -t) ↔ t ≤ h) ∧ -t + (t - k) < 0 ∧ -k < 0 :=
  ⟨⟨fun h' => by linarith, fun h' => by linarith⟩, by linarith, by linarith⟩

variable {W : World} {C : Contract W}

/-- **Premise: a consent defect.** Under `lE` the law enforces contracts induced by fraud or duress; under `lV` the
victim may avoid them. In every state in which the perpetrator `x` is bad (G) it induces the victim `y` to agree, by
misrepresenting or by a threat, and the contract only moves welfare from `y` to `x`, with no gain in total: under
`lE` the victim ends no better off than either of the two under `lV`, and the two together get no more than under
`lV`. In the other states, and for every other being, `lE` gives no more than `lV`. -/
structure ConsentDefect (C : Contract W) (x y : W.Being) (lE lV : C.Law) : Prop where
  victim_low : ∀ s, C.bad s x → C.welfare lE s y ≤ C.welfare lV s x ∧ C.welfare lE s y ≤ C.welfare lV s y
  no_gain : ∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y ≤ C.welfare lV s x + C.welfare lV s y
  else_le : ∀ s, ¬ C.bad s x → C.welfare lE s x ≤ C.welfare lV s x ∧ C.welfare lE s y ≤ C.welfare lV s y
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lE s b ≤ C.welfare lV s b

variable {x y : W.Being} {lE lV : C.Law}

/-- Under a consent defect the pair is, in every state, no better off under enforcement. -/
theorem ConsentDefect.pair (h : ConsentDefect C x y lE lV) (s : C.State) : PairNoBetter C lE lV x y s := by
  by_cases hs : C.bad s x
  · exact Or.inr ⟨Or.inl (h.victim_low s hs), h.no_gain s hs⟩
  · exact Or.inl (h.else_le s hs)

/-- **(c) Every chooser weakly prefers voidability.** With perpetrator and victim of equal standing (equal chance;
two individuals, `chance_eq_of_human`), a contract induced by fraud or duress is, for every chooser behind the veil,
a transfer that gains nothing, so voidability is weakly preferred. -/
theorem ConsentDefect.prefers (h : ConsentDefect C x y lE lV) (hxy : x ≠ y) (hch : C.chance x = C.chance y) :
    C.Prefers lV lE :=
  prefers_of_pair hxy hch h.pair h.rest

/-- **(c) The veil prefers voidability: superior.** If moreover the defect costs the pair something whenever it
happens (the perpetrator's effort, or a trade worth less than it costs), then, since the perpetrator, an actor, is
bad in some state (G2), the utilitarian chooser strictly prefers voidability: `lV` is superior to `lE`. -/
theorem ConsentDefect.superior (h : ConsentDefect C x y lE lV) (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hx : W.actor x)
    (hloss : ∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y) :
    C.Superior lV lE := by
  obtain ⟨s, hs⟩ := exists_bad (C := C) hx
  exact superior_of_pair hxy hch h.pair h.rest ⟨s, hloss s hs⟩

/-- **(c) The contract under the veil rejects enforcing contracts induced by fraud or duress** when the voidable
alternative is feasible (`ConsentDefect.superior`): voidability, derived. -/
theorem ConsentDefect.not_justified (h : ConsentDefect C x y lE lV) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) (hx : W.actor x)
    (hloss : ∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y)
    (hlV : lV ∈ C.feasible) : ¬ C.Justified lE := fun hj =>
  hj.2 lV hlV (h.superior hxy hch hx hloss)

end Consent

/-! ## 4. (d) Standard terms the reader cannot read -/

section Terms

/-- **(d) What informed parties would agree.** A term in a standard form gains the drafter `g` and costs the reader
`h`. A reader who could read it accepts it for a price cut `ρ` only if `ρ ≥ h` (I1); the drafter offers a cut of at
most `g`. So informed parties agree on the term exactly when it gains the drafter at least what it costs the reader:
the term the veil accepts, the one that can be made better for both. -/
theorem informed_agree {g h : ℝ} : (∃ ρ, h ≤ ρ ∧ ρ ≤ g) ↔ h ≤ g :=
  ⟨fun ⟨_, h1, h2⟩ => h1.trans h2, fun hg => ⟨h, le_rfl, hg⟩⟩

open Classical in
/-- **The term's joint gain under a rule of enforcement `E`.** The reader cannot read the term, so it cannot refuse
it: a self-interested drafter includes it exactly when it is enforced and gains the drafter something (I1).
Included, it adds `g - h` to the pair; left out, nothing. -/
noncomputable def termGain (g h : ℝ) (E : Prop) : ℝ := if E ∧ 0 < g then g - h else 0

/-- **(d) Enforcing an unread term only where informed parties would agree (`h ≤ g`) gives the pair the most**, under
every rule of enforcement. -/
theorem termGain_le_veil (g h : ℝ) (E : Prop) : termGain g h E ≤ termGain g h (h ≤ g) := by
  unfold termGain
  by_cases h2 : h ≤ g ∧ 0 < g
  · rw [ite_eq_left h2]
    split_ifs
    · exact le_rfl
    · linarith [h2.1]
  · rw [ite_eq_right h2]
    split_ifs with h1
    · have : ¬ h ≤ g := fun hh => h2 ⟨hh, h1.2⟩
      linarith [not_le.1 this]
    · exact le_rfl

/-- **(d) Enforcing every unread term loses** whenever the drafter has an exploitative term (`0 < g < h`): it is
included, and costs the reader more than it gains the drafter. -/
theorem enforce_all_loses {g h : ℝ} (hg : 0 < g) (hgh : g < h) : termGain g h True < termGain g h (h ≤ g) := by
  unfold termGain
  rw [ite_eq_left ⟨trivial, hg⟩, ite_eq_right fun h' => absurd h'.1 (not_le.2 hgh)]
  linarith

/-- **(d) Enforcing no unread term loses** whenever there is an efficient one (`0 ≤ h < g`). -/
theorem enforce_none_loses {g h : ℝ} (h0 : 0 ≤ h) (hgh : h < g) : termGain g h False < termGain g h (h ≤ g) := by
  unfold termGain
  rw [ite_eq_right fun h' => h'.1, ite_eq_left ⟨hgh.le, by linarith⟩]
  linarith

open Classical in
/-- **What a buyer expects a standard-form contract offered at the price `p` to be worth** (Akerlof's market of
`Lex.MarketFailures`, restated for terms). A share `lam` of sellers use fair terms, worth `v` to the buyer; the rest
use an exploitative term the buyer cannot see, which costs it `h`. A fair seller offers only at a price of at least
`sF` (I1); an exploitative seller, which gains from its term, offers at lower prices too. So at `p ≥ sF` the buyer
expects the average, below `sF` only the exploitative contract. -/
noncomputable def termsValue (lam v h sF p : ℝ) : ℝ := if sF ≤ p then lam * v + (1 - lam) * (v - h) else v - h

/-- **(d) Hidden terms drive out the fair contracts (the lemons result, restated).** If what buyers expect a
contract to be worth falls short of what a fair seller needs, `lam v + (1 - lam)(v - h) < sF`, then at every
competitive price (one equal to what buyers expect a contract offered at it to be worth) fair sellers stay out,
although each fair contract is worth `v` to the buyer, which may well exceed `sF`. -/
theorem terms_unravel {lam v h sF : ℝ} (hfail : lam * v + (1 - lam) * (v - h) < sF) :
    ∀ p, p = termsValue lam v h sF p → p < sF := by
  intro p hp
  by_contra hc
  push Not at hc
  simp only [termsValue, hc, ↓reduceIte] at hp
  linarith

/-- **(d) Exactly when fair contracts trade.** There is a competitive price at which fair sellers offer if and only
if what buyers expect a contract to be worth is at least what a fair seller needs. -/
theorem terms_trade_iff {lam v h sF : ℝ} :
    (∃ p, p = termsValue lam v h sF p ∧ sF ≤ p) ↔ sF ≤ lam * v + (1 - lam) * (v - h) := by
  constructor
  · rintro ⟨p, hp, hsp⟩
    simp only [termsValue, hsp, ↓reduceIte] at hp
    linarith
  · intro hc
    refine ⟨lam * v + (1 - lam) * (v - h), ?_, hc⟩
    simp only [termsValue, hc, ↓reduceIte]

/-- **(d) Disclosure, or refusing to enforce unread exploitative terms, restores the fair contracts.** Under either,
an exploitative term costs the buyer nothing it has not priced (disclosed, it is priced; void, it is not enforced),
so a fair contract is worth `v` to the buyer and trades at every price in `[sF, v]`: the fair sellers' trades gain
`lam (v - sF) > 0`, where hidden terms left them none. -/
theorem terms_restored {lam v sF : ℝ} (hlam : 0 < lam) (hs : sF < v) : 0 < lam * (v - sF) :=
  mul_pos hlam (by linarith)

variable {W : World} {C : Contract W}

/-- **Premise: an unread exploitative term.** The drafter `x` writes the standard terms; the reader `y` cannot read
them. Under `lA` the law enforces every term, so `x` includes one that gains it `g` and costs `y` `h` (I1): in every
state the drafter gets `g` more and the reader `h` less than under `lT`, the law that enforces an unread term only
where informed parties would have agreed to it (`informed_agree`), under which `x` leaves the term out. The term does
not make the reader the better off of the two (`weaker`; without it a chooser averse to inequality could welcome the
transfer, and with compensation it is not needed). Every other being is no better off under `lA`. -/
structure ExploitativeTerm (C : Contract W) (x y : W.Being) (g h : ℝ) (lA lT : C.Law) : Prop where
  drafter : ∀ s, C.welfare lA s x = C.welfare lT s x + g
  reader : ∀ s, C.welfare lA s y = C.welfare lT s y - h
  weaker : ∀ s, C.welfare lT s y - h ≤ C.welfare lT s x
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lA s b ≤ C.welfare lT s b

/-- **(d) The veil rejects enforcing unread exploitative terms.** If the term costs the reader more than it gains the
drafter (`0 ≤ g < h`) and drafter and reader have equal standing, every chooser weakly prefers the law that enforces
unread terms only where the veil would accept them, and the utilitarian strictly: it is superior. -/
theorem ExploitativeTerm.superior {x y : W.Being} {g h : ℝ} {lA lT : C.Law}
    (hT : ExploitativeTerm C x y g h lA lT) (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g)
    (hgh : g < h) (hx : W.actor x) : C.Superior lT lA := by
  have hpair : ∀ s, PairNoBetter C lA lT x y s := fun s =>
    Or.inr ⟨Or.inl ⟨by rw [hT.reader]; exact hT.weaker s, by rw [hT.reader]; linarith⟩,
      by rw [hT.reader, hT.drafter]; linarith⟩
  obtain ⟨s, -⟩ := exists_bad (C := C) hx
  exact superior_of_pair hxy hch hpair hT.rest ⟨s, by rw [hT.reader, hT.drafter]; linarith⟩

/-- **(d) The contract under the veil rejects enforcing unread exploitative terms**, when the law enforcing only the
terms the veil accepts is feasible. -/
theorem ExploitativeTerm.not_justified {x y : W.Being} {g h : ℝ} {lA lT : C.Law}
    (hT : ExploitativeTerm C x y g h lA lT) (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g)
    (hgh : g < h) (hx : W.actor x) (hlT : lT ∈ C.feasible) : ¬ C.Justified lA := fun hj =>
  hj.2 lT hlT (hT.superior hxy hch hg hgh hx)

/-- **(d) Enforcing an efficient term, its gain shared, is better for both (every chooser).** Under `lT` an unread
term that gains the drafter `x` at least what it costs the reader `y` (`h ≤ g`) is enforced, and the price passes on
`ρ` of the gain to the reader, `h ≤ ρ ≤ g`, with one inequality strict; under `lN` no unread term is enforced. If no
other being is worse off, `lT` is better for some being and worse for none. -/
theorem efficientTerm_paretoBetter {lT lN : C.Law} {x y : W.Being} {g h ρ : ℝ} (hxy : x ≠ y)
    (hdx : ∀ s, C.welfare lT s x = C.welfare lN s x + (g - ρ))
    (hdy : ∀ s, C.welfare lT s y = C.welfare lN s y + (ρ - h))
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lT s b) (hρ1 : h ≤ ρ) (hρ2 : ρ ≤ g)
    (hstrict : h < ρ ∨ ρ < g) (s₀ : C.State) : C.ParetoBetter lT lN := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b = x
    · subst hb; rw [hdx]; linarith
    · by_cases hb' : b = y
      · subst hb'; rw [hdy]; linarith
      · exact hrest s b hb hb'
  · rcases hstrict with h1 | h1
    · exact ⟨s₀, y, by rw [hdy]; linarith⟩
    · exact ⟨s₀, x, by rw [hdx]; linarith⟩

end Terms

/-! ## 5. (e) Contracts that surrender liberty -/

section Surrender

/-- **(e) A bad counterparty holds out (G): renegotiation cannot rescue compelled performance.** A bound being whose
continued service costs it `c` would pay up to `c` to be released; a counterparty that values the service at `v`
and gains `μ` from keeping the being bound (malice, G) releases it only for at least `v + μ`. So whenever
`c < v + μ` no release price exists, even where release is efficient (`v < c`). -/
theorem holdout {v c μ : ℝ} (h : c < v + μ) : ¬ ∃ R, v + μ ≤ R ∧ R ≤ c := fun ⟨_, h1, h2⟩ => by linarith

variable {W : World} {C : Contract W}

open Classical in
/-- **Premise: a contract that binds a being's future self.** The being `y` has bound itself, for a price `p` paid to
it first, to a service worth `v` to the counterparty `x`; what going on costs `y` is `cost s`, known only later (its
future self's preferences, or a counterparty that turns out bad and abuses it, G). Under `lS` the law enforces the
surrender: `y` must go on (compelled performance, no exit), and so lacks the liberty `z` (to leave). Under `lD` the
law lets `y` exit by paying expectation damages `v` (it exits exactly when `cost s > v`, I1): `lD` frees `z` for `y`
and keeps every liberty `lS` leaves anyone. Every other being is no worse off under `lD`. -/
structure Surrender (C : Contract W) (x y : W.Being) (v p : ℝ) (cost : C.State → ℝ) (z : W.Liberty)
    (lS lD : C.Law) : Prop where
  bound_y : ∀ s, C.welfare lS s y = p - cost s
  bound_x : ∀ s, C.welfare lS s x = v - p
  exit_y : ∀ s, C.welfare lD s y = sellerWelfare p (cost s) v true (decide (cost s ≤ v))
  exit_x : ∀ s, C.welfare lD s x = buyerPay v p v true (decide (cost s ≤ v))
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lS s b ≤ C.welfare lD s b
  curtails : ¬ C.free lS y z
  frees : C.free lD y z
  keeps : ∀ b w, C.free lS b w → C.free lD b w

variable {x y : W.Being} {v p : ℝ} {cost : C.State → ℝ} {z : W.Liberty} {lS lD : C.Law}

/-- **(e) Exit with damages is better for some and worse for none than a surrender enforced (every chooser).** If in
some state going on costs the bound being more than it is worth to the counterparty, the law that lets it exit by
paying expectation damages is better for some being and worse for none: the counterparty is made whole, and the
being pays at most the damages instead of the cost of going on. -/
theorem Surrender.paretoBetter (h : Surrender C x y v p cost z lS lD) (hxy : x ≠ y) (hc : ∃ s, v < cost s) :
    C.ParetoBetter lD lS := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b = x
    · subst hb; rw [h.bound_x, h.exit_x, (exit_ge v p (cost s)).2]
    · by_cases hb' : b = y
      · subst hb'; rw [h.bound_y, h.exit_y]; exact (exit_ge v p (cost s)).1
      · exact h.rest s b hb hb'
  · obtain ⟨s, hs⟩ := hc
    refine ⟨s, y, ?_⟩
    rw [h.bound_y, h.exit_y, decide_eq_false (not_le.2 hs)]
    simp only [sellerWelfare]
    linarith

/-- **(e) The veil rejects enforcing a surrender of liberty (every chooser, G).** If a bad counterparty makes going on
cost the bound being more than the service is worth to it (abuse: `v < cost s` whenever `x` is bad), then, since the
counterparty, an actor, is bad in some state (G2), the law that enforces the surrender is not justified when exit with
damages is feasible. Renegotiation does not rescue it: a bad counterparty holds out (`holdout`). -/
theorem Surrender.not_justified (h : Surrender C x y v p cost z lS lD) (hxy : x ≠ y) (hx : W.actor x)
    (habuse : ∀ s, C.bad s x → v < cost s) (hlD : lD ∈ C.feasible) : ¬ C.Justified lS := by
  obtain ⟨s, hs⟩ := exists_bad (C := C) hx
  exact fun hj => hj.2 lD hlD (Contract.superior_of_paretoBetter (h.paretoBetter hxy ⟨s, habuse s hs⟩))

/-- **(e) Not enforcing the surrender curtails no liberty.** The law that lets the being exit leaves free every
liberty the enforcing law leaves anyone, and frees the liberty that law takes: non-enforcement is not coercion. -/
theorem Surrender.freer (h : Surrender C x y v p cost z lS lD) :
    (∀ b w, C.free lS b w → C.free lD b w) ∧ C.free lD y z ∧ ¬ C.free lS y z :=
  ⟨h.keeps, h.frees, h.curtails⟩

/-- **(e) The enforcing law breaks the rule** (`Contract.NoSurrenderEnforced`: no enforced IRREVERSIBLE surrender),
whenever the liberty is lost through the being's own agreement and the surrender cannot be undone (compelled
performance with no exit is irreversible). -/
theorem Surrender.breaks_rule {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    (h : Surrender C x y v p cost z lS lD) (hby : bySurrender lS y z) (hirr : irreversible lS y z) :
    ¬ NoSurrenderEnforced C bySurrender irreversible lS := fun hr => hr y z h.curtails hby hirr

/-- **(e) A law that enforces only reversible commitments meets the rule.** If every agreement to give up a liberty
that the exit law `lD` enforces can be undone (exit with expectation damages, `lD`'s remedy), `lD` meets the rule,
while the enforcing law `lS`, whose surrender of `z` by `y` cannot be undone (compelled performance, no exit), breaks
it: the rule tells the two apart, and ordinary contracts enforced by damages stay enforceable. -/
theorem Surrender.reversible_ok {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    (h : Surrender C x y v p cost z lS lD) (hrev : ∀ b w, bySurrender lD b w → ¬ irreversible lD b w)
    (hby : bySurrender lS y z) (hirr : irreversible lS y z) :
    NoSurrenderEnforced C bySurrender irreversible lD ∧ ¬ NoSurrenderEnforced C bySurrender irreversible lS :=
  ⟨fun b w _ hb => hrev b w hb, h.breaks_rule hby hirr⟩

/-- **(e) Exit with damages, if justified, is chosen within the rule.** If the exit law `lD` enforces only reversible
commitments and the veil justifies it, it is justified within the rule (`JustifiedWithin`). -/
theorem Surrender.exit_justifiedWithin {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    (hrev : ∀ b w, bySurrender lD b w → ¬ irreversible lD b w) (hj : C.Justified lD) :
    C.JustifiedWithin {l | NoSurrenderEnforced C bySurrender irreversible l} lD :=
  justifiedWithin_of_justified hj fun b w _ hb => hrev b w hb

end Surrender

/-! ## 6. Small worlds: every premise consistent, and where a premise is needed

Every model below has three beings (0 and 1 individuals who act, 2 a dolphin that neither acts nor makes the
contract) and four equally likely states: the first coordinate says which individual is the bad actor (so G holds,
each with chance one half), the second is an independent fact (a cost, or a later preference). The laws are given
by a welfare table. Every axiom of `Lex.Axioms` holds in each (`Small.mk`, as in `Lex.Freedom`). -/

namespace Small

/-- Three beings: 0 and 1 individuals who act; 2 a dolphin. -/
abbrev B3 := Fin 3

/-- Four states: (which individual is bad, an independent fact). -/
abbrev S4 := Fin 2 × Fin 2

/-- The kinds: two individuals and a dolphin. -/
def kind3 : B3 → Kind := ![.human, .human, .animal]

/-- The world of the small models: all on Earth, generation 0, in a body; the dolphin is not an actor or a party. -/
abbrev world3 : World where
  Being := B3
  Entity := Empty
  kind := kind3
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party b := b ≠ 2
  actor b := b ≠ 2
  members e := e.elim
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B3
  lineage b := b
  lives := fun b => by fin_cases b <;> simp [kind3, Kind.Lives]
  entity_backed := fun e => e.elim
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun b hb => by fin_cases b <;> simp_all [kind3]
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

/-- In states `(0, _)` individual 0 is the bad actor, in states `(1, _)` individual 1. -/
def bad3 (s : S4) (b : B3) : Prop := (s.1 = 0 ∧ b = 0) ∨ (s.1 = 1 ∧ b = 1)

instance (s : S4) (b : B3) : Decidable (bad3 s b) := by unfold bad3; infer_instance

/-- Chances (and standing): 2 for each individual, 1 for the dolphin. -/
noncomputable def chance3 (b : B3) : ℝ := if b = 2 then 1 else 2

/-- The contract of a small world with laws `L`, feasible laws `feas`, welfare table `w` and liberties `fr`.
Welfare is resources less suffering: the positive part of `w` is the being's share, the negative part its
suffering. -/
noncomputable abbrev mk (L : Type) (feas : Set L) (w : L → S4 → B3 → ℝ) (fr : L → B3 → Unit → Prop) :
    Contract world3 where
  Law := L
  feasible := feas
  State := S4
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := bad3
  bad_actor := fun s b h => by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  some_bad := by decide
  some_good := by decide
  bad_possible := by decide
  bad_chance_eq := fun b b' hb hb' => by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp_all [bad3] <;> decide
  chance := chance3
  chance_pos := fun b => by unfold chance3; split_ifs <;> norm_num
  standing := chance3
  standing_split := fun L => by simp
  copies_equal := fun b b' h => by rw [show b = b' from h]
  persons_equal := fun b b' hb hb' => by fin_cases b <;> fin_cases b' <;> simp_all [kind3, chance3]
  animal_lower := fun b b' hb hb' => by fin_cases b <;> fin_cases b' <;> simp_all [kind3, chance3]
  welfare l s b := w l s b
  suffering l s b := max (-(w l s b)) 0
  share l s b := max (w l s b) 0
  good _ x _ := x
  env l s _ _ := ∑ c : B3, max (w l s c) 0
  use l s _ _ := ∑ c : B3, max (w l s c) 0
  regen _ x := 2 * x
  suffering_nonneg := fun _ _ _ => le_max_right _ _
  suffering_sentient := fun _ _ _ h => (h trivial).elim
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun l s b => (max_zero_sub_eq_self (w l s b)).symm
  good_mono_share := fun _ _ _ _ h => h
  good_mono_env := fun _ _ _ _ _ => le_rfl
  use_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_step := fun _ _ _ _ => by ring
  regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
  share_nonneg := fun _ _ _ => le_max_right _ _
  budget := fun _ _ _ _ g _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ g) fun _ _ _ => le_max_right _ _
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := w l s b
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun _ _ _ => (add_zero _).symm
  selfish _ _ := True
  self_interest := fun _ _ _ _ _ _ => le_rfl
  mostly_selfish := fun _ _ => by simp
  holds _ _ _ := True
  free := fr
  Measure := Empty
  inForce _ _ := False
  without _ m := m.elim
  without_feasible := fun _ m _ _ => m.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := ∅
  power _ _ _ _ := 0
  power_nonneg := fun _ _ _ _ => le_rfl
  power_total := fun _ _ _ _ => by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope := fun _ _ h => h.elim
  smaller_irrefl := fun _ h => h
  able_scope := fun _ _ _ => subset_rfl

variable {L : Type} {feas : Set L} {w : L → S4 → B3 → ℝ} {fr : L → B3 → Unit → Prop}

/-- Every horizon covers all three beings. -/
theorem upto3 (T : ℕ) : world3.upto T = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => world3.mem_upto.2 (Nat.zero_le T)

/-- A welfare table's value in a small world, the same over every horizon. -/
noncomputable def V3 (φ : ℝ → ℝ) (v : S4 → B3 → ℝ) : ℝ :=
  ∑ s : S4, (2 * φ (v s 0) + 2 * φ (v s 1) + φ (v s 2))

/-- In a small world a law's value over any horizon is `V3` of its welfare table. -/
theorem value_mk (T : ℕ) (φ : ℝ → ℝ) (l : L) : (mk L feas w fr).value T φ l = V3 φ (w l) := by
  show ∑ s ∈ (Finset.univ : Finset S4), ∑ b ∈ world3.upto T, (1 : ℝ) * chance3 b * φ (w l s b) = V3 φ (w l)
  rw [upto3]
  unfold V3
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Fin.sum_univ_three, chance3]

/-- In a small world a welfare profile's value over any horizon is `V3` of it. -/
theorem valueP_mk (T : ℕ) (φ : ℝ → ℝ) (v : S4 → B3 → ℝ) : Contract.valueP (mk L feas w fr) T φ v = V3 φ v := by
  show ∑ s ∈ (Finset.univ : Finset S4), ∑ b ∈ world3.upto T, (1 : ℝ) * chance3 b * φ (v s b) = V3 φ v
  rw [upto3]
  unfold V3
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Fin.sum_univ_three, chance3]

/-- If some chooser strictly prefers `l'` on `V3`, the law `l` is not superior to it. -/
theorem not_superior_mk {l l' : L} (h : ∃ φ, Chooser φ ∧ V3 φ (w l) < V3 φ (w l')) :
    ¬ (mk L feas w fr).Superior l l' := by
  obtain ⟨φ, hφ, hlt⟩ := h
  exact not_superior_of_lt hφ (Filter.Eventually.of_forall fun T => by
    rw [value_mk, value_mk]; exact hlt)

/-- In a small world the chance-weighted sum over the states is the plain sum. -/
theorem sum_states (f : S4 → ℝ) :
    ∑ s ∈ (mk L feas w fr).states, (mk L feas w fr).prob s * f s = ∑ s : S4, f s := by
  show ∑ s ∈ (Finset.univ : Finset S4), (1 : ℝ) * f s = _
  simp

/-- The two individuals have equal chance in a small world. -/
theorem chance01 : (mk L feas w fr).chance 0 = (mk L feas w fr).chance 1 := by
  show chance3 0 = chance3 1
  simp [chance3]

/-! ### (a) The trust world -/

/-- The laws of the trust world: no enforcement, enforcement by restitution, enforcement by expectation damages. -/
inductive TLaw
  | none
  | restitution
  | expectation
  deriving DecidableEq

/-- The damages each law awards a buyer whose seller breaches: nothing, the price back (2), the value of
performance (4). -/
def tDmg : TLaw → ℝ
  | .none => 0
  | .restitution => 2
  | .expectation => 4

/-- A bad seller (individual 1, in the states `(1, _)`) gains three times the harm its breach does the buyer
(`4 - D`, its loss against performance); a good seller gains nothing from harm. -/
noncomputable def tMal (l : TLaw) (s : S4) : ℝ := if s.1 = 1 then 3 * (4 - tDmg l) else 0

/-- The buyer trusts under the two enforcing laws. -/
def tTrust : TLaw → Bool
  | .none => false
  | _ => true

/-- The seller breaches under no enforcement; under restitution only the bad seller breaches; under expectation
damages nobody does. -/
def tPerf : TLaw → S4 → Bool
  | .none, _ => false
  | .restitution, s => decide (s.1 = 0)
  | .expectation, _ => true

/-- The trust world's welfare: the buyer (0) and the seller (1) get what the play gives them (`v = 4`, `p = 2`,
`c = 1`); the dolphin gets nothing either way. -/
noncomputable def tW (l : TLaw) (s : S4) (b : B3) : ℝ :=
  if b = 0 then buyerPay 4 2 (tDmg l) (tTrust l) (tPerf l s)
  else if b = 1 then sellerWelfare 2 1 (tDmg l) (tTrust l) (tPerf l s) else 0

/-- The trust world, every law feasible. -/
noncomputable abbrev trustM : Contract world3 := mk TLaw Set.univ tW fun _ _ _ => True

/-- **The play of the trust world is as I1 says, under each law** (`Trade` is consistent). -/
theorem trust_trade (l : TLaw) : Trade trustM 0 1 4 2 1 tDmg tMal tTrust tPerf l := by
  refine ⟨fun s q => ?_, fun t => ?_, fun s => by simp [tW], fun s => by simp [tW]⟩
  · rcases s with ⟨i, j⟩
    cases l <;> fin_cases i <;> fin_cases j <;> cases q <;> norm_num [sellerPay, tMal, tDmg, tPerf]
  · rw [sum_states, sum_states]
    cases l <;> cases t <;>
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, buyerPay, tDmg, tPerf, tTrust]

/-- **(a) in the trust world.** No enforcement is not justified (`not_justified_no_enforcement`, with restitution);
expectation damages are better for some being and worse for none than both other laws (here a bad seller's malice
feeds on the harm it does, and expectation damages leave none: `expectation_paretoBetter_restitution`); and
expectation damages are justified. -/
theorem trust_world :
    ¬ trustM.Justified .none ∧ trustM.ParetoBetter .expectation .restitution ∧
      trustM.ParetoBetter .expectation .none ∧ trustM.Justified .expectation := by
  have hse : world3.actor 1 := by decide
  have hrestNE : ∀ (l l' : TLaw) s b, b ≠ 0 → b ≠ 1 → trustM.welfare l s b ≤ trustM.welfare l' s b := by
    intro l l' s b h0 h1
    fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [tW]
  have hgood : ∀ (l : TLaw) s, ¬ trustM.bad s 1 → tMal l s = 0 := by
    intro l s hs
    have : s.1 ≠ 1 := fun h => hs (Or.inr ⟨h, rfl⟩)
    simp [tMal, this]
  have hnn : ∀ s, 0 ≤ tMal .none s := fun s => by unfold tMal; split_ifs <;> norm_num [tDmg]
  have hharm : ∀ s, tMal .expectation s ≤ 3 * (4 - tDmg .expectation) := fun s => by
    unfold tMal; split_ifs <;> norm_num [tDmg]
  have hER : trustM.ParetoBetter .expectation .restitution :=
    expectation_paretoBetter_restitution (trust_trade .restitution) (trust_trade .expectation) hse
      (by norm_num) (by norm_num) (hgood .restitution) rfl rfl 3 hharm
      ⟨((1 : Fin 2), (0 : Fin 2)), by decide⟩ (hrestNE _ _)
  have hEN : trustM.ParetoBetter .expectation .none :=
    enforcement_paretoBetter_expectation (trust_trade .none) (trust_trade .expectation) hse (by norm_num)
      (by norm_num) (by norm_num) hnn rfl rfl 3 hharm (hrestNE _ _)
  refine ⟨not_justified_no_enforcement (trust_trade .none) (trust_trade .restitution) (Set.mem_univ _) hse
    (by norm_num) (by norm_num) (by norm_num) hnn (hgood .restitution) rfl rfl (hrestNE _ _), hER, hEN,
    Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.not_superior_of_le hEN.1
  · exact Contract.not_superior_of_le hER.1
  · exact Contract.superior_irrefl _

/-- A variant of the trust world in which a bad seller gains a fixed `5` from any breach, whether it harms the buyer
or not: malice that does not feed on harm. -/
noncomputable def tMal' (_ : TLaw) (s : S4) : ℝ := if s.1 = 1 then 5 else 0

/-- In the variant, the bad seller breaches under both enforcing laws. -/
def tPerf' : TLaw → S4 → Bool
  | .none, _ => false
  | _, s => decide (s.1 = 0)

/-- The variant's welfare table. -/
noncomputable def tW' (l : TLaw) (s : S4) (b : B3) : ℝ :=
  if b = 0 then buyerPay 4 2 (tDmg l) (tTrust l) (tPerf' l s)
  else if b = 1 then sellerWelfare 2 1 (tDmg l) (tTrust l) (tPerf' l s) else 0

/-- The variant trust world. -/
noncomputable abbrev trustM' : Contract world3 := mk TLaw Set.univ tW' fun _ _ _ => True

/-- The variant's play is as I1 says, under each law. -/
theorem trust_trade' (l : TLaw) : Trade trustM' 0 1 4 2 1 tDmg tMal' tTrust tPerf' l := by
  refine ⟨fun s q => ?_, fun t => ?_, fun s => by simp [tW'], fun s => by simp [tW']⟩
  · rcases s with ⟨i, j⟩
    cases l <;> fin_cases i <;> fin_cases j <;> cases q <;> norm_num [sellerPay, tMal', tDmg, tPerf']
  · rw [sum_states, sum_states]
    cases l <;> cases t <;>
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, buyerPay, tDmg, tPerf', tTrust]

/-- **(a) The malice-from-harm premise is needed for expectation damages.** Where a bad seller gains from any breach,
it breaches under expectation damages too (and pays them, ending at `-2`), so expectation damages are not superior to
no enforcement (the chooser `min (·, 0)` objects). No enforcement is still not justified: restitution beats it,
whatever the malice (`enforcement_paretoBetter` needs no premise on malice). -/
theorem trust_world_malice :
    ¬ trustM'.Justified .none ∧ ¬ trustM'.Superior .expectation .none := by
  have hse : world3.actor 1 := by decide
  refine ⟨not_justified_no_enforcement (trust_trade' .none) (trust_trade' .restitution) (Set.mem_univ _) hse
    (by norm_num) (by norm_num) (by norm_num) (fun s => by unfold tMal'; split_ifs <;> norm_num)
    (fun s hs => by
      have : s.1 ≠ 1 := fun h => hs (Or.inr ⟨h, rfl⟩)
      simp [tMal', this]) rfl rfl
    (fun s b h0 h1 => by fin_cases b <;> simp_all [tW']), ?_⟩
  exact not_superior_mk ⟨fun x => min x 0, chooser_min 0, by
    norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, tW', buyerPay, sellerWelfare, tDmg, tPerf', tTrust]⟩

/-! ### (b) The remedies world -/

/-- The laws of the remedies world: expectation damages, restitution, specific performance without renegotiation,
and restitution with the pair's gain from expectation damages shared out (compensation). -/
inductive RLaw
  | expectation
  | restitution
  | specific
  | compensated
  deriving DecidableEq

/-- The seller's cost, revealed with the state: `1` when the independent fact is `0`; otherwise `5` or `8`. -/
noncomputable def rCost (s : S4) : ℝ := if s.2 = 0 then 1 else if s.1 = 0 then 5 else 8

/-- A play of the contract (`v = 6`, `p = 4`): the buyer (0) and the seller (1) get what the play gives them; the
dolphin nothing. -/
noncomputable def rPlay (D : ℝ) (q : S4 → Bool) (s : S4) (b : B3) : ℝ :=
  if b = 0 then buyerPay 6 4 D true (q s) else if b = 1 then sellerWelfare 4 (rCost s) D true (q s) else 0

/-- Expectation damages (`D = 6`): the seller performs iff its cost is at most `6`. -/
noncomputable def rE : S4 → B3 → ℝ := rPlay 6 fun s => decide (rCost s ≤ 6)

/-- Restitution (`D = 4`): the seller performs iff its cost is at most `4`. -/
noncomputable def rR : S4 → B3 → ℝ := rPlay 4 fun s => decide (rCost s ≤ 4)

/-- The remedies world's welfare table. -/
noncomputable def rW : RLaw → S4 → B3 → ℝ
  | .expectation => rE
  | .restitution => rR
  | .specific => rPlay 0 fun _ => true
  | .compensated => fun s b => if b = 2 then 0 else rR s b + (rE s 0 + rE s 1 - (rR s 0 + rR s 1)) / 2

/-- The remedies world with the feasible laws `F`. -/
noncomputable abbrev remM (F : Set RLaw) : Contract world3 := mk RLaw F rW fun _ _ _ => True

/-- In the remedies world expectation damages are in force as `ExpectationPlays` says (consistent). -/
theorem rem_expectation (F : Set RLaw) : ExpectationPlays (remM F) 0 1 6 4 rCost .expectation :=
  fun s => ⟨by simp [rW, rE, rPlay], by simp [rW, rE, rPlay]⟩

/-- In the remedies world restitution is a play of the contract: damages `4`, the seller performing iff its cost is
at most `4` (consistent). -/
theorem rem_restitution (F : Set RLaw) :
    Plays (remM F) 0 1 6 4 rCost .restitution 4 true fun s => decide (rCost s ≤ 4) :=
  fun s => ⟨by simp [rW, rR, rPlay], by simp [rW, rR, rPlay]⟩

/-- In the remedies world specific performance without renegotiation is a play of the contract: the seller performs
in every state (consistent). -/
theorem rem_specific (F : Set RLaw) : Plays (remM F) 0 1 6 4 rCost .specific 0 true fun _ => true :=
  fun s => ⟨by simp [rW, rPlay], by simp [rW, rPlay]⟩

/-- Restitution misallocates when the cost is `5`: the seller breaches although performing is efficient. -/
theorem rem_misallocates (F : Set RLaw) :
    ∃ s, (remM F).welfare .restitution s 0 + (remM F).welfare .restitution s 1 <
      (remM F).welfare .expectation s 0 + (remM F).welfare .expectation s 1 :=
  damages_misallocate (rem_restitution F) (rem_expectation F)
    ⟨((0 : Fin 2), (1 : Fin 2)), Or.inl ⟨by norm_num [rCost], by norm_num [rCost]⟩⟩

/-- In the remedies world the dolphin, the one other being, gets the same under every law. -/
theorem rem_rest (F : Set RLaw) (l l' : RLaw) :
    ∀ s b, b ≠ 0 → b ≠ 1 → (remM F).welfare l s b ≤ (remM F).welfare l' s b := by
  intro s b h0 h1
  fin_cases b
  · exact absurd rfl h0
  · exact absurd rfl h1
  · cases l <;> cases l' <;> simp [rW, rE, rR, rPlay]

/-- **(b) Compensation is needed for every chooser.** With only expectation damages and restitution feasible (no way
to share the gain), both are justified: the utilitarian chooser prefers expectation damages
(`expectation_not_beaten`), the chooser `min (·, 0)` restitution, which never leaves the seller below nothing. -/
theorem remedies_without_compensation :
    (remM {.expectation, .restitution}).Justified .expectation ∧
      (remM {.expectation, .restitution}).Justified .restitution := by
  have hnb := expectation_not_beaten (C := remM {.expectation, .restitution}) (by decide) chance01
    (rem_restitution _) (rem_expectation _) (rem_misallocates _) (rem_rest _ _ _)
  refine ⟨⟨by simp, fun l' hl' => ?_⟩, ⟨by simp, fun l' hl' => ?_⟩⟩
  · rcases hl' with rfl | rfl
    · exact Contract.superior_irrefl _
    · exact hnb
  · rcases hl' with rfl | rfl
    · exact not_superior_mk ⟨fun x => min x 0, chooser_min 0, by
        norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, rW, rE, rR, rPlay, rCost, buyerPay, sellerWelfare]⟩
    · exact Contract.superior_irrefl _

/-- **(b) With compensation, and with specific performance feasible.** When the gain can be shared, restitution is
not justified (`remedy_not_justified`), and specific performance without renegotiation is not justified either:
expectation damages are better for some being and worse for none (`expectation_paretoBetter_specific`; the cost `8`
exceeds the buyer's value `6`). -/
theorem remedies_with_compensation :
    ¬ (remM Set.univ).Justified .restitution ∧ ¬ (remM Set.univ).Justified .specific := by
  refine ⟨remedy_not_justified (lC := .compensated) (rem_restitution _) (rem_expectation _) (rem_misallocates _)
    (rem_rest _ _ _) ⟨Set.mem_univ _, fun s => ⟨by simp [rW], by simp [rW], fun b h0 h1 => ?_⟩⟩, fun hj => ?_⟩
  · fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [rW, rE, rPlay]
  · exact hj.2 .expectation (Set.mem_univ _) (Contract.superior_of_paretoBetter
      (expectation_paretoBetter_specific (by decide) (rem_specific _) (rem_expectation _) (rem_rest _ _ _)
        ⟨((1 : Fin 2), (1 : Fin 2)), by norm_num [rCost]⟩))

/-! ### (c) The fraud world -/

/-- The laws of the fraud world: contracts induced by fraud enforced, or voidable. -/
inductive FLaw
  | enforce
  | voidable
  deriving DecidableEq

/-- Individual 1 sells to individual 0. When 1 is the bad actor (states `(1, _)`) it has nothing honest to sell:
under enforcement it defrauds 0 (price `3` for what is worth `1` to 0, cost `1` and effort `1` to 1: the victim ends
at `-2`, the fraudster at `1`); under voidability fraud does not pay, so it does not trade. When 1 is good, honest
trade gives each `2`. The dolphin gets `1`. -/
noncomputable def fW : FLaw → S4 → B3 → ℝ
  | .enforce, s, b => if b = 2 then 1 else if s.1 = 1 then (if b = 0 then -2 else 1) else 2
  | .voidable, s, b => if b = 2 then 1 else if s.1 = 1 then 0 else 2

/-- The fraud world. -/
noncomputable abbrev fraudM : Contract world3 := mk FLaw Set.univ fW fun _ _ _ => True

/-- **(c) A consent defect is consistent, and voidability is derived.** In the fraud world the premise holds, so
enforcing contracts induced by fraud is not justified and voidability is. -/
theorem fraud_world :
    ConsentDefect fraudM 1 0 .enforce .voidable ∧ ¬ fraudM.Justified .enforce ∧ fraudM.Justified .voidable := by
  have hbad : ∀ s, fraudM.bad s 1 → s.1 = 1 := fun s hs => by
    rcases hs with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact h
  have hD : ConsentDefect fraudM 1 0 .enforce .voidable := by
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s b h1 h0 => ?_⟩
    · have := hbad s hs; simp [fW, this]
    · have := hbad s hs; norm_num [fW, this]
    · have : s.1 ≠ 1 := fun h => hs (Or.inr ⟨h, rfl⟩)
      simp [fW, this]
    · fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · simp [fW]
  have hs := hD.superior (by decide) chance01.symm (by decide) (fun s hs => by
    have := hbad s hs; norm_num [fW, this])
  refine ⟨hD, fun hj => hj.2 .voidable (Set.mem_univ _) hs, Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_asymm hs
  · exact Contract.superior_irrefl _

/-! ### (d) The standard-terms world -/

/-- The laws of the standard-terms world: enforce every unread term; enforce an unread term only where informed
parties would agree to it (the veil's rule); enforce no unread term. -/
inductive DLaw
  | all
  | veil
  | none
  deriving DecidableEq

/-- Individual 1 drafts, individual 0 reads (or cannot). Without unread terms each gets `2`. An efficient term gains
the drafter `3` and costs the reader `1`, and the price passes on `2` of it: each ends at `3`. An exploitative term
gains the drafter `1` and costs the reader `2`; enforced, it leaves the drafter at `4` and the reader at `1`. The
dolphin gets `1`. -/
noncomputable def dW : DLaw → S4 → B3 → ℝ
  | .all, _, b => if b = 0 then 1 else if b = 1 then 4 else 1
  | .veil, _, b => if b = 2 then 1 else 3
  | .none, _, b => if b = 2 then 1 else 2

/-- The standard-terms world. -/
noncomputable abbrev termsM : Contract world3 := mk DLaw Set.univ dW fun _ _ _ => True

/-- **(d) The veil's rule for unread terms is derived.** In the standard-terms world, enforcing every unread term is
not justified (`ExploitativeTerm.not_justified`), enforcing none is not justified (`efficientTerm_paretoBetter`), and
the rule that enforces an unread term only where informed parties would agree to it is justified. -/
theorem terms_world :
    ExploitativeTerm termsM 1 0 1 2 .all .veil ∧ ¬ termsM.Justified .all ∧ ¬ termsM.Justified .none ∧
      termsM.Justified .veil := by
  have hX : ExploitativeTerm termsM 1 0 1 2 .all .veil := by
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s b h1 h0 => ?_⟩
    · norm_num [dW]
    · norm_num [dW]
    · norm_num [dW]
    · fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · simp [dW]
  have hsup := hX.superior (by decide) chance01.symm (by norm_num) (by norm_num) (by decide)
  have hP : termsM.ParetoBetter .veil .none :=
    efficientTerm_paretoBetter (x := 1) (y := 0) (g := 3) (h := 1) (ρ := 2) (by decide)
      (fun s => by norm_num [dW]) (fun s => by norm_num [dW])
      (fun s b h1 h0 => by fin_cases b <;> simp_all [dW]) (by norm_num) (by norm_num) (Or.inl (by norm_num))
      ((0 : Fin 2), (0 : Fin 2))
  refine ⟨hX, fun hj => hj.2 .veil (Set.mem_univ _) hsup,
    fun hj => hj.2 .veil (Set.mem_univ _) (Contract.superior_of_paretoBetter hP), Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_asymm hsup
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_le hP.1

/-- A two-law world for (d) in which the reader (0) is the better off: `10`, against the drafter's `0`. Under
`true` (the veil's rule) the exploitative term is left out; under `false` (enforce every term) the drafter includes it
(gain `1`, cost `2`): the reader ends at `8`, the drafter at `1`. The dolphin gets `1`. -/
noncomputable def dW' : Bool → S4 → B3 → ℝ
  | true, _, b => if b = 0 then 10 else if b = 1 then 0 else 1
  | false, _, b => if b = 0 then 8 else if b = 1 then 1 else 1

/-- The richer-reader world. -/
noncomputable abbrev termsM' : Contract world3 := mk Bool Set.univ dW' fun _ _ _ => True

/-- **(d) The premise that the term does not make the reader the better off (`weaker`) is needed.** Where the reader
is the richer, an exploitative term (gain `1` to the drafter, cost `2` to the reader) is a transfer to the poorer
side: every other field of `ExploitativeTerm` holds, but the law that enforces it is justified (the chooser
`min (·, 1)` prefers it). With compensation the premise is not needed. -/
theorem terms_weaker_needed :
    (∀ s, termsM'.welfare false s 1 = termsM'.welfare true s 1 + 1) ∧
      (∀ s, termsM'.welfare false s 0 = termsM'.welfare true s 0 - 2) ∧
      ¬ (∀ s, termsM'.welfare true s 0 - 2 ≤ termsM'.welfare true s 1) ∧ termsM'.Justified false := by
  refine ⟨fun s => by norm_num [dW'], fun s => by norm_num [dW'], fun h => ?_, Set.mem_univ _, fun l' _ => ?_⟩
  · have := h ((0 : Fin 2), (0 : Fin 2))
    norm_num [dW'] at this
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨fun x => min x 1, chooser_min 1, by
        norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, dW']⟩

/-! ### (e) The surrender world -/

/-- The laws of the surrender world: the surrender compelled; exit with expectation damages; the surrender not
enforced at all (void). -/
inductive SLaw
  | compel
  | exit
  | void
  deriving DecidableEq

/-- What going on costs the bound being: `9/2` when the counterparty (individual 1) is bad and abuses it, `1`
otherwise. -/
noncomputable def sCost (s : S4) : ℝ := if s.1 = 1 then 9 / 2 else 1

/-- Individual 0 binds itself to serve individual 1, paid `3`, for a service worth `4` to 1. Compelled, 0 gets
`3 - cost` and 1 gets `1`; with exit by expectation damages, 0 exits when the cost exceeds `4` and pays `4`;
void, nobody pays first (by (a)) and both get nothing. The dolphin gets nothing. -/
noncomputable def sW : SLaw → S4 → B3 → ℝ
  | .compel, s, b => if b = 0 then 3 - sCost s else if b = 1 then 1 else 0
  | .exit, s, b => if b = 0 then sellerWelfare 3 (sCost s) 4 true (decide (sCost s ≤ 4))
      else if b = 1 then buyerPay 4 3 4 true (decide (sCost s ≤ 4)) else 0
  | .void, _, _ => 0

/-- Under the compelling law individual 0 lacks its one liberty (to leave); the other laws leave every liberty free. -/
def sFree : SLaw → B3 → Unit → Prop
  | .compel, b, _ => b ≠ 0
  | _, _, _ => True

/-- The compelling law curtails 0's liberty because it enforces 0's own agreement to give it up. -/
def sBy (l : SLaw) (b : B3) (_ : Unit) : Prop := l = .compel ∧ b = 0

/-- Under the compelling law that surrender cannot be undone: performance is compelled and there is no exit, at any
price. (Under the other laws nothing is surrendered.) -/
def sIrr (l : SLaw) (b : B3) (_ : Unit) : Prop := l = .compel ∧ b = 0

/-- The surrender world with the feasible laws `F`. -/
noncomputable abbrev surM (F : Set SLaw) : Contract world3 := mk SLaw F sW sFree

/-- **The premise of (e) is consistent.** In the surrender world the compelling law and exit with expectation
damages are as `Surrender` says, whatever the feasible laws. -/
theorem sur_premise (F : Set SLaw) : Surrender (surM F) 1 0 4 3 sCost () .compel .exit := by
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s b h1 h0 => ?_, ?_, trivial, fun b w _ => trivial⟩
  · simp [sW]
  · norm_num [sW]
  · simp [sW]
  · simp [sW]
  · fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [sW]
  · simp [sFree]

/-- **(e) Ordinary exit and non-enforcement.** With exit by expectation damages feasible: compelling the surrender is
not justified (every chooser, G: `Surrender.not_justified`); exit with damages and non-enforcement are both justified
(the utilitarian chooser prefers exit, the chooser `min (·, 0)` non-enforcement), both curtail no liberty, both are
freest justified laws, and both are chosen within the rule (no enforced irreversible surrender); the compelling law,
whose surrender cannot be undone, breaks the rule. -/
theorem surrender_world :
    ¬ (surM Set.univ).Justified .compel ∧ (surM Set.univ).FreestJustified .exit ∧
      (surM Set.univ).FreestJustified .void ∧
      (surM Set.univ).JustifiedWithin {l | NoSurrenderEnforced (surM Set.univ) sBy sIrr l} .exit ∧
      (surM Set.univ).JustifiedWithin {l | NoSurrenderEnforced (surM Set.univ) sBy sIrr l} .void ∧
      ¬ NoSurrenderEnforced (surM Set.univ) sBy sIrr .compel := by
  have hP := sur_premise Set.univ
  have hbad : ∀ s, (surM Set.univ).bad s 1 → 4 < sCost s := fun s hs => by
    rcases hs with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · simp [sCost, h]; norm_num
  have hPar := hP.paretoBetter (by decide) ⟨((1 : Fin 2), (0 : Fin 2)), hbad _ (Or.inr ⟨rfl, rfl⟩)⟩
  have hEx : (surM Set.univ).Justified .exit := by
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l'
    · exact Contract.not_superior_of_le hPar.1
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨id, chooser_id, by
        norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, sW, sCost, buyerPay, sellerWelfare]⟩
  have hVo : (surM Set.univ).Justified .void := by
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l'
    · exact not_superior_mk ⟨fun x => min x 0, chooser_min 0, by
        norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, sW, sCost]⟩
    · exact not_superior_mk ⟨fun x => min x 0, chooser_min 0, by
        norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, sW, sCost, buyerPay, sellerWelfare]⟩
    · exact Contract.superior_irrefl _
  have hruleEx : NoSurrenderEnforced (surM Set.univ) sBy sIrr .exit := fun b w hb _ _ => hb trivial
  have hruleVo : NoSurrenderEnforced (surM Set.univ) sBy sIrr .void := fun b w hb _ _ => hb trivial
  exact ⟨hP.not_justified (by decide) (by decide) hbad (Set.mem_univ _),
    freestJustified_of_free hEx fun _ _ => trivial, freestJustified_of_free hVo fun _ _ => trivial,
    justifiedWithin_of_justified hEx hruleEx, justifiedWithin_of_justified hVo hruleVo,
    hP.breaks_rule ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩

/-- **(e) Where the surrender is irreversible, the rule is needed, and non-enforcement is the freest justified law.**
If the being cannot pay the damages (so no exit it can use exists: only the compelling law and non-enforcement are
feasible), the veil alone does not decide: both are justified (the utilitarian chooser prefers the compelled
surrender, `min (·, 0)` non-enforcement). Non-enforcement curtails no liberty and is the freest justified law; the
compelling law is not (`not_freestJustified_of_freer`); the rule (no enforced irreversible surrender) chooses
non-enforcement. -/
theorem irreversible_world :
    (surM {.compel, .void}).Justified .compel ∧ (surM {.compel, .void}).Justified .void ∧
      (surM {.compel, .void}).FreestJustified .void ∧ ¬ (surM {.compel, .void}).FreestJustified .compel ∧
      (surM {.compel, .void}).JustifiedWithin {l | NoSurrenderEnforced (surM {.compel, .void}) sBy sIrr l} .void ∧
      ¬ NoSurrenderEnforced (surM {.compel, .void}) sBy sIrr .compel := by
  have hC : (surM {.compel, .void}).Justified .compel := by
    refine ⟨by simp, fun l' hl' => ?_⟩
    rcases hl' with rfl | rfl
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨id, chooser_id, by norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, sW, sCost]⟩
  have hV : (surM {.compel, .void}).Justified .void := by
    refine ⟨by simp, fun l' hl' => ?_⟩
    rcases hl' with rfl | rfl
    · exact not_superior_mk ⟨fun x => min x 0, chooser_min 0, by
        norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, sW, sCost]⟩
    · exact Contract.superior_irrefl _
  have hP := sur_premise {.compel, .void}
  exact ⟨hC, hV, freestJustified_of_free hV fun _ _ => trivial,
    not_freestJustified_of_freer hV (fun _ _ _ => trivial) trivial hP.curtails,
    justifiedWithin_of_justified hV fun b w hb _ _ => hb trivial, hP.breaks_rule ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩


/-- **(e) The cascade's freedom step does not deliver the rule.** In the irreversible world, with non-enforcement as
the lift of the curtailment and every being able to judge its own good, the compelling law passes the strict ex ante
weighing of the cascade's freedom step (step 1, `WeighedFreedomStrict`: "in doubt, freedom"): the
utilitarian chooser counts the counterparty's gain from the bound service as protection that strictly outweighs the
bound being's freedom (`4` against `5`, in chance-weighted totals over the four states), even with the being's own
losses from binding itself left out. So the rule (no enforced irreversible surrender) is not derived from the veil or
the cascade: it must rank above the veil, as `Lex.Freedom` proposed (`JustifiedWithin`). -/
theorem irreversible_weighedStrict :
    Contract.WeighedFreedomStrict (surM {.compel, .void}) (fun _ _ => True) (fun _ _ _ => .void) .compel := by
  intro b x hb _
  have hb0 : b = 0 := by
    by_contra h
    exact hb h
  subst hb0
  refine Filter.Eventually.of_forall fun T => ?_
  rw [valueP_mk, value_mk]
  unfold Contract.judged
  norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, sW, sCost]

/-- **The same for the weak weighing** (the earlier, weak freedom step, `WeighedFreedom`): the compelling law passes it too
(`WeighedFreedomStrict.weighed`). -/
theorem irreversible_weighed :
    Contract.WeighedFreedom (surM {.compel, .void}) (fun _ _ => True) (fun _ _ _ => .void) .compel :=
  irreversible_weighedStrict.weighed

end Small

end Lex.Contracts
