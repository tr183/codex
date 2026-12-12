/-
Lex.PropertyII: original acquisition, finders, good-faith purchase, registries, adverse possession, servitudes and
the dead hand, zoning, tenancy, congestion charges. Articles 004.20, 004.43, 004.44, 004.45, 004.46, 004.47 and 006.64.

MOVED: `costlier_not_justified` to the core (`Contract.costlier_not_justified`; deprecated alias at
the end); the model builder is `Worlds.Space4.spaceC` (moved from Lex.Space); `TenureGain` is an instance of the
core's `Contract.Tenancy` (`TenureGain.toTenancy`).

IMPORTS: `Lex.Space` (Barzel's race lemma `Space.race_dissipates`, `Space.Race`, `Space.Race.not_justified`, `Contract.superior_of_trust` (was
`Space.trust_superior`), and the model builder `Worlds.Space4.spaceC` (was `Space.Models.spaceC`); it brings CostBenefit, International, Standing, Catastrophe, MarketFailures,
Tax, Environment and the rest) and `Lex.Property` (Coase's `Property.reached`, `reached_absent`).

PREMISES. The veil (`Contract.Justified`, later generations behind it); G1–G3 (every model here has four actors and
one bad actor per state: `Worlds.Space4.spaceC_badMinority`); I1 (a self-interested party takes what pays: a searcher
searches, a finder returns, a bearer of a loss avoids it, a landlord raises the rent or evicts, exactly when it pays);
the code's choice that disapproval is not harm (`Contract.Disapproval`). "Every chooser" means every increasing concave φ
(Rawls and Harsanyi at once); where fewer, the theorem says which. Premises introduced: `Exclusion`, `TenureGain`,
and the hypotheses of the theorems (the race of `Space.Race`; transfers, `Contract.Transfers`, for the cost
comparisons; `Disapproval.Only` for the dead hand).

WHAT IS DERIVED
(1) Original acquisition (004.43). First possession of a resource of known value is rejected where an auction or equal
  shares leave every racer better off (`firstPossession_not_justified`, every chooser, from `Space.race_dissipates`).
  Discovery: the least sufficient reward is `k / p` (`searches_iff`); without a reward nothing is found
  (`noReward_no_search`, `noReward_not_justified`, every chooser); first possession of a discovery is efficient
  (`firstPossession_discovery_efficient`, `leastReward_le_iff`), and the least sufficient reward with the rest in
  trust is superior to the finder keeping all (`leastReward_superior`: every chooser weakly, the cautious strictly).
  Finders: a finder returns exactly when the reward covers its cost (`returns_iff`); a reward equal to the cost beats
  no reward (`reward_not_justified`, every chooser) and beats "finder keeps" in the role lottery when the thing is
  worth more to its owner than to the finder plus the cost (`reward_beats_keeping`, every chooser).
(2) Good-faith purchase and registries (004.44). The cheaper avoider (`borne`, `cheaper_avoider_le`,
  `cheaper_avoider_lt`); the good-faith rule costs the smaller of the two assignments (`goodFaith_rule_cost`); the
  rule that puts the loss on the dearer avoider is rejected given transfers (`dearerAvoider_not_justified`, every
  chooser, via `Contract.costlier_not_justified`). Registries pay exactly when the checking they save covers their cost
  (`registry_pays_iff`); the register is conclusive for a good-faith buyer (`register_conclusive`).
(3) Adverse possession (004.45). The best period falls as the owner's checking gets cheaper (`period_mono`) and as old
  titles get dearer to prove (`period_anti_proof`); against a registered owner no period is best
  (`registered_no_best`); `period_instance` shows the hypotheses consistent.
(4) Servitudes and the dead hand (004.46). A servitude is best agreed at creation (`servitude_at_creation`, with
  `Property.reached`); a later generation cannot bargain with the dead (`dead_cannot_bargain`); ending a restriction at
  the lapse of its purpose is never worse, and strictly better where the lapse costs something (`terminate_at_lapse_ge`,
  `terminate_at_lapse_gt`); the perpetual restriction is not justified (`perpetual_not_justified`, every chooser): after
  the lapse it serves only disapproval of the owner's self-regarding use, which the veil does not count.
(5) Zoning (004.47). Zoning passes the capture test against covenants and nuisance law (`zoning_capture_test`, from
  `Contract.Regulation.capture_test`); an exclusion is regressive (`Exclusion.regressive`); its net gain at
  equal standing (`Exclusion.netGain`); the incumbents' level adopts every exclusion (`local_gain_pos`); an exclusion
  costing the movers at least what it gains the incumbents is rejected (`Exclusion.not_justified`, every chooser), so
  it is weighed at a level that reaches the movers (I4(7)).
(6) Tenancy (004.20). A ceiling below the market rent cuts supply (`ceiling_supply_le`, `ceiling_supply_lt`), makes a
  shortage (`ceiling_shortage`) and misallocates (`swap_gain`); rent control is rejected given transfers
  (`rentControl_not_justified`, every chooser). Hold-up: at will the tenant never invests in the place
  (`atWill_heldUp`, `stays_iff`), with rent indexed to the market it invests exactly when worth it
  (`indexed_invests_iff`); eviction with compensation equal to the tenant's loss is efficient and beats every other
  compensation rule (`compensated_eviction_best`), at will evicts too often (`atWill_evicts_too_often`), a ban too
  rarely (`ban_evicts_too_rarely`); tenancy at will is rejected where tenure gains (`TenureGain.not_justified`, every
  chooser; `TenureGain` is the core's `Contract.Tenancy`, `TenureGain.toTenancy`).
(7) Congestion (006.64). The congestion charge is the commons charge (`congestion_charge_not_justified`, every chooser,
  from `CostBenefit.charge_not_justified`); a charge uniform over the day loses where congestion differs
  (`peak_loss_pos`, `uniform_charge_not_justified`, every chooser).

MODELS (consistent and needed; all over `Worlds.Space4.spaceC`, G3). Consistent: `finder_consistent`,
`discovery_consistent`, `deadHand_consistent`, `exclusion_consistent` (with `wZon_exclusion`),
`rentControl_consistent`, `tenure_consistent`, `goodFaith_consistent` (with `transfers_GF`: the transfers premise holds
in a model). Needed: `finder_needed` (`u + c ≤ v`), `deadHand_needed` (the lapse), `exclusion_band` (the net
condition; the choosers split above it), `rentControl_needs_transfers` (transfers), `tenure_needed` (the landlord's
loss). Cited: `Space.Models.race_needed` (a rival who can preempt), `Property.Models.no_redistribution_justified`
(transfers, for the cost comparisons).

NOT DERIVABLE, AND THE SUGGESTED RANK (no rule above the veil is added)
1. Auction against equal shares for new resources: a distribution choice under transfers; DEFAULT auction, proceeds per
   being (Space S1–S2, the equal-rights step).
2. The size of a discovery reward above `k / p`, and a finder's reward where its cost cannot be shown: the legislature
   (a share of the value fixed by law, DEFAULT).
3. Where the thing is worth more to the finder than to its owner net of the cost (`finder_needed`), the choosers
   split; DEFAULT return for a reward (the owner may sell).
4. The lengths of periods (adverse possession, the maximum duration of restrictions): weighings for the legislature,
   bounded by `period_mono`, `period_anti_proof`, `registered_no_best`.
5. Exclusions whose gain exceeds the movers' loss (`exclusion_band`): the weighing of I4(3), made at a level that
   reaches the movers (I4(7)).
6. Rent control where no transfer is feasible (`rentControl_needs_transfers`): the choosers split; the core's
   transfers premise holds for a polity with a tax-and-transfer system, so the ceiling is rejected (Lex.DoubleDistortion).

CHOICES MADE. PII1 new resources by auction
(DEFAULT) or equal shares, first possession only for ownerless movables and as a discovery reward; PII2 the least
sufficient discovery reward, the rest in trust; PII3 finders return for a reward equal to their costs (a share of the
value where costs are not shown); PII4 good-faith purchase by the cheaper avoider (entrusted: buyer; stolen or lost:
owner; money and bearer instruments: buyer); PII5 registries for land, ships, aircraft and large computation clusters,
conclusive for good-faith buyers, with a registry fund for owners; PII6 no adverse possession against a registered
owner, a period for open possession otherwise; PII7 servitudes run with the land when registered, end or are modified
when their purpose lapses, with a maximum duration renewable by the living; PII8 zoning only under the capture test,
charges before bans, exclusionary restrictions at a level reaching the movers; PII9 no rent ceilings, rent indexed to
the market for sitting tenants, eviction without fault with notice and compensation of the tenant's specific loss,
housing allowances by transfer; PII10 congestion charges at the marginal congestion cost, varying with time and place.
-/
import Lex.Space
import Lex.Property

open Finset Filter Topology

namespace Lex.PropertyII

open Contract

/-! ## 0. A shared tool: the costlier rule is rejected under transfers

Moved to the core: `Contract.costlier_not_justified` (also Lex.CostBenefit's), used below for the
cheaper-avoider rules of good-faith purchase, registries and adverse possession, and against rent control. -/

/-! ## 1. Original acquisition: first possession, discovery, finders (004.43) -/

section FirstPossession

variable {W : World} {C : Contract W}

/-- **(a) First possession of a resource of known value is not justified (every chooser; Barzel 1968).** Restated
from `Lex.Space` for every new resource on Earth or beyond it (land, a seam, a band of spectrum, an orbital slot, a
block of computation): where the resource goes to whoever claims it first, rivals race and the rent is dissipated
(`Space.race_dissipates`), so every racer ends no better off than without it (`Space.Race.welfare_le`); an auction or
equal shares that leave every racer better off, and nobody else worse off, beat it. No transfers premise is needed. -/
theorem firstPossession_not_justified [Nonempty C.State] {G : Finset W.Being} {lr : C.Law} {base : W.Being → ℝ}
    {V : ℝ} {c : ℝ → ℝ} {win : C.State → W.Being} {t : C.State → ℝ} {e : C.State → W.Being → ℝ}
    (hR : Space.Race C G lr base V c win t e) {la : C.Law} (hla : la ∈ C.feasible)
    (hgain : ∀ s b, b ∈ G → base b < C.welfare la s b)
    (hout : ∀ s b, b ∉ G → C.welfare lr s b ≤ C.welfare la s b) : ¬ C.Justified lr :=
  hR.not_justified hla hgain hout

/-- A searcher's expected net gain from searching for a resource of unknown location: it succeeds with chance `p`,
then receives the reward `R`, and searching costs `k` whether or not it succeeds. Not searching gives 0. -/
def searchPay (p R k : ℝ) : ℝ := p * R - k

/-- **(b) The least sufficient reward for discovery.** A self-interested searcher (I1) searches exactly when its
expected net gain is not negative, that is, when the reward is at least `k / p`, the cost of searching over the
chance of success. -/
theorem searches_iff {p R k : ℝ} (hp : 0 < p) : 0 ≤ searchPay p R k ↔ k / p ≤ R := by
  unfold searchPay
  rw [div_le_iff₀ hp]
  constructor <;> intro h <;> linarith

/-- **(b) Without a reward nothing is found.** If searching costs anything, a searcher that may keep nothing of what
it finds does not search: a resource whose location is unknown stays undiscovered. -/
theorem noReward_no_search {p k : ℝ} (hk : 0 < k) : searchPay p 0 k < 0 := by
  unfold searchPay
  linarith

/-- **(b) First possession of what is discovered makes the searcher search exactly when the search is worth it.**
If the finder keeps the find, worth `V`, it searches exactly when `k ≤ p V`: when the expected find covers the
search. So first possession of a discovery is efficient (Lueck 1995), and so is every reward of at least `k / p`
that is paid exactly then. -/
theorem firstPossession_discovery_efficient {p V k : ℝ} : 0 ≤ searchPay p V k ↔ k ≤ p * V := by
  unfold searchPay
  constructor <;> intro h <;> linarith

/-- **(b) The least sufficient reward is no more than the find exactly when the search is worth it.** -/
theorem leastReward_le_iff {p V k : ℝ} (hp : 0 < p) : k / p ≤ V ↔ k ≤ p * V := by
  rw [div_le_iff₀ hp, mul_comm]

/-- **(b) A discovery reward is required where it is feasible (every chooser).** Under `lN` nobody is rewarded for
finding, so nothing is found and every being of `G` has its welfare `base b`; under `lR` the finder `f` is rewarded
and gains `g > 0` in expectation (the find is worth more than the search), and no being is worse off. Then `lN` is not
justified. -/
theorem noReward_not_justified {lN lR : C.Law} (hR : lR ∈ C.feasible) {f : W.Being}
    (hle : ∀ s b, C.welfare lN s b ≤ C.welfare lR s b) (hf : ∃ s, C.welfare lN s f < C.welfare lR s f) :
    ¬ C.Justified lN := by
  obtain ⟨s, hs⟩ := hf
  exact not_justified_of_better hR hle ⟨s, f, hs⟩

/-- **(b) The least sufficient reward, the rest in trust, is superior to the finder keeping everything (every chooser
weakly, the cautious chooser strictly).** The beings of `G` have equal chances and the same welfare `x` without the
find. Under `lR` the finder `f` keeps the whole net find, `x + g`; under `lT` it receives only the least sufficient
reward (which leaves it as well off as not searching) and the net find `g` is held in trust and paid out equally,
`x + g / |G|` to each. Beings outside `G` fare alike. With at least two beings in `G`, `lT` is superior to `lR`
(`Contract.superior_of_equalize`, Jensen). The location rent of a discovery belongs to every being, as in
`Contract.superior_of_trust`; the finder is paid what makes it search. -/
theorem leastReward_superior [Nonempty C.State] [DecidableEq W.Being] {G : Finset W.Being} {f : W.Being} (hf : f ∈ G)
    (h2 : 2 ≤ G.card) {lR lT : C.Law} {w0 x g : ℝ} (hg : 0 < g) (hch : ∀ b ∈ G, C.chance b = w0)
    (hRf : ∀ s, C.welfare lR s f = x + g) (hRo : ∀ s b, b ∈ G → b ≠ f → C.welfare lR s b = x)
    (hT : ∀ s b, b ∈ G → C.welfare lT s b = x + g / G.card)
    (hout : ∀ s b, b ∉ G → C.welfare lR s b = C.welfare lT s b) : C.Superior lT lR := by
  have hc : (0 : ℝ) < G.card := by exact_mod_cast (show 0 < G.card by omega)
  refine superior_of_equalize hch (m := fun _ => x + g / G.card) (fun s b hb => hT s b hb) (fun s => ?_) hout ?_
  · show ∑ b ∈ G, C.welfare lR s b ≤ (G.card : ℝ) * (x + g / G.card)
    rw [← Finset.add_sum_erase G _ hf, hRf s,
      Finset.sum_congr rfl fun b hb => hRo s b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb),
      Finset.sum_const, Finset.card_erase_of_mem hf, nsmul_eq_mul, Nat.cast_sub (by omega)]
    apply le_of_eq
    field_simp
    push_cast
    ring
  · obtain ⟨s₀⟩ := ‹Nonempty C.State›
    have : ∃ b ∈ G, b ≠ f := by
      by_contra hne
      push Not at hne
      have : G ⊆ {f} := fun b hb => Finset.mem_singleton.2 (hne b hb)
      have := Finset.card_le_card this
      simp at this
      omega
    obtain ⟨b, hb, hbf⟩ := this
    refine ⟨s₀, b, hb, ?_⟩
    rw [hRo s₀ b hb hbf]
    show x < x + g / G.card
    have : 0 < g / G.card := div_pos hg hc
    linarith

/-- **(c) A finder returns a lost thing exactly when the reward covers its cost (I1).** Returning costs the finder
`c` (search, care, delivery); with the reward `r` it returns exactly when `c ≤ r`. -/
theorem returns_iff {r c : ℝ} : 0 ≤ r - c ↔ c ≤ r := sub_nonneg

/-- **(c) A reward equal to the finder's cost beats no reward (every chooser).** Under `lN` the finder owes the thing
back but is paid nothing, so (by I1, when returning costs anything) it does not bother and the owner loses the thing,
worth `v` to it; under `lR` the finder is paid its cost `c < v` and returns it. The owner is better off, the finder no
worse off, and if nobody else is worse off, `lN` is not justified. -/
theorem reward_not_justified {lN lR : C.Law} (hR : lR ∈ C.feasible) {o fi : W.Being} {xo xf v c : ℝ}
    (hcv : c < v) (hNo : ∀ s, C.welfare lN s o = xo - v) (hRo : ∀ s, C.welfare lR s o = xo - c)
    (hNf : ∀ s, C.welfare lN s fi = xf) (hRf : ∀ s, C.welfare lR s fi = xf)
    (hout : ∀ s b, b ≠ o → b ≠ fi → C.welfare lN s b ≤ C.welfare lR s b) [Nonempty C.State] :
    ¬ C.Justified lN := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine not_justified_of_better hR (fun s b => ?_) ⟨s₀, o, by rw [hNo, hRo]; linarith⟩
  by_cases hbo : b = o
  · subst hbo; rw [hNo, hRo]; linarith
  · by_cases hbf : b = fi
    · subst hbf; rw [hNf, hRf]
    · exact hout s b hbo hbf

/-- **(c) Return for a reward beats "finder keeps", for every chooser, in the role lottery.** Behind the veil one is
as likely to be the loser as the finder. Under "finder keeps" the owner loses `v` and the finder gains `u` (what the
thing is worth to it); under return for a reward equal to the cost `c`, the owner loses `c` and the finder nets 0.
If the thing is worth at least as much to its owner as to the finder plus the cost of returning it (`u + c ≤ v`),
every chooser prefers the reward rule: `φ (x - v) + φ (x + u) ≤ φ (x - c) + φ x` (`Contract.spread_le`). -/
theorem reward_beats_keeping {φ : ℝ → ℝ} (hφ : Chooser φ) {x c u v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hv : u + c ≤ v) : φ (x - v) + φ (x + u) ≤ φ (x - c) + φ x :=
  spread_le hφ (by linarith) (by linarith) (by linarith)

end FirstPossession

/-! ## 2. Transfer by a non-owner: good-faith purchase and registries (004.44) -/

section GoodFaith

variable {W : World} {C : Contract W}

/-- The expected cost of a loss `L` borne by a party whose cost of avoiding it is `a`: a self-interested bearer (I1)
avoids it exactly when avoiding is cheaper, so the cost is `min a L`. -/
noncomputable def borne (a L : ℝ) : ℝ := min a L

/-- **The cheaper avoider (Baird and Jackson 1984).** Putting a loss on the party who can avoid it more cheaply never
costs more than putting it on the other: if `a ≤ b`, `borne a L ≤ borne b L`; strictly where the cheaper avoidance
is worth taking (`a < L`) and the other party's is dearer (`a < b`). -/
theorem cheaper_avoider_le {a b L : ℝ} (hab : a ≤ b) : borne a L ≤ borne b L :=
  min_le_min_right L hab

/-- The strict form of `cheaper_avoider_le`. -/
theorem cheaper_avoider_lt {a b L : ℝ} (hab : a < b) (haL : a < L) : borne a L < borne b L := by
  unfold borne
  rw [min_eq_left haL.le]
  exact lt_min hab haL

/-- **The good-faith rule as a cheaper-avoider rule.** When a non-owner sells an owner's thing, the loss `L` falls on
the owner (cost of prevention `aO`: choosing whom to entrust it to, or guarding against theft) or on the buyer (cost of
checking title `kB`). The rule that lets the good-faith buyer win when `aO < kB` and the owner win otherwise costs
exactly the smaller of the two assignments' costs. -/
theorem goodFaith_rule_cost (aO kB L : ℝ) :
    (if aO < kB then borne aO L else borne kB L) = min (borne aO L) (borne kB L) := by
  unfold borne
  split_ifs with h
  · exact (min_eq_left (min_le_min_right L h.le)).symm
  · exact (min_eq_right (min_le_min_right L (not_lt.1 h))).symm

/-- **(a) The rule that puts the loss on the dearer avoider is not justified, given transfers (every chooser).** The
owner `o` and buyer `bu` share a total `κ s` less the cost of the loss rule. Under `lD` the loss falls on the party
whose avoidance costs `b`, under `lC` on the party whose avoidance costs `a < b`, with `a < L`. With transfers between
them (the price adjusts), `lD` is not justified. Entrusted goods: the owner chose whom to trust, so `a` is the owner's
and the good-faith buyer wins. Stolen goods: the owner cannot cheaply prevent theft, while the buyer can check where
the goods came from, so `a` is the buyer's and the owner wins. -/
theorem dearerAvoider_not_justified [Nonempty C.State] [DecidableEq W.Being] {o bu : W.Being} (hT : Transfers C {o, bu}) {lD lC : C.Law}
    (hC : lC ∈ C.feasible) {κ : C.State → ℝ} {a b L : ℝ} (hab : a < b) (haL : a < L)
    (hout : ∀ s c, c ∉ ({o, bu} : Finset W.Being) → C.welfare lD s c ≤ C.welfare lC s c)
    (hD : ∀ s, total C {o, bu} lD s = κ s - borne b L) (hCt : ∀ s, total C {o, bu} lC s = κ s - borne a L) :
    ¬ C.Justified lD :=
  costlier_not_justified hT hC hout hD hCt (cheaper_avoider_lt hab haL)

/-- **(b) A registry pays exactly when the checking it saves covers its cost.** Over `n` transactions, a registry
lowers each buyer's cost of checking title from `k` to `kr`, at a fixed cost `R`: it is worth keeping exactly when
`R ≤ n (k - kr)`. High-value assets traded often (land, ships, aircraft, large computation clusters) pass the test;
ordinary movables do not. -/
theorem registry_pays_iff (n k kr R : ℝ) : 0 ≤ n * (k - kr) - R ↔ R ≤ n * (k - kr) := sub_nonneg

/-- **(b) A register's content is conclusive for a good-faith buyer.** Where a registry exists, the residual loss is
from an error in the register. The registered owner can watch its own entry at a cost `m` (and the registry can
insure its errors), while a buyer can look behind the register only at a cost `k > m`: the owner (or the registry's
fund) is the cheaper avoider, so the buyer who relied on the register wins (BGB § 892's rule), as
`cheaper_avoider_lt` says. -/
theorem register_conclusive {m k L : ℝ} (hmk : m < k) (hmL : m < L) : borne m L < borne k L :=
  cheaper_avoider_lt hmk hmL

end GoodFaith

/-! ## 3. Adverse possession (004.45) -/

section Adverse

/-- **The period falls as checking gets cheaper.** The social cost of a period `T` after which title passes to an
open possessor is `c · a T + g T`: the owner checks on its property at a cost per unit of time that falls with the
period (`a` strictly decreasing), weighted by its cost of checking `c`, and courts bear the cost `g T` of proving
titles up to `T` old. If `T` is a best period (in the set `D` of allowed periods) when checking costs `c`, and `T'`
when it costs `c' < c`, then `T' ≤ T`. -/
theorem period_mono {a g : ℝ → ℝ} {D : Set ℝ} (ha : StrictAntiOn a D) {c c' T T' : ℝ} (hcc : c' < c)
    (hTD : T ∈ D) (hT'D : T' ∈ D) (hT : ∀ S ∈ D, c * a T + g T ≤ c * a S + g S)
    (hT' : ∀ S ∈ D, c' * a T' + g T' ≤ c' * a S + g S) : T' ≤ T := by
  by_contra h
  push Not at h
  have h1 := hT T' hT'D
  have h2 := hT' T hTD
  have h3 : a T' < a T := ha hTD hT'D h
  nlinarith [mul_pos (sub_pos.2 hcc) (sub_pos.2 h3)]

/-- **The period falls as old titles get dearer to prove.** With the cost `a T + λ · g T`, where proving a title
gets dearer the older it is (`g` strictly increasing): if `T` is a best period for `λ` and `T'` for `λ' > λ`, then
`T' ≤ T`. -/
theorem period_anti_proof {a g : ℝ → ℝ} {D : Set ℝ} (hg : StrictMonoOn g D) {lam lam' T T' : ℝ}
    (hll : lam < lam') (hTD : T ∈ D) (hT'D : T' ∈ D) (hT : ∀ S ∈ D, a T + lam * g T ≤ a S + lam * g S)
    (hT' : ∀ S ∈ D, a T' + lam' * g T' ≤ a S + lam' * g S) : T' ≤ T := by
  by_contra h
  push Not at h
  have h1 := hT T' hT'D
  have h2 := hT' T hTD
  have h3 : g T < g T' := hg hTD hT'D h
  nlinarith [mul_pos (sub_pos.2 hll) (sub_pos.2 h3)]

/-- **Against a registered owner no period is best.** Where title is proved from a register, its proof does not get
dearer with age (`g` constant). If checking costs anything (`0 < c`) and its cost per unit of time falls with the
period, every period is beaten by a longer one: the best rule lets no period run against the registered owner. -/
theorem registered_no_best {a : ℝ → ℝ} (ha : StrictAnti a) {c g0 : ℝ} (hc : 0 < c) (T : ℝ) :
    c * a (T + 1) + g0 < c * a T + g0 := by
  have := ha (show T < T + 1 by linarith)
  nlinarith

/-- **A concrete instance of `period_mono`'s hypotheses** (they are consistent): with `a T = -T`, `g T = T²` on all
reals, the best period is 1 when checking costs 2 and 0 when it costs nothing. -/
theorem period_instance :
    (∀ S ∈ (Set.univ : Set ℝ), 2 * (-(1 : ℝ)) + 1 ^ 2 ≤ 2 * (-S) + S ^ 2) ∧
      (∀ S ∈ (Set.univ : Set ℝ), 0 * (-(0 : ℝ)) + 0 ^ 2 ≤ 0 * (-S) + S ^ 2) := by
  refine ⟨fun S _ => by nlinarith [sq_nonneg (S - 1)], fun S _ => by nlinarith [sq_nonneg S]⟩

end Adverse

/-! ## 4. Servitudes and the dead hand (004.46) -/

section Servitudes

variable {W : World} {C : Contract W}

/-- **(a) A servitude is best agreed when the land is divided.** A servitude internalizes a spillover between
neighbouring plots: agreed, the neighbours reach the joint surplus `S` less the cost `τ` of agreeing; without it they
are left with the default `d < S`. When the land is divided the bargaining is cheap (`τ0`, with `d < S - τ0`); later,
between whoever then owns the plots, it is dear (`τ1 > τ0`). The surplus reached is strictly larger at creation
(`Property.reached`): servitudes that run with the land are efficient where they internalize a spillover. -/
theorem servitude_at_creation {S d τ0 τ1 : ℝ} (hd : d < S - τ0) (hτ : τ0 < τ1) :
    Property.reached S d τ1 < Property.reached S d τ0 := by
  unfold Property.reached
  rw [max_eq_right hd.le]
  exact max_lt hd (by linarith)

/-- **(b) A later generation cannot bargain with the dead.** A restriction set by a being now dead can be bought
off only from that being; the bargaining cost is prohibitive (`S - d ≤ τ`), so the default stands whatever it costs
(`Property.reached_absent`). -/
theorem dead_cannot_bargain {S d τ : ℝ} (h : S - d ≤ τ) : Property.reached S d τ = d :=
  Property.reached_absent h

/-- **(b) Ending a restriction when its purpose lapses is never worse.** A restriction yields its purpose's value
`v t` and costs the burdened owner `c t` in each period `t`. From the period `T0` on its purpose has lapsed for good
(`v t ≤ c t`). Over any horizon `N`, the restriction that ends at the lapse yields at least what the perpetual
restriction yields. -/
theorem terminate_at_lapse_ge {v c : ℕ → ℝ} {T0 : ℕ} (hlapse : ∀ t, T0 ≤ t → v t ≤ c t) (N : ℕ) :
    ∑ t ∈ range N, (v t - c t) ≤ ∑ t ∈ range (min T0 N), (v t - c t) := by
  rw [← Finset.sum_range_add_sum_Ico _ (min_le_right T0 N)]
  have : ∑ t ∈ Finset.Ico (min T0 N) N, (v t - c t) ≤ 0 := by
    refine Finset.sum_nonpos fun t ht => ?_
    have ht' := Finset.mem_Ico.1 ht
    have : T0 ≤ t := by
      rcases le_total T0 N with h | h
      · rw [min_eq_left h] at ht'; exact ht'.1
      · rw [min_eq_right h] at ht'; omega
    linarith [hlapse t this]
  linarith

/-- **(b) Strictly, where the lapse costs something within the horizon.** If in some period `t1 < N` after the lapse
the restriction costs strictly more than its purpose is worth, ending it at the lapse yields strictly more. -/
theorem terminate_at_lapse_gt {v c : ℕ → ℝ} {T0 : ℕ} (hlapse : ∀ t, T0 ≤ t → v t ≤ c t) {N t1 : ℕ}
    (h1 : T0 ≤ t1) (h1N : t1 < N) (hlt : v t1 < c t1) :
    ∑ t ∈ range N, (v t - c t) < ∑ t ∈ range (min T0 N), (v t - c t) := by
  rw [← Finset.sum_range_add_sum_Ico _ (min_le_right T0 N)]
  have hmem : t1 ∈ Finset.Ico (min T0 N) N := Finset.mem_Ico.2 ⟨(min_le_left T0 N).trans h1, h1N⟩
  have : ∑ t ∈ Finset.Ico (min T0 N) N, (v t - c t) < 0 := by
    refine Finset.sum_neg' (fun t ht => ?_) ⟨t1, hmem, by linarith⟩
    have ht' := Finset.mem_Ico.1 ht
    have : T0 ≤ t := by
      rcases le_total T0 N with h | h
      · rw [min_eq_left h] at ht'; exact ht'.1
      · rw [min_eq_right h] at ht'; omega
    linarith [hlapse t this]
  linarith

/-- **(b) The dead hand is not justified (every chooser).** Under `lP` a restriction binds every later owner of the
land forever; under `lM` it ends (or is modified) once its purpose has lapsed. After the lapse the restriction gives
no being anything but the satisfaction of a wish about what the owner `h` does with its own land: disapproval of
`h`'s self-regarding use, which the veil does not count (`Contract.Disapproval`). That is the premise
`D.Only lP lM h`. If `h` (in the cases that matter, a being of a later generation, who could not bargain with the
creator) is never worse off under `lM` and better off in some state, `lP` is not justified. -/
theorem perpetual_not_justified (D : Disapproval C) {lP lM : C.Law} {h : W.Being} (hM : lM ∈ C.feasible)
    (hO : D.Only lP lM h) (hle : ∀ s, C.welfare lP s h ≤ C.welfare lM s h)
    (hlt : ∃ s, C.welfare lP s h < C.welfare lM s h) : ¬ C.Justified lP := by
  obtain ⟨s₀, hs₀⟩ := hlt
  refine not_justified_of_better hM (fun s b => ?_) ⟨s₀, h, hs₀⟩
  by_cases hb : b = h
  · subst hb; exact hle s
  · exact D.welfare_le_of_only hO s b hb

end Servitudes

/-! ## 5. Land use and zoning: the capture test, and the movers counted (004.47) -/

section Zoning

variable {W : World} {C : Contract W}

open Classical in
/-- **(a) Zoning must pass the capture test against covenants and nuisance law.** Read `Contract.Regulation`
with `lf` the private-law baseline (covenants, servitudes, nuisance law, charges for spillovers) and `lz` the zoning
law, whose office `r` may be captured (by G, with positive chance). A justified zoning law satisfies
`P_bad · Rbad + P_good · Rgood ≤ P · (S* - m)`: its expected cost, capture included, is at most the cost of the
spillovers the private-law baseline leaves (`Contract.Regulation.capture_test`). -/
theorem zoning_capture_test {G : Finset W.Being} {lf lz : C.Law} {base : W.Being → ℝ} {m : ℝ}
    {y : C.State → ℝ} (hR : Contract.Regulation C G lf lz base m y) (h : C.Justified lz)
    (hlf : lf ∈ C.feasible) (hG : G.Nonempty) {r : W.Being} {Sstar Rgood Rbad : ℝ}
    (hgood : ∀ s, ¬ C.bad s r → y s = Sstar - Rgood) (hbadr : ∀ s, C.bad s r → y s = Sstar - Rbad) :
    (∑ s ∈ C.states.filter (C.bad · r), C.prob s) * Rbad +
      (∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s) * Rgood ≤
      (∑ s ∈ C.states, C.prob s) * (Sstar - m) :=
  hR.capture_test h hlf hG hgood hbadr

/-- **Premise (an exclusionary restriction).** Under `lz` (a restriction on building, adopted where the movers are
not counted) each incumbent of `I` gains `g ≥ 0` (scarcity raises what its home is worth) and each mover of `M`, kept
out, loses `d ≥ 0`, against the open law `lo`; nobody else is affected. The incumbents stand, under `lo`, at or above
the level `mid`, the movers at or below it: the restriction takes from those who are no better off and gives to those
who are no worse off. -/
structure Exclusion [DecidableEq W.Being] (C : Contract W) (I M : Finset W.Being) (lo lz : C.Law) (g d mid : ℝ) : Prop where
  disj : Disjoint I M
  hg : 0 ≤ g
  hd : 0 ≤ d
  inc : ∀ s b, b ∈ I → C.welfare lz s b = C.welfare lo s b + g
  mov : ∀ s b, b ∈ M → C.welfare lz s b = C.welfare lo s b - d
  out : ∀ s b, b ∉ I ∪ M → C.welfare lz s b = C.welfare lo s b
  inc_above : ∀ s b, b ∈ I → mid ≤ C.welfare lo s b
  mov_below : ∀ s b, b ∈ M → C.welfare lo s b ≤ mid

/-- **(b) The local criterion adopts every exclusion.** A level whose voters are the incumbents alone counts only
their gain, `|I| g`, which is positive whenever they gain at all: it adopts the restriction however much it costs the
movers (Fischel's homevoters). -/
theorem local_gain_pos {I : Finset W.Being} {g : ℝ} (hg : 0 < g) (hI : I.Nonempty) : 0 < (I.card : ℝ) * g :=
  mul_pos (by exact_mod_cast hI.card_pos) hg

variable [DecidableEq W.Being] {I M : Finset W.Being} {lo lz : C.Law} {g d mid : ℝ}

/-- An exclusionary restriction is a regressive move (`Contract.Regressive`): it takes only from positions at or
below `mid` and gives only to positions at or above it. -/
theorem Exclusion.regressive (hE : Exclusion C I M lo lz g d mid) : Regressive C lz lo mid := by
  intro s b
  unfold Contract.Sorted
  by_cases hI : b ∈ I
  · rw [hE.inc s b hI]
    exact ⟨fun _ => hE.inc_above s b hI, fun h => absurd h (by linarith [hE.hg])⟩
  · by_cases hM : b ∈ M
    · rw [hE.mov s b hM]
      exact ⟨fun h => absurd h (by linarith [hE.hd]), fun _ => hE.mov_below s b hM⟩
    · rw [hE.out s b (by simp only [Finset.mem_union, not_or]; exact ⟨hI, hM⟩)]
      exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩

/-- **The net gain of an exclusion, counted at equal standing.** If the incumbents and movers have the same chance
`w0`, then over every long enough horizon the veil-weighted net gain of the restriction is
`P · w0 · (|I| g - |M| d)`, with `P` the total weight of the states: every mover counts as much as every incumbent. -/
theorem Exclusion.netGain (hE : Exclusion C I M lo lz g d mid) {w0 : ℝ} (hch : ∀ b ∈ I ∪ M, C.chance b = w0) :
    ∀ᶠ T in atTop, netGain C lz lo T = (∑ s ∈ C.states, C.prob s) * w0 * (I.card * g - M.card * d) := by
  filter_upwards [eventually_value_sub (I ∪ M) (fun s b hb => hE.out s b hb) id] with T hT
  rw [← value_id_sub, hT]
  unfold Contract.delta
  have key : ∀ s, ∑ b ∈ I ∪ M, C.prob s * C.chance b * (id (C.welfare lz s b) - id (C.welfare lo s b)) =
      C.prob s * w0 * (I.card * g - M.card * d) := by
    intro s
    rw [Finset.sum_union hE.disj]
    have h1 : ∑ b ∈ I, C.prob s * C.chance b * (id (C.welfare lz s b) - id (C.welfare lo s b)) =
        ∑ _b ∈ I, C.prob s * w0 * g := Finset.sum_congr rfl fun b hb => by
      rw [hch b (Finset.mem_union_left _ hb)]
      simp only [id, hE.inc s b hb]
      ring
    have h2 : ∑ b ∈ M, C.prob s * C.chance b * (id (C.welfare lz s b) - id (C.welfare lo s b)) =
        ∑ _b ∈ M, C.prob s * w0 * (-d) := Finset.sum_congr rfl fun b hb => by
      rw [hch b (Finset.mem_union_right _ hb)]
      simp only [id, hE.mov s b hb]
      ring
    rw [h1, h2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun s _ => key s, ← Finset.sum_mul, ← Finset.sum_mul]

/-- **(b) An exclusion that costs the movers at least what it gains the incumbents is not justified (every
chooser).** Under `Exclusion` with equal standing, some mover losing (`d > 0`), and `|I| g ≤ |M| d`, the open law is
superior: the veil counts the movers, who are no better off than the incumbents
(`Contract.not_justified_of_regressive`). So a restriction on moving into a place, building restrictions that keep
movers out included, is weighed at a level that reaches the movers (I4(7)); the incumbents' level alone would adopt it
(`local_gain_pos`). -/
theorem Exclusion.not_justified [Nonempty C.State] (hE : Exclusion C I M lo lz g d mid) {w0 : ℝ}
    (hch : ∀ b ∈ I ∪ M, C.chance b = w0) (hlo : lo ∈ C.feasible) (hd : 0 < d) (hM : M.Nonempty)
    (hnet : (I.card : ℝ) * g ≤ M.card * d) : ¬ C.Justified lz := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  obtain ⟨b₀, hb₀⟩ := hM
  have hw0 : 0 ≤ w0 := by rw [← hch b₀ (Finset.mem_union_right _ hb₀)]; exact (C.chance_pos b₀).le
  have hP : 0 ≤ ∑ s ∈ C.states, C.prob s := Finset.sum_nonneg fun s _ => (C.prob_pos s).le
  refine not_justified_of_regressive hlo hE.regressive ⟨s₀, b₀, by rw [hE.mov s₀ b₀ hb₀]; linarith⟩ ?_
  filter_upwards [hE.netGain hch] with T hT
  rw [hT]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hP hw0) (by linarith)

end Zoning

/-! ## 6. Tenancy: rent control rejected, security of tenure derived (004.20) -/

section Tenancy

/-- **(a) A rent ceiling below the market rent reduces the supply of homes.** With supply `S` increasing in the rent,
a ceiling `pc` at or below the market rent `ps` leaves at most the market's supply. -/
theorem ceiling_supply_le {S : ℝ → ℝ} (hS : Monotone S) {pc ps : ℝ} (h : pc ≤ ps) : S pc ≤ S ps := hS h

/-- **(a) Strictly, where supply responds.** -/
theorem ceiling_supply_lt {S : ℝ → ℝ} (hS : StrictMono S) {pc ps : ℝ} (h : pc < ps) : S pc < S ps := hS h

/-- **(a) A binding ceiling makes a shortage.** With supply strictly increasing and demand strictly decreasing in the
rent, and the market clearing at `ps` (`S ps = D ps`), a ceiling `pc < ps` leaves more homes demanded than supplied:
the homes must then be rationed by something other than price (queues, connections, incumbency). -/
theorem ceiling_shortage {S D : ℝ → ℝ} (hS : StrictMono S) (hD : StrictAnti D) {pc ps : ℝ} (heq : S ps = D ps)
    (h : pc < ps) : S pc < D pc := by
  have h1 := hS h
  have h2 := hD h
  linarith

/-- **(a) Rationing without price misallocates.** If the homes go to the tenants of `A` and some tenant `i` in `A`
values its home less than a tenant `j` outside `A` (as rationing by queue or incumbency allows), giving `i`'s home to
`j` raises the total value the homes yield: the market rent would make that move, the ceiling forbids it. -/
theorem swap_gain {ι : Type*} [DecidableEq ι] {A : Finset ι} {v : ι → ℝ} {i j : ι} (hi : i ∈ A)
    (hij : v i < v j) : ∑ b ∈ A, v b < ∑ b ∈ A.erase i, v b + v j := by
  rw [← Finset.add_sum_erase A v hi]
  linarith

/-- The part of a location-specific value `z` (its moving costs, what it has built into the place) that a sitting
tenant keeps: an at-will landlord (`atWill = true`) can raise the rent by up to `z` without losing the tenant, who
would lose `z` by leaving, so it keeps nothing; under rent indexed to the market rent for comparable homes it keeps
`z`. -/
def keeps (atWill : Bool) (z : ℝ) : ℝ := if atWill then 0 else z

/-- A tenant stays after a rent rise `δ` exactly when the rise is at most what it would lose by leaving, `z`: the
at-will landlord's rise can take all of `z`. -/
theorem stays_iff {z δ : ℝ} : 0 ≤ z - δ ↔ δ ≤ z := sub_nonneg

/-- **(b) Hold-up: at will, the tenant never invests in the place.** An investment costing `k > 0` whose value `z` is
specific to the place is taken by the next rent rise, so the tenant's net from investing is negative. -/
theorem atWill_heldUp {k z : ℝ} (hk : 0 < k) : keeps true z - k < 0 := by
  simp only [keeps, ↓reduceIte]
  linarith

/-- **(b) With the rent indexed to the market, the tenant invests exactly when the investment is worth it.** -/
theorem indexed_invests_iff {k z : ℝ} : 0 ≤ keeps false z - k ↔ k ≤ z := by
  simp only [keeps, Bool.false_eq_true, ↓reduceIte]
  exact sub_nonneg

/-- The net social gain of the evictions a self-interested landlord makes when evicting without fault requires it to
pay the tenant `K`: it evicts when its own gain `f` from getting the home back exceeds `K`; the eviction gains `f` and
costs the tenant `q` (its moving costs and the location-specific value it loses). -/
noncomputable def evictGain (f q K : ℝ) : ℝ := if K < f then f - q else 0

/-- **(b) Compensation equal to the tenant's loss makes evictions efficient.** With `K = q` the landlord evicts
exactly when its gain exceeds the tenant's loss, and no other compensation rule (at will, `K = 0`, or any other `K`)
yields more. -/
theorem compensated_eviction_best (f q K : ℝ) : evictGain f q K ≤ evictGain f q q := by
  unfold evictGain
  split_ifs with h1 h2 h2 <;> linarith

/-- **(b) At will, landlords evict too often.** Where the landlord gains less than the tenant loses (`0 < f < q`),
an at-will landlord evicts all the same, at a net loss. -/
theorem atWill_evicts_too_often {f q : ℝ} (hf : 0 < f) (hfq : f < q) : evictGain f q 0 < evictGain f q q := by
  have hn : ¬ q < f := not_lt.2 hfq.le
  simp only [evictGain, hf, hn, ↓reduceIte]
  linarith

/-- **(b) A ban on eviction evicts too rarely.** Where the landlord gains more than the tenant loses, the compensated
eviction gains `f - q > 0`, which a ban (no eviction ever) forgoes. -/
theorem ban_evicts_too_rarely {f q : ℝ} (h : q < f) : 0 < evictGain f q q := by
  simp only [evictGain, h, ↓reduceIte]
  linarith

variable {W : World} {C : Contract W}

/-- **Premise (security of tenure gains).** Under `lA` the landlord `ll` may raise the rent at will and evict without
compensation; under `lS` the rent follows the market rent for comparable homes and eviction without fault requires
notice no shorter than the move and compensation of the tenant's specific loss. The tenant `tn` is never worse off
under `lS` and better off in some state (it keeps what it built into the place); the landlord is never worse off (it
still gets the market rent, and evicts whenever its gain exceeds the tenant's loss, paying it); nobody else is worse
off. This is the core's `Contract.Tenancy` (premise N, from Lex.Cyberspace) with the compensation added
(`TenureGain.toTenancy`). -/
structure TenureGain (C : Contract W) (lA lS : C.Law) (ll tn : W.Being) : Prop where
  ne : ll ≠ tn
  tenant_le : ∀ s, C.welfare lA s tn ≤ C.welfare lS s tn
  tenant_lt : ∃ s, C.welfare lA s tn < C.welfare lS s tn
  landlord_le : ∀ s, C.welfare lA s ll ≤ C.welfare lS s ll
  others_le : ∀ s c, c ≠ tn → c ≠ ll → C.welfare lA s c ≤ C.welfare lS s c

/-- **Premise `TenureGain` is the core's premise N** (`Contract.Tenancy`, from Lex.Cyberspace): one premise for
hosting and for tenancy, the landlord as the host and the tenant as the hosted being. -/
theorem TenureGain.toTenancy {lA lS : C.Law} {ll tn : W.Being} (h : TenureGain C lA lS ll tn) :
    Contract.Tenancy C lA lS ll tn :=
  ⟨h.ne, h.tenant_le, h.tenant_lt, h.landlord_le, h.others_le⟩

/-- **(b) Tenancy at will is not justified where security of tenure gains (every chooser)** (the core's
`Contract.Tenancy.not_justified`). -/
theorem TenureGain.not_justified {lA lS : C.Law} {ll tn : W.Being} (h : TenureGain C lA lS ll tn)
    (hS : lS ∈ C.feasible) : ¬ C.Justified lA :=
  h.toTenancy.not_justified hS

/-- **(a), (c) Rent control is not justified, given transfers (every chooser).** Under the ceiling `lc` the landlords
and tenants `G` share their total under the market law `lm` less the deadweight loss `dw > 0` (fewer homes, homes
held by those who value them less). With transfers among them (housing allowances paid through the tax-and-transfer
system, `Contract.Transfers`), the market law with the transfers that give the tenants what the ceiling gave them is
better for some being and worse for none. The redistributive aim is met by transfers, not by a price ceiling
(Lex.DoubleDistortion). -/
theorem rentControl_not_justified [Nonempty C.State] {G : Finset W.Being} (hT : Transfers C G) {lc lm : C.Law}
    (hm : lm ∈ C.feasible) {κ : C.State → ℝ} {dw : ℝ} (hdw : 0 < dw)
    (hout : ∀ s b, b ∉ G → C.welfare lc s b ≤ C.welfare lm s b) (hc : ∀ s, total C G lc s = κ s - dw)
    (hmk : ∀ s, total C G lm s = κ s) : ¬ C.Justified lc :=
  costlier_not_justified hT hm hout hc (y := 0) (fun s => by rw [hmk s]; ring) hdw

end Tenancy

/-! ## 7. Congestion charges (006.64; Vickrey 1963) -/

section Congestion

variable {W : World} {C : Contract W}

/-- **A road is a commons; the congestion charge is its charge (every chooser).** Each trip slows every other user
by `h`; with `n` users the charge per trip `(n - 1) h`, rebated equally per being, beats every other uniform charge,
free use (`t = 0`) included (`CostBenefit.charge_not_justified`, Vickrey 1963). No transfers premise is needed. -/
theorem congestion_charge_not_justified [Nonempty C.State] {G : Finset W.Being} {lO lC : C.Law} {n : ℕ}
    {a h t : ℝ} (hC : lC ∈ C.feasible) (ht : t ≠ ((n : ℝ) - 1) * h) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hO : ∀ s b, b ∈ G → C.welfare lO s b = CostBenefit.commonsW n a h (a - t))
    (hCw : ∀ s b, b ∈ G → C.welfare lC s b = CostBenefit.commonsW n a h (a - ((n : ℝ) - 1) * h))
    (hout : ∀ s b, b ∉ G → C.welfare lO s b ≤ C.welfare lC s b) : ¬ C.Justified lO :=
  CostBenefit.charge_not_justified hC ht hb₀ hO hCw hout

/-- **A charge uniform over the day loses where congestion differs.** With two periods (peak and off-peak) whose
trips slow the others by `h1 ≠ h2`, and at least two users, any single charge `t` loses a positive amount against the
two charges `(n - 1) h1` and `(n - 1) h2`. -/
theorem peak_loss_pos {n : ℕ} {h1 h2 t : ℝ} (hn : (n : ℝ) ≠ 1) (hh : h1 ≠ h2) :
    0 < (t - ((n : ℝ) - 1) * h1) ^ 2 / 2 + (t - ((n : ℝ) - 1) * h2) ^ 2 / 2 := by
  have hne : t - ((n : ℝ) - 1) * h1 ≠ 0 ∨ t - ((n : ℝ) - 1) * h2 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hh
    have : ((n : ℝ) - 1) * (h1 - h2) = 0 := by linarith [hc.1, hc.2]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (by linarith : (n : ℝ) = 1) hn
    · linarith
  rcases hne with h | h
  · have := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h))
    nlinarith [sq_nonneg (t - ((n : ℝ) - 1) * h2)]
  · have := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h))
    nlinarith [sq_nonneg (t - ((n : ℝ) - 1) * h1)]

/-- **Charges vary with congestion (every chooser).** Each user of `G` makes trips in two periods. Under `lU` one
charge `t` applies in both; under `lV` each period's charge is `(n - 1) hk`, its own marginal harm; revenue is rebated
equally in both. If the periods differ (`h1 ≠ h2`), there are at least two users, and nobody outside `G` is worse off
under `lV`, then `lU` is not justified. -/
theorem uniform_charge_not_justified [Nonempty C.State] {G : Finset W.Being} {lU lV : C.Law} {n : ℕ}
    {a1 a2 h1 h2 t : ℝ} (hV : lV ∈ C.feasible) (hn : (n : ℝ) ≠ 1) (hh : h1 ≠ h2) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hU : ∀ s b, b ∈ G → C.welfare lU s b =
      CostBenefit.commonsW n a1 h1 (a1 - t) + CostBenefit.commonsW n a2 h2 (a2 - t))
    (hVw : ∀ s b, b ∈ G → C.welfare lV s b =
      CostBenefit.commonsW n a1 h1 (a1 - ((n : ℝ) - 1) * h1) +
        CostBenefit.commonsW n a2 h2 (a2 - ((n : ℝ) - 1) * h2))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lV s b) : ¬ C.Justified lU := by
  have e1 := CostBenefit.commons_gain n a1 h1 t
  have e2 := CostBenefit.commons_gain n a2 h2 t
  have hpos := peak_loss_pos (t := t) hn hh
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine not_justified_of_better hV (fun s b => ?_) ⟨s₀, b₀, ?_⟩
  · by_cases hb : b ∈ G
    · rw [hU s b hb, hVw s b hb]; linarith
    · exact hout s b hb
  · rw [hU s₀ b₀ hb₀, hVw s₀ b₀ hb₀]; linarith

end Congestion

/-! ## 8. Models: every premise consistent with the axioms and G3, and needed

Every model is `Worlds.Space4.spaceC` (moved from Lex.Space): four individuals, 0 and 1 of the present generation on Earth, 2 of
the next generation on Earth, 3 of the next generation in a colony; four equally likely states with one bad actor in
each, so G1–G3 hold (`Worlds.Space4.spaceC_badMinority`); every axiom of `Lex.Axioms` holds for any welfare table. -/

namespace Models

open Worlds.Space4

/-! ### Finders (004.43(c)) -/

/-- Who has lost the thing in each state: being 0 in states 0 and 1, being 1 in states 2 and 3 (the role lottery). -/
def ownerF (s : Fin 4) : B4 := if s.val < 2 then 0 else 1

/-- Who finds it: the other one. -/
def finderF (s : Fin 4) : B4 := if s.val < 2 then 1 else 0

/-- **The finder model** (owner's value `v = 4`, finder's value `u = 2`, cost of returning `c = 1`): `true` is return
for a reward equal to the cost (owner −1, finder 0), `false` is "finder keeps" (owner −4, finder +2). Beings 2 and 3
are unaffected. -/
noncomputable def wFind (l : Bool) (s : Fin 4) (b : B4) : ℝ :=
  if b = ownerF s then (if l then -1 else -4) else if b = finderF s then (if l then 0 else 2) else 0

/-- Each state's sum, for any valuation: under both laws, the owner, the finder and two bystanders. -/
theorem wFind_state (φ : ℝ → ℝ) (l : Bool) (s : Fin 4) :
    ∑ b : B4, φ (wFind l s b) = φ (if l then -1 else -4) + φ (if l then 0 else 2) + 2 * φ 0 := by
  fin_cases s <;> simp [wFind, ownerF, finderF, Fin.sum_univ_four] <;> ring

/-- **Finders: the premise `u + c ≤ v` is consistent with the axioms and G3, and "finder keeps" is rejected**: return
for a reward equal to the cost is superior (every chooser weakly, by `reward_beats_keeping`; the utilitarian strictly),
so "finder keeps" is not justified. -/
theorem finder_consistent :
    (spaceC Bool Set.univ wFind fun _ _ => 2).Superior true false ∧
      ¬ (spaceC Bool Set.univ wFind fun _ _ => 2).Justified false ∧
      BadMinority (spaceC Bool Set.univ wFind fun _ _ => 2) := by
  have hsup : (spaceC Bool Set.univ wFind fun _ _ => 2).Superior true false := by
    refine ⟨fun φ hφ => Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩, id, chooser_id,
      Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩
    · rw [spaceC_value hT, spaceC_value hT]
      simp only [wFind_state, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Bool.false_eq_true, ↓reduceIte]
      have := reward_beats_keeping hφ (x := 0) (c := 1) (u := 2) (v := 4) (by norm_num) (by norm_num)
        (by norm_num)
      norm_num at this
      push_cast
      linarith
    · rw [spaceC_value hT, spaceC_value hT]
      simp only [wFind_state, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Bool.false_eq_true, ↓reduceIte]
      norm_num
  exact ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, spaceC_badMinority⟩

/-- **The finder model with `u + c > v`** (the thing is worth 2 to its owner and 3 to the finder; returning costs 1):
`true` is return for the cost (owner −1, finder 0), `false` "finder keeps" (owner −2, finder +3). -/
noncomputable def wFind2 (l : Bool) (s : Fin 4) (b : B4) : ℝ :=
  if b = ownerF s then (if l then -1 else -2) else if b = finderF s then (if l then 0 else 3) else 0

/-- Each state's sum in the second finder model. -/
theorem wFind2_state (φ : ℝ → ℝ) (l : Bool) (s : Fin 4) :
    ∑ b : B4, φ (wFind2 l s b) = φ (if l then -1 else -2) + φ (if l then 0 else 3) + 2 * φ 0 := by
  fin_cases s <;> simp [wFind2, ownerF, finderF, Fin.sum_univ_four] <;> ring

/-- **The premise `u + c ≤ v` is needed**: where the finder values the thing more than its owner does, net of the
cost of returning it, both rules are justified: the utilitarian prefers "finder keeps" (it gains 1 against −1 in each
state), the cautious chooser `min (·, -1)` return for a reward. The default (return for a reward) then rests on the
cascade, not on the veil alone. -/
theorem finder_needed : (spaceC Bool Set.univ wFind2 fun _ _ => 2).Justified false ∧
    (spaceC Bool Set.univ wFind2 fun _ _ => 2).Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [spaceC_value hT, spaceC_value hT]
      simp only [wFind2_state, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Bool.false_eq_true, ↓reduceIte]
      norm_num
  · cases l'
    · refine not_superior_of_floor (t := -1) (fun s b => ?_) ⟨0, 0, ?_⟩
      · show (-1 : ℝ) ≤ wFind2 true s b
        unfold wFind2; split_ifs <;> simp_all
      · show wFind2 false 0 0 < -1
        simp [wFind2, ownerF]
    · exact superior_irrefl _

/-! ### Discovery (004.43(b)) -/

/-- **The discovery model**: law 0 rewards no finder (nothing is found, everyone 0); law 1 lets the finder 0 keep the
whole net find 4; law 2 pays the finder its least sufficient reward and holds the net find in trust, 1 to each of the
four beings. -/
noncomputable def wDisc (l : Fin 3) (_ : Fin 4) (b : B4) : ℝ :=
  if l = 0 then 0 else if l = 1 then (if b = 0 then 4 else 0) else 1

/-- **Discovery: the premises are consistent with the axioms and G3.** No reward is rejected (every chooser:
`noReward_not_justified`); the least sufficient reward with the rest in trust is superior to the finder keeping all
(`leastReward_superior`); and the trust law is justified (no law gives every position at least 1 and beats it). -/
theorem discovery_consistent :
    ¬ (spaceC (Fin 3) Set.univ wDisc fun _ _ => 2).Justified 0 ∧
      (spaceC (Fin 3) Set.univ wDisc fun _ _ => 2).Superior 2 1 ∧
      (spaceC (Fin 3) Set.univ wDisc fun _ _ => 2).Justified 2 ∧
      BadMinority (spaceC (Fin 3) Set.univ wDisc fun _ _ => 2) := by
  have : Nonempty (spaceC (Fin 3) Set.univ wDisc fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  refine ⟨noReward_not_justified (lR := 1) (f := 0) (Set.mem_univ _) (fun s b => ?_) ⟨0, ?_⟩, ?_, ?_,
    spaceC_badMinority⟩
  · show wDisc 0 s b ≤ wDisc 1 s b
    by_cases hb : b = 0 <;> simp [wDisc, hb]
  · show wDisc 0 0 0 < wDisc 1 0 0
    norm_num [wDisc]
  · refine leastReward_superior (G := (Finset.univ : Finset B4)) (f := (0 : B4)) (Finset.mem_univ _) (by simp) (w0 := 1) (x := 0)
      (g := 4) (by norm_num) (fun _ _ => rfl) (fun s => ?_) (fun s b _ hb => ?_) (fun s b _ => ?_)
      (fun s b hb => absurd (Finset.mem_univ b) hb)
    · show wDisc 1 s 0 = 0 + 4
      norm_num [wDisc]
    · show wDisc 1 s b = 0
      simp [wDisc, hb]
    · show wDisc 2 s b = 0 + 4 / (Finset.univ : Finset B4).card
      simp [wDisc, Finset.card_univ]
  · refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    fin_cases l'
    · exact not_superior_of_floor (t := 1) (fun s b => by show (1 : ℝ) ≤ wDisc 2 s b; simp [wDisc])
        ⟨0, 0, by show wDisc 0 0 0 < 1; simp [wDisc]⟩
    · exact not_superior_of_floor (t := 1) (fun s b => by show (1 : ℝ) ≤ wDisc 2 s b; simp [wDisc])
        ⟨0, 1, by show wDisc 1 0 1 < 1; simp [wDisc]⟩
    · exact superior_irrefl _

/-! ### The dead hand (004.46(b)) -/

/-- **The dead-hand model.** Being 0 (present generation) set a restriction whose purpose has lapsed; being 2 (next
generation) owns the burdened land. `false` keeps the restriction forever (0 at 2, 2 at 1); `true` ends it (2 at 3).
Being 0's welfare is 2 either way as the veil counts it; under `true` it feels 1 and disapproves by 1. -/
noncomputable def wDead (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then 2 else if b = 2 then (if l then 3 else 1) else 0

/-- The model's disapproval: under `true`, being 0 feels 1 and its disapproval of the owner's use is 1. -/
noncomputable def dDead : Disapproval (spaceC Bool Set.univ wDead fun _ _ => 2) where
  felt l s b := if l = true ∧ b = 0 then 1 else wDead l s b
  disapproval l _ b := if l = true ∧ b = 0 then 1 else 0
  disapproval_nonneg := fun l _ b => by split_ifs <;> simp_all
  welfare_eq := fun l s b => by
    show wDead l s b = _ + _
    by_cases h : l = true ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h
      norm_num [wDead]
    · simp only [h, ↓reduceIte, add_zero]

/-- **The dead hand: the premise is consistent with the axioms and G3, and the perpetual restriction is rejected
(every chooser).** After the lapse, ending the restriction costs the creator only disapproval (`dDead`, `Only`), and
the later owner gains. -/
theorem deadHand_consistent : dDead.Only false true 2 ∧
    ¬ (spaceC Bool Set.univ wDead fun _ _ => 2).Justified false ∧
    BadMinority (spaceC Bool Set.univ wDead fun _ _ => 2) := by
  have hO : dDead.Only false true 2 := by
    intro s c hc2
    show (if false = true ∧ c = 0 then 1 else wDead false s c) - (if true = true ∧ c = 0 then 1 else wDead true s c)
      ≤ (if true = true ∧ c = 0 then 1 else 0) - (if false = true ∧ c = 0 then 1 else 0)
    by_cases hc : c = 0
    · subst hc; norm_num [wDead]
    · simp [hc, hc2, wDead]
  refine ⟨hO, perpetual_not_justified dDead (lM := true) (Set.mem_univ _) hO (fun s => ?_) ⟨0, ?_⟩,
    spaceC_badMinority⟩
  · show wDead false s 2 ≤ wDead true s 2
    norm_num [wDead]
  · show wDead false 0 2 < wDead true 0 2
    norm_num [wDead]

/-- **A restriction that still protects someone.** Being 1 is a neighbour whom the restriction protects (3 under it,
0 without); the owner 2 gains 2 from its end (1 to 3). -/
noncomputable def wDead2 (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 1 then (if l then 0 else 3) else if b = 2 then (if l then 3 else 1) else 0

/-- **The lapse premise is needed**: a restriction whose end costs a neighbour a real loss (not disapproval) may be
justified: here keeping it is (the utilitarian prefers it, 4 against 3 in each state). Only restrictions whose purpose
has lapsed fall under `perpetual_not_justified`. -/
theorem deadHand_needed : (spaceC Bool Set.univ wDead2 fun _ _ => 2).Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact superior_irrefl _
  · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    rw [spaceC_value hT, spaceC_value hT]
    simp [wDead2, Fin.sum_univ_four]

/-! ### Exclusionary zoning (004.47(b)) -/

/-- **The zoning model.** Incumbents 0 and 1 (welfare 3 under the open law) gain `g` from a restriction; movers 2 and
3 (welfare 1, next generation, one of them in a colony: movers include later generations) lose `d`. -/
noncomputable def wZon (g d : ℝ) (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 ∨ b = 1 then (if l then 3 + g else 3) else (if l then 1 - d else 1)

/-- The model satisfies the exclusion premise for any `0 ≤ g`, `0 ≤ d`, with `mid = 2`. -/
theorem wZon_exclusion {g d : ℝ} (hg : 0 ≤ g) (hd : 0 ≤ d) :
    Exclusion (spaceC Bool Set.univ (wZon g d) fun _ _ => 2) {0, 1} {2, 3} false true g d 2 where
  disj := by decide
  hg := hg
  hd := hd
  inc := fun s b hb => by
    show wZon g d true s b = wZon g d false s b + g
    have : b = 0 ∨ b = 1 := by simpa using hb
    simp [wZon, this]
  mov := fun s b hb => by
    show wZon g d true s b = wZon g d false s b - d
    have : b = 2 ∨ b = 3 := by simpa using hb
    rcases this with rfl | rfl <;> simp [wZon]
  out := fun s b hb => by
    exfalso; apply hb; fin_cases b <;> simp
  inc_above := fun s b hb => by
    show (2 : ℝ) ≤ wZon g d false s b
    have : b = 0 ∨ b = 1 := by simpa using hb
    simp [wZon, this]
    norm_num
  mov_below := fun s b hb => by
    show wZon g d false s b ≤ 2
    have : b = 2 ∨ b = 3 := by simpa using hb
    rcases this with rfl | rfl <;> simp [wZon]

/-- **Exclusion: consistent with the axioms and G3, and rejected (every chooser)** where the movers lose at least
what the incumbents gain (`g = 1`, `d = 2`: 2 ≤ 4). -/
theorem exclusion_consistent :
    ¬ (spaceC Bool Set.univ (wZon 1 2) fun _ _ => 2).Justified true ∧
      BadMinority (spaceC Bool Set.univ (wZon 1 2) fun _ _ => 2) := by
  have : Nonempty (spaceC Bool Set.univ (wZon 1 2) fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  refine ⟨(wZon_exclusion (by norm_num) (by norm_num)).not_justified (w0 := 1) (fun _ _ => rfl)
    (Set.mem_univ _) (by norm_num) ⟨2, by simp⟩ ?_, spaceC_badMinority⟩
  simp

/-- **The net condition is needed, and the choosers split above it**: where the incumbents gain more than the movers
lose (`g = 3`, `d = 1`), both the restriction and the open law are justified: the utilitarian prefers the restriction
(12 against 8 in each state), the cautious chooser `min (·, 1)` the open law (the movers fall to 0). The weighing
belongs to a level that counts the movers (I4(3), (7)), not to the incumbents alone. -/
theorem exclusion_band : (spaceC Bool Set.univ (wZon 3 1) fun _ _ => 2).Justified true ∧
    (spaceC Bool Set.univ (wZon 3 1) fun _ _ => 2).Justified false := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [spaceC_value hT, spaceC_value hT]
      simp [wZon, Fin.sum_univ_four]
      norm_num
    · exact superior_irrefl _
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_floor (t := 1) (fun s b => ?_) ⟨0, 2, ?_⟩
      · show (1 : ℝ) ≤ wZon 3 1 false s b
        unfold wZon; split_ifs <;> simp_all
      · show wZon 3 1 true 0 2 < 1
        simp [wZon]

/-! ### Rent control and security of tenure (004.20) -/

/-- **The rent model.** Landlord 0, tenant 1, bystanders 2 and 3 (at 2). Law 0: the market (landlord 4, tenant 1);
law 1: a rent ceiling (landlord 2, tenant 5/2: half a unit of deadweight); law 2: the market with a housing allowance
paid by transfer (landlord 9/4, tenant 11/4). -/
noncomputable def wRent (l : Fin 3) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then (if l = 0 then 4 else if l = 1 then 2 else 9 / 4)
  else if b = 1 then (if l = 0 then 1 else if l = 1 then 5 / 2 else 11 / 4) else 2

/-- **Rent control: consistent with the axioms and G3, and rejected (every chooser)** where the market with a
transfer is feasible: law 2 is better than the ceiling for landlord and tenant and worse for no one. -/
theorem rentControl_consistent :
    ¬ (spaceC (Fin 3) Set.univ wRent fun _ _ => 2).Justified 1 ∧
      BadMinority (spaceC (Fin 3) Set.univ wRent fun _ _ => 2) := by
  refine ⟨not_justified_of_better (l' := 2) (Set.mem_univ _) (fun s b => ?_) ⟨0, 0, ?_⟩, spaceC_badMinority⟩
  · show wRent 1 s b ≤ wRent 2 s b
    unfold wRent; split_ifs <;> simp_all <;> norm_num
  · show wRent 1 0 0 < wRent 2 0 0
    norm_num [wRent]

/-- **Transfers are needed**: where only the market and the ceiling are feasible (no allowance), both are justified:
the utilitarian prefers the market (5 against 9/2 for the pair), the cautious chooser `min (·, 2)` the ceiling (the
tenant at 1 under the market). Rent control is rejected because transfers can do its redistributive work at less
cost (Lex.DoubleDistortion), not because the veil ignores the tenant. -/
theorem rentControl_needs_transfers :
    (spaceC (Fin 3) {0, 1} wRent fun _ _ => 2).Justified 0 ∧
      (spaceC (Fin 3) {0, 1} wRent fun _ _ => 2).Justified 1 := by
  refine ⟨⟨Or.inl rfl, fun l' hl' => ?_⟩, ⟨Or.inr rfl, fun l' hl' => ?_⟩⟩
  · rcases hl' with rfl | rfl
    · exact superior_irrefl _
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [spaceC_value hT, spaceC_value hT]
      simp [wRent, Fin.sum_univ_four]
      norm_num
  · rcases hl' with rfl | rfl
    · refine not_superior_of_floor (t := 2) (fun s b => ?_) ⟨0, 1, ?_⟩
      · show (2 : ℝ) ≤ wRent 1 s b
        unfold wRent; split_ifs <;> simp_all; norm_num
      · show wRent 0 0 1 < 2
        norm_num [wRent]
    · exact superior_irrefl _

/-- **The tenure model.** Landlord 0, tenant 1: `false` is tenancy at will (landlord 3, tenant 1: the tenant does not
invest, `atWill_heldUp`), `true` security of tenure with indexed rent and compensated eviction (landlord 3, tenant 2:
it invests). -/
noncomputable def wTen (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then 3 else if b = 1 then (if l then 2 else 1) else 0

/-- **Security of tenure: consistent with the axioms and G3, and tenancy at will rejected (every chooser).** -/
theorem tenure_consistent :
    TenureGain (spaceC Bool Set.univ wTen fun _ _ => 2) false true 0 1 ∧
      ¬ (spaceC Bool Set.univ wTen fun _ _ => 2).Justified false ∧
      BadMinority (spaceC Bool Set.univ wTen fun _ _ => 2) := by
  have h : TenureGain (spaceC Bool Set.univ wTen fun _ _ => 2) false true 0 1 :=
    { ne := by decide
      tenant_le := fun s => by show wTen false s 1 ≤ wTen true s 1; norm_num [wTen]
      tenant_lt := ⟨0, by show wTen false 0 1 < wTen true 0 1; norm_num [wTen]⟩
      landlord_le := fun s => by show wTen false s 0 ≤ wTen true s 0; norm_num [wTen]
      others_le := fun s c hc hl => by show wTen false s c ≤ wTen true s c; simp [wTen, hc, hl] }
  exact ⟨h, h.not_justified (Set.mem_univ _), spaceC_badMinority⟩

/-- **A tenure model in which the landlord loses more than the tenant gains** (landlord 3 to 1, tenant 1 to 2): for
instance tenure without the eviction clause, so that the landlord cannot take the home back even when its gain exceeds
the tenant's loss. -/
noncomputable def wTen2 (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then (if l then 1 else 3) else if b = 1 then (if l then 2 else 1) else 0

/-- **The premise that the landlord loses nothing is needed**: where tenure costs the landlord more than it gains the
tenant (absolute tenure, `ban_evicts_too_rarely`), tenancy at will is justified (the utilitarian prefers it). Hence
the derived form is tenure with compensated eviction (`compensated_eviction_best`), not a ban on eviction. -/
theorem tenure_needed : (spaceC Bool Set.univ wTen2 fun _ _ => 2).Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact superior_irrefl _
  · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    rw [spaceC_value hT, spaceC_value hT]
    simp [wTen2, Fin.sum_univ_four]
    norm_num

/-! ### Good-faith purchase with transfers (004.44, 004.45; the costlier rule) -/

/-- The parties of the good-faith model: the owner 0 and the buyer 1. -/
def GF : Finset B4 := {0, 1}

/-- The laws of the good-faith model: a loss rule (`false`: the loss on the dearer avoider, whose avoidance costs 3;
`true`: on the cheaper avoider, whose avoidance costs 1; the loss is 5) and a scheme of transfers. -/
abbrev LGF := Bool × (Fin 4 → B4 → ℝ)

/-- Welfare before transfers: the owner bears 3 under `false`, the buyer 1 under `true`. -/
noncomputable def baseGF (r : Bool) (b : B4) : ℝ := if r then (if b = 1 then -1 else 0) else (if b = 0 then -3 else 0)

/-- Welfare: the rule's part plus the transfer. -/
noncomputable def wGF (l : LGF) (s : Fin 4) (b : B4) : ℝ := baseGF l.1 b + l.2 s b

/-- The feasible laws: any rule with a budget-balanced scheme of transfers between owner and buyer. -/
def FGF : Set LGF := {l | (∀ s, ∑ b ∈ GF, l.2 s b = 0) ∧ ∀ s b, b ∉ GF → l.2 s b = 0}

/-- **The transfers premise holds in the good-faith model** (`Contract.Transfers`): adding any budget-balanced
transfers between owner and buyer to a feasible law gives a feasible law. -/
theorem transfers_GF : Transfers (spaceC LGF FGF wGF fun _ _ => 2) GF := by
  intro l' hl' τ hτ
  refine ⟨(l'.1, fun s b => l'.2 s b + if b ∈ GF then τ s b else 0), ⟨fun s => ?_, fun s b hb => ?_⟩,
    fun s b => ?_⟩
  · show ∑ b ∈ GF, (l'.2 s b + if b ∈ GF then τ s b else 0) = 0
    rw [Finset.sum_add_distrib, hl'.1 s, zero_add]
    refine (Finset.sum_congr rfl fun b hb => ?_).trans (hτ s)
    simp only [hb, ↓reduceIte]
  · show l'.2 s b + (if b ∈ GF then τ s b else 0) = 0
    simp only [hb, ↓reduceIte, hl'.2 s b hb, add_zero]
  · show wGF _ s b = wGF l' s b + _
    unfold wGF
    by_cases hb : b ∈ GF <;> simp only [hb, ↓reduceIte, add_zero, add_assoc]

/-- **Good-faith purchase: the premises (transfers, a cheaper avoider) are consistent with the axioms and G3, and the
rule that puts the loss on the dearer avoider is rejected (every chooser).** -/
theorem goodFaith_consistent :
    ¬ (spaceC LGF FGF wGF fun _ _ => 2).Justified (false, fun _ _ => 0) ∧
      BadMinority (spaceC LGF FGF wGF fun _ _ => 2) := by
  have : Nonempty (spaceC LGF FGF wGF fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  have h0 : ((true, fun _ _ => 0) : LGF) ∈ FGF := ⟨fun s => by simp, fun _ _ _ => rfl⟩
  refine ⟨dearerAvoider_not_justified (o := (0 : B4)) (bu := (1 : B4)) transfers_GF h0 (κ := fun _ => 0) (a := 1) (b := 3)
    (L := 5) (by norm_num) (by norm_num) (fun s c hc => ?_) (fun s => ?_) (fun s => ?_), spaceC_badMinority⟩
  · show wGF _ s c ≤ wGF _ s c
    have : c ≠ 0 ∧ c ≠ 1 := by simpa using hc
    simp [wGF, baseGF, this.1, this.2]
  · show ∑ b ∈ ({0, 1} : Finset B4), wGF (false, fun _ _ => 0) s b = 0 - borne 3 5
    rw [Finset.sum_pair (by decide)]
    norm_num [wGF, baseGF, borne]
  · show ∑ b ∈ ({0, 1} : Finset B4), wGF (true, fun _ _ => 0) s b = 0 - borne 1 5
    rw [Finset.sum_pair (by decide)]
    norm_num [wGF, baseGF, borne]

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias costlier_not_justified := Contract.costlier_not_justified

end Lex.PropertyII
