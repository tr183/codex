/-
Lex.Space: resources, orbits, liability, planetary protection and colonies, derived from the veil.
Articles 003.58, 006.31, 007.41, 008.47, 008.48, 008.49, 008.50, 008.51, 008.53.

MOVED (deprecated aliases at the end): the model world and `spaceC` to `Worlds.Space4`; the
endless world `lineC` (with `bad3`) to `Environment.Line` (`lineC_continues` stays here); E4 per place
(`NotBelowForGoodAt`, `TangentsAt`, `MattersEnoughAt`) to `Lex.Environment`; `RoundTrip` to `Lex.International`;
`trust_superior` to the core as `Contract.superior_of_trust`; `superior_of_floorWhere`, `lossy_transfer_le` and
`incr_anti` (as `Contract.incr_anti_add`) to the core; premise F is the core's `Contract.Continues`.

IMPORTS: `Lex.CostBenefit` (the commons, option value, `not_superior_of_regressive`; it brings ThreeActors, Courts, Tax,
MarketFailures, Criminal, Speech, Freedom), `Lex.International` (light delay, premise U, colonies),
`Lex.Standing` (the open class of kinds; it brings Animals, Lineages, Torts, Environment, Suffering,
EqualRights) and `Lex.Catastrophe` (`continues_of_humans` for premise F, now `Contract.Continues`).

PREMISES. The veil (`Contract.Justified`); G1–G3 (every model of `Lex.Axioms` here has at least three actors and bad
actors a minority: `Worlds.Space4.spaceC_badMinority`, `Environment.Line.lineC_badMinority`,
`Models.colC_badMinority`); I (a racer
preempts when it pays; an operator puts up the satellites that pay it); E1–E3. "Every chooser" means every increasing
concave φ (Rawls and Harsanyi at once); where fewer choosers, the theorem says which. Premises introduced: `Race`
(with `NoPreempt`), `Contamination`, `TangentsAt`/`MattersEnoughAt`, `RoundTrip`, and hypotheses of the theorems
(the zone payoffs, the collision economy, F, the expected loss after a tipping point, the receiver's level).

WHAT IS DERIVED
(1) First possession (008.48(a); the lemma Lex.PropertyII reuses, 004.43(a)). Barzel's race lemma
  `race_dissipates`: if no rival gains by claiming earlier and the claim cost is left-continuous, the winner nets
  nothing (`exists_preempt`: a winner who nets anything is preempted). Every racer ends no better off than without the
  resource (`Race.welfare_le`); first possession is not justified where equal shares or an auction leave every racer
  better off (`Race.not_justified`, every chooser, no transfers). A sole claimant keeps the rent (`sole_claimant_keeps`,
  `Models.race_needed`: then first possession and equal shares are both justified).
(2) Auctions and use rights (008.48(c), 008.50(c)). Truthful bidding is dominant in a second-price auction
  (`vickrey_truthful`); the winner keeps only its own advantage and the location rent goes to the seller
  (`vickrey_winner_le`); a charge fixed in advance changes no use (`charge_neutral`): use rights may carry their rent.
(3) Rents in trust (008.48(b)). Holding a celestial rent in trust and paying it per being across generations is
  superior to appropriation by the present (`Contract.superior_of_trust`, formerly `trust_superior`: every chooser weakly, the cautious strictly).
(4) Safety zones (008.48(d)). A zone wider than its crowding rule (`crowd`) is not justified (`zone_not_justified`,
  every chooser): cutting it costs the operator nothing (`opPay_crowd`) and returns harmless sites to users
  (`userPay_lt_crowd`); it lapses with the operation (`crowd_eq_empty_of_harmless`).
(5) Liability (008.49). Surface victims cannot take care, so strict liability alone reaches the efficient pair
  (`surface_efficient`); between space actors Lex.Torts' bilateral results apply (`Torts.strictAlone_not_justified`,
  `Torts.contributory_bilateral`); cover as a condition of authorization: the authorizing polity's residual falls
  with the cover and vanishes exactly at full cover (`residual_antitone`, `residual_eq_zero_iff`), with
  `Torts.assetless_not_justified`.
(6) Orbits (008.50(a), 006.31; Rao, Burgess and Kaffine 2020). The collision externality: best responses
  (`opOwn_best`), the symmetric equilibrium (`orbit_equilibrium`), the exact loss (`orbitW_gap`), overuse under open
  access (`orbit_overuse`), the fee at the marginal harm implements the efficient number (`orbit_fee_exact`) and rises
  with crowding (`orbit_fee_mono`); open access and every other fee are rejected (`orbitFee_not_justified`, every
  chooser, no transfers).
(7) The Kessler tipping point (008.50(b)) and irreversible losses to every later generation (008.51(c)). Debris
  above the critical density grows without bound whatever is launched (`debris_ge_of_above`, `debris_tendsto`) and
  never falls back (`debris_irreversible`); a launch allowance keeps it below for good (`debris_stays_below`). The
  veil: a law that keeps every position at the sustainable level is superior to one that leaves every later
  generation an expected loss after an irreversible tipping point (`superior_of_tipping`, `tipping_not_justified`:
  every chooser weakly, the utilitarian strictly, under F).
(8) Planetary protection and extraterrestrial life (008.51). The exact precautionary rule (`Contamination`,
  `Contamination.superior_iff`: protection superior exactly when the gain at the mission beings' standing is at most
  the expected harm at the possible life's standing; every chooser "⇐", the utilitarian "⇒"); contamination then not
  justified (`Contamination.not_justified`); protection never beaten (`Contamination.protection_not_beaten`). In the
  open world of Lex.Standing, life of the present generation on a moon (`ppVeil`): the value difference for every
  chooser (`pp_value_sub`), precaution for every chooser when `g ≤ q β L` (`et_precaution`,
  `et_contamination_not_justified`), the choosers split above it (`et_band`).
(9) A colony's floor (008.47(a)). E4 read per place (`NotBelowForGoodAt`, `TangentsAt`, `MattersEnoughAt`): one
  generation's step (`colony_step`), the sum (`colony_sum_bound`), a group floor lemma (`superior_of_floorWhere`), and
  the result: no justified law runs a colony's environment down without bound, and every justified law protects it
  for good from its founding state (`colony_not_runsDown`, `runsDownAt_of_below`, `colony_protectsEnvForGood`; every
  chooser).
(10) Bodies (008.47(b), 008.53, 002.63(d)). Fast parts of a spanning task go to a level on each body
  (`fast_parts_split`); no level can answer one task at two bodies in time (`no_level_spans`); the shared part goes to a
  level reaching both (`shared_reaches_both`); independence and union are judged alike when equal (`independence_iff`),
  union rejected where it costs the colony and independence costs no one (`union_not_justified`); trade between bodies
  pays exactly when the price gap exceeds carriage (`trade_pays_iff`).
(11) Transfers between planets (007.41(b)). A lossy transfer toward a being no worse off is rejected by every chooser
  (`incr_anti_add`, `lossy_transfer_le`, `overshoot_superior`); below equalization the choosers split
  (`Models.transfer_band`). 007.41(a), (c) follow from Lex.Tax's general theorems (`Tax.uniform_land_not_justified`,
  `Tax.race_not_justified`, which hold for any jurisdictions, a colony among them).
(12) Review across light delay (003.58). A court of last resort at the site for what cannot wait the round trip
  (`RoundTrip`, `Justified.review_at_site`, every chooser); stays pending review by a Hand rule (`stay_util_iff`, the
  utilitarian).

MODELS (consistent and needed). `Worlds.Space4.spaceC` (four individuals, two of the next generation, one a colonist; four
states, one bad actor in each: G3), `Environment.Line.lineC` (an endless world, F and G3), `Models.colC` (a colony economy over
`Environment.dipE`, G3). Consistent: `race_consistent`, `trust_consistent`, `zone_consistent`, `orbit_consistent`,
`tipping_consistent`, `contamination_consistent`, `colony_floor_consistent`, `span_consistent`,
`overshoot_consistent`. Needed: `race_needed` (a rival who can preempt), `zone_needed` (harmlessness),
`orbit_no_crowding` (crowding), `tipping_needs_future` (F), `tipping_needs_irreversible` (irreversibility),
`et_band` (the bound `g ≤ q β L`), `transfer_band` (the receiver's level), `independence_needs_treaty` (an
enforced treaty). Cited, not re-proved: `Environment.premise_needed_fishery` (the margin),
`International.Models.colony_needs_unable` (U).

NOT DERIVABLE, AND THE SUGGESTED RANK (no rule above the veil is added)
1. Auction against equal shares (and the auction's dividend per being): both beat the race; with transfers they differ
   only in distribution. DEFAULT below the veil: auction with the proceeds paid per being into the trust (equal-rights
   step; 1/k per copy; no tradable shares for animals).
2. Contamination where the gain exceeds the weighted expected harm (`et_band`): the choosers split. Where the life is
   sentient and the harm is suffering, step 1 of the cascade keeps protection; otherwise the legislature decides
   within the band. Life without standing (below the onset threshold) counts only through its value to beings
   with standing (option value, `CostBenefit.flexible_ge`) and through back contamination (`superior_of_tipping`).
3. Lossy transfers below equalization (`transfer_band`): the legislature, within the band.
4. Independence when union and independence are equal (`independence_iff`): step 6, at the smallest level containing
   both bodies, by those affected on both.
5. The stay rule is the utilitarian's (`stay_util_iff`); for every chooser only on separated moves (Courts).
6. The width of a zone within its crowding rule, and the debris allowance below the critical density: weighings for
   the legislature (V3; Weitzman's slopes, `CostBenefit.quota_ge`).

CHOICES MADE
S1 auction (DEFAULT) or equal shares for celestial resources, slots and spectrum, never first possession or first
come, first served; S2 rents in trust per being and generation; S3 use rights by auction, charged the rent; S4 zones
only as crowding rules; S5 absolute liability on surfaces, fault in space, cover as a condition of authorization,
the authorizing polity answering for the residual; S6 an orbital-use fee at the marginal harm plus a debris cap below
the critical density (hybrid DEFAULT); S7 precaution exactly as derived, step 1 for sentient life, the band
otherwise; S8 E4 per place for colonies; S9 spanning tasks split; S10 independence by the level containing both, an
enforced treaty required; S11 transfers across planets up to equalization net of carriage; S12 a colony court of last
resort for urgent matters and a stay rule by the Hand test.
-/
import Lex.CostBenefit
import Lex.International
import Lex.Standing
import Lex.Catastrophe

open Finset Filter Topology

namespace Lex.Space

open Contract
open Worlds.Space4 (B4 placeS genS sw scopeS affectedS spaceC spaceC_badMinority upto_sw spaceC_value)
open Environment (NotBelowForGoodAt TangentsAt MattersEnoughAt)
open Environment.Line (line_use_nonneg bad3 bad3_self not_bad3_succ bad3_mod not_bad3_mod_succ bad3_sum lineC lineC_value
  lineC_badMinority)
open International (RoundTrip)

/-! ## 1. First possession: the race dissipates the rent (Barzel 1968; 008.48(a), 004.43(a))

A resource of known value that goes to whoever claims it first is raced for. Claiming earlier costs more (a launch
before it pays, equipment developed sooner). A rival gains by claiming just before the winner as long as the winner
would still net something; so in equilibrium the winner nets nothing and the rent is spent on the race. This is the
lemma `Lex.PropertyII` reuses for land, slots, spectrum and computation (004.43(a)). -/

section Race

/-- **No profitable preemption.** In a race for a resource worth `V` to whoever claims it first, a claim at the date
`t'` costs `c t'`. The winner claims at `t`, and no rival gains by claiming at an earlier date: `V - c t' ≤ 0` for
every `t' < t`. By I1 a self-interested rival takes any earlier claim that pays, so this holds in every equilibrium of
the race. -/
def NoPreempt (V : ℝ) (c : ℝ → ℝ) (t : ℝ) : Prop := ∀ t' < t, V - c t' ≤ 0

/-- **Barzel's race lemma.** If the cost of claiming is continuous from the left at the winner's date and no rival
can gain by claiming earlier, the winner's net gain is not positive: the race dissipates the whole rent. -/
theorem race_dissipates {V : ℝ} {c : ℝ → ℝ} {t : ℝ} (hc : ContinuousWithinAt c (Set.Iio t) t)
    (h : NoPreempt V c t) : V - c t ≤ 0 := by
  have hlim : Tendsto (fun t' => V - c t') (𝓝[<] t) (𝓝 (V - c t)) := tendsto_const_nhds.sub hc
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t' ht' => h t' ht')

/-- **A winner who nets anything is preempted.** If the winner of a race would net a positive rent, some earlier date
still nets a positive rent, so a rival gains by claiming then: the outcome is not an equilibrium. -/
theorem exists_preempt {V : ℝ} {c : ℝ → ℝ} {t : ℝ} (hc : ContinuousWithinAt c (Set.Iio t) t)
    (hpos : 0 < V - c t) : ∃ t' < t, 0 < V - c t' := by
  by_contra hne
  push Not at hne
  exact absurd (race_dissipates hc hne) (not_le.2 hpos)

/-- **A sole claimant keeps the rent.** Without a rival, a claimant claims at the cheapest date and keeps
`V - c t > 0` whenever that is positive: the dissipation needs a rival who can preempt. -/
theorem sole_claimant_keeps {V : ℝ} {c : ℝ → ℝ} {t : ℝ} (hpos : c t < V) : 0 < V - c t := by linarith

variable {W : World} {C : Contract W}

/-- **Premise (a race for first possession).** Under the law `lr` a resource worth `V` goes to whoever claims it first.
In each state `s` the winner `win s`, one of the racers `G`, claims at the date `t s` at the cost `c (t s)` (`c`
continuous); the race is in equilibrium (`NoPreempt`); every other racer spends `e s b ≥ 0` and gets nothing. Each
racer's welfare is its welfare without the resource, `base b`, plus its net gain from the race. -/
structure Race (C : Contract W) (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ) (V : ℝ) (c : ℝ → ℝ)
    (win : C.State → W.Being) (t : C.State → ℝ) (e : C.State → W.Being → ℝ) : Prop where
  cont : Continuous c
  win_mem : ∀ s, win s ∈ G
  eqm : ∀ s, NoPreempt V c (t s)
  spend : ∀ s b, 0 ≤ e s b
  welfare_win : ∀ s, C.welfare lr s (win s) = base (win s) + (V - c (t s))
  welfare_lose : ∀ s b, b ∈ G → b ≠ win s → C.welfare lr s b = base b - e s b

/-- **The race leaves every racer no better off than without the resource** (the rent is dissipated): the winner by
Barzel's lemma, the others because they spend and get nothing. -/
theorem Race.welfare_le {G : Finset W.Being} {lr : C.Law} {base : W.Being → ℝ} {V : ℝ} {c : ℝ → ℝ}
    {win : C.State → W.Being} {t : C.State → ℝ} {e : C.State → W.Being → ℝ} (hR : Race C G lr base V c win t e) :
    ∀ s b, b ∈ G → C.welfare lr s b ≤ base b := by
  intro s b hb
  by_cases hw : b = win s
  · subst hw
    rw [hR.welfare_win]
    have := race_dissipates hR.cont.continuousWithinAt (hR.eqm s)
    linarith
  · rw [hR.welfare_lose s b hb hw]
    linarith [hR.spend s b]

/-- **(a) First possession is not justified where an allocation that leaves every racer better off is feasible
(every chooser).** Equal shares of the resource, or an auction whose proceeds are shared out, give every racer
strictly more than its welfare without the resource (`hgain`). If such a law `la` is feasible and leaves no other
being worse off than the race does, the race law `lr` is not justified: `la` is better for some being and worse for
none. No transfers premise is needed. -/
theorem Race.not_justified [Nonempty C.State] {G : Finset W.Being} {lr : C.Law} {base : W.Being → ℝ} {V : ℝ}
    {c : ℝ → ℝ} {win : C.State → W.Being} {t : C.State → ℝ} {e : C.State → W.Being → ℝ}
    (hR : Race C G lr base V c win t e) {la : C.Law} (hla : la ∈ C.feasible)
    (hgain : ∀ s b, b ∈ G → base b < C.welfare la s b)
    (hout : ∀ s b, b ∉ G → C.welfare lr s b ≤ C.welfare la s b) : ¬ C.Justified lr := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine not_justified_of_better hla (fun s b => ?_) ⟨s₀, win s₀, ?_⟩
  · by_cases hb : b ∈ G
    · exact (hR.welfare_le s b hb).trans (hgain s b hb).le
    · exact hout s b hb
  · exact (hR.welfare_le s₀ _ (hR.win_mem s₀)).trans_lt (hgain s₀ _ (hR.win_mem s₀))

end Race

/-! ## 2. Auctions, use rights with rent, and rents in trust (008.48(b), (c); 008.50(c)) -/

section Auction

/-- A bidder's payoff in a second-price auction: with value `v` and bid `b`, against a highest rival bid `m`, it wins
and pays `m` if its bid is higher (`m < b`), and gets nothing otherwise. -/
noncomputable def vickrey (v b m : ℝ) : ℝ := if m < b then v - m else 0

/-- **Truthful bidding is a dominant strategy (Vickrey 1961).** Whatever the rivals bid, bidding one's own value pays
at least as much as any other bid: the auction needs no strategy, and the right goes to whoever values it most. -/
theorem vickrey_truthful (v b m : ℝ) : vickrey v b m ≤ vickrey v v m := by
  unfold vickrey
  split_ifs <;> linarith

/-- **The winner keeps only its own advantage; the location rent goes to the seller.** If every rival values the
right at least at the location rent `R` and bids truthfully (so the highest rival bid `m ≥ R`), the winner of the
auction keeps at most `v - R`: what it can do with the right beyond any other user, not the rent itself. The price,
at least `R`, goes to the trust. -/
theorem vickrey_winner_le {v m R : ℝ} (hm : R ≤ m) : vickrey v v m ≤ max (v - R) 0 := by
  unfold vickrey
  split_ifs with h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_right _ _

/-- **A charge fixed in advance changes no choice.** Charging the holder of a use right a sum `R` that does not depend
on what it does (the auction price, or the rent assessed in advance) leaves its best use of the right unchanged: `x`
is a best use with the charge exactly when it is one without. So use rights may carry their rent (Artemis Accords
section 10's extraction rights, charged the rent) without changing what is extracted. -/
theorem charge_neutral {X : Type*} (f : X → ℝ) (R : ℝ) (x : X) :
    (∀ y, f y - R ≤ f x - R) ↔ ∀ y, f y ≤ f x :=
  forall_congr' fun _ => sub_le_sub_iff_right R

variable {W : World} {C : Contract W}

end Auction

/-! ## 3. Safety zones are crowding rules, not appropriation (008.48(d)) -/

section Zones

variable {ι : Type*} [DecidableEq ι]

/-- The operator's payoff when the zone `Z` keeps others off some of the sites `S`: its return `R` less the harm
`h k ≥ 0` its operation suffers from others' use of each site `k` outside the zone. -/
def opPay (R : ℝ) (h : ι → ℝ) (S Z : Finset ι) : ℝ := R - ∑ k ∈ S \ Z, h k

/-- Another user's payoff under the zone `Z`: the value `v k ≥ 0` of each site outside the zone. -/
def userPay (v : ι → ℝ) (S Z : Finset ι) : ℝ := ∑ k ∈ S \ Z, v k

/-- **The crowding rule cut from a zone**: the sites of `Z` where others' use harms the operation (`h k ≠ 0`). -/
noncomputable def crowd (Z : Finset ι) (h : ι → ℝ) : Finset ι := Z.filter fun k => h k ≠ 0

/-- **Cutting a zone down to its crowding rule costs the operator nothing**: others' use of a site where it does no
harm takes nothing from the operation. -/
theorem opPay_crowd (R : ℝ) (h : ι → ℝ) (S Z : Finset ι) : opPay R h S (crowd Z h) = opPay R h S Z := by
  unfold opPay
  congr 1
  rw [Finset.sdiff_eq_filter, Finset.sdiff_eq_filter, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hz : k ∈ Z <;> by_cases hk : h k = 0 <;> simp [crowd, hz, hk]

/-- **Cutting a zone down to its crowding rule never hurts other users.** -/
theorem userPay_le_crowd {v : ι → ℝ} (hv : ∀ k, 0 ≤ v k) (h : ι → ℝ) (S Z : Finset ι) :
    userPay v S Z ≤ userPay v S (crowd Z h) :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff subset_rfl (Finset.filter_subset _ _))
    fun k _ _ => hv k

/-- **And it helps a user who values a site the zone covers without need.** -/
theorem userPay_lt_crowd {v : ι → ℝ} (hv : ∀ k, 0 ≤ v k) {h : ι → ℝ} {S Z : Finset ι} {k : ι} (hkS : k ∈ S)
    (hkZ : k ∈ Z) (hk0 : h k = 0) (hvk : 0 < v k) : userPay v S Z < userPay v S (crowd Z h) := by
  unfold userPay
  refine Finset.sum_lt_sum_of_subset (Finset.sdiff_subset_sdiff subset_rfl (Finset.filter_subset _ _))
    (i := k) ?_ ?_ hvk fun j _ _ => hv j
  · simp [crowd, hkS, hk0]
  · simp [hkZ]

omit [DecidableEq ι] in
/-- **A zone lapses with the operation.** Where the operation suffers no harm from others' use of any site (`h = 0`:
the operation has ended, or never needed the zone), its crowding rule is empty. -/
theorem crowd_eq_empty_of_harmless (Z : Finset ι) {h : ι → ℝ} (h0 : ∀ k, h k = 0) : crowd Z h = ∅ := by
  ext k
  simp [crowd, h0 k]

variable {W : World} {C : Contract W}

/-- **(d) A safety zone wider than its crowding rule is not justified (every chooser).** Under `lz` the operator `op`
gets `opPay R h S Z` and every user in `U` gets `userPay v S Z`; under `lc` the zone is cut to its crowding rule
`crowd Z h`; every other being fares no worse under `lc`. If the zone covers a site `k` where others' use harms the
operation not at all and some user values it, `lz` is not justified: `lc` is better for that user and worse for no
one. A zone may keep others off only where their use would harm the operation (a crowding rule of the commons, as
Article V3 regulates the commons); beyond that it is appropriation, which the veil rejects (the Outer Space Treaty,
Art. II; the Artemis Accords' safety zones, section 11, read as crowding rules). -/
theorem zone_not_justified [Nonempty C.State] {lz lc : C.Law} {op : W.Being} {U : Finset W.Being} {R : ℝ}
    {h v : ι → ℝ} {S Z : Finset ι} (hv : ∀ k, 0 ≤ v k) (hlc : lc ∈ C.feasible)
    (hzO : ∀ s, C.welfare lz s op = opPay R h S Z) (hcO : ∀ s, C.welfare lc s op = opPay R h S (crowd Z h))
    (hzU : ∀ s u, u ∈ U → C.welfare lz s u = userPay v S Z)
    (hcU : ∀ s u, u ∈ U → C.welfare lc s u = userPay v S (crowd Z h))
    (hout : ∀ s b, b ≠ op → b ∉ U → C.welfare lz s b ≤ C.welfare lc s b)
    {u₀ : W.Being} (hu₀ : u₀ ∈ U) {k : ι} (hkS : k ∈ S) (hkZ : k ∈ Z) (hk0 : h k = 0) (hvk : 0 < v k) :
    ¬ C.Justified lz := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine not_justified_of_better hlc (fun s b => ?_) ⟨s₀, u₀, ?_⟩
  · by_cases hb : b = op
    · subst hb
      rw [hzO, hcO, opPay_crowd]
    · by_cases hbU : b ∈ U
      · rw [hzU s b hbU, hcU s b hbU]
        exact userPay_le_crowd hv h S Z
      · exact hout s b hb hbU
  · rw [hzU s₀ u₀ hu₀, hcU s₀ u₀ hu₀]
    exact userPay_lt_crowd hv hkS hkZ hk0 hvk

end Zones

/-! ### Models for sections 1–3 -/

namespace Models

/-- **The race model.** Two laws: `false` gives a resource worth 3 to whoever of the present individuals 0 and 1
claims it first, at a cost of 3 whenever it is claimed (the race dissipates it); `true` gives every being, present and
later, on Earth and in the colony, an equal share 1 of it. -/
noncomputable def wRace (l : Bool) (_ : Fin 4) (_ : B4) : ℝ := if l then 1 else 0

/-- The winner of the race in each state: 0 in the even states, 1 in the odd ones. -/
def winR (s : Fin 4) : B4 := if s.val % 2 = 0 then 0 else 1

/-- **The race premise is consistent with the axioms and G3, and first possession is rejected there (every
chooser)**: the race between 0 and 1 dissipates the rent (`NoPreempt` holds at every date), and equal shares are
better for every being. -/
theorem race_consistent :
    Race (spaceC Bool Set.univ wRace fun _ _ => 2) {0, 1} false (fun _ => 0) 3 (fun _ => 3) winR (fun _ => 0)
        (fun _ _ => 0) ∧
      ¬ (spaceC Bool Set.univ wRace fun _ _ => 2).Justified false ∧
      BadMinority (spaceC Bool Set.univ wRace fun _ _ => 2) := by
  have hR : Race (spaceC Bool Set.univ wRace fun _ _ => 2) {0, 1} false (fun _ => 0) 3 (fun _ => 3) winR
      (fun _ => 0) (fun _ _ => 0) :=
    { cont := continuous_const
      win_mem := fun s => by unfold winR; split_ifs <;> simp
      eqm := fun _ _ _ => by norm_num
      spend := fun _ _ => le_rfl
      welfare_win := fun _ => by simp [wRace]
      welfare_lose := fun _ _ _ _ => by simp [wRace] }
  have : Nonempty (spaceC Bool Set.univ wRace fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  refine ⟨hR, hR.not_justified (la := true) (Set.mem_univ _) (fun s b _ => ?_) (fun s b _ => ?_),
    spaceC_badMinority⟩
  · show (0 : ℝ) < wRace true s b
    simp [wRace]
  · show wRace false s b ≤ wRace true s b
    simp [wRace]

/-- **A sole claimant: no race, no dissipation.** `false` gives the first (and only) claimant 0 the resource net of
its cost, 9/2; `true` gives every being an equal share 1. -/
noncomputable def wSole (l : Bool) (_ : Fin 4) (b : B4) : ℝ := if l then 1 else if b = 0 then 9 / 2 else 0

/-- **The race premise is needed**: where no rival can preempt (a sole claimant keeps its rent,
`sole_claimant_keeps`), first possession and equal shares are both justified. The utilitarian strictly prefers first
possession (it wastes nothing: 9/2 against 4), the cautious chooser `min (·, 1)` equal shares. -/
theorem race_needed : (spaceC Bool Set.univ wSole fun _ _ => 2).Justified false ∧
    (spaceC Bool Set.univ wSole fun _ _ => 2).Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [spaceC_value hT, spaceC_value hT]
      norm_num [wSole, Fin.sum_univ_four]
  · cases l'
    · exact not_superior_of_floor (t := 1) (fun s b => by simp [wSole]) ⟨0, 1, by simp [wSole]⟩
    · exact superior_irrefl _

/-- The sites of the zone model: site 0, where others' use would harm the operation (harm 1), and site 1, where it
would not. The user values each at 1. -/
def hZ : Fin 2 → ℝ := ![1, 0]

/-- The user's value of each site. -/
def vZ : Fin 2 → ℝ := ![1, 1]

/-- **The zone model.** The operator 0 has a return 3; `false` zones off both sites, `true` only its crowding rule
(site 0). Being 1 is the other user. -/
noncomputable def wZone (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then opPay 3 hZ univ (if l then crowd univ hZ else univ)
  else if b = 1 then userPay vZ univ (if l then crowd univ hZ else univ) else 0

/-- **The zone premises are consistent with the axioms and G3, and the wide zone is rejected (every chooser)**: the
site where the user's use harms no one is given back to it. -/
theorem zone_consistent : ¬ (spaceC Bool Set.univ wZone fun _ _ => 2).Justified false ∧
    BadMinority (spaceC Bool Set.univ wZone fun _ _ => 2) := by
  have : Nonempty (spaceC Bool Set.univ wZone fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  refine ⟨zone_not_justified (lc := true) (op := 0) (U := {1}) (R := 3) (h := hZ) (v := vZ) (S := univ)
    (Z := univ) (fun k => by fin_cases k <;> simp [vZ]) (Set.mem_univ _)
    (fun s => by simp [wZone]) (fun s => by simp [wZone]) (fun s u hu => ?_) (fun s u hu => ?_)
    (fun s b hb hbU => ?_) (Finset.mem_singleton_self 1) (k := 1) (Finset.mem_univ _) (Finset.mem_univ _)
    (by simp [hZ]) (by simp [vZ]), spaceC_badMinority⟩
  · rw [Finset.mem_singleton] at hu; subst hu; simp [wZone]
  · rw [Finset.mem_singleton] at hu; subst hu; simp [wZone]
  · rw [Finset.mem_singleton] at hbU
    show wZone false s b ≤ wZone true s b
    simp [wZone, hb, hbU]

/-- **The harmlessness of the zoned site is needed.** A zone over a site where others' use would harm the operation by
2, which the user values at 1: `false` keeps the zone (operator 3, user 0), `true` drops it (operator 1, user 1). Both
are justified: the utilitarian prefers the zone, the cautious chooser `min (·, 1)` its removal. A zone that is a true
crowding rule is not rejected by the veil; how wide it may be is a weighing (V3, the legislature). -/
noncomputable def wZone2 (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then (if l then 1 else 3) else if b = 1 then (if l then 1 else 0) else 1

/-- Both laws of the second zone model are justified. -/
theorem zone_needed : (spaceC Bool Set.univ wZone2 fun _ _ => 2).Justified false ∧
    (spaceC Bool Set.univ wZone2 fun _ _ => 2).Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [spaceC_value hT, spaceC_value hT]
      norm_num [wZone2, Fin.sum_univ_four]
  · cases l'
    · exact not_superior_of_floor (t := 1) (fun s b => by simp [wZone2]) ⟨0, 1, by simp [wZone2]⟩
    · exact superior_irrefl _

end Models

/-! ## 4. Liability for space activities (008.49) -/

section Liability

variable {X Y : Type*}

/-- **Surface victims cannot take care, so the contributory-negligence defence is idle.** Where the chance of harm
does not depend on the victim's care (`π x y = π₀ x`: a being on the surface cannot dodge a falling stage), and the
injurer's care `xs` is efficient for the harm it causes (`Torts.EfficientCare`), the pair "efficient injurer care, no
victim care" (`⊥`, the cheapest) is efficient (`Torts.Efficient2`). Strict liability alone, under which the injurer's
cost is the social cost and the victim has no reason to take care (`Torts.strict_victim_care`), therefore reaches the
efficient pair; and since surface victims' own activity does not change their exposure either, the injurer's payoff
under strict liability is the social welfare in care and in activity alike (`Torts.strict_activity_iff`). This is
absolute liability for harm on the surface (Liability Convention, Art. II). -/
theorem surface_efficient [LinearOrder Y] [OrderBot Y] {c : X → ℝ} {d : Y → ℝ} {π₀ : X → ℝ} {h : ℝ}
    (hd : Monotone d) {xs : X} (hxs : Torts.EfficientCare c π₀ h xs) :
    Torts.Efficient2 c d (fun x _ => π₀ x) h xs ⊥ := by
  intro x y
  have h1 : Torts.socialCost c π₀ h xs ≤ Torts.socialCost c π₀ h x := hxs x
  have h2 := hd (bot_le : (⊥ : Y) ≤ y)
  simp only [Torts.socialCost] at h1
  simp only [Torts.socialCost2]
  linarith

/-- **The authorizing polity's residual exposure falls with the cover it requires.** A polity that answers for the
harm `h` its private operator causes (with chance `p ≥ 0`) beyond the cover `A` the operator holds (insurance or
assets) expects to pay `p · max (h - A) 0`. More cover never raises it. -/
theorem residual_antitone {p h : ℝ} (hp : 0 ≤ p) : Antitone fun A : ℝ => p * max (h - A) 0 :=
  fun _ _ hAA' => mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) hp

/-- **The residual vanishes exactly at full cover.** With a positive chance of harm, the authorizing polity pays
nothing beyond the operator's cover exactly when the cover is at least the harm. So the polity that answers for its
private operators (Outer Space Treaty, Arts VI and VII) has every reason to make cover of the harm a condition of
authorization: Article V59's insurance, required by the one who would otherwise pay. -/
theorem residual_eq_zero_iff {p h A : ℝ} (hp : 0 < p) : p * max (h - A) 0 = 0 ↔ h ≤ A := by
  constructor
  · intro h0
    have hm : max (h - A) 0 = 0 := (mul_eq_zero.1 h0).resolve_left hp.ne'
    have := le_max_left (h - A) 0
    linarith
  · intro hle
    rw [max_eq_right (by linarith), mul_zero]

end Liability

/-! ## 5. Orbits: the collision externality and the orbital-use fee (008.50(a), 006.31; Rao, Burgess and Kaffine
2020) -/

section Orbit

/-- An operator's own payoff from `x` satellites in a crowded orbital shell, when the others have `Y` there and a fee
`t` is charged per satellite: the gain `a x - x²/2`, less the collision losses `κ x Y` its satellites suffer from the
others' (each satellite raises every other's collision risk), less the fee. -/
noncomputable def opOwn (a κ t Y x : ℝ) : ℝ := a * x - x ^ 2 / 2 - κ * x * Y - t * x

/-- **Each operator's best response (I1).** Whatever the others do, with `Y` of theirs in orbit and the fee `t`, an
operator puts up `a - t - κ Y`: it counts the risk the others' satellites pose to its own, not the risk its own pose
to theirs. -/
theorem opOwn_best (a κ t Y x : ℝ) : opOwn a κ t Y x ≤ opOwn a κ t Y (a - t - κ * Y) := by
  unfold opOwn
  nlinarith [sq_nonneg (x - (a - t - κ * Y))]

/-- An operator's welfare when every one of the `n` operators puts up `x` and the fee's revenue is rebated equally:
`a x - x²/2 - m x²`, with `m = κ (n - 1)` the crowding. -/
noncomputable def orbitW (m a x : ℝ) : ℝ := a * x - x ^ 2 / 2 - m * x ^ 2

/-- The bookkeeping: an operator's own payoff, with the others' `(n - 1) x` in orbit, plus its equal rebate of the
fee, is `orbitW` at the crowding `κ (n - 1)`. -/
theorem orbit_symmetric (n : ℕ) (a κ t x : ℝ) :
    opOwn a κ t (((n : ℝ) - 1) * x) x + t * x = orbitW (κ * ((n : ℝ) - 1)) a x := by
  unfold opOwn orbitW
  ring

/-- **The symmetric equilibrium under the fee `t`.** If every operator best-responds to the others' `(n - 1) x`, then
`(1 + m) x = a - t`: open access (`t = 0`) puts up `a / (1 + m)` each. -/
theorem orbit_equilibrium {m a t x : ℝ} (h : x = a - t - m * x) : (1 + m) * x = a - t := by linarith

/-- **The efficient number, and the exact loss from any other** (every operator alike). With crowding `m ≥ 0`, each
operator's welfare is highest at `a / (1 + 2m)`, and at any `x` it falls short by exactly `(1/2 + m) (x - a/(1+2m))²`. -/
theorem orbitW_gap {m : ℝ} (hm : 0 ≤ m) (a x : ℝ) :
    orbitW m a (a / (1 + 2 * m)) - orbitW m a x = (1 / 2 + m) * (x - a / (1 + 2 * m)) ^ 2 := by
  have h1 : (1 + 2 * m) ≠ 0 := (by linarith : (0 : ℝ) < 1 + 2 * m).ne'
  unfold orbitW
  field_simp
  ring

/-- **Open access overcrowds the orbit.** With crowding `m > 0` and `a > 0`, the equilibrium number per operator
under open access, `a / (1 + m)`, is strictly above the efficient `a / (1 + 2m)`. -/
theorem orbit_overuse {m a : ℝ} (hm : 0 < m) (ha : 0 < a) : a / (1 + 2 * m) < a / (1 + m) :=
  div_lt_div_of_pos_left ha (by linarith) (by linarith)

/-- **The orbital-use fee at the marginal harm implements the efficient number.** The fee `t* = m · a/(1+2m)`, the
harm one more satellite does to the others' `(n - 1) x*` satellites at the efficient point (`κ` each), makes the
efficient number the equilibrium: `(1 + m) x* = a - t*`. -/
theorem orbit_fee_exact {m : ℝ} (hm : 0 ≤ m) (a : ℝ) :
    (1 + m) * (a / (1 + 2 * m)) = a - m * (a / (1 + 2 * m)) := by
  have h1 : (1 + 2 * m) ≠ 0 := (by linarith : (0 : ℝ) < 1 + 2 * m).ne'
  field_simp
  ring

/-- **The fee rises as the orbit crowds** (Rao, Burgess and Kaffine's escalating fee). For `a ≥ 0`, the fee
`m a/(1+2m)` does not fall as the crowding `m` rises. -/
theorem orbit_fee_mono {a : ℝ} (ha : 0 ≤ a) {m m' : ℝ} (hm : 0 ≤ m) (hmm' : m ≤ m') :
    m * (a / (1 + 2 * m)) ≤ m' * (a / (1 + 2 * m')) := by
  have h1 : (0 : ℝ) < 1 + 2 * m := by linarith
  have h2 : (0 : ℝ) < 1 + 2 * m' := by linarith
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ h1 h2]
  nlinarith

/-- **The crowding premise is needed**: without crowding (`m = 0`: one operator in the shell, or satellites that do not
raise each other's risk) open access already puts up the efficient number; there is nothing for a fee to correct. -/
theorem orbit_no_crowding (a : ℝ) : (a - 0) / (1 + 0) = a / (1 + 2 * 0) := by norm_num

variable {W : World} {C : Contract W}

/-- **(a) Open access to orbit, and every fee but the marginal harm, is not justified (every chooser).** If, under
`lO`, each operator of `G` gets the symmetric welfare at the equilibrium of the fee `t` (`t = 0`: open access), under
the feasible `lF` the welfare at the efficient number (the fee at the marginal harm, revenue rebated in both), and no
one outside `G` is worse off under `lF`, then `lO` is not justified: `lF` is better for every operator and worse for
no one. No transfers premise is needed. -/
theorem orbitFee_not_justified [Nonempty C.State] {G : Finset W.Being} {lO lF : C.Law} {m a t : ℝ} (hm : 0 ≤ m)
    (hF : lF ∈ C.feasible) (ht : t ≠ m * (a / (1 + 2 * m))) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hO : ∀ s b, b ∈ G → C.welfare lO s b = orbitW m a ((a - t) / (1 + m)))
    (hFw : ∀ s b, b ∈ G → C.welfare lF s b = orbitW m a (a / (1 + 2 * m)))
    (hout : ∀ s b, b ∉ G → C.welfare lO s b ≤ C.welfare lF s b) : ¬ C.Justified lO := by
  have h1 : (1 + m) ≠ 0 := (by linarith : (0 : ℝ) < 1 + m).ne'
  have h2 : (1 + 2 * m) ≠ 0 := (by linarith : (0 : ℝ) < 1 + 2 * m).ne'
  have hx : (a - t) / (1 + m) ≠ a / (1 + 2 * m) := by
    intro he
    apply ht
    rw [div_eq_div_iff h1 h2] at he
    field_simp
    linear_combination (-1 : ℝ) * he
  have hgain : orbitW m a ((a - t) / (1 + m)) < orbitW m a (a / (1 + 2 * m)) := by
    have e := orbitW_gap hm a ((a - t) / (1 + m))
    have hsq : 0 < ((a - t) / (1 + m) - a / (1 + 2 * m)) ^ 2 := by
      have := sub_ne_zero.2 hx
      positivity
    have : 0 < (1 / 2 + m) * ((a - t) / (1 + m) - a / (1 + 2 * m)) ^ 2 := mul_pos (by linarith) hsq
    linarith
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine not_justified_of_better hF (fun s b => ?_) ⟨s₀, b₀, ?_⟩
  · by_cases hb : b ∈ G
    · rw [hO s b hb, hFw s b hb]
      exact hgain.le
    · exact hout s b hb
  · rw [hO s₀ b₀ hb₀, hFw s₀ b₀ hb₀]
    exact hgain

end Orbit

/-! ## 6. The Kessler tipping point, and irreversible losses to every later generation (008.50(b); 008.51(c)) -/

section Kessler

/-- **Orbital debris, period by period**: `D (n + 1) = D n + γ D n (D n - K) + inflow n`. Below the critical density
`K`, decay outweighs the debris that collisions make (`γ D (D - K) < 0`); above it, collisions make more than decays
(Kessler and Cour-Palais 1978). `inflow n` is what launches and breakups add in period `n`, net of any removal. -/
def debris (γ K D0 : ℝ) (inflow : ℕ → ℝ) : ℕ → ℝ
  | 0 => D0
  | n + 1 => debris γ K D0 inflow n + γ * debris γ K D0 inflow n * (debris γ K D0 inflow n - K) + inflow n

/-- **Above the critical density debris grows at least linearly, launches or not.** With `γ > 0`, `K ≥ 0`, a start
`D0 > K` and no removal (`inflow ≥ 0`), after `n` periods there is at least `D0 + n γ D0 (D0 - K)`. -/
theorem debris_ge_of_above {γ K D0 : ℝ} {inflow : ℕ → ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hD : K < D0)
    (hin : ∀ n, 0 ≤ inflow n) (n : ℕ) : D0 + n * (γ * D0 * (D0 - K)) ≤ debris γ K D0 inflow n := by
  have hδ : 0 < γ * D0 * (D0 - K) := mul_pos (mul_pos hγ (by linarith)) (by linarith)
  induction n with
  | zero => simp [debris]
  | succ n ih =>
    have hge : D0 ≤ debris γ K D0 inflow n := by
      have : (0 : ℝ) ≤ n * (γ * D0 * (D0 - K)) := mul_nonneg (Nat.cast_nonneg n) hδ.le
      linarith
    have hprod : D0 * (D0 - K) ≤ debris γ K D0 inflow n * (debris γ K D0 inflow n - K) :=
      mul_le_mul hge (by linarith) (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left hprod hγ.le
    simp only [debris]
    push_cast
    nlinarith [hin n]

/-- **The cascade runs away**: above the critical density, debris grows without bound, whatever is launched. -/
theorem debris_tendsto {γ K D0 : ℝ} {inflow : ℕ → ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hD : K < D0)
    (hin : ∀ n, 0 ≤ inflow n) : Tendsto (debris γ K D0 inflow) atTop atTop := by
  have hδ : 0 < γ * D0 * (D0 - K) := mul_pos (mul_pos hγ (by linarith)) (by linarith)
  refine tendsto_atTop_mono (debris_ge_of_above hγ hK hD hin) ?_
  exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)

/-- **Crossing is irreversible without removal.** Once debris is above the critical density, it stays above it in
every later period, whatever is launched (`inflow ≥ 0`). -/
theorem debris_irreversible {γ K D0 : ℝ} {inflow : ℕ → ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hin : ∀ n, 0 ≤ inflow n)
    {N : ℕ} (hN : K < debris γ K D0 inflow N) (k : ℕ) : K < debris γ K D0 inflow (N + k) := by
  induction k with
  | zero => simpa using hN
  | succ k ih =>
    rw [show N + (k + 1) = (N + k) + 1 by ring]
    simp only [debris]
    have h1 : 0 ≤ γ * debris γ K D0 inflow (N + k) * (debris γ K D0 inflow (N + k) - K) :=
      mul_nonneg (mul_nonneg hγ.le (by linarith)) (by linarith)
    linarith [hin (N + k)]

/-- **A cap keeps the orbit usable for good.** With `γ K ≤ 1`, a level `D̄ > 0` (meant below the critical density
`K`: otherwise the allowance below is not positive), a start in `[0, D̄]`, and launches that add no more each period
than decay removes at `D̄` (`0 ≤ inflow ≤ γ D̄ (K - D̄)`), debris stays in `[0, D̄]` forever. -/
theorem debris_stays_below {γ K D0 Dbar : ℝ} {inflow : ℕ → ℝ} (hγ : 0 < γ) (hγK : γ * K ≤ 1) (hD : 0 < Dbar)
    (h0 : 0 ≤ D0) (h0' : D0 ≤ Dbar) (hin : ∀ n, 0 ≤ inflow n)
    (hcap : ∀ n, inflow n ≤ γ * Dbar * (K - Dbar)) (n : ℕ) :
    0 ≤ debris γ K D0 inflow n ∧ debris γ K D0 inflow n ≤ Dbar := by
  induction n with
  | zero => exact ⟨h0, h0'⟩
  | succ n ih =>
    obtain ⟨hlo, hhi⟩ := ih
    set x := debris γ K D0 inflow n with hx
    simp only [debris]
    rw [← hx]
    have hf0 : 0 ≤ x + γ * x * (x - K) := by
      have : γ * (K - x) ≤ 1 := by nlinarith
      nlinarith
    have hfD : 0 ≤ Dbar + γ * Dbar * (Dbar - K) := by
      have : γ * (K - Dbar) ≤ 1 := by nlinarith
      nlinarith
    have hcmp : Dbar * (x + γ * x * (x - K)) ≤ x * (Dbar + γ * Dbar * (Dbar - K)) := by
      have : Dbar * (x + γ * x * (x - K)) - x * (Dbar + γ * Dbar * (Dbar - K)) = Dbar * x * γ * (x - Dbar) := by
        ring
      have : Dbar * x * γ * (x - Dbar) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hD.le hlo) hγ.le) (by linarith)
      linarith
    have hle : x + γ * x * (x - K) ≤ Dbar + γ * Dbar * (Dbar - K) := by
      have h3 : x * (Dbar + γ * Dbar * (Dbar - K)) ≤ Dbar * (Dbar + γ * Dbar * (Dbar - K)) :=
        mul_le_mul_of_nonneg_right hhi hfD
      have h4 : Dbar * (x + γ * x * (x - K)) ≤ Dbar * (Dbar + γ * Dbar * (Dbar - K)) := hcmp.trans h3
      exact le_of_mul_le_mul_left h4 hD
    constructor
    · linarith [hin n]
    · nlinarith [hcap n]

variable {W : World} {C : Contract W}

/-- **Crossing an irreversible tipping point is rejected (every chooser weakly, the utilitarian strictly).** Let `lc`
(a cap that keeps the orbit below its critical density; or a quarantine of returned samples) give every position, in
every state, at least the sustainable level `t`. Let `lu` (no cap) give each being of generation at most `N` an
expected welfare at most `g` above `t`, and each later being, which lives after the irreversible loss, an expected
welfare at least `L > 0` below `t` (the loss may strike only in some states: the bound is on the expectation). If the
future continues (premise F of `Lex.Catastrophe`: the total chance of the positions grows without bound), `lc` is
superior to `lu`: whatever the present gains, the loss to every later generation outweighs them. -/
theorem superior_of_tipping {lc lu : C.Law} {t g L : ℝ} {N : ℕ} (hL : 0 < L) (hF : Contract.Continues C)
    (hfl : ∀ s b, t ≤ C.welfare lc s b)
    (hearly : ∀ b, W.gen b ≤ N → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ g)
    (hlate : ∀ b, N < W.gen b → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ -L) :
    C.Superior lc lu := by
  classical
  refine superior_of_floor hfl ?_
  set M : ℕ → ℝ := fun T => ∑ b ∈ W.upto T, C.chance b with hM
  have key : ∀ T, N ≤ T → ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare lu s b - t) ≤
      g * M N - L * (M T - M N) := by
    intro T hT
    have e1 : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare lu s b - t) =
        ∑ b ∈ W.upto T, C.chance b * ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e1]
    have hsub : W.upto N ⊆ W.upto T := fun b hb => W.mem_upto.2 ((W.mem_upto.1 hb).trans hT)
    rw [← Finset.sum_sdiff hsub]
    have h1 : ∑ b ∈ W.upto N, C.chance b * ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ g * M N := by
      rw [hM]
      simp only
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      rw [mul_comm g]
      exact mul_le_mul_of_nonneg_left (hearly b (W.mem_upto.1 hb)) (C.chance_pos b).le
    have hd : M T - M N = ∑ b ∈ W.upto T \ W.upto N, C.chance b := by
      rw [hM]
      simp only
      rw [← Finset.sum_sdiff hsub]
      ring
    have h2 : ∑ b ∈ W.upto T \ W.upto N, C.chance b * ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤
        -L * (M T - M N) := by
      rw [hd, Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      have hgen : N < W.gen b := by
        rw [Finset.mem_sdiff, W.mem_upto, W.mem_upto] at hb
        omega
      rw [mul_comm (-L)]
      exact mul_le_mul_of_nonneg_left (hlate b hgen) (C.chance_pos b).le
    linarith
  have hev : ∀ᶠ T in atTop, (g * M N + L * M N) / L < M T := hF.eventually_gt_atTop _
  filter_upwards [hev, eventually_ge_atTop N] with T hT hTN
  have h1 := key T hTN
  have h2 := (div_lt_iff₀ hL).1 hT
  nlinarith

/-- **No justified law crosses an irreversible tipping point when a cap is feasible** (every chooser). -/
theorem tipping_not_justified {lc lu : C.Law} {t g L : ℝ} {N : ℕ} (hL : 0 < L) (hF : Contract.Continues C)
    (hlc : lc ∈ C.feasible) (hfl : ∀ s b, t ≤ C.welfare lc s b)
    (hearly : ∀ b, W.gen b ≤ N → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ g)
    (hlate : ∀ b, N < W.gen b → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ -L) :
    ¬ C.Justified lu :=
  fun h => h.2 lc hlc (superior_of_tipping hL hF hfl hearly hlate)

end Kessler

/-! ### Models for sections 5 and 6 -/

namespace Models

/-- **The orbit model.** Three operators (0, 1, 2) share a shell, crowding `m = 1` (`κ = 1/2`, three operators), gain
parameter `a = 3`: open access (`false`) gives each `orbitW 1 3 (3/2) = 9/8`; the fee at the marginal harm (`true`, the
fee 1) gives each `orbitW 1 3 1 = 3/2`. The colonist is not an operator. -/
noncomputable def wOrbit (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 3 then 0 else if l then orbitW 1 3 (3 / (1 + 2 * 1)) else orbitW 1 3 ((3 - 0) / (1 + 1))

/-- **The orbital-fee premises are consistent with the axioms and G3**, and open access to the orbit is rejected
there (every chooser). -/
theorem orbit_consistent : ¬ (spaceC Bool Set.univ wOrbit fun _ _ => 2).Justified false ∧
    BadMinority (spaceC Bool Set.univ wOrbit fun _ _ => 2) := by
  have : Nonempty (spaceC Bool Set.univ wOrbit fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  refine ⟨orbitFee_not_justified (G := {0, 1, 2}) (lF := true) (m := 1) (a := 3) (t := 0) zero_le_one
    (Set.mem_univ _) (by norm_num) (b₀ := 0) (by simp) (fun s b hb => ?_) (fun s b hb => ?_)
    (fun s b hb => ?_), spaceC_badMinority⟩
  · have : b ≠ 3 := by rintro rfl; simp at hb
    simp [wOrbit, this]
  · have : b ≠ 3 := by rintro rfl; simp at hb
    simp [wOrbit, this]
  · have : b = 3 := by fin_cases b <;> simp_all
    subst this
    simp [wOrbit]

/-- **F holds in every `lineC` model**: there is an individual in every generation (`Catastrophe.continues_of_humans`). -/
theorem lineC_continues {L : Type} {F : Set L} {w : L → Fin 3 → ℕ → ℝ} {B : ℝ} {hw : ∀ l s n, |w l s n| ≤ B} :
    Contract.Continues (lineC L F w B hw) :=
  Catastrophe.continues_of_humans _ fun n => ⟨n, rfl, rfl⟩

/-- **The tipping model.** `true` caps the debris: every generation keeps the orbit's services, welfare 1. `false`
does not: generation 0 gains (welfare 2), and the cascade it starts takes the services from every later generation
(welfare 0). -/
noncomputable def wTip (l : Bool) (_ : Fin 3) (n : ℕ) : ℝ := if l then 1 else if n = 0 then 2 else 0

/-- The tipping model's welfare is bounded by 2. -/
theorem wTip_bound (l : Bool) (s : Fin 3) (n : ℕ) : |wTip l s n| ≤ 2 := by
  unfold wTip
  split_ifs <;> norm_num

/-- **The tipping premises are consistent with the axioms, G3 and F**, and there the uncapped law is not justified:
the cap is superior (every chooser weakly, the utilitarian strictly). -/
theorem tipping_consistent :
    (lineC Bool Set.univ wTip 2 wTip_bound).Superior true false ∧
      ¬ (lineC Bool Set.univ wTip 2 wTip_bound).Justified false ∧
      BadMinority (lineC Bool Set.univ wTip 2 wTip_bound) ∧
      Contract.Continues (lineC Bool Set.univ wTip 2 wTip_bound) := by
  have hsup : (lineC Bool Set.univ wTip 2 wTip_bound).Superior true false := by
    refine superior_of_tipping (t := 1) (g := 3) (L := 3) (N := 0) (by norm_num) lineC_continues
      (fun s b => by show (1 : ℝ) ≤ wTip true s b; simp [wTip]) (fun b hb => ?_) (fun b hb => ?_)
    · have h0 : (b : ℕ) = 0 := Nat.le_zero.1 hb
      show ∑ s ∈ (univ : Finset (Fin 3)), (1 : ℝ) * (wTip false s b - 1) ≤ 3
      norm_num [wTip, h0]
    · have h0 : (b : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.1 hb
      show ∑ s ∈ (univ : Finset (Fin 3)), (1 : ℝ) * (wTip false s b - 1) ≤ -3
      norm_num [wTip, h0]
  exact ⟨hsup, fun h => h.2 true (Set.mem_univ _) hsup, lineC_badMinority, lineC_continues⟩

/-- **F is needed: in a finite world the veil does not reject crossing.** In the four-being world, `false` gives the
two present individuals 3 each and the two later beings 0 (the cascade), `true` gives everyone 1. Both are justified:
the utilitarian prefers crossing (6 against 4 in every state), the cautious chooser `min (·, 1)` the cap. -/
noncomputable def wTipF (l : Bool) (_ : Fin 4) (b : B4) : ℝ := if l then 1 else if genS b = 0 then 3 else 0

/-- Both laws of the finite tipping model are justified. -/
theorem tipping_needs_future : (spaceC Bool Set.univ wTipF fun _ _ => 2).Justified false ∧
    (spaceC Bool Set.univ wTipF fun _ _ => 2).Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [spaceC_value hT, spaceC_value hT]
      norm_num [wTipF, Fin.sum_univ_four, genS]
  · cases l'
    · exact not_superior_of_floor (t := 1) (fun s b => by simp [wTipF]) ⟨0, 2, by simp [wTipF, genS]⟩
    · exact superior_irrefl _

/-- **Irreversibility is needed.** In the endless world, `false` gives generation 0 welfare 3, generation 1 welfare 0,
and every later generation the cap's welfare 1 again (the loss is reversed). -/
noncomputable def wRev (l : Bool) (_ : Fin 3) (n : ℕ) : ℝ := if l then 1 else if n = 0 then 3 else if n = 1 then 0 else 1

/-- The reversible model's welfare is bounded by 3. -/
theorem wRev_bound (l : Bool) (s : Fin 3) (n : ℕ) : |wRev l s n| ≤ 3 := by
  unfold wRev
  split_ifs <;> norm_num

/-- **Both laws of the reversible model are justified**, though F and G3 hold: the utilitarian prefers the temporary
loss (a net gain of 1 in every state), the cautious chooser `min (·, 1)` the cap. -/
theorem tipping_needs_irreversible : (lineC Bool Set.univ wRev 3 wRev_bound).Justified false ∧
    (lineC Bool Set.univ wRev 3 wRev_bound).Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [lineC_value, lineC_value]
      obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
      refine Finset.sum_lt_sum_of_nonempty univ_nonempty fun s _ => ?_
      simp only [Finset.sum_range_succ']
      norm_num [wRev]
      linarith
  · cases l'
    · exact not_superior_of_floor (t := 1) (fun s b => by show (1 : ℝ) ≤ wRev true s b; simp [wRev])
        ⟨0, 1, by show wRev false 0 1 < 1; simp [wRev]⟩
    · exact superior_irrefl _

end Models

/-! ## 7. Planetary protection and extraterrestrial life (008.51) -/

section Protection

variable {W : World} {C : Contract W}

/-- **Premise (contamination of a body that may hold life).** Contaminating (`lc`) rather than protecting (`lp`)
gives each being of `G` (the mission's beings: those who gain from skipping sterilization, quarantine or a slower
exploration) the gain `g ≥ 0`, and takes `ℓ s ≥ 0` from the being `o` in the state `s` (`ℓ s > 0` where life is there
and is harmed, `0` where it is not: the uncertainty is in the states); every other being fares alike. The move is
sorted at a level `m`: the mission's beings are no worse off than `m`, the possible life no better off. In the core
`o` is any being of the contract (a later generation's life at a colony place, W5 permitting); for life of the present
generation, `OpenVeil` and the model `ppVeil` below. -/
structure Contamination (C : Contract W) (G : Finset W.Being) (o : W.Being) (lc lp : C.Law) (g : ℝ)
    (ℓ : C.State → ℝ) (m : ℝ) : Prop where
  o_not_mem : o ∉ G
  g_nonneg : 0 ≤ g
  ℓ_nonneg : ∀ s, 0 ≤ ℓ s
  gain : ∀ s b, b ∈ G → C.welfare lc s b = C.welfare lp s b + g
  harm : ∀ s, C.welfare lc s o = C.welfare lp s o - ℓ s
  rest : ∀ s b, b ∉ G → b ≠ o → C.welfare lc s b = C.welfare lp s b
  above : ∀ s b, b ∈ G → m ≤ C.welfare lp s b
  below : ∀ s, C.welfare lp s o ≤ m

/-- The move from protection to contamination is regressive (core's `Regressive`). -/
theorem Contamination.regressive {G : Finset W.Being} {o : W.Being} {lc lp : C.Law} {g : ℝ} {ℓ : C.State → ℝ}
    {m : ℝ} (hC : Contamination C G o lc lp g ℓ m) : Regressive C lc lp m := by
  intro s b
  by_cases hb : b ∈ G
  · rw [hC.gain s b hb]
    exact ⟨fun _ => hC.above s b hb, fun h => absurd h (by linarith [hC.g_nonneg])⟩
  · by_cases ho : b = o
    · subst ho
      rw [hC.harm s]
      exact ⟨fun h => absurd h (by linarith [hC.ℓ_nonneg s]), fun _ => hC.below s⟩
    · rw [hC.rest s b hb ho]
      exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩

/-- **(a) The precautionary rule, exactly (every chooser).** Under the premise, protection is superior to
contamination exactly when the gain, weighted by the mission beings' standing and the states' total weight, is at
most the expected harm weighted by the possible life's standing: `g · mass · Σ_G chance ≤ chance o · Σ_s prob s · ℓ s`.
"⇐" holds for every chooser (with `min (·, m)` strict), "⇒" is the utilitarian's. Where the harm, at the being's
standing and its chance, is large and the gain small, contamination is rejected. -/
theorem Contamination.superior_iff {G : Finset W.Being} {o : W.Being} {lc lp : C.Law} {g : ℝ} {ℓ : C.State → ℝ}
    {m : ℝ} (hC : Contamination C G o lc lp g ℓ m) (hloss : ∃ s, 0 < ℓ s) :
    C.Superior lp lc ↔ g * mass C * ∑ b ∈ G, C.chance b ≤ C.chance o * ∑ s ∈ C.states, C.prob s * ℓ s := by
  classical
  have hloss' : ∃ s b, C.welfare lc s b < C.welfare lp s b := by
    obtain ⟨s, hs⟩ := hloss
    exact ⟨s, o, by rw [hC.harm s]; linarith⟩
  rw [superior_iff_of_regressive hC.regressive hloss']
  have hS : ∀ s b, b ∉ insert o G → C.welfare lc s b = C.welfare lp s b := fun s b hb =>
    hC.rest s b (fun h => hb (Finset.mem_insert_of_mem h)) (fun h => hb (h ▸ Finset.mem_insert_self _ _))
  have hdelta : delta C (insert o G) id lc lp =
      g * mass C * ∑ b ∈ G, C.chance b - C.chance o * ∑ s ∈ C.states, C.prob s * ℓ s := by
    unfold delta mass
    simp only [id]
    have e : ∀ s, ∑ b ∈ insert o G, C.prob s * C.chance b * (C.welfare lc s b - C.welfare lp s b) =
        g * (C.prob s * ∑ b ∈ G, C.chance b) - C.chance o * (C.prob s * ℓ s) := by
      intro s
      rw [Finset.sum_insert hC.o_not_mem, hC.harm s, Finset.mul_sum, Finset.mul_sum]
      have : ∑ b ∈ G, C.prob s * C.chance b * (C.welfare lc s b - C.welfare lp s b) =
          ∑ b ∈ G, g * (C.prob s * C.chance b) :=
        Finset.sum_congr rfl fun b hb => by rw [hC.gain s b hb]; ring
      rw [this]
      ring
    rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  have hev : ∀ᶠ T in atTop, netGain C lc lp T =
      g * mass C * ∑ b ∈ G, C.chance b - C.chance o * ∑ s ∈ C.states, C.prob s * ℓ s :=
    (eventually_value_sub (insert o G) hS id).mono fun T hT => by rw [← value_id_sub, hT, hdelta]
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and hev).exists
    linarith
  · intro h
    exact hev.mono fun T hT => by rw [hT]; linarith

/-- **Contamination is not justified where the weighted expected harm outweighs the gain** (every chooser). -/
theorem Contamination.not_justified {G : Finset W.Being} {o : W.Being} {lc lp : C.Law} {g : ℝ}
    {ℓ : C.State → ℝ} {m : ℝ} (hC : Contamination C G o lc lp g ℓ m) (hloss : ∃ s, 0 < ℓ s)
    (hlp : lp ∈ C.feasible)
    (hle : g * mass C * ∑ b ∈ G, C.chance b ≤ C.chance o * ∑ s ∈ C.states, C.prob s * ℓ s) :
    ¬ C.Justified lc :=
  fun h => h.2 lp hlp ((hC.superior_iff hloss).2 hle)

/-- **Protection is never beaten by contamination** (the cautious chooser `min (·, m)` objects, whatever the gain): so
where contamination's gain is large, the choosers split and both laws are admissible; the legislature (or the
planetary-protection office it sets up, as COSPAR's categories do) decides within that band. -/
theorem Contamination.protection_not_beaten {G : Finset W.Being} {o : W.Being} {lc lp : C.Law} {g : ℝ}
    {ℓ : C.State → ℝ} {m : ℝ} (hC : Contamination C G o lc lp g ℓ m) (hloss : ∃ s, 0 < ℓ s) :
    ¬ C.Superior lc lp := by
  obtain ⟨s, hs⟩ := hloss
  exact Contract.not_superior_of_regressive hC.regressive ⟨s, o, by rw [hC.harm s]; linarith⟩

end Protection

/-! ### The open world: extraterrestrial life of the present generation (Standing's open class of kinds) -/

section OpenWorld

variable {α β : ℝ} {hα0 : 0 < α} {hα1 : α < 1} {hβ0 : 0 < β} {hβ1 : β < 1}

/-- **The veil over `Standing.etWorld` with uncertain life.** Two states: in `true` (chance `q`) the moon holds the
extraterrestrial organism 3 and contamination harms it by `L`; in `false` (chance `1 - q`) contamination harms nothing.
Contaminating (`true`) gives the individual 0 the gain `g` in either state; protecting (`false`) changes nothing. The
organism is of the present generation, on a moon, of standing `β`: outside every core world
(`Standing.et_outside_core`), inside the open one. -/
noncomputable def ppVeil (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (g L : ℝ) : OpenVeil (Standing.etWorld α β hα0 hα1 hβ0 hβ1) where
  Law := Bool
  feasible := Set.univ
  State := Bool
  states := univ
  mem_states := mem_univ
  prob s := if s then q else 1 - q
  prob_pos s := by cases s <;> simp <;> linarith
  welfare l s b := if l then (if b = 0 then g else if b = 3 ∧ s = true then -L else 0) else 0

/-- **The value difference, for any chooser.** Contaminating is worth to the chooser `φ`, over every horizon,
`(φ g - φ 0) - q β (φ 0 - φ (-L))` more than protecting: the gain to the individual against the expected loss to the
organism, at its standing. -/
theorem pp_value_sub (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (g L : ℝ) (φ : ℝ → ℝ) (T : ℕ) :
    (ppVeil α β hα0 hα1 hβ0 hβ1 q hq0 hq1 g L).value T φ true -
        (ppVeil α β hα0 hα1 hβ0 hβ1 q hq0 hq1 g L).value T φ false =
      (φ g - φ 0) - q * β * (φ 0 - φ (-L)) := by
  unfold OpenVeil.value
  rw [Standing.et_upto]
  simp [ppVeil, Standing.etWorld, Standing.etChance, Fin.sum_univ_four]
  ring

/-- **(a), (b) Precaution in the open world (every chooser).** If the gain is not negative and at most the expected
harm at the organism's standing, `g ≤ q β L`, every chooser weakly prefers protecting: the slope of a concave chooser
over the gain is at most its slope over the loss. -/
theorem et_precaution {q : ℝ} {hq0 : 0 < q} {hq1 : q < 1} {g L : ℝ} (hg : 0 ≤ g) (hL : 0 < L)
    (hgL : g ≤ q * β * L) : (ppVeil α β hα0 hα1 hβ0 hβ1 q hq0 hq1 g L).Prefers false true := by
  refine Filter.Eventually.of_forall fun T φ hφ => ?_
  have e := pp_value_sub (hα0 := hα0) (hα1 := hα1) (hβ0 := hβ0) (hβ1 := hβ1) q hq0 hq1 g L φ T
  have hmono : 0 ≤ φ 0 - φ (-L) := sub_nonneg.2 (hφ.1 (by linarith))
  have key : φ g - φ 0 ≤ q * β * (φ 0 - φ (-L)) := by
    rcases hg.eq_or_lt with h0 | hgpos
    · rw [← h0, sub_self]
      exact mul_nonneg (mul_nonneg hq0.le hβ0.le) hmono
    · have hs := hφ.2.slope_anti_adjacent (Set.mem_univ (-L)) (Set.mem_univ g) (by linarith : -L < 0) hgpos
      rw [sub_zero, zero_sub, neg_neg, div_le_div_iff₀ hgpos hL] at hs
      have h1 : (φ g - φ 0) * L ≤ q * β * (φ 0 - φ (-L)) * L := by nlinarith
      exact le_of_mul_le_mul_right h1 hL
  linarith

/-- **Where the gain is below the expected harm, protection is superior and contamination is not justified (every
chooser weakly, the utilitarian strictly).** -/
theorem et_contamination_not_justified {q : ℝ} {hq0 : 0 < q} {hq1 : q < 1} {g L : ℝ} (hg : 0 ≤ g) (hL : 0 < L)
    (hgL : g < q * β * L) : (ppVeil α β hα0 hα1 hβ0 hβ1 q hq0 hq1 g L).Superior false true ∧
      ¬ (ppVeil α β hα0 hα1 hβ0 hβ1 q hq0 hq1 g L).Justified true := by
  have hsup : (ppVeil α β hα0 hα1 hβ0 hβ1 q hq0 hq1 g L).Superior false true := by
    refine ⟨et_precaution hg hL hgL.le, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
    have e := pp_value_sub (hα0 := hα0) (hα1 := hα1) (hβ0 := hβ0) (hβ1 := hβ1) q hq0 hq1 g L id T
    simp only [id] at e
    linarith
  exact ⟨hsup, fun h => h.2 false (Set.mem_univ _) hsup⟩

/-- **Where the gain exceeds the expected harm, the choosers split** (both laws justified): the utilitarian prefers
contamination, the cautious chooser `min (·, 0)` protection. The veil leaves the choice to the legislature; the
precautionary end is not derived there. -/
theorem et_band {q : ℝ} {hq0 : 0 < q} {hq1 : q < 1} {g L : ℝ} (hL : 0 < L) (hgL : q * β * L < g) :
    (ppVeil α β hα0 hα1 hβ0 hβ1 q hq0 hq1 g L).Justified true ∧
      (ppVeil α β hα0 hα1 hβ0 hβ1 q hq0 hq1 g L).Justified false := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · rintro ⟨hp, -⟩
      obtain ⟨T, hT⟩ := (hp.apply id chooser_id).exists
      have e := pp_value_sub (hα0 := hα0) (hα1 := hα1) (hβ0 := hβ0) (hβ1 := hβ1) q hq0 hq1 g L id T
      simp only [id] at e
      linarith
    · rintro ⟨-, φ, -, h⟩
      obtain ⟨T, hT⟩ := h.exists
      exact lt_irrefl _ hT
  · cases l'
    · rintro ⟨-, φ, -, h⟩
      obtain ⟨T, hT⟩ := h.exists
      exact lt_irrefl _ hT
    · rintro ⟨hp, -⟩
      obtain ⟨T, hT⟩ := (hp.apply (fun x => min x 0) (chooser_min 0)).exists
      have e := pp_value_sub (hα0 := hα0) (hα1 := hα1) (hβ0 := hβ0) (hβ1 := hβ1) q hq0 hq1 g L
        (fun x => min x 0) T
      have h1 : min g 0 = 0 := min_eq_right (by nlinarith [mul_pos (mul_pos hq0 hβ0) hL])
      have h2 : min (-L) 0 = -L := min_eq_left (by linarith)
      simp only [h1, h2, min_self] at e
      nlinarith [mul_pos (mul_pos hq0 hβ0) hL]

end OpenWorld

/-! ## 8. A colony's floor: E4 read per place, for the colony's later generations (008.47(a)) -/

section ColonyFloor

variable {W : World} {C : Contract W}

/-- **One generation's step at the place.** A being of generation `n` at `p` is, above the sustainable welfare `t`,
at most `(a ρ + c)` times the environment's excess over `ê` in its generation, less `a` times the next generation's. -/
theorem colony_step {p : Place} {ê t a c ρ : ℝ} (hT : TangentsAt C p ê t a c ρ) {b : W.Being} {n : ℕ}
    (hb : W.place b = p) (hg : W.gen b = n) (l : C.Law) (s : C.State) :
    C.welfare l s b - t ≤ (a * ρ + c) * (C.env l s p n - ê) - a * (C.env l s p (n + 1) - ê) := by
  have hw := C.welfare_eq l s b
  rw [hb, hg] at hw
  have hgood := hT.good_le b hb (C.share l s b) (C.env l s p n) (C.share_nonneg l s b) (C.env_nonneg l s p n)
  have hsuf := C.suffering_nonneg l s b
  have hbud : C.share l s b ≤ C.use l s p n := by
    have := C.budget l s p n {b} fun b' hb' => by
      rw [Finset.mem_singleton] at hb'
      subst hb'
      exact ⟨hb, hg⟩
    simpa using this
  have hstep := C.env_step l s p n
  have hreg := hT.regen_le (C.env l s p n) (C.env_nonneg l s p n)
  have h1 : C.share l s b - (C.regen p ê - ê) ≤ ρ * (C.env l s p n - ê) - (C.env l s p (n + 1) - ê) := by
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hT.a_nonneg
  nlinarith

/-- **The colony's generations, summed** (from the founding generation `n0` on, one being per generation `rep n`). -/
theorem colony_sum_bound {p : Place} {ê t a c ρ : ℝ} (hT : TangentsAt C p ê t a c ρ) {rep : ℕ → W.Being} {n0 : ℕ}
    (hrep : ∀ n, n0 ≤ n → W.place (rep n) = p ∧ W.gen (rep n) = n) (l : C.Law) (s : C.State) (K : ℕ) :
    ∑ k ∈ range (K + 1), (C.welfare l s (rep (n0 + k)) - t) ≤
      a * C.env l s p n0 - a * C.env l s p (n0 + K + 1) -
        (a * (ρ - 1) + c) * ∑ k ∈ range (K + 1), (ê - C.env l s p (n0 + k)) := by
  induction K with
  | zero =>
    have := colony_step hT (hrep n0 le_rfl).1 (hrep n0 le_rfl).2 l s
    simp only [zero_add, Finset.sum_range_one, add_zero]
    nlinarith
  | succ K ih =>
    rw [Finset.sum_range_succ (fun k => C.welfare l s (rep (n0 + k)) - t) (K + 1),
      Finset.sum_range_succ (fun k => ê - C.env l s p (n0 + k)) (K + 1)]
    have := colony_step hT (hrep (n0 + (K + 1)) (by omega)).1 (hrep (n0 + (K + 1)) (by omega)).2 l s
    rw [show n0 + K + 1 = n0 + (K + 1) by ring] at ih
    rw [show n0 + (K + 1) + 1 = n0 + (K + 1) + 1 by ring]
    nlinarith

/-- The colony's environment is run down without bound: its expected cumulative shortfall below `ê`, from the
founding generation `n0` on, grows beyond every bound. -/
def RunsDownAt (C : Contract W) (p : Place) (n0 : ℕ) (ê : ℝ) (l : C.Law) : Prop :=
  Tendsto (fun K => ∑ s ∈ C.states, C.prob s * ∑ k ∈ range (K + 1), (ê - C.env l s p (n0 + k))) atTop atTop

/-- **(a) A colony's floor: no justified law runs the colony's environment down without bound (every chooser).**
Under `MattersEnoughAt` at the colony's place `p` and level `ê`, with one colonist per generation from the founding
generation `n0` on (`rep n`, all of equal chance `κ`, and no other being at `p` from `n0` on): if a feasible law `lS`
that differs from `l` only in what it does for the colonists (the colony's environment is the colony's task, Article
I6(2)) keeps every colonist at or above the sustainable welfare `t`, then the justified law `l` does not run the
colony's environment down without bound. Earth's E4 (`Lex.Environment`) read per place, for the colony's later
generations. -/
theorem colony_not_runsDown {p : Place} {ê t a c ρ : ℝ} (hM : MattersEnoughAt C p ê t a c ρ) {rep : ℕ → W.Being}
    {n0 : ℕ} {κ : ℝ} (hrep : ∀ n, n0 ≤ n → W.place (rep n) = p ∧ W.gen (rep n) = n)
    (huniq : ∀ b, W.place b = p → n0 ≤ W.gen b → b = rep (W.gen b))
    (hch : ∀ n, n0 ≤ n → C.chance (rep n) = κ) {l lS : C.Law} (hSf : lS ∈ C.feasible)
    (hout : ∀ s b, ¬ (W.place b = p ∧ n0 ≤ W.gen b) → C.welfare lS s b = C.welfare l s b)
    (hS : ∀ s b, W.place b = p → n0 ≤ W.gen b → t ≤ C.welfare lS s b) (h : C.Justified l) :
    ¬ RunsDownAt C p n0 ê l := by
  classical
  intro hR
  have hκ : 0 < κ := hch n0 le_rfl ▸ C.chance_pos _
  set μ := a * (ρ - 1) + c with hμ
  set E0 := ∑ s ∈ C.states, C.prob s * C.env l s p n0 with hE0
  have hset : ∀ T, n0 ≤ T → (W.upto T).filter (fun b => W.place b = p ∧ n0 ≤ W.gen b) =
      (range (T - n0 + 1)).image (fun k => rep (n0 + k)) := by
    intro T hT
    ext b
    simp only [Finset.mem_filter, World.mem_upto, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hbT, hbp, hbn⟩
      refine ⟨W.gen b - n0, by omega, ?_⟩
      rw [show n0 + (W.gen b - n0) = W.gen b by omega]
      exact (huniq b hbp hbn).symm
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨h1, h2⟩ := hrep (n0 + k) (by omega)
      exact ⟨by rw [h2]; omega, h1, by rw [h2]; omega⟩
  have hshort : ∀ T, n0 ≤ T →
      ∑ s ∈ C.states, ∑ b ∈ (W.upto T).filter (fun b => W.place b = p ∧ n0 ≤ W.gen b),
          C.prob s * C.chance b * (C.welfare l s b - t) ≤
        κ * (a * E0 - μ * ∑ s ∈ C.states, C.prob s * ∑ k ∈ range (T - n0 + 1), (ê - C.env l s p (n0 + k))) := by
    intro T hT
    rw [hset T hT]
    have hinj : ∀ k ∈ range (T - n0 + 1), ∀ k' ∈ range (T - n0 + 1), rep (n0 + k) = rep (n0 + k') → k = k' := by
      intro k _ k' _ he
      have := congrArg W.gen he
      rw [(hrep _ (by omega)).2, (hrep _ (by omega)).2] at this
      omega
    have e1 : ∀ s, ∑ b ∈ (range (T - n0 + 1)).image (fun k => rep (n0 + k)),
        C.prob s * C.chance b * (C.welfare l s b - t) =
          C.prob s * κ * ∑ k ∈ range (T - n0 + 1), (C.welfare l s (rep (n0 + k)) - t) := by
      intro s
      rw [Finset.sum_image hinj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hch (n0 + k) (by omega)]
    rw [Finset.sum_congr rfl fun s _ => e1 s]
    calc ∑ s ∈ C.states, C.prob s * κ * ∑ k ∈ range (T - n0 + 1), (C.welfare l s (rep (n0 + k)) - t)
        ≤ ∑ s ∈ C.states, C.prob s * κ * (a * C.env l s p n0 -
            μ * ∑ k ∈ range (T - n0 + 1), (ê - C.env l s p (n0 + k))) := by
          refine Finset.sum_le_sum fun s _ => ?_
          have hb := colony_sum_bound hM.tangents hrep l s (T - n0)
          have hpos : 0 ≤ a * C.env l s p (n0 + (T - n0) + 1) :=
            mul_nonneg hM.tangents.a_nonneg (C.env_nonneg l s p _)
          have hw : 0 ≤ C.prob s * κ := mul_nonneg (C.prob_pos s).le hκ.le
          exact mul_le_mul_of_nonneg_left (by linarith) hw
      _ = κ * (a * E0 - μ * ∑ s ∈ C.states, C.prob s * ∑ k ∈ range (T - n0 + 1), (ê - C.env l s p (n0 + k))) := by
          rw [Finset.sum_congr rfl fun s _ => (show C.prob s * κ * (a * C.env l s p n0 -
              μ * ∑ k ∈ range (T - n0 + 1), (ê - C.env l s p (n0 + k))) =
              κ * a * (C.prob s * C.env l s p n0) -
                κ * μ * (C.prob s * ∑ k ∈ range (T - n0 + 1), (ê - C.env l s p (n0 + k))) by ring),
            Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hE0]
          ring
  have hev : ∀ᶠ T in atTop, a * E0 / μ < ∑ s ∈ C.states, C.prob s *
      ∑ k ∈ range (T - n0 + 1), (ê - C.env l s p (n0 + k)) :=
    (hR.comp (tendsto_sub_atTop_nat n0)).eventually_gt_atTop _
  have hsup : C.Superior lS l := by
    refine superior_of_floorWhere (P := fun b => W.place b = p ∧ n0 ≤ W.gen b) hout
      (fun s b hb => hS s b hb.1 hb.2) ?_
    filter_upwards [hev, eventually_ge_atTop n0] with T hT hTn
    have h1 := hshort T hTn
    have h2 := (div_lt_iff₀ hM.margin).1 hT
    have h3 : a * E0 - μ * ∑ s ∈ C.states, C.prob s *
        ∑ k ∈ range (T - n0 + 1), (ê - C.env l s p (n0 + k)) < 0 := by nlinarith
    nlinarith
  exact h.2 lS hSf hsup

/-- Keeping the colony's environment below `ê` by a margin `δ > 0`, in every state, from some generation on, runs it
down without bound (there is a state). -/
theorem runsDownAt_of_below [Nonempty C.State] {p : Place} {n0 : ℕ} {ê δ : ℝ} {l : C.Law} (hδ : 0 < δ)
    (h : ∀ s, ∀ᶠ n in atTop, C.env l s p n ≤ ê - δ) : RunsDownAt C p n0 ê l := by
  have h' : ∀ᶠ n in atTop, ∀ s ∈ C.states, C.env l s p n ≤ ê - δ :=
    (Filter.eventually_all_finset _).2 fun s _ => h s
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h'
  have hP : 0 < ∑ s ∈ C.states, C.prob s := by
    obtain ⟨s₀⟩ := ‹Nonempty C.State›
    exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩
  set D : ℕ → ℝ := fun K => ∑ s ∈ C.states, C.prob s * ∑ k ∈ range (K + 1), (ê - C.env l s p (n0 + k)) with hD
  have hgrow : ∀ m : ℕ, D N + m * δ * ∑ s ∈ C.states, C.prob s ≤ D (N + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : D (N + (m + 1)) = D (N + m) + ∑ s ∈ C.states, C.prob s * (ê - C.env l s p (n0 + (N + m + 1))) := by
        rw [hD]
        simp only
        rw [show N + (m + 1) + 1 = (N + m + 1) + 1 by ring, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by rw [Finset.sum_range_succ]; ring
      have hlow : δ * ∑ s ∈ C.states, C.prob s ≤ ∑ s ∈ C.states, C.prob s * (ê - C.env l s p (n0 + (N + m + 1))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s hs => ?_
        have := hN (n0 + (N + m + 1)) (by omega) s hs
        nlinarith [C.prob_pos s]
      rw [hstep]
      push_cast
      nlinarith
  unfold RunsDownAt
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨m, hm⟩ := exists_nat_gt ((B - D N) / (δ * ∑ s ∈ C.states, C.prob s))
  refine ⟨N + m, fun T hT => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hT
  have hk := hgrow (m + k)
  rw [div_lt_iff₀ (mul_pos hδ hP)] at hm
  rw [show N + (m + k) = N + m + k by ring] at hk
  have : (0 : ℝ) ≤ k * δ * ∑ s ∈ C.states, C.prob s := by positivity
  push_cast at hk
  show B ≤ D (N + m + k)
  nlinarith

/-- **(a) E4 for the colony, derived (every chooser).** Under the premises of `colony_not_runsDown`, with the colony's
environment at its founding generation `n0` a fact no law changes (`e0`), every justified law protects the colony's
environment for good: it does not keep it below its founding state by a fixed margin from some generation on. -/
theorem colony_protectsEnvForGood [Nonempty C.State] {p : Place} {e0 t a c ρ : ℝ}
    (hM : MattersEnoughAt C p e0 t a c ρ) {rep : ℕ → W.Being} {n0 : ℕ} {κ : ℝ}
    (hrep : ∀ n, n0 ≤ n → W.place (rep n) = p ∧ W.gen (rep n) = n)
    (huniq : ∀ b, W.place b = p → n0 ≤ W.gen b → b = rep (W.gen b))
    (hch : ∀ n, n0 ≤ n → C.chance (rep n) = κ) {l lS : C.Law} (hSf : lS ∈ C.feasible)
    (hout : ∀ s b, ¬ (W.place b = p ∧ n0 ≤ W.gen b) → C.welfare lS s b = C.welfare l s b)
    (hS : ∀ s b, W.place b = p → n0 ≤ W.gen b → t ≤ C.welfare lS s b) (h : C.Justified l) :
    NotBelowForGoodAt C p e0 l :=
  fun ⟨_, hδ, hb⟩ => colony_not_runsDown hM hrep huniq hch hSf hout hS h (runsDownAt_of_below (n0 := n0) hδ hb)

end ColonyFloor

/-! ### Models for sections 7 and 8 -/

namespace Models

/-- A colony's place in the colony models: being 0 on Earth, every later being in the colony. -/
def cplace (n : ℕ) : Place := if n = 0 then .earth else .colony 0

/-- **The colony world**: being `n` is the individual of generation `n`; generation 0 on Earth, every later
generation in a colony (W5 holds: only the present generation must be on Earth). -/
abbrev cw : World where
  Being := ℕ
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place := cplace
  gen b := b
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := {0}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := ℕ
  lineage b := b
  lives _ := rfl
  entity_backed _ := ⟨0, Set.mem_singleton 0⟩
  animal_sentient _ h := by cases h
  animal_not_party _ h := by cases h
  earth_now b hb := by
    show cplace b = .earth
    have : b = 0 := hb
    simp [cplace, this]
  finite_upto T := Set.finite_le_nat T
  lineage_kind _ _ _ := rfl
  finite_lineage L := (Set.finite_singleton L).subset fun _ hb => hb
  lineage_single _ _ h _ := h

/-- What a colony economy gives a being: nothing to the Earth individual 0, the economy's share to the colonists. -/
noncomputable def cshare (E : Environment.Economy) (l : E.Law) (n : ℕ) : ℝ := if n = 0 then 0 else E.share l n

/-- The environments of the colony models: the colony's follows the economy's path; every other place stays as it
was. -/
noncomputable def cenv (E : Environment.Economy) (l : E.Law) (p : Place) (n : ℕ) : ℝ :=
  if p = .colony 0 then Environment.envPath E.R E.e0 (E.use l) n else E.e0

/-- What each generation takes from each place: the economy's take from the colony, nothing elsewhere. -/
noncomputable def cuse (E : Environment.Economy) (l : E.Law) (p : Place) (n : ℕ) : ℝ :=
  if p = .colony 0 then E.use l n else 0

/-- The colony models' shares are not negative. -/
theorem cshare_nonneg (E : Environment.Economy) (l : E.Law) (n : ℕ) : 0 ≤ cshare E l n := by
  unfold cshare
  split_ifs
  exacts [le_rfl, E.share_nonneg l n]

/-- The colony models' takes are not negative. -/
theorem cuse_nonneg (E : Environment.Economy) (l : E.Law) (p : Place) (n : ℕ) : 0 ≤ cuse E l p n := by
  unfold cuse
  split_ifs
  exacts [(E.share_nonneg l n).trans (E.share_le_use l n), le_rfl]

/-- **The colony contract of an economy `E`** (`Lex.Environment.Economy`): the colony's environment starts at `E.e0`
and regrows by `E.R`; each colonist gets `E.G` of its share and its colony's environment; the Earth individual gets
`E.G 0 E.e0`. Three states, being `n` bad in the state `n mod 3` (G3). Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev colC (E : Environment.Economy) : Contract cw where
  Law := E.Law
  feasible := E.feasible
  State := Fin 3
  states := univ
  mem_states := mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := bad3
  bad_actor _ _ _ := trivial
  some_bad s := ⟨s.val, bad3_self s⟩
  some_good s := ⟨s.val + 1, trivial, not_bad3_succ s⟩
  bad_possible b _ := ⟨⟨_, bad3_mod b⟩, ⟨_, not_bad3_mod_succ b⟩⟩
  bad_chance_eq b b' _ _ := (bad3_sum b).trans (bad3_sum b').symm
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by simp
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower _ _ h _ := by cases h
  welfare l _ n := E.G (cshare E l n) (cenv E l (cplace n) n) - 0
  suffering _ _ _ := 0
  share l _ n := cshare E l n
  good _ x e := E.G x e
  env l _ p n := cenv E l p n
  use l _ p n := cuse E l p n
  regen p := if p = .colony 0 then E.R else id
  suffering_nonneg _ _ _ := le_rfl
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := rfl
  good_mono_share _ e := E.G_mono_share e
  good_mono_env _ x := E.G_mono_env x
  use_nonneg l _ p n := by
    unfold cuse
    split_ifs
    exacts [(E.share_nonneg l n).trans (E.share_le_use l n), le_rfl]
  env_nonneg l _ p n := by
    unfold cenv
    split_ifs
    exacts [E.env_nonneg l n, E.e0_nonneg]
  env_step l _ p n := by
    unfold cenv cuse
    split_ifs <;> simp [Environment.envPath]
  regen_mono p := by
    split_ifs
    exacts [E.R_mono, monotone_id]
  share_nonneg l _ n := by
    unfold cshare
    split_ifs
    exacts [le_rfl, E.share_nonneg l n]
  budget l _ p n g hg := by
    by_cases hng : n ∈ g
    · have hsub : g ⊆ {n} := fun b hb => Finset.mem_singleton.2 (hg b hb).2
      have hle : ∑ b ∈ g, cshare E l b ≤ cshare E l n := by
        calc ∑ b ∈ g, cshare E l b ≤ ∑ b ∈ ({n} : Finset ℕ), cshare E l b :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => cshare_nonneg E l b
          _ = cshare E l n := Finset.sum_singleton _ _
      refine hle.trans ?_
      by_cases hn : n = 0
      · rw [show cshare E l n = 0 by simp [cshare, hn]]
        exact cuse_nonneg E l p n
      · have hp : p = .colony 0 := by rw [← (hg n hng).1]; simp [cplace, hn]
        simp only [cshare, cuse, hn, hp, ite_true, ite_false]
        exact E.share_le_use l n
    · have h0 : ∑ b ∈ g, cshare E l b = 0 :=
        Finset.sum_eq_zero fun b hb => absurd ((show b = n from (hg b hb).2) ▸ hb) hng
      rw [h0]
      exact cuse_nonneg E l p n
  Action := Unit
  act _ _ _ := ()
  payoffIf l _ n _ := E.G (cshare E l n) (cenv E l (cplace n) n) - 0
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by simp
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ hl _ := hl
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := Set.univ
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := subset_rfl

/-- **G3 holds in every colony model.** -/
theorem colC_badMinority (E : Environment.Economy) : BadMinority (colC E) := by
  refine ⟨fun b _ => ?_⟩
  have h1 : Contract.pBad (colC E) b = 1 := bad3_sum b
  rw [h1]
  show (2 : ℝ) * 1 < ∑ s ∈ (univ : Finset (Fin 3)), (1 : ℝ)
  norm_num

/-- In the dip economy (`Lex.Environment.dipE`) the colony's environment matters enough at its founding state 2:
the tangents hold at the colony with `t = 3`, `a = c = ρ = 1`, margin 1. -/
theorem colC_mattersEnough : MattersEnoughAt (colC Environment.dipE) (.colony 0) 2 3 1 1 1 where
  tangents :=
    { a_nonneg := zero_le_one
      good_le := fun b _ x e _ _ => by
        show x + e ≤ 3 + 1 * (x - ((if Place.colony 0 = Place.colony 0 then (fun e : ℝ => e + 1) else id) 2 - 2)) +
          1 * (e - 2)
        simp
        linarith
      regen_le := fun e _ => by
        show (if Place.colony 0 = Place.colony 0 then (fun e : ℝ => e + 1) else id) e ≤
          (if Place.colony 0 = Place.colony 0 then (fun e : ℝ => e + 1) else id) 2 + 1 * (e - 2)
        simp
        linarith }
  margin := by norm_num

/-- Under the dip economy's sustaining law every colonist gets 3. -/
theorem colC_sustain (s : Fin 3) {n : ℕ} (hn : n ≠ 0) : (colC Environment.dipE).welfare true s n = 3 := by
  show Environment.dipE.G (cshare Environment.dipE true n) (cenv Environment.dipE true (cplace n) n) - 0 = 3
  have hp : cplace n = .colony 0 := by simp [cplace, hn]
  rw [hp]
  simp only [cshare, cenv, hn, ite_false, ite_true]
  rw [Environment.envDip_true]
  norm_num [Environment.useDip]

/-- **The colony-floor premises are consistent with the axioms and G3**: in the colony economy built on the dip
economy, `MattersEnoughAt` holds at the colony, there is one colonist per generation from generation 1 on, every law
leaves the Earth individual as it is, and the sustaining law keeps every colonist at 3. So every justified law
protects the colony's environment for good (`colony_protectsEnvForGood`). -/
theorem colony_floor_consistent :
    MattersEnoughAt (colC Environment.dipE) (.colony 0) 2 3 1 1 1 ∧ BadMinority (colC Environment.dipE) ∧
      ∀ l, (colC Environment.dipE).Justified l → NotBelowForGoodAt (colC Environment.dipE) (.colony 0) 2 l := by
  refine ⟨colC_mattersEnough, colC_badMinority _, fun l hl => ?_⟩
  have : Nonempty (colC Environment.dipE).State := ⟨(0 : Fin 3)⟩
  refine colony_protectsEnvForGood colC_mattersEnough (rep := id) (n0 := 1) (κ := 1)
    (fun n hn => ⟨by show cplace n = _; simp [cplace]; omega, rfl⟩) (fun b _ _ => rfl) (fun _ _ => rfl)
    (lS := true) (Set.mem_univ _) (fun s b hb => ?_) (fun s b _ hb => ?_) hl
  · have hb0 : b = 0 := by
      by_contra hne
      exact hb ⟨by show cplace b = _; simp [cplace, hne], Nat.one_le_iff_ne_zero.2 hne⟩
    subst hb0
    show Environment.dipE.G (cshare Environment.dipE true 0) (cenv Environment.dipE true (cplace 0) 0) - 0 =
      Environment.dipE.G (cshare Environment.dipE l 0) (cenv Environment.dipE l (cplace 0) 0) - 0
    simp [cshare, cenv, cplace]
  · rw [colC_sustain s (Nat.one_le_iff_ne_zero.1 hb)]

end Models

/-! ## 9. Tasks spanning bodies, independence of colonies, trade between bodies (008.47(b), 008.53, 002.63(d)) -/

section Bodies

variable {W : World} {C : Contract W}

/-- **(b) The fast parts of a task spanning two bodies go to a level on each body (every chooser).** Under light delay
(`International.LightDelay`) and premise U (`International.UnableBeaten`), a justified law assigns a fast part arising
on one body and a fast part arising on another to two different levels, each seated where its part arises: no single
level can answer both in time. -/
theorem fast_parts_split (V : Levels C) {delay : Place → Place → ℝ} {site : C.Task → Place}
    {response : C.Task → ℝ} (hD : International.LightDelay C V delay site response)
    (hU : International.UnableBeaten C V) {l : C.Law} (hl : C.Justified l) {t₁ t₂ : C.Task}
    (h₁ : International.Fast delay site response t₁) (h₂ : International.Fast delay site response t₂)
    (hne : site t₁ ≠ site t₂) :
    V.seat (C.assigned l t₁) = site t₁ ∧ V.seat (C.assigned l t₂) = site t₂ ∧
      C.assigned l t₁ ≠ C.assigned l t₂ := by
  have e₁ := International.Justified.decides_at_site V hD hU hl h₁
  have e₂ := International.Justified.decides_at_site V hD hU hl h₂
  refine ⟨e₁, e₂, fun he => hne ?_⟩
  rw [← e₁, ← e₂, he]

/-- **No level can answer in time one task that must be answered at two bodies.** If a level can do a task only when
its seat hears of it in time at both sites, and a signal between two distinct places takes longer than the task
allows, no level can do it. Under premise U every law that keeps such a task whole is beaten, so the law splits it:
the fast parts to each body (`fast_parts_split`), the rest to the level that reaches both. -/
theorem no_level_spans {L : Type*} {can : L → Prop} {seat : L → Place} {delay : Place → Place → ℝ}
    {p₁ p₂ : Place} {r : ℝ} (hne : p₁ ≠ p₂) (hcan : ∀ j, can j → delay (seat j) p₁ ≤ r ∧ delay (seat j) p₂ ≤ r)
    (hfar : ∀ q q', q ≠ q' → r < delay q q') : ∀ j, ¬ can j := by
  intro j hj
  obtain ⟨h1, h2⟩ := hcan j hj
  by_cases hs : seat j = p₁
  · have := hfar (seat j) p₂ (by rw [hs]; exact hne)
    linarith
  · have := hfar (seat j) p₁ hs
    linarith

/-- **The shared part goes to a level that reaches both bodies** (P4 in its derived form): a task affecting beings on
two bodies is assigned to a level whose reach includes both. Under subsidiarity it is the smallest such level: a treaty
of the two polities, or the interplanetary level (Article I6(2)). -/
theorem shared_reaches_both (V : Levels C) {l : C.Law} (hP4 : C.SubsidiaryCapable V.move V.can l) {t : C.Task}
    {b₁ b₂ : W.Being} (h₁ : b₁ ∈ C.affected t) (h₂ : b₂ ∈ C.affected t) :
    b₁ ∈ C.scope (C.assigned l t) ∧ b₂ ∈ C.scope (C.assigned l t) :=
  ⟨(hP4 t).1.1 h₁, (hP4 t).1.1 h₂⟩

/-- **(002.63(d)) Independence and union are judged alike when they give every being the same** (every chooser): if a
colony's independence, with its shared tasks handled by an enforced treaty as well as a common government would handle
them, leaves every being as union does, the veil does not choose between them. The choice falls to the majority step,
among those affected on both bodies, at the smallest level that contains both (not the colony alone). -/
theorem independence_iff {li lu : C.Law} (hi : li ∈ C.feasible) (hu : lu ∈ C.feasible)
    (h : ∀ s b, C.welfare li s b = C.welfare lu s b) : C.Justified li ↔ C.Justified lu :=
  ⟨fun hj => justified_congr hj hu fun s b => (h s b).symm, fun hj => justified_congr hj hi h⟩

/-- **Union is rejected where the colony's own government would do better for it and no worse for anyone** (every
chooser): once the delay-driven tasks cover so much of government that a common government costs the colonists
(decisions that arrive late, or are made far away) and an enforced treaty handles the shared rest as well, the union
law is not justified. -/
theorem union_not_justified {li lu : C.Law} (hi : li ∈ C.feasible) (hle : ∀ s b, C.welfare lu s b ≤ C.welfare li s b)
    {s₀ : C.State} {b₀ : W.Being} (hlt : C.welfare lu s₀ b₀ < C.welfare li s₀ b₀) : ¬ C.Justified lu :=
  not_justified_of_better hi hle ⟨s₀, b₀, hlt⟩

/-- **Trade between bodies pays exactly when the price gap exceeds the cost of carriage.** A unit made on one body at
the cost `p₁` and worth `p₂` on the other, carried at the cost `τ`: some price `π` leaves the seller (`π - p₁ - τ`) and
the buyer (`p₂ - π`) both strictly better off exactly when `τ < p₂ - p₁`. The carriage cost is a real cost, not a
tariff; free trade with compensation (Article I3) applies between bodies as on Earth. -/
theorem trade_pays_iff (p₁ p₂ τ : ℝ) : (∃ π, 0 < π - p₁ - τ ∧ 0 < p₂ - π) ↔ τ < p₂ - p₁ := by
  constructor
  · rintro ⟨π, h1, h2⟩
    linarith
  · intro h
    exact ⟨(p₁ + τ + p₂) / 2, by linarith, by linarith⟩

end Bodies

/-! ## 10. Transfers between planets (007.41(b)) -/

section Transfers

variable {W : World} {C : Contract W}

/-- **(b) Transfers between planets stop at equalization, net of the loss in carriage (every chooser weakly, the
utilitarian strictly).** Two beings of equal standing, a giver `gv` (on Earth, say) and a receiver `rc` (in a colony):
the law `l` adds to `l'` a transfer of `d` from the giver of which `g < d` arrives. If in every state the receiver
under `l'` is already at or above what the giver keeps under `l`, `l'` is superior: the insurance before birth crosses
planets (one veil, Article I1), but a lossy transfer is never owed past the point where it would leave the receiver
ahead. Below that point the choosers split (`Models.transfer_band`): the band is the legislature's. -/
theorem overshoot_superior {l l' : C.Law} {gv rc : W.Being} (hne : gv ≠ rc) (hch : C.chance gv = C.chance rc)
    {d g : ℝ} (hg : 0 ≤ g) (hgd : g < d) (hgv : ∀ s, C.welfare l s gv = C.welfare l' s gv - d)
    (hrc : ∀ s, C.welfare l s rc = C.welfare l' s rc + g)
    (hover : ∀ s, C.welfare l' s gv - d ≤ C.welfare l' s rc)
    (hrest : ∀ s b, b ≠ gv → b ≠ rc → C.welfare l s b = C.welfare l' s b) [Nonempty C.State] :
    C.Superior l' l := by
  classical
  refine superior_of_groupState (G := {gv, rc}) (fun s b hb => ?_) (fun φ hφ s => ?_) ⟨id, chooser_id, ?_⟩
  · have h1 : b ≠ gv := fun e => hb (by simp [e])
    have h2 : b ≠ rc := fun e => hb (by simp [e])
    exact (hrest s b h1 h2).symm
  · rw [Finset.sum_pair hne, Finset.sum_pair hne, hgv s, hrc s, hch]
    have := lossy_transfer_le hφ hg hgd.le (hover s)
    nlinarith [C.chance_pos rc]
  · obtain ⟨s⟩ := ‹Nonempty C.State›
    refine ⟨s, ?_⟩
    rw [Finset.sum_pair hne, Finset.sum_pair hne, hgv s, hrc s, hch]
    simp only [id]
    nlinarith [C.chance_pos rc]

end Transfers

/-! ## 11. Review across light delay (003.58) -/

section Review

variable {W : World} {C : Contract W}

/-- **(a) A colony's court of last resort for what cannot wait (every chooser).** Under the round-trip premise and
premise U, a justified law assigns a matter that must be settled sooner than the round trip from its site to any
other place (a stay, an urgent injunction, a detention) to a court seated at the site: an appeal to an Earth court
that takes at least the round trip cannot be the last word on it (Const. Art. 120). -/
theorem Justified.review_at_site (V : Levels C) {delay : Place → Place → ℝ} {site : C.Task → Place}
    {response : C.Task → ℝ} (hD : RoundTrip C V delay site response) (hU : International.UnableBeaten C V)
    {l : C.Law} (hl : C.Justified l) {t : C.Task}
    (hfast : ∀ q, q ≠ site t → response t < delay (site t) q + delay q (site t)) :
    V.seat (C.assigned l t) = site t := by
  have hcan : V.can (C.assigned l t) t := by
    by_contra hc
    obtain ⟨l', hl', hs⟩ := hU.beaten l t hl.1 hc
    exact hl.2 l' hl' hs
  by_contra hne
  exact absurd (hD.can_rt _ t hcan) (not_le.2 (hfast _ hne))

/-- **(b), (c) Stay execution pending review exactly when the expected harm of executing a wrong decision exceeds the
expected cost of waiting (the utilitarian; a Hand rule).** Executing (`le`) rather than staying (`ls`) takes `hw s ≥ 0`
from the losing side `L` (the irreversible harm of a wrong decision, which later review on Earth can only compensate,
a transfer that undoes nothing) and spares the winning side `Wn` the cost `dw s ≥ 0` of waiting; nobody else is
affected. The utilitarian strictly prefers the stay, over every long horizon, exactly when
`chance Wn · E[dw] < chance L · E[hw]`. -/
theorem stay_util_iff {le ls : C.Law} {L Wn : W.Being} (hne : L ≠ Wn) {hw dw : C.State → ℝ}
    (hL : ∀ s, C.welfare le s L = C.welfare ls s L - hw s) (hW : ∀ s, C.welfare le s Wn = C.welfare ls s Wn + dw s)
    (hrest : ∀ s b, b ≠ L → b ≠ Wn → C.welfare le s b = C.welfare ls s b) :
    (∀ᶠ T in atTop, C.value T id le < C.value T id ls) ↔
      C.chance Wn * ∑ s ∈ C.states, C.prob s * dw s < C.chance L * ∑ s ∈ C.states, C.prob s * hw s := by
  classical
  have hS : ∀ s b, b ∉ ({L, Wn} : Finset W.Being) → C.welfare ls s b = C.welfare le s b := fun s b hb =>
    (hrest s b (fun e => hb (by simp [e])) (fun e => hb (by simp [e]))).symm
  have hdelta : delta C {L, Wn} id ls le =
      C.chance L * ∑ s ∈ C.states, C.prob s * hw s - C.chance Wn * ∑ s ∈ C.states, C.prob s * dw s := by
    unfold delta
    simp only [id]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_pair hne, hL s, hW s]
    ring
  have hev := eventually_value_sub {L, Wn} hS id
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and hev).exists
    rw [hdelta] at h2
    linarith
  · intro h
    exact hev.mono fun T hT => by rw [hdelta] at hT; linarith

end Review

/-! ### Models for sections 9–11 -/

namespace Models

/-- The seats of the three levels of the models: the colony's in the colony, Earth's and the interplanetary level's
on Earth. -/
def seatS : Fin 3 → Place := ![.colony 0, .earth, .earth]

/-- Light delay in the models: none at a place, 200 seconds between distinct places (Mars at its closest, about
three light-minutes). -/
noncomputable def delayS (p q : Place) : ℝ := if p = q then 0 else 200

/-- How fast each task must be answered: tasks 0 (in the colony) and 1 (on Earth) within 100 seconds; the shared task
2 can wait. -/
def responseS : Fin 3 → ℝ := ![100, 100, 10000]

/-- **The spanning model.** The laws are the assignments of the three tasks to the three levels. A level can do a task
exactly when it is the task's own level (the colony's for the colony's fast task, Earth's for Earth's, the
interplanetary level for the shared one). Every being's welfare is the number of tasks assigned to a level that can do
them. -/
noncomputable abbrev spanC : Contract sw :=
  spaceC (Fin 3 → Fin 3) Set.univ (fun l _ _ => ((univ.filter fun t => l t = t).card : ℝ)) fun l => l

/-- The levels of the spanning model: handing a task to a level updates the assignment. -/
noncomputable def spanV : Levels spanC where
  move l t j := Function.update l t j
  move_assigned l t j := by simp
  can j t := j = t
  seat := seatS

/-- **The light-delay premises are consistent with the axioms and G3** (`LightDelay`, `RoundTrip`, U), and there a
justified law splits the spanning work: the colony's fast task goes to the colony's level, seated in the colony, and
Earth's to Earth's (`fast_parts_split`). -/
theorem span_consistent :
    International.LightDelay spanC spanV delayS seatS responseS ∧ RoundTrip spanC spanV delayS seatS responseS ∧
      International.UnableBeaten spanC spanV ∧ BadMinority spanC ∧
      ∀ l, spanC.Justified l → spanV.seat (spanC.assigned l 0) = .colony 0 ∧
        spanV.seat (spanC.assigned l 1) = .earth := by
  have hD : International.LightDelay spanC spanV delayS seatS responseS :=
    ⟨fun j t (h : j = t) => by subst h; fin_cases j <;> simp [spanV, delayS, seatS, responseS]⟩
  have hU : International.UnableBeaten spanC spanV := by
    refine ⟨fun l t _ hc => ⟨Function.update l t t, Set.mem_univ _, superior_of_paretoBetter ⟨?_, ?_⟩⟩⟩
    · have hsub : (univ.filter fun t' => l t' = t') ⊆ (univ.filter fun t' => Function.update l t t t' = t') := by
        intro t' ht'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢
        by_cases h : t' = t
        · subst h; simp
        · rw [Function.update_of_ne h]; exact ht'
      intro s b
      show ((univ.filter fun t' => l t' = t').card : ℝ) ≤ ((univ.filter fun t' => Function.update l t t t' = t').card : ℝ)
      exact_mod_cast Finset.card_le_card hsub
    · refine ⟨0, 0, ?_⟩
      have hss : (univ.filter fun t' => l t' = t') ⊂ (univ.filter fun t' => Function.update l t t t' = t') := by
        rw [Finset.ssubset_iff_of_subset]
        · have hc' : ¬ l t = t := hc
          exact ⟨t, by simp, by simpa using hc'⟩
        · intro t' ht'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢
          by_cases h : t' = t
          · subst h; simp
          · rw [Function.update_of_ne h]; exact ht'
      show ((univ.filter fun t' => l t' = t').card : ℝ) < ((univ.filter fun t' => Function.update l t t t' = t').card : ℝ)
      exact_mod_cast Finset.card_lt_card hss
  refine ⟨hD, ⟨fun j t (h : j = t) => by subst h; fin_cases j <;> simp [spanV, delayS, seatS, responseS]⟩, hU,
    spaceC_badMinority, fun l hl => ?_⟩
  have hf0 : International.Fast (C := spanC) delayS seatS responseS 0 := fun q hq => by
    simp [delayS, hq, responseS]; norm_num
  have hf1 : International.Fast (C := spanC) delayS seatS responseS 1 := fun q hq => by
    simp [delayS, hq, responseS]; norm_num
  obtain ⟨e0, e1, -⟩ := fast_parts_split spanV hD hU hl hf0 hf1 (by simp [seatS])
  exact ⟨by rw [e0]; simp [seatS], by rw [e1]; simp [seatS]⟩

/-- **The transfer band.** The Earth individual 0 has 4 and the colonist 3 has 0 without a transfer (`false`); with
a transfer of 2 of which 1 arrives (`true`) they have 2 and 1. -/
noncomputable def wTr (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then (if l then 2 else 4) else if b = 3 then (if l then 1 else 0) else 1

/-- **Below equalization the choosers split** (premise of `overshoot_superior` needed): both the lossy transfer and
no transfer are justified; the utilitarian prefers no transfer (6 against 5 in every state), the cautious chooser
`min (·, 1)` the transfer. -/
theorem transfer_band : (spaceC Bool Set.univ wTr fun _ _ => 2).Justified false ∧
    (spaceC Bool Set.univ wTr fun _ _ => 2).Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [spaceC_value hT, spaceC_value hT]
      norm_num [wTr, Fin.sum_univ_four]
  · cases l'
    · exact not_superior_of_floor (t := 1) (fun s b => by fin_cases b <;> simp [wTr])
        ⟨0, 3, by simp [wTr]⟩
    · exact superior_irrefl _

/-- **The overshoot model**: a transfer of 4 from the Earth individual (4 to 0) of which 2 arrive (colonist 0 to 2),
against no transfer. -/
noncomputable def wOver (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then (if l then 0 else 4) else if b = 3 then (if l then 2 else 0) else 1

/-- **`overshoot_superior`'s premises are consistent with the axioms and G3**: here the receiver is already at what the
giver would keep (0), and no transfer is superior to the lossy overshoot. -/
theorem overshoot_consistent : (spaceC Bool Set.univ wOver fun _ _ => 2).Superior false true ∧
    BadMinority (spaceC Bool Set.univ wOver fun _ _ => 2) := by
  have : Nonempty (spaceC Bool Set.univ wOver fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  refine ⟨overshoot_superior (gv := 0) (rc := 3) (d := 4) (g := 2) (by decide) rfl (by norm_num) (by norm_num)
    (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s b h0 h3 => ?_), spaceC_badMinority⟩
  · show wOver true s 0 = wOver false s 0 - 4
    norm_num [wOver]
  · show wOver true s 3 = wOver false s 3 + 2
    norm_num [wOver]
  · show wOver false s 0 - 4 ≤ wOver false s 3
    norm_num [wOver]
  · show wOver true s b = wOver false s b
    simp [wOver, h0, h3]

/-- **Independence needs an enforced treaty.** Without one (`false`), the colonist gains 2 and the Earth individuals
lose what the shared tasks gave them (each 0); union (`true`) gives everyone 1. -/
noncomputable def wInd (l : Bool) (_ : Fin 4) (b : B4) : ℝ := if l then 1 else if b = 3 then 2 else 0

/-- **Independence without an enforced treaty is rejected** (every chooser weakly, the cautious chooser strictly):
union equalizes at a level above the mean (Jensen, `Contract.superior_of_equalize`). G3 holds. -/
theorem independence_needs_treaty : (spaceC Bool Set.univ wInd fun _ _ => 2).Superior true false ∧
    ¬ (spaceC Bool Set.univ wInd fun _ _ => 2).Justified false ∧
    BadMinority (spaceC Bool Set.univ wInd fun _ _ => 2) := by
  have hsup : (spaceC Bool Set.univ wInd fun _ _ => 2).Superior true false := by
    refine superior_of_equalize (G := univ) (m := fun _ => 1) (w0 := 1) (fun _ _ => rfl)
      (fun s b _ => by simp [wInd]) (fun s => ?_) (fun s b hb => absurd (mem_univ b) hb)
      ⟨0, 0, mem_univ _, by simp [wInd]⟩
    show ∑ b : B4, wInd false s b ≤ (univ : Finset B4).card * 1
    norm_num [wInd, Fin.sum_univ_four]
  exact ⟨hsup, fun h => h.2 true (Set.mem_univ _) hsup, spaceC_badMinority⟩

end Models

/-! ### Models for sections 2 and 7 (core) -/

namespace Models

/-- **The trust model.** The rent 2 of a celestial resource: `false` gives it to the present individuals 0 and 1 (1
each), `true` holds it in trust and pays it per being across the generations (1/2 each, to 0, 1, 2 and the
colonist 3). -/
noncomputable def wTrust (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if l then 1 / 2 else if genS b = 0 then 1 else 0

/-- **`superior_of_trust`'s premises are consistent with the axioms and G3**, and there the trust is superior to
appropriation by the present generation (every chooser weakly, the cautious chooser strictly). -/
theorem trust_consistent : (spaceC Bool Set.univ wTrust fun _ _ => 2).Superior true false ∧
    BadMinority (spaceC Bool Set.univ wTrust fun _ _ => 2) := by
  have : Nonempty (spaceC Bool Set.univ wTrust fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  refine ⟨superior_of_trust (P := {0, 1}) (L := {2, 3}) (x := 0) (R := 2) (w0 := 1) (by decide) (by simp) (by simp)
    (by norm_num) (fun _ _ => rfl) (fun s b hb => ?_) (fun s b hb => ?_) (fun s b hb => ?_) (fun s b hb => ?_),
    spaceC_badMinority⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> norm_num [wTrust, genS]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> norm_num [wTrust, genS]
  · show wTrust true s b = 0 + 2 / (({0, 1} ∪ {2, 3} : Finset B4).card : ℝ)
    rw [show ({0, 1} ∪ {2, 3} : Finset B4).card = 4 from by decide]
    norm_num [wTrust]
  · exact absurd (by fin_cases b <;> simp) hb

/-- **The contamination model (core).** The mission's individual 0 gains 1/8 from skipping protection; the being 3
(standing for possible life at the colony's place, a later generation's) loses 1 in state 0 only (life is there in one
state of four). -/
noncomputable def wCont (l : Bool) (s : Fin 4) (b : B4) : ℝ :=
  if b = 3 then (if l ∧ s = 0 then -1 else 0) else if b = 0 then (if l then 1 + 1 / 8 else 1) else 1

/-- **The `Contamination` premise is consistent with the axioms and G3**, and there contamination is rejected (every
chooser): the gain `1/8 · 4` is below the expected harm `1` at the being's standing. -/
theorem contamination_consistent :
    Contamination (spaceC Bool Set.univ wCont fun _ _ => 2) {0} 3 true false (1 / 8)
        (fun s => if s = 0 then 1 else 0) 0 ∧
      ¬ (spaceC Bool Set.univ wCont fun _ _ => 2).Justified true ∧
      BadMinority (spaceC Bool Set.univ wCont fun _ _ => 2) := by
  have hC : Contamination (spaceC Bool Set.univ wCont fun _ _ => 2) {0} 3 true false (1 / 8)
      (fun s => if s = 0 then 1 else 0) 0 :=
    { o_not_mem := by decide
      g_nonneg := by norm_num
      ℓ_nonneg := fun s => by split_ifs <;> norm_num
      gain := fun s b hb => by
        rw [Finset.mem_singleton] at hb
        subst hb
        show wCont true s 0 = wCont false s 0 + 1 / 8
        norm_num [wCont]
      harm := fun s => by
        show wCont true s 3 = wCont false s 3 - (if s = 0 then 1 else 0)
        by_cases h : s = 0 <;> simp [wCont, h]
      rest := fun s b hb h3 => by
        rw [Finset.mem_singleton] at hb
        show wCont true s b = wCont false s b
        simp [wCont, hb, h3]
      above := fun s b hb => by
        rw [Finset.mem_singleton] at hb
        subst hb
        show (0 : ℝ) ≤ wCont false s 0
        norm_num [wCont]
      below := fun s => by
        show wCont false s 3 ≤ 0
        norm_num [wCont] }
  refine ⟨hC, hC.not_justified ⟨0, by norm_num⟩ (Set.mem_univ _) ?_, spaceC_badMinority⟩
  simp only [Contract.mass]
  norm_num [Fin.sum_univ_four]

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias line_use_nonneg := Environment.Line.line_use_nonneg
@[deprecated (since := "2026-12-11")] alias bad3 := Environment.Line.bad3
@[deprecated (since := "2026-12-11")] alias bad3_self := Environment.Line.bad3_self
@[deprecated (since := "2026-12-11")] alias not_bad3_succ := Environment.Line.not_bad3_succ
@[deprecated (since := "2026-12-11")] alias bad3_mod := Environment.Line.bad3_mod
@[deprecated (since := "2026-12-11")] alias not_bad3_mod_succ := Environment.Line.not_bad3_mod_succ
@[deprecated (since := "2026-12-11")] alias bad3_sum := Environment.Line.bad3_sum
@[deprecated (since := "2026-12-11")] alias lineC := Environment.Line.lineC
@[deprecated (since := "2026-12-11")] alias lineC_value := Environment.Line.lineC_value
@[deprecated (since := "2026-12-11")] alias lineC_badMinority := Environment.Line.lineC_badMinority
@[deprecated (since := "2026-12-11")] alias B4 := Worlds.Space4.B4
@[deprecated (since := "2026-12-11")] alias placeS := Worlds.Space4.placeS
@[deprecated (since := "2026-12-11")] alias genS := Worlds.Space4.genS
@[deprecated (since := "2026-12-11")] alias sw := Worlds.Space4.sw
@[deprecated (since := "2026-12-11")] alias scopeS := Worlds.Space4.scopeS
@[deprecated (since := "2026-12-11")] alias affectedS := Worlds.Space4.affectedS
@[deprecated (since := "2026-12-11")] alias spaceC := Worlds.Space4.spaceC
@[deprecated (since := "2026-12-11")] alias spaceC_badMinority := Worlds.Space4.spaceC_badMinority
@[deprecated (since := "2026-12-11")] alias upto_sw := Worlds.Space4.upto_sw
@[deprecated (since := "2026-12-11")] alias spaceC_value := Worlds.Space4.spaceC_value

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias trust_superior := Contract.superior_of_trust
@[deprecated (since := "2026-12-11")] alias superior_of_floorWhere := Contract.superior_of_floorWhere
@[deprecated (since := "2026-12-11")] alias incr_anti := Contract.incr_anti_add
@[deprecated (since := "2026-12-11")] alias lossy_transfer_le := Contract.lossy_transfer_le
@[deprecated (since := "2026-12-11")] alias RoundTrip := International.RoundTrip
@[deprecated (since := "2026-12-11")] alias NotBelowForGoodAt := Environment.NotBelowForGoodAt
@[deprecated (since := "2026-12-11")] alias TangentsAt := Environment.TangentsAt
@[deprecated (since := "2026-12-11")] alias MattersEnoughAt := Environment.MattersEnoughAt
@[deprecated (since := "2026-12-11")] alias MattersEnoughAt.ofEarth := Environment.MattersEnoughAt.ofEarth

end Lex.Space
