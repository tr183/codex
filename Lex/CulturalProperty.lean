/-
Lex.CulturalProperty: restitution of stolen and looted cultural property (good-faith purchase, limitation, the
discovery rule), export bans and national treasures against purchase options, moral rights in works of art, resale
royalties (droit de suite). `spread_four` is the case `n = 4` of the core's `Contract.spread_n`; the two Pareto
proofs use the core's `Contract.paretoBetter_of_one` and `paretoBetter_of_pair`. Article 004.93.

IMPORTS: `Lex.PropertyII`: the cheaper-avoider tools `borne`,
`cheaper_avoider_lt`, `dearerAvoider_not_justified`, `registered_no_best`, and (core) `Contract.costlier_not_justified`
and the model builder `Worlds.Space4.spaceC` with `spaceC_value` and `spaceC_badMinority`. Cited, not imported:
`Lex.IPII` (moral rights not absolute; `Confusion`, `persona_control`), `Lex.TradeII` (trade measures only
against harm), `Lex.CommercialFinance` (`loss_to_cheaper_avoider`, `register_eventually_cheaper`), `Lex.Rectification`
(successors of wronged beings).

PREMISES. The veil (`Contract.Justified`, later generations behind it); G1–G3 (every model has four actors and one
bad actor per state: `Worlds.Space4.spaceC_badMinority`); I1 (a self-interested party takes what pays: an owner is
diligent, a buyer checks provenance, an owner destroys or sells, exactly when it pays); the one transfers premise
(`Contract.Transfers`) where costs are compared. Premises introduced, as hypotheses of the theorems: the cheaper
avoider of a theft is the buyer (`k < a`); no public access under a ban (`banNoAccess_not_justified`); no harm to third
parties from a waiver of moral rights (`hthird` of `nonWaivable_not_justified`); a buyer of art diversified across
works (the models `Models.wRoy` against `Models.wRoy2`).

WHAT IS DERIVED
(1) Restitution (004.93(a)). A stolen or looted work stays its owner's against a good-faith buyer: the buyer, who can
  check provenance (a register of stolen works, the dealer's records), is the cheaper avoider of the loss, and the rule
  that lets the buyer keep it is not justified, given transfers (`stolenWork_owner_wins`, every chooser; from
  `PropertyII.dearerAvoider_not_justified`). Limitation: a period running from the theft gives a diligent owner of a
  hidden work nothing (`theftPeriod_no_diligence`); a period running from when the owner knew or, had it registered the
  loss, would have known (the discovery rule with a diligence condition) induces registration over a strictly wider
  range than actual discovery alone (`diligenceRule_wider`, `diligenceRule_gap`); against a work entered in a public
  register of stolen works no period is best (`registeredStolen_no_best`, from `PropertyII.registered_no_best`).
(2) Export bans (004.93(b)). An export ban that keeps a work in a private home without public access only moves
  value from the owner to nobody and is not justified, with no transfers premise (`banNoAccess_not_justified`, every
  chooser; Merryman 1986; consistent: `Models.banNoAccess_consistent`; needed: `Models.banAccess_needed`, where public
  access outweighs the owner's loss the ban is justified against free export). A purchase option (the polity may buy at the price offered abroad, or pay the owner the
  difference to keep the work at home with public access) yields `max vf (vd + g)`, never less than free export or a
  ban (`option_ge_export`, `option_ge_ban`), strictly more than a ban whose public value is below the owner's loss
  (`option_gt_ban`); such a ban is not justified given transfers (`costlyBan_not_justified`, every chooser). Even
  where retention is worth its cost, the uncompensated ban is beaten by the compensated one, which spreads the cost over
  every member (`spread_four`, `Models.compensated_superior`: every chooser weakly, the cautious strictly).
(3) Moral rights (004.93(c)). Where a waiver harms no third party, a non-waivable integrity right is not justified:
  a waiver for a price leaves artist and owner better off (`nonWaivable_not_justified`, every chooser; consistent:
  `Models.moralRights_consistent`). The premise is needed: where an altered work still presented as the artist's
  deceives viewers, the non-waivable rule is justified (`Models.moralRights_needed`), so the non-waivable part is the
  duty not to deceive (attribution, labelling of alterations), as in Lex.IPII. Destruction: an offer to the artist (or
  the public) before destruction yields `max v d`, beating both free destruction and a ban (`offer_ge_free`,
  `offer_ge_ban`, `free_loses`, `ban_loses`).
(4) Resale royalties (004.93(d)). A royalty share of resale prices is a deferred price: the first sale price falls by
  the expected discounted royalties (`royalty_deferred_price`, Solow 1998), and with collection costs the artist ends
  strictly worse off in expectation (`royalty_costly`). The royalty turns a sure price into a lottery; with buyers
  diversified across works every chooser weakly prefers the sure price, the cautious strictly
  (`royalty_lottery_le`, `Models.royalty_consistent`: the mandatory royalty is not justified). The premise is needed:
  where the buyer bears the resale risk undiversified, the royalty shares risk and is justified
  (`Models.royalty_needed`).

NOT DERIVABLE HERE (rank: below the veil, defaults; no rule above the veil is added): the length of the period from
discovery and of a long-stop for unregistered works (shaped by `PropertyII.period_mono`, `period_anti_proof`); the
split of a loss where owner and buyer are equally cheap avoiders (the equal-rights step: a fair division, the
Washington Principles' "just and fair solution"); the level of public value that justifies retention (the polity's
willingness to pay, a public good); who among successors holds a looted work's claim (Lex.Rectification).

CHOICES MADE: CP1 stolen and looted works are returned to the
owner without compensation from the owner (the buyer sues its seller; no public-auction exception); CP2 a public
register of stolen cultural objects; no period runs against a registered work; otherwise a period from when the owner
knew or, with diligence (registration), would have known, plus a long-stop for unregistered works (DEFAULT 30 years);
dealers must check the register (cheaper avoider); CP3 no export ban without compensation; national treasures by a
purchase option at the foreign price within a fixed period, or compensated retention with public access; no absolute
inalienability of public collections (deaccession at a public test); CP4 moral rights waivable by signed writing,
except the duty not to present an altered or misattributed work as the artist's; destruction of a work of
recognized standing only after an offer to the artist; CP5 no mandatory resale royalty; contractual royalties free.
-/
import Lex.PropertyII

open Finset Filter Topology

namespace Lex.CulturalProperty

open Contract

/-! ## 1. Restitution: good-faith purchase, limitation and the discovery rule (004.93(a)) -/

section Restitution

variable {W : World} {C : Contract W}

/-- **A stolen or looted work stays its owner's against a good-faith buyer, given transfers (every chooser).** The
owner `o` could have prevented the theft only at a cost `a` (guards, insurance against theft are dearer than the loss
for most works); the buyer `bu` can check the work's provenance (a register of stolen works, the seller's records) at
a cost `k < a`, and checking is worth it (`k < L`). With transfers between owner and buyer (the price adjusts), the
rule `lKeep` that lets the buyer keep the work, which puts the loss on the owner, is not justified; the rule
`lReturn`, which returns the work and leaves the buyer to sue its seller, beats it. A restatement of
`PropertyII.dearerAvoider_not_justified` for cultural property. -/
theorem stolenWork_owner_wins [Nonempty C.State] [DecidableEq W.Being] {o bu : W.Being}
    (hT : Transfers C {o, bu}) {lKeep lReturn : C.Law} (hR : lReturn ∈ C.feasible) {κ : C.State → ℝ}
    {k a L : ℝ} (hka : k < a) (hkL : k < L)
    (hout : ∀ s c, c ∉ ({o, bu} : Finset W.Being) → C.welfare lKeep s c ≤ C.welfare lReturn s c)
    (hK : ∀ s, total C {o, bu} lKeep s = κ s - PropertyII.borne a L)
    (hRt : ∀ s, total C {o, bu} lReturn s = κ s - PropertyII.borne k L) :
    ¬ C.Justified lKeep :=
  PropertyII.dearerAvoider_not_justified hT hR hka hkL hout hK hRt

/-- An owner's net return from diligence (registering the loss, searching): it recovers a claim worth `L` with
chance `q`, at cost `r`. -/
def diligencePay (q L r : ℝ) : ℝ := q * L - r

/-- **A period running from the theft gives a diligent owner of a hidden work nothing.** Where a stolen work surfaces
only after a period counted from the theft has run, the owner's claim is barred whatever it does, so it is worth `0`
and diligence (at cost `r > 0`) never pays: the rule rewards concealment and gives owners no reason to register. -/
theorem theftPeriod_no_diligence {q r : ℝ} (hr : 0 < r) : diligencePay q 0 r < 0 := by
  unfold diligencePay; linarith

/-- **The discovery rule with a diligence condition induces registration over a wider range (I1).** Under actual
discovery alone (the period runs from when the owner in fact learns where the work is) the owner keeps its claim
whether or not it registered the loss, so registering gains it only the extra chance of recovery, `(q1 - q0) L`.
Under the rule that the period runs from when the owner knew or, had it registered, would have known, an owner that
did not register loses the claim, so registering gains it `q1 L`. Whenever registering pays under the first rule it
pays under the second. -/
theorem diligenceRule_wider {q0 q1 L r : ℝ} (hq0 : 0 ≤ q0) (hL : 0 ≤ L)
    (h : 0 ≤ diligencePay (q1 - q0) L r) : 0 ≤ diligencePay q1 L r := by
  unfold diligencePay at *; nlinarith [mul_nonneg hq0 hL]

/-- **Strictly wider.** Where the owner's chance of recovering the work without registering is positive and the cost
of registering lies between the extra chance's value and the whole claim's, the owner registers under the diligence
rule and not under actual discovery. A register of stolen works lowers every buyer's cost of checking
(`PropertyII.registry_pays_iff`), a gain the owner does not count, so the diligence rule is the one that fills it. -/
theorem diligenceRule_gap {q0 q1 L r : ℝ} (hlow : (q1 - q0) * L < r) (hhigh : r ≤ q1 * L) :
    diligencePay (q1 - q0) L r < 0 ∧ 0 ≤ diligencePay q1 L r := by
  unfold diligencePay; constructor <;> linarith

/-- **Against a work entered in a public register of stolen works, no period is best.** A limitation period of
length `T` costs the owner's checking, `c · a T` (its cost per unit of time falls as the period grows), plus the cost
of proving title and theft, which for a registered work does not grow with age (`g0`). If checking costs anything,
every period is beaten by a longer one: no period should run against a registered stolen work
(`PropertyII.registered_no_best`). For unregistered works proof gets dearer with age, and a period from discovery
with a long-stop is the weighing of `PropertyII.period_anti_proof`. -/
theorem registeredStolen_no_best {a : ℝ → ℝ} (ha : StrictAnti a) {c g0 : ℝ} (hc : 0 < c) (T : ℝ) :
    c * a (T + 1) + g0 < c * a T + g0 :=
  PropertyII.registered_no_best ha hc T

end Restitution

/-! ## 2. Export bans, national treasures and purchase options (004.93(b)) -/

section Export

variable {W : World} {C : Contract W}

/-- The surplus of a purchase option (or compensated retention): a work is worth `vf` to the best buyer abroad, `vd`
to the best buyer at home, and keeping it at home with public access is worth `g` to the polity's members (a public
good, priced by what they would pay). The option keeps the work at home exactly when `vd + g ≥ vf`, so its surplus is
the larger of the two. Free export yields `vf`; an uncompensated ban yields `vd + g`. -/
noncomputable def optionSurplus (vf vd g : ℝ) : ℝ := max vf (vd + g)

/-- A purchase option never yields less than free export. -/
theorem option_ge_export (vf vd g : ℝ) : vf ≤ optionSurplus vf vd g := le_max_left _ _

/-- A purchase option never yields less than an export ban. -/
theorem option_ge_ban (vf vd g : ℝ) : vd + g ≤ optionSurplus vf vd g := le_max_right _ _

/-- **A ban whose public value is below the owner's loss is strictly worse than the option.** If `vd + g < vf`
(what the polity gains from keeping the work is less than what the owner loses by being barred from selling
abroad), the option, which lets the work go, yields strictly more. -/
theorem option_gt_ban {vf vd g : ℝ} (h : vd + g < vf) : vd + g < optionSurplus vf vd g :=
  lt_of_lt_of_le h (le_max_left _ _)

/-- The option keeps the work at home exactly when its value at home with public access covers the price abroad. -/
theorem option_retains_iff {vf vd g : ℝ} : optionSurplus vf vd g = vd + g ↔ vf ≤ vd + g := max_eq_right_iff

/-- **An export ban without public access is not justified (every chooser; no transfers premise; Merryman 1986).**
A ban `lB` that keeps a work in a private home leaves the owner `o` worse off in every state than free export `lE`
(it can sell only at home, `vd < vf`), and, since nobody else sees the work, nobody else better off. Free export is
better for the owner and worse for none, so the ban is not justified: it only moves value from the owner to nobody.
Proved by the core's one-being Pareto lemma `Contract.paretoBetter_of_one`. -/
theorem banNoAccess_not_justified [Nonempty C.State] {lB lE : C.Law} (hE : lE ∈ C.feasible) {o : W.Being}
    (hown : ∀ s, C.welfare lB s o < C.welfare lE s o)
    (hothers : ∀ s b, b ≠ o → C.welfare lB s b ≤ C.welfare lE s b) : ¬ C.Justified lB := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact not_justified_of_superior hE
    (superior_of_paretoBetter (paretoBetter_of_one hothers (fun s => (hown s).le) ⟨s₀, hown s₀⟩))

/-- **A ban whose public value is below the owner's loss is not justified, given transfers (every chooser).** The
owner and the polity's members `G` share a total `κ s` plus the arrangement's surplus: `vd + g` under the ban `lB`,
`optionSurplus vf vd g` under the purchase option `lO`. With transfers among them (the polity pays the price from
general revenue) and nobody outside `G` worse off, a ban with `vd + g < vf` is not justified. -/
theorem costlyBan_not_justified [Nonempty C.State] {G : Finset W.Being} (hT : Transfers C G) {lB lO : C.Law}
    (hO : lO ∈ C.feasible) {κ : C.State → ℝ} {vf vd g : ℝ}
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lO s b)
    (hB : ∀ s, total C G lB s = κ s + (vd + g)) (hOt : ∀ s, total C G lO s = κ s + optionSurplus vf vd g)
    (hlt : vd + g < vf) : ¬ C.Justified lB :=
  Contract.costlier_not_justified hT hO hout (x := -(vd + g)) (y := -optionSurplus vf vd g)
    (fun s => by rw [hB s]; ring) (fun s => by rw [hOt s]; ring) (by have := option_gt_ban hlt; linarith)

/-- **Spreading a loss over four is preferred by every chooser.** A loss `4 d` borne by one of four beings, the
other three untouched, is weakly worse for every chooser than a loss `d` borne by each: `φ (g - 4 d) + 3 φ g ≤
4 φ (g - d)` (concavity). An uncompensated ban puts the cost of keeping a national treasure on its owner; the
compensated ban (the purchase option paid from general revenue) spreads it. The case `n = 4` of the core's
`Contract.spread_n`. -/
theorem spread_four {φ : ℝ → ℝ} (hφ : Chooser φ) (g d : ℝ) :
    φ (g - 4 * d) + 3 * φ g ≤ 4 * φ (g - d) := by
  have h := Contract.spread_n hφ (n := 4) (by norm_num) g d
  norm_num at h
  linarith

end Export

/-! ## 3. Moral rights in works of art (004.93(c)) -/

section MoralRights

variable {W : World} {C : Contract W}

/-- **A non-waivable integrity right is not justified where a waiver harms no third party (every chooser).** Under
`lN` the artist `a` cannot waive its right to object to an alteration; under `lW` it may, for a price. Where the owner
`o` gains more from the alteration than the artist loses, they agree a price between the two: the artist is no worse
off, the owner better off, and if no third party is harmed (`hthird`: the altered work is not presented as the
artist's unaltered work, so no viewer or buyer is deceived), `lN` is not justified. Proved by the core's Pareto lemma
for named beings `Contract.paretoBetter_of_pair`. -/
theorem nonWaivable_not_justified [Nonempty C.State] {lN lW : C.Law} (hW : lW ∈ C.feasible) {a o : W.Being}
    (ha : ∀ s, C.welfare lN s a ≤ C.welfare lW s a) (ho : ∀ s, C.welfare lN s o < C.welfare lW s o)
    (hthird : ∀ s b, b ≠ a → b ≠ o → C.welfare lN s b ≤ C.welfare lW s b) : ¬ C.Justified lN := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact not_justified_of_superior hW (superior_of_paretoBetter
    (paretoBetter_of_pair ha (fun s => (ho s).le) hthird ⟨s₀, Or.inr (ho s₀)⟩))

/-- The surplus when an owner may destroy a work freely: it destroys whenever destroying gains it something
(`0 < d`), whatever the work is worth to the artist or the public (`v`). -/
noncomputable def destroyFree (v d : ℝ) : ℝ := if 0 < d then d else v

/-- The surplus under an offer rule: before destroying, the owner must offer the work to the artist (or a public
collection) for removal at the taker's cost; the work survives exactly when it is worth more to the taker than the
owner gains from destroying it. -/
noncomputable def destroyOffer (v d : ℝ) : ℝ := max v d

/-- **The offer rule never yields less than free destruction.** -/
theorem offer_ge_free (v d : ℝ) : destroyFree v d ≤ destroyOffer v d := by
  unfold destroyFree destroyOffer
  split_ifs
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- **The offer rule never yields less than a ban on destruction** (a ban yields `v`). -/
theorem offer_ge_ban (v d : ℝ) : v ≤ destroyOffer v d := le_max_left _ _

/-- **Free destruction loses where the work is worth more than the owner's gain.** -/
theorem free_loses {v d : ℝ} (h0 : 0 < d) (hdv : d < v) : destroyFree v d < destroyOffer v d := by
  unfold destroyFree destroyOffer
  rw [max_eq_left hdv.le]
  split_ifs
  exact hdv

/-- **A ban on destruction loses where the owner's gain exceeds the work's worth to anyone else.** -/
theorem ban_loses {v d : ℝ} (h : v < d) : v < destroyOffer v d :=
  lt_of_lt_of_le h (le_max_right _ _)

end MoralRights

/-! ## 4. Resale royalties: droit de suite (004.93(d)) -/

section Royalty

/-- The price at the first sale under a royalty share `ρ` of the resale price: a buyer pays the work's use value `v`
plus the discounted (`δ`) expected resale price `R` net of the royalty. -/
def firstPrice (v δ ρ R : ℝ) : ℝ := v + δ * (1 - ρ) * R

/-- **A resale royalty is a deferred price (Solow 1998).** The first price falls by exactly the expected discounted
royalty: what the artist gets at the first sale plus the expected royalty equals the first price without a royalty.
In expectation the royalty gives artists nothing. -/
theorem royalty_deferred_price (v δ ρ R : ℝ) :
    firstPrice v δ ρ R + δ * ρ * R = firstPrice v δ 0 R := by
  unfold firstPrice; ring

/-- **With collection costs the artist ends strictly worse off in expectation.** If collecting the royalty costs `c`
per resale (paid out of the royalty: collecting societies, dealers' records), the artist's expected total falls by
`δ c` below the price without a royalty. -/
theorem royalty_costly {v δ ρ R c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    firstPrice v δ ρ R + δ * (ρ * R - c) < firstPrice v δ 0 R := by
  unfold firstPrice; nlinarith [mul_pos hδ hc]

/-- **The royalty turns a sure price into a lottery, which every chooser weakly dislikes.** Measured from the sure
price without a royalty (normalized to `0`), an artist whose royalty income in two equally likely states departs by
`x ≤ 0` and `y`, with mean at most `0` (`x + y ≤ 0`: by `royalty_deferred_price` the mean is `0` without costs, and
below `0` with them), is weakly worse off for every chooser: `φ x + φ y ≤ φ 0 + φ 0` (`Contract.spread_le`). -/
theorem royalty_lottery_le {φ : ℝ → ℝ} (hφ : Chooser φ) {x y : ℝ} (hx : x ≤ 0) (hxy : x + y ≤ 0) :
    φ x + φ y ≤ φ 0 + φ 0 :=
  spread_le hφ hx hx (by linarith)

end Royalty

/-! ## 5. Models: each premise consistent and needed

Every model is `Worlds.Space4.spaceC` (Lex.Space): four individuals, 0 and 1 of the present generation on Earth, 2 of
the next generation on Earth, 3 of the next generation in a colony; four equally likely states with one bad actor in
each, so G1–G3 hold (`Worlds.Space4.spaceC_badMinority`); every axiom of `Lex.Axioms` holds for any welfare table. -/

namespace Models

open Worlds.Space4

/-! ### Export bans: the compensated ban beats the uncompensated one -/

/-- **The retention model.** The treasure's owner is being `s` in state `s` (behind the veil, anyone may own it).
Keeping the work at home with public access is worth `1` to each being. `false`: an uncompensated ban; the owner loses
`4` (what a buyer abroad would pay above the home price), so it ends at `-3`, everyone else at `1`. `true`: the
compensated ban; the polity pays the owner `4` from a charge of `1` on each, so everyone ends at `0`. -/
noncomputable def wRet (l : Bool) (s : Fin 4) (b : B4) : ℝ := if l then 0 else if b = s then -3 else 1

/-- The sum over states and beings in the retention model, for any valuation. -/
theorem wRet_total (φ : ℝ → ℝ) (l : Bool) :
    ∑ s : Fin 4, ∑ b : B4, φ (wRet l s b) = if l then 16 * φ 0 else 4 * φ (-3) + 12 * φ 1 := by
  cases l <;> simp [wRet, Fin.sum_univ_four] <;> ring

/-- **The compensated ban is superior to the uncompensated one (every chooser weakly, the cautious strictly), and the
uncompensated ban is not justified**, in a model where every axiom and G3 hold. Both have the same total; the
compensated ban spreads the cost (`spread_four`). The premise (retention worth its cost, the public good of access) is
consistent: retention is kept, only its financing changes. -/
theorem compensated_superior :
    (spaceC Bool Set.univ wRet fun _ _ => 2).Superior true false ∧
      ¬ (spaceC Bool Set.univ wRet fun _ _ => 2).Justified false ∧
      BadMinority (spaceC Bool Set.univ wRet fun _ _ => 2) := by
  have hsup : (spaceC Bool Set.univ wRet fun _ _ => 2).Superior true false := by
    refine ⟨fun φ hφ => Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩, fun x => min x 0, chooser_min 0,
      Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩
    · rw [spaceC_value hT, spaceC_value hT, wRet_total, wRet_total]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have := spread_four hφ 1 1
      norm_num at this
      linarith
    · rw [spaceC_value hT, spaceC_value hT]
      simp [wRet, Fin.sum_univ_four]
      norm_num
  exact ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, spaceC_badMinority⟩

/-- **The ban model.** Being 0 owns a work worth more abroad. `false`: an export ban, the work kept in its home
without public access (owner `-1`, everyone else `0`); `true`: free export (everyone `0`). -/
noncomputable def wBan (l : Bool) (_ : Fin 4) (b : B4) : ℝ := if l then 0 else if b = 0 then -1 else 0

/-- **The premise "no public access" is consistent with the axioms and G3, and the ban is not justified there**
(`banNoAccess_not_justified`). -/
theorem banNoAccess_consistent :
    ¬ (spaceC Bool Set.univ wBan fun _ _ => 2).Justified false ∧
      BadMinority (spaceC Bool Set.univ wBan fun _ _ => 2) := by
  refine ⟨banNoAccess_not_justified (W := sw) (C := spaceC Bool Set.univ wBan fun _ _ => 2) (lE := true)
    (Set.mem_univ _) (o := (0 : B4)) (fun s => ?_) (fun s b hb => ?_), spaceC_badMinority⟩
  · show wBan false s 0 < wBan true s 0
    norm_num [wBan]
  · show wBan false s b ≤ wBan true s b
    simp [wBan, hb]

/-- **The access model.** As `wBan`, but the work kept at home is shown to the public, worth `1` to each of the three
other beings: `false` gives the owner `-1` and the others `1`. -/
noncomputable def wBan2 (l : Bool) (_ : Fin 4) (b : B4) : ℝ := if l then 0 else if b = 0 then -1 else 1

/-- **The premise is needed.** Where the work kept at home is publicly accessible and its public value exceeds the
owner's loss, the (uncompensated) ban is justified against free export: the utilitarian chooser strictly prefers it.
It is still beaten by the compensated ban (`compensated_superior`) where that is feasible. -/
theorem banAccess_needed : (spaceC Bool Set.univ wBan2 fun _ _ => 2).Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact superior_irrefl _
  · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    rw [spaceC_value hT, spaceC_value hT]
    simp [wBan2, Fin.sum_univ_four]

/-! ### Moral rights: the waiver -/

/-- **The waiver model.** Being 0 is the artist, 1 the owner. `false`: a non-waivable integrity right (no
alteration; everyone `0`). `true`: the right may be waived; the owner gains `3` from the alteration, the artist loses
`1`, the price is `2`, so each ends at `1`; nobody else is affected (the alteration is labelled). -/
noncomputable def wMR (l : Bool) (_ : Fin 4) (b : B4) : ℝ := if l then (if b = 0 ∨ b = 1 then 1 else 0) else 0

/-- **The premise "no harm to third parties" is consistent with the axioms and G3, and the non-waivable right is not
justified there** (`nonWaivable_not_justified`). -/
theorem moralRights_consistent :
    ¬ (spaceC Bool Set.univ wMR fun _ _ => 2).Justified false ∧
      BadMinority (spaceC Bool Set.univ wMR fun _ _ => 2) := by
  refine ⟨nonWaivable_not_justified (W := sw) (C := spaceC Bool Set.univ wMR fun _ _ => 2) (lW := true)
    (Set.mem_univ _) (a := (0 : B4)) (o := (1 : B4)) (fun s => ?_) (fun s => ?_) (fun s b hba hbo => ?_),
    spaceC_badMinority⟩
  · show wMR false s 0 ≤ wMR true s 0
    norm_num [wMR]
  · show wMR false s 1 < wMR true s 1
    norm_num [wMR]
  · show wMR false s b ≤ wMR true s b
    simp [wMR, hba, hbo]

/-- **The deception model.** As `wMR`, but the altered work is still presented as the artist's, and the two other
beings (viewers, later buyers) are deceived, losing `2` each. -/
noncomputable def wMR2 (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if l then (if b = 0 ∨ b = 1 then 1 else -2) else 0

/-- **The premise is needed.** Where a waiver lets an altered work be presented as the artist's and viewers are
deceived, the non-waivable rule is justified: the utilitarian chooser strictly prefers it. The non-waivable core of a
moral right is therefore the duty not to deceive (attribution; labelling an alteration), as in Lex.IPII. -/
theorem moralRights_needed : (spaceC Bool Set.univ wMR2 fun _ _ => 2).Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact superior_irrefl _
  · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    rw [spaceC_value hT, spaceC_value hT]
    simp [wMR2, Fin.sum_univ_four]
    norm_num

/-! ### Resale royalties -/

/-- **The royalty model, buyer diversified.** Being 0 is the artist, 1 the buyer. `false`: no royalty; the artist has
its sure first price (normalized to `0`); the buyer, who holds many works, bears no risk on this one (`0`). `true`: a
mandatory royalty; the first price falls by the expected royalty, and the artist gets `-1` in the states where the
work resells low (0, 1) and `1` where it resells high (2, 3). -/
noncomputable def wRoy (l : Bool) (s : Fin 4) (b : B4) : ℝ :=
  if l then (if b = 0 then (if s.val < 2 then -1 else 1) else 0) else 0

/-- The sum over states and beings in the royalty model, for any valuation. -/
theorem wRoy_total (φ : ℝ → ℝ) (l : Bool) :
    ∑ s : Fin 4, ∑ b : B4, φ (wRoy l s b) =
      if l then 2 * φ (-1) + 2 * φ 1 + 12 * φ 0 else 16 * φ 0 := by
  cases l <;> simp [wRoy, Fin.sum_univ_four] <;> ring

/-- **With a diversified buyer, no royalty is superior to a mandatory royalty (every chooser weakly, the cautious
strictly), and the mandatory royalty is not justified**, in a model where every axiom and G3 hold
(`royalty_lottery_le`). -/
theorem royalty_consistent :
    (spaceC Bool Set.univ wRoy fun _ _ => 2).Superior false true ∧
      ¬ (spaceC Bool Set.univ wRoy fun _ _ => 2).Justified true ∧
      BadMinority (spaceC Bool Set.univ wRoy fun _ _ => 2) := by
  have hsup : (spaceC Bool Set.univ wRoy fun _ _ => 2).Superior false true := by
    refine ⟨fun φ hφ => Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩, fun x => min x 0, chooser_min 0,
      Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩
    · rw [spaceC_value hT, spaceC_value hT, wRoy_total, wRoy_total]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have := royalty_lottery_le hφ (x := -1) (y := 1) (by norm_num) (by norm_num)
      linarith
    · rw [spaceC_value hT, spaceC_value hT]
      simp [wRoy, Fin.sum_univ_four]
  exact ⟨hsup, fun hj => hj.2 false (Set.mem_univ _) hsup, spaceC_badMinority⟩

/-- **The royalty model, buyer undiversified.** `false`: no royalty; the artist has `0`, the buyer bears the whole
resale risk, `-2` or `2`. `true`: a royalty of half the deviation; artist and buyer each get `-1` or `1`. -/
noncomputable def wRoy2 (l : Bool) (s : Fin 4) (b : B4) : ℝ :=
  if b = 0 then (if l then (if s.val < 2 then -1 else 1) else 0)
  else if b = 1 then (if l then (if s.val < 2 then -1 else 1) else (if s.val < 2 then -2 else 2)) else 0

/-- **The diversification premise is needed.** Where the buyer bears the resale risk undiversified, the royalty
shares the risk between artist and buyer, and the mandatory royalty is justified: the cautious chooser
`min (·, -1)` strictly prefers it. -/
theorem royalty_needed : (spaceC Bool Set.univ wRoy2 fun _ _ => 2).Justified true := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · refine not_superior_of_lt (chooser_min (-1)) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    rw [spaceC_value hT, spaceC_value hT]
    simp [wRoy2, Fin.sum_univ_four]
    norm_num
  · exact superior_irrefl _

end Models

end Lex.CulturalProperty
