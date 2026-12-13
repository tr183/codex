/-
Lex.IPII: intellectual property, second part. Articles 004.59, 004.60, 004.61, 004.62, 006.57, 008.23.

Imports `Lex.IP` (the least sufficient term V65, prizes V71, later generations V69, harmless uses V72), `Lex.Speech` (privacy:
`Exposure`, `privacy_superior`, `privacy_boundary`), `Lex.Antitrust` (essential facilities, `access_least_cost`,
`access_price_keeps_investment`), `Lex.International` (polities have no standing of their own), `Lex.Property` and
`Lex.CriminalGeneral` (the three-person model builder `mk3`, G3).

Moved to the core (deprecated aliases here): `rejected_of_surplus` (now `Contract.Transfers.not_justified_of_total`), the lot panel
`panelErr`, `panelErr_eq`, `lot_panel_lt` (now `Majority.*`; `lot_panel_of_badMinority` stays, proved by
`Majority.lot_panel_of_badMinority`), the statutory licence `licensed`, `licensed_full` (now `IP.licensed`,
`IP.licensed_full`), and the transfer model `Models.kdH`, `hnaH`, `TLaw`, `tw`, `mkT`, `mkT_transfers` (now
`Worlds.Trans3.*`); the three-person builder is `Worlds.mk3` (with `Worlds.pers`).

Premises: the veil (`Contract.Justified`, the one normative axiom); G and G3 in every model (three persons, one bad per
state: `Worlds.mk3_badMinority`); I (creators create when the return covers the cost: `IP.Work.Made`); the
one veil over birthplace (`International.justified_iff_of_welfare`); and, for the verdicts stated "given transfers",
the core's one transfers premise (`Contract.Transfers`: the redistribution of starting endowments). "Every chooser"
means every increasing concave valuation (Rawls and Harsanyi at once). "Clean" means a model without the veil. No rule
is added above the veil: the paternalism rules, the rule against torture and the rule against killing an innocent to
save others are the only rules above it, and none is used here.

**What is derived.**

§1 (004.59(a)) **Length and breadth** (Gilbert and Shapiro 1990; Klemperer 1990). A design gives breadth `b` a flow
profit `prof b` and a flow deadweight loss `dwl b`; with the protection fraction `x` (IP's term) the reward is
`prof b · x` and the cost `dwl b · x`. `Design.cost_eq`: for a given reward `R` the cost is `R · ratio b`, the ratio
`dwl/prof`; `Design.cheaper_iff`: of two designs with the same reward the one with the lower ratio costs less. Two
markets: `gs_ratio_lt` (buyers priced out leave the market, linear demand: the ratio `b/(2(1 - b))` rises with breadth,
so the narrower, longer right is cheaper, `gs_narrow_long`) and `k_ratio_lt` (buyers who differ in the cost of switching
to another variety substitute, the price capped by a common reservation value: the ratio `v/(2(b - v))` falls with
breadth, so the broader, shorter right is cheaper, `k_broad_short`). From the veil (every chooser, given transfers):
`design_not_justified`.

§2 (004.59(b)) **Cumulative innovation** (Scotchmer 1991; Green and Scotchmer 1995). A first innovation (value `v₁`,
cost `c₁`) enables a follow-on (`v₂`, `c₂`). `split_exists_iff`: some division of the joint value induces both exactly
when `c₁ + c₂ ≤ v₁ + v₂`. `narrow_loses_both` (a right too narrow to reach the follow-on leaves the first innovator only
`v₁`), `holdup_loses_followon` (a right that reaches it, licensed only after the follow-on's cost is sunk, leaves it
the share `β v₂`), `royalty_band_iff` (a licence at a royalty `ρ` agreed or set before the follow-on invests induces
both exactly when `c₁ - v₁ ≤ ρ ≤ v₂ - c₂`, a band that is non-empty exactly when the pair is worth its cost). From the
veil (every chooser, given transfers): `lost_pair_not_justified`.

§3 (004.59(c)) **Hold-up, stacking, FRAND, compulsory licences** (Lemley and Shapiro 2007; Shapiro 2001; Cournot's
complements). `holdup_excess`, `holdup_deters`: the threat of an injunction after a product is designed in lets the
holder take the share `β` of the redesign cost on top of the patent's value, and deters products FRAND would allow.
`best_response`, `stack_equilibrium`, `stack_output`: `n` holders of complementary patents each set a royalty; the
equilibrium royalty is `1/(n + 1)` each, output `1/(n + 1)`. `pool_holder_gain`, `pool_user_gain`: one royalty `1/2`
(a pool, or a FRAND cap at the joint royalty) shared equally gives every holder at least as much (`1/(4n) ≥
1/(n + 1)²`, strictly for `n ≥ 2`) and the users more: stacking is Pareto-worse. From the veil: `Stacking.not_justified`
(every chooser, no transfers needed); `frand_not_justified` (every chooser, given transfers). Compulsory licences:
`blocking_licence_iff`, `licence_keeps_investment` (`Antitrust.access_least_cost`, `access_price_keeps_investment`).

§4 (004.60) **Trademarks** (Landes and Posner 1987; Klein and Leffler 1981). `KeepsQuality`,
`quality_kept_iff`, `confusion_erodes`, `no_mark_no_quality`: a seller keeps quality when the premium its buyers pay
for identifying it outweighs the one-time gain from cutting quality; confusion diverts the premium, and with no
identification no positive gain can be resisted. `mark_no_term`: a mark excludes no one from making the product (no
deadweight loss), so a term limit gains nothing. `Confusion.not_justified` (every chooser): a law that lets sellers use
confusing marks is rejected. `dilution_not_justified` (every chooser; `IP.HarmlessUse`): forbidding a use that confuses
no one is rejected: protection reaches confusion only. Passing off is a case of `Confusion` (fraud, Civil V40).

§5 (004.61) **Trade secrets** (Friedman, Landes and Posner 1991). `Misappropriation.not_justified` (every chooser):
protection against theft and breach of confidence saves self-protection and harms no one whose gain counts.
`secretFrac` (`r/(r + λ)`: the protection fraction of a secret discovered at the hazard `λ`), `secretFrac_lt_one`,
`secretFrac_ban`: free reverse engineering and independent discovery keep a secret's protection below perpetual;
banning them makes it perpetual. `re_free_better`, `re_ban_rejected` (`IP.Work.perpetual_rejected`): where the secret
is still made, free discovery beats the ban. `choice_made_iff`: the inventor's choice between secrecy and a patent
makes every work either would make.

§6 (004.62) **AI training; likeness and persona.** (a) `training_keeps_incentive`, `training_creator_same`, `training_users_gain`: training that
takes no sale leaves the incentive intact (`IP.Work.exception_*`); `training_ban_not_justified` (every chooser):
forbidding it, an opt-out included, is rejected; `substitutive_training_iff` (`IP.Work.exception_better_iff`): where
outputs take sales, free training pays exactly when `d δ < g π`. `IP.licensed`, `IP.licensed_full`, `licence_beats_ban`,
`licence_beats_free`, `licence_beats_reset`: a statutory licence paying the creator the sales taken keeps the
incentive and beats both the ban and the free exception (with the term reset or not): the least restrictive measure.
(b) `persona_control`, `persona_boundary` (`Speech.not_justified_exposure`, `Speech.privacy_boundary`; every chooser):
a being's likeness, voice and persona are its personal information; a simulation of it held beyond its consent is
exposure, allowed only under Civil V106. (c) `copy_no_exemption`: being a copy of the same lineage gives a holder no
exemption.

§7 (006.57) **Basic research.** `basic_underfunded`: with an appropriable share `α < 1` of an uncertain return, private
funding stops short of the projects worth their cost. `funding_not_justified` (every chooser, given transfers): leaving
them unfunded is rejected where the return exceeds the cost with the excess burden. `Majority.panelErr_eq`,
`Majority.lot_panel_lt`, `lot_beats_appointed`, `lot_panel_of_badMinority` (G3): a panel of three drawn by lot is captured less often than a
single funder or a panel named by one appointer. `results_free` (`IP.Work.anyway_no_right`): results of funded research
carry no exclusive right. `prize_for_goal_iff` (`IP.Work.prize_better_iff`): prizes for defined goals.

§8 (008.23) **IP across polities** (Grossman and Lai 2004). Polities with market shares `s` choose terms; the world's
effective term is `X = Σ s x`; benefit `a X - X²/2`; each polity bears the cost `c s x` of its own term. `world_gap`,
`world_term_unique`: the world optimum is `X* = a - c`. `deviation_gain`, `nash_term`: each polity's own best term
sets `X = a - c/s`. `free_riding`: below `X*` for every polity with `s < 1`, the more so the smaller. `symmetric_welfare`,
`harmonize_pareto`: with equal polities, the harmonized optimum raises every polity's welfare (no transfers needed).
`term_not_justified` (every chooser, given transfers): every term other than `X*`, longer or shorter, is rejected:
harmonized minimum AND maximum terms. `origin_rule_beaten`: a term by the creator's polity is beaten by protection by
need (national treatment). `medicine_licence_not_justified`, `medicine_licence_iff`: a compulsory licence for a market
the price excludes and from which no sales leak is required; with leakage, V72's test.

**Premises introduced**, each shown consistent (with G3) and, where feasible, needed (§9): `Stacking`
(`Models.stacking_model`; needed: `Models.stacking_needs_two`), `Confusion` (`Models.confusion_model`; needed:
`Models.confusion_needs_saving`), `Misappropriation` (`Models.secret_model`; needed: `Models.secret_needs_saving`), the
transfers premise with surplus totals (`Models.harmonize_model`; needed: `Models.harmonize_needs_transfers`).
`IP.HarmlessUse` and `Speech.Exposure` are IP's and Speech's, consistent there (`Models.harmless_consistent` from
`IP.Models.m5_harmless`; `Models.persona_consistent` from `Speech.Models.privacy_consistent`).

**Choices made**: (1) training on lawfully accessed
works that takes no sale is free, with no opt-out; where outputs substitute, a statutory licence, not a ban; (2) moral
rights are not absolute: attribution and integrity protected as personal information and against deception
(Confusion), not as a veto on use; (3) the breadth of a right is set by the market's substitution (GS against
Klemperer), a matter for the office on evidence; (4) a world term at the least sufficient level over the world market,
harmonized as minimum and maximum; (5) research panels drawn by lot from qualified researchers.

**Not derivable, and the rank suggested (all below the veil).**
1. Without transfers the surplus verdicts (§§1, 2, 7, 8) are the utilitarian's only (`Models.harmonize_needs_transfers`).
   DEFAULT: as derived, with transfers to the losers.
2. Which market a breadth case is in (the ratio's slope) is measured, not derived.
3. Whether a use takes sales (`δ`) and frees deadweight loss (`g`) is measured case by case (V72).
4. "Training without a licence is theft" and "moral rights are absolute" are NOT derived: each would be a rule above
   the veil and is not adopted.
-/
import Lex.IP
import Lex.Speech
import Lex.Antitrust
import Lex.International
import Lex.Property
import Lex.CriminalGeneral
import Lex.Majority

open Finset Filter

namespace Lex.IPII

/-! ## 1. (004.59(a)) Length and breadth (Gilbert and Shapiro 1990; Klemperer 1990) -/

section Breadth

/-- **A design of rights by breadth.** A right of breadth `b` earns its holder the flow profit `prof b` and causes the
flow deadweight loss `dwl b`. With IP's protection fraction `x` (the term), the reward is `prof b · x` and the welfare
cost `dwl b · x`. -/
structure Design where
  /-- The flow profit of a right of breadth `b`. -/
  prof : ℝ → ℝ
  /-- The flow deadweight loss of a right of breadth `b`. -/
  dwl : ℝ → ℝ

namespace Design

variable (D : Design)

/-- The welfare cost per unit of reward of breadth `b`: `dwl b / prof b`. -/
noncomputable def ratio (b : ℝ) : ℝ := D.dwl b / D.prof b

/-- **For a given reward the cost is the reward times the ratio** (clean): breadth `b` with the term `x` that gives
the reward `R` costs `R · ratio b`. -/
theorem cost_eq {b x R : ℝ} (hp : D.prof b ≠ 0) (hR : D.prof b * x = R) : D.dwl b * x = R * D.ratio b := by
  rw [ratio, ← hR]
  field_simp

/-- **Narrower and longer, or broader and shorter** (Gilbert and Shapiro 1990; Klemperer 1990; clean). Of two designs
that give the same positive reward, the one whose breadth has the lower cost per unit of reward costs less, and only
it. -/
theorem cheaper_iff {b₁ b₂ x₁ x₂ R : ℝ} (h1 : D.prof b₁ ≠ 0) (h2 : D.prof b₂ ≠ 0) (hR : 0 < R)
    (e1 : D.prof b₁ * x₁ = R) (e2 : D.prof b₂ * x₂ = R) :
    D.dwl b₁ * x₁ < D.dwl b₂ * x₂ ↔ D.ratio b₁ < D.ratio b₂ := by
  rw [D.cost_eq h1 e1, D.cost_eq h2 e2]
  constructor
  · intro h
    by_contra hc
    nlinarith [not_lt.1 hc]
  · intro h
    nlinarith

end Design

/-- **The Gilbert–Shapiro market**: linear demand `1 - p`, no marginal cost; the breadth `b ≤ 1/2` is the highest price
the holder can charge before buyers turn to non-infringing products. Buyers priced out leave the market (substitution
between varieties is low): the profit is `b (1 - b)`, the deadweight loss the triangle `b²/2`. -/
noncomputable def gs : Design := ⟨fun b => b * (1 - b), fun b => b ^ 2 / 2⟩

/-- The Gilbert–Shapiro ratio is `b / (2 (1 - b))`. -/
theorem gs_ratio {b : ℝ} (h0 : 0 < b) (h1 : b < 1) : gs.ratio b = b / (2 * (1 - b)) := by
  unfold Design.ratio gs
  have : (1 : ℝ) - b ≠ 0 := by linarith
  field_simp

/-- **The Gilbert–Shapiro ratio rises with breadth** (clean). -/
theorem gs_ratio_lt {b₁ b₂ : ℝ} (h0 : 0 < b₁) (h12 : b₁ < b₂) (h1 : b₂ < 1) : gs.ratio b₁ < gs.ratio b₂ := by
  rw [gs_ratio h0 (by linarith), gs_ratio (by linarith) h1, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Where substitution between varieties is low, the narrower, longer right is cheaper** (Gilbert and Shapiro
1990; clean): for the same reward, the narrower breadth with its longer term causes the smaller deadweight loss. -/
theorem gs_narrow_long {b₁ b₂ x₁ x₂ R : ℝ} (h0 : 0 < b₁) (h12 : b₁ < b₂) (h1 : b₂ < 1) (hR : 0 < R)
    (e1 : gs.prof b₁ * x₁ = R) (e2 : gs.prof b₂ * x₂ = R) : gs.dwl b₁ * x₁ < gs.dwl b₂ * x₂ :=
  (gs.cheaper_iff (by simp only [gs]; nlinarith) (by simp only [gs]; nlinarith) hR e1 e2).2
    (gs_ratio_lt h0 h12 h1)

/-- **The Klemperer market** (substitution between varieties high): buyers value the protected variety at `v`; a right
of breadth `b` puts the nearest non-infringing variety at distance `b`; a buyer whose cost of switching per unit of
distance is `t` (spread evenly over `[0, 1]`) switches when `t b` is below the price. Where the reservation value
binds (`b ≥ 2v`), the price is `v`; the buyers with `t < v/b` switch, each wasting `t b`. The profit is `v (1 - v/b)`,
the deadweight loss (the switching costs) `v²/(2b)`. -/
noncomputable def kl (v : ℝ) : Design := ⟨fun b => v * (1 - v / b), fun b => v ^ 2 / (2 * b)⟩

/-- The Klemperer ratio is `v / (2 (b - v))`. -/
theorem kl_ratio {v b : ℝ} (hv : 0 < v) (hb : v < b) : (kl v).ratio b = v / (2 * (b - v)) := by
  unfold Design.ratio kl
  have h1 : b ≠ 0 := by linarith
  have h2 : b - v ≠ 0 := by linarith
  have h3 : v * (1 - v / b) = v * (b - v) / b := by field_simp
  simp only
  rw [h3]
  field_simp

/-- **The Klemperer ratio falls with breadth** (clean). -/
theorem kl_ratio_lt {v b₁ b₂ : ℝ} (hv : 0 < v) (h1 : v < b₁) (h12 : b₁ < b₂) : (kl v).ratio b₂ < (kl v).ratio b₁ := by
  rw [kl_ratio hv (by linarith), kl_ratio hv h1, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Where substitution between varieties is high, the broader, shorter right is cheaper** (Klemperer 1990; clean):
for the same reward, the broader breadth with its shorter term causes the smaller deadweight loss. -/
theorem kl_broad_short {v b₁ b₂ x₁ x₂ R : ℝ} (hv : 0 < v) (h1 : v < b₁) (h12 : b₁ < b₂) (hR : 0 < R)
    (e1 : (kl v).prof b₁ * x₁ = R) (e2 : (kl v).prof b₂ * x₂ = R) : (kl v).dwl b₂ * x₂ < (kl v).dwl b₁ * x₁ := by
  have p : ∀ b, v < b → (kl v).prof b ≠ 0 := fun b hb => by
    simp only [kl]
    have : v / b < 1 := (div_lt_one (by linarith)).2 hb
    nlinarith
  exact ((kl v).cheaper_iff (p b₂ (by linarith)) (p b₁ h1) hR e2 e1).2 (kl_ratio_lt hv h1 h12)

variable {W : World} {C : Contract W}

/-- **(004.59(a)) The costlier design is rejected (every chooser, given transfers).** Where the beings of `G` get
`κ s` less the welfare cost of the design, two designs give the same reward (so the same works are made), and the
first has the higher cost per unit of reward, the law with the first design is not justified. -/
theorem design_not_justified [Nonempty C.State] (D : Design) {G : Finset W.Being} {l₁ l₂ : C.Law} {κ : C.State → ℝ}
    {b₁ b₂ x₁ x₂ R : ℝ} (hT : Contract.Transfers C G) (hl₂ : l₂ ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l₁ s b ≤ C.welfare l₂ s b)
    (h₁ : ∀ s, Contract.total C G l₁ s = κ s + -(D.dwl b₁ * x₁))
    (h₂ : ∀ s, Contract.total C G l₂ s = κ s + -(D.dwl b₂ * x₂))
    (hp1 : D.prof b₁ ≠ 0) (hp2 : D.prof b₂ ≠ 0) (hR : 0 < R) (e1 : D.prof b₁ * x₁ = R) (e2 : D.prof b₂ * x₂ = R)
    (hr : D.ratio b₂ < D.ratio b₁) : ¬ C.Justified l₁ :=
  Contract.Transfers.not_justified_of_total hT hl₂ hout h₁ h₂ (by linarith [(D.cheaper_iff hp2 hp1 hR e2 e1).2 hr])

end Breadth


/-! ## 2. (004.59(b)) Cumulative innovation (Scotchmer 1991; Green and Scotchmer 1995) -/

section Cumulative

/-- Both innovations of a pair are made when each innovator's reward covers its cost: the first innovator (cost `c₁`)
receives `r₁`, the follow-on innovator (cost `c₂`), who needs the first innovation, receives `r₂`. -/
def BothMade (c₁ c₂ r₁ r₂ : ℝ) : Prop := c₁ ≤ r₁ ∧ c₂ ≤ r₂

/-- **Some division of the joint value induces both exactly when the pair is worth its cost** (clean): the rewards
can add up to at most the pair's value `v₁ + v₂`. -/
theorem split_exists_iff {v₁ v₂ c₁ c₂ : ℝ} :
    (∃ r₁ r₂, r₁ + r₂ = v₁ + v₂ ∧ BothMade c₁ c₂ r₁ r₂) ↔ c₁ + c₂ ≤ v₁ + v₂ := by
  constructor
  · rintro ⟨r₁, r₂, h, h1, h2⟩
    linarith
  · intro h
    exact ⟨v₁ + v₂ - c₂, c₂, by ring, by linarith, le_rfl⟩

/-- **A right too narrow to reach the follow-on loses both** (clean). The first innovator then earns only its own
innovation's value `v₁`; where `v₁ < c₁` it does not innovate, and the follow-on, which needs it, is never made,
however much the pair is worth (`split_exists_iff`). -/
theorem narrow_loses_both {v₁ c₁ c₂ r₂ : ℝ} (h : v₁ < c₁) : ¬ BothMade c₁ c₂ v₁ r₂ := fun hb => by
  have := hb.1
  linarith

/-- **Hold-up of the follow-on** (clean). A right that reaches the follow-on, licensed only after the follow-on's
cost `c₂` is sunk, leaves the follow-on innovator its bargaining share `β` of the follow-on's value `v₂`: where
`β v₂ < c₂` it is not made, although it may be worth its cost (`c₂ ≤ v₂`). -/
theorem holdup_loses_followon {v₂ c₂ β c₁ r₁ : ℝ} (h : β * v₂ < c₂) : ¬ BothMade c₁ c₂ r₁ (β * v₂) := fun hb => by
  have := hb.2
  linarith

/-- **A licence before the follow-on invests** (clean). With the royalty `ρ` paid by the follow-on innovator to the
first, agreed or set before the follow-on's cost is sunk, both are made exactly when `c₁ - v₁ ≤ ρ ≤ v₂ - c₂`. -/
theorem royalty_band_iff {v₁ v₂ c₁ c₂ ρ : ℝ} :
    BothMade c₁ c₂ (v₁ + ρ) (v₂ - ρ) ↔ c₁ - v₁ ≤ ρ ∧ ρ ≤ v₂ - c₂ := by
  unfold BothMade
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **The band is non-empty exactly when the pair is worth its cost** (clean): breadth must leave the follow-on
innovator a reward that covers its cost (V69's direction), and a royalty in the band does so while still rewarding
the first. -/
theorem royalty_band_nonempty_iff {v₁ v₂ c₁ c₂ : ℝ} :
    (∃ ρ, BothMade c₁ c₂ (v₁ + ρ) (v₂ - ρ)) ↔ c₁ + c₂ ≤ v₁ + v₂ := by
  constructor
  · rintro ⟨ρ, h⟩
    have := royalty_band_iff.1 h
    linarith [this.1, this.2]
  · intro h
    exact ⟨v₂ - c₂, royalty_band_iff.2 ⟨by linarith, le_rfl⟩⟩

variable {W : World} {C : Contract W}

/-- **(004.59(b)) A law that loses a valuable pair is rejected (every chooser, given transfers).** Where the beings
of `G` get `κ s` under a law under which the pair is not made (a right too narrow, or hold-up) and `κ s` plus the
pair's net value under the law with a licence in the band, and the pair is worth more than its cost, the first law
is not justified. -/
theorem lost_pair_not_justified [Nonempty C.State] {G : Finset W.Being} {lL lB : C.Law} {κ : C.State → ℝ}
    {v₁ v₂ c₁ c₂ : ℝ} (hT : Contract.Transfers C G) (hlB : lB ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lL s b ≤ C.welfare lB s b)
    (hL : ∀ s, Contract.total C G lL s = κ s + 0)
    (hB : ∀ s, Contract.total C G lB s = κ s + (v₁ + v₂ - c₁ - c₂)) (hw : c₁ + c₂ < v₁ + v₂) :
    ¬ C.Justified lL :=
  Contract.Transfers.not_justified_of_total hT hlB hout hL hB (by linarith)

end Cumulative

/-! ## 3. (004.59(c)) Hold-up, royalty stacking, FRAND, compulsory licences (Lemley and Shapiro 2007) -/

section Holdup

/-- The royalty a holder can extract under the threat of an injunction once an implementer has designed the patent
in: the patent's value over the next best alternative `θ` (the reasonable royalty) plus the share `β` of the cost
`S` of redesigning. -/
def holdupRoyalty (θ β S : ℝ) : ℝ := θ + β * S

/-- **Hold-up exceeds the reasonable royalty by `β S`** (Lemley and Shapiro 2007; clean). -/
theorem holdup_excess (θ β S : ℝ) : holdupRoyalty θ β S - θ = β * S := by
  unfold holdupRoyalty
  ring

/-- **Hold-up deters products FRAND allows** (clean). An implementer builds a product worth `V` at cost `K` when what
it keeps after the royalty covers `K`. Where `V - θ - βS < K ≤ V - θ`, the product is built under a commitment to
license at the reasonable royalty `θ` (FRAND, enforced by damages, an injunction only against an unwilling licensee),
and not under the threat of an injunction. -/
theorem holdup_deters {V K θ β S : ℝ} (h1 : V - holdupRoyalty θ β S < K) (h2 : K ≤ V - θ) :
    ¬ K ≤ V - holdupRoyalty θ β S ∧ K ≤ V - θ :=
  ⟨not_le.2 h1, h2⟩

/-- A holder's profit from its royalty `r` when the other holders' royalties sum to `R`: the demand for the product
is `1 - P` at the total royalty `P = R + r` (no other cost). -/
def holderProfit (r R : ℝ) : ℝ := r * (1 - R - r)

/-- **Each holder's best response** (clean): `(1 - R)/2`. -/
theorem best_response (r R : ℝ) : holderProfit r R ≤ holderProfit ((1 - R) / 2) R := by
  unfold holderProfit
  nlinarith [sq_nonneg (r - (1 - R) / 2)]

/-- **Royalty stacking: the equilibrium** (Cournot's complements; Shapiro 2001; clean). With `n > 0` holders of
complementary patents each setting its own royalty, the royalty `1/(n + 1)` for each is an equilibrium: given the
others' total `(n - 1)/(n + 1)`, no holder gains by another royalty. -/
theorem stack_equilibrium {n : ℝ} (hn : 0 < n) (r : ℝ) :
    holderProfit r ((n - 1) / (n + 1)) ≤ holderProfit (1 / (n + 1)) ((n - 1) / (n + 1)) := by
  have hn1 : n + 1 ≠ 0 := by linarith
  have e : (1 - (n - 1) / (n + 1)) / 2 = 1 / (n + 1) := by
    field_simp
    ring
  rw [← e]
  exact best_response r _

/-- **Stacking: output and profits** (clean): at the equilibrium the total royalty is `n/(n + 1)`, output `1/(n + 1)`,
each holder's profit `1/(n + 1)²`. -/
theorem stack_output {n : ℝ} (hn : 0 < n) :
    1 - n * (1 / (n + 1)) = 1 / (n + 1) ∧
      holderProfit (1 / (n + 1)) ((n - 1) / (n + 1)) = 1 / (n + 1) ^ 2 := by
  have hn1 : n + 1 ≠ 0 := by linarith
  constructor
  · field_simp
    ring
  · unfold holderProfit
    field_simp
    ring

/-- Each holder's profit under stacking: `1/(n + 1)²`. -/
noncomputable def stackProfit (n : ℝ) : ℝ := 1 / (n + 1) ^ 2

/-- The users' surplus under stacking: output `1/(n + 1)`, surplus `1/(2(n + 1)²)`. -/
noncomputable def stackUsers (n : ℝ) : ℝ := 1 / (2 * (n + 1) ^ 2)

/-- Each holder's share of a pool's profit (one royalty `1/2`, profit `1/4`, shared equally): `1/(4n)`. -/
noncomputable def poolShare (n : ℝ) : ℝ := 1 / (4 * n)

/-- The users' surplus under the pool: output `1/2`, surplus `1/8`. -/
noncomputable def poolUsers : ℝ := 1 / 8

/-- **A pool pays every holder at least as much as stacking** (clean): `1/(n + 1)² ≤ 1/(4n)`, strictly for `n ≥ 2`. -/
theorem pool_holder_gain {n : ℝ} (hn : 1 ≤ n) :
    stackProfit n ≤ poolShare n ∧ (2 ≤ n → stackProfit n < poolShare n) := by
  unfold stackProfit poolShare
  constructor
  · exact one_div_le_one_div_of_le (by linarith) (by nlinarith [sq_nonneg (n - 1)])
  · intro h2
    exact one_div_lt_one_div_of_lt (by linarith) (by nlinarith [sq_nonneg (n - 1)])

/-- **A pool leaves the users better off** (clean): `1/(2(n + 1)²) ≤ 1/8`, strictly for `n > 1`. -/
theorem pool_user_gain {n : ℝ} (hn : 1 ≤ n) :
    stackUsers n ≤ poolUsers ∧ (1 < n → stackUsers n < poolUsers) := by
  unfold stackUsers poolUsers
  constructor
  · exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  · intro h2
    exact one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)

variable {W : World} {C : Contract W}

/-- **Premise `Stacking`.** Under `lS` each of `n` holders of complementary patents sets its own royalty (the
equilibrium of `stack_equilibrium`); under `lP` the patents are licensed together at one royalty (a pool, or FRAND
commitments capped at the joint royalty) and the profit is shared equally per patent. A being holding `hold b ≥ 0`
of the patents gets its profit per patent, and a being's use `use b ≥ 0` scales its share of the users' surplus. -/
structure Stacking (C : Contract W) (lS lP : C.Law) (n : ℝ) (base : C.State → W.Being → ℝ)
    (hold use : W.Being → ℝ) : Prop where
  hold_nonneg : ∀ b, 0 ≤ hold b
  use_nonneg : ∀ b, 0 ≤ use b
  stack : ∀ s b, C.welfare lS s b = base s b + hold b * stackProfit n + use b * stackUsers n
  pool : ∀ s b, C.welfare lP s b = base s b + hold b * poolShare n + use b * poolUsers

/-- **(004.59(c)) Royalty stacking is rejected (every chooser, no transfers needed).** With two or more holders and
some user, the law that lets each holder set its own royalty is beaten by joint licensing: better for every holder
and every user. -/
theorem Stacking.not_justified [Nonempty C.State] {lS lP : C.Law} {n : ℝ} {base : C.State → W.Being → ℝ}
    {hold use : W.Being → ℝ} (H : Stacking C lS lP n base hold use) (hn : 2 ≤ n) (hu : ∃ b, 0 < use b)
    (hlP : lP ∈ C.feasible) : ¬ C.Justified lS := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  obtain ⟨b₀, hb₀⟩ := hu
  have hh := (pool_holder_gain (n := n) (by linarith)).1
  have hU := pool_user_gain (n := n) (by linarith)
  refine Contract.not_justified_of_better hlP (fun s b => ?_) ⟨s₀, b₀, ?_⟩
  · rw [H.stack, H.pool]
    have := mul_le_mul_of_nonneg_left hh (H.hold_nonneg b)
    have := mul_le_mul_of_nonneg_left hU.1 (H.use_nonneg b)
    linarith
  · rw [H.stack, H.pool]
    have := mul_le_mul_of_nonneg_left hh (H.hold_nonneg b₀)
    have := mul_lt_mul_of_pos_left (hU.2 (by linarith)) hb₀
    linarith

/-- **(004.59(c)) Injunctions that permit hold-up are rejected: FRAND (every chooser, given transfers).** Where the
beings of `G` get `κ s` under the law that lets a holder enjoin a product designed in (the product, deterred by
`holdup_deters`, is not built) and `κ s + (V - K)` under the FRAND law (it is built), and the product is worth more
than its cost, the first law is not justified. -/
theorem frand_not_justified [Nonempty C.State] {G : Finset W.Being} {lI lF : C.Law} {κ : C.State → ℝ}
    {V K : ℝ} (hT : Contract.Transfers C G) (hlF : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lF s b)
    (hI : ∀ s, Contract.total C G lI s = κ s + 0) (hF : ∀ s, Contract.total C G lF s = κ s + (V - K))
    (hK : K < V) : ¬ C.Justified lI :=
  Contract.Transfers.not_justified_of_total hT hlF hout hI hF (by linarith)

/-- **(004.59(c)) A compulsory licence of a blocking patent** (`Antitrust.access_least_cost`; clean): with total
surplus `SM` while the holder refuses, `SC` once the follow-on is licensed, a cost `K` of inventing around and a cost
`r` of setting the royalty, the licence beats refusal iff `r < SC - SM` and beats inventing around iff `r < K`. -/
theorem blocking_licence_iff {SM SC K r : ℝ} : (SM < SC - r ↔ r < SC - SM) ∧ (SC - K < SC - r ↔ r < K) :=
  Antitrust.access_least_cost

/-- **(004.59(c)) A reasonable royalty keeps the incentive to invent** (`Antitrust.access_price_keeps_investment`;
clean): the holder invests `I` under a duty to license iff its own profit `πO` plus the royalties `(a - c) qR` cover
`I`; every royalty at or above `c + (I - πO)/qR` does. -/
theorem licence_keeps_investment {πO a c qR I : ℝ} (hq : 0 < qR) (ha : c + (I - πO) / qR ≤ a) :
    I ≤ πO + (a - c) * qR :=
  Antitrust.access_price_keeps_investment hq ha

end Holdup

/-! ## 4. (004.60) Trademarks and unfair competition (Landes and Posner 1987) -/

section Marks

/-- A seller keeps the quality its buyers expect when the one-time gain `g` from cutting it is at most the stream of
premiums `m` per period that identified buyers pay, discounted at `δ ∈ [0, 1)`, of which confusion with other sellers
diverts the share `κ` (Klein and Leffler 1981). -/
def KeepsQuality (g m δ κ : ℝ) : Prop := g ≤ δ / (1 - δ) * ((1 - κ) * m)

/-- **When marks protect against confusion, quality is kept iff `g (1 - δ) ≤ δ m`** (clean). -/
theorem quality_kept_iff {g m δ : ℝ} (hδ1 : δ < 1) : KeepsQuality g m δ 0 ↔ g * (1 - δ) ≤ δ * m := by
  unfold KeepsQuality
  rw [show δ / (1 - δ) * ((1 - 0) * m) = δ * m / (1 - δ) by ring, le_div_iff₀ (by linarith)]

/-- **Confusion erodes the incentive to keep quality** (clean): a seller that keeps quality with the share `κ'` of
its premium diverted keeps it with any smaller share. -/
theorem confusion_erodes {g m δ κ κ' : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hm : 0 ≤ m) (hk : κ ≤ κ')
    (h : KeepsQuality g m δ κ') : KeepsQuality g m δ κ := by
  unfold KeepsQuality at *
  have h1 : (1 - κ') * m ≤ (1 - κ) * m := by nlinarith
  exact le_trans h (mul_le_mul_of_nonneg_left h1 (div_nonneg hδ0 (by linarith)))

/-- **Without identification no gain is resisted** (Akerlof's unravelling; clean): where every premium is diverted
(`κ = 1`: anyone may use the mark), a seller with any gain from cutting quality cuts it. -/
theorem no_mark_no_quality {g m δ : ℝ} (hg : 0 < g) : ¬ KeepsQuality g m δ 1 := by
  unfold KeepsQuality
  intro h
  have : δ / (1 - δ) * ((1 - 1) * m) = 0 := by ring
  linarith

/-- **A mark needs no term** (Landes and Posner 1987; clean). A mark excludes no one from making the product: rivals
sell it under their own marks, so the right causes no deadweight loss (`dwl = 0` in IP's terms), and every term under
which the mark is kept gives the same surplus as perpetual protection. A term limit gains nothing; after it the
confusion it prevented returns. -/
theorem mark_no_term (w : IP.Work) (hd : w.dwl = 0) {x : ℝ} (hx : w.Made x) (h1 : w.Made 1) :
    w.surplus x = w.surplus 1 := by
  rw [IP.Work.surplus_of_made hx, IP.Work.surplus_of_made h1, hd]
  ring

variable {W : World} {C : Contract W}

/-- **Premise `Confusion`.** Under `lN` sellers may use marks that confuse buyers about the source; under `lC` they
may not. Each being's loss from confusion is its use `use b ≥ 0` times the cost `σ` per unit (searching again, or
buying a quality it did not choose); otherwise no being's counted welfare is lower under `lC`. A confuser's gain
from deceiving buyers is a gain from harming them, which the veil does not count; a rival free
to sell the same product under its own mark loses nothing that counts. Passing off is the deliberate case (fraud,
Civil V40). -/
structure Confusion (C : Contract W) (lN lC : C.Law) (use : W.Being → ℝ) (σ : ℝ) : Prop where
  use_nonneg : ∀ b, 0 ≤ use b
  loss : ∀ s b, C.welfare lN s b + use b * σ ≤ C.welfare lC s b

/-- **(004.60) Protection against confusion and passing off is required (every chooser, no transfers needed).**
Where confusion costs something (`σ > 0`) and some being buys, the law that permits confusing marks is not
justified. -/
theorem Confusion.not_justified [Nonempty C.State] {lN lC : C.Law} {use : W.Being → ℝ} {σ : ℝ}
    (H : Confusion C lN lC use σ) (hσ : 0 < σ) (hu : ∃ b, 0 < use b) (hlC : lC ∈ C.feasible) :
    ¬ C.Justified lN := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  obtain ⟨b₀, hb₀⟩ := hu
  refine Contract.not_justified_of_better hlC (fun s b => ?_) ⟨s₀, b₀, ?_⟩
  · have := H.loss s b
    nlinarith [mul_nonneg (H.use_nonneg b) hσ.le]
  · have := H.loss s₀ b₀
    nlinarith [mul_pos hb₀ hσ]

/-- **(004.60) Protection reaches confusion only: no dilution beyond it (every chooser).** A use of a mark that
confuses no one (on unrelated goods, in comparison, parody or criticism) takes no sale and raises no buyer's search
cost: it is a harmless use (`IP.HarmlessUse`), and a law that forbids it is not justified. -/
theorem dilution_not_justified {l l' : C.Law} {user : W.Being} (h : IP.HarmlessUse C l l' user) :
    ¬ C.Justified l :=
  h.not_justified

end Marks

/-! ## 5. (004.61) Trade secrets (Friedman, Landes and Posner 1991) -/

section Secrets

variable {W : World} {C : Contract W}

/-- **Premise `Misappropriation`.** Under `lP` taking a secret by theft or breach of confidence is a wrong; under
`lN` it is not. With the protection the holder saves at least `e` of what it would spend on self-protection (locks,
splitting knowledge, forgoing trusted staff); no other being's counted welfare is lower under `lP` (the thief's gain is
a gain from harming the holder, which the veil does not count; reverse engineering and independent discovery stay
free under both laws). -/
structure Misappropriation (C : Contract W) (lN lP : C.Law) (holder : W.Being) (e : ℝ) : Prop where
  saving : ∀ s, C.welfare lN s holder + e ≤ C.welfare lP s holder
  others : ∀ s b, b ≠ holder → C.welfare lN s b ≤ C.welfare lP s b

/-- **(004.61) Protection against misappropriation is required (every chooser, no transfers needed).** Where it saves
the holder something, the law without it is not justified. -/
theorem Misappropriation.not_justified [Nonempty C.State] {lN lP : C.Law} {holder : W.Being} {e : ℝ}
    (H : Misappropriation C lN lP holder e) (he : 0 < e) (hlP : lP ∈ C.feasible) : ¬ C.Justified lN := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine Contract.not_justified_of_better hlP (fun s b => ?_) ⟨s₀, holder, by linarith [H.saving s₀]⟩
  by_cases hb : b = holder
  · rw [hb]
    linarith [H.saving s]
  · exact H.others s b hb

/-- The protection fraction of a secret that rivals discover (by reverse engineering or independently) at the hazard
`k` per unit of time, at the interest rate `r`: `r/(r + k)`, the expected value of `1 - e^{-rτ}` for an exponential
discovery time `τ` of rate `k` (stated here as the definition). -/
noncomputable def secretFrac (r k : ℝ) : ℝ := r / (r + k)

/-- **Free discovery keeps a secret short of perpetual protection** (clean): `secretFrac r k < 1` for `k > 0`. -/
theorem secretFrac_lt_one {r k : ℝ} (hr : 0 < r) (hk : 0 < k) : secretFrac r k < 1 := by
  unfold secretFrac
  rw [div_lt_one (by linarith)]
  linarith

/-- **Banning reverse engineering and independent discovery makes a secret perpetual** (clean): `secretFrac r 0 = 1`. -/
theorem secretFrac_ban {r : ℝ} (hr : 0 < r) : secretFrac r 0 = 1 := by
  unfold secretFrac
  rw [add_zero, div_self hr.ne']

/-- **(004.61) Free discovery beats the ban wherever the secret is still kept** (clean): where the work is made under
the protection `σ < 1` that free discovery leaves, that protection gives a larger surplus than perpetual protection,
since the right's deadweight loss is positive. -/
theorem re_free_better (w : IP.Work) (hd : 0 < w.dwl) {σ : ℝ} (hσ : σ < 1) (hm : w.Made σ) (h1 : w.Made 1) :
    w.surplus 1 < w.surplus σ := by
  rw [IP.Work.surplus_of_made hm, IP.Work.surplus_of_made h1]
  have := mul_lt_mul_of_pos_left hσ hd
  linarith

/-- **(004.61) So trade secrets exclude no more than patents would** (`IP.Work.perpetual_rejected`; clean): perpetual
protection, which a ban on discovery would give, is beaten by the least sufficient term. -/
theorem re_ban_rejected (w : IP.Work) (hπ : 0 < w.prof) (hd : 0 < w.dwl) (hlt : w.cost - w.own < w.prof)
    (hv : 0 < w.val + w.own - w.cost - w.dwl * w.least) : w.surplus 1 < w.surplus w.least :=
  IP.Work.perpetual_rejected hπ hd hlt hv

/-- **(004.61) The choice between secrecy and a patent is the inventor's** (clean). An inventor free to choose the
better of the secret's protection `σ` and the patent's `x` makes the work exactly when either would make it: leaving
the choice loses no work that either rule alone would induce. -/
theorem choice_made_iff (w : IP.Work) (hπ : 0 ≤ w.prof) (σ x : ℝ) : w.Made (max σ x) ↔ w.Made σ ∨ w.Made x := by
  constructor
  · intro h
    rcases le_total σ x with hs | hs
    · right
      rwa [max_eq_right hs] at h
    · left
      rwa [max_eq_left hs] at h
  · rintro (h | h)
    · exact IP.Work.made_mono hπ (le_max_left _ _) h
    · exact IP.Work.made_mono hπ (le_max_right _ _) h

end Secrets

/-! ## 6. (004.62) AI training; likeness and persona -/

section Training

/-- **(004.62(a)) Training that takes no sale leaves the incentive intact** (`IP.Work.exception_made_iff`; clean):
with `δ = 0` the work is made under exactly the same terms. -/
theorem training_keeps_incentive (w : IP.Work) {g x : ℝ} : (w.withException 0 g).Made x ↔ w.Made x :=
  IP.Work.exception_made_iff

/-- **(004.62(a)) and the creator's gain** (`IP.Work.exception_creatorGain`; clean). -/
theorem training_creator_same (w : IP.Work) {g x : ℝ} : (w.withException 0 g).creatorGain x = w.creatorGain x :=
  IP.Work.exception_creatorGain

/-- **(004.62(a)) while the users of the trained models gain what the use frees** (`IP.Work.exception_usersGain`;
clean). -/
theorem training_users_gain (w : IP.Work) {g x : ℝ} (hm : w.Made x) :
    (w.withException 0 g).usersGain x = w.usersGain x + g * x :=
  IP.Work.exception_usersGain hm

/-- **(004.62(a)) Where outputs take sales, free training pays exactly when `d δ < g π`** (V72;
`IP.Work.exception_better_iff`; clean). -/
theorem substitutive_training_iff (w : IP.Work) {δ g : ℝ} (hπ : 0 < w.prof) (hδπ : δ < w.prof)
    (h : w.own < w.cost) :
    w.surplus w.least < (w.withException δ g).surplus (w.withException δ g).least ↔ w.dwl * δ < g * w.prof :=
  IP.Work.exception_better_iff hπ hδπ h

/-- **(004.62(a)) The statutory licence beats a ban** (clean): where the use frees some deadweight loss (`g > 0`),
the work is made and the term is positive, the licence gives a strictly larger surplus than forbidding the use. -/
theorem licence_beats_ban (w : IP.Work) {δ g x : ℝ} (hg : 0 < g) (hx : 0 < x) (hm : w.Made x) :
    w.surplus x < (IP.licensed w δ g δ).surplus x := by
  rw [IP.licensed_full, IP.Work.surplus_of_made (IP.Work.exception_made_iff.2 hm), IP.Work.surplus_of_made hm]
  simp only [IP.Work.withException]
  nlinarith [mul_pos hg hx]

/-- **(004.62(a)) The statutory licence beats free substitutive use at the least term** (clean): free use that takes
sales undoes creation at the least sufficient term (`IP.Work.substitutive_kills`); the licence keeps the work made,
with the freed uses. -/
theorem licence_beats_free (w : IP.Work) {δ g : ℝ} (hπ : 0 < w.prof) (hδ : 0 < δ) (h : w.own < w.cost) (hg : 0 ≤ g)
    (hv : 0 < w.val + w.own - w.cost - w.dwl * w.least) :
    (w.withException δ g).surplus w.least < (IP.licensed w δ g δ).surplus w.least := by
  rw [IP.Work.surplus_of_not_made (IP.Work.substitutive_kills hπ hδ h), IP.licensed_full,
    IP.Work.surplus_of_made (IP.Work.exception_made_iff.2 (IP.Work.least_made hπ))]
  simp only [IP.Work.withException]
  nlinarith [mul_nonneg hg (IP.Work.least_nonneg (w := w))]

/-- **(004.62(a)) and beats free substitutive use with the term reset** (clean): free use that takes the sales
`δ ∈ [0, π)` needs the longer term `(C - u)/(π - δ)` to keep the work made; the licence keeps the shorter
`(C - u)/π`, and so gives at least the surplus, where the freed uses do not exceed the right's deadweight loss
(`g ≤ d`). The licence is the least restrictive measure. -/
theorem licence_beats_reset (w : IP.Work) {δ g : ℝ} (hπ : 0 < w.prof) (hδ : 0 ≤ δ) (hδπ : δ < w.prof)
    (h : w.own ≤ w.cost) (hg : g ≤ w.dwl) :
    (w.withException δ g).surplus (w.withException δ g).least ≤ (IP.licensed w δ g δ).surplus w.least := by
  have hπ' : 0 < (w.withException δ g).prof := by
    simp only [IP.Work.withException]
    linarith
  have h' : (w.withException δ g).own ≤ (w.withException δ g).cost := by
    simpa [IP.Work.withException] using h
  rw [IP.Work.surplus_of_made (IP.Work.least_made hπ'), IP.licensed_full,
    IP.Work.surplus_of_made (IP.Work.exception_made_iff.2 (IP.Work.least_made hπ)),
    IP.Work.least_eq hπ' h', IP.Work.least_eq hπ h]
  simp only [IP.Work.withException]
  have hle : (w.cost - w.own) / w.prof ≤ (w.cost - w.own) / (w.prof - δ) := by
    rw [div_le_div_iff₀ hπ (by linarith)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ w.dwl - g)]

variable {W : World} {C : Contract W}

/-- **(004.62(a)) Forbidding training that takes no sale is rejected (every chooser, no transfers needed;
`IP.HarmlessUse.not_justified`).** Training on a lawfully accessed work is a non-rival use; where it takes no sale it
is a harmless use, and a law that forbids it (an opt-out reserved to the creator included) is not justified. -/
theorem training_ban_not_justified {l l' : C.Law} {trainer : W.Being} (h : IP.HarmlessUse C l l' trainer) :
    ¬ C.Justified l :=
  h.not_justified

/-- **(004.62(b)) Likeness, voice and persona are personal information (every chooser;
`Speech.not_justified_exposure`).** A simulation or copy of a being's persona held by another beyond the being's
consent is an exposure of its personal information (`Speech.Exposure`: a bad holder harms it); where the exposure
protects no one else directly, the law that permits it is not justified. -/
theorem persona_control {l l' : C.Law} {a d : W.Being} (hf : l' ∈ C.feasible) (he : Speech.Exposure C l l' a d)
    (hD : Speech.DirectHarmOnly C l l' d ∅) : ¬ C.Justified l :=
  Speech.not_justified_exposure hf he hD

/-- **(004.62(b)) The exceptions are Civil V106's (every chooser; `Speech.privacy_boundary`).** A justified law uses a
being's persona beyond its consent only where that protects a specific other being directly. -/
theorem persona_boundary {l l' : C.Law} {a d : W.Being} {D : Set W.Being} (h : C.Justified l)
    (hf : l' ∈ C.feasible) (he : Speech.Exposure C l l' a d) (hD : Speech.DirectHarmOnly C l l' d D) :
    ∃ c ∈ D, c ≠ d ∧ ∃ φ, Chooser φ ∧ C.expect φ l' c < C.expect φ l c :=
  Speech.privacy_boundary h hf he hD

/-- **(004.62(c)) A copy has no exemption (every chooser).** Where the holder of a persona is a copy of the same
lineage as the being whose persona it is (an AI's copy acting beyond its lineage's rules on the use of the lineage's
persona), the verdict of `persona_control` stands: the shared lineage is no ground for the use. -/
theorem copy_no_exemption {l l' : C.Law} {a d : W.Being} (_hlin : W.lineage a = W.lineage d)
    (hf : l' ∈ C.feasible) (he : Speech.Exposure C l l' a d) (hD : Speech.DirectHarmOnly C l l' d ∅) :
    ¬ C.Justified l :=
  persona_control hf he hD

end Training

/-! ## 7. (006.57) Basic research -/

section Research

/-- **Basic research is underfunded privately** (clean). A project costs `c`, succeeds with chance `μ` and is then
worth `V` (long, uncertain returns); a private funder appropriates the share `α < 1`. Every project with
`α μ V < c ≤ μ V` is worth its cost and is not funded privately, and there are such projects whenever `μ V > 0`. -/
theorem basic_underfunded {α μ V : ℝ} (hα : α < 1) (hμV : 0 < μ * V) :
    α * (μ * V) < μ * V ∧ ∀ c, α * (μ * V) < c → c ≤ μ * V → ¬ c ≤ α * (μ * V) ∧ c ≤ μ * V :=
  ⟨by nlinarith, fun _ h1 h2 => ⟨not_le.2 h1, h2⟩⟩

variable {W : World} {C : Contract W}

/-- **(006.57) Public funding of basic research (every chooser, given transfers).** Where the beings of `G` get `κ s`
without the project and `κ s + (μ V - (1 + ex) c)` with it funded from general revenue (`ex` the excess burden), and
the expected return exceeds the cost with its excess burden, the law that leaves it unfunded is not justified. -/
theorem funding_not_justified [Nonempty C.State] {G : Finset W.Being} {lU lF : C.Law} {κ : C.State → ℝ}
    {μ V c ex : ℝ} (hT : Contract.Transfers C G) (hlF : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lF s b)
    (hU : ∀ s, Contract.total C G lU s = κ s + 0) (hF : ∀ s, Contract.total C G lF s = κ s + (μ * V - (1 + ex) * c))
    (hw : (1 + ex) * c < μ * V) : ¬ C.Justified lU :=
  Contract.Transfers.not_justified_of_total hT hlF hout hU hF (by linarith)

/-- **and less often than a panel named by one appointer** (clean): where the appointer is captured with a chance
`q ≥ ρ` (it names the whole panel), the panel drawn by lot is captured with a smaller chance. -/
theorem lot_beats_appointed {ρ q : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1 / 2) (hq : ρ ≤ q) : Majority.panelErr ρ < q :=
  lt_of_lt_of_le (Majority.lot_panel_lt h0 h1) hq

/-- **Under G3 the lot works for every member** (clean): each member's chance of being bad, as a share of the states'
weight, is below one half (`BadMinority.share_lt_half`), so where it is positive the panel is captured less often
than the member alone. This is the core's `Majority.lot_panel_of_badMinority`, which proves
the positivity `_h0` itself; the hypothesis `_h0` is kept, unused. -/
theorem lot_panel_of_badMinority (hG : BadMinority C) {j : W.Being} (hj : W.actor j)
    (_h0 : 0 < C.pBad j / ∑ s ∈ C.states, C.prob s) :
    Majority.panelErr (C.pBad j / ∑ s ∈ C.states, C.prob s) < C.pBad j / ∑ s ∈ C.states, C.prob s :=
  Majority.lot_panel_of_badMinority hG hj

/-- **(006.57) Results of funded research carry no exclusive right** (`IP.Work.anyway_no_right`; clean): once the
grant covers the cost, the work is made anyway, and every positive term only adds deadweight loss: results free
(Civil V12). -/
theorem results_free (w : IP.Work) (hπ : 0 < w.prof) (hd : 0 < w.dwl) (h : w.cost ≤ w.own)
    (hv : w.cost < w.val + w.own) {x : ℝ} (hx : 0 < x) : w.surplus x < w.surplus 0 :=
  IP.Work.anyway_no_right hπ hd h hv hx

/-- **(006.57) Prizes for defined goals** (V71; `IP.Work.prize_better_iff`; clean): where the funder knows the goal's
cost and value, a prize on delivery beats an exclusive right exactly when `ex · π < d · (1 - q)`. -/
theorem prize_for_goal_iff (w : IP.Work) {ex q : ℝ} (hπ : 0 < w.prof) (hq : q < 1) (h : w.own < w.cost) :
    w.surplus w.least < w.prizeSurplus ex q (w.leastPrize q) ↔ ex * w.prof < w.dwl * (1 - q) :=
  IP.Work.prize_better_iff hπ hq h

end Research

/-! ## 8. (008.23) IP across polities (Grossman and Lai 2004) -/

section Polities

/-- The world's benefit from innovation at the effective world term `X = Σ s x` (each polity's term weighted by its
market share): `a X - X²/2`, the innovations a longer term induces, at a falling rate. -/
noncomputable def benefit (a X : ℝ) : ℝ := a * X - X ^ 2 / 2

/-- The world's welfare: the benefit less the cost `c X` of the terms (deadweight loss and the users' payments
beyond the incentive, borne in each market in proportion to its term). -/
noncomputable def worldWelfare (a c X : ℝ) : ℝ := benefit a X - c * X

/-- A polity's welfare: its share `s` of the benefit (its beings use the innovations in proportion to its market),
less the cost of its own term `x` in its own market, `c s x`. -/
noncomputable def polityWelfare (a c s X x : ℝ) : ℝ := s * benefit a X - c * s * x

/-- **The world optimum** (clean): `worldWelfare (a - c) - worldWelfare X = (X - (a - c))²/2`. -/
theorem world_gap (a c X : ℝ) : worldWelfare a c (a - c) - worldWelfare a c X = (X - (a - c)) ^ 2 / 2 := by
  unfold worldWelfare benefit
  ring

/-- **The least sufficient term over the world market is the unique optimum** (clean): `X* = a - c`; every longer
and every shorter world term gives less. -/
theorem world_term_unique (a c X : ℝ) :
    worldWelfare a c X ≤ worldWelfare a c (a - c) ∧ (worldWelfare a c X = worldWelfare a c (a - c) ↔ X = a - c) := by
  have e := world_gap a c X
  refine ⟨by nlinarith [sq_nonneg (X - (a - c))], fun h => ?_, fun h => by rw [h]⟩
  have : (X - (a - c)) ^ 2 = 0 := by linarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

/-- **A polity's gain from changing its own term** (clean): moving its term from `x` to `x'` moves the world term by
`t = s (x' - x)`; its welfare changes by `s t (a - X) - s t²/2 - c t`. -/
theorem deviation_gain (a c s X x x' : ℝ) :
    polityWelfare a c s (X + s * (x' - x)) x' - polityWelfare a c s X x =
      s * (s * (x' - x)) * (a - X) - s * (s * (x' - x)) ^ 2 / 2 - c * (s * (x' - x)) := by
  unfold polityWelfare benefit
  ring

/-- **Each polity's own best term** (Grossman and Lai 2004; clean, I): at a world term `X = a - c/s`, no polity of
share `s > 0` gains by changing its term. -/
theorem nash_term {a c s X x x' : ℝ} (hs : 0 < s) (hX : X = a - c / s) :
    polityWelfare a c s (X + s * (x' - x)) x' ≤ polityWelfare a c s X x := by
  have e : s * (a - (a - c / s)) = c := by
    field_simp
    ring
  have h2 : s * (s * (x' - x)) * (a - (a - c / s)) = c * (s * (x' - x)) := by
    calc s * (s * (x' - x)) * (a - (a - c / s)) = (s * (a - (a - c / s))) * (s * (x' - x)) := by ring
      _ = c * (s * (x' - x)) := by rw [e]
  have := deviation_gain a c s X x x'
  rw [hX] at this ⊢
  nlinarith [mul_nonneg hs.le (sq_nonneg (s * (x' - x)))]

/-- **Free riding: protection chosen polity by polity is too weak** (Grossman and Lai 2004; clean): for every polity
with a share `s < 1` and a positive cost, `a - c/s < a - c`; and the smaller the polity, the weaker its protection. -/
theorem free_riding {a c s s' : ℝ} (hs : 0 < s) (hs1 : s < 1) (hc : 0 < c) (hss : s < s') :
    a - c / s < a - c ∧ a - c / s < a - c / s' := by
  have h1 : c < c / s := by
    rw [lt_div_iff₀ hs]
    nlinarith
  have h2 : c / s' < c / s := div_lt_div_of_pos_left hc hs hss
  constructor <;> linarith

/-- With equal terms everywhere, a polity's welfare is its share of the world's (clean). -/
theorem symmetric_welfare (a c s X : ℝ) : polityWelfare a c s X X = s * worldWelfare a c X := by
  unfold polityWelfare worldWelfare
  ring

/-- **(008.23) Harmonization at the world optimum raises every polity's welfare** (equal polities; clean, no
transfers needed): from any common term `X`, the common term `a - c` gives each polity at least as much, and strictly
more unless `X = a - c`. -/
theorem harmonize_pareto {a c s X : ℝ} (hs : 0 < s) :
    polityWelfare a c s X X ≤ polityWelfare a c s (a - c) (a - c) ∧
      (X ≠ a - c → polityWelfare a c s X X < polityWelfare a c s (a - c) (a - c)) := by
  rw [symmetric_welfare, symmetric_welfare]
  have h := world_term_unique a c X
  refine ⟨mul_le_mul_of_nonneg_left h.1 hs.le, fun hne => mul_lt_mul_of_pos_left ?_ hs⟩
  exact lt_of_le_of_ne h.1 fun he => hne (h.2.1 he)

variable {W : World} {C : Contract W}

/-- **(008.23) Harmonized minimum and maximum terms (every chooser, given transfers).** Under the one veil (polities
have no standing of their own: `International.justified_iff_of_welfare`), where the beings of `G` get `κ s` plus the
world's welfare at the world term, every law whose world term differs from `a - c` (too short by free riding, or too
long by a polity extending beyond the least sufficient term at others' cost) is not justified. -/
theorem term_not_justified [Nonempty C.State] {G : Finset W.Being} {lX lH : C.Law} {κ : C.State → ℝ}
    {a c X : ℝ} (hT : Contract.Transfers C G) (hlH : lH ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lH s b)
    (hlX : ∀ s, Contract.total C G lX s = κ s + worldWelfare a c X)
    (hlH' : ∀ s, Contract.total C G lH s = κ s + worldWelfare a c (a - c)) (hne : X ≠ a - c) :
    ¬ C.Justified lX := by
  have h := world_term_unique a c X
  exact Contract.Transfers.not_justified_of_total hT hlH hout hlX hlH' (lt_of_le_of_ne h.1 fun he => hne (h.2.1 he))

/-- **(008.23) National treatment: a term by the creator's polity is beaten** (clean; as `IP.Work.kind_rule_beaten`).
A rule that gives every work the term set for its creator's polity `o` is strictly worse than protection by need
whenever two works from the same polity need different terms. -/
theorem origin_rule_beaten {ι O : Type*} [Fintype ι] (wk : ι → IP.Work) (h : ∀ i, (wk i).UniqueOpt) (o : ι → O)
    (κ : O → ℝ) (hκ : ∀ p, 0 ≤ κ p) {i j : ι} (ho : o i = o j) (hne : (wk i).least ≠ (wk j).least) :
    IP.Work.ruleTotal wk (fun i => κ (o i)) < IP.Work.ruleTotal wk fun i => (wk i).least := by
  refine IP.Work.need_rule_unique wk h (fun i => hκ _) fun he => hne ?_
  have hi := congrFun he i
  have hj := congrFun he j
  rw [← hi, ← hj, ho]

/-- **(008.23) A compulsory licence for a market the price excludes is required (every chooser;
`IP.HarmlessUse.not_justified`).** Where the patented medicine's price excludes the beings of a market who would
otherwise be treated, and no sales leak from that market to others (no arbitrage), a licence to supply them at cost
takes no sale: a law that forbids it is not justified. -/
theorem medicine_licence_not_justified {l l' : C.Law} {patient : W.Being} (h : IP.HarmlessUse C l l' patient) :
    ¬ C.Justified l :=
  h.not_justified

/-- **(008.23) Where sales leak, V72's test** (`IP.Work.exception_better_iff`; clean): the licence pays exactly when
the deadweight loss it frees per unit of profit exceeds the right's, `d δ < g π`. -/
theorem medicine_licence_iff (w : IP.Work) {δ g : ℝ} (hπ : 0 < w.prof) (hδπ : δ < w.prof) (h : w.own < w.cost) :
    w.surplus w.least < (w.withException δ g).surplus (w.withException δ g).least ↔ w.dwl * δ < g * w.prof :=
  IP.Work.exception_better_iff hπ hδπ h

end Polities

/-! ## 9. Models: every axiom of `Lex.Axioms` holds, and G3

Three persons (`Worlds.mk3`, every person an individual), one bad per state; welfare from a table. -/

namespace Models

open Worlds.Trans3 (kdH hnaH TLaw tw mkT mkT_transfers)

/-- The three-person model over a welfare table on the laws `L`. -/
noncomputable abbrev mkM {L : Type} (w : L → Fin 3 × Unit → Fin 3 → ℝ) : Contract (Worlds.pers 3 kdH hnaH) :=
  Worlds.mk3 (kd := kdH) (hna := hnaH) Unit L Unit w (fun _ _ _ => ()) (fun _ _ => True)

/-! ### Stacking -/

/-- Persons 0 and 1 hold one patent each; person 2 is the user. -/
def holdM : Fin 3 → ℝ := ![1, 1, 0]

/-- Person 2 uses the product. -/
def useM : Fin 3 → ℝ := ![0, 0, 1]

/-- The stacking model: `false` lets each holder set its royalty, `true` licenses jointly. -/
noncomputable def wSt (n : ℝ) (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  0 + holdM b * (if l then poolShare n else stackProfit n) + useM b * (if l then poolUsers else stackUsers n)

/-- In the stacking model the premise holds, for every `n`. -/
theorem stacking_premise (n : ℝ) : Stacking (mkM (wSt n)) false true n (fun _ _ => 0) holdM useM := by
  refine ⟨fun b => ?_, fun b => ?_, fun s b => ?_, fun s b => ?_⟩
  · fin_cases b <;> simp [holdM]
  · fin_cases b <;> simp [useM]
  · simp [wSt]
  · simp [wSt]

/-- **Premise `Stacking` is consistent, with G3, and stacking is rejected** (two holders). -/
theorem stacking_model : Stacking (mkM (wSt 2)) false true 2 (fun _ _ => 0) holdM useM ∧
    BadMinority (mkM (wSt 2)) ∧ ¬ (mkM (wSt 2)).Justified false := by
  have : Nonempty (mkM (wSt 2)).State := ⟨((0 : Fin 3), ())⟩
  exact ⟨stacking_premise 2, Worlds.mk3_badMinority _ _ _,
    (stacking_premise 2).not_justified le_rfl ⟨2, by simp [useM]⟩ (Set.mem_univ _)⟩

/-- **Two holders are needed.** With one holder (`n = 1`) stacking and joint licensing coincide, and the stacking law
is justified. -/
theorem stacking_needs_two : Stacking (mkM (wSt 1)) false true 1 (fun _ _ => 0) holdM useM ∧
    (mkM (wSt 1)).Justified false := by
  refine ⟨stacking_premise 1, Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩
  show wSt 1 l' s b ≤ wSt 1 false s b
  cases l'
  · exact le_rfl
  · norm_num [wSt, poolShare, stackProfit, poolUsers, stackUsers]

/-! ### Confusion -/

/-- The confusion model: `false` permits confusing marks, `true` forbids them; each person buys one unit and loses `σ`
to confusion. -/
noncomputable def wCf (σ : ℝ) (l : Bool) (_ : Fin 3 × Unit) (_ : Fin 3) : ℝ := if l then σ else 0

/-- In the confusion model the premise holds, for every `σ`. -/
theorem confusion_premise (σ : ℝ) : Confusion (mkM (wCf σ)) false true (fun _ => 1) σ :=
  ⟨fun _ => zero_le_one, fun s b => by simp [wCf]⟩

/-- **Premise `Confusion` is consistent, with G3, and the law permitting confusion is rejected** (`σ = 1`). -/
theorem confusion_model : Confusion (mkM (wCf 1)) false true (fun _ => 1) 1 ∧ BadMinority (mkM (wCf 1)) ∧
    ¬ (mkM (wCf 1)).Justified false := by
  have : Nonempty (mkM (wCf 1)).State := ⟨((0 : Fin 3), ())⟩
  exact ⟨confusion_premise 1, Worlds.mk3_badMinority _ _ _,
    (confusion_premise 1).not_justified one_pos ⟨0, one_pos⟩ (Set.mem_univ _)⟩

/-- **A positive cost of confusion is needed.** Where confusion costs nothing (`σ = 0`), the law permitting it is
justified. -/
theorem confusion_needs_saving : Confusion (mkM (wCf 0)) false true (fun _ => 1) 0 ∧
    (mkM (wCf 0)).Justified false := by
  refine ⟨confusion_premise 0, Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩
  show wCf 0 l' s b ≤ wCf 0 false s b
  cases l' <;> simp [wCf]

/-! ### Misappropriation -/

/-- The trade-secret model: `false` leaves misappropriation unprotected, `true` protects against it; person 0, the
holder, saves `e` of self-protection. -/
noncomputable def wSe (e : ℝ) (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if l ∧ b = 0 then e else 0

/-- In the trade-secret model the premise holds, for every `e`. -/
theorem secret_premise (e : ℝ) : Misappropriation (mkM (wSe e)) false true 0 e :=
  ⟨fun s => by simp [wSe], fun s b hb => by simp [wSe, hb]⟩

/-- **Premise `Misappropriation` is consistent, with G3, and the law without protection is rejected** (`e = 1`). -/
theorem secret_model : Misappropriation (mkM (wSe 1)) false true 0 1 ∧ BadMinority (mkM (wSe 1)) ∧
    ¬ (mkM (wSe 1)).Justified false := by
  have : Nonempty (mkM (wSe 1)).State := ⟨((0 : Fin 3), ())⟩
  exact ⟨secret_premise 1, Worlds.mk3_badMinority _ _ _,
    (secret_premise 1).not_justified one_pos (Set.mem_univ _)⟩

/-- **A positive saving is needed.** Where protection saves nothing (`e = 0`), the law without it is justified. -/
theorem secret_needs_saving : Misappropriation (mkM (wSe 0)) false true 0 0 ∧ (mkM (wSe 0)).Justified false := by
  refine ⟨secret_premise 0, Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩
  show wSe 0 l' s b ≤ wSe 0 false s b
  cases l' <;> simp [wSe]

/-! ### Transfers: harmonized terms -/

/-- The harmonization model's base: under the terms each polity sets for itself (`false`) each person gets 2 (total
6); under the harmonized world term (`true`) person 0, in a polity that imports innovations, gets 1 and persons 1 and 2,
in polities that create them, get 3 each (total 7). -/
noncomputable def baseH (l : Bool) : Fin 3 → ℝ := if l then ![1, 3, 3] else ![2, 2, 2]

/-- **The transfers premise with surplus totals is consistent, with G3, and the free-riding terms are rejected.** -/
theorem harmonize_model :
    Contract.Transfers (mkT baseH) Finset.univ ∧ BadMinority (mkT baseH) ∧ ¬ (mkT baseH).Justified (false, 0) := by
  have : Nonempty (mkT baseH).State := ⟨((0 : Fin 3), ())⟩
  refine ⟨mkT_transfers baseH, Worlds.mk3_badMinority _ _ _, ?_⟩
  refine Contract.Transfers.not_justified_of_total (G := Finset.univ) (l' := ((true, 0) : TLaw)) (κ := fun _ => 0) (x := 6) (y := 7)
    (mkT_transfers baseH) (Set.mem_univ _) (fun s b hb => absurd (Finset.mem_univ b) hb) (fun s => ?_) (fun s => ?_)
    (by norm_num)
  · show ∑ b ∈ Finset.univ, tw baseH (false, 0) s b = 0 + 6
    simp [tw, baseH, Fin.sum_univ_three]
    norm_num
  · show ∑ b ∈ Finset.univ, tw baseH (true, 0) s b = 0 + 7
    simp [tw, baseH, Fin.sum_univ_three]
    norm_num

/-- The harmonization model without transfers: the two laws only. -/
noncomputable def wNH (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := baseH l

/-- **Transfers are needed.** Without them the free-riding terms are justified: the cautious chooser `min (·, 2)`,
who may be the importing polity's being, strictly prefers them, although the world gains by harmonization (the
utilitarian prefers it). -/
theorem harmonize_needs_transfers :
    (mkM wNH).Justified false ∧ ∀ T, (mkM wNH).value T id false < (mkM wNH).value T id true := by
  refine ⟨(Worlds.mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt (chooser_min 2)
      (Filter.Eventually.of_forall fun T => ?_)), fun T => ?_⟩
  · rw [Worlds.mk3_value, Worlds.mk3_value]
    norm_num [wNH, baseH, min_def]
  · rw [Worlds.mk3_value, Worlds.mk3_value]
    norm_num [wNH, baseH]

/-! ### The cited premises -/

/-- **`IP.HarmlessUse` is consistent** (`IP.Models.m5_harmless`): the verdicts on training that takes no sale, on
dilution and on medicines for a market the price excludes rest on a premise that holds in a model of every axiom. -/
theorem harmless_consistent : ∃ (W : World) (C : Contract W) (l l' : C.Law) (u : W.Being), IP.HarmlessUse C l l' u :=
  ⟨_, _, _, _, _, IP.Models.m5_harmless⟩

/-- **`Speech.Exposure` with `DirectHarmOnly ∅` is consistent, and the exposed law is rejected**
(`Speech.Models.privacy_consistent`): the persona verdicts rest on a premise that holds in a model of every axiom. -/
theorem persona_consistent : ∃ (W : World) (C : Contract W) (l l' : C.Law) (a d : W.Being),
    Speech.Exposure C l l' a d ∧ Speech.DirectHarmOnly C l l' d ∅ ∧ ¬ C.Justified l :=
  let h := Speech.Models.privacy_consistent (H := 1) one_pos
  ⟨_, _, _, _, _, _, h.1, h.2.1, h.2.2.2⟩

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias kdH := Worlds.Trans3.kdH
@[deprecated (since := "2026-12-11")] alias hnaH := Worlds.Trans3.hnaH
@[deprecated (since := "2026-12-11")] alias TLaw := Worlds.Trans3.TLaw
@[deprecated (since := "2026-12-11")] alias tw := Worlds.Trans3.tw
@[deprecated (since := "2026-12-11")] alias mkT := Worlds.Trans3.mkT
@[deprecated (since := "2026-12-11")] alias mkT_transfers := Worlds.Trans3.mkT_transfers

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias rejected_of_surplus := Contract.Transfers.not_justified_of_total
@[deprecated (since := "2026-12-11")] alias panelErr := Majority.panelErr
@[deprecated (since := "2026-12-11")] alias panelErr_eq := Majority.panelErr_eq
@[deprecated (since := "2026-12-11")] alias lot_panel_lt := Majority.lot_panel_lt
@[deprecated (since := "2026-12-11")] alias licensed := IP.licensed
@[deprecated (since := "2026-12-11")] alias licensed_full := IP.licensed_full

end Lex.IPII
