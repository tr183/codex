/-
Lex.Cyberspace: where beings that live in cyberspace are governed, what they own, how their hosting, security, taxes,
data, moves and copies are ruled, and how polities act against offences and operations across their borders. Moved to the core
(deprecated aliases at the end): premise S (`Surplus`, now
`Contract.SocialCost`, which gives the core's one waste structure `Contract.Waste`) and premise N (`Tenancy`, now
`Contract.Tenancy`, one premise with Lex.PropertyII's `TenureGain`); the model builders `Models.mkJ` and the transfer
model `Models.mkT` (now `Worlds.Two3`). `least_countermeasure` is the core's one rule for countermeasures (`Lex.countermeasure_conduct`).

Articles 002.66, 003.56, 004.49, 006.62, 007.22, 008.22, 008.33 (with Lex.Lineages), 008.54, 008.55, 008.56.

Imports: Lex.Lineages (premise H,
P0, the dilution rule, its model world with a cyber copy), Lex.Standing (entities' standing), Lex.Policing (warrants;
it brings Lex.Checks, Lex.Courts, Lex.Tax, Lex.Concentration, Lex.PersonalRights, Lex.CriminalGeneral),
Lex.International (migration, deterrence, free-riding), Lex.Subsidiarity (Oates, spillovers), Lex.Property (commons,
data), Lex.IP (least term), Lex.Bottlenecks (operators at a bottleneck, verifiers; it brings Lex.Torts), Lex.TaxBases
(destination VAT, turnover taxes).

"Every chooser" means every increasing concave valuation (Rawls and Harsanyi at once); "clean" means a statement about
real numbers or sets, with no veil; results in the general axiom system hold in every `Contract`.

**Standing** is the rule by kind: individuals, AIs and merged beings have equal standing whatever they live in
(a body, a robot, cyberspace), copies share their lineage's (`standing_by_kind`, `cyber_copy_chance`). Lex.Standing's
capacity-class reading (its S1) is NOT used; only its results on entities are (§2).

**What is derived.**
1. Jurisdiction (§1; 002.66, 008.54 (a), (b)). Sites refine the core's places (`Geography`, `site_on_earth`). A
   polity can enforce on a being exactly when some of its hardware (or its body) is in its territory
   (`Geography.enforceable_iff`). For a being whose hardware is at one site the hardware rule is the only enforceable
   rule (`enforceable_single_iff`); a domicile registered among the polities of its hardware is enforceable, one chosen
   elsewhere (a haven) is not, nor is the polity where only the effects of conduct fall (`effects_unenforceable`).
   Under premise J (`Reach`) every being has a level that reaches it (`court_for_every_being`, 003.56). Under premise E
   (`Escape`, Lex.Lineages' H read for jurisdiction) a law that governs an actor by a polity that cannot reach it is not
   justified (every chooser): `hardware_rule`, `unreached_rule_rejected`. Concurrent jurisdiction with conflicting
   duties sanctions every being whatever it does and cuts the margin of deterrence (`conflict_always_sanctioned`,
   `conflict_margin`, clean); a domicile re-registered after the act lets the offender pick the laxest sanction
   (`reregistration_escapes`, clean): one domicile, registered before the act (the Outer Space Treaty's registry, art.
   VIII). Fixing a distributed being's domicile for it, where its choice harms no one, fails the strict freedom step and
   the priority rules (`fixed_domicile_rejected`, under P0).
2. Cyber polities as clubs (§2; 008.54 (c)). Free exit caps a club's fee at its rival's plus the exit cost
   (`club_fee_bound`); sorting gives each member its best club (`tiebout_sum`); a uniform rule where clubs' best rules
   differ is not justified (`clubs_beat_uniform`, Oates, every chooser). A polity without territory can enforce on no
   one (`club_cannot_enforce`) and handles only tasks that affect its members alone (`club_tasks_members`, L1). A club
   has no standing of its own (`club_no_own_standing`, `club_council_weight`, Lex.Standing). A membership with no exit
   is an irreversible surrender, outside the priority rules (`club_exit`).
3. Hosting races and minimum standards (§3; 008.54 (d)). Undercutting a common standard pays a hosting polity
   (`undercut_pays`, clean). The veil rejects the local equilibrium of standards where they spill over
   (`standards_race_rejected`, every chooser) and the race over charges on mobile hosting (`hosting_race_rejected`,
   every chooser); with near-free movement of hardware the local rate goes to zero (`hosting_mobility`).
4. Courts and online procedure (§4; 003.56). `online_admissible_iff` (clean); an oral hearing is not superior to the
   online procedure unless its accuracy is worth its cost (`oral_not_superior`), and never where online errs no more
   (`online_admissible`), every chooser.
5. Digital property and computation (§5; 004.49 (a), (b)). Open access to a rival digital resource is not justified
   (`rival_open_access_rejected`); exclusion from an existing non-rival object (data, weights as information) is not
   (`nonrival_exclusion_rejected`); perpetual exclusion is beaten by the least sufficient term
   (`weights_finite_term`). Computation is rival (`compute_rival`) and capped per controller (`compute_cap_binds`).
6. Hosting as tenancy (§6; 004.49 (c)). Notice spares a hosted being exactly when it covers the move
   (`least_notice`), and only with a path to move (`notice_needs_portability`); under premise N (`Contract.Tenancy`) ending the
   hosting without notice is not justified (every chooser); damage by a bad host is damage to the being's substrate
   (`host_damage_rejected`, Lex.PersonalRights).
7. Cybersecurity (§7; 006.62). Without liability a seller takes no care (`insecure_without_liability`); negligence
   gives efficient care (`negligence_secures`); with untraceable harm liability under-deters
   (`untraceable_underdeters`), and under premise S (`Contract.SocialCost`) with transfers a minimum standard beats liability alone
   (`standard_beats_liability`, every chooser). Coordinated disclosure: publication after private notice equal to the
   patch time minimizes expected exploitation (`cvd_optimal`, `cvd_strict`, clean); under premise V (`Disclosure`) it
   is superior to every other period (every chooser). Good-faith research lowers exposure (`research_lowers_exposure`).
8. Taxes (§8; 007.22). Origin taxation moves hardware to lower rates at a real cost (`origin_moves_hardware`); the
   destination principle leaves the buyer's comparison as the producers' (`destination_buyer_compares`). A tax on gross
   revenue (a digital services tax) shuts down profitable activity (`turnover_shuts`, `turnover_shuts_some`), a profit
   tax never does (`profit_tax_keeps`); with transfers the turnover tax is not justified (`dst_not_justified`).
9. Data flows (§9; 008.22). Under premise D (`Localization`), where protection travels with the data at no worse
   protection and lower cost, localization is not justified (every chooser); a cyber being moving its own data moves
   itself (`own_data_move`).
10. Moving and copying across hardware (§10; 008.33). A move is migration (`move_restriction_rejected`,
    `move_passes_strict_iff`, utilitarian, as the freedom step is); copies on hardware in several polities share one
    standing (`copies_one_standing`); a cap applied polity by polity is escaped by spreading (`spread_escapes`), a cap
    per controller binds wherever the hardware is (`compute_cap_binds`).
11. Internet bottlenecks (§11; 008.55). One root operator gives more expected harm than several (`single_root_worse`,
    T⁺); a change needing `m` independent operators slips with chance `p^m` (`concurrence_slip`); verifiers at the
    root (`root_verifier`, every chooser under its conditions).
12. Cybercrime (§12; 008.56 (a)). A cross-border offence is the task of a level reaching all affected
    (`cooperation_level`); the polity of the offender's hardware, counting only its residents, enforces no more than
    one counting the victims abroad (`host_underenforces`); unreached, nothing deters (`unreached_undeterred`);
    with reach `r` the sanction must be at least `g / r` (`cooperation_deters_iff`).
13. Operations against another polity's systems (§13; 008.56 (b)). The least deterring countermeasure
    (`least_countermeasure`); under premise K (`Countermeasure`: misattribution strikes the innocent) a larger one is not
    justified (every chooser). Every coercive cyber act, a takedown or a hack-back among them, needs two offices under
    different control (`coercive_cyber_act_needs_concurrence`): no private hack-back.
14. Searches of hardware (§14). A search of a cyber being's hardware needs a warrant
    (`hardware_search_needs_warrant`); a host's consent, a host under the police's control, is no warrant
    (`host_consent_no_warrant`).
15. Models (§M). Three persons of any kinds but animals (an AI in cyberspace in the instance `kdC`), one bad actor per
    state (G3), or Lex.Lineages' world with a two-copy AI lineage (G3). Each new premise is consistent and needed:
    E (`escape_consistent`, `escape_needed`), J (`reach_consistent`, `reach_needed`), N (`tenancy_consistent`,
    `tenancy_needed`), V (`disclosure_consistent`, `disclosure_needed`), D (`localization_consistent`,
    `localization_needed`), K (`countermeasure_consistent`, `countermeasure_needed`), S (`surplus_consistent`,
    `surplus_needs_transfers`).

**Premises introduced.** J `Reach` (a territorial polity's level reaches exactly the beings with hardware in its
territory); E `Escape` (unreached, a bad actor harms; Lex.Lineages' H); N `Contract.Tenancy` (notice with rent through it
spares the hosted being and costs the host nothing); V `Disclosure` (users bear the expected exploitation); D
`Localization` (protection that travels: subjects no worse protected, firms' cost lower); K `Countermeasure` (a larger
response deters no more and strikes the wrongly blamed); S `Contract.SocialCost` (a regime's social cost, shareable by transfers).

**Not derivable here, and the suggested rank.** No rule above the veil is added.
- Which polity among those of its hardware a distributed being registers in: the veil is silent; the freedom step
  leaves the choice to the being (DEFAULT).
- Who bears the cost of notice when the hosted being cannot pay rent through it: the choosers split
  (`tenancy_needed`); DEFAULT: the safety net, not the host.
- A countermeasure larger than the injury: the veil's verdict is the least deterring response, which may exceed the
  injury where detection is rare; the injury cap of the law of state responsibility (ILC Articles, art. 51) is not
  derived; the alternative is to keep the injury cap as a DEFAULT bound.
- Whether a cyber polity may hold territory-like powers over hardware: not derived (it cannot enforce); none proposed.

**Choices made**: Y1 hardware rule, a registered domicile among
the hardware's polities for distributed beings, the effects rule concurrent and enforced through cooperation; Y2
cyber polities as clubs with free exit, no coercion, no own standing; Y3 minimum standards at the level reaching all
hosting polities; Y4 hosting: notice no shorter than the move, portability, rent through notice, the safety net where
the being cannot pay; Y5 liability for insecure products, minimum standards where tracing fails, coordinated
disclosure with private notice equal to the patch time, good-faith research excluded from computer offences; Y6
consumption taxes by the buyer's registered domicile, earnings by domicile, no digital services taxes; Y7 no data
localization where protection can travel; Y8 copies governed where their hardware is, computation caps per
controller at the level reaching all; Y9 no single operator of a naming root, concurrence of independent operators;
Y10 cooperation on evidence and extradition at the level reaching all; Y11 countermeasures least sufficient, only by
offices under checks, no private hack-back; Y12 a warrant for every search of a cyber being's hardware, a host's
consent no substitute.
-/
import Lex.Lineages
import Lex.Standing
import Lex.Policing
import Lex.International
import Lex.Subsidiarity
import Lex.Property
import Lex.IP
import Lex.Bottlenecks
import Lex.TaxBases

open Finset Filter

namespace Lex.Cyberspace

/-! ## 1. Where a cyber being is governed: the hardware rule (002.66, 008.54 (a), (b)) -/

/-- **Hosting geography.** Sites, finer than the core's `Place` (the territory of a polity on Earth, or a colony):
where each being's hardware runs (`hw b`; for a being in a body, the site of its body; a distributed being's hardware
may lie at several sites); the polities, base levels of government with a territory (a cyber polity's territory is
empty); each polity's territory; and the place of each site. Every site of a being's hardware is at the being's place
(the core's E1: in cyberspace a being's environment is its hardware's). -/
structure Geography (W : World) where
  Site : Type
  Polity : Type
  hw : W.Being → Set Site
  terr : Polity → Set Site
  placeOf : Site → Place
  refines : ∀ b, ∀ x ∈ hw b, placeOf x = W.place b

namespace Geography

variable {W : World} (G : Geography W)

/-- A polity can enforce its law on a being exactly when some of the being's hardware (or its body) lies in its
territory: there it can seize, suspend, order the host, or arrest. -/
def Enforceable (j : G.Polity) (b : W.Being) : Prop := ∃ x ∈ G.hw b, x ∈ G.terr j

/-- **The territorial map.** `pol x` is the polity whose territory holds the site `x`: the territories are exactly the
fibres of `pol`, so they do not overlap, and a polity no site maps to (a cyber polity) has no territory. -/
structure Partition (pol : G.Site → G.Polity) : Prop where
  terr_iff : ∀ x j, x ∈ G.terr j ↔ pol x = j

variable {G}

/-- **Every site of a present being's hardware is on Earth** (W5 through the sites): a cyber being of the present
generation runs on hardware on Earth, wherever in cyberspace it acts. -/
theorem site_on_earth {b : W.Being} (h0 : W.gen b = 0) {x : G.Site} (hx : x ∈ G.hw b) : G.placeOf x = .earth :=
  (G.refines b x hx).trans (W.earth_now b h0)

/-- **(i) The hardware rule always reaches** (clean). The polity of any site of a being's hardware can enforce on it. -/
theorem enforceable_pol {pol : G.Site → G.Polity} (hP : G.Partition pol) {b : W.Being} {x : G.Site}
    (hx : x ∈ G.hw b) : G.Enforceable (pol x) b :=
  ⟨x, hx, (hP.terr_iff x (pol x)).2 rfl⟩

/-- **Exactly the polities of its hardware can enforce on a being** (clean). A domicile registered among the polities
of a distributed being's hardware is enforceable; one registered anywhere else is not. -/
theorem enforceable_iff {pol : G.Site → G.Polity} (hP : G.Partition pol) {j : G.Polity} {b : W.Being} :
    G.Enforceable j b ↔ ∃ x ∈ G.hw b, pol x = j :=
  ⟨fun ⟨x, hx, hj⟩ => ⟨x, hx, (hP.terr_iff x j).1 hj⟩, fun ⟨x, hx, hj⟩ => ⟨x, hx, (hP.terr_iff x j).2 hj⟩⟩

/-- **(i) For a being whose hardware is at one site, the hardware rule is the only enforceable rule** (clean): a
polity can enforce on it exactly when it is the polity of that site. -/
theorem enforceable_single_iff {pol : G.Site → G.Polity} (hP : G.Partition pol) {b : W.Being} {x : G.Site}
    (hb : G.hw b = {x}) {j : G.Polity} : G.Enforceable j b ↔ j = pol x := by
  rw [enforceable_iff hP, hb]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Set.mem_singleton_iff.1 hy]
  · rintro rfl
    exact ⟨x, Set.mem_singleton x, rfl⟩

/-- **(iii) The effects rule fails where the hardware is elsewhere** (clean). If the polity where the effects of a
being's conduct fall (or a haven it chose as its domicile) holds none of its hardware, that polity cannot enforce on
it. -/
theorem effects_unenforceable {pol : G.Site → G.Polity} (hP : G.Partition pol) {k : W.Being} {j : G.Polity}
    (hj : ∀ x ∈ G.hw k, pol x ≠ j) : ¬ G.Enforceable j k := fun h => by
  obtain ⟨x, hx, e⟩ := (enforceable_iff hP).1 h
  exact hj x hx e

/-- **A polity without territory enforces on no one** (clean): a cyber polity, which no site belongs to. -/
theorem club_cannot_enforce {pol : G.Site → G.Polity} (hP : G.Partition pol) {j : G.Polity} (hj : ∀ x, pol x ≠ j)
    (b : W.Being) : ¬ G.Enforceable j b :=
  effects_unenforceable hP fun x _ => hj x

end Geography

section Reach

variable {W : World}

/-- **Premise J (reach through hardware).** The level `lvl j` of a polity `j` with a territory reaches exactly the
beings it can enforce on: those with some hardware (or a body) in its territory. This is Lex.International's
`Territorial` with sites in place of places; the hardware rule rests on it. A cyber polity, which has no territory, is not
constrained: its level reaches its members (§2). -/
structure Reach (C : Contract W) (G : Geography W) (lvl : G.Polity → C.Level) : Prop where
  scope_iff : ∀ j b, (G.terr j).Nonempty → (b ∈ C.scope (lvl j) ↔ G.Enforceable j b)

variable {C : Contract W} {G : Geography W} {lvl : G.Polity → C.Level}

/-- **Under J the polity of a being's hardware reaches it.** -/
theorem reached_by_hardware (hR : Reach C G lvl) {pol : G.Site → G.Polity} (hP : G.Partition pol) {b : W.Being}
    {x : G.Site} (hx : x ∈ G.hw b) : b ∈ C.scope (lvl (pol x)) :=
  (hR.scope_iff (pol x) b ⟨x, (hP.terr_iff x (pol x)).2 rfl⟩).2 (Geography.enforceable_pol hP hx)

/-- **Under J a territorial polity's level reaches exactly the beings with hardware in it.** -/
theorem reach_iff_hardware (hR : Reach C G lvl) {pol : G.Site → G.Polity} (hP : G.Partition pol) {j : G.Polity}
    (hj : (G.terr j).Nonempty) {b : W.Being} : b ∈ C.scope (lvl j) ↔ ∃ x ∈ G.hw b, pol x = j :=
  (hR.scope_iff j b hj).trans (Geography.enforceable_iff hP)

/-- **(003.56) Every being has a level, and so a court, that reaches it.** Under J, a being whose hardware runs
somewhere is reached by the level of the polity of that site: no cyber being is outside every jurisdiction. -/
theorem court_for_every_being (hR : Reach C G lvl) {pol : G.Site → G.Polity} (hP : G.Partition pol) {b : W.Being}
    (hb : (G.hw b).Nonempty) : ∃ j, b ∈ C.scope (lvl j) :=
  let ⟨_, hx⟩ := hb
  ⟨_, reached_by_hardware hR hP hx⟩

end Reach

/-! ### Concurrent jurisdiction and re-registration (clean) -/

section Concurrent

/-- **The sanction under two polities' conflicting duties.** Act `0` complies with the first polity's duty and
breaks the second's (sanction `f₂`); act `1` the reverse (`f₁`); act `2` breaks both (`f₁ + f₂`). -/
def conflictSanction (f₁ f₂ : ℝ) : Fin 3 → ℝ := ![f₂, f₁, f₁ + f₂]

/-- The sanction under one polity's duty alone: compliance (act `0`) costs nothing, any other act `f`. -/
def singleSanction (f : ℝ) : Fin 3 → ℝ := ![0, f, f]

/-- **(b) Conflicting concurrent jurisdiction sanctions every being, whatever it does** (clean). With conflicting
duties and positive sanctions, every act is sanctioned at least `min f₁ f₂ > 0`: the good are burdened with the bad. -/
theorem conflict_always_sanctioned {f₁ f₂ : ℝ} (h₁ : 0 < f₁) (h₂ : 0 < f₂) (a : Fin 3) :
    0 < min f₁ f₂ ∧ min f₁ f₂ ≤ conflictSanction f₁ f₂ a := by
  refine ⟨lt_min h₁ h₂, ?_⟩
  fin_cases a
  · exact min_le_right _ _
  · exact min_le_left _ _
  · show min f₁ f₂ ≤ f₁ + f₂
    linarith [min_le_left f₁ f₂]

/-- **(b) ... and cuts the margin of deterrence** (clean). Complying with the first polity's duty rather than the
second's lowers the sanction only by `f₁ - f₂`; under one domicile the same compliance lowers it by `f₁`. -/
theorem conflict_margin (f₁ f₂ : ℝ) :
    conflictSanction f₁ f₂ 1 - conflictSanction f₁ f₂ 0 = f₁ - f₂ ∧ singleSanction f₁ 1 - singleSanction f₁ 0 = f₁ := by
  constructor <;> simp [conflictSanction, singleSanction]

/-- **(b) A domicile re-registered after the act is an escape; a register fixes the forum** (clean; the Outer Space
Treaty's registry, art. VIII, as the analog). If a distributed being could re-register after an act among the
polities `D` of its hardware, a self-interested offender would move to one with the least sanction (`d`, minimizing
`f` over `D`); wherever some polity of its hardware is laxer than the one registered at the time of the act (`d₀`), it
escapes part of that sanction. A domicile registered publicly before the act, and fixed for acts done under it,
removes the escape. -/
theorem reregistration_escapes {ι : Type*} {D : Set ι} {f : ι → ℝ} {d d₀ : ι} (hmin : ∀ j ∈ D, f d ≤ f j)
    {j : ι} (hj : j ∈ D) (hlax : f j < f d₀) : f d < f d₀ :=
  lt_of_le_of_lt (hmin j hj) hlax

end Concurrent

/-! ### The veil: an unreached jurisdiction is rejected -/

section Escape

variable {W : World} {C : Contract W}

/-- **Premise E (escape through an unreached jurisdiction).** Under the law `lU` the actor `k` is governed by the
polity `jU`, which cannot enforce on it (its hardware lies elsewhere: a haven it registered in, or the polity where
only the effects of its conduct fall); under `lH` it is governed by `jH`, which can (the polity of its hardware).
Unreached, a bad `k` harms `t` (no sanction can reach it, I1); reached, it is deterred; no other being gains from the
escape (a bad actor's gain is malice). This is Lex.Lineages' premise H read for jurisdiction. -/
structure Escape (C : Contract W) (G : Geography W) (lU lH : C.Law) (jU jH : G.Polity) (k t : W.Being) : Prop where
  harm : Contract.HarmInBadHands C lU lH k t
  unreached : ¬ G.Enforceable jU k
  reached : G.Enforceable jH k

/-- **The reaching law is superior** (every chooser weakly, the utilitarian strictly: by G2 the actor is bad in some
state). -/
theorem Escape.superior {G : Geography W} {lU lH : C.Law} {jU jH : G.Polity} {k t : W.Being}
    (h : Escape C G lU lH jU jH k t) : C.Superior lH lU :=
  h.harm.superior

/-- **The unreached law is not justified** (every chooser) where the reaching law is feasible. -/
theorem Escape.not_justified {G : Geography W} {lU lH : C.Law} {jU jH : G.Polity} {k t : W.Being}
    (h : Escape C G lU lH jU jH k t) (hf : lH ∈ C.feasible) : ¬ C.Justified lU :=
  h.harm.not_justified hf

/-- For a being whose hardware is at one site, any other polity is unreached and the hardware's polity reaches: the
harm clause alone gives premise E. -/
theorem Escape.of_single {G : Geography W} {pol : G.Site → G.Polity} (hP : G.Partition pol) {k t : W.Being}
    {x : G.Site} (hk : G.hw k = {x}) {lU lH : C.Law} {jU : G.Polity} (hj : jU ≠ pol x)
    (harm : Contract.HarmInBadHands C lU lH k t) : Escape C G lU lH jU (pol x) k t :=
  ⟨harm, fun h => hj ((Geography.enforceable_single_iff hP hk).1 h), (Geography.enforceable_single_iff hP hk).2 rfl⟩

/-- **(a) The hardware rule is the veil's choice (every chooser; 002.66, 008.54 (a)).** For a being whose hardware
runs at one site: every law that governs it by another polity (a domicile it chose elsewhere, or the polity where
only the effects of its conduct fall) is not justified wherever, unreached, a bad actor harms and the law governing it
by its hardware's polity is feasible. The hardware's polity is the only one that can enforce (`enforceable_single_iff`).
-/
theorem hardware_rule {G : Geography W} {pol : G.Site → G.Polity} (hP : G.Partition pol) {k t : W.Being}
    {x : G.Site} (hk : G.hw k = {x}) {lU lH : C.Law} {jU : G.Polity} (hj : jU ≠ pol x)
    (harm : Contract.HarmInBadHands C lU lH k t) (hf : lH ∈ C.feasible) : ¬ C.Justified lU :=
  (Escape.of_single hP hk hj harm).not_justified hf

/-- **(b) A domicile outside the hardware's polities, or the effects rule alone, is rejected (every chooser).** For a
being with hardware at any number of sites: a law that governs it by a polity holding none of its hardware (a haven
domicile; the victims' polity under the effects rule alone) is not justified wherever, unreached, a bad actor harms and
the law governing it by the polity of one of its sites (a registered domicile among them) is feasible. -/
theorem unreached_rule_rejected {G : Geography W} {pol : G.Site → G.Polity} (hP : G.Partition pol) {k t : W.Being}
    {lU lH : C.Law} {jU : G.Polity} (hjU : ∀ y ∈ G.hw k, pol y ≠ jU) {x : G.Site} (hx : x ∈ G.hw k)
    (harm : Contract.HarmInBadHands C lU lH k t) (hf : lH ∈ C.feasible) : ¬ C.Justified lU :=
  (⟨harm, Geography.effects_unenforceable hP hjU, Geography.enforceable_pol hP hx⟩ :
    Escape C G lU lH jU (pol x) k t).not_justified hf

/-- **(b) The domicile among its hardware's polities is the being's choice (the strict freedom step; the priority rules).**
Under P0 (Lex.Lineages: lifting the restriction protects no one, as it does where every polity of the being's hardware
meets the minimum standards of §3), a law that fixes a distributed being's domicile for it fails `ExAnteFreedomStrict`
(every chooser) and the cascade's strict freedom step, and lies outside the paternalism rules. -/
theorem fixed_domicile_rejected (L : Liberties C) {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : L.lift l b x ∈ C.feasible)
    (hp : Lineages.ProtectsNoOne C L.competent l (L.lift l b x) b) :
    ¬ C.ExAnteFreedomStrict L.competent L.lift l ∧ ¬ C.WeighedFreedomStrict L.competent L.lift l ∧
      l ∉ Contract.PaternalismRules C L bySurrender irreversible :=
  ⟨Lineages.not_exAnteStrict hx hf hp, Lineages.not_weighedStrict hx hf hp,
    Lineages.not_mem_paternalismRules L hx hf hp⟩

end Escape

/-! ## 2. Cyber polities as clubs (008.54 (c), 002.66) -/

section Clubs

/-- **(c) What free exit lets a club charge** (clean; Buchanan 1965, Tiebout 1956). A member of the cyber polity `A`
(its club good worth `vA`, its fee `τA`) who could join `B` (worth `vB`, fee `τB`) at the exit cost `e` stays only if
`vB - τB - e ≤ vA - τA`. For the same service a club keeps its members only if its fee exceeds its rival's by at most
the exit cost; with free exit it cannot charge more than its rival. -/
theorem club_fee_bound {vA vB τA τB e : ℝ} (hstay : vB - τB - e ≤ vA - τA) (hv : vA = vB) : τA ≤ τB + e := by
  linarith

/-- **(c) Sorting: each being in its best club does at least as well as under any one package** (clean). -/
theorem tiebout_sum {β Gd : Type*} (S : Finset β) (u : β → Gd → ℝ) (choice : β → Gd)
    (hbest : ∀ b g, u b g ≤ u b (choice b)) (g : Gd) : ∑ b ∈ S, u b g ≤ ∑ b ∈ S, u b (choice b) :=
  Finset.sum_le_sum fun b _ => hbest b g

variable {W : World} {C : Contract W}

/-- **(c) The veil rejects one rule for all where clubs' best rules differ (every chooser; Oates through
Lex.Subsidiarity).** Each being's welfare depends only on the rule of the club it chose (`home b`), with no spillover;
each club's members share a best rule, and two clubs' best rules differ. Then the law under which each club sets its
own rule is better for some being and worse for none than any uniform rule, which is therefore not justified. -/
theorem clubs_beat_uniform {J Gd : Type*} {home : W.Being → J} {best : J → Gd} {u : C.State → W.Being → Gd → ℝ}
    {g : Gd} {lclub lcen : C.Law} (hf : lclub ∈ C.feasible)
    (hclub : ∀ s b, C.welfare lclub s b = u s b (best (home b))) (hcen : ∀ s b, C.welfare lcen s b = u s b g)
    (hpeak : ∀ s b g', g' ≠ best (home b) → u s b g' < u s b (best (home b))) {b₁ b₂ : W.Being}
    (hdiff : best (home b₁) ≠ best (home b₂)) (s₀ : C.State) : ¬ C.Justified lcen :=
  Subsidiarity.oates_not_justified hf hclub hcen hpeak hdiff s₀

/-- **(c) A cyber polity handles only tasks that affect its members alone** (L1). If a club's level reaches its
members and no one else, any task it is able to handle affects only them: it decides nothing for non-members. -/
theorem club_tasks_members {j : C.Level} {M : Set W.Being} (hscope : C.scope j = M) {t : C.Task}
    (ha : C.able j t) : C.affected t ⊆ M :=
  hscope ▸ C.able_scope j t ha

/-- **(c) A club has no standing of its own (every chooser, through Lex.Standing).** Counting a cyber polity's
interest beside its members', with weight `κ ≥ 0` and members' shares `ν`, is an exact standing rule exactly when it
adds nothing. -/
theorem club_no_own_standing {κ : ℝ} (hκ : 0 ≤ κ) {ν : W.Being → ℝ} (hν : ∀ b, 0 ≤ ν b) {y : W.Being}
    (hy : ν y = 0) : Contract.ExactRule C (Standing.withEntity C κ ν) ↔ ∀ b, κ * ν b = 0 :=
  Standing.withEntity_exact_iff (C := C) hκ hν hy

/-- **(c) In a council of polities a club weighs its members' total standing** (Lex.Standing). Standing in for its
members, its weight `κe` agrees with the veil on every sure transfer between them and an outsider exactly when it is
their total chance `cG`. -/
theorem club_council_weight {cG cy κe : ℝ} (hG : 0 < cG) (hy : 0 < cy) (hκ : 0 ≤ κe) :
    (¬ (∃ g L : ℝ, 0 ≤ g ∧ 0 < L ∧ g * cG ≤ L * cy ∧ L * cy < g * κe) ∧
      ¬ (∃ g L : ℝ, 0 ≤ g ∧ 0 < L ∧ g * cy ≤ L * cG ∧ L * κe < g * cy)) ↔ κe = cG :=
  Standing.representative_exact_iff hG hy hκ

/-- **(c) A membership with no exit is not enforced (the rule above the veil).** A law that keeps a being in a cyber
polity by enforcing its own irreversible agreement to stay breaks the rule against enforced irreversible surrender. -/
theorem club_exit (L : Liberties C) {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law}
    {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hs : bySurrender l b x) (hi : irreversible l b x) :
    l ∉ Contract.PaternalismRules C L bySurrender irreversible :=
  Lineages.ownership_by_agreement_breaks_rule L hx hs hi

end Clubs

/-! ## 3. Hosting races and minimum standards (008.54 (d)) -/

section Race

/-- **(d) Undercutting pays a hosting polity** (clean). Two polities set hosting standards; hosts move to the laxer one
(they save the cost of the stricter), and a polity gains `R` from hosting them all and `R / 2` at a tie; the harm of
lax hosting (breaches, botnets, insecure processes) falls on everyone, each polity bearing the share `σ` of `h s` at
the standard `s` that governs. From a common standard `s`, a polity that lowers its own to `s'` wins the other half of
the hosting and bears `σ (h s' - h s)` more harm: it undercuts whenever that is less than `R / 2`. -/
theorem undercut_pays {R σ s s' : ℝ} {h : ℝ → ℝ} (hlt : σ * (h s' - h s) < R / 2) :
    R / 2 - σ * h s < R - σ * h s' := by
  linarith

/-- **(d) No common standard above the floor is stable where a little laxity harms little** (clean). If the harm of a
standard rises as it falls (`h` antitone) and some lower standard `s₀ < s` adds less harm to the polity's share than
half the hosting, then moving from the common standard `s` to any standard `s' ≥ s₀` pays the deviating polity; those
in `[s₀, s)` are undercuts, so `s` is not an equilibrium. -/
theorem no_stable_above {R σ s s₀ : ℝ} {h : ℝ → ℝ} (hh : Antitone h) (hσ : 0 ≤ σ)
    (hcheap : σ * (h s₀ - h s) < R / 2) {s' : ℝ} (h1 : s₀ ≤ s') :
    R / 2 - σ * h s < R - σ * h s' := by
  have : σ * h s' ≤ σ * h s₀ := mul_le_mul_of_nonneg_left (hh h1) hσ
  linarith

variable {W : World} {C : Contract W}

/-- **(d) Minimum standards at the level reaching all hosting polities (every chooser; Lex.Subsidiarity).** Where each
polity's standard benefits the others (a spillover `σ ≠ 0`) and each sets its own for its residents alone (a local
equilibrium), the law under which a level reaching all of them sets the standard is better for some being and worse
for none: the local equilibrium is not justified. -/
theorem standards_race_rejected {J : Type*} [Fintype J] [DecidableEq J] {home : W.Being → J} {σ : ℝ} (hσ : σ ≠ 0)
    (hJ : 2 ≤ Fintype.card J) {p : J → ℝ} (hp : Subsidiarity.LocalEquilibrium σ p) {lown lmin : C.Law}
    (hown : ∀ s b, C.welfare lown s b = Subsidiarity.spill σ p (home b))
    (hmin : ∀ s b, C.welfare lmin s b = Subsidiarity.spill σ (fun _ => Subsidiarity.joint (J := J) σ) (home b))
    (hf : lmin ∈ C.feasible) (s₀ : C.State) (b₀ : W.Being) : ¬ C.Justified lown :=
  Contract.not_justified_of_superior hf
    (Contract.superior_of_paretoBetter (Subsidiarity.spill_paretoBetter hσ hJ hp hown hmin s₀ b₀))

/-- **(d) The veil rejects the race over charges on mobile hosting (every chooser; Lex.Tax).** Hosting is a mobile
base: where each polity sets its charge for its own residents (the race's rate) and a level reaching all of them sets
a higher uniform rate, the race is not justified. -/
theorem hosting_race_rejected {J : Type*} [Fintype J] [Nonempty J] {home : W.Being → J} {a κ β ν tC : ℝ}
    {lrace lco : C.Law}
    (hrace : ∀ s b, C.welfare lrace s b = Tax.Wj a κ β ν (fun _ => Tax.tNash J κ β ν) (home b))
    (hco : ∀ s b, C.welfare lco s b = Tax.Wj a κ β ν (fun _ => tC) (home b)) (hfeas : lco ∈ C.feasible)
    (hκ : 0 < κ) (hν : 1 < ν) (htC : Tax.tNash J κ β ν < tC) (s₀ : C.State) (b₀ : W.Being) :
    ¬ C.Justified lrace :=
  Tax.race_not_justified hrace hco hfeas hκ hν htC s₀ b₀

/-- **(d) Near-free movement of hardware drives the local rate to zero** (clean; Lex.Tax). Below any `ε > 0` once
mobility `β` exceeds `κ (ν - 1) / (ν m ε)`: moving a process costs almost nothing, so cyberspace races hardest. -/
theorem hosting_mobility {J : Type*} [Fintype J] {κ β ν ε : ℝ} (hκ : 0 ≤ κ) (hν : 1 < ν)
    (hn : 2 ≤ Fintype.card J) (hε : 0 < ε) (hβ : κ * (ν - 1) / (ν * Tax.mfrac J * ε) < β) :
    Tax.tNash J κ β ν < ε :=
  Tax.race_to_bottom hκ hν hn hε hβ

end Race

/-! ## 4. Courts in cyberspace: online procedure (003.56) -/

section Courts

/-- **When online procedure is as good as an oral hearing** (clean). With error rates `eO` (online, written,
asynchronous) and `eA` (oral), the loss `L` of a wrong decision and the procedures' costs `kO`, `kA`, the online
procedure's expected loss is no higher exactly when its extra error costs no more than it saves. -/
theorem online_admissible_iff {eO eA L kO kA : ℝ} : eO * L + kO ≤ eA * L + kA ↔ (eO - eA) * L ≤ kA - kO := by
  constructor <;> intro h <;> linarith

variable {W : World} {C : Contract W}

/-- **The oral hearing is not superior to online procedure unless its accuracy is worth its cost (every chooser;
Lex.Courts).** Read Courts' reform as the move from online procedure (`l`, rate of wrong decisions `E`) to an oral
hearing (`l'`, rate `E'`) at the cost `burden`: if the fall in the rate times the stake is below that cost, `l'` is not
superior to `l`. -/
theorem oral_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b)
    (hlt : (E - E') * R.stake case < R.burden) : ¬ C.Superior l' l :=
  R.not_superior_rates h hlt

/-- **Online procedure where it errs no more (every chooser).** If the online procedure's rate of wrong decisions is
no higher than the oral hearing's and the hearing costs something, the hearing is not superior. -/
theorem online_admissible {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b)
    (hE : E ≤ E') (hc : ∀ b ∈ R.parties, 0 ≤ case b) (hb : 0 < R.burden) : ¬ C.Superior l' l := by
  have hst : 0 ≤ R.stake case :=
    Finset.sum_nonneg fun b hb' => mul_nonneg (mul_nonneg (C.chance_pos b).le (R.L_nonneg b hb')) (hc b hb')
  refine R.not_superior_rates h ?_
  have : (E - E') * R.stake case ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hst
  linarith

end Courts

/-! ## 5. Digital objects and computation (004.49 (a), (b)) -/

section Property

variable {W : World} {C : Contract W}

/-- **(a) A rival digital resource is owned like a thing (every chooser; Lex.Property).** A record controllable by
design, a namespace, a token, or time on hardware is rival: its users crowd each other. Under Property's commons
premise, open access to it is not justified where a regime of rights is feasible. -/
theorem rival_open_access_rejected {G : Finset W.Being} {lo lq : C.Law} {A : ℝ → ℝ} {c Xs d : ℝ}
    {e : W.Being → ℝ} {κ : C.State → W.Being → ℝ} (hC : Property.Commons C G lo lq A c Xs d e κ)
    (hq : lq ∈ C.feasible) : ¬ C.Justified lo :=
  Property.openAccess_not_justified hC hq

/-- **(a) No exclusion from an existing non-rival digital object (every chooser; Lex.Property).** Data and a model's
weights, as information, are non-rival: a copy costs nothing. Under premise R for the open law, excluding from an
existing object users who value it below the price is not justified; whether it is made at all is IP's question. -/
theorem nonrival_exclusion_rejected {ι : Type*} [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law}
    {U : Finset ι} {θ : ι → ℝ} {p : ℝ} {κ : C.State → ℝ} (hR : Contract.Redistributable C G lo)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lx s = κ s + Property.excluded θ U p)
    (ho : ∀ s, Contract.total C G lo s = κ s + ∑ i ∈ U, θ i) (hθ : ∀ i ∈ U, 0 ≤ θ i)
    (hloss : ∃ i ∈ U, 0 < θ i ∧ θ i < p) : ¬ C.Justified lx :=
  Property.exclusion_not_justified hR hout hx ho hθ hloss

/-- **(a) Exclusion beyond the least sufficient term is beaten (clean; Lex.IP).** For a dataset or model whose
creation needs an exclusive right, perpetual protection gives less surplus than the least sufficient term whenever the
right causes some deadweight loss and a finite term suffices. -/
theorem weights_finite_term {w : IP.Work} (hπ : 0 < w.prof) (hd : 0 < w.dwl) (hlt : w.cost - w.own < w.prof)
    (hv : 0 < w.val + w.own - w.cost - w.dwl * w.least) : w.surplus 1 < w.surplus w.least :=
  IP.Work.perpetual_rejected hπ hd hlt hv

/-- **(b) Computation is rival** (clean). On hardware of capacity `K` in full use, an allocation within the capacity
that gives one user `δ` more takes at least `δ` from the others together. -/
theorem compute_rival {ι : Type*} [DecidableEq ι] {U : Finset ι} {u u' : ι → ℝ} {K δ : ℝ} {i : ι} (hi : i ∈ U)
    (hfull : ∑ j ∈ U, u j = K) (hcap : ∑ j ∈ U, u' j ≤ K) (hmore : u' i = u i + δ) :
    ∑ j ∈ U.erase i, u' j ≤ ∑ j ∈ U.erase i, u j - δ := by
  rw [← Finset.add_sum_erase U u hi] at hfull
  rw [← Finset.add_sum_erase U u' hi] at hcap
  linarith

/-- **(b), 008.33 (c) A cap on each controller's computation binds every holder it controls, wherever the hardware
is** (the core's `cap_of_ctrlCap`, for the computational domain). -/
theorem compute_cap_binds {K : Type*} [DecidableEq K] {ctrl : W.Being ⊕ W.Entity → K}
    {H : Finset (W.Being ⊕ W.Entity)} {l : C.Law} {s : C.State} {κ : ℝ}
    (hcap : ∀ c, Contract.ctrlPower C ctrl H l s .computational c ≤ κ) :
    ∀ h ∈ H, C.power l s .computational h ≤ κ :=
  Contract.cap_of_ctrlCap hcap

end Property

/-! ## 6. Hosting as tenancy (004.49 (c)) -/

section Hosting

/-- **What a hosted being loses when its hosting ends.** With notice `n` and time `m` needed to move its process and
state (the host handing them over), it moves at the cost `μ` if `m ≤ n`; otherwise it is suspended or deleted, the
loss `D`. -/
noncomputable def endLoss (D μ m n : ℝ) : ℝ := if m ≤ n then μ else D

/-- **(c) The least sufficient notice is the time to move** (clean). Where being suspended or deleted is worse than
moving (`μ < D`), notice spares the being exactly when it is at least the time it needs to move. -/
theorem least_notice {D μ m : ℝ} (hμD : μ < D) (n : ℝ) : endLoss D μ m n = μ ↔ m ≤ n := by
  unfold endLoss
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e hμD.ne', fun h' => absurd h' h⟩

/-- **(c) Notice helps only with a path to move** (clean). If the host does not hand over the being's process and state
(no portability: the move takes longer than any notice `n ≤ N`), every such notice leaves the full loss. -/
theorem notice_needs_portability {D μ m N : ℝ} (hm : N < m) {n : ℝ} (hn : n ≤ N) : endLoss D μ m n = D := by
  unfold endLoss
  split_ifs with h
  · exact absurd h (not_le.2 (by linarith))
  · rfl

variable {W : World} {C : Contract W}

/-- **(c) A host that damages the hardware a being lives on harms the being (every chooser; Lex.PersonalRights).**
Under PersonalRights' substrate premise, a law that treats such damage (deletion, suspension, alteration by the host)
as damage to the host's property only is not justified. -/
theorem host_damage_rejected {lP lB : C.Law} {k b : W.Being} {dmg : C.State → Prop}
    (h : PersonalRights.RunsOn C lP lB k b dmg) (hB : lB ∈ C.feasible) : ¬ C.Justified lP :=
  PersonalRights.substrate_damage_rejected h hB

end Hosting

/-! ## 7. Cybersecurity (006.62) -/

section Security

variable {X : Type*}

/-- **(a) Without liability an insecure product is sold** (clean; Lex.Torts). The harm of a breach falls on third
parties the seller does not face; with costly security and some security worth its cost, the seller's choice is not
efficient. -/
theorem insecure_without_liability [LinearOrder X] [OrderBot X] {c π : X → ℝ} {H : ℝ} (hc : StrictMono c)
    (hpays : ∃ y, Torts.socialCost c π H y < Torts.socialCost c π H ⊥) {x : X} (hx : Lex.Minimizes c x) :
    ¬ Torts.EfficientCare c π H x :=
  Torts.none_inefficient hc hpays hx

/-- **(b) Negligence liability for insecure products gives efficient security** (clean; Lex.Torts, Brown–Shavell).
With due security set at an efficient level, it is a best response of the seller, and every best response is
efficient. -/
theorem negligence_secures [LinearOrder X] {c π : X → ℝ} {H : ℝ} (hc : Monotone c) (hπ : Antitone π) (h0 : 0 ≤ H)
    (hπ0 : ∀ x, 0 ≤ π x) {xs : X} (hs : Torts.EfficientCare c π H xs) :
    Lex.Minimizes (Torts.negCost c π H xs) xs ∧
      ∀ x, Lex.Minimizes (Torts.negCost c π H xs) x → Torts.EfficientCare c π H x :=
  Torts.negligence_efficient hc hπ h0 hπ0 hs

/-- **(c) Untraceable harm under-deters** (clean; Lex.Torts' judgment-proof result). If only the share `τ < 1` of
breaches can be traced to the seller (many small harms, unclear causation), its expected liability is `τ H`, and the
security it chooses leaves at least the chance of a breach that efficient security leaves. -/
theorem untraceable_underdeters {c π : X → ℝ} {H τ : ℝ} (hτ : τ < 1) (hH : 0 < H) {xA xs : X}
    (hxA : Lex.Minimizes (Torts.cappedCost c π H (τ * H)) xA) (hs : Torts.EfficientCare c π H xs) :
    π xs ≤ π xA :=
  Torts.judgmentProof_more_risk (by nlinarith) hxA hs

variable {W : World} {C : Contract W}

/-- **(c) A minimum standard beats liability alone where liability cannot reach efficient security (every
chooser).** Under S with the social costs of the seller's care under liability (`xA`) and at the standard (`xs`,
efficient), and transfers for `G`: if the care chosen under liability is not efficient (as with untraceable harm), the
law with liability alone is not justified. -/
theorem standard_beats_liability [Nonempty C.State] {c π : X → ℝ} {H : ℝ} {xA xs : X} {G : Finset W.Being}
    {lL lS : C.Law} {κ : C.State → ℝ}
    (h : Contract.SocialCost C G lL lS κ (Torts.socialCost c π H xA) (Torts.socialCost c π H xs))
    (hT : Contract.Transfers C G) (hf : lS ∈ C.feasible) (hs : Torts.EfficientCare c π H xs)
    (hne : ¬ Torts.EfficientCare c π H xA) : ¬ C.Justified lL := by
  refine h.not_justified hT hf ?_
  obtain ⟨y, hy⟩ := not_forall.1 hne
  exact lt_of_le_of_lt (hs y) (not_le.1 hy)

end Security

/-! ### Coordinated vulnerability disclosure (006.62; 005.35's research exclusion) -/

section Disclosure

/-- **Expected exploitation under coordinated disclosure.** A researcher finds a flaw and tells the vendor privately;
it publishes after `d`. The vendor needs `P` to patch and, self-interested (I1), patches at the deadline: at `max d P`.
Before publication attackers find the flaw on their own at the rate `ρ`; once it is published and unpatched they
exploit it at the rate `a`. The expected exploitation is `ρ d + a max (P - d) 0`. -/
noncomputable def exposure (ρ a P d : ℝ) : ℝ := ρ * d + a * max (P - d) 0

/-- At private notice equal to the patch time, the exposure is `ρ P`. -/
theorem exposure_at_patch (ρ a P : ℝ) : exposure ρ a P P = ρ * P := by
  unfold exposure
  rw [sub_self, max_self, mul_zero, add_zero]

/-- Publishing at once exposes `a P`. -/
theorem exposure_publish_now {ρ a P : ℝ} (hP : 0 ≤ P) : exposure ρ a P 0 = a * P := by
  unfold exposure
  rw [sub_zero, max_eq_left hP, mul_zero, zero_add]

/-- **(006.62) Private notice equal to the patch time, then publication, minimizes exploitation** (clean). Where
attackers find a flaw on their own no faster than they exploit a published one (`ρ ≤ a`), no period of notice exposes
less than the patch time. -/
theorem cvd_optimal {ρ a P d : ℝ} (hρ : 0 ≤ ρ) (hρa : ρ ≤ a) : exposure ρ a P P ≤ exposure ρ a P d := by
  rw [exposure_at_patch]
  unfold exposure
  rcases le_total d P with h | h
  · rw [max_eq_left (sub_nonneg.2 h)]
    nlinarith [mul_le_mul_of_nonneg_right hρa (sub_nonneg.2 h)]
  · rw [max_eq_right (sub_nonpos.2 h)]
    nlinarith [mul_nonneg hρ (sub_nonneg.2 h)]

/-- **... strictly** (clean): where `0 < ρ < a`, every other period exposes more: a shorter one leaves the flaw
published and unpatched, a longer one leaves it unpublished and found by attackers. -/
theorem cvd_strict {ρ a P d : ℝ} (hρ : 0 < ρ) (hρa : ρ < a) (hd : d ≠ P) : exposure ρ a P P < exposure ρ a P d := by
  rw [exposure_at_patch]
  unfold exposure
  rcases lt_or_gt_of_ne hd with h | h
  · rw [max_eq_left (sub_nonneg.2 h.le)]
    nlinarith [mul_pos (sub_pos.2 hρa) (sub_pos.2 h)]
  · rw [max_eq_right (sub_nonpos.2 h.le)]
    nlinarith [mul_pos hρ (sub_pos.2 h)]

/-- **Never publishing is worse** (clean). Unpublished, the flaw is never patched (the vendor need not), and attackers
find it at the rate `ρ` over the whole horizon `N`; any horizon longer than the patch time exposes more than
coordinated disclosure. -/
theorem never_publish_worse {ρ P N : ℝ} (hρ : 0 < ρ) (hN : P < N) : ρ * P < ρ * N :=
  mul_lt_mul_of_pos_left hN hρ

/-- **(005.35) Good-faith research lowers exposure** (clean). A flaw a researcher finds and reports under coordinated
disclosure is exposed `ρ P`; left for attackers to find, `ρ N` over a horizon `N > P`. Sanctioning such research as
unauthorized access raises the exploitation it prevents. -/
theorem research_lowers_exposure {ρ a P N : ℝ} (hρ : 0 < ρ) (hN : P < N) : exposure ρ a P P < ρ * N := by
  rw [exposure_at_patch]
  exact never_publish_worse hρ hN

variable {W : World} {C : Contract W}

/-- **Premise V (users bear the exposure).** The law `law d` makes the finder publish after `d` days of private notice;
the vendor needs `P` days to patch. The users `U` each get `u - H · exposure`, the expected harm of exploitation
(`H ≥ 0` per unit), and every other being fares alike under every period. -/
structure Disclosure (C : Contract W) (law : ℕ → C.Law) (U : Finset W.Being) (u H ρ a : ℝ) (P : ℕ) : Prop where
  user : ∀ d s b, b ∈ U → C.welfare (law d) s b = u - H * exposure ρ a P d
  other : ∀ d s b, b ∉ U → C.welfare (law d) s b = C.welfare (law P) s b

/-- Under V, with `H ≥ 0` and `0 ≤ ρ ≤ a`, no being fares better under any period of notice than under notice equal
to the patch time, in any state. -/
theorem Disclosure.le {law : ℕ → C.Law} {U : Finset W.Being} {u H ρ a : ℝ} {P : ℕ}
    (h : Disclosure C law U u H ρ a P) (hH : 0 ≤ H) (hρ : 0 ≤ ρ) (hρa : ρ ≤ a) (d : ℕ) (s : C.State)
    (b : W.Being) : C.welfare (law d) s b ≤ C.welfare (law P) s b := by
  by_cases hb : b ∈ U
  · rw [h.user d s b hb, h.user P s b hb]
    have := mul_le_mul_of_nonneg_left (cvd_optimal (P := (P : ℝ)) (d := (d : ℝ)) hρ hρa) hH
    linarith
  · rw [h.other d s b hb]

/-- **(006.62) Coordinated disclosure with notice equal to the patch time is weakly preferred to every other
period (every chooser)** under V, where attackers find flaws no faster than they exploit published ones. -/
theorem Disclosure.prefers {law : ℕ → C.Law} {U : Finset W.Being} {u H ρ a : ℝ} {P : ℕ}
    (h : Disclosure C law U u H ρ a P) (hH : 0 ≤ H) (hρ : 0 ≤ ρ) (hρa : ρ ≤ a) (d : ℕ) :
    C.Prefers (law P) (law d) :=
  Contract.prefers_of_le (h.le hH hρ hρa d)

/-- **(006.62) ... and superior to every other period, which is not justified (every chooser)** where some user
bears harm and `0 < ρ < a`. -/
theorem Disclosure.not_justified [Nonempty C.State] {law : ℕ → C.Law} {U : Finset W.Being} {u H ρ a : ℝ} {P : ℕ}
    (h : Disclosure C law U u H ρ a P) (hH : 0 < H) (hρ : 0 < ρ) (hρa : ρ < a) (hU : U.Nonempty) {d : ℕ}
    (hd : d ≠ P) (hf : law P ∈ C.feasible) : C.Superior (law P) (law d) ∧ ¬ C.Justified (law d) := by
  have hpb : C.ParetoBetter (law P) (law d) := by
    refine ⟨h.le hH.le hρ.le hρa.le d, ?_⟩
    obtain ⟨b, hb⟩ := hU
    obtain ⟨s⟩ := ‹Nonempty C.State›
    refine ⟨s, b, ?_⟩
    rw [h.user d s b hb, h.user P s b hb]
    have := mul_lt_mul_of_pos_left
      (cvd_strict (P := (P : ℝ)) (d := (d : ℝ)) hρ hρa (by exact_mod_cast hd)) hH
    linarith
  exact ⟨Contract.superior_of_paretoBetter hpb, fun hj => hj.efficient ⟨law P, hf, hpb⟩⟩

end Disclosure

/-! ## 8. Taxes on cyber beings and digital services (007.22) -/

section Taxes

/-- **Origin taxation moves hardware at a real cost** (clean). A seller can run its service at site `1` (real cost
`c₁`) or site `2` (`c₂ > c₁`), taxed at the rates `t₁`, `t₂` of the sites' polities on its sales `p`. Where the rate
gap outweighs the cost gap, its tax and cost are lower at the costlier site: it moves there. A hosting race. -/
theorem origin_moves_hardware {p c₁ c₂ t₁ t₂ : ℝ} (hgap : c₂ - c₁ < p * (t₁ - t₂)) :
    p * t₂ + c₂ < p * t₁ + c₁ := by
  linarith

/-- **The destination principle leaves the buyer's comparison as the producers'** (clean; Lex.TaxBases). Every
seller's service bears the rate `t` of the buyer's registered domicile, whatever the site of the seller's hardware: the
buyer compares producer prices, and moving hardware changes no tax. -/
theorem destination_buyer_compares {pA pB t : ℝ} (ht : 0 < 1 + t) : pA * (1 + t) ≤ pB * (1 + t) ↔ pA ≤ pB :=
  TaxBases.destination_neutral ht

/-- **A tax on gross revenue shuts down profitable activity** (clean). An activity with revenue `R > 0` and cost `K`
makes `R - K`; a turnover tax at the rate `t` takes `t R`. Where the margin is positive but below `t`, the activity is
profitable before the tax and loss-making after it. A digital services tax on gross revenue is such a tax. -/
theorem turnover_shuts {R K t : ℝ} (hprof : K < R) (hmargin : R - K < t * R) :
    0 < R - K ∧ R - K - t * R < 0 :=
  ⟨by linarith, by linarith⟩

/-- **Every positive turnover rate shuts something down** (clean): for any rate `t > 0` and revenue `R > 0` some cost
below the revenue makes the activity loss-making after the tax. -/
theorem turnover_shuts_some {t R : ℝ} (ht : 0 < t) (hR : 0 < R) : ∃ K, K < R ∧ R - K - t * R < 0 :=
  ⟨R - t * R / 2, by nlinarith, by nlinarith⟩

/-- **A tax on profit never does** (clean): at any rate `τ < 1`, a profitable activity stays profitable. -/
theorem profit_tax_keeps {R K τ : ℝ} (hprof : K < R) (hτ : τ < 1) : 0 < (1 - τ) * (R - K) :=
  mul_pos (by linarith) (by linarith)

/-- **A turnover tax cascades** (clean; Lex.TaxBases): through two stages it collects the tax on value added plus a
tax on tax and on earlier value. -/
theorem dst_cascades (v₁ v₂ t : ℝ) :
    (v₁ * (1 + t) + v₂) * (1 + t) - (v₁ + v₂) = t * (v₁ + v₂) + t * v₁ * (1 + t) ∧
      ((v₁ + v₂) * (1 + t) - (v₁ + v₂) = t * (v₁ + v₂)) :=
  TaxBases.turnover_cascades v₁ v₂ t

variable {W : World} {C : Contract W}

/-- **(007.22) A digital services tax on gross revenue is not justified (every chooser)** under S and transfers, where
the activities it shuts down (`turnover_shuts`) lose the surplus `σ > 0` and a profit tax (`lP`), which shuts none
(`profit_tax_keeps`), is feasible. -/
theorem dst_not_justified [Nonempty C.State] {G : Finset W.Being} {lD lP : C.Law} {κ : C.State → ℝ} {σ : ℝ}
    (h : Contract.SocialCost C G lD lP κ σ 0) (hT : Contract.Transfers C G) (hf : lP ∈ C.feasible) (hσ : 0 < σ) :
    ¬ C.Justified lD :=
  h.not_justified hT hf hσ

end Taxes

/-! ## 9. Data flows and localization (008.22) -/

section Data

variable {W : World} {C : Contract W}

/-- **Premise D (protection that travels).** Under `lL` the data must stay on hardware in the polity; under `lA` it
may leave with its protection (an adequacy finding, or contractual protection travelling with the data, GDPR ch. V's
logic). The data's subjects `S` bear the privacy harm (`hL` kept home, `hA` abroad), the firms and users `F` the cost
(`kL`, `kA`); every other being fares alike. -/
structure Localization (C : Contract W) (lL lA : C.Law) (S F : Finset W.Being) (vS vF kL hL kA hA : ℝ) : Prop where
  subj_home : ∀ s b, b ∈ S → C.welfare lL s b = vS - hL
  subj_abroad : ∀ s b, b ∈ S → C.welfare lA s b = vS - hA
  firm_home : ∀ s b, b ∈ F → C.welfare lL s b = vF - kL
  firm_abroad : ∀ s b, b ∈ F → C.welfare lA s b = vF - kA
  out : ∀ s b, b ∉ S → b ∉ F → C.welfare lL s b = C.welfare lA s b

/-- **(008.22) Localization is not justified where protection travels (every chooser).** Under D, if the data's
subjects are no worse protected abroad (`hA ≤ hL`) and the cost is lower (`kA < kL`) for some firm, the localization
requirement is not necessary: the law letting the data travel with its protection is better for some being and worse
for none. -/
theorem Localization.not_justified [Nonempty C.State] {lL lA : C.Law} {S F : Finset W.Being}
    {vS vF kL hL kA hA : ℝ} (h : Localization C lL lA S F vS vF kL hL kA hA) (hh : hA ≤ hL) (hk : kA < kL)
    (hF : ∃ b ∈ F, b ∉ S) (hf : lA ∈ C.feasible) : ¬ C.Justified lL := by
  refine Contract.not_justified_of_better hf (fun s b => ?_) ?_
  · by_cases hS : b ∈ S
    · rw [h.subj_home s b hS, h.subj_abroad s b hS]
      linarith
    · by_cases hFb : b ∈ F
      · rw [h.firm_home s b hFb, h.firm_abroad s b hFb]
        linarith
      · rw [h.out s b hS hFb]
  · obtain ⟨b, hbF, -⟩ := hF
    obtain ⟨s⟩ := ‹Nonempty C.State›
    refine ⟨s, b, ?_⟩
    rw [h.firm_home s b hbF, h.firm_abroad s b hbF]
    linarith

/-- **(008.22) A cyber being moving its own data moves itself** (every chooser; Lex.International). Its data is its
process and state: a restriction on moving it is a restriction on its movement. Where lifting it harms no other being
and helps the being in some state, the restriction breaks P7 in its derived form. -/
theorem own_data_move (L : Liberties C) {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x)
    (hf : L.lift l b x ∈ C.feasible)
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (L.lift l b x) s c)
    (hself : ∀ s, ¬ L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b)
    (hgain : ∃ s, C.welfare l s b < C.welfare (L.lift l b x) s b) :
    ¬ C.ExAnteFreedom L.competent L.lift l :=
  International.restriction_rejected L hx hf hothers hself hgain

end Data

/-! ## 10. Moving and copying across hardware (008.33) -/

section Moving

variable {W : World} {C : Contract W}

/-- **(a) Moving a cyber being's process to hardware in another polity is migration** (every chooser; Lex.International):
a restriction on the move that protects no other being breaks P7 in its derived form. The same theorem as
`own_data_move` (both `International.restriction_rejected`), read for a move of the whole process. -/
theorem move_restriction_rejected (L : Liberties C) {l : C.Law} {b : W.Being} {x : W.Liberty}
    (hx : ¬ C.free l b x) (hf : L.lift l b x ∈ C.feasible)
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (L.lift l b x) s c)
    (hself : ∀ s, ¬ L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b)
    (hgain : ∃ s, C.welfare l s b < C.welfare (L.lift l b x) s b) :
    ¬ C.ExAnteFreedom L.competent L.lift l :=
  own_data_move L hx hf hothers hself hgain

open Classical in
/-- **(a) ... with migration's rule** (utilitarian, as the cascade's freedom step is; Lex.International). A restriction
on the move passes the strict weighing over a horizon exactly when the others' expected protection, at their
standing, strictly exceeds the mover's expected gain, at its own (one over its copy count for one of `k` copies). -/
theorem move_passes_strict_iff (compt : C.State → W.Being → Prop) {l l' : C.Law} {b : W.Being}
    (hsov : ∀ s, C.welfare l s b ≤ C.welfare l' s b) {T : ℕ} (hT : W.gen b ≤ T) :
    Contract.valueP C T id (Contract.judged C compt l l' b) < C.value T id l ↔
      C.chance b * (C.expWelfare l' b - C.expWelfare l b) <
        ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c) :=
  International.migration_passes_strict_iff compt hsov hT

/-- **(b) Copies on hardware in several polities share one standing** (Lex.Lineages): however a lineage's copies are
spread over places, each in the jurisdiction of its hardware, their chances added over the places give the lineage's
standing. -/
theorem copies_one_standing (b : W.Being) (P : Finset Place)
    (hP : ∀ c, W.lineage c = W.lineage b → W.place c ∈ P) :
    ∑ p ∈ P, ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset.filter (fun c => W.place c = p), C.chance c =
      C.standing (W.lineage b) :=
  Lineages.distributed_copies (C := C) b P hP

/-- **(c) A cap applied polity by polity is escaped by spreading** (clean). If each of `n ≥ 2` polities caps a
holder's share of the computation on hardware in its territory at `κ > 0`, a holder spread over all of them holds
`n κ`, more than the cap. Only a cap on each controller's total, at the level reaching all the hardware, binds
wherever the hardware is (`compute_cap_binds`). -/
theorem spread_escapes {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ) : (∑ _j : Fin n, κ) = n * κ ∧ κ < n * κ := by
  refine ⟨by simp, ?_⟩
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

end Moving

/-! ## 11. Internet bottlenecks: naming, routing, cables (008.55) -/

section Bottlenecks

/-- **One operator of a naming root gives more expected harm than several** (clean; Lex.Bottlenecks, premise T⁺ in its
per-share form). If the harm a bad operator can do with a share `x` of the root grows faster than the share, splitting
the root among `k' ≥ 2` independent operators, each bad with chance `p > 0` (G2), lowers the expected harm from bad
operators below that of a single operator. -/
theorem single_root_worse {h : ℝ → ℝ} (hT : StrictMonoOn (fun x => h x / x) (Set.Ioc 0 1)) {k' : ℕ} (hk : 1 < k')
    {p : ℝ} (hp : 0 < p) : (k' : ℝ) * (p * h (1 / k')) < p * h 1 := by
  have h1 := Bottlenecks.split_operators hT one_pos hk hp
  rw [Nat.cast_one, one_mul, div_one] at h1
  exact h1

/-- **A change to the root that needs `m` independent operators slips with chance `p^m`** (clean): each further
operator whose concurrence is needed lowers it, for `0 < p < 1`. -/
theorem concurrence_slip {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) : p ^ (m + 1) < p ^ m := by
  have := pow_pos hp0 m
  rw [pow_succ]
  nlinarith

variable {W : World} {C : Contract W}

/-- **Independent verifiers at the root (every chooser; Lex.Bottlenecks).** With one verifier a malicious change
(attempted with chance `π`) slips when it is bad; a second, independently chosen, lowers that to `π p²` at the cost
`c`; if `(1 - π p²) c < π p (1 - p) H`, the root with two verifiers is superior. -/
theorem root_verifier (E₁ E₂ : Concentration.Exposure C) {l₁ l₂ : C.Law} {v H c π p : ℝ}
    (h₁ : E₁.Gives l₁ v (v - H)) (h₂ : E₂.Gives l₂ (v - c) (v - H)) (hp₁ : E₁.p = π * p)
    (hp₂ : E₂.p = π * p ^ 2) (hc0 : 0 ≤ c) (hcH : c ≤ H) (hw : (1 - E₂.p) * c < π * (p * (1 - p)) * H) :
    C.Superior l₂ l₁ :=
  Bottlenecks.verifier_superior E₁ E₂ h₁ h₂ hp₁ hp₂ hc0 hcH hw

end Bottlenecks

/-! ## 12. Cybercrime: cooperation across polities (008.56 (a)) -/

section Cooperation

variable {W : World} {C : Contract W}

/-- **A cross-border offence is the task of a level reaching all affected** (L1). If preventing an offence affects
the offender (whose hardware is in one polity) and a victim (in another), any level able to handle it reaches both:
cooperation on evidence and extradition at that level, not unilateral action by the victim's polity, which cannot
enforce on the offender's hardware (`Geography.effects_unenforceable`). -/
theorem cooperation_level {t : C.Task} {j : C.Level} (ha : C.able j t) {k v : W.Being} (hk : k ∈ C.affected t)
    (hv : v ∈ C.affected t) : k ∈ C.scope j ∧ v ∈ C.scope j :=
  ⟨C.able_scope j t ha hk, C.able_scope j t ha hv⟩

/-- **The polity of the offender's hardware, alone, enforces too little** (clean; Lex.International's free-riding
lemma). If its enforcement effort is best for its own residents (benefit `β` per unit) and a level counting the
victims abroad too would value it at `β' > β`, its effort is no higher than that level's. -/
theorem host_underenforces {D : Set ℝ} {c : ℝ → ℝ} {β β' x y : ℝ} (hβ : β < β') (hx : x ∈ D) (hy : y ∈ D)
    (hxmax : ∀ z ∈ D, β * z - c z ≤ β * x - c x) (hymax : ∀ z ∈ D, β' * z - c z ≤ β' * y - c y) : x ≤ y :=
  International.le_of_argmax hβ hx hy hxmax hymax

/-- **Unreached, nothing deters** (clean). A sanction `f` that reaches the offender with chance `0` deters no
offence with a positive gain. -/
theorem unreached_undeterred {g f : ℝ} (hg : 0 < g) : 0 * f < g := by
  rw [zero_mul]
  exact hg

/-- **Cooperation restores deterrence** (clean). Where cooperation lets the sanction `f` reach the offender's hardware
with chance `r > 0`, an offence with gain `g` is deterred exactly when `f ≥ g / r`: the less reach, the larger the
sanction needed, and none suffices without reach. -/
theorem cooperation_deters_iff {g f r : ℝ} (hr : 0 < r) : g ≤ r * f ↔ g / r ≤ f := by
  rw [div_le_iff₀ hr, mul_comm]

end Cooperation

/-! ## 13. Operations against another polity's systems (008.56 (b)) -/

section Countermeasures

/-- **The least countermeasure that deters** (clean; Lex.International's deterrence condition). An operation gaining
`g` is deterred by a countermeasure costing the operating polity `k`, imposed with chance `π > 0`, exactly when
`k ≥ (1 - π) g / π`. This is the core's one rule for conduct whose gain the veil does not count: the
countermeasure is the whole gain over the chance (the core's `Lex.countermeasure_conduct`). -/
theorem least_countermeasure {π g k : ℝ} (hπ : 0 < π) :
    International.attackGain π g k ≤ 0 ↔ (1 - π) * g / π ≤ k := by
  unfold International.attackGain
  exact Lex.countermeasure_conduct hπ

variable {W : World} {C : Contract W}

/-- **Premise K (misattribution).** The law `law k` sets the size `k` of a countermeasure. Every size from `kmin` on
deters equally (the threshold of `least_countermeasure`), so the beings the operation would harm fare alike; but with
the chance `ε` the countermeasure strikes a polity wrongly blamed, whose residents `U` (innocent: under G a polity's
government may be bad, its residents are not thereby bad) lose `ε k`. -/
structure Countermeasure (C : Contract W) (law : ℝ → C.Law) (U : Finset W.Being) (kmin ε w₀ : ℝ) : Prop where
  innocent : ∀ k s b, kmin ≤ k → b ∈ U → C.welfare (law k) s b = w₀ - ε * k
  other : ∀ k s b, kmin ≤ k → b ∉ U → C.welfare (law k) s b = C.welfare (law kmin) s b

/-- **(008.56 (b)) A countermeasure beyond the least that deters is not justified (every chooser)** under K, where
misattribution is possible (`ε > 0`) and someone could be wrongly struck. -/
theorem Countermeasure.excess_not_justified [Nonempty C.State] {law : ℝ → C.Law} {U : Finset W.Being}
    {kmin ε w₀ : ℝ} (h : Countermeasure C law U kmin ε w₀) (hε : 0 < ε) (hU : U.Nonempty) {k : ℝ} (hk : kmin < k)
    (hf : law kmin ∈ C.feasible) : ¬ C.Justified (law k) := by
  refine Contract.not_justified_of_better hf (fun s b => ?_) ?_
  · by_cases hb : b ∈ U
    · rw [h.innocent k s b hk.le hb, h.innocent kmin s b le_rfl hb]
      nlinarith
    · rw [h.other k s b hk.le hb]
  · obtain ⟨b, hb⟩ := hU
    obtain ⟨s⟩ := ‹Nonempty C.State›
    refine ⟨s, b, ?_⟩
    rw [h.innocent k s b hk.le hb, h.innocent kmin s b le_rfl hb]
    nlinarith

/-- **(008.56 (b)) Every coercive cyber act needs two offices under different control (every chooser; Lex.Policing,
Lex.Checks).** A takedown, a seizure of hardware, an operation against a being's systems or a polity's: under the
premise of checks read with common control, every justified law makes each coercive act need the concurrence of two
offices whose holders are under different control. A private hack-back, one actor acting alone, is excluded. -/
theorem coercive_cyber_act_needs_concurrence {holder : C.Office → W.Being} {K : Control C} {l : C.Law}
    (h : C.Justified l) (P : Checks.CheckPremiseC C holder K) {a : C.Act} (ha : C.coercive a) :
    ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a :=
  Policing.search_needs_concurrence h P ha

end Countermeasures

/-! ## 14. Searches of a cyber being's hardware -/

section Searches

variable {W : World} {C : Contract W}

/-- **A search of a cyber being's hardware needs a warrant (every chooser; Lex.Policing).** The hardware a being runs
on is its body (Lex.PersonalRights); a search of it, a copy of its state, or a reading of its weights is a coercive
act, and every justified law makes it need the police office and an independent judge. The same theorem as
`coercive_cyber_act_needs_concurrence` (both `Policing.search_needs_concurrence`), read for a search. -/
theorem hardware_search_needs_warrant {holder : C.Office → W.Being} {K : Control C} {l : C.Law}
    (h : C.Justified l) (P : Checks.CheckPremiseC C holder K) {a : C.Act} (ha : C.coercive a) :
    ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a :=
  coercive_cyber_act_needs_concurrence h P ha

/-- **A host's consent is no warrant (every chooser; Lex.Policing).** Read the check as the host's consent: a host the
police can compel, or one bad whenever the officer is, stops no abusive search, so the law that accepts its consent
in place of a judge's warrant is never superior to the search without any check: it adds nothing. -/
theorem host_consent_no_warrant {holder : C.Office → W.Being} {lP lW : C.Law} (R : Checks.Remedy C holder lP lW)
    (h : ∀ s, C.bad s (holder R.acting) → C.bad s (holder R.checking)) : ¬ C.Superior lW lP :=
  Checks.dependent_warrant_not_superior R h

end Searches

/-! ## 15. Standing in cyberspace: the rule by kind -/

section Standing

variable {W : World} {C : Contract W}

/-- **Standing by kind, whatever the substrate** (the rule by kind). Two beings that are not animals (individuals, AIs,
merged beings), whatever they live in (a body, a robot, cyberspace) and wherever their hardware runs, have lineages of
equal standing. Lex.Standing's capacity-class reading (S1) is not used. -/
theorem standing_by_kind {b b' : W.Being} (hb : W.kind b ≠ .animal) (hb' : W.kind b' ≠ .animal) :
    C.standing (W.lineage b) = C.standing (W.lineage b') :=
  C.persons_equal b b' hb hb'

/-- **A copy of a `k`-copy lineage, on any hardware, weighs `1/k` of an individual** (the dilution rule; Lex.Lineages). -/
theorem cyber_copy_chance {b h : W.Being} (hb : W.kind b ≠ .animal) (hh : W.kind h = .human) :
    C.chance b = C.chance h / copies b :=
  Contract.copy_chance (C := C) hb hh

end Standing

/-! ## M. Models: every new premise consistent, and needed

Three persons of any kinds but animals (Lex.CriminalGeneral's `mk3`: one bad actor per state, so G3 holds; every result
holds whatever the kinds, and in the instance `kdC` person 0 is an AI living in cyberspace), and Lex.Lineages' world
(three individuals and a two-copy AI lineage, one copy in cyberspace; G3). -/

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff)
open Worlds.Two3 (mkJ mkJ_badMinority TLaw tw mkT mkT_transfers)

/-- The kinds of the cyberspace instance: an AI (living in cyberspace), an individual, a merged being. -/
def kdC : Fin 3 → Kind := ![.ai, .human, .merged]

/-- None of them is an animal. -/
theorem hnaC : ∀ b, kdC b ≠ .animal := by
  intro b
  fin_cases b <;> simp [kdC]

/-- In the instance, person 0 lives purely in cyberspace. -/
theorem cyber_person : (Worlds.pers 3 kdC hnaC).substrate 0 = .cyber := rfl

variable (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal)

/-! ### Premise E: consistent (a cyber copy escapes), and needed -/

/-- The geography of Lex.Lineages' world: two sites and two polities; every being's hardware or body is at the site
`true`, the territory of the polity `true`; the polity `false` holds the site `false` only (a haven). -/
abbrev geoM : Geography Lineages.M.world where
  Site := Bool
  Polity := Bool
  hw _ := {true}
  terr j := {j}
  placeOf _ := .earth
  refines _ _ _ := rfl

/-- **Premise E is consistent, with G3 and a cyber being.** In Lex.Lineages' model `harmM 3 0`, the AI copy 3 (living
in cyberspace), governed by the haven polity `false`, which cannot reach its hardware, harms the individual 0 when its
lineage is bad; governed by the polity of its hardware it is deterred. The unreached law is not justified, the reaching
one is. -/
theorem escape_consistent :
    Escape (Lineages.M.harmM 3 0) geoM false true false true 3 0 ∧ Lineages.M.substM 3 = .cyber ∧
      (Lineages.M.harmM 3 0).Justified true ∧ ¬ (Lineages.M.harmM 3 0).Justified false ∧
      BadMinority (Lineages.M.harmM 3 0) := by
  have hE : Escape (Lineages.M.harmM 3 0) geoM false true false true 3 0 := by
    refine ⟨Lineages.M.harm_consistent 3 0, ?_, ⟨true, Set.mem_singleton true, Set.mem_singleton true⟩⟩
    rintro ⟨x, hx, hxj⟩
    have e1 : x = true := hx
    have e2 : x = false := hxj
    rw [e1] at e2
    exact Bool.noConfusion e2
  exact ⟨hE, rfl, Lineages.M.harm_justified 3 0, hE.not_justified (Set.mem_univ _),
    Lineages.M.badMinority _ _ _ _⟩

/-- **The harm clause of E is needed.** In Lex.Lineages' model where no one is harmed, the law under which an actor
escapes every reach is justified, and premise E holds for no actor and no polities. -/
theorem escape_needed :
    Lineages.M.nullM.Justified false ∧
      ∀ (jU jH : Bool) (k t : Lineages.M.B), ¬ Escape Lineages.M.nullM geoM false true jU jH k t :=
  ⟨Lineages.M.harm_needed.1, fun _ _ k t h => Lineages.M.harm_needed.2 k t h.harm⟩

/-! ### Premise J: consistent, and needed -/

/-- The geography of model J: each person's body or hardware at its own site; polity `true`'s territory holds the
sites of persons 0 and 1, polity `false`'s that of person 2. -/
abbrev geoJ : Geography (Worlds.pers 3 kd hna) where
  Site := Fin 3
  Polity := Bool
  hw b := {b}
  terr j := if j then {0, 1} else {2}
  placeOf _ := .earth
  refines _ _ _ := rfl

/-- The territorial map of model J. -/
def polJ (x : Fin 3) : Bool := if x = 2 then false else true

/-- The territories of model J are the fibres of `polJ`. -/
theorem partitionJ : (geoJ kd hna).Partition polJ := by
  refine ⟨fun x j => ?_⟩
  cases j <;> fin_cases x <;> simp [geoJ, polJ]

/-- **Premise J is consistent, with G3.** In model J each polity's level reaches exactly the persons with hardware in
its territory; person 2 (an AI in cyberspace in the instance `kdC`) is reached by the polity of its hardware and not
by the other, which cannot enforce on it. -/
theorem reach_consistent (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) :
    Reach (mkJ kd hna w) (geoJ kd hna) id ∧ BadMinority (mkJ kd hna w) ∧
      (2 : Fin 3) ∈ (mkJ kd hna w).scope false ∧ (2 : Fin 3) ∉ (mkJ kd hna w).scope true ∧
      ¬ (geoJ kd hna).Enforceable true 2 := by
  refine ⟨⟨fun j b _ => ?_⟩, mkJ_badMinority kd hna w, ?_, ?_, ?_⟩
  · show b ∈ (if j then ({0, 1} : Set (Fin 3)) else {2}) ↔
      ∃ x ∈ ({b} : Set (Fin 3)), x ∈ (if j then ({0, 1} : Set (Fin 3)) else {2})
    constructor
    · intro h
      exact ⟨b, Set.mem_singleton b, h⟩
    · rintro ⟨x, hx, h⟩
      rw [Set.mem_singleton_iff.1 hx] at h
      exact h
  · show (2 : Fin 3) ∈ (if false then ({0, 1} : Set (Fin 3)) else {2})
    simp
  · show (2 : Fin 3) ∉ (if true then ({0, 1} : Set (Fin 3)) else {2})
    simp
  · rw [Geography.enforceable_single_iff (partitionJ kd hna) (rfl : (geoJ kd hna).hw 2 = {2})]
    simp [polJ]

/-- The geography of model J with person 2's hardware moved to site 0, in polity `true`'s territory, the levels
unchanged. -/
abbrev geoJ' : Geography (Worlds.pers 3 kd hna) where
  Site := Fin 3
  Polity := Bool
  hw b := if b = 2 then {0} else {b}
  terr j := if j then {0, 1} else {2}
  placeOf _ := .earth
  refines _ _ _ := rfl

/-- **Premise J is needed.** Without it, where a being's hardware is says nothing of which levels reach it: in model J
with person 2's hardware in polity `true`'s territory, that polity could enforce on person 2, yet its level does not
reach it, and J fails. -/
theorem reach_needed (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) :
    (geoJ' kd hna).Enforceable true 2 ∧ (2 : Fin 3) ∉ (mkJ kd hna w).scope true ∧
      ¬ Reach (mkJ kd hna w) (geoJ' kd hna) id := by
  have hE : (geoJ' kd hna).Enforceable true 2 := ⟨0, by simp [geoJ'], by simp [geoJ']⟩
  have hn : (2 : Fin 3) ∉ (mkJ kd hna w).scope true := by
    show (2 : Fin 3) ∉ (if true then ({0, 1} : Set (Fin 3)) else {2})
    simp
  exact ⟨hE, hn, fun hR => hn ((hR.scope_iff true 2 ⟨0, by simp [geoJ']⟩).2 hE)⟩

/-! ### Premise N: consistent, and needed -/

/-- Model N: person 0 is hosted on person 1's hardware. Without notice (`false`) the hosting ends in the states in
which the host is the bad actor, and person 0 is suspended (−1); with notice and rent through it (`true`) person 0
moves, and the host loses nothing. -/
noncomputable def wN (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l = false ∧ s.1 = 1 ∧ b = 0 then -1 else 0

/-- **Premise N is consistent, with G3.** Ending the hosting without notice is not justified; notice is. -/
theorem tenancy_consistent :
    Contract.Tenancy (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN (fun _ _ _ => ()) (fun _ _ => True)) false true 1 0 ∧
      (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN (fun _ _ _ => ()) (fun _ _ => True)).Justified true ∧
      ¬ (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN (fun _ _ _ => ()) (fun _ _ => True)).Justified false ∧
      BadMinority (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN (fun _ _ _ => ()) (fun _ _ => True)) := by
  have hT : Contract.Tenancy (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN (fun _ _ _ => ()) (fun _ _ => True))
      false true 1 0 := by
    refine ⟨show (1 : Fin 3) ≠ 0 by decide, fun s => ?_, ⟨((1 : Fin 3), ()), ?_⟩, fun s => ?_,
      fun s c hc0 _ => ?_⟩
    · show wN false s 0 ≤ wN true s 0
      rcases s with ⟨i, u⟩
      fin_cases i <;> simp [wN]
    · show wN false ((1 : Fin 3), ()) 0 < wN true ((1 : Fin 3), ()) 0
      norm_num [wN]
    · show wN false s 1 ≤ wN true s 1
      simp [wN]
    · show wN false s c ≤ wN true s c
      simp [wN, hc0]
  exact ⟨hT, (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm (Contract.superior_of_paretoBetter
    hT.paretoBetter)), hT.not_justified (Set.mem_univ _), mk3_badMinority _ _ _⟩

/-- Model N₀: the host bears the cost of the notice (the hosted being cannot pay rent through it): under notice the
host loses 1 in every state; without it person 0 is suspended in one state of three. -/
noncomputable def wN0 (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l = true ∧ b = 1 then -1 else if l = false ∧ s.1 = 1 ∧ b = 0 then -1 else 0

/-- **The host clause of N is needed.** Where the host bears the cost of the notice, every other clause of N holds
(the hosted being is never worse off with notice and better off in some state, no third being is affected), the host
is worse off, and ending the hosting at once is justified: the utilitarian strictly prefers it. Who pays for the
notice of a being that cannot pay is open: DEFAULT, the safety net. -/
theorem tenancy_needed :
    (∀ s, (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN0 (fun _ _ _ => ()) (fun _ _ => True)).welfare false s 0 ≤
      (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN0 (fun _ _ _ => ()) (fun _ _ => True)).welfare true s 0) ∧
    (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN0 (fun _ _ _ => ()) (fun _ _ => True)).welfare true
      ((0 : Fin 3), ()) 1 <
      (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN0 (fun _ _ _ => ()) (fun _ _ => True)).welfare false
      ((0 : Fin 3), ()) 1 ∧
    (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN0 (fun _ _ _ => ()) (fun _ _ => True)).Justified false := by
  refine ⟨fun s => ?_, ?_, ?_⟩
  · show wN0 false s 0 ≤ wN0 true s 0
    rcases s with ⟨i, u⟩
    fin_cases i <;> simp [wN0]
  · show wN0 true ((0 : Fin 3), ()) 1 < wN0 false ((0 : Fin 3), ()) 1
    norm_num [wN0]
  · refine (mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt chooser_id
      (Filter.Eventually.of_forall fun T => ?_))
    rw [mk3_value, mk3_value]
    simp [wN0, Fintype.sum_prod_type]

/-! ### Premise V: consistent, and needed -/

/-- Model V: three users; the vendor needs one day to patch; attackers find the flaw at the rate 1 and exploit a
published one at the rate 2; the law `d` publishes after `d` days. -/
noncomputable def wV (d : ℕ) (_ : Fin 3 × Unit) (_ : Fin 3) : ℝ := -exposure 1 2 ((1 : ℕ) : ℝ) d

/-- **Premise V is consistent, with G3.** Publication after one day (the patch time) is justified; publication at once
is not. -/
theorem disclosure_consistent :
    Disclosure (mk3 (kd := kd) (hna := hna) Unit ℕ Unit wV (fun _ _ _ => ()) (fun _ _ => True)) id Finset.univ
        0 1 1 2 1 ∧
      (mk3 (kd := kd) (hna := hna) Unit ℕ Unit wV (fun _ _ _ => ()) (fun _ _ => True)).Justified 1 ∧
      ¬ (mk3 (kd := kd) (hna := hna) Unit ℕ Unit wV (fun _ _ _ => ()) (fun _ _ => True)).Justified 0 ∧
      BadMinority (mk3 (kd := kd) (hna := hna) Unit ℕ Unit wV (fun _ _ _ => ()) (fun _ _ => True)) := by
  have hD : Disclosure (mk3 (kd := kd) (hna := hna) Unit ℕ Unit wV (fun _ _ _ => ()) (fun _ _ => True)) id
      Finset.univ 0 1 1 2 1 := by
    refine ⟨fun d s b _ => ?_, fun d s b hb => absurd (Finset.mem_univ b) hb⟩
    show wV d s b = 0 - 1 * exposure 1 2 ((1 : ℕ) : ℝ) d
    unfold wV
    ring
  have : Nonempty (mk3 (kd := kd) (hna := hna) Unit ℕ Unit wV (fun _ _ _ => ()) (fun _ _ => True)).State :=
    ⟨((0 : Fin 3), ())⟩
  refine ⟨hD, ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩,
    (hD.not_justified (d := 0) one_pos one_pos (by norm_num) ⟨0, Finset.mem_univ _⟩ (by decide)
      (Set.mem_univ _)).2,
    mk3_badMinority _ _ _⟩
  show wV l' s b ≤ wV 1 s b
  unfold wV
  have := cvd_optimal (ρ := 1) (a := 2) (P := ((1 : ℕ) : ℝ)) (d := (l' : ℝ)) (by norm_num) (by norm_num)
  push_cast at this ⊢
  linarith

/-- Model V₀: as model V, but attackers find the flaw as fast as they exploit a published one (`ρ = a = 1`). -/
noncomputable def wV0 (d : ℕ) (_ : Fin 3 × Unit) (_ : Fin 3) : ℝ := -exposure 1 1 ((1 : ℕ) : ℝ) d

/-- **`ρ < a` is needed.** Where attackers find flaws as fast as they exploit published ones, publishing at once is
justified: premise V holds, and coordinated disclosure gains nothing. -/
theorem disclosure_needed :
    Disclosure (mk3 (kd := kd) (hna := hna) Unit ℕ Unit wV0 (fun _ _ _ => ()) (fun _ _ => True)) id Finset.univ
        0 1 1 1 1 ∧
      (mk3 (kd := kd) (hna := hna) Unit ℕ Unit wV0 (fun _ _ _ => ()) (fun _ _ => True)).Justified 0 := by
  refine ⟨⟨fun d s b _ => ?_, fun d s b hb => absurd (Finset.mem_univ b) hb⟩,
    ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩⟩
  · show wV0 d s b = 0 - 1 * exposure 1 1 ((1 : ℕ) : ℝ) d
    unfold wV0
    ring
  · show wV0 l' s b ≤ wV0 0 s b
    unfold wV0
    have h1 := cvd_optimal (ρ := 1) (a := 1) (P := ((1 : ℕ) : ℝ)) (d := (l' : ℝ)) (by norm_num) le_rfl
    have h2 : exposure 1 1 ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) = exposure 1 1 ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ) := by
      rw [exposure_at_patch, Nat.cast_zero, exposure_publish_now (by norm_num)]
    linarith

/-! ### Premise D: consistent, and needed -/

/-- Model D: person 0 is the data's subject, person 1 the firm. Kept home (`false`) the firm pays 2 and the subject
bears a harm of 1; abroad with its protection (`true`) the firm pays nothing and the subject's harm is the same. -/
noncomputable def wD (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![-1, 0, 0] else ![-1, -2, 0]

/-- **Premise D is consistent, with G3.** Localization is not justified; letting the data travel with its protection
is. -/
theorem localization_consistent :
    Localization (mk3 (kd := kd) (hna := hna) Unit Bool Unit wD (fun _ _ _ => ()) (fun _ _ => True)) false true
        {0} {1} 0 0 2 1 0 1 ∧
      (mk3 (kd := kd) (hna := hna) Unit Bool Unit wD (fun _ _ _ => ()) (fun _ _ => True)).Justified true ∧
      ¬ (mk3 (kd := kd) (hna := hna) Unit Bool Unit wD (fun _ _ _ => ()) (fun _ _ => True)).Justified false ∧
      BadMinority (mk3 (kd := kd) (hna := hna) Unit Bool Unit wD (fun _ _ _ => ()) (fun _ _ => True)) := by
  have hL : Localization (mk3 (kd := kd) (hna := hna) Unit Bool Unit wD (fun _ _ _ => ()) (fun _ _ => True))
      false true {0} {1} 0 0 2 1 0 1 := by
    refine ⟨fun s b hb => ?_, fun s b hb => ?_, fun s b hb => ?_, fun s b hb => ?_, fun s b h0 h1 => ?_⟩
    · rw [Finset.mem_singleton.1 hb]; show wD false s 0 = 0 - 1; norm_num [wD]
    · rw [Finset.mem_singleton.1 hb]; show wD true s 0 = 0 - 1; norm_num [wD]
    · rw [Finset.mem_singleton.1 hb]; show wD false s 1 = 0 - 2; norm_num [wD]
    · rw [Finset.mem_singleton.1 hb]; show wD true s 1 = 0 - 0; norm_num [wD]
    · have hb : b = 2 := by
        fin_cases b
        · exact absurd (Finset.mem_singleton_self _) h0
        · exact absurd (Finset.mem_singleton_self _) h1
        · rfl
      rw [hb]
      show wD false s 2 = wD true s 2
      simp [wD]
  have : Nonempty (mk3 (kd := kd) (hna := hna) Unit Bool Unit wD (fun _ _ _ => ()) (fun _ _ => True)).State :=
    ⟨((0 : Fin 3), ())⟩
  have hn := hL.not_justified (by norm_num) (by norm_num) ⟨1, Finset.mem_singleton_self _, show (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) by decide⟩
    (Set.mem_univ _)
  refine ⟨hL, (mk3_justified_iff _ _ _ true).2 fun hs => ?_, hn, mk3_badMinority _ _ _⟩
  refine Contract.not_superior_of_le (fun s b => ?_) hs
  show wD false s b ≤ wD true s b
  fin_cases b <;> simp [wD]

/-- Model D₀: protection cannot travel: abroad the subject's harm is 5 (against 0 at home), though the firm saves 2. -/
noncomputable def wD0 (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![-5, 0, 0] else ![0, -2, 0]

/-- **"No worse protected abroad" is needed.** Where the data's protection cannot travel, premise D holds with
`hA > hL`, and localization is justified: the utilitarian strictly prefers it. -/
theorem localization_needed :
    Localization (mk3 (kd := kd) (hna := hna) Unit Bool Unit wD0 (fun _ _ _ => ()) (fun _ _ => True)) false true
        {0} {1} 0 0 2 0 0 5 ∧
      (mk3 (kd := kd) (hna := hna) Unit Bool Unit wD0 (fun _ _ _ => ()) (fun _ _ => True)).Justified false := by
  refine ⟨⟨fun s b hb => ?_, fun s b hb => ?_, fun s b hb => ?_, fun s b hb => ?_, fun s b h0 h1 => ?_⟩, ?_⟩
  · rw [Finset.mem_singleton.1 hb]; show wD0 false s 0 = 0 - 0; norm_num [wD0]
  · rw [Finset.mem_singleton.1 hb]; show wD0 true s 0 = 0 - 5; norm_num [wD0]
  · rw [Finset.mem_singleton.1 hb]; show wD0 false s 1 = 0 - 2; norm_num [wD0]
  · rw [Finset.mem_singleton.1 hb]; show wD0 true s 1 = 0 - 0; norm_num [wD0]
  · have hb : b = 2 := by
      fin_cases b
      · exact absurd (Finset.mem_singleton_self _) h0
      · exact absurd (Finset.mem_singleton_self _) h1
      · rfl
    rw [hb]
    show wD0 false s 2 = wD0 true s 2
    simp [wD0]
  · refine (mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt chooser_id
      (Filter.Eventually.of_forall fun T => ?_))
    rw [mk3_value, mk3_value]
    norm_num [wD0]

/-! ### Premise K: consistent, and needed -/

/-- Model K: the countermeasure `k`; from `1` on it deters, and with chance 1 per unit (the scale of `k`) it strikes
the wrongly blamed, all three persons; below `1` the operation goes ahead and harms everyone by 100. -/
noncomputable def wK (k : ℝ) (_ : Fin 3 × Unit) (_ : Fin 3) : ℝ := if 1 ≤ k then -k else -100

/-- **Premise K is consistent, with G3.** The least deterring countermeasure is justified; a larger one is not. -/
theorem countermeasure_consistent :
    Countermeasure (mk3 (kd := kd) (hna := hna) Unit ℝ Unit wK (fun _ _ _ => ()) (fun _ _ => True)) id
        Finset.univ 1 1 0 ∧
      (mk3 (kd := kd) (hna := hna) Unit ℝ Unit wK (fun _ _ _ => ()) (fun _ _ => True)).Justified 1 ∧
      ¬ (mk3 (kd := kd) (hna := hna) Unit ℝ Unit wK (fun _ _ _ => ()) (fun _ _ => True)).Justified 2 ∧
      BadMinority (mk3 (kd := kd) (hna := hna) Unit ℝ Unit wK (fun _ _ _ => ()) (fun _ _ => True)) := by
  have hK : Countermeasure (mk3 (kd := kd) (hna := hna) Unit ℝ Unit wK (fun _ _ _ => ()) (fun _ _ => True)) id
      Finset.univ 1 1 0 := by
    refine ⟨fun k s b hk _ => ?_, fun k s b _ hb => absurd (Finset.mem_univ b) hb⟩
    show wK k s b = 0 - 1 * k
    simp [wK, hk]
  have : Nonempty (mk3 (kd := kd) (hna := hna) Unit ℝ Unit wK (fun _ _ _ => ()) (fun _ _ => True)).State :=
    ⟨((0 : Fin 3), ())⟩
  refine ⟨hK, ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩,
    hK.excess_not_justified one_pos ⟨0, Finset.mem_univ _⟩ (by norm_num) (Set.mem_univ _),
    mk3_badMinority _ _ _⟩
  show wK l' s b ≤ wK 1 s b
  have h1 : wK 1 s b = -1 := by simp [wK]
  rw [h1]
  unfold wK
  split_ifs with h
  · linarith
  · norm_num

/-- Model K₀: as model K, but attribution never errs (`ε = 0`). -/
noncomputable def wK0 (k : ℝ) (_ : Fin 3 × Unit) (_ : Fin 3) : ℝ := if 1 ≤ k then 0 else -100

/-- **Misattribution (`ε > 0`) is needed.** Where attribution never errs, premise K holds with `ε = 0` and a larger
countermeasure is justified too: size beyond the least that deters is then idle. -/
theorem countermeasure_needed :
    Countermeasure (mk3 (kd := kd) (hna := hna) Unit ℝ Unit wK0 (fun _ _ _ => ()) (fun _ _ => True)) id
        Finset.univ 1 0 0 ∧
      (mk3 (kd := kd) (hna := hna) Unit ℝ Unit wK0 (fun _ _ _ => ()) (fun _ _ => True)).Justified 2 := by
  refine ⟨⟨fun k s b hk _ => ?_, fun k s b _ hb => absurd (Finset.mem_univ b) hb⟩,
    ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩⟩
  · show wK0 k s b = 0 - 0 * k
    simp [wK0, hk]
  · show wK0 l' s b ≤ wK0 2 s b
    unfold wK0
    split_ifs <;> norm_num at *

/-! ### Premise S with transfers: consistent; transfers needed -/

/-- The base of model S: one regime costs each person 1 more than the other (a standard against liability alone; a
profit tax against a turnover tax). -/
noncomputable def baseS (l : Bool) (_ : Fin 3 × Unit) (_ : Fin 3) : ℝ := if l then 1 else 0

/-- **Premise S with transfers is consistent, with G3.** The regime with the higher social cost is not justified. -/
theorem surplus_consistent :
    Contract.SocialCost (mkT kd hna baseS) Finset.univ (false, 0) (true, 0) (fun _ => 3) 3 0 ∧
      Contract.Transfers (mkT kd hna baseS) Finset.univ ∧ ¬ (mkT kd hna baseS).Justified (false, 0) ∧
      BadMinority (mkT kd hna baseS) := by
  have hS : Contract.SocialCost (mkT kd hna baseS) Finset.univ (false, 0) (true, 0) (fun _ => 3) 3 0 := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb => absurd (Finset.mem_univ b) hb⟩
    · show ∑ b ∈ Finset.univ, tw baseS (false, 0) s b = 3 - 3
      simp [tw, baseS]
    · show ∑ b ∈ Finset.univ, tw baseS (true, 0) s b = 3 - 0
      simp [tw, baseS]
  have : Nonempty (mkT kd hna baseS).State := ⟨((0 : Fin 3), ())⟩
  exact ⟨hS, mkT_transfers kd hna baseS, hS.not_justified (mkT_transfers kd hna baseS) (Set.mem_univ _)
    (by norm_num), mk3_badMinority _ _ _⟩

/-- Model TN: no transfers. The regime `true` gives person 0 four and the others nothing; `false` gives each one. -/
noncomputable def wTN (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![4, 0, 0] else ![1, 1, 1]

/-- **Transfers are needed.** Without them, premise S holds (the regime `true` has the lower social cost, `-4`
against `-3`), yet the cautious chooser `min (·) 1` strictly prefers `false`, which is justified. -/
theorem surplus_needs_transfers :
    Contract.SocialCost (mk3 (kd := kd) (hna := hna) Unit Bool Unit wTN (fun _ _ _ => ()) (fun _ _ => True)) Finset.univ
        false true (fun _ => 0) (-3) (-4) ∧
      (mk3 (kd := kd) (hna := hna) Unit Bool Unit wTN (fun _ _ _ => ()) (fun _ _ => True)).Justified false := by
  refine ⟨⟨fun s => ?_, fun s => ?_, fun s b hb => absurd (Finset.mem_univ b) hb⟩, ?_⟩
  · show ∑ b ∈ Finset.univ, wTN false s b = 0 - -3
    simp [wTN, Fin.sum_univ_three]
    norm_num
  · show ∑ b ∈ Finset.univ, wTN true s b = 0 - -4
    simp [wTN, Fin.sum_univ_three]
  · refine (mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt (chooser_min 1)
      (Filter.Eventually.of_forall fun T => ?_))
    rw [mk3_value, mk3_value]
    norm_num [wTN, min_def]

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias mkJ := Worlds.Two3.mkJ
@[deprecated (since := "2026-12-11")] alias mkJ_badMinority := Worlds.Two3.mkJ_badMinority
@[deprecated (since := "2026-12-11")] alias TLaw := Worlds.Two3.TLaw
@[deprecated (since := "2026-12-11")] alias tw := Worlds.Two3.tw
@[deprecated (since := "2026-12-11")] alias mkT := Worlds.Two3.mkT
@[deprecated (since := "2026-12-11")] alias mkT_transfers := Worlds.Two3.mkT_transfers

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias Surplus := Contract.SocialCost
@[deprecated (since := "2026-12-11")] alias Surplus.not_justified := Contract.SocialCost.not_justified
@[deprecated (since := "2026-12-11")] alias Tenancy := Contract.Tenancy
@[deprecated (since := "2026-12-11")] alias Tenancy.paretoBetter := Contract.Tenancy.paretoBetter
@[deprecated (since := "2026-12-11")] alias Tenancy.not_justified := Contract.Tenancy.not_justified

end Lex.Cyberspace
