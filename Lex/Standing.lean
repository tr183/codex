/-
Lex.Standing: who holds standing, and how much. The standing rules (§1), premise K (§2,
`Lex.ByCapacity`, as a premise only), the weightings (§3, `Lex.Weighting`) and the open class of kinds (§6,
`Lex.OpenWorld`, `Lex.OpenVeil`) are in the core; the old names remain as deprecated aliases at the end of this file.
The code's standing rule by kind STANDS for the listed kinds (individuals, AIs and merged beings equal; animals
lower; copies share their lineage's); the open class of kinds is in the core, and a being of a kind outside the list
holds standing by its capacity class (`OpenWorld.listed`, `OpenWorld.person_listed`). The capacity reading S1 below
(standing by capacity class for every being) is NOT adopted; its consequences (`ByCapacity.*`) are the alternative,
stated for comparison. W5 is a premise about terrestrial beings (`OpenWorld.earth_now`).

Articles 002.02 (who holds standing) and part (b) of 008.51 (an extraterrestrial being with the capacities that
ground standing holds a position), and states, as a module, the two cross-volume questions of the closed list of
kinds and of when standing begins. Imports Lex.Animals (for
`Animals.reweigh`; it brings Lex.Lineages, Lex.Corporations, Lex.Freedom, Lex.Suffering and the core) and
Lex.EqualRights (for the mirror theorem).

The code's parameters stay open throughout: which animals have standing, and the weight of
each position, are never fixed. General theorems hold in every `Contract`, whatever its chances; the models are stated
for every animal chance in (0, 1); the map `w` from capacity to standing and the onset threshold are arbitrary.

**What is derived** ("every chooser" = every increasing concave φ, Rawls and Harsanyi at once; general axiom system
unless a model is named).
1. Standing rules (§1, 002.02(a)). An institution that weighs beings by a rule `ω` (votes by standing, damages at
   standing, a trustee's weight) counts `ruleGain`. On a sure regressive move the veil's verdict is exact, for every
   chooser (`superior_iff_ruleGain`, `sure_superior_iff`, from the core's `superior_iff_of_regressive`). A rule
   approves, in some such move, a law the veil rejects exactly when it weighs some pair of beings otherwise than the
   veil does (`band_iff`, `band_rejected`); the rules with no such move are exactly the multiples of the veil's
   chances (`exact_iff`, `exact_iff_proportional`, `chance_exact`). The standing the code's institutions use must be
   the veil's own.
2. Standing by capacity (§2, 002.02(a)). Under premise K (`ByCapacity`: a lineage's standing is a monotone function of
   the capacities that ground it), two beings of equal capacity and equal copy count have equal chance whatever their
   kind, substrate, place or generation (`ByCapacity.chance_eq`); the veil accepts a law exactly when it accepts the
   law's mirror image across them (`ByCapacity.mirror_justified`, through Lex.EqualRights); and every exact rule
   weighs them alike (`ByCapacity.exact_eq`). That is the kind-blind standing rule. The core's closed list forces
   capacity to follow kind: under K with a strictly increasing `w`, every person has an individual's capacity and
   every animal less (`core_person_cap`, `core_animal_cap`); a being of less than a person's capacity must be an
   animal, in a body and no party (`core_low_cap_animal`); no animal can have a person's capacity.
3. Robustness over weightings (§3, 002.02(b)). `Weighting` is any weighting T might set (through `Animals.reweigh`).
   Stated once: every theorem proved for an arbitrary contract holds under every weighting (`robust`). Pareto
   verdicts, step 0 and the floor do not depend on the weighting (`paretoBetter_on`, `protectsExAnte_on`, `floor_on`,
   `efficient_on`, `not_justified_on_of_better`, `not_superior_on_of_floor`). The veil's verdict against a regressive
   law survives every reweighting that weighs its losers no less and its gainers no more (`superior_on_mono`,
   `superior_on_of_raise`; every chooser). Wherever only animals can lose, the weighting decides: if the persons a
   move affects gain (one of them strictly), some admissible weighting leaves the law unbeaten by the alternative
   (`weighting_decides`). Animals' protection beyond step 0 and the floor rests on the code's parameter.
4. Entities (§4, 002.02(c)). Counting an entity's interest beside its members' is a standing rule that raises the
   members' weight. It is exact only at weight zero (`withEntity_exact_iff`); otherwise it approves, in a sure
   regressive transfer from a non-member to a member, a law the veil rejects (`withEntity_band` with
   `band_rejected`): double counting. An entity that stands in for its members, who are then not counted one by one,
   is exact exactly at their total standing (`representative_exact_iff`, with `members_superior_iff`), which W2 makes
   positive (`entityStanding_pos`). So an entity's standing is its members' stakes, counted once.
5. Onset (§5, 002.02(e)). For candidates of any kinds (a foetus, an AI under training, a forming copy, an
   extraterrestrial organism), a standing rule by capacity begins standing at one threshold for every kind
   (`onset_threshold`, `onset_up`, `onset_same`, `holds_of_threshold`); a rule with a threshold per kind is not by
   capacity (`perKind_not_byCap`). The threshold itself is a parameter of the code. Under K the beings of a contract are such
   candidates (`byCap_of_byCapacity`).
6. The open class of kinds (§6, 002.02(d), 008.51(b)). A core change (`Lex.OpenWorld`):
   the core's world with an open class of kinds, the code's four kinds listed among them and ruled by kind, and a
   capacity class `person` for kinds outside the list (W1 per kind, W3, W4, W5 for terrestrial beings, W7, and the
   standing axioms per class), with the veil over it (`OpenVeil`). Every core contract with an individual is one
   (`OpenWorld.ofCore`) with the same verdicts (`OpenVeil.ofContract`, `OpenVeil.justified_ofContract`): the change is
   conservative. The closed list excludes beings the open class allows (`closed_list_excludes`): a being of the present
   generation off Earth (W5), and a being outside a body with less than an individual's standing (W1 with the standing
   axioms). Model `etWorld`: an individual; an extraterrestrial person and an extraterrestrial organism of the present
   generation on a moon; a sentient being of a new kind (a hybrid outside the list) of less than a person's capacity
   in cyberspace. All hold positions
   (`et_positions`); three are outside every core world (`et_outside_core`); a contamination that harms the organism for
   no counted gain is rejected (`et_harm_rejected`, every chooser), and a gain is weighed against the harm at the
   organism's standing (`et_util`).
7. Models (§7). `M`: three individuals, two animals of chances α and β (any values in (0, 1)), and one entity with two
   members; one bad individual per state (G3, `M.badMinority`). Premise K consistent (`M.byCapacity_consistent`) and
   needed (`M.byCapacity_needed`: two animals of equal capacity and unequal standing, which the core allows, are
   weighed apart by the veil's own exact rule). A rule that discounts an animal below its standing approves a harm the
   veil rejects (`M.discount_model`). Double counting (`M.entity_model`). The weighting decides (`M.weighting_model`).
   Onset (`onsetModel`).

**Premises introduced, each consistent and needed.**
- K, standing by capacity (`ByCapacity C cap w`). Consistent: `M.byCapacity_consistent` (every α). Needed:
  `M.byCapacity_needed`.
- Sure regressive moves (the hypotheses of `band_rejected`, `sure_superior_iff`): the core's ordering premise; needed
  as in Lex.Representation (`Representation.growth_needed`) and Lex.Animals (`Animals.M.hunt_model`).
- The open class of kinds (`OpenWorld`). Consistent: `etWorld`, and every core world (`OpenWorld.ofCore`). Needed:
  `closed_list_excludes` with `et_outside_core`.
- By-capacity onset (`Candidates.ByCap`). Consistent: `onsetModel` (the uniform rule). Needed: `onsetModel` (a rule
  with a threshold per kind treats a foetus and an AI under training of equal capacity apart).

**Not derivable here, and the suggested rank.**
- The threshold of onset and the weights `w` (which animals, how much): parameters of the code. No rule above
  the veil.
- Premise K itself is the kind-blind form of the code's standing rule, not a theorem: the veil takes its weights as
  given. What is derived is that the code's institutions must use the veil's weights (§1), and that under K those are
  blind to kind (§2). Rank: a world premise of the open form, proposed with the core change.
- Animals' protection from harms that are not suffering, for persons' gains: decided by the weighting
  (`weighting_decides`); no rule above the veil (as Lex.Animals decided).
- Onset over time (a being that will reach the threshold) needs variable populations (Lex.Population).

**Choices made.**
- S1. The kinds of beings are an open class. The module proposed that standing go by capacity class
  for every being (an animal with a person's capacities would have a person's standing, and an AI without them an
  animal's). Adopted instead: the rule by kind stands for the four listed kinds; only a being of a kind outside the
  list holds standing by capacity class. The core's `OpenWorld` encodes it.
- S2. Onset: one capacity threshold for every kind; the threshold is a parameter of the code (recommended: sentience, the ground W3
  already gives animals' standing).
- S3. Entities hold no standing of their own: counted beside their members at weight zero, or in their members' place
  at the members' total standing, never both.
- S4. W5 ("one planet for now") is read as a premise about terrestrial beings, so extraterrestrial life of the
  present generation can hold positions (in the core, `OpenWorld.earth_now`).
-/
import Lex.Animals
import Lex.EqualRights

open Finset Filter

namespace Lex.Standing


open Contract (ruleGain delta_id_eq not_superior_of_ruleGain superior_iff_ruleGain ruleGain_sure mass_pos_of
  sure_superior_iff Band ExactRule band_iff_real band_iff exact_iff exact_iff_proportional chance_exact band_rejected
  sorted_up sorted_down sorted_of_eq)
open Weighting (weighting_decides)

/-! ## 1. Standing rules: only the veil's own weights are exact (002.02(a))

Moved to the core: `Contract.ruleGain`, `Contract.delta_id_eq`,
`Contract.not_superior_of_ruleGain`, `Contract.superior_iff_ruleGain`, `Contract.ruleGain_sure`,
`Contract.mass_pos_of`, `Contract.sure_superior_iff`, `Contract.Band`, `Contract.ExactRule`, `Contract.band_iff_real`,
`Contract.band_iff`, `Contract.exact_iff`, `Contract.exact_iff_proportional`, `Contract.chance_exact`,
`Contract.band_rejected`. The old names remain as deprecated aliases at the end of this file. -/

/-! ## 2. Standing by capacity: the kind-blind form of the code's standing parameter (002.02(a))

Premise K (`Lex.ByCapacity`: a lineage's standing a monotone function of capacity) and its lemmas
(`ByCapacity.standing_eq_of_cap`, `chance_eq`, `exact_eq`, `standing_lt_iff`, `ByCapacity.core_person_cap`,
`ByCapacity.core_animal_cap`, `ByCapacity.core_low_cap_animal`, `World.not_animal_of_not_body`) are in the core,
AS A PREMISE only (the code's standing rule by kind stands for the listed kinds; premise K is the alternative, stated
for comparison). The mirror theorem stays here (it needs Lex.EqualRights). -/

section ByCap

variable {W : World} {C : Contract W}

variable {cap : W.Being → ℝ} {w : ℝ → ℝ}

/-- **(a) The veil cannot favour one kind over another of equal capacity (every chooser).** Under K, if a law is
justified and its mirror image across two beings of equal capacity and copy count (each fares as the other did) is
feasible, the mirror image is justified too: a security reason, or any other, cannot single out the kind. -/
theorem ByCapacity.mirror_justified (hK : ByCapacity C cap w) {b b' : W.Being} (h : cap b = cap b')
    (hk : copies b = copies b') {l m : C.Law} (hl : C.Justified l) (hm : EqualRights.Mirrors C b b' l m)
    (hmF : m ∈ C.feasible) : C.Justified m :=
  EqualRights.Justified.of_mirror hl (hK.chance_eq h hk) hm hmF

end ByCap

/-! ## 3. Robustness over weightings (002.02(b))

Moved to the core: `Lex.Weighting` (any weighting the code might set, through
`Contract.reweigh`) with `Weighting.weigh`, `Weighting.ofContract`, `Weighting.on_ofContract`, `Weighting.robust`,
`Weighting.paretoBetter_on`, `Weighting.efficient_on`, `Weighting.protectsExAnte_on`, `Weighting.floor_on`,
`Weighting.not_justified_on_of_better`, `Weighting.not_superior_on_of_floor`, `Weighting.superior_on_mono`,
`Weighting.superior_on_of_raise`, `Weighting.factor`, `Weighting.standing_pos`, `Weighting.sum_lineage_factor`,
`Weighting.scaleAnimals`, `Weighting.ruleGain_scale`, `Weighting.pos_add_share`, `Weighting.weighting_decides`. The
old names remain as deprecated aliases at the end of this file. -/

/-! ## 4. Entities: their standing is their members' stakes, counted once (002.02(c)) -/

section Entities

variable {W : World} {C : Contract W}

/-- **The rule that counts an entity's interest beside its members'.** Each being gets its chance; on top, the
entity's interest, `ν b` per unit of its member `b`'s welfare (its share in the entity; zero for non-members), is
counted with the weight `κ`. -/
noncomputable def withEntity (C : Contract W) (κ : ℝ) (ν : W.Being → ℝ) (b : W.Being) : ℝ :=
  C.chance b + κ * ν b

/-- **(c) Counting an entity beside its members is exact only at weight zero.** With a nonnegative weight and shares,
and some being outside the entity, the rule that adds the entity's interest is exact exactly when it adds nothing. -/
theorem withEntity_exact_iff {κ : ℝ} (hκ : 0 ≤ κ) {ν : W.Being → ℝ} (hν : ∀ b, 0 ≤ ν b) {y : W.Being}
    (hy : ν y = 0) : ExactRule C (withEntity C κ ν) ↔ ∀ b, κ * ν b = 0 := by
  have hω : ∀ b, 0 ≤ withEntity C κ ν b := fun b => add_nonneg (C.chance_pos b).le (mul_nonneg hκ (hν b))
  rw [exact_iff _ hω]
  constructor
  · intro h b
    have e := h b y
    simp only [withEntity, hy, mul_zero, add_zero] at e
    have : κ * ν b * C.chance y = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h0 | h0
    · exact h0
    · exact absurd h0 (C.chance_pos y).ne'
  · intro h a b
    simp only [withEntity, h, add_zero]
    ring

/-- **(c) Double counting approves what the veil rejects.** With `κ > 0`, a member `a` with a positive share and a
being `y` outside the entity, the rule that counts the entity beside its members has a band from `y` to `a`: there is a
sure regressive transfer from the non-member to the member that the rule approves and the veil rejects
(`band_rejected`). -/
theorem withEntity_band {κ : ℝ} (hκ : 0 < κ) {ν : W.Being → ℝ} {a y : W.Being} (ha : 0 < ν a) (hy : ν y = 0) :
    Band C (withEntity C κ ν) a y := by
  rw [band_iff _ a y (by simp only [withEntity, hy, mul_zero, add_zero]; exact (C.chance_pos y).le)]
  simp only [withEntity, hy, mul_zero, add_zero]
  have := mul_pos (mul_pos hκ ha) (C.chance_pos y)
  nlinarith

/-- **(c) An entity standing in for its members is exact exactly at their total standing.** Where the members are not
counted one by one, the entity's weight `κe` agrees with the veil on every sure regressive transfer between the
members (who move together, `cG` their total chance) and an outsider (chance `cy`), in both directions, exactly when
`κe = cG`. -/
theorem representative_exact_iff {cG cy κe : ℝ} (hG : 0 < cG) (hy : 0 < cy) (hκ : 0 ≤ κe) :
    (¬ (∃ g L : ℝ, 0 ≤ g ∧ 0 < L ∧ g * cG ≤ L * cy ∧ L * cy < g * κe) ∧
      ¬ (∃ g L : ℝ, 0 ≤ g ∧ 0 < L ∧ g * cy ≤ L * cG ∧ L * κe < g * cy)) ↔ κe = cG := by
  rw [band_iff_real hG hy hy.le, band_iff_real hy hG hκ]
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h1 h2
    have e : κe * cy = cG * cy := by linarith [mul_comm cy cG]
    exact mul_right_cancel₀ hy.ne' e
  · rintro rfl
    constructor <;> intro h <;> linarith

open Classical in
/-- **(c) The veil weighs an entity's members by their total standing (every chooser).** The members `G` of an entity
each gain the sure amount `g` and an outsider `y` loses `L > 0`, the move regressive and nothing else changed. The
alternative is superior exactly when `g` times the members' total chance is at most `L` times the outsider's: the
members count once, at their own standing, and the entity adds nothing. -/
theorem members_superior_iff {G : Finset W.Being} {y : W.Being} (hyG : y ∉ G) {l l' : C.Law} {g L m : ℝ}
    (hL : 0 < L) (hout : ∀ s b, b ∉ G → b ≠ y → C.welfare l s b = C.welfare l' s b)
    (hG : ∀ s, ∀ b ∈ G, C.welfare l s b = C.welfare l' s b + g)
    (hyL : ∀ s, C.welfare l s y = C.welfare l' s y - L) (hR : Contract.Regressive C l l' m) (s₀ : C.State) :
    C.Superior l' l ↔ g * ∑ b ∈ G, C.chance b ≤ L * C.chance y := by
  have hS : ∀ s b, b ∉ insert y G → C.welfare l s b = C.welfare l' s b := by
    intro s b hb
    rw [Finset.mem_insert, not_or] at hb
    exact hout s b hb.2 hb.1
  have hd : ∀ s, ∀ b ∈ insert y G,
      C.welfare l s b - C.welfare l' s b = if b = y then -L else g := by
    intro s b hb
    rcases Finset.mem_insert.1 hb with h | hbG
    · rw [h, ite_eq_left rfl, hyL s]
      ring
    · have hne : b ≠ y := fun e => hyG (e ▸ hbG)
      rw [ite_eq_right hne, hG s b hbG]
      ring
  rw [sure_superior_iff (d := fun x => if x = y then -L else g) (insert y G) hS hd hR s₀
    (Finset.mem_insert_self y G) (by simp; linarith), Finset.sum_insert hyG]
  have hsumG : ∑ b ∈ G, C.chance b * (if b = y then -L else g) = g * ∑ b ∈ G, C.chance b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hne : b ≠ y := fun e => hyG (e ▸ hb)
    rw [ite_eq_right hne]
    ring
  rw [hsumG, ite_eq_left rfl]
  constructor <;> intro h <;> linarith

/-- **(c) An entity's derived standing is positive (W2).** Every legal entity has beings behind it, so the total
standing of its members is positive. -/
theorem entityStanding_pos (e : W.Entity) {G : Finset W.Being} (hG : ∀ b, b ∈ G ↔ b ∈ W.members e) :
    0 < ∑ b ∈ G, C.chance b := by
  obtain ⟨b, hb⟩ := W.entity_backed e
  exact Finset.sum_pos (fun b _ => C.chance_pos b) ⟨b, (hG b).2 hb⟩

end Entities

/-! ## 5. Onset: one capacity threshold for every kind (002.02(e)) -/

section Onset

/-- **Candidates for standing.** Every system that might hold standing: an individual before and after birth, an AI
under training, a forming copy, an extraterrestrial organism. Each has a kind from an open class `K` and a level of
the capacities that ground standing, measured alike for every kind. -/
structure Candidates (K : Type) where
  U : Type
  kind : U → K
  cap : U → ℝ

/-- A standing rule `st` on the candidates is **by capacity** when it is a monotone function of capacity alone. A
candidate holds standing (a position behind the veil) when its standing is positive. -/
def Candidates.ByCap {K : Type} (Y : Candidates K) (st : Y.U → ℝ) : Prop :=
  ∃ w : ℝ → ℝ, Monotone w ∧ ∀ u, st u = w (Y.cap u)

variable {K : Type} {X : Candidates K}

/-- **(e) Standing never ends as capacity grows.** Under a rule by capacity, a candidate with at least the capacity
of one that holds standing holds it too, whatever the kinds of the two. -/
theorem onset_up {st : X.U → ℝ} (h : X.ByCap st) {u u' : X.U} (hle : X.cap u ≤ X.cap u') (hu : 0 < st u) :
    0 < st u' := by
  obtain ⟨w, hw, hst⟩ := h
  rw [hst] at hu ⊢
  exact lt_of_lt_of_le hu (hw hle)

/-- **(e) Equal capacity, standing together.** Under a rule by capacity, two candidates of equal capacity (a foetus
and an AI under training, say) hold standing together or not at all. -/
theorem onset_same {st : X.U → ℝ} (h : X.ByCap st) {u u' : X.U} (heq : X.cap u = X.cap u') :
    0 < st u ↔ 0 < st u' :=
  ⟨onset_up h heq.le, onset_up h heq.ge⟩

/-- **(e) One threshold for every kind.** Under a rule by capacity, the capacities at which standing is held form
one upper set: there is one threshold, the same for every kind. -/
theorem onset_threshold {st : X.U → ℝ} (h : X.ByCap st) :
    ∃ I : Set ℝ, IsUpperSet I ∧ ∀ u, 0 < st u ↔ X.cap u ∈ I := by
  obtain ⟨w, hw, hst⟩ := h
  exact ⟨{x | 0 < w x}, fun x y hxy hx => show 0 < w y from lt_of_lt_of_le (show 0 < w x from hx) (hw hxy),
    fun u => by simp only [hst, Set.mem_ofPred_eq]⟩

/-- **(e) Whatever its kind, a candidate at the threshold holds standing.** If `w` is monotone and positive at the
threshold `θ`, every candidate with capacity at least `θ` has positive standing: an extraterrestrial being, a new
hybrid, an AI or a copy alike (008.51(b)). -/
theorem holds_of_threshold {w : ℝ → ℝ} (hw : Monotone w) {θ : ℝ} (hθ : 0 < w θ) {u : X.U} (hu : θ ≤ X.cap u) :
    0 < w (X.cap u) :=
  lt_of_lt_of_le hθ (hw hu)

/-- **(e) A threshold per kind is not by capacity.** If standing begins at `θ k` for kind `k`, and two candidates of
equal capacity lie between two kinds' thresholds (the first at or above its kind's, the second below its kind's),
the rule is not by capacity. -/
theorem perKind_not_byCap (θ : K → ℝ) {st : X.U → ℝ} (hst : ∀ u, 0 < st u ↔ θ (X.kind u) ≤ X.cap u)
    {u u' : X.U} (heq : X.cap u = X.cap u') (hu : θ (X.kind u) ≤ X.cap u) (hu' : X.cap u' < θ (X.kind u')) :
    ¬ X.ByCap st := by
  intro h
  have := (onset_same h heq).1 ((hst u).2 hu)
  exact absurd ((hst u').1 this) (not_le.2 hu')

/-- **(e) Under K, the beings of a contract are candidates under a rule by capacity**: their lineages' standings. -/
theorem byCap_of_byCapacity {W : World} {C : Contract W} {cap : W.Being → ℝ} {w : ℝ → ℝ}
    (hK : ByCapacity C cap w) :
    (⟨W.Being, W.kind, cap⟩ : Candidates Kind).ByCap (fun b => C.standing (W.lineage b)) :=
  ⟨w, hK.mono, hK.standing_eq⟩

end Onset

/-! ## 6. The open class of kinds (002.02(d), 008.51(b))

The open class of kinds is in the core: `Lex.OpenWorld` (the core's world premises in open form,
with the code's four kinds listed among the kinds, `OpenWorld.listed`; the rule by kind holds for them,
`OpenWorld.person_listed`; a being of a kind outside the list holds standing by its capacity class, `person`; W5 for
terrestrial beings, `OpenWorld.earth_now`) and the veil over it, `Lex.OpenVeil`, with `OpenWorld.ofCore` and
`OpenVeil.justified_ofContract` (the change is conservative). The old names remain as deprecated aliases at the end of
this file. -/

/-- **What the closed list of kinds excludes.** In every core world, every being of the present generation is on
Earth (W5); and in every core contract with an individual, a being that does not live in a body has an individual's
standing (W1 with the standing axioms). So no core world holds extraterrestrial life of the present generation, nor a
sentient AI of less than a person's standing, in cyberspace or a robot. In the core's open world an AI is a
listed kind and so a person too; a being of less than a person's standing outside a body is of a kind outside the
list. -/
theorem closed_list_excludes :
    (∀ (W : World) (b : W.Being), W.gen b = 0 → W.place b = .earth) ∧
    (∀ (W : World) (C : Contract W) (h b : W.Being), W.kind h = .human → W.substrate b ≠ .body →
      C.standing (W.lineage b) = C.standing (W.lineage h)) :=
  ⟨fun W b h0 => W.earth_now b h0, fun _ C h b hh hb =>
    C.persons_equal b h (World.not_animal_of_not_body hb) (by rw [hh]; decide)⟩

/-- The kinds of the open model: the core's four, extraterrestrial beings, and new hybrids. -/
inductive OKind
  | core (k : Kind)
  | extraterrestrial
  | hybrid
  deriving DecidableEq

/-- The substrates each open kind can live in: the core's kinds as in the core, the new kinds in any. -/
def OKind.Lives : OKind → Substrate → Prop
  | .core k, s => k.Lives s
  | .extraterrestrial, _ => True
  | .hybrid, _ => True

/-! ### The extraterrestrial model -/

/-- The beings' kinds: 0 an individual; 1 an extraterrestrial person; 2 a new hybrid (a kind outside the list) living
in cyberspace; 3 an extraterrestrial organism. (An AI, a listed kind, is a person, so the being of less than a person's
standing outside a body must be of a kind outside the list.) -/
def etKind : Fin 4 → OKind := ![.core .human, .extraterrestrial, .hybrid, .extraterrestrial]

/-- Where they live: the hybrid in cyberspace, the others in bodies. -/
def etSubstrate : Fin 4 → Substrate := ![.body, .body, .cyber, .body]

/-- Where they are: the individual and the hybrid's hardware on Earth, the extraterrestrial beings on a moon. -/
def etPlace : Fin 4 → Place := ![.earth, .colony 0, .earth, .colony 0]

/-- The chances: 1 for the two persons, `α` for the hybrid, `β` for the organism. -/
noncomputable def etChance (α β : ℝ) (b : Fin 4) : ℝ := if b = 2 then α else if b = 3 then β else 1

/-- **The extraterrestrial model** (every `α, β ∈ (0, 1)`), over the core's open world (`Lex.OpenWorld`).
All four are of the present generation. The individual (a listed kind, so a person by the rule by kind) and the
extraterrestrial person are persons and parties. The hybrid (a kind outside the list) is sentient but has less than a
person's capacity: by its capacity class it is no person and no party, and its standing `α` is lower. The
extraterrestrial organism is sentient, no party, of standing `β`. The extraterrestrial beings are not terrestrial. -/
noncomputable abbrev etWorld (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    OpenWorld OKind where
  Being := Fin 4
  kind := etKind
  listed k := match k with
    | .core k₀ => some k₀
    | _ => none
  Lives := OKind.Lives
  substrate := etSubstrate
  place := etPlace
  gen _ := 0
  terrestrial b := b = 0 ∨ b = 2
  sentient _ := True
  party b := b = 0 ∨ b = 1
  person b := b = 0 ∨ b = 1
  copyable b := b = 2
  Lineage := Fin 4
  lineage b := b
  chance := etChance α β
  standing := etChance α β
  lives b := by fin_cases b <;> simp [etKind, etSubstrate, OKind.Lives, Kind.Lives]
  lives_listed k k₀ hk s := by
    cases k with
    | core k' =>
      have e : k' = k₀ := Option.some_injective _ hk
      subst e
      exact Iff.rfl
    | extraterrestrial => exact absurd hk (by simp)
    | hybrid => exact absurd hk (by simp)
  person_listed b k₀ hk := by
    fin_cases b
    · have e : Kind.human = k₀ := Option.some_injective _ hk
      subst e
      simp
    all_goals exact absurd hk (by simp [etKind])
  finite_upto _ := Set.toFinite _
  finite_lineage _ := Set.toFinite _
  ground _ := Or.inr trivial
  party_person _ h := h
  earth_now b _ hb := by rcases hb with rfl | rfl <;> simp [etPlace]
  lineage_person b b' h := by rw [show b = b' from h]
  lineage_single _ _ h _ := h
  chance_pos b := by unfold etChance; split_ifs <;> linarith
  standing_split L := by
    rw [Finset.sum_eq_single_of_mem L (by simp)
      (fun b hb hne => absurd ((Set.Finite.mem_toFinset _).1 hb) hne)]
  copies_equal b b' h := by rw [show b = b' from h]
  persons_equal b b' hb hb' := by
    rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp [etChance]
  lower b b' hb hb' := by
    rcases hb' with rfl | rfl <;> fin_cases b <;> simp_all [etChance]

section ETModel

variable {α β : ℝ} {hα0 : 0 < α} {hα1 : α < 1} {hβ0 : 0 < β} {hβ1 : β < 1}

/-- In the extraterrestrial model every horizon holds every being. -/
theorem et_upto (T : ℕ) : (etWorld α β hα0 hα1 hβ0 hβ1).upto T = univ :=
  eq_univ_of_forall fun _ => (etWorld α β hα0 hα1 hβ0 hβ1).mem_upto.2 (Nat.zero_le T)

/-- **(d) Every being of the model holds a position, whatever its kind** (008.51(b)): each has a positive chance and
lies in every horizon. -/
theorem et_positions (b : Fin 4) (T : ℕ) :
    0 < (etWorld α β hα0 hα1 hβ0 hβ1).chance b ∧ b ∈ (etWorld α β hα0 hα1 hβ0 hβ1).upto T :=
  ⟨(etWorld α β hα0 hα1 hβ0 hβ1).chance_pos b, by rw [et_upto]; exact mem_univ b⟩

/-- **(d) Three beings of the model are outside every core world** (with `closed_list_excludes`): the two
extraterrestrial beings are of the present generation and not on Earth, and the hybrid lives outside a body with less
than the individual's standing (a kind outside the list, standing by capacity class). -/
theorem et_outside_core :
    (etWorld α β hα0 hα1 hβ0 hβ1).gen 1 = 0 ∧ (etWorld α β hα0 hα1 hβ0 hβ1).place 1 ≠ .earth ∧
    (etWorld α β hα0 hα1 hβ0 hβ1).gen 3 = 0 ∧ (etWorld α β hα0 hα1 hβ0 hβ1).place 3 ≠ .earth ∧
    (etWorld α β hα0 hα1 hβ0 hβ1).substrate 2 ≠ .body ∧
    (etWorld α β hα0 hα1 hβ0 hβ1).standing ((etWorld α β hα0 hα1 hβ0 hβ1).lineage 2) <
      (etWorld α β hα0 hα1 hβ0 hβ1).standing ((etWorld α β hα0 hα1 hβ0 hβ1).lineage 0) := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_⟩
  · show etPlace 1 ≠ .earth
    simp [etPlace]
  · show etPlace 3 ≠ .earth
    simp [etPlace]
  · show etSubstrate 2 ≠ .body
    simp [etSubstrate]
  · show etChance α β 2 < etChance α β 0
    have h2 : etChance α β 2 = α := by simp [etChance]
    have h0 : etChance α β 0 = 1 := by simp [etChance]
    rw [h2, h0]
    exact hα1

/-- Welfare in the extraterrestrial veil: under contamination (`true`) the individual gains `g` and the
extraterrestrial organism loses `L`; under protection (`false`) nothing changes. -/
noncomputable def etW (g L : ℝ) : Bool → Fin 4 → ℝ
  | true, b => if b = 0 then g else if b = 3 then -L else 0
  | false, _ => 0

/-- **The veil over the extraterrestrial model.** Two laws: `false` protects the moon; `true` contaminates it, giving
the individual `g` and taking `L` from the extraterrestrial organism. One state. -/
noncomputable def etVeil (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (g L : ℝ) :
    OpenVeil (etWorld α β hα0 hα1 hβ0 hβ1) where
  Law := Bool
  feasible := Set.univ
  State := Unit
  states := univ
  mem_states := mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  welfare l _ b := etW g L l b

/-- **(d) Harm to extraterrestrial life for no counted gain is rejected (every chooser; 008.51(b)).** With no gain
(`g = 0`) and a harm `L > 0`, contaminating is not justified: the organism holds a position behind the veil, whatever
its kind. -/
theorem et_harm_rejected {L : ℝ} (hL : 0 < L) : ¬ (etVeil α β hα0 hα1 hβ0 hβ1 0 L).Justified true := by
  refine OpenVeil.not_justified_of_better _ (Set.mem_univ false) ⟨fun s b => ?_, (), 3, ?_⟩
  · show etW 0 L true b ≤ etW 0 L false b
    simp only [etW]
    split_ifs <;> linarith
  · show etW 0 L true 3 < etW 0 L false 3
    simp [etW]
    linarith

/-- **(d) The harm is weighed at the organism's standing (the utilitarian).** Over every horizon, contaminating is
worth `g - β L` more than protecting to the utilitarian chooser: the organism's loss counts at its chance `β`. -/
theorem et_util (g L : ℝ) (T : ℕ) :
    (etVeil α β hα0 hα1 hβ0 hβ1 g L).value T id true - (etVeil α β hα0 hα1 hβ0 hβ1 g L).value T id false =
      g - β * L := by
  unfold OpenVeil.value
  rw [et_upto]
  simp [etVeil, etW, etWorld, etChance, Fin.sum_univ_four]
  ring

end ETModel

/-! ## 7. Models -/

namespace M

/-- The beings: 0, 1, 2 individuals; 3 and 4 two animals with standing (a dolphin and another animal). -/
abbrev B := Fin 5

/-- Their kinds. -/
def kindM : B → Kind := ![.human, .human, .human, .animal, .animal]

/-- **The world**: everyone on Earth, in a body, in the present generation; the individuals are parties and actors,
the animals neither; one legal entity, with the individuals 0 and 1 behind it. -/
abbrev world : World where
  Being := B
  Entity := Unit
  kind := kindM
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party b := b.val < 3
  actor b := b.val < 3
  members _ := {0, 1}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B
  lineage b := b
  lives b := by fin_cases b <;> simp [kindM, Kind.Lives]
  entity_backed _ := ⟨0, by simp⟩
  animal_sentient _ _ := trivial
  animal_not_party b hb := by fin_cases b <;> simp_all [kindM]
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind b b' h := by rw [show b = b' from h]
  finite_lineage _ := Set.toFinite _
  lineage_single b b' h _ := h

/-- The chances behind the veil: 1 for each individual, `α` and `β` for the two animals. -/
noncomputable def chanceM (α β : ℝ) (b : B) : ℝ := if b = 3 then α else if b = 4 then β else 1

/-- In state `s` the individual `s` is bad, and no other being. -/
def badM (s : Fin 3) (b : B) : Prop := b.val = s.val

/-- **The model builder.** Any laws `L` (all feasible); the animals' chances `α, β ∈ (0, 1)`; welfare `g ∈ [0, 1]`,
depending on the law and the being only. Nobody suffers or consents; one bad individual per state. Every axiom of
`Lex.Axioms` holds. -/
noncomputable abbrev con (L : Type) (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (g : L → B → ℝ) (hg0 : ∀ l b, 0 ≤ g l b) (hg1 : ∀ l b, g l b ≤ 1) : Contract world where
  Law := L
  feasible := Set.univ
  State := Fin 3
  states := univ
  mem_states := mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := badM
  bad_actor s b h := by
    show b.val < 3
    rw [show b.val = s.val from h]
    exact s.isLt
  some_bad s := ⟨⟨s.val, by omega⟩, rfl⟩
  some_good s := by
    fin_cases s
    exacts [⟨1, by decide, by unfold badM; decide⟩, ⟨0, by decide, by unfold badM; decide⟩,
      ⟨0, by decide, by unfold badM; decide⟩]
  bad_possible b hb := by
    fin_cases b
    · exact ⟨⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩⟩
    · exact ⟨⟨1, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩⟩
    · exact ⟨⟨2, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩⟩
    · simp at hb
    · simp at hb
  bad_chance_eq b b' hb hb' := by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp_all [badM, Fin.sum_univ_three]
  chance := chanceM α β
  chance_pos b := by unfold chanceM; split_ifs <;> linarith
  standing := chanceM α β
  standing_split L := by
    rw [show (world.finite_lineage L).toFinset = {L} by ext b; simp, Finset.sum_singleton]
  copies_equal b b' h := by rw [show b = b' from h]
  persons_equal b b' hb hb' := by
    fin_cases b <;> fin_cases b' <;> simp_all [kindM, chanceM]
  animal_lower b b' hb hb' := by
    fin_cases b <;> fin_cases b' <;> simp_all [kindM, chanceM]
  welfare l _ b := g l b
  suffering _ _ _ := 0
  share l _ b := g l b
  good _ x e := x + e
  env _ _ _ _ := 0
  use _ _ _ _ := 5
  regen _ x := x + 5
  suffering_nonneg _ _ _ := le_rfl
  suffering_sentient _ _ _ _ := rfl
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := by simp
  good_mono_share _ _ _ _ h := by simpa using h
  good_mono_env _ _ _ _ h := by simpa using h
  use_nonneg _ _ _ _ := by norm_num
  env_nonneg _ _ _ _ := le_rfl
  env_step _ _ _ _ := by ring
  regen_mono _ _ _ h := by simpa using h
  share_nonneg l _ b := hg0 l b
  budget l s _ _ G _ := by
    calc ∑ b ∈ G, g l b ≤ ∑ _b ∈ G, (1 : ℝ) := Finset.sum_le_sum fun b _ => hg1 l b
      _ = G.card := by simp
      _ ≤ 5 := by
        have : G.card ≤ 5 := (Finset.card_le_univ G).trans (by simp)
        exact_mod_cast this
  Action := Unit
  act _ _ _ := ()
  payoffIf l _ b _ := g l b
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := by simp
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by
    have h : 0 < ∑ s ∈ (univ : Finset (Fin 3)), (1 : ℝ) := by simp
    simp only [filter_true]
    linarith
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ _ _ := Set.mem_univ _
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := False
  needs _ _ := ∅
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

section Builder

variable {L : Type} {α β : ℝ} {hα0 : 0 < α} {hα1 : α < 1} {hβ0 : 0 < β} {hβ1 : β < 1} {g : L → B → ℝ}
  {hg0 : ∀ l b, 0 ≤ g l b} {hg1 : ∀ l b, g l b ≤ 1}

/-- **G3 holds in every model built here**: each individual is bad in one state of three. -/
theorem badMinority : BadMinority (con L α β hα0 hα1 hβ0 hβ1 g hg0 hg1) := by
  refine ⟨fun b hb => ?_⟩
  have hb' : b.val < 3 := hb
  have h1 : Contract.pBad (con L α β hα0 hα1 hβ0 hβ1 g hg0 hg1) b = 1 := by
    unfold Contract.pBad
    rw [Finset.sum_filter]
    fin_cases b <;> simp_all [badM, Fin.sum_univ_three]
  rw [h1]
  show (2 : ℝ) * 1 < ∑ _s ∈ (univ : Finset (Fin 3)), (1 : ℝ)
  simp
  norm_num

end Builder

/-- The individuals' chance. -/
theorem chanceM_person (α β : ℝ) (b : B) (hb : b.val < 3) : chanceM α β b = 1 := by
  have h3 : b ≠ 3 := fun h => by rw [h] at hb; exact absurd hb (by decide)
  have h4 : b ≠ 4 := fun h => by rw [h] at hb; exact absurd hb (by decide)
  simp [chanceM, h3, h4]

/-- The dolphin's chance. -/
theorem chanceM_three (α β : ℝ) : chanceM α β 3 = α := by simp [chanceM]

/-- The second animal's chance. -/
theorem chanceM_four (α β : ℝ) : chanceM α β 4 = β := by simp [chanceM]
/-! ### Premise K: consistent and needed -/

/-- The capacity levels of the model: 1 for an individual, 0 for an animal. -/
noncomputable def capM (b : B) : ℝ := if b.val < 3 then 1 else 0

/-- The model with no laws to speak of: one law, nobody gets anything. -/
noncomputable abbrev C0 (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) : Contract world :=
  con Unit α β hα0 hα1 hβ0 hβ1 (fun _ _ => 0) (fun _ _ => le_rfl) (fun _ _ => zero_le_one)

/-- **Premise K is consistent** (every `α ∈ (0, 1)`): with both animals at standing `α`, standing is the monotone
function `x ↦ α + (1 - α) x` of capacity. -/
theorem byCapacity_consistent (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ByCapacity (C0 α α hα0 hα1 hα0 hα1) capM (fun x => α + (1 - α) * x) := by
  refine ⟨fun x y hxy => ?_, fun b => ?_⟩
  · have := mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hα1.le)
    show α + (1 - α) * x ≤ α + (1 - α) * y
    linarith
  · show chanceM α α b = α + (1 - α) * capM b
    fin_cases b <;> simp [chanceM, capM]

/-- **Premise K is needed** (every `α ≠ β`). The core allows two animals of equal capacity to have unequal standing
(by species). Then the veil's own weighting, which is exact (§1), weighs them apart, and no `w` makes standing a
function of capacity: without K, the only exact standing rule may depend on kind. -/
theorem byCapacity_needed (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hne : α ≠ β) :
    ExactRule (C0 α β hα0 hα1 hβ0 hβ1) (C0 α β hα0 hα1 hβ0 hβ1).chance ∧
      (C0 α β hα0 hα1 hβ0 hβ1).chance 3 ≠ (C0 α β hα0 hα1 hβ0 hβ1).chance 4 ∧ capM 3 = capM 4 ∧
      ∀ w, ¬ ByCapacity (C0 α β hα0 hα1 hβ0 hβ1) capM w := by
  have hc : capM 3 = capM 4 := by simp [capM]
  refine ⟨chance_exact, ?_, hc, fun w hK => ?_⟩
  · show chanceM α β 3 ≠ chanceM α β 4
    rw [chanceM_three, chanceM_four]
    exact hne
  · have e3 : chanceM α β 3 = w (capM 3) := hK.standing_eq 3
    have e4 : chanceM α β 4 = w (capM 4) := hK.standing_eq 4
    rw [hc, ← e4, chanceM_three, chanceM_four] at e3
    exact hne e3

/-! ### A rule that discounts an animal below its standing -/

/-- Welfare in the discount model: under `false` individual 0 and the dolphin have 1/2 each; under `true`
individual 0 gains `α/2` and the dolphin loses 1/2. -/
noncomputable def gD (α : ℝ) (l : Bool) (b : B) : ℝ :=
  if b = 0 then (if l then 1 / 2 + α / 2 else 1 / 2) else if b = 3 then (if l then 0 else 1 / 2) else 0

/-- Welfare in the discount model is never negative. -/
theorem gD_nonneg {α : ℝ} (hα0 : 0 ≤ α) (l : Bool) (b : B) : 0 ≤ gD α l b := by
  unfold gD; split_ifs <;> linarith

/-- Welfare in the discount model is at most 1. -/
theorem gD_le {α : ℝ} (hα1 : α < 1) (l : Bool) (b : B) : gD α l b ≤ 1 := by
  unfold gD; split_ifs <;> linarith

/-- The discount model. -/
noncomputable abbrev CD (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) : Contract world :=
  con Bool α β hα0 hα1 hβ0 hβ1 (gD α) (gD_nonneg hα0.le) (gD_le hα1)

/-- A standing rule that counts the dolphin at half its standing (damages for harm to an animal at half its
standing, say), and everyone else at theirs. -/
noncomputable def discount (α β : ℝ) (b : B) : ℝ := if b = 3 then α / 2 else chanceM α β b

/-- The move of the discount model is regressive at 1/2. -/
theorem gD_regressive (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Contract.Regressive (CD α β hα0 hα1 hβ0 hβ1) true false (1 / 2) := by
  intro s c
  show Contract.Sorted (1 / 2) (gD α true c) (gD α false c)
  fin_cases c
  · exact sorted_up (by simp [gD]; linarith) (by simp [gD])
  · exact sorted_of_eq (by simp [gD])
  · exact sorted_of_eq (by simp [gD])
  · exact sorted_down (by simp [gD]) (by simp [gD])
  · exact sorted_of_eq (by simp [gD])

/-- **A discounting rule approves a harm the veil rejects (every `α`, every chooser).** The rule that counts the
dolphin at half its standing finds the move to `true` worth making, yet `false` is superior to `true` and `true` is
not justified. Standing below the veil's (an animal's damages discounted by kind, say) is rejected. -/
theorem discount_model (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < ruleGain (CD α β hα0 hα1 hβ0 hβ1) (discount α β) {0, 3} true false ∧
      (CD α β hα0 hα1 hβ0 hβ1).Superior false true ∧ ¬ (CD α β hα0 hα1 hβ0 hβ1).Justified true := by
  refine band_rejected (C := CD α β hα0 hα1 hβ0 hβ1) (discount α β) (a := 0) (b := 3) (by decide)
    (Set.mem_univ false) (g := α / 2) (L := 1 / 2) (by norm_num) (fun s c h0 h3 => ?_) (fun s => ?_)
    (fun s => ?_) (gD_regressive α β hα0 hα1 hβ0 hβ1) 0 ?_ ?_
  · show gD α true c = gD α false c
    simp only [gD, ite_eq_right h0, ite_eq_right h3]
  · show gD α true 0 = gD α false 0 + α / 2
    simp [gD]
  · show gD α true 3 = gD α false 3 - 1 / 2
    simp [gD]
  · show α / 2 * chanceM α β 0 ≤ 1 / 2 * chanceM α β 3
    rw [chanceM_person α β 0 (by decide), chanceM_three]
    linarith
  · show 1 / 2 * discount α β 3 < α / 2 * discount α β 0
    have h3 : discount α β 3 = α / 2 := by simp [discount]
    have h0 : discount α β 0 = 1 := by simp [discount, chanceM]
    rw [h3, h0]
    linarith

/-- **In the discount model the weighting decides (every `α`).** Under the model's own weighting `false` beats
`true`; under some admissible weighting (the animals scaled down) it does not. -/
theorem weighting_model (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (CD α β hα0 hα1 hβ0 hβ1).Superior false true ∧
      ∃ ω : Weighting world, ¬ (ω.weigh (CD α β hα0 hα1 hβ0 hβ1)).Superior false true := by
  refine ⟨(discount_model α β hα0 hα1 hβ0 hβ1).2.1, ?_⟩
  refine weighting_decides (C := CD α β hα0 hα1 hβ0 hβ1) {0, 3} (fun s c hc => ?_) (fun s c hc hk => ?_)
    ⟨0, 0, by simp, by simp [kindM], ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    show gD α true c = gD α false c
    simp only [gD, ite_eq_right hc.1, ite_eq_right hc.2]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with h | h
    · rw [h]
      show gD α false 0 ≤ gD α true 0
      simp [gD]
      linarith
    · rw [h] at hk
      exact (hk (by simp [kindM])).elim
  · show gD α false 0 < gD α true 0
    simp [gD]
    linarith

/-! ### Double counting an entity -/

/-- Welfare in the entity model: under `false` individuals 0 and 2 have 1/2 each; under `true` individual 0 (a member
of the entity) gains 1/2 and individual 2 (not a member) loses 1/2. -/
noncomputable def gE (l : Bool) (b : B) : ℝ :=
  if b = 0 then (if l then 1 else 1 / 2) else if b = 2 then (if l then 0 else 1 / 2) else 0

/-- Welfare in the entity model is never negative. -/
theorem gE_nonneg (l : Bool) (b : B) : 0 ≤ gE l b := by unfold gE; split_ifs <;> norm_num

/-- Welfare in the entity model is at most 1. -/
theorem gE_le (l : Bool) (b : B) : gE l b ≤ 1 := by unfold gE; split_ifs <;> norm_num

/-- The entity model. -/
noncomputable abbrev CE (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) : Contract world :=
  con Bool α β hα0 hα1 hβ0 hβ1 gE gE_nonneg gE_le

/-- The members' shares in the entity: 1 each for individuals 0 and 1 (`world.members`), 0 for everyone else. -/
noncomputable def shares (b : B) : ℝ := if b = 0 ∨ b = 1 then 1 else 0

/-- **Double counting approves what the veil rejects (every `α`, `β`, every chooser).** The rule that counts the
entity's interest beside its members' (weight 1) is not exact; it finds the move to `true` worth making, yet `false`
is superior and `true` is not justified. -/
theorem entity_model (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ¬ ExactRule (CE α β hα0 hα1 hβ0 hβ1) (withEntity (CE α β hα0 hα1 hβ0 hβ1) 1 shares) ∧
      0 < ruleGain (CE α β hα0 hα1 hβ0 hβ1) (withEntity (CE α β hα0 hα1 hβ0 hβ1) 1 shares) {0, 2} true false ∧
      (CE α β hα0 hα1 hβ0 hβ1).Superior false true ∧ ¬ (CE α β hα0 hα1 hβ0 hβ1).Justified true := by
  have hs0 : shares 0 = 1 := by simp [shares]
  have hs2 : shares 2 = 0 := by simp [shares]
  refine ⟨fun hE => hE 0 2 (withEntity_band one_pos (by rw [hs0]; exact one_pos) hs2), ?_⟩
  have hreg : Contract.Regressive (CE α β hα0 hα1 hβ0 hβ1) true false (1 / 2) := by
    intro s c
    show Contract.Sorted (1 / 2) (gE true c) (gE false c)
    fin_cases c
    · exact sorted_up (by norm_num [gE]) (by norm_num [gE])
    · exact sorted_of_eq (by simp [gE])
    · exact sorted_down (by norm_num [gE]) (by norm_num [gE])
    · exact sorted_of_eq (by simp [gE])
    · exact sorted_of_eq (by simp [gE])
  refine band_rejected (C := CE α β hα0 hα1 hβ0 hβ1) _ (a := 0) (b := 2) (by decide) (Set.mem_univ false)
    (g := 1 / 2) (L := 1 / 2) (by norm_num) (fun s c h0 h2 => ?_) (fun s => ?_) (fun s => ?_) hreg 0 ?_ ?_
  · show gE true c = gE false c
    simp only [gE, ite_eq_right h0, ite_eq_right h2]
  · show gE true 0 = gE false 0 + 1 / 2
    norm_num [gE]
  · show gE true 2 = gE false 2 - 1 / 2
    norm_num [gE]
  · show 1 / 2 * chanceM α β 0 ≤ 1 / 2 * chanceM α β 2
    simp only [chanceM_person α β 0 (by decide), chanceM_person α β 2 (by decide), le_refl]
  · show 1 / 2 * (chanceM α β 2 + 1 * shares 2) < 1 / 2 * (chanceM α β 0 + 1 * shares 0)
    rw [chanceM_person α β 2 (by decide), chanceM_person α β 0 (by decide), hs0, hs2]
    norm_num

/-! ### Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias sorted_up := Contract.sorted_up
@[deprecated (since := "2026-12-11")] alias sorted_down := Contract.sorted_down
@[deprecated (since := "2026-12-11")] alias sorted_of_eq := Contract.sorted_of_eq

end M

/-! ### Onset: a model -/

/-- Four candidates: a human foetus, an AI under training, a forming copy of an AI, an extraterrestrial organism. -/
inductive Cand
  | foetus
  | aiTraining
  | formingCopy
  | etOrganism

/-- The candidates' kinds: the foetus is human, the AI under training and the forming copy are AIs, the organism is
extraterrestrial. -/
def candKind : Cand → OKind
  | .foetus => .core .human
  | .aiTraining => .core .ai
  | .formingCopy => .core .ai
  | .etOrganism => .extraterrestrial

/-- The candidates of the onset model, all at the same capacity level 1/2. -/
noncomputable abbrev onsetCandidates : Candidates OKind := ⟨Cand, candKind, fun _ => 1 / 2⟩

/-- A rule with a threshold per kind: 0 for humans, 1 for every other kind. -/
noncomputable def θK (k : OKind) : ℝ := if k = .core .human then 0 else 1

/-- Standing under the threshold per kind. -/
noncomputable def stPerKind (u : Cand) : ℝ := if θK (candKind u) ≤ (1 / 2 : ℝ) then 1 else 0

/-- Standing under one threshold, 1/2, for every kind. -/
noncomputable def stOne (u : Cand) : ℝ := if (1 / 2 : ℝ) ≤ onsetCandidates.cap u then 1 else 0

/-- **Onset by capacity: consistent and needed.** The rule with one threshold is by capacity, and under it every
candidate (the foetus, the AI under training, the forming copy, the extraterrestrial organism) holds standing; the rule
with a threshold per kind is not by capacity: it gives the foetus standing and the AI under training, of the same
capacity, none. -/
theorem onsetModel :
    onsetCandidates.ByCap stOne ∧ (∀ u, 0 < stOne u) ∧ ¬ onsetCandidates.ByCap stPerKind ∧
      0 < stPerKind .foetus ∧ ¬ 0 < stPerKind .aiTraining := by
  have hfo : 0 < stPerKind .foetus := by
    norm_num [stPerKind, θK, candKind]
  have hai : ¬ 0 < stPerKind .aiTraining := by
    norm_num [stPerKind, θK, candKind]
  refine ⟨⟨fun x => if (1 / 2 : ℝ) ≤ x then 1 else 0, fun x y hxy => ?_, fun u => rfl⟩,
    fun u => by norm_num [stOne], ?_, hfo, hai⟩
  · show (if (1 / 2 : ℝ) ≤ x then (1 : ℝ) else 0) ≤ (if (1 / 2 : ℝ) ≤ y then (1 : ℝ) else 0)
    split_ifs with h1 h2 <;> linarith
  · refine perKind_not_byCap (X := onsetCandidates) θK (st := stPerKind) (fun u => ?_)
      (u := Cand.foetus) (u' := Cand.aiTraining) rfl ?_ ?_
    · show 0 < stPerKind u ↔ θK (candKind u) ≤ (1 / 2 : ℝ)
      unfold stPerKind
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => one_pos⟩
      · exact ⟨fun h0 => absurd h0 (lt_irrefl 0), fun h' => absurd h' h⟩
    · show θK (candKind .foetus) ≤ (1 / 2 : ℝ)
      norm_num [θK, candKind]
    · show (1 / 2 : ℝ) < θK (candKind .aiTraining)
      norm_num [θK, candKind]

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias ruleGain := Lex.Contract.ruleGain
@[deprecated (since := "2026-12-11")] alias delta_id_eq := Lex.Contract.delta_id_eq
@[deprecated (since := "2026-12-11")] alias not_superior_of_ruleGain := Lex.Contract.not_superior_of_ruleGain
@[deprecated (since := "2026-12-11")] alias superior_iff_ruleGain := Lex.Contract.superior_iff_ruleGain
@[deprecated (since := "2026-12-11")] alias ruleGain_sure := Lex.Contract.ruleGain_sure
@[deprecated (since := "2026-12-11")] alias mass_pos_of := Lex.Contract.mass_pos_of
@[deprecated (since := "2026-12-11")] alias sure_superior_iff := Lex.Contract.sure_superior_iff
@[deprecated (since := "2026-12-11")] alias Band := Lex.Contract.Band
@[deprecated (since := "2026-12-11")] alias ExactRule := Lex.Contract.ExactRule
@[deprecated (since := "2026-12-11")] alias band_iff_real := Lex.Contract.band_iff_real
@[deprecated (since := "2026-12-11")] alias band_iff := Lex.Contract.band_iff
@[deprecated (since := "2026-12-11")] alias exact_iff := Lex.Contract.exact_iff
@[deprecated (since := "2026-12-11")] alias exact_iff_proportional := Lex.Contract.exact_iff_proportional
@[deprecated (since := "2026-12-11")] alias chance_exact := Lex.Contract.chance_exact
@[deprecated (since := "2026-12-11")] alias band_rejected := Lex.Contract.band_rejected
@[deprecated (since := "2026-12-11")] alias ByCapacity := Lex.ByCapacity
@[deprecated (since := "2026-12-11")] alias ByCapacity.standing_eq_of_cap := Lex.ByCapacity.standing_eq_of_cap
@[deprecated (since := "2026-12-11")] alias ByCapacity.chance_eq := Lex.ByCapacity.chance_eq
@[deprecated (since := "2026-12-11")] alias ByCapacity.exact_eq := Lex.ByCapacity.exact_eq
@[deprecated (since := "2026-12-11")] alias ByCapacity.standing_lt_iff := Lex.ByCapacity.standing_lt_iff
@[deprecated (since := "2026-12-11")] alias core_person_cap := Lex.ByCapacity.core_person_cap
@[deprecated (since := "2026-12-11")] alias core_animal_cap := Lex.ByCapacity.core_animal_cap
@[deprecated (since := "2026-12-11")] alias core_not_body_not_animal := Lex.World.not_animal_of_not_body
@[deprecated (since := "2026-12-11")] alias core_low_cap_animal := Lex.ByCapacity.core_low_cap_animal
@[deprecated (since := "2026-12-11")] alias Weighting := Lex.Weighting
@[deprecated (since := "2026-12-11")] alias Weighting.weigh := Lex.Weighting.weigh
@[deprecated (since := "2026-12-11")] alias Weighting.ofContract := Lex.Weighting.ofContract
@[deprecated (since := "2026-12-11")] alias on_ofContract := Lex.Weighting.on_ofContract
@[deprecated (since := "2026-12-11")] alias robust := Lex.Weighting.robust
@[deprecated (since := "2026-12-11")] alias paretoBetter_on := Lex.Weighting.paretoBetter_on
@[deprecated (since := "2026-12-11")] alias efficient_on := Lex.Weighting.efficient_on
@[deprecated (since := "2026-12-11")] alias protectsExAnte_on := Lex.Weighting.protectsExAnte_on
@[deprecated (since := "2026-12-11")] alias floor_on := Lex.Weighting.floor_on
@[deprecated (since := "2026-12-11")] alias not_justified_on_of_better := Lex.Weighting.not_justified_on_of_better
@[deprecated (since := "2026-12-11")] alias not_superior_on_of_floor := Lex.Weighting.not_superior_on_of_floor
@[deprecated (since := "2026-12-11")] alias superior_on_mono := Lex.Weighting.superior_on_mono
@[deprecated (since := "2026-12-11")] alias superior_on_of_raise := Lex.Weighting.superior_on_of_raise
@[deprecated (since := "2026-12-11")] alias factor := Lex.Weighting.factor
@[deprecated (since := "2026-12-11")] alias standing_pos := Lex.Weighting.standing_pos
@[deprecated (since := "2026-12-11")] alias sum_lineage_factor := Lex.Weighting.sum_lineage_factor
@[deprecated (since := "2026-12-11")] alias scaleAnimals := Lex.Weighting.scaleAnimals
@[deprecated (since := "2026-12-11")] alias ruleGain_scale := Lex.Weighting.ruleGain_scale
@[deprecated (since := "2026-12-11")] alias pos_add_share := Lex.Weighting.pos_add_share
@[deprecated (since := "2026-12-11")] alias weighting_decides := Lex.Weighting.weighting_decides
@[deprecated (since := "2026-12-11")] alias OpenWorld := Lex.OpenWorld
@[deprecated (since := "2026-12-11")] alias OpenWorld.upto := Lex.OpenWorld.upto
@[deprecated (since := "2026-12-11")] alias OpenWorld.mem_upto := Lex.OpenWorld.mem_upto
@[deprecated (since := "2026-12-11")] alias OpenWorld.ofCore := Lex.OpenWorld.ofCore
@[deprecated (since := "2026-12-11")] alias OpenVeil := Lex.OpenVeil
@[deprecated (since := "2026-12-11")] alias OpenVeil.value := Lex.OpenVeil.value
@[deprecated (since := "2026-12-11")] alias OpenVeil.Prefers := Lex.OpenVeil.Prefers
@[deprecated (since := "2026-12-11")] alias OpenVeil.Superior := Lex.OpenVeil.Superior
@[deprecated (since := "2026-12-11")] alias OpenVeil.Justified := Lex.OpenVeil.Justified
@[deprecated (since := "2026-12-11")] alias OpenVeil.ParetoBetter := Lex.OpenVeil.ParetoBetter
@[deprecated (since := "2026-12-11")] alias OpenVeil.superior_of_paretoBetter := Lex.OpenVeil.superior_of_paretoBetter
@[deprecated (since := "2026-12-11")] alias OpenVeil.not_justified_of_better := Lex.OpenVeil.not_justified_of_better
@[deprecated (since := "2026-12-11")] alias OpenVeil.ofContract := Lex.OpenVeil.ofContract
@[deprecated (since := "2026-12-11")] alias OpenVeil.justified_ofContract := Lex.OpenVeil.justified_ofContract

end Lex.Standing
