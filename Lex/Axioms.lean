/-
Lex: the axiom system.

The code's principles and premises, axiomatized: the contract under the veil is the one normative axiom, alongside
premises about the world; each principle becomes a theorem wherever it can be derived, and where it cannot, a
priority rule whose rank is set once.

The axioms are the fields of structures, not Lean `axiom` declarations: `World` (premises about the world) and
`Contract` (the veil, with the premises about states, bad actors, incentives, the environment, and the vocabulary of
the principles). The one normative axiom is `Contract.Justified`. `Principles` collects the principles as properties
of a law: the targets of the derivations. `Lex.Model` gives a model in which every axiom holds and a justified law
satisfies every principle, so they are consistent together.

**Version 2** (the second part of this file). `World` and `Contract` keep every
field. Added: the lemmas the first twelve modules share (moved here from them); the forms of the principles that
the derivations support, beside the original forms (which stay, since results about them remain true); the vocabulary
of institutions in separate structures (`Liberties`, `Holders`, `Levels`, `Announcements`, together `Institutions`),
each with its own axioms; premises that are world facts as named premise structures; the standard forms of a priority
rule (`JustifiedWithin`, `JustifiedFallback`, `JustifiedTieBreak`, `FreestJustified`); `PrinciplesV2`; and the
tie-break cascade below the veil (`Contract.Cascade`).

**Version 3** (the third part of this file): the lemmas the next modules share;
the one transfers premise; control (holders under common control count as one); the priority rules above the veil with
"irreversible"; G3, windfalls and disapproval as premise structures; `PrinciplesV3`; the composed order of decision
(rules, veil, cascade with step 1, step 6). `World` and `Contract` still keep every field; `Institutions` gains the
control map.

**Versions 4 and 5** are described at the head of their
own parts below: the order of decision with a list of the priority rules (paternalism; torture; killing an
innocent to save others), the open class of kinds, one hidden-ability premise, and the shared tools of
the modules. `World` and `Contract` still keep every field.
-/
import Lex.Basic

open Finset

namespace Lex

/-- The world the contract is made in: the starting point and premises. -/
structure World where
  /-- The beings: every being that holds a position behind the veil, in every generation. -/
  Being : Type
  /-- Legal entities: companies, associations, public bodies. They are not beings and hold no position. -/
  Entity : Type
  kind : Being → Kind
  substrate : Being → Substrate
  /-- Where the being's body or hardware is. -/
  place : Being → Place
  /-- The being's generation; generation 0 is the present one. -/
  gen : Being → ℕ
  /-- The being can feel pain and suffer. -/
  sentient : Being → Prop
  /-- The being takes part in making the contract. -/
  party : Being → Prop
  /-- The being acts, and so may be a good or a bad actor. -/
  actor : Being → Prop
  /-- The beings who stand behind a legal entity. -/
  members : Entity → Set Being
  /-- Rights, and which beings are capable of holding each (a dolphin is not capable of a vote, say). -/
  Right : Type
  capable : Being → Right → Prop
  /-- Liberties: things a being may be free to do. -/
  Liberty : Type
  /-- Lineages: the copies of an AI (or of a merged being) form one lineage; every individual and every animal is a
  lineage of one. -/
  Lineage : Type
  lineage : Being → Lineage
  /-- **W1.** Every being lives in a substrate its kind can live in. -/
  lives : ∀ b, (kind b).Lives (substrate b)
  /-- **W2.** Every legal entity has beings behind it: its standing derives from theirs. -/
  entity_backed : ∀ e, (members e).Nonempty
  /-- **W3.** Animals with standing can suffer: that is why they deserve rights. -/
  animal_sentient : ∀ b, kind b = .animal → sentient b
  /-- **W4.** Animals are protected by the contract without taking part in making it. -/
  animal_not_party : ∀ b, kind b = .animal → ¬ party b
  /-- **W5.** One planet for now: every being of the present generation is on Earth. Read as a premise about
  terrestrial beings: every being of a core world is terrestrial; extraterrestrial life of the present
  generation is admitted by the open form of the world (`OpenWorld.earth_now`, version 5). -/
  earth_now : ∀ b, gen b = 0 → place b = .earth
  /-- **W6.** Finitely many beings up to any generation. -/
  finite_upto : ∀ T, {b | gen b ≤ T}.Finite
  /-- **W7.** Copies are of one kind, there are finitely many in a lineage, and individuals and animals are not
  copied. -/
  lineage_kind : ∀ b b', lineage b = lineage b' → kind b = kind b'
  finite_lineage : ∀ L, {b | lineage b = L}.Finite
  lineage_single : ∀ b b', lineage b = lineage b' → (kind b = .human ∨ kind b = .animal) → b = b'

namespace World

variable (W : World)

/-- The positions behind the veil over the horizon `T`: the beings of generations `0, …, T`. -/
noncomputable def upto (T : ℕ) : Finset W.Being := (W.finite_upto T).toFinset

theorem mem_upto {T : ℕ} {b : W.Being} : b ∈ W.upto T ↔ W.gen b ≤ T := by
  simp [upto]

end World

open Classical in
/-- The social contract under a veil of ignorance that includes later generations, with the vocabulary of the
principles: the laws, what each gives every being, the environment, rights, measures, offices and levels. -/
structure Contract (W : World) where
  /-- The laws: complete legal orders that could be adopted. -/
  Law : Type
  feasible : Set Law
  /-- **G.** The states of the world, which the veil hides too: above all, which actors are bad. A law is fixed
  before the state is known (ex ante), so its provisions (`holds`, `free`, `checks`, `needs`, `assigned`, `inForce`,
  `without`) do not depend on the state; only what happens under it does (`welfare`, `suffering`, `share`, `env`,
  `use`). -/
  State : Type
  states : Finset State
  mem_states : ∀ s, s ∈ states
  prob : State → ℝ
  prob_pos : ∀ s, 0 < prob s
  bad : State → W.Being → Prop
  /-- **G1.** There are good and bad actors: in every state some actor is bad and some actor is good. Only actors
  are bad. -/
  bad_actor : ∀ s b, bad s b → W.actor b
  some_bad : ∀ s, ∃ b, bad s b
  some_good : ∀ s, ∃ b, W.actor b ∧ ¬ bad s b
  /-- **G2.** Good and bad actors cannot be told apart ex ante: every actor may turn out good or bad, and every actor
  has the same chance of being bad. -/
  bad_possible : ∀ b, W.actor b → (∃ s, bad s b) ∧ ∃ s, ¬ bad s b
  bad_chance_eq : ∀ b b', W.actor b → W.actor b' →
    ∑ s ∈ states.filter (bad · b), prob s = ∑ s ∈ states.filter (bad · b'), prob s
  /-- **V.** The veil: every being of every generation has a positive chance of being who one turns out to be. -/
  chance : W.Being → ℝ
  chance_pos : ∀ b, 0 < chance b
  /-- **Standing**: animals have a lower standing than humans, and it is up to the AIs how much they dilute
  their standing with further copies. Each lineage has a standing. Its copies share it equally, so copying never
  adds standing; individuals, AIs and merged beings have equal standing; animals have less than individuals. -/
  standing : W.Lineage → ℝ
  standing_split : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, chance b = standing L
  copies_equal : ∀ b b', W.lineage b = W.lineage b' → chance b = chance b'
  persons_equal : ∀ b b', W.kind b ≠ .animal → W.kind b' ≠ .animal →
    standing (W.lineage b) = standing (W.lineage b')
  animal_lower : ∀ b b', W.kind b = .animal → W.kind b' = .human →
    standing (W.lineage b) < standing (W.lineage b')
  /-- A being's welfare under a law: what it gets, less its pain and suffering. -/
  welfare : Law → State → W.Being → ℝ
  suffering : Law → State → W.Being → ℝ
  /-- The resources a law gives a being. -/
  share : Law → State → W.Being → ℝ
  /-- What a being makes of its share in a given state of its place's environment. -/
  good : W.Being → ℝ → ℝ → ℝ
  /-- The state of a place's environment in a generation under a law, and what the generation takes from it. -/
  env : Law → State → Place → ℕ → ℝ
  use : Law → State → Place → ℕ → ℝ
  regen : Place → ℝ → ℝ
  /-- **S1.** Suffering is never negative, and only sentient beings suffer. -/
  suffering_nonneg : ∀ l s b, 0 ≤ suffering l s b
  suffering_sentient : ∀ l s b, ¬ W.sentient b → suffering l s b = 0
  /-- Consent: the being agrees to what the law does to it. Only beings that can take part in an agreement can
  consent, so animals cannot (W4). -/
  consents : Law → State → W.Being → Prop
  consents_party : ∀ l s b, consents l s b → W.party b
  /-- **E1.** Each place has one environment, shared by every being there (in cyberspace, through its hardware),
  and what a being makes of its share depends on that environment in its generation. -/
  welfare_eq : ∀ l s b, welfare l s b = good b (share l s b) (env l s (W.place b) (W.gen b)) - suffering l s b
  good_mono_share : ∀ b e, Monotone fun s => good b s e
  good_mono_env : ∀ b s, Monotone (good b s)
  /-- **E2.** The environment is finite: what one generation takes is gone from what the next one finds, beyond
  what regrows, and no generation can take more than there is. -/
  use_nonneg : ∀ l s p n, 0 ≤ use l s p n
  env_nonneg : ∀ l s p n, 0 ≤ env l s p n
  env_step : ∀ l s p n, env l s p (n + 1) = regen p (env l s p n) - use l s p n
  regen_mono : ∀ p, Monotone (regen p)
  /-- **E3.** Resources come from the place's environment: a generation's shares at a place add up to no more
  than it takes from there. -/
  share_nonneg : ∀ l s b, 0 ≤ share l s b
  budget : ∀ l s p n (g : Finset W.Being), (∀ b ∈ g, W.place b = p ∧ W.gen b = n) →
    ∑ b ∈ g, share l s b ≤ use l s p n
  /-- What an actor does under a law in a state, and what it would get by its own lights (its payoff) had it acted
  otherwise, the others acting as they do. -/
  Action : Type
  act : Law → State → W.Being → Action
  payoffIf : Law → State → W.Being → Action → ℝ
  /-- What a bad actor gains from harming others. It is part of the actor's payoff, and so of its incentives, but
  the veil does not count it: `welfare` leaves it out. Good actors gain nothing from harm. -/
  malice : Law → State → W.Being → ℝ
  malice_nonneg : ∀ l s b, 0 ≤ malice l s b
  malice_good : ∀ l s b, ¬ bad s b → malice l s b = 0
  payoff_act : ∀ l s b, payoffIf l s b (act l s b) = welfare l s b + malice l s b
  /-- Whether an actor follows its self-interest in a state. -/
  selfish : State → W.Being → Prop
  /-- **I1. Incentives.** An actor that follows its self-interest could not do better for itself by acting
  otherwise: a law works only through the incentives it gives, and its outcomes are what self-interested actors
  then do. -/
  self_interest : ∀ l s b, W.actor b → selfish s b → ∀ a, payoffIf l s b a ≤ payoffIf l s b (act l s b)
  /-- **I2. Mostly.** Every actor follows its self-interest with a chance above one half. -/
  mostly_selfish : ∀ b, W.actor b →
    ∑ s ∈ states, prob s < 2 * ∑ s ∈ states.filter (selfish · b), prob s
  /-- The rights a law gives a being, and the liberties it leaves it free to exercise. -/
  holds : Law → W.Being → W.Right → Prop
  free : Law → W.Being → W.Liberty → Prop
  /-- Measures: the parts of a law that impose burdens. `without l m` is the law `l` without the measure `m`. -/
  Measure : Type
  inForce : Law → Measure → Prop
  without : Law → Measure → Law
  without_feasible : ∀ l m, l ∈ feasible → inForce l m → without l m ∈ feasible
  /-- Offices and acts. `checks l o' o`: under `l` the office `o'` can stop the acts of the office `o`.
  `needs l a`: the offices that must concur for the act `a`. -/
  Office : Type
  Act : Type
  coercive : Act → Prop
  checks : Law → Office → Office → Prop
  needs : Law → Act → Set Office
  /-- Power: the share of a domain's power (economic, political, computational, information, force) a holder (a
  being or a legal entity) has under a law in a state. Holders under common control count as one (copies of an AI
  run by one controller, a group of companies). Shares are outcomes, so they depend on the state: bad actors may
  accumulate. -/
  power : Law → State → Domain → (W.Being ⊕ W.Entity) → ℝ
  power_nonneg : ∀ l s d h, 0 ≤ power l s d h
  power_total : ∀ l s d (H : Finset (W.Being ⊕ W.Entity)), ∑ h ∈ H, power l s d h ≤ 1
  /-- Levels of government (local, regional, planetary, between planets) and the tasks assigned to them. -/
  Level : Type
  Task : Type
  smaller : Level → Level → Prop
  scope : Level → Set W.Being
  affected : Task → Set W.Being
  able : Level → Task → Prop
  assigned : Law → Task → Level
  /-- **L1.** A smaller level reaches fewer beings, no level is smaller than itself, and a level can handle a task
  only if it reaches everyone the task affects. -/
  smaller_scope : ∀ j k, smaller j k → scope j ⊆ scope k
  smaller_irrefl : ∀ j, ¬ smaller j j
  able_scope : ∀ j t, able j t → affected t ⊆ scope j

namespace Contract

variable {W : World} (C : Contract W)

/-- What the law `l` is worth to the chooser `φ` behind the veil over the horizon `T`: behind the veil one does
not know the state (which actors are bad) or which being one is. -/
noncomputable def value (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (C.welfare l s b)

/-- Every chooser behind the veil weakly prefers `l` to `l'` over every long enough horizon, the horizon the same for
every chooser (the uniform order). -/
def Prefers (l l' : C.Law) : Prop :=
  ∀ᶠ T in Filter.atTop, ∀ φ, Chooser φ → C.value T φ l' ≤ C.value T φ l

/-- `l` is superior to `l'`: every chooser weakly prefers it, and some chooser strictly, over every long enough
horizon. -/
def Superior (l l' : C.Law) : Prop :=
  C.Prefers l l' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in Filter.atTop, C.value T φ l' < C.value T φ l

variable {C} in
/-- A uniform preference gives each chooser's eventual preference (the old, pointwise order follows from the new). -/
theorem Prefers.apply {l l' : C.Law} (h : C.Prefers l l') (φ : ℝ → ℝ) (hφ : Chooser φ) :
    ∀ᶠ T in Filter.atTop, C.value T φ l' ≤ C.value T φ l :=
  h.mono fun _ hT => hT φ hφ

variable {C} in
/-- A preference at every horizon, for every chooser, is a uniform preference. -/
theorem Prefers.of_forall {l l' : C.Law} (h : ∀ T φ, Chooser φ → C.value T φ l' ≤ C.value T φ l) :
    C.Prefers l l' :=
  Filter.Eventually.of_forall fun T φ hφ => h T φ hφ

variable {C} in
/-- A preference for every chooser past one horizon `N` (the same for all) is a uniform preference. -/
theorem Prefers.of_ge {l l' : C.Law} (N : ℕ) (h : ∀ T, N ≤ T → ∀ φ, Chooser φ → C.value T φ l' ≤ C.value T φ l) :
    C.Prefers l l' :=
  Filter.eventually_atTop.2 ⟨N, h⟩

/-- **V. The social contract under the veil.** A law is justified when it is feasible and no feasible law is
superior to it: the contract does not reject it. -/
def Justified (l : C.Law) : Prop :=
  l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ¬ C.Superior l' l

/-- `l'` is better than `l` for some being in some state, and worse for none in any. -/
def ParetoBetter (l' l : C.Law) : Prop :=
  (∀ s b, C.welfare l s b ≤ C.welfare l' s b) ∧ ∃ s b, C.welfare l s b < C.welfare l' s b

/-- **P1. Equal rights.** Beings capable of a right all hold it under the law, or none does: kind, substrate, place
and generation make no difference. -/
def EqualRights (l : C.Law) : Prop :=
  ∀ r b b', W.capable b r → W.capable b' r → (C.holds l b r ↔ C.holds l b' r)

/-- **P2. Proportionality.** Every measure in force is suitable (better for someone than the law without it),
necessary (no feasible law is better for some and worse for none), and appropriate (every chooser behind the veil
weakly prefers the law with it to the law without it). -/
def Proportionate (l : C.Law) : Prop :=
  ∀ m, C.inForce l m →
    (∃ s b, C.welfare (C.without l m) s b < C.welfare l s b) ∧
    (¬ ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l) ∧
    C.Prefers l (C.without l m)

/-- Under `l'` power in domain `d` is less concentrated than under `l`: no holder has more, in any state, and some
holder has less, in some state. -/
def LessConcentrated (d : Domain) (l' l : C.Law) : Prop :=
  (∀ s h, C.power l' s d h ≤ C.power l s d h) ∧ ∃ s h, C.power l' s d h < C.power l s d h

/-- No holder has more than `κ d` of the power of domain `d`, in any state: a cap, for the derivation of where the
veil puts it. -/
def Deconcentrated (κ : Domain → ℝ) (l : C.Law) : Prop :=
  ∀ s d h, C.power l s d h ≤ κ d

/-- **P3. Checks and balances.** Every office can be stopped by another office, every coercive act needs two
different offices to concur, and no domain's power is too concentrated. "Too concentrated" is
derived, not set: concentration is too much where a feasible law with less of it is superior. Where the veil
puts that cap, given the gains of scale and the chance that a holder is bad, is for `Lex.Concentration`. -/
def Checked (l : C.Law) : Prop :=
  (∀ o, ∃ o', o' ≠ o ∧ C.checks l o' o) ∧
  (∀ a, C.coercive a → ∃ o o', o ≠ o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) ∧
  (∀ d, ¬ ∃ l' ∈ C.feasible, C.LessConcentrated d l' l ∧ C.Superior l' l)

/-- **P4. Subsidiarity.** Every task goes to a level able to handle it, and no smaller level is able to. -/
def Subsidiary (l : C.Law) : Prop :=
  ∀ t, C.able (C.assigned l t) t ∧ ∀ j, C.smaller j (C.assigned l t) → ¬ C.able j t

/-- A being's expected welfare under a law, before the state is known. -/
noncomputable def expWelfare (l : C.Law) (b : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * C.welfare l s b

/-- **P5. Protection from pain and suffering**, in the qualified form adopted: a law makes a
being suffer only with its consent, for its own greater good, or to spare others at least equal suffering. Whenever a
feasible law would spare the being some of that suffering, the being consents, or its expected welfare is no lower
under the law (judged ex ante, as the law is), or the sparing law makes some being suffer at least as much. -/
def Protects (l : C.Law) : Prop :=
  ∀ s b, ∀ l' ∈ C.feasible, C.suffering l' s b < C.suffering l s b →
    C.consents l s b ∨ C.expWelfare l' b ≤ C.expWelfare l b ∨ ∃ b', C.suffering l s b ≤ C.suffering l' s b'

/-- **P6. Efficiency.** No feasible law is better for some being and worse for none: nothing is wasted that could
have made a being better off at no being's cost. -/
def Efficient (l : C.Law) : Prop :=
  ¬ ∃ l' ∈ C.feasible, C.ParetoBetter l' l

/-- **P7. Freedom.** A being's liberty is curtailed only where that is required to protect others: every feasible
law that leaves the being free to exercise it, and keeps every liberty the law leaves anyone, is worse for some other
being. -/
def MaxFreedom (l : C.Law) : Prop :=
  ∀ b x, ¬ C.free l b x → ∀ l' ∈ C.feasible, C.free l' b x → (∀ c y, C.free l c y → C.free l' c y) →
    ∃ s b', b' ≠ b ∧ C.welfare l' s b' < C.welfare l s b'

/-- **E4. Protecting Earth's environment.** It never falls below its present state. -/
def ProtectsEnv (l : C.Law) : Prop :=
  ∀ s n, C.env l s .earth 0 ≤ C.env l s .earth n

variable {C}

theorem weight_pos (s : C.State) (b : W.Being) : 0 < C.prob s * C.chance b :=
  mul_pos (C.prob_pos s) (C.chance_pos b)

theorem value_le_of_le {l l' : C.Law} (h : ∀ s b, C.welfare l' s b ≤ C.welfare l s b) {φ : ℝ → ℝ}
    (hφ : Chooser φ) (T : ℕ) : C.value T φ l' ≤ C.value T φ l :=
  Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hφ.1 (h s b)) (weight_pos s b).le

/-- **Unanimity.** If no being is worse off under `l` than under `l'`, every chooser weakly prefers `l`. -/
theorem prefers_of_le {l l' : C.Law} (h : ∀ s b, C.welfare l' s b ≤ C.welfare l s b) : C.Prefers l l' :=
  Prefers.of_forall fun T _ hφ => value_le_of_le h hφ T

/-- **Pareto.** A law better for some being and worse for none is superior. -/
theorem superior_of_paretoBetter {l l' : C.Law} (h : C.ParetoBetter l l') : C.Superior l l' := by
  refine ⟨prefers_of_le h.1, id, chooser_id, ?_⟩
  obtain ⟨s, b, hb⟩ := h.2
  refine Filter.eventually_atTop.2 ⟨W.gen b, fun T hT => ?_⟩
  refine Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (h.1 s' c) (weight_pos s' c).le) ⟨s, C.mem_states s, ?_⟩
  refine Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (h.1 s c) (weight_pos s c).le) ?_
  exact ⟨b, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hb (weight_pos s b)⟩

/-- A law no worse for any being than `l` is not superior to `l`. -/
theorem not_superior_of_le {l l' : C.Law} (h : ∀ s b, C.welfare l' s b ≤ C.welfare l s b) :
    ¬ C.Superior l' l := by
  rintro ⟨-, φ, hφ, hev⟩
  obtain ⟨T, hT⟩ := hev.exists
  exact absurd (value_le_of_le h hφ T) (not_le.2 hT)

/-- **P6 derived from V.** A law the contract under the veil does not reject is efficient. -/
theorem Justified.efficient {l : C.Law} (h : C.Justified l) : C.Efficient l :=
  fun ⟨l', hl', hb⟩ => h.2 l' hl' (superior_of_paretoBetter hb)

/-- **P3's deconcentration derived from V.** A justified law has no domain in which power is too concentrated. -/
theorem Justified.not_too_concentrated {l : C.Law} (h : C.Justified l) (d : Domain) :
    ¬ ∃ l' ∈ C.feasible, C.LessConcentrated d l' l ∧ C.Superior l' l :=
  fun ⟨l', hl', _, hs⟩ => h.2 l' hl' hs

/-- **A priority rule.** Where a principle cannot be derived, it can rank above the veil: the contract then chooses
among the feasible laws that satisfy it (`S`). `JustifiedWithin S l`: `l` is feasible, in `S`, and no feasible law in
`S` is superior to it. -/
def JustifiedWithin (S : Set C.Law) (l : C.Law) : Prop :=
  l ∈ C.feasible ∧ l ∈ S ∧ ∀ l' ∈ C.feasible, l' ∈ S → ¬ C.Superior l' l

/-- **P2's necessity derived from V.** -/
theorem Justified.necessary {l : C.Law} (h : C.Justified l) : ¬ ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l :=
  h.efficient

end Contract

/-- **The principles for a law**: the seven principles (P1–P7) and the protection of Earth's
environment (E4). They are the targets of the derivations: each is to be proved of every justified law
(`Contract.Justified`) under premises about the world, or else made a priority rule (`Contract.JustifiedWithin`). -/
structure Principles {W : World} (C : Contract W) (l : C.Law) : Prop where
  equal_rights : C.EqualRights l
  proportionality : C.Proportionate l
  checks_and_balances : C.Checked l
  subsidiarity : C.Subsidiary l
  protection_from_suffering : C.Protects l
  efficiency : C.Efficient l
  freedom : C.MaxFreedom l
  environment : C.ProtectsEnv l

end Lex

/-! # Version 2

Each lemma or definition below names the module it was moved from. -/

namespace Lex

/-! ## Shared lemmas about choosers and lineages -/

/-- **The finite-maximum lemma** (from `Lex.Existence`). For an irreflexive, transitive relation `r` (`r x m`: `x` is
above `m`) on a finite set `F`, every `a₀ ∈ F` is at or below an element of `F` that nothing in `F` is above. -/
theorem exists_maximal_above {α : Type*} (r : α → α → Prop) (irr : ∀ a, ¬ r a a)
    (trans : ∀ a b c, r a b → r b c → r a c) {F : Set α} (hF : F.Finite) {a₀ : α} (h₀ : a₀ ∈ F) :
    ∃ m ∈ F, (m = a₀ ∨ r m a₀) ∧ ∀ x ∈ F, ¬ r x m := by
  classical
  let F' := hF.toFinset
  let G := F'.filter fun x => x = a₀ ∨ r x a₀
  have hG : G.Nonempty := ⟨a₀, Finset.mem_filter.2 ⟨hF.mem_toFinset.2 h₀, Or.inl rfl⟩⟩
  obtain ⟨m, hmG, hmax⟩ := G.exists_max_image (fun x => (F'.filter fun y => r x y).card) hG
  obtain ⟨hmF, hm0⟩ := Finset.mem_filter.1 hmG
  refine ⟨m, hF.mem_toFinset.1 hmF, hm0, fun x hx hxm => ?_⟩
  have hx0 : r x a₀ := hm0.elim (fun h => h ▸ hxm) (fun h => trans _ _ _ hxm h)
  have hxG : x ∈ G := Finset.mem_filter.2 ⟨hF.mem_toFinset.2 hx, Or.inr hx0⟩
  have hlt : (F'.filter fun y => r m y).card < (F'.filter fun y => r x y).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨m, Finset.mem_filter.2 ⟨hmF, hxm⟩, fun h => irr m (Finset.mem_filter.1 h).2⟩
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, trans _ _ _ hxm hy.2⟩
  exact absurd (hmax x hxG) (not_le.2 hlt)

/-- **A supergradient** (from `Lex.Environment`). Every chooser lies below a line of nonnegative slope through any
point of its graph: there is `k ≥ 0` with `φ y ≤ φ t + k (y - t)` for every `y`. -/
theorem chooser_supergradient {φ : ℝ → ℝ} (hφ : Chooser φ) (t : ℝ) :
    ∃ k, 0 ≤ k ∧ ∀ y, φ y ≤ φ t + k * (y - t) := by
  set S : Set ℝ := (fun y => (φ t - φ y) / (t - y)) '' Set.Iio t with hS
  have hne : S.Nonempty := ⟨_, t - 1, by simp, rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨(φ (t + 1) - φ t) / (t + 1 - t), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hφ.2.slope_anti_adjacent (Set.mem_univ _) (Set.mem_univ _) (Set.mem_Iio.1 hy) (by linarith)
  refine ⟨sInf S, le_csInf hne ?_, fun y => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy' := Set.mem_Iio.1 hy
    exact div_nonneg (sub_nonneg.2 (hφ.1 hy'.le)) (sub_nonneg.2 hy'.le)
  · rcases lt_trichotomy y t with hy | rfl | hy
    · have h1 : sInf S ≤ (φ t - φ y) / (t - y) := csInf_le hbdd ⟨y, hy, rfl⟩
      rw [le_div_iff₀ (sub_pos.2 hy)] at h1
      nlinarith
    · simp
    · have h1 : (φ y - φ t) / (y - t) ≤ sInf S := by
        refine le_csInf hne ?_
        rintro _ ⟨z, hz, rfl⟩
        exact hφ.2.slope_anti_adjacent (Set.mem_univ _) (Set.mem_univ _) (Set.mem_Iio.1 hz) hy
      rw [div_le_iff₀ (sub_pos.2 hy)] at h1
      nlinarith

/-- The number of copies in `b`'s lineage, 1 for every individual and every animal (from `Lex.EqualRights`). -/
noncomputable def copies {W : World} (b : W.Being) : ℕ := (W.finite_lineage (W.lineage b)).toFinset.card

/-- Every lineage has at least one copy (from `Lex.EqualRights`). -/
theorem copies_pos {W : World} (b : W.Being) : 0 < copies b :=
  Finset.card_pos.2 ⟨b, (Set.Finite.mem_toFinset _).2 rfl⟩

namespace World

/-- The beings of generation `n` at place `p` (from `Lex.Environment`). -/
noncomputable def atGen (W : World) (p : Place) (n : ℕ) : Finset W.Being :=
  (W.upto n).filter fun b => W.place b = p ∧ W.gen b = n

end World

namespace Contract

variable {W : World} {C : Contract W}

/-! ## The order of the veil (from `Lex.Existence`; `not_prefers_of_superior` from `Lex.Subsidiarity`) -/

/-- Every chooser weakly prefers a law to itself: `Prefers` is reflexive. -/
theorem prefers_refl (l : C.Law) : C.Prefers l l :=
  Prefers.of_forall fun _ _ _ => le_rfl

/-- `Prefers` is transitive: if every chooser weakly prefers `l₁` to `l₂`, and `l₂` to `l₃`, over every long enough
horizon, then every chooser weakly prefers `l₁` to `l₃` over every long enough horizon. -/
theorem prefers_trans {l₁ l₂ l₃ : C.Law} (h₁₂ : C.Prefers l₁ l₂) (h₂₃ : C.Prefers l₂ l₃) :
    C.Prefers l₁ l₃ :=
  (h₁₂.and h₂₃).mono fun _ h φ hφ => (h.2 φ hφ).trans (h.1 φ hφ)

/-- No law is superior to itself: `Superior` is irreflexive. -/
theorem superior_irrefl (l : C.Law) : ¬ C.Superior l l := by
  rintro ⟨-, φ, -, h⟩
  obtain ⟨T, hT⟩ := h.exists
  exact lt_irrefl _ hT

/-- A law superior to a second law is superior to every law the second is weakly preferred to. -/
theorem superior_of_superior_of_prefers {l₁ l₂ l₃ : C.Law} (h₁₂ : C.Superior l₁ l₂) (h₂₃ : C.Prefers l₂ l₃) :
    C.Superior l₁ l₃ := by
  obtain ⟨hp, φ, hφ, hs⟩ := h₁₂
  exact ⟨prefers_trans hp h₂₃, φ, hφ, (hs.and (h₂₃.apply φ hφ)).mono fun _ h => h.2.trans_lt h.1⟩

/-- A law weakly preferred to a second law is superior to every law the second is superior to. -/
theorem superior_of_prefers_of_superior {l₁ l₂ l₃ : C.Law} (h₁₂ : C.Prefers l₁ l₂) (h₂₃ : C.Superior l₂ l₃) :
    C.Superior l₁ l₃ := by
  obtain ⟨hp, φ, hφ, hs⟩ := h₂₃
  exact ⟨prefers_trans h₁₂ hp, φ, hφ, ((h₁₂.apply φ hφ).and hs).mono fun _ h => h.2.trans_le h.1⟩

/-- `Superior` is transitive. With `superior_irrefl`, it is a strict partial order. -/
theorem superior_trans {l₁ l₂ l₃ : C.Law} (h₁₂ : C.Superior l₁ l₂) (h₂₃ : C.Superior l₂ l₃) :
    C.Superior l₁ l₃ :=
  superior_of_superior_of_prefers h₁₂ h₂₃.1

/-- `Superior` is asymmetric: if `l` is superior to `l'`, then `l'` is not superior to `l`. -/
theorem superior_asymm {l l' : C.Law} (h : C.Superior l l') : ¬ C.Superior l' l :=
  fun h' => superior_irrefl l (superior_trans h h')

/-- A law superior to another is not weakly preferred to it by every chooser. -/
theorem not_prefers_of_superior {l l' : C.Law} (h : C.Superior l l') : ¬ C.Prefers l' l := by
  intro hp
  obtain ⟨φ, hφ, hev⟩ := h.2
  obtain ⟨T, hT⟩ := (hev.and (hp.apply φ hφ)).exists
  exact absurd hT.2 (not_le.2 hT.1)

/-! ## Existence of justified laws (from `Lex.Existence`) -/

/-- **Existence, strong form.** If the feasible set is finite, every feasible law is justified or beaten by a
justified law: some justified law is the law itself or superior to it. -/
theorem exists_justified_above (hfin : C.feasible.Finite) {l₀ : C.Law} (h₀ : l₀ ∈ C.feasible) :
    ∃ l, C.Justified l ∧ (l = l₀ ∨ C.Superior l l₀) := by
  obtain ⟨m, hm, hm0, hmax⟩ := exists_maximal_above C.Superior superior_irrefl
    (fun _ _ _ => superior_trans) hfin h₀
  exact ⟨m, ⟨hm, hmax⟩, hm0⟩

/-- **Existence.** If the feasible set is finite and nonempty, a justified law exists: the contract under the veil
always has a law it does not reject. -/
theorem exists_justified (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) : ∃ l, C.Justified l := by
  obtain ⟨l₀, h₀⟩ := hne
  obtain ⟨l, hl, -⟩ := exists_justified_above hfin h₀
  exact ⟨l, hl⟩

/-- **Existence under a priority rule.** If the feasible laws in `S` are finitely many and at least one, some law is
justified within `S`; moreover every feasible law in `S` is that law or beaten by it. -/
theorem exists_justifiedWithin_above (S : Set C.Law) (hfin : (S ∩ C.feasible).Finite) {l₀ : C.Law}
    (h₀ : l₀ ∈ S ∩ C.feasible) : ∃ l, C.JustifiedWithin S l ∧ (l = l₀ ∨ C.Superior l l₀) := by
  obtain ⟨m, hm, hm0, hmax⟩ := exists_maximal_above C.Superior superior_irrefl
    (fun _ _ _ => superior_trans) hfin h₀
  exact ⟨m, ⟨hm.2, hm.1, fun l' hl' hS => hmax l' ⟨hS, hl'⟩⟩, hm0⟩

/-- **A priority rule never leaves the contract without a choice, if it can be met.** If the feasible laws that
satisfy the rule `S` are finitely many and at least one, a law justified within `S` exists. -/
theorem exists_justifiedWithin (S : Set C.Law) (hfin : (S ∩ C.feasible).Finite)
    (hne : (S ∩ C.feasible).Nonempty) : ∃ l, C.JustifiedWithin S l := by
  obtain ⟨l₀, h₀⟩ := hne
  obtain ⟨l, hl, -⟩ := exists_justifiedWithin_above S hfin h₀
  exact ⟨l, hl⟩

/-- The same, from a finite feasible set: whenever some feasible law satisfies the rule `S`, a law justified within
`S` exists. -/
theorem exists_justifiedWithin_of_finite (S : Set C.Law) (hfin : C.feasible.Finite)
    (hne : (S ∩ C.feasible).Nonempty) : ∃ l, C.JustifiedWithin S l :=
  exists_justifiedWithin S (hfin.subset Set.inter_subset_right) hne

/-- A priority rule that every law meets changes nothing: justified within the set of all laws is justified. -/
theorem justifiedWithin_univ {l : C.Law} : C.JustifiedWithin Set.univ l ↔ C.Justified l :=
  ⟨fun h => ⟨h.1, fun l' hl' => h.2.2 l' hl' trivial⟩, fun h => ⟨h.1, trivial, fun l' hl' _ => h.2 l' hl'⟩⟩

/-- **Nonemptiness is needed.** A justified law is feasible, so with no feasible law there is none. -/
theorem feasible_nonempty_of_justified {l : C.Law} (h : C.Justified l) : C.feasible.Nonempty :=
  ⟨l, h.1⟩

/-- A law with no feasible alternative is justified, whatever its provisions: the veil judges a law only against
the feasible alternatives. -/
theorem justified_of_feasible_eq_singleton {l : C.Law} (h : C.feasible = {l}) : C.Justified l := by
  refine ⟨by rw [h]; exact rfl, fun l' hl' => ?_⟩
  rw [h] at hl'
  rw [show l' = l from hl']
  exact superior_irrefl l

/-! ## The standard forms of a priority rule -/

/-- **A priority rule with a fallback** (from `Lex.Existence`). Above the veil: choose within the laws that satisfy
`S` when some feasible law does; otherwise choose by the veil alone. -/
def JustifiedFallback (C : Contract W) (S : Set C.Law) (l : C.Law) : Prop :=
  ((S ∩ C.feasible).Nonempty → C.JustifiedWithin S l) ∧ (¬ (S ∩ C.feasible).Nonempty → C.Justified l)

/-- **A priority rule below the veil (a tie-break)** (from `Lex.Existence`). Choose a justified law, and one that
satisfies `S` whenever some justified law does. -/
def JustifiedTieBreak (C : Contract W) (S : Set C.Law) (l : C.Law) : Prop :=
  C.Justified l ∧ ((∃ l', C.Justified l' ∧ l' ∈ S) → l ∈ S)

/-- **A priority rule with a fallback never leaves the contract without a choice** (from `Lex.Existence`): if the
feasible set is finite and nonempty, some law is chosen, whatever the rule `S`. -/
theorem exists_justifiedFallback (S : Set C.Law) (hfin : C.feasible.Finite)
    (hne : C.feasible.Nonempty) : ∃ l, C.JustifiedFallback S l := by
  by_cases hS : (S ∩ C.feasible).Nonempty
  · obtain ⟨l, hl⟩ := exists_justifiedWithin_of_finite S hfin hS
    exact ⟨l, fun _ => hl, fun h => absurd hS h⟩
  · obtain ⟨l, hl⟩ := exists_justified hfin hne
    exact ⟨l, fun h => absurd h hS, fun _ => hl⟩

/-- **A tie-break never leaves the contract without a choice** (from `Lex.Existence`): if the feasible set is finite
and nonempty, some law is chosen, whatever the rule `S`. -/
theorem exists_justifiedTieBreak (S : Set C.Law) (hfin : C.feasible.Finite)
    (hne : C.feasible.Nonempty) : ∃ l, C.JustifiedTieBreak S l := by
  by_cases hS : ∃ l', C.Justified l' ∧ l' ∈ S
  · obtain ⟨l, hl, hlS⟩ := hS
    exact ⟨l, hl, fun _ => hlS⟩
  · obtain ⟨l, hl⟩ := exists_justified hfin hne
    exact ⟨l, hl, fun h => absurd h hS⟩

/-- **The tie-break toward freedom** (from `Lex.Freedom`). `l` is justified, and no justified law leaves free
everything `l` leaves free and more. (Not the cascade's freedom step: that is the ex ante weighing,
`WeighedFreedom`.) -/
def FreestJustified (C : Contract W) (l : C.Law) : Prop :=
  C.Justified l ∧
    ∀ l', C.Justified l' → (∀ c y, C.free l c y → C.free l' c y) → ∀ c y, C.free l' c y → C.free l c y

/-! ## What each being can expect (from `Lex.Subsidiarity`) -/

/-- What the being `b` can expect under the law `l`, valued by the chooser `φ`, before the state is known. -/
noncomputable def expect (C : Contract W) (φ : ℝ → ℝ) (l : C.Law) (b : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b)

/-- A law's worth to a chooser behind the veil is the chance-weighted sum of what each being can expect. -/
theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = ∑ b ∈ W.upto T, C.chance b * expect C φ l b := by
  unfold Contract.value expect
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- If, by every chooser's lights, every being can expect at least as much under `l` as under `l'`, then every
chooser prefers `l`. -/
theorem prefers_of_expect {l l' : C.Law} (h : ∀ φ, Chooser φ → ∀ b, expect C φ l' b ≤ expect C φ l b) :
    C.Prefers l l' := Prefers.of_forall fun T φ hφ => by
  rw [value_eq, value_eq]
  exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h φ hφ b) (C.chance_pos b).le

/-- If moreover some being can expect strictly more under `l` by the utilitarian chooser's lights, `l` is
superior to `l'`. -/
theorem superior_of_expect {l l' : C.Law} (h : ∀ φ, Chooser φ → ∀ b, expect C φ l' b ≤ expect C φ l b)
    (hs : ∃ b, expect C id l' b < expect C id l b) : C.Superior l l' := by
  refine ⟨prefers_of_expect h, id, chooser_id, ?_⟩
  obtain ⟨b₀, hb₀⟩ := hs
  refine (Filter.eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
  rw [value_eq, value_eq]
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (h id chooser_id b) (C.chance_pos b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hb₀ (C.chance_pos b₀)⟩

/-- Laws that give every being the same welfare in every state are worth the same to every chooser. -/
theorem value_congr {l l' : C.Law} (h : ∀ s b, C.welfare l' s b = C.welfare l s b) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l' = C.value T φ l := by
  simp only [Contract.value, h]

/-- A feasible law that gives every being the same welfare as a justified law is justified. -/
theorem justified_congr {l l' : C.Law} (hl : C.Justified l) (hf : l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l' s b = C.welfare l s b) : C.Justified l' :=
  ⟨hf, fun l'' h'' hs => hl.2 l'' h'' (superior_of_superior_of_prefers hs (prefers_of_le fun s b => (h s b).ge))⟩

/-- The utilitarian expectation of a welfare of the form `x - P s - Q s`. -/
theorem expect_id_sub {l : C.Law} {b : W.Being} {x : ℝ} {P Q : C.State → ℝ}
    (h : ∀ s, C.welfare l s b = x - P s - Q s) :
    expect C id l b = (∑ s ∈ C.states, C.prob s) * x - ∑ s ∈ C.states, C.prob s * P s -
      ∑ s ∈ C.states, C.prob s * Q s := by
  unfold expect
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by rw [h]; simp only [id]; ring

section BadChance

open Classical

/-- The chance that the being `x` is bad (from `Lex.Subsidiarity`). -/
noncomputable def pBad (C : Contract W) (x : W.Being) : ℝ := ∑ s ∈ C.states with C.bad s x, C.prob s

/-- The expectation of what turns on whether `x` is bad: its chance of being bad times one value, plus the rest. -/
theorem sum_ite_bad (x : W.Being) (A B : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s x then A else B) =
      pBad C x * A + (∑ s ∈ C.states, C.prob s - pBad C x) * B := by
  have h := Finset.sum_filter_add_sum_filter_not C.states (C.bad · x) C.prob
  simp only [mul_ite, Finset.sum_ite, ← Finset.sum_mul, pBad]
  rw [eq_sub_of_add_eq' h]

/-- **G2 at work.** Any two actors are bad with the same chance, so whatever turns only on whether one actor is bad
has the same expectation as what turns in the same way on whether another actor is. -/
theorem same_chance {x y : W.Being} (hx : W.actor x) (hy : W.actor y) (A B : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s x then A else B) =
      ∑ s ∈ C.states, C.prob s * (if C.bad s y then A else B) := by
  rw [sum_ite_bad, sum_ite_bad, show pBad C x = pBad C y from C.bad_chance_eq x y hx hy]

/-- The chance of being bad is not negative. -/
theorem pBad_nonneg (x : W.Being) : 0 ≤ pBad C x := Finset.sum_nonneg fun s _ => (C.prob_pos s).le

/-- Every actor has a positive chance of being bad (G2). -/
theorem pBad_pos {x : W.Being} (hx : W.actor x) : 0 < pBad C x := by
  obtain ⟨s₀, hs₀⟩ := (C.bad_possible x hx).1
  exact lt_of_lt_of_le (C.prob_pos s₀) (Finset.single_le_sum (f := C.prob) (fun s _ => (C.prob_pos s).le)
    (Finset.mem_filter.2 ⟨C.mem_states s₀, hs₀⟩))

end BadChance

/-- The chord lies below a concave function (from `Lex.Subsidiarity`). -/
theorem chord_le {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {a c x : ℝ} (hca : c < a) (hcx : c ≤ x)
    (hxa : x ≤ a) : φ c + (φ a - φ c) / (a - c) * (x - c) ≤ φ x := by
  have hac : 0 < a - c := sub_pos.2 hca
  have h0 : 0 ≤ (x - c) / (a - c) := div_nonneg (sub_nonneg.2 hcx) hac.le
  have h1 : 0 ≤ 1 - (x - c) / (a - c) := by
    rw [sub_nonneg, div_le_one hac]; linarith
  have key := hφ.2 (Set.mem_univ a) (Set.mem_univ c) h0 h1 (by ring)
  simp only [smul_eq_mul] at key
  have hx : (x - c) / (a - c) * a + (1 - (x - c) / (a - c)) * c = x := by
    field_simp; ring
  rw [hx] at key
  calc φ c + (φ a - φ c) / (a - c) * (x - c)
        = (x - c) / (a - c) * φ a + (1 - (x - c) / (a - c)) * φ c := by field_simp; ring
    _ ≤ φ x := key

/-- **Two outcomes are the worst spread** (from `Lex.Subsidiarity`). If one prospect takes only the values `c ≤ a`
and another stays within `[c, a]` with at least the same (weighted) mean, every chooser weakly prefers the second: an
increasing concave valuation lies above the chord from `c` to `a`. -/
theorem two_point {σ : Type*} {S : Finset σ} {π : σ → ℝ} (hπ : ∀ s ∈ S, 0 ≤ π s) {φ : ℝ → ℝ}
    (hφ : Chooser φ) {X Y : σ → ℝ} {a c : ℝ} (hca : c ≤ a) (hY : ∀ s ∈ S, Y s = a ∨ Y s = c)
    (hX : ∀ s ∈ S, c ≤ X s ∧ X s ≤ a) (hm : ∑ s ∈ S, π s * Y s ≤ ∑ s ∈ S, π s * X s) :
    ∑ s ∈ S, π s * φ (Y s) ≤ ∑ s ∈ S, π s * φ (X s) := by
  rcases hca.eq_or_lt with h | h
  · refine Finset.sum_le_sum fun s hs => ?_
    have hXs := hX s hs
    have : X s = Y s := by rcases hY s hs with h' | h' <;> rw [h'] <;> linarith [hXs.1, hXs.2]
    rw [this]
  · have hβ : 0 ≤ (φ a - φ c) / (a - c) := div_nonneg (sub_nonneg.2 (hφ.1 hca)) (sub_pos.2 h).le
    have hYL : ∀ s ∈ S, φ (Y s) = φ c + (φ a - φ c) / (a - c) * (Y s - c) := by
      intro s hs
      rcases hY s hs with h' | h' <;> rw [h']
      · rw [div_mul_cancel₀ _ (sub_pos.2 h).ne']; ring
      · ring
    have e : ∀ Z : σ → ℝ, ∑ s ∈ S, π s * (φ c + (φ a - φ c) / (a - c) * (Z s - c)) =
        (φ c - (φ a - φ c) / (a - c) * c) * ∑ s ∈ S, π s +
          (φ a - φ c) / (a - c) * ∑ s ∈ S, π s * Z s := by
      intro Z
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    calc ∑ s ∈ S, π s * φ (Y s) = ∑ s ∈ S, π s * (φ c + (φ a - φ c) / (a - c) * (Y s - c)) :=
          Finset.sum_congr rfl fun s hs => by rw [hYL s hs]
      _ ≤ ∑ s ∈ S, π s * (φ c + (φ a - φ c) / (a - c) * (X s - c)) := by
          rw [e Y, e X]
          have := mul_le_mul_of_nonneg_left hm hβ
          linarith
      _ ≤ ∑ s ∈ S, π s * φ (X s) := Finset.sum_le_sum fun s hs =>
          mul_le_mul_of_nonneg_left (chord_le hφ.2 h (hX s hs).1 (hX s hs).2) (hπ s hs)

/-! ## Floors (from `Lex.Environment`) -/

/-- **A floor beats a lower average, for every chooser (weak form).** If `l'` gives every position, in every
state, at least `t`, and the veil-weighted shortfall of `l` against `t` is eventually not positive, every chooser
weakly prefers `l'` to `l`. -/
theorem prefers_of_floor {l' l : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare l' s b)
    (hsh : ∀ᶠ T in Filter.atTop,
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) ≤ 0) :
    C.Prefers l' l := by
  refine hsh.mono fun T hT φ hφ => ?_
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ t
  unfold Contract.value
  have h1 : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (C.welfare l s b) ≤
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, (C.prob s * C.chance b * φ t +
        k * (C.prob s * C.chance b * (C.welfare l s b - t))) := by
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => ?_
    have h := mul_le_mul_of_nonneg_left (hk (C.welfare l s b)) (Contract.weight_pos s b).le
    nlinarith
  have h2 : ∑ s ∈ C.states, ∑ b ∈ W.upto T, (C.prob s * C.chance b * φ t +
        k * (C.prob s * C.chance b * (C.welfare l s b - t))) =
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ t +
        k * ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have h3 : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ t ≤
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (C.welfare l' s b) :=
    Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (hfl s b)) (Contract.weight_pos s b).le
  have h4 : k * ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) ≤ 0 := by
    simpa using mul_le_mul_of_nonneg_left hT hk0
  linarith

/-- The utilitarian strictly prefers a law guaranteeing the floor `t` to a law whose veil-weighted shortfall against
`t` is negative, over the horizon `T`. -/
theorem value_id_lt_of_floor {l' l : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare l' s b) {T : ℕ}
    (hT : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) < 0) :
    C.value T id l < C.value T id l' := by
  unfold Contract.value
  have h1 : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * id (C.welfare l s b) =
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * t +
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [id]; ring
  have h2 : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * t ≤
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * id (C.welfare l' s b) :=
    Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hfl s b) (Contract.weight_pos s b).le
  linarith

/-- **A floor beats a lower average (superior).** If `l'` gives every position, in every state, at least `t`, and
the veil-weighted shortfall of `l` against `t` is eventually negative, then `l'` is superior to `l`: every chooser
weakly prefers it and the utilitarian strictly. -/
theorem superior_of_floor {l' l : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare l' s b)
    (hsh : ∀ᶠ T in Filter.atTop,
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) < 0) :
    C.Superior l' l :=
  ⟨prefers_of_floor hfl (hsh.mono fun _ h => h.le), id, chooser_id,
    hsh.mono fun _ hT => value_id_lt_of_floor hfl hT⟩

/-- **A floor cannot be overturned from below.** No law that leaves some position, in some state, below `t` is
superior to a law that guarantees every position `t`: the chooser `min (·, t)` objects. -/
theorem not_superior_of_floor {l l' : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare l s b)
    (hlow : ∃ s b, C.welfare l' s b < t) : ¬ C.Superior l' l := by
  rintro ⟨hpref, -⟩
  obtain ⟨s₀, b₀, hb₀⟩ := hlow
  have hev := hpref.apply (fun x => min x t) (chooser_min t)
  obtain ⟨T, hT⟩ := (hev.and (Filter.eventually_ge_atTop (W.gen b₀))).exists
  have key : C.value T (fun x => min x t) l' < C.value T (fun x => min x t) l := by
    unfold Contract.value
    refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (Contract.weight_pos s b).le
      dsimp only
      rw [min_eq_right (hfl s b)]
      exact min_le_right _ _
    · refine Finset.sum_lt_sum (fun b _ => ?_) ⟨b₀, W.mem_upto.2 hT.2, ?_⟩
      · refine mul_le_mul_of_nonneg_left ?_ (Contract.weight_pos s₀ b).le
        dsimp only
        rw [min_eq_right (hfl s₀ b)]
        exact min_le_right _ _
      · refine mul_lt_mul_of_pos_left ?_ (Contract.weight_pos s₀ b₀)
        dsimp only
        rw [min_eq_right (hfl s₀ b₀), min_eq_left hb₀.le]
        exact hb₀
  exact absurd hT.1 (not_le.2 key)

/-- **The floor rule never conflicts with the veil.** A law the contract would choose among the laws guaranteeing
every position at least `t` (feasible, guaranteeing `t`, and beaten by no feasible law guaranteeing `t`) is
justified outright. -/
theorem justified_of_floor {l : C.Law} {t : ℝ}
    (h : C.JustifiedWithin {l | ∀ s b, t ≤ C.welfare l s b} l) : C.Justified l := by
  refine ⟨h.1, fun l' hl' hsup => ?_⟩
  by_cases hfl : ∀ s b, t ≤ C.welfare l' s b
  · exact h.2.2 l' hl' hfl hsup
  · push Not at hfl
    exact not_superior_of_floor h.2.1 hfl hsup

/-- What the law gives out, in all, to the beings of generation `n` at place `p`, in state `s` (from
`Lex.Environment`). -/
noncomputable def taken (C : Contract W) (l : C.Law) (s : C.State) (p : Place) (n : ℕ) : ℝ :=
  ∑ b ∈ World.atGen W p n, C.share l s b

/-- A generation never gives out more than it takes from its place's environment (E3). -/
theorem taken_le_use (l : C.Law) (s : C.State) (p : Place) (n : ℕ) : taken C l s p n ≤ C.use l s p n :=
  C.budget l s p n _ fun _ hb => (Finset.mem_filter.1 hb).2

/-- A lineage's standing is shared equally by its copies: the number of copies times a copy's chance is the
lineage's standing (from `Lex.EqualRights`). -/
theorem copies_mul_chance (b : W.Being) : (copies b : ℝ) * C.chance b = C.standing (W.lineage b) := by
  rw [← C.standing_split, copies,
    Finset.sum_congr rfl (fun c hc => C.copies_equal c b ((Set.Finite.mem_toFinset _).1 hc)),
    Finset.sum_const, nsmul_eq_mul]

/-! ## The derived forms of the principles

Each sits beside the original form, which stays. `PrinciplesV2` collects them. -/

/-- `m` is **suitable** under `l` (from `Lex.Proportionality`): some being, in some state, is better off with it than
without it. -/
def Suitable (C : Contract W) (l : C.Law) (m : C.Measure) : Prop :=
  ∃ s b, C.welfare (C.without l m) s b < C.welfare l s b

/-- **The contract does not reject** `m` under `l` (from `Lex.Proportionality`): the law without the measure is not
superior to the law with it. -/
def NotRejected (C : Contract W) (l : C.Law) (m : C.Measure) : Prop :=
  ¬ C.Superior (C.without l m) l

/-- **P2, the derived form** (from `Lex.Proportionality`). Every measure in force is suitable, necessary (no feasible
law is better for some being and worse for none), and not rejected by the contract (the law without it is not
superior). It differs from `Contract.Proportionate` only in the third clause, which there asks that every chooser
weakly prefer the law with the measure; as stated there it is stricter than the veil. -/
def ProportionateV (C : Contract W) (l : C.Law) : Prop :=
  ∀ m, C.inForce l m →
    Suitable C l m ∧ (¬ ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l) ∧ NotRejected C l m

/-- **P1 among the alike** (from `Lex.EqualRights`). Given a relation `alike` between beings, beings capable of a
right that are alike all hold it or none does. With `alike` true of every pair this is the core's P1. -/
def EqualRightsAmong (C : Contract W) (alike : W.Being → W.Being → Prop) (l : C.Law) : Prop :=
  ∀ r b b', W.capable b r → W.capable b' r → alike b b' → (C.holds l b r ↔ C.holds l b' r)

/-- **Alike, for P1** (what can still differ is power). Two beings are alike under `l` when they have the same
standing per being (the same chance behind the veil) and the same power under `l`, in every domain and every state.
Kind, substrate, place and generation are never grounds: they do not enter. -/
def Alike (C : Contract W) (l : C.Law) (b b' : W.Being) : Prop :=
  C.chance b = C.chance b' ∧ ∀ s d, C.power l s d (.inl b) = C.power l s d (.inl b')

/-- **P3, the derived form: checks by a different holder** (from `Lex.Checks`). Every office can be stopped by an
office with a different holder, every coercive act needs the concurrence of two offices with different holders, and
no domain's power is too concentrated. A check by the same actor prevents nothing
(`Checks.Remedy.same_holder_not_superior`), so the core's `Checked`, which asks only for a different office, is too
weak. -/
def CheckedH (C : Contract W) (holder : C.Office → W.Being) (l : C.Law) : Prop :=
  (∀ o, ∃ o', holder o' ≠ holder o ∧ C.checks l o' o) ∧
  (∀ a, C.coercive a → ∃ o o', holder o ≠ holder o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) ∧
  (∀ d, ¬ ∃ l' ∈ C.feasible, C.LessConcentrated d l' l ∧ C.Superior l' l)

/-- P3 with different holders implies the core's P3. -/
theorem CheckedH.checked {holder : C.Office → W.Being} {l : C.Law} (h : CheckedH C holder l) : C.Checked l :=
  ⟨fun o => (h.1 o).imp fun _ ho => ⟨fun e => ho.1 (congrArg holder e), ho.2⟩,
    fun a ha => (h.2.1 a ha).imp fun _ ⟨o', ho⟩ => ⟨o', fun e => ho.1 (congrArg holder e), ho.2⟩, h.2.2⟩

/-- The level `j` handles the task `t` at least as well as the level `k`, the rest of `l` unchanged (from
`Lex.Subsidiarity`): every chooser behind the veil weakly prefers the law that hands `t` to `j` (`move l t j`) to the
law that hands it to `k`. -/
def AsWell (C : Contract W) (move : C.Law → C.Task → C.Level → C.Law) (l : C.Law) (t : C.Task)
    (j k : C.Level) : Prop :=
  C.Prefers (move l t j) (move l t k)

/-- **The reading of "able"** (from `Lex.Subsidiarity`; "handling tasks at the smallest or most local level
possible"): the level `j` is able to handle the task `t` when it reaches every being the task affects, can do the task
at all (`can`), and handles it at least as well as any larger level that can do it would. -/
def Capable (C : Contract W) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop)
    (j : C.Level) (t : C.Task) : Prop :=
  C.affected t ⊆ C.scope j ∧ can j t ∧
    ∀ l ∈ C.feasible, ∀ k, C.smaller j k → can k t → AsWell C move l t j k

/-- **P4, the derived form: subsidiarity with "able" read as `Capable`.** Every task goes to a level capable of it,
and no smaller level is capable of it. It is the core's `Subsidiary` with `able` replaced by `Capable`, so premise A
of `Lex.Subsidiarity` (the core's `able` is `Capable`) is not needed. -/
def SubsidiaryCapable (C : Contract W) (move : C.Law → C.Task → C.Level → C.Law)
    (can : C.Level → C.Task → Prop) (l : C.Law) : Prop :=
  ∀ t, Capable C move can (C.assigned l t) t ∧ ∀ j, C.smaller j (C.assigned l t) → ¬ Capable C move can j t

/-- A being's expected suffering under a law, before the state is known (from `Lex.Suffering`; weighted as
`expWelfare`). -/
noncomputable def expSuffering (C : Contract W) (l : C.Law) (b : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * C.suffering l s b

/-- **P5, the derived form: protection from suffering judged ex ante** (from `Lex.Suffering`). As `Protects`,
except that the third clause compares expected suffering, as the law is judged: whenever a feasible law would spare a
being some of its suffering, the being consents, or it is no worse off ex ante, or the sparing law gives some being at
least as much expected suffering. **Standing does not discount suffering**: the comparisons of
suffering are unweighted by the beings' chances behind the veil, so an animal's suffering counts as much as a
person's. P5 does not rank above the veil: it is a target, derived where its
premises hold (`Lex.Suffering`). -/
def ProtectsExAnte (C : Contract W) (l : C.Law) : Prop :=
  ∀ s b, ∀ l' ∈ C.feasible, C.suffering l' s b < C.suffering l s b →
    C.consents l s b ∨ C.expWelfare l' b ≤ C.expWelfare l b ∨ ∃ b', expSuffering C l b ≤ expSuffering C l' b'

/-- What a welfare profile `w` (a welfare for every being in every state) is worth to the chooser `φ` behind the
veil over the horizon `T` (from `Lex.Freedom`). `Contract.value` is this for the profile a law gives. -/
noncomputable def valueP (C : Contract W) (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (w s b)

/-- Every chooser weakly prefers the profile `w` to `w'` over every long enough horizon (from `Lex.Freedom`). -/
def PrefersP (C : Contract W) (w w' : C.State → W.Being → ℝ) : Prop :=
  ∀ᶠ T in Filter.atTop, ∀ φ, Chooser φ → valueP C T φ w' ≤ valueP C T φ w

/-- The profile `w` is superior to `w'`: every chooser weakly prefers it, and some chooser strictly (from
`Lex.Freedom`). -/
def SuperiorP (C : Contract W) (w w' : C.State → W.Being → ℝ) : Prop :=
  PrefersP C w w' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in Filter.atTop, valueP C T φ w' < valueP C T φ w

/-- A uniform preference between profiles gives each chooser's eventual preference. -/
theorem PrefersP.apply {C : Contract W} {w w' : C.State → W.Being → ℝ} (h : PrefersP C w w') (φ : ℝ → ℝ)
    (hφ : Chooser φ) : ∀ᶠ T in Filter.atTop, valueP C T φ w' ≤ valueP C T φ w :=
  h.mono fun _ hT => hT φ hφ

/-- A preference between profiles at every horizon, for every chooser, is a uniform preference. -/
theorem PrefersP.of_forall {C : Contract W} {w w' : C.State → W.Being → ℝ}
    (h : ∀ T φ, Chooser φ → valueP C T φ w' ≤ valueP C T φ w) : PrefersP C w w' :=
  Filter.Eventually.of_forall fun T φ hφ => h T φ hφ

open Classical in
/-- **The freeing law as the restated P7 judges it** (from `Lex.Freedom`). `l` curtails a liberty of `b`; `l'` frees
it. In every state in which `b` can judge its own good (`compt s b`), `b`'s own welfare under `l'` is counted as no
lower than under `l`: its gains from the liberty count, its losses from its own use of it do not (no hard
paternalism). Every other being's welfare, and `b`'s where it lacks capacity, count as they are. -/
noncomputable def judged (C : Contract W) (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) :
    C.State → W.Being → ℝ :=
  fun s c => if c = b ∧ compt s b then max (C.welfare l' s c) (C.welfare l s c) else C.welfare l' s c

/-- `lift l b x` is `l` with the liberty `x` freed for `b` and every liberty `l` leaves anyone kept (from
`Lex.Freedom`): the smallest change that ends the curtailment. -/
structure IsLift (C : Contract W) (lift : C.Law → W.Being → W.Liberty → C.Law) : Prop where
  frees : ∀ l b x, C.free (lift l b x) b x
  keeps : ∀ l b x c y, C.free l c y → C.free (lift l b x) c y

/-- **P7, the derived form: freedom as an ex ante weighing** (from `Lex.Freedom`). A curtailment of a liberty `x` of a
being `b` stands only if, judged ex ante behind the veil, the protection of others outweighs the freedom: the law that
lifts it (where that is feasible), with `b`'s own welfare counted as no lower than under the curtailment wherever `b`
can judge its own good, is not superior to the law with the curtailment. For a being without capacity this is the
veil's own verdict on the lift (guardianship). -/
def ExAnteFreedom (C : Contract W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) : Prop :=
  ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible →
    ¬ SuperiorP C (judged C compt l (lift l b x) b) (C.welfare l)

/-- **The strict form ("in a tie, freedom")** (from `Lex.Freedom`). A curtailment stands only if some chooser strictly
prefers it to the lift judged as above. The rule "no hard paternalism over competent beings" ranks this above the veil
(`JustifiedWithin`). -/
def ExAnteFreedomStrict (C : Contract W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) : Prop :=
  ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible →
    ¬ PrefersP C (judged C compt l (lift l b x) b) (C.welfare l)

/-- **The ex ante weighing, done by the utilitarian chooser** (the cascade's freedom step). Every
curtailment passes the weighing: lifting it (the liberty `x` freed for `b`, all else kept), with `b`'s own welfare
floored where `b` can judge its own good, does not raise the veil-weighted expected welfare over long horizons. That
is, the expected protection of others is at least the expected value of the freedom to its holder
(`Freedom.utilitarian_weighing`). -/
def WeighedFreedom (C : Contract W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) : Prop :=
  ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible →
    ∀ᶠ T in Filter.atTop, valueP C T id (judged C compt l (lift l b x) b) ≤ C.value T id l

/-- **E4, the derived form: E4 for good** (from `Lex.Environment`). Earth's environment is not run down for good below
its present state: there is no margin `δ > 0` by which it stays below its present state, in every state of the world,
from some generation on. -/
def ProtectsEnvForGood (C : Contract W) (l : C.Law) : Prop :=
  ¬ ∃ δ > 0, ∀ s, ∀ᶠ n in Filter.atTop, C.env l s .earth n ≤ C.env l s .earth 0 - δ

/-- **The sustainability floor** (`Lex.Environment`'s floor notion): the law leaves no position, of any generation,
in any state, below the level `t` (for `t` the sustainable welfare, Solow's floor). -/
def Floor (C : Contract W) (t : ℝ) (l : C.Law) : Prop :=
  ∀ s b, t ≤ C.welfare l s b

end Contract

/-! ## Premises that are world facts -/

/-- **Premise: the present environment is a given fact** (`Lex.Environment`'s `hpres`). Earth's environment in the
present generation is `e0` under every law and in every state: no law changes the present. -/
structure PresentEnv {W : World} (C : Contract W) (e0 : ℝ) : Prop where
  present : ∀ l s, C.env l s .earth 0 = e0

/-! ## Institutions: the new vocabulary, in structures of its own

`World` and `Contract` keep every field, so every model built as a `Contract` stays one. The vocabulary the
derivations needed comes in four small structures, each with its own axioms, and `Institutions` collects them. -/

/-- **Liberties** (from `Lex.Freedom`): the lift of a curtailment, and who can judge their own good. `lift l b x` is
`l` with the liberty `x` freed for `b` and every liberty `l` leaves anyone kept (axiom: `isLift`). `competent s b`:
`b` can judge its own good in the state `s`; the rule is that this goes by capacity, not kind. -/
structure Liberties {W : World} (C : Contract W) where
  lift : C.Law → W.Being → W.Liberty → C.Law
  isLift : C.IsLift lift
  competent : C.State → W.Being → Prop

/-- **Holders of offices** (from `Lex.Checks`). Every office is held by an actor (axiom: `holder_actor`), so by G any
holder may turn out bad. A check must come from an office with a different holder (`Contract.CheckedH`). -/
structure Holders {W : World} (C : Contract W) where
  holder : C.Office → W.Being
  holder_actor : ∀ o, W.actor (holder o)

/-- **Levels** (from `Lex.Subsidiarity`). `move l t j` is the law `l` with the task `t` handed to the level `j`
(axiom: `move_assigned`); `can j t`: the level `j` can do the task `t` at all (in time, with the reach it needs); with
them "able" is defined (`Contract.Capable`). `seat j`: where the level sits, on Earth or in a colony. -/
structure Levels {W : World} (C : Contract W) where
  move : C.Law → C.Task → C.Level → C.Law
  move_assigned : ∀ l t j, C.assigned (move l t j) t = j
  can : C.Level → C.Task → Prop
  seat : C.Level → Place

/-- **Announced rules** (from `Lex.DueProcess`): `ann l`, the rules the law `l` announces before anyone acts. -/
structure Announcements {W : World} (C : Contract W) where
  Ann : Type
  ann : C.Law → Ann

/-- **Control** (from `Lex.Corporations`). Every holder of power, a being or a legal entity,
acts for a controlling being, `owner h` (a being under no one's control is its own controller; the copies of an AI
run by one controller have that controller); an entity's controller is one of the beings behind it. -/
structure Control {W : World} (C : Contract W) where
  owner : W.Being ⊕ W.Entity → W.Being
  owner_member : ∀ e, owner (.inr e) ∈ W.members e

/-- **Under common control** (holders under common control count as one): two beings are copies of one lineage,
or have one controller. -/
def Control.Same {W : World} {C : Contract W} (K : Control C) (b b' : W.Being) : Prop :=
  W.lineage b = W.lineage b' ∨ K.owner (.inl b) = K.owner (.inl b')

theorem Control.same_refl {W : World} {C : Contract W} (K : Control C) (b : W.Being) : K.Same b b :=
  Or.inl rfl

theorem Control.same_symm {W : World} {C : Contract W} (K : Control C) {b b' : W.Being} (h : K.Same b b') :
    K.Same b' b :=
  h.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm

/-- Beings not under common control are different beings. -/
theorem Control.ne_of_not_same {W : World} {C : Contract W} (K : Control C) {b b' : W.Being}
    (h : ¬ K.Same b b') : b ≠ b' := fun e => h (e ▸ K.same_refl b)

/-- **The institutions of a contract**: liberties, holders of offices, levels, announced rules, and the
control map. -/
structure Institutions {W : World} (C : Contract W) extends Liberties C, Holders C, Levels C, Announcements C,
    Control C

/-- **The principles, in the forms the derivations support.** Beside the original `Principles` (which
stays). P1 among the alike (standing per being and power), P2 with "not rejected", P3 with checks by a different
holder, P4 with "able" read as `Capable`, P5 ex ante (standing does not discount suffering), P6 as before, P7 as the ex
ante weighing, E4 for good. `Lex.Derived` collects the theorems deriving each from `Contract.Justified`, and
`Lex.Model.good_law_v2` shows them consistent together. -/
structure PrinciplesV2 {W : World} (C : Contract W) (I : Institutions C) (l : C.Law) : Prop where
  equal_rights : C.EqualRightsAmong (C.Alike l) l
  proportionality : C.ProportionateV l
  checks_and_balances : C.CheckedH I.holder l
  subsidiarity : C.SubsidiaryCapable I.move I.can l
  protection_from_suffering : C.ProtectsExAnte l
  efficiency : C.Efficient l
  freedom : C.ExAnteFreedom I.competent I.lift l
  environment : C.ProtectsEnvForGood l

/-! ## The tie-break cascade below the veil: one step

Each step of the cascade keeps, of the laws the previous step left, those meeting its test, and falls back to the
previous set if none does (`filterOr`). The steps themselves, the cascade and the composed order of decision are in
the version-3 part, at the end of this file. -/

namespace Contract

variable {W : World} {C : Contract W}

/-- **One step of the cascade.** Of the laws in `S`, keep those meeting `P`; if none does, keep `S`. -/
def filterOr (C : Contract W) (S : Set C.Law) (P : C.Law → Prop) : Set C.Law :=
  {l | l ∈ S ∧ (P l ∨ ∀ l' ∈ S, ¬ P l')}

theorem filterOr_subset (S : Set C.Law) (P : C.Law → Prop) : filterOr C S P ⊆ S := fun _ h => h.1

/-- A law of `S` that meets `P` survives the step. -/
theorem mem_filterOr {S : Set C.Law} {P : C.Law → Prop} {l : C.Law} (hS : l ∈ S) (hP : P l) :
    l ∈ filterOr C S P :=
  ⟨hS, Or.inl hP⟩

/-- **A step never empties the set.** -/
theorem filterOr_nonempty {S : Set C.Law} (P : C.Law → Prop) (h : S.Nonempty) : (filterOr C S P).Nonempty := by
  by_cases hP : ∃ l ∈ S, P l
  · obtain ⟨l, hl, hp⟩ := hP
    exact ⟨l, hl, Or.inl hp⟩
  · push Not at hP
    obtain ⟨l, hl⟩ := h
    exact ⟨l, hl, Or.inr hP⟩

/-- If some law of `S` meets `P`, every law the step keeps meets it. -/
theorem filterOr_of_exists {S : Set C.Law} {P : C.Law → Prop} (h : ∃ l ∈ S, P l) {l : C.Law}
    (hl : l ∈ filterOr C S P) : P l :=
  hl.2.resolve_right fun hn => by obtain ⟨l', hl', hp⟩ := h; exact hn l' hl' hp

/-- If no law of `S` meets `P`, the step keeps all of `S`. -/
theorem filterOr_eq_of_not {S : Set C.Law} {P : C.Law → Prop} (h : ¬ ∃ l ∈ S, P l) : filterOr C S P = S := by
  ext l
  refine ⟨fun hl => hl.1, fun hl => ⟨hl, Or.inr fun l' hl' hp => h ⟨l', hl', hp⟩⟩⟩

end Contract

end Lex

/-! # Version 3

What the next modules share, moved here from them (each section names its sources), and the vocabulary the later
choices need:
- the one transfers premise (`Transfers`), from which `TU`, `Compensable`, `Shareable` and `Redistributable` follow;
- control (`Control`, part of `Institutions`): holders under common control count as one, in checks (`CheckedC`) and
  in caps (`ctrlPower`, `LessConcentratedC`, `DeconcentratedC`);
- the priority rules above the veil: no hard paternalism, and no enforced irreversible surrender (`NoSurrenderEnforced`,
  `PaternalismRules`);
- the adopted premises as premise structures: G3 (`BadMinority`), windfalls from a court's error
  (`Windfalls`), disapproval (`Disapproval`);
- `PrinciplesV3` (P3 with common control);
- the composed order of decision: the rules, the veil, the cascade (step 1 protection from suffering, then freedom,
  checks, equal rights, the floor), and step 6 (`Decision`, majority weighted by standing among those affected, at the
  smallest able level).

A note on I1 (for `Lex.Finance`): the core's incentive axiom `self_interest` compares an actor's payoffs
state by state, ex post: in each state a self-interested actor's action is a best reply given that state and the
others' actions. Ex ante comparisons (before the state is known) are made by the veil, not by I1. -/

namespace Lex

open Filter

namespace Contract

variable {W : World} {C : Contract W}

/-! ## Order, incentives and lineages (moved from the modules named) -/

/-- A law that some chooser strictly prefers to another, over every long enough horizon, is not beaten by it. -/
theorem not_superior_of_lt {l l' : C.Law} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : ∀ᶠ n in Filter.atTop, C.value n φ l' < C.value n φ l) : ¬ C.Superior l' l := by
  rintro ⟨hp, -⟩
  obtain ⟨n, h1, h2⟩ := ((hp.apply φ hφ).and h).exists
  linarith

/-- A feasible law superior to `l` shows `l` is not justified. -/
theorem not_justified_of_superior {l l' : C.Law} (hl : l ∈ C.feasible) (h : C.Superior l l') :
    ¬ C.Justified l' :=
  fun hj => hj.2 l hl h

/-- **Pareto rejects** (every chooser). A law beaten, for some being in some state and for none the other way, by
a feasible law is not justified. -/
theorem not_justified_of_better {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hle : ∀ s b, C.welfare l s b ≤ C.welfare l' s b) (hlt : ∃ s b, C.welfare l s b < C.welfare l' s b) :
    ¬ C.Justified l :=
  fun hj => hj.2 l' hl' (superior_of_paretoBetter ⟨hle, hlt⟩)

/-- The utilitarian value of a law is the chance-weighted sum of the beings' expected welfare. -/
theorem value_id_eq (T : ℕ) (l : C.Law) :
    C.value T id l = ∑ b ∈ W.upto T, C.chance b * C.expWelfare l b := by
  rw [value_eq]
  rfl

/-- A human is a lineage of one (W7). -/
theorem copies_human {b : W.Being} (hb : W.kind b = .human) : copies b = 1 := by
  unfold copies
  rw [Finset.card_eq_one]
  refine ⟨b, Finset.ext fun b' => ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
  constructor
  · intro h
    exact W.lineage_single b' b h (Or.inl ((W.lineage_kind b' b h).trans hb))
  · rintro rfl
    rfl

/-- **Equal standing, equal chance.** Two beings that are not animals and are the only copies of their lineages
(every individual, by W7) have the same chance behind the veil. -/
theorem chance_eq_of_single {x y : W.Being} (hx : W.kind x ≠ .animal) (hy : W.kind y ≠ .animal)
    (hcx : copies x = 1) (hcy : copies y = 1) : C.chance x = C.chance y := by
  have ex := Contract.copies_mul_chance (C := C) x
  have ey := Contract.copies_mul_chance (C := C) y
  rw [hcx, Nat.cast_one, one_mul] at ex
  rw [hcy, Nat.cast_one, one_mul] at ey
  rw [ex, ey]
  exact C.persons_equal x y hx hy

/-- Two individuals have the same chance behind the veil. -/
theorem chance_eq_of_human {x y : W.Being} (hx : W.kind x = .human) (hy : W.kind y = .human) :
    C.chance x = C.chance y :=
  chance_eq_of_single (by rw [hx]; decide) (by rw [hy]; decide) (copies_human hx) (copies_human hy)

/-- **I1 at work.** A self-interested actor does not take an action that pays it less than another it could
take. -/
theorem act_ne_of_lt {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {a a' : C.Action} (hlt : C.payoffIf l s b a < C.payoffIf l s b a') : C.act l s b ≠ a := by
  rintro rfl
  exact absurd (C.self_interest l s b hb hs a') (not_le.2 hlt)

/-- **I2 at work** (restated from `Lex.MarketFailures`). Every actor follows its self-interest in some state. -/
theorem exists_selfish {b : W.Being} (hb : W.actor b) : ∃ s, C.selfish s b := by
  classical
  have h1 := C.mostly_selfish b hb
  have h2 : 0 ≤ ∑ s ∈ C.states, C.prob s := Finset.sum_nonneg fun s _ => (C.prob_pos s).le
  have h3 := h2.trans_lt h1
  obtain ⟨s, hs, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h3.ne')
  exact ⟨s, (Finset.mem_filter.1 hs).2⟩

/-- **G2 at work.** Every actor is good in some state. -/
theorem exists_good {b : W.Being} (hb : W.actor b) : ∃ s, ¬ C.bad s b := (C.bad_possible b hb).2

/-- **G2 at work.** Every actor is bad in some state. -/
theorem exists_bad {b : W.Being} (hb : W.actor b) : ∃ s, C.bad s b := (C.bad_possible b hb).1

/-- **(e) A law the veil justifies that meets a rule is chosen within the rule**: the rule never blocks a justified
law that enforces no surrender, so ordinary contracts, enforced by damages, remain enforceable under it. -/
theorem justifiedWithin_of_justified {S : Set C.Law} {l : C.Law} (h : C.Justified l) (hS : l ∈ S) :
    C.JustifiedWithin S l :=
  ⟨h.1, hS, fun l' hl' _ => h.2 l' hl'⟩

/-- **(e) A law that curtails a liberty a justified law frees, and frees nothing more, is not the freest justified
law.** If `lN` is justified, leaves free every liberty `lS` leaves anyone, and frees a liberty `lS` curtails, then
`lS` is not `FreestJustified` (the tie-break toward freedom never picks it). -/
theorem not_freestJustified_of_freer {lS lN : C.Law} {b : W.Being} {w : W.Liberty} (hN : C.Justified lN)
    (hkeeps : ∀ c u, C.free lS c u → C.free lN c u) (hfree : C.free lN b w) (hcur : ¬ C.free lS b w) :
    ¬ C.FreestJustified lS := fun h => hcur (h.2 lN hN hkeeps b w hfree)

/-- **(e) A justified law that leaves every liberty free is the freest justified law.** -/
theorem freestJustified_of_free {l : C.Law} (h : C.Justified l) (hall : ∀ b w, C.free l b w) :
    C.FreestJustified l :=
  ⟨h, fun _ _ _ b w _ => hall b w⟩

/-- **Copies split their lineage's standing.** Under the core's veil, a being's chance times the number of copies
in its lineage is its lineage's standing. -/
theorem chance_mul_copies {W : World} (C : Contract W) (b : W.Being) :
    C.chance b * ((W.finite_lineage (W.lineage b)).toFinset.card : ℝ) = C.standing (W.lineage b) := by
  rw [← C.standing_split, Finset.sum_congr rfl fun b' hb' => C.copies_equal b' b (by simpa using hb'),
    Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **The veil weighs each copy by one over its lineage's size.** For beings that are not animals (individuals, AIs,
merged beings), chance times lineage size is the same for all: the core's veil gives every copy the weight
`lineageWeight` gives it, up to one common factor. -/
theorem chance_mul_copies_eq {W : World} (C : Contract W) {b b' : W.Being} (hb : W.kind b ≠ .animal)
    (hb' : W.kind b' ≠ .animal) :
    C.chance b * ((W.finite_lineage (W.lineage b)).toFinset.card : ℝ) =
      C.chance b' * ((W.finite_lineage (W.lineage b')).toFinset.card : ℝ) := by
  rw [chance_mul_copies, chance_mul_copies, C.persons_equal b b' hb hb']

/-! ## Choosers: concavity tools (moved from the modules named) -/

/-- **A concave chooser's slopes** (restated from `Lex.Checks`, which this module does not import). If a gain `g`
lifts `x` to `x + g`, a loss `d` lowers `y` to `y - d`, and the gainer starts no higher than the loser ends
(`x ≤ y - d`) and ends no higher than the loser starts (`x + g ≤ y`), then per unit the gain is worth at least as
much to an increasing concave chooser as the loss costs: `(φ y - φ (y - d)) * g ≤ (φ (x + g) - φ x) * d`. -/
theorem gain_loss {φ : ℝ → ℝ} (hφ : Chooser φ) {x g y d : ℝ} (hg : 0 ≤ g) (hd : 0 ≤ d)
    (h1 : x ≤ y - d) (h2 : x + g ≤ y) :
    (φ y - φ (y - d)) * g ≤ (φ (x + g) - φ x) * d := by
  rcases hg.eq_or_lt with rfl | hg
  · simp
  rcases hd.eq_or_lt with rfl | hd
  · simp
  have hf : ConvexOn ℝ Set.univ (-φ) := hφ.2.neg
  have hyx : 0 < y - x := by linarith
  have k1 : g * (φ y - φ x) ≤ (y - x) * (φ (x + g) - φ x) := by
    rcases h2.eq_or_lt with h | h
    · subst h; exact le_of_eq (by ring)
    · have := hf.secant_mono_aux1 (Set.mem_univ x) (Set.mem_univ y) (by linarith : x < x + g) h
      simp only [Pi.neg_apply] at this
      linarith
  have k2 : (y - x) * (φ y - φ (y - d)) ≤ d * (φ y - φ x) := by
    rcases h1.eq_or_lt with h | h
    · subst h; exact le_of_eq (by ring)
    · have := hf.secant_mono_aux1 (Set.mem_univ x) (Set.mem_univ y) h (by linarith : y - d < y)
      simp only [Pi.neg_apply] at this
      linarith
  have k3 : (y - x) * ((φ y - φ (y - d)) * g) ≤ (y - x) * ((φ (x + g) - φ x) * d) := by
    nlinarith [mul_le_mul_of_nonneg_left k2 hg.le, mul_le_mul_of_nonneg_left k1 hd.le]
  exact le_of_mul_le_mul_left k3 hyx

/-- **Concavity: increments shrink** (restated from `Lex.Freedom`, which this module may not import). For every
chooser, the gain from `c` to `d` is at most the gain from `a` to `b` when the steps are equal and `a ≤ c`. -/
theorem chooser_incr {φ : ℝ → ℝ} (hφ : Chooser φ) {a b c d : ℝ} (hac : a ≤ c) (hab : a ≤ b)
    (h : b - a = d - c) : φ d - φ c ≤ φ b - φ a := by
  rcases (sub_nonneg.2 hab).eq_or_lt with ht | ht
  · have e1 : b = a := by linarith
    have e2 : d = c := by linarith
    rw [e1, e2]
    simp
  · have hD : 0 < d - a := by linarith
    have hl0 : 0 ≤ (b - a) / (d - a) := div_nonneg ht.le hD.le
    have hl1 : (b - a) / (d - a) ≤ 1 := (div_le_one hD).2 (by linarith)
    have c1 := hφ.2.2 (Set.mem_univ a) (Set.mem_univ d) hl0 (sub_nonneg.2 hl1) (by ring)
    have c2 := hφ.2.2 (Set.mem_univ a) (Set.mem_univ d) (sub_nonneg.2 hl1) hl0 (by ring)
    simp only [smul_eq_mul] at c1 c2
    have hk : (b - a) / (d - a) * (d - a) = b - a := div_mul_cancel₀ _ hD.ne'
    have e1 : (b - a) / (d - a) * a + (1 - (b - a) / (d - a)) * d = c := by
      have : (b - a) / (d - a) * a + (1 - (b - a) / (d - a)) * d = d - (b - a) / (d - a) * (d - a) := by ring
      rw [this, hk]
      linarith
    have e2 : (1 - (b - a) / (d - a)) * a + (b - a) / (d - a) * d = b := by
      have : (1 - (b - a) / (d - a)) * a + (b - a) / (d - a) * d = a + (b - a) / (d - a) * (d - a) := by ring
      rw [this, hk]
      ring
    rw [e1] at c1
    rw [e2] at c2
    linarith

/-- **A transfer that gains nothing is worse for every chooser (two equal weights).** If the loser ends no better
off than either of the two was (`a' ≤ a`, `a' ≤ b`) and the two together get no more (`a' + b' ≤ a + b`), then
`φ a' + φ b' ≤ φ a + φ b` for every chooser `φ`: the pair `(a', b')` is a loss and a spread of `(a, b)`. -/
theorem spread_le {φ : ℝ → ℝ} (hφ : Chooser φ) {a b a' b' : ℝ} (ha : a' ≤ a) (hb : a' ≤ b)
    (hsum : a' + b' ≤ a + b) : φ a' + φ b' ≤ φ a + φ b := by
  have h1 : φ b' ≤ φ (a + b - a') := hφ.1 (by linarith)
  rcases le_total a b with hab | hab
  · have := chooser_incr hφ (a := a') (b := a) (c := b) (d := a + b - a') (by linarith) ha (by ring)
    linarith
  · have := chooser_incr hφ (a := a') (b := b) (c := a) (d := a + b - a') (by linarith) hb (by ring)
    linarith

/-- Splitting two members out of a weighted sum: if two members `x ≠ y` of `U` have the same nonnegative weight
and their values add up to no more under `f` than under `g`, and every other member's value is no more, the
weighted sum is no more. -/
theorem sum_pair_le {β : Type*} [DecidableEq β] {U : Finset β} {x y : β} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (w f g : β → ℝ) (hw : ∀ b, 0 ≤ w b) (hwxy : w x = w y) (hpair : f x + f y ≤ g x + g y)
    (hrest : ∀ b ∈ U, b ≠ x → b ≠ y → f b ≤ g b) :
    ∑ b ∈ U, w b * f b ≤ ∑ b ∈ U, w b * g b := by
  have hy' : y ∈ U.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
  have ef := Finset.add_sum_erase U (fun b => w b * f b) hx
  have eg := Finset.add_sum_erase U (fun b => w b * g b) hx
  have ef' := Finset.add_sum_erase (U.erase x) (fun b => w b * f b) hy'
  have eg' := Finset.add_sum_erase (U.erase x) (fun b => w b * g b) hy'
  have h1 : w x * f x + w y * f y ≤ w x * g x + w y * g y := by
    rw [hwxy, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left hpair (hw y)
  have h2 : ∑ b ∈ (U.erase x).erase y, w b * f b ≤ ∑ b ∈ (U.erase x).erase y, w b * g b :=
    Finset.sum_le_sum fun b hb => by
      obtain ⟨hby, hb'⟩ := Finset.mem_erase.1 hb
      obtain ⟨hbx, hbU⟩ := Finset.mem_erase.1 hb'
      exact mul_le_mul_of_nonneg_left (hrest b hbU hbx hby) (hw b)
  linarith

/-- The strict form of `sum_pair_le`: if the two members' weight is positive and their values add up to strictly
less under `f`, the weighted sum is strictly less. -/
theorem sum_pair_lt {β : Type*} [DecidableEq β] {U : Finset β} {x y : β} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (w f g : β → ℝ) (hw : ∀ b, 0 ≤ w b) (hwxy : w x = w y) (hwy : 0 < w y) (hpair : f x + f y < g x + g y)
    (hrest : ∀ b ∈ U, b ≠ x → b ≠ y → f b ≤ g b) :
    ∑ b ∈ U, w b * f b < ∑ b ∈ U, w b * g b := by
  have hy' : y ∈ U.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
  have ef := Finset.add_sum_erase U (fun b => w b * f b) hx
  have eg := Finset.add_sum_erase U (fun b => w b * g b) hx
  have ef' := Finset.add_sum_erase (U.erase x) (fun b => w b * f b) hy'
  have eg' := Finset.add_sum_erase (U.erase x) (fun b => w b * g b) hy'
  have h1 : w x * f x + w y * f y < w x * g x + w y * g y := by
    rw [hwxy, ← mul_add, ← mul_add]
    exact mul_lt_mul_of_pos_left hpair hwy
  have h2 : ∑ b ∈ (U.erase x).erase y, w b * f b ≤ ∑ b ∈ (U.erase x).erase y, w b * g b :=
    Finset.sum_le_sum fun b hb => by
      obtain ⟨hby, hb'⟩ := Finset.mem_erase.1 hb
      obtain ⟨hbx, hbU⟩ := Finset.mem_erase.1 hb'
      exact mul_le_mul_of_nonneg_left (hrest b hbU hbx hby) (hw b)
  linarith

/-- **A function on the quotas that rises step by step from `i` to `m` is no lower at `m`.** -/
theorem chain_up {f : ℕ → ℝ} {i m : ℕ} (him : i ≤ m) (h : ∀ j, i ≤ j → j < m → f j ≤ f (j + 1)) :
    f i ≤ f m := by
  induction m, him using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih fun j hj hjk => h j hj (by omega)).trans (h k hik (by omega))

/-- **A function on the quotas that falls step by step from `m` to `i` is no higher at `i`.** -/
theorem chain_down {f : ℕ → ℝ} {m i : ℕ} (hmi : m ≤ i) (h : ∀ j, m ≤ j → j < i → f (j + 1) ≤ f j) :
    f i ≤ f m := by
  induction i, hmi using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih => exact (h k hmk (by omega)).trans (ih fun j hj hjk => h j hj (by omega))

/-- **A function that falls (weakly) at every step before `q` and rises (weakly) at every step from `q` on is least
at `q`.** -/
theorem le_of_steps {f : ℕ → ℝ} {q : ℕ} (h1 : ∀ j < q, f (j + 1) ≤ f j)
    (h2 : ∀ j, q ≤ j → f j ≤ f (j + 1)) (m : ℕ) : f q ≤ f m := by
  rcases le_total q m with h | h
  · exact chain_up h fun j hj _ => h2 j hj
  · exact chain_down h fun j _ hj => h1 j hj

/-- **The chord.** A concave function lies above its chord: for `u ≤ t ≤ v`,
`(v - t) g(u) + (t - u) g(v) ≤ (v - u) g(t)`. -/
theorem chord {g : ℝ → ℝ} (hg : ConcaveOn ℝ Set.univ g) {u t v : ℝ} (h1 : u ≤ t) (h2 : t ≤ v) :
    (v - t) * g u + (t - u) * g v ≤ (v - u) * g t := by
  rcases eq_or_lt_of_le (h1.trans h2) with h | h
  · have ht : t = u := le_antisymm (by rw [h]; exact h2) h1
    subst ht h
    simp
  · have hd : 0 < v - u := sub_pos.2 h
    have hne : v - u ≠ 0 := hd.ne'
    have hab : (v - t) / (v - u) + (t - u) / (v - u) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hne]; ring
    have key := hg.2 (Set.mem_univ u) (Set.mem_univ v)
      (div_nonneg (sub_nonneg.2 h2) hd.le) (div_nonneg (sub_nonneg.2 h1) hd.le) hab
    have ht : ((v - t) / (v - u)) • u + ((t - u) / (v - u)) • v = t := by
      simp only [smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]; ring
    rw [ht] at key
    simp only [smul_eq_mul] at key
    have hk := mul_le_mul_of_nonneg_left key hd.le
    have e : (v - u) * ((v - t) / (v - u) * g u + (t - u) / (v - u) * g v) =
        (v - t) * g u + (t - u) * g v := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, mul_div_assoc', mul_div_cancel_left₀ _ hne]
    linarith

/-- **A contraction toward the mean helps every chooser (two outcomes).** If `x, y` lie in `[c, a]` and their
weighted mean is at least that of `c, a`, every increasing concave `φ` gives `x, y` at least the weighted value of
`c, a`. -/
theorem two_contract {φ : ℝ → ℝ} (hφ : Chooser φ) {p q c a x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hcx : c ≤ x) (hxa : x ≤ a) (hcy : c ≤ y) (hya : y ≤ a) (hm : p * c + q * a ≤ p * x + q * y) :
    p * φ c + q * φ a ≤ p * φ x + q * φ y := by
  have h := two_point (S := (Finset.univ : Finset Bool)) (π := fun b => if b then q else p)
    (fun b _ => by cases b <;> simp [hp, hq]) hφ (X := fun b => if b then y else x)
    (Y := fun b => if b then a else c) (hcx.trans hxa)
    (fun b _ => by cases b <;> simp) (fun b _ => by cases b <;> simp [hcx, hxa, hcy, hya])
    (by simpa [Fintype.sum_bool, add_comm] using hm)
  simpa [Fintype.sum_bool, add_comm] using h

/-- **The strict form, for strictly concave choosers.** If moreover `c < x ≤ y < a` and the weights are positive,
every increasing strictly concave `φ` strictly prefers `x, y`. -/
theorem two_contract_strict {φ : ℝ → ℝ} (hmono : Monotone φ) (hφ : StrictConcaveOn ℝ Set.univ φ)
    {p q c a x y : ℝ} (hp : 0 < p) (hq : 0 < q) (hcx : c < x) (hxy : x ≤ y) (hya : y < a)
    (hm : p * c + q * a ≤ p * x + q * y) :
    p * φ c + q * φ a < p * φ x + q * φ y := by
  have hca : c < a := by linarith
  set k := (φ a - φ c) / (a - c) with hk
  have hk0 : 0 ≤ k := div_nonneg (sub_nonneg.2 (hmono hca.le)) (sub_pos.2 hca).le
  -- strictly above the chord at every interior point
  have above : ∀ z, c < z → z < a → φ c + k * (z - c) < φ z := by
    intro z hcz hza
    have hs := hφ.slope_anti_adjacent (Set.mem_univ c) (Set.mem_univ a) hcz hza
    rw [div_lt_div_iff₀ (sub_pos.2 hza) (sub_pos.2 hcz)] at hs
    have e : φ c + k * (z - c) - φ z = ((φ a - φ c) * (z - c) - (φ z - φ c) * (a - c)) / (a - c) := by
      rw [hk]; field_simp; ring
    have hneg : (φ a - φ c) * (z - c) - (φ z - φ c) * (a - c) < 0 := by nlinarith
    have : φ c + k * (z - c) - φ z < 0 := by
      rw [e]; exact div_neg_of_neg_of_pos hneg (sub_pos.2 hca)
    linarith
  have h1 := above x hcx (hxy.trans_lt hya)
  have h2 := above y (hcx.trans_le hxy) hya
  have ha : φ a = φ c + k * (a - c) := by rw [hk]; field_simp; ring
  have := mul_le_mul_of_nonneg_left hm hk0
  nlinarith [mul_lt_mul_of_pos_left h1 hp, mul_lt_mul_of_pos_left h2 hq]

theorem max_sub_max (a b : ℝ) : max (a - b) 0 - max (b - a) 0 = a - b := by
  rcases le_total a b with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

/-! ## Lotteries over states (from `Lex.Corporations`; `mass` and `jensen_states` from `Lex.Torts`) -/

section Lotteries

variable {σ : Type*} {S : Finset σ} {π : σ → ℝ}

/-- What the prospect `X` (the outcome `X s` in each state `s ∈ S`, of weight `π s`) is worth to the chooser `φ`. -/
def lot (S : Finset σ) (π : σ → ℝ) (φ : ℝ → ℝ) (X : σ → ℝ) : ℝ := ∑ s ∈ S, π s * φ (X s)

/-- **More is better.** A prospect at least as good in every state is worth at least as much to every increasing
chooser. -/
theorem lot_mono (hπ : ∀ s ∈ S, 0 ≤ π s) {φ : ℝ → ℝ} (hφ : Monotone φ) {X Y : σ → ℝ}
    (h : ∀ s ∈ S, X s ≤ Y s) : lot S π φ X ≤ lot S π φ Y :=
  Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hφ (h s hs)) (hπ s hs)

/-- The utilitarian strictly prefers a prospect at least as good in every state and better in a state of positive
weight. -/
theorem lot_id_lt (hπ : ∀ s ∈ S, 0 ≤ π s) {X Y : σ → ℝ} (h : ∀ s ∈ S, X s ≤ Y s)
    (hs : ∃ s ∈ S, 0 < π s ∧ X s < Y s) : lot S π id X < lot S π id Y := by
  obtain ⟨s0, hs0, hπ0, hlt⟩ := hs
  exact Finset.sum_lt_sum (fun s hs => mul_le_mul_of_nonneg_left (h s hs) (hπ s hs))
    ⟨s0, hs0, mul_lt_mul_of_pos_left hlt hπ0⟩

/-- **Insuring the tail at a fair price (every chooser).** `Y` is a prospect and `Z` another with at least the same
mean, never below a level `t`, and above `Y` only in states where it is exactly `t`: `Z` cuts off `Y`'s worst outcomes
at `t` and pays for it out of the better ones (a stop-loss cover, or a fixed sum in place of a risk). Every increasing
concave chooser weakly prefers `Z`. With `Z` constant this is Jensen's inequality. -/
theorem cut_le (hπ : ∀ s ∈ S, 0 ≤ π s) {φ : ℝ → ℝ} (hφ : Chooser φ) {Y Z : σ → ℝ} {t : ℝ}
    (hZ : ∀ s ∈ S, t ≤ Z s) (hYZ : ∀ s ∈ S, Y s < Z s → Z s = t)
    (hm : ∑ s ∈ S, π s * Y s ≤ ∑ s ∈ S, π s * Z s) : lot S π φ Y ≤ lot S π φ Z := by
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ t
  have key : ∀ s ∈ S, k * (Z s - Y s) ≤ φ (Z s) - φ (Y s) := by
    intro s hs
    rcases lt_or_ge (Y s) (Z s) with hlt | hle
    · have e := hYZ s hs hlt
      have h1 := hk (Y s)
      rw [e]
      rw [e] at hlt
      linarith
    · -- `t ≤ Z s ≤ Y s`: the chord from `Z s` to `Y s` is no steeper than the supergradient at `t`
      rcases (hZ s hs).eq_or_lt with ht | ht
      · have h1 := hk (Y s)
        rw [← ht]
        linarith
      rcases hle.eq_or_lt with he | he
      · rw [he]; simp
      have h1 := hφ.2.slope_anti_adjacent (Set.mem_univ t) (Set.mem_univ (Y s)) ht he
      have h2 := hk (Z s)
      have h3 : (φ (Z s) - φ t) / (Z s - t) ≤ k := by
        rw [div_le_iff₀ (sub_pos.2 ht)]; linarith
      have h4 : (φ (Y s) - φ (Z s)) / (Y s - Z s) ≤ k := h1.trans h3
      rw [div_le_iff₀ (sub_pos.2 he)] at h4
      linarith
  have h1 : ∑ s ∈ S, π s * (k * (Z s - Y s)) ≤ ∑ s ∈ S, π s * (φ (Z s) - φ (Y s)) :=
    Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (key s hs) (hπ s hs)
  have h2 : ∑ s ∈ S, π s * (k * (Z s - Y s)) = k * ∑ s ∈ S, π s * Z s - k * ∑ s ∈ S, π s * Y s := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h3 : ∑ s ∈ S, π s * (φ (Z s) - φ (Y s)) = lot S π φ Z - lot S π φ Y := by
    unfold lot
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h4 := mul_le_mul_of_nonneg_left hm hk0
  linarith

/-- **The cut is strict for a cautious chooser.** If `Z` never falls below `t` and `Y` does in a state of positive
weight, the chooser `min (·, t)` (maximin at the level `t`) strictly prefers `Z`. -/
theorem cut_lt_min (hπ : ∀ s ∈ S, 0 ≤ π s) {Y Z : σ → ℝ} {t : ℝ} (hZ : ∀ s ∈ S, t ≤ Z s)
    (hs : ∃ s ∈ S, 0 < π s ∧ Y s < t) :
    lot S π (fun x => min x t) Y < lot S π (fun x => min x t) Z := by
  obtain ⟨s0, hs0, hπ0, hlt⟩ := hs
  refine Finset.sum_lt_sum (fun s hs => mul_le_mul_of_nonneg_left ?_ (hπ s hs))
    ⟨s0, hs0, mul_lt_mul_of_pos_left ?_ hπ0⟩
  · show min (Y s) t ≤ min (Z s) t
    rw [min_eq_right (hZ s hs)]
    exact min_le_right _ _
  · show min (Y s0) t < min (Z s0) t
    rw [min_eq_right (hZ s0 hs0), min_eq_left hlt.le]
    exact hlt

/-- **Jensen's inequality for an equal split.** For a concave `φ`, the values at the points `x j` add up to no more
than `n` times the value at their average. -/
theorem jensen_pool {ι : Type*} {J : Finset ι} (hJ : J.Nonempty) {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ)
    (x : ι → ℝ) : ∑ j ∈ J, φ (x j) ≤ J.card * φ ((∑ j ∈ J, x j) / J.card) := by
  have hn : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  have h := hφ.le_map_sum (t := J) (w := fun _ => 1 / (J.card : ℝ)) (p := x)
    (fun _ _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hn.ne'])
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  have e : 1 / (J.card : ℝ) * ∑ j ∈ J, x j = (∑ j ∈ J, x j) / J.card := by ring
  rw [e] at h
  have h2 := mul_le_mul_of_nonneg_left h hn.le
  rw [← mul_assoc, mul_one_div_cancel hn.ne', one_mul] at h2
  exact h2

/-- **Sharing (every chooser).** Members `j ∈ J` of a group face the prospects `x j`; under a sharing arrangement each
gets `y s` in the state `s`, at least the group's average there. Then the members' prospects, added up, are worth no
more to any chooser than `|J|` times the shared prospect. (Pooling is such an arrangement, with `y` the average;
insurance at a fair premium another, with `y` constant.) -/
theorem share_le {ι : Type*} {J : Finset ι} (hπ : ∀ s ∈ S, 0 ≤ π s) {φ : ℝ → ℝ} (hφ : Chooser φ)
    {x : ι → σ → ℝ} {y : σ → ℝ} (hxy : ∀ s ∈ S, (∑ j ∈ J, x j s) / J.card ≤ y s) :
    ∑ j ∈ J, lot S π φ (x j) ≤ J.card * lot S π φ y := by
  rcases J.eq_empty_or_nonempty with he | hJ
  · simp [he]
  unfold lot
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [← Finset.mul_sum]
  have h1 := jensen_pool hJ hφ.2 fun j => x j s
  have h2 := hφ.1 (hxy s hs)
  have hn : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
  calc π s * ∑ j ∈ J, φ (x j s) ≤ π s * (J.card * φ (y s)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hn)) (hπ s hs)
    _ = J.card * (π s * φ (y s)) := by ring

/-- **Sharing is strict for a cautious chooser.** If in a state `s0` of positive weight some member's outcome is below
the shared outcome, the chooser `min (·, y s0)` strictly prefers the sharing arrangement. -/
theorem share_lt_min {ι : Type*} {J : Finset ι} (hπ : ∀ s ∈ S, 0 ≤ π s) {x : ι → σ → ℝ} {y : σ → ℝ}
    (hxy : ∀ s ∈ S, (∑ j ∈ J, x j s) / J.card ≤ y s) {s0 : σ} (hs0 : s0 ∈ S) (hπ0 : 0 < π s0) {j1 : ι}
    (hj1 : j1 ∈ J) (hlt : x j1 s0 < y s0) :
    ∑ j ∈ J, lot S π (fun z => min z (y s0)) (x j) < J.card * lot S π (fun z => min z (y s0)) y := by
  have hJ : J.Nonempty := ⟨j1, hj1⟩
  have hn : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
  have hc : Chooser fun z => min z (y s0) := chooser_min _
  unfold lot
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun s hs => ?_) ⟨s0, hs0, ?_⟩
  · rw [← Finset.mul_sum]
    have h1 := jensen_pool hJ hc.2 fun j => x j s
    have h2 := hc.1 (hxy s hs)
    calc π s * ∑ j ∈ J, min (x j s) (y s0) ≤ π s * (J.card * min (y s) (y s0)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hn)) (hπ s hs)
      _ = J.card * (π s * min (y s) (y s0)) := by ring
  · rw [← Finset.mul_sum]
    show π s0 * ∑ i ∈ J, min (x i s0) (y s0) < (J.card : ℝ) * (π s0 * min (y s0) (y s0))
    rw [min_self]
    have h1 : ∑ j ∈ J, min (x j s0) (y s0) < ∑ j ∈ J, y s0 :=
      Finset.sum_lt_sum (fun j _ => min_le_right _ _) ⟨j1, hj1, by rw [min_eq_left hlt.le]; exact hlt⟩
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    calc π s0 * ∑ j ∈ J, min (x j s0) (y s0) < π s0 * (J.card * y s0) := mul_lt_mul_of_pos_left h1 hπ0
      _ = J.card * (π s0 * y s0) := by ring

/-- If the outcomes of a group are not all equal, some member's is below their average. -/
theorem exists_lt_avg {ι : Type*} {J : Finset ι} {x : ι → ℝ} {j1 j2 : ι} (hj1 : j1 ∈ J) (hj2 : j2 ∈ J)
    (hne : x j1 ≠ x j2) : ∃ j ∈ J, x j < (∑ i ∈ J, x i) / J.card := by
  by_contra hcon
  push Not at hcon
  have hn : (0 : ℝ) < J.card := by exact_mod_cast Finset.card_pos.2 ⟨j1, hj1⟩
  set a := (∑ i ∈ J, x i) / J.card with ha
  have hsum : ∑ i ∈ J, (x i - a) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ha]
    field_simp
    ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => sub_nonneg.2 (hcon i hi)).1 hsum
  have e1 := hz j1 hj1
  have e2 := hz j2 hj2
  exact hne (by linarith)

/-- Relabelling the states by a bijection that keeps the set of states and their weights does not change what a
prospect is worth. -/
theorem lot_comp_equiv (e : σ ≃ σ) (hS : ∀ s, s ∈ S ↔ e s ∈ S) (hπe : ∀ s, π (e s) = π s) (φ : ℝ → ℝ)
    (X : σ → ℝ) : lot S π φ (X ∘ e) = lot S π φ X :=
  Finset.sum_equiv e hS fun s _ => by simp [hπe]

/-- **Jensen over the states.** A prospect is worth at most its mean, held for sure, to every chooser. -/
theorem jensen_lot (hπ : ∀ s ∈ S, 0 ≤ π s) (hS : 0 < ∑ s ∈ S, π s) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (X : σ → ℝ) : lot S π φ X ≤ (∑ s ∈ S, π s) * φ ((∑ s ∈ S, π s * X s) / ∑ s ∈ S, π s) := by
  have h := cut_le hπ hφ (Y := X) (Z := fun _ => (∑ s ∈ S, π s * X s) / ∑ s ∈ S, π s)
    (t := (∑ s ∈ S, π s * X s) / ∑ s ∈ S, π s) (fun _ _ => le_rfl) (fun _ _ _ => rfl) (le_of_eq (by
      have hS2 := hS.ne'
      rw [← Finset.sum_mul]
      field_simp))
  refine h.trans (le_of_eq ?_)
  unfold lot
  rw [Finset.sum_mul]

end Lotteries

/-- The total chance of the states. -/
noncomputable def mass (C : Contract W) : ℝ := ∑ s ∈ C.states, C.prob s

/-- **Jensen's inequality over the states**, for a concave `φ`. -/
theorem jensen_states {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) (x : C.State → ℝ) :
    ∑ s ∈ C.states, C.prob s * φ (x s) ≤ mass C * φ ((∑ s ∈ C.states, C.prob s * x s) / mass C) := by
  rcases C.states.eq_empty_or_nonempty with he | hne
  · simp [he, mass]
  have hP : 0 < mass C := Finset.sum_pos (fun s _ => C.prob_pos s) hne
  have h1 : ∑ s ∈ C.states, C.prob s / mass C = 1 := by
    rw [← Finset.sum_div]
    exact div_self hP.ne'
  have h := hφ.le_map_sum (t := C.states) (w := fun s => C.prob s / mass C) (p := x)
    (fun s _ => (div_pos (C.prob_pos s) hP).le) h1 (fun s _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  have e1 : ∑ s ∈ C.states, C.prob s / mass C * φ (x s) = (∑ s ∈ C.states, C.prob s * φ (x s)) / mass C := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by ring
  have e2 : ∑ s ∈ C.states, C.prob s / mass C * x s = (∑ s ∈ C.states, C.prob s * x s) / mass C := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e1, e2, div_le_iff₀ hP] at h
  linarith

/-! ## Differences between laws that differ on a finite set (from `Lex.Accountability`; `Lex.Torts`' `gap` is `delta`) -/

/-- The change in a chooser's value from `l'` to `l`, counted over a finite set `S` of beings: outside `S` the two
laws give every being the same welfare. -/
noncomputable def delta (C : Contract W) (S : Finset W.Being) (φ : ℝ → ℝ) (l l' : C.Law) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ S, C.prob s * C.chance b * (φ (C.welfare l s b) - φ (C.welfare l' s b))

/-- If two laws differ only for the beings in `S`, then over any horizon that includes `S`, the difference of their
values to a chooser is `delta`. -/
theorem value_sub_eq_delta {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) (φ : ℝ → ℝ) {T : ℕ}
    (hT : ∀ b ∈ S, W.gen b ≤ T) : C.value T φ l - C.value T φ l' = delta C S φ l l' := by
  unfold Contract.value delta
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  have hsub : S ⊆ W.upto T := fun b hb => W.mem_upto.2 (hT b hb)
  have h0 : ∀ b ∈ W.upto T, b ∉ S →
      C.prob s * C.chance b * φ (C.welfare l s b) - C.prob s * C.chance b * φ (C.welfare l' s b) = 0 := by
    intro b _ hb
    rw [hS s b hb]
    ring
  rw [← Finset.sum_subset hsub h0]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- Over every long enough horizon, the difference of the values of two laws that differ only on `S` is `delta`. -/
theorem eventually_value_sub {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) (φ : ℝ → ℝ) :
    ∀ᶠ T in Filter.atTop, C.value T φ l - C.value T φ l' = delta C S φ l l' :=
  Filter.eventually_atTop.2 ⟨S.sup W.gen, fun _ hT =>
    value_sub_eq_delta S hS φ fun _ hb => (Finset.le_sup hb).trans hT⟩

/-- If every chooser's `delta` is nonnegative, every chooser weakly prefers `l` to `l'`. -/
theorem prefers_of_delta {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b)
    (h : ∀ φ, Chooser φ → 0 ≤ delta C S φ l l') : C.Prefers l l' :=
  Prefers.of_ge (S.sup W.gen) fun _ hT φ hφ => by
    linarith [h φ hφ, value_sub_eq_delta S hS φ fun _ hb => (Finset.le_sup hb).trans hT]

/-- If every chooser's `delta` is nonnegative and the utilitarian's is positive, `l` is superior to `l'`. -/
theorem superior_of_delta {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b)
    (h : ∀ φ, Chooser φ → 0 ≤ delta C S φ l l') (hid : 0 < delta C S id l l') : C.Superior l l' :=
  ⟨prefers_of_delta S hS h, id, chooser_id, (eventually_value_sub S hS id).mono fun _ hT => by linarith⟩

/-- If some chooser's `delta` from `l'` to `l` is positive, `l'` is not superior to `l`. -/
theorem not_superior_of_delta {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : 0 < delta C S φ l l') : ¬ C.Superior l' l :=
  not_superior_of_lt hφ ((eventually_value_sub S hS φ).mono fun _ hT => by linarith)

/-- `delta` changes sign when the laws are swapped. -/
theorem delta_swap (S : Finset W.Being) (φ : ℝ → ℝ) (l l' : C.Law) :
    delta C S φ l l' = - delta C S φ l' l := by
  simp only [delta, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ## Groups (from `Lex.Corporations`, `Lex.Finance`, `Lex.MarketFailures`, `Lex.Tax`, `Lex.Property`) -/

/-- What the beings of the group `G` can expect under `l`, valued by `φ` and weighted by their chances. -/
noncomputable def gsum (C : Contract W) (G : Finset W.Being) (φ : ℝ → ℝ) (l : C.Law) : ℝ :=
  ∑ b ∈ G, C.chance b * C.expect φ l b

/-- A being's expectation is the worth of its prospect over the states. -/
theorem expect_eq_lot (φ : ℝ → ℝ) (l : C.Law) (b : W.Being) :
    C.expect φ l b = lot C.states C.prob φ (fun s => C.welfare l s b) := rfl

/-- Once the horizon reaches every being of `G`, the difference between two laws' worth to a chooser is the difference
of the group sums, if the laws treat every being outside `G` alike. -/
theorem value_sub_eq_gsum {l l' : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) {T : ℕ} (hT : G.sup W.gen ≤ T)
    (φ : ℝ → ℝ) : C.value T φ l - C.value T φ l' = gsum C G φ l - gsum C G φ l' := by
  classical
  have hsub : G ⊆ W.upto T := fun b hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT)
  have e1 := Finset.sum_sdiff hsub (f := fun b => C.chance b * C.expect φ l b)
  have e2 := Finset.sum_sdiff hsub (f := fun b => C.chance b * C.expect φ l' b)
  have e3 : ∑ b ∈ W.upto T \ G, C.chance b * C.expect φ l' b =
      ∑ b ∈ W.upto T \ G, C.chance b * C.expect φ l b :=
    Finset.sum_congr rfl fun b hb => by
      have hb' := (Finset.mem_sdiff.1 hb).2
      have hw : ∀ s, C.welfare l' s b = C.welfare l s b := fun s => hout s b hb'
      simp only [Contract.expect, hw]
  rw [Contract.value_eq, Contract.value_eq, ← e1, ← e2, e3]
  unfold gsum
  ring

/-- **The group bridge (every chooser).** If two laws treat every being outside `G` alike and every chooser finds the
group no worse off under `l`, every chooser behind the veil weakly prefers `l`. -/
theorem prefers_of_gsum {l l' : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hG : ∀ φ, Chooser φ → gsum C G φ l' ≤ gsum C G φ l) : C.Prefers l l' :=
  (Filter.eventually_ge_atTop (G.sup W.gen)).mono fun T hT φ hφ => by
    have h1 := value_sub_eq_gsum G hout hT φ
    have h2 := hG φ hφ
    linarith

/-- **The group bridge (superior).** If moreover some chooser finds the group strictly better off under `l`, `l` is
superior to `l'`. -/
theorem superior_of_gsum {l l' : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hG : ∀ φ, Chooser φ → gsum C G φ l' ≤ gsum C G φ l) {φ0 : ℝ → ℝ} (hφ0 : Chooser φ0)
    (h0 : gsum C G φ0 l' < gsum C G φ0 l) : C.Superior l l' :=
  ⟨prefers_of_gsum G hout hG, φ0, hφ0, (Filter.eventually_ge_atTop (G.sup W.gen)).mono fun T hT => by
    have h1 := value_sub_eq_gsum G hout hT φ0
    linarith⟩

/-- **The being-by-being bridge (superior), for any strict chooser.** If every chooser finds every being no worse off
under `l`, and some chooser `φ0` finds some being strictly better off, `l` is superior to `l'`. (The core's
`superior_of_expect` takes `φ0 = id`.) -/
theorem superior_of_expect' {l l' : C.Law} (h : ∀ φ, Chooser φ → ∀ b, C.expect φ l' b ≤ C.expect φ l b)
    {φ0 : ℝ → ℝ} (hφ0 : Chooser φ0) {b0 : W.Being} (h0 : C.expect φ0 l' b0 < C.expect φ0 l b0) :
    C.Superior l l' := by
  refine ⟨Contract.prefers_of_expect h, φ0, hφ0, (Filter.eventually_ge_atTop (W.gen b0)).mono fun T hT => ?_⟩
  rw [Contract.value_eq, Contract.value_eq]
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (h φ0 hφ0 b) (C.chance_pos b).le)
    ⟨b0, W.mem_upto.2 hT, mul_lt_mul_of_pos_left h0 (C.chance_pos b0)⟩

/-- For a group of beings with equal chances, the group sum is the common chance times the sum of the members'
expectations. -/
theorem gsum_equal {G : Finset W.Being} {c0 : ℝ} (hc : ∀ b ∈ G, C.chance b = c0) (φ : ℝ → ℝ) (l : C.Law) :
    gsum C G φ l = c0 * ∑ b ∈ G, C.expect φ l b := by
  unfold gsum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b hb => by rw [hc b hb]

/-- **A sure floor beats a lower mean, for every chooser** (Jensen, through the supergradient of `Lex.Axioms`). If
the being `b` gets at least `x` in every state under `l'`, and its expected welfare under `l` is at most `x`, every
chooser finds `b` no worse off under `l'`. -/
theorem expect_le_of_floor {l l' : C.Law} {b : W.Being} {x : ℝ} (hfl : ∀ s, x ≤ C.welfare l' s b)
    (hm : ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * x) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    Contract.expect C φ l b ≤ Contract.expect C φ l' b := by
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ x
  unfold Contract.expect
  have h1 : ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) ≤
      ∑ s ∈ C.states, (C.prob s * φ x + k * (C.prob s * C.welfare l s b) - k * x * C.prob s) :=
    Finset.sum_le_sum fun s _ =>
      calc C.prob s * φ (C.welfare l s b) ≤ C.prob s * (φ x + k * (C.welfare l s b - x)) :=
            mul_le_mul_of_nonneg_left (hk _) (C.prob_pos s).le
        _ = C.prob s * φ x + k * (C.prob s * C.welfare l s b) - k * x * C.prob s := by ring
  have h2 : ∑ s ∈ C.states, (C.prob s * φ x + k * (C.prob s * C.welfare l s b) - k * x * C.prob s) =
      (∑ s ∈ C.states, C.prob s) * φ x + k * ∑ s ∈ C.states, C.prob s * C.welfare l s b -
        k * x * ∑ s ∈ C.states, C.prob s := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have h3 : (∑ s ∈ C.states, C.prob s) * φ x ≤ ∑ s ∈ C.states, C.prob s * φ (C.welfare l' s b) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hfl s)) (C.prob_pos s).le
  have h4 : k * ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ k * (mass C * x) :=
    mul_le_mul_of_nonneg_left hm hk0
  unfold mass at h4
  nlinarith

/-- **Insurance is valued by every chooser** (the two-outcome lemma of `Lex.Axioms`). If under `l` the being `b` gets
one of two outcomes `lo ≤ hi`, under `l'` it stays within `[lo, hi]`, and its expected welfare under `l'` is at least
that under `l`, every chooser finds `b` no worse off under `l'`. -/
theorem expect_le_of_spread {l l' : C.Law} {b : W.Being} {lo hi : ℝ} (hlh : lo ≤ hi)
    (h2 : ∀ s, C.welfare l s b = lo ∨ C.welfare l s b = hi)
    (hin : ∀ s, lo ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ hi)
    (hm : ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ ∑ s ∈ C.states, C.prob s * C.welfare l' s b)
    {φ : ℝ → ℝ} (hφ : Chooser φ) : Contract.expect C φ l b ≤ Contract.expect C φ l' b := by
  unfold Contract.expect
  exact Contract.two_point (fun s _ => (C.prob_pos s).le) hφ hlh (fun s _ => (h2 s).symm) (fun s _ => hin s) hm

/-- **Ranking laws within a group.** If `l` and `l'` agree outside the group `G`, and by every chooser's lights every
being of `G` can expect at least as much under `l'`, every chooser weakly prefers `l'`. -/
theorem prefers_of_group {G : Finset W.Being} {l l' : C.Law}
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hin : ∀ φ, Chooser φ → ∀ b ∈ G, Contract.expect C φ l b ≤ Contract.expect C φ l' b) :
    C.Prefers l' l :=
  Contract.prefers_of_expect fun φ hφ b => by
    by_cases hb : b ∈ G
    · exact hin φ hφ b hb
    · exact le_of_eq (by simp only [Contract.expect, fun s => hout s b hb])

/-- **Superiority within a group**: as `prefers_of_group`, and some being of `G` can expect strictly more under `l'`
by the utilitarian's lights. -/
theorem superior_of_group {G : Finset W.Being} {l l' : C.Law}
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hin : ∀ φ, Chooser φ → ∀ b ∈ G, Contract.expect C φ l b ≤ Contract.expect C φ l' b)
    (hs : ∃ b ∈ G, Contract.expect C id l b < Contract.expect C id l' b) : C.Superior l' l := by
  obtain ⟨b₀, -, hb₀⟩ := hs
  refine Contract.superior_of_expect (fun φ hφ b => ?_) ⟨b₀, hb₀⟩
  by_cases hb : b ∈ G
  · exact hin φ hφ b hb
  · exact le_of_eq (by simp only [Contract.expect, fun s => hout s b hb])

/-- **A floor within a group cannot be overturned from below.** If `l` and `l'` agree outside `G`, `l` gives every
being of `G` at least `t` in every state, and `l'` leaves some being of `G` below `t` in some state, then `l'` is not
superior to `l`: the cautious chooser `min (·, t)` objects. -/
theorem not_superior_of_floorOn {G : Finset W.Being} {l l' : C.Law} {t : ℝ}
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hfl : ∀ s b, b ∈ G → t ≤ C.welfare l s b) (hlow : ∃ s, ∃ b ∈ G, C.welfare l' s b < t) :
    ¬ C.Superior l' l := by
  rintro ⟨hpref, -⟩
  obtain ⟨s₀, b₀, hb₀G, hb₀⟩ := hlow
  have hev := hpref.apply (fun x => min x t) (chooser_min t)
  obtain ⟨T, hT⟩ := (hev.and (Filter.eventually_ge_atTop (W.gen b₀))).exists
  have hle : ∀ s b, min (C.welfare l' s b) t ≤ min (C.welfare l s b) t := by
    intro s b
    by_cases hb : b ∈ G
    · rw [min_eq_right (hfl s b hb)]
      exact min_le_right _ _
    · rw [hout s b hb]
  have key : C.value T (fun x => min x t) l' < C.value T (fun x => min x t) l := by
    unfold Contract.value
    refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hle s b) (Contract.weight_pos s b).le) ⟨s₀, C.mem_states s₀, ?_⟩
    refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle s₀ b)
      (Contract.weight_pos s₀ b).le) ⟨b₀, W.mem_upto.2 hT.2, ?_⟩
    refine mul_lt_mul_of_pos_left ?_ (Contract.weight_pos s₀ b₀)
    show min (C.welfare l' s₀ b₀) t < min (C.welfare l s₀ b₀) t
    rw [min_eq_right (hfl s₀ b₀ hb₀G), min_eq_left hb₀.le]
    exact hb₀
  exact absurd hT.1 (not_le.2 key)

/-- **The utilitarian's strict preference blocks superiority.** If every being can expect at least as much under `l`
as under `l'` by the utilitarian's lights, and some being strictly more, then `l'` is not superior to `l`. -/
theorem not_superior_of_util {l l' : C.Law}
    (hle : ∀ b, Contract.expect C id l' b ≤ Contract.expect C id l b)
    (hlt : ∃ b, Contract.expect C id l' b < Contract.expect C id l b) : ¬ C.Superior l' l := by
  rintro ⟨hp, -⟩
  obtain ⟨b₀, hb₀⟩ := hlt
  obtain ⟨T, hT⟩ := ((hp.apply id chooser_id).and (Filter.eventually_ge_atTop (W.gen b₀))).exists
  have key : C.value T id l' < C.value T id l := by
    rw [Contract.value_eq, Contract.value_eq]
    exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle b) (C.chance_pos b).le)
      ⟨b₀, W.mem_upto.2 hT.2, mul_lt_mul_of_pos_left hb₀ (C.chance_pos b₀)⟩
  exact absurd hT.1 (not_le.2 key)

open Classical in
/-- The expectation of what turns on a property of the state. -/
theorem sum_ite_prop (P : C.State → Prop) (x y : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if P s then x else y) =
      (∑ s ∈ C.states with P s, C.prob s) * x + (mass C - ∑ s ∈ C.states with P s, C.prob s) * y := by
  have h := Finset.sum_filter_add_sum_filter_not C.states P C.prob
  simp only [mul_ite, Finset.sum_ite, ← Finset.sum_mul, mass]
  rw [eq_sub_of_add_eq' h]

/-- Two laws that treat the beings outside `G` alike differ, in a state's part of the veil's value over a horizon
that contains `G`, only by what they give `G`. -/
theorem state_compare {G : Finset W.Being} {T : ℕ} (hsub : G ⊆ W.upto T) {l l' : C.Law} (s : C.State)
    (φ : ℝ → ℝ) (hout : ∀ b, b ∉ G → C.welfare l' s b = C.welfare l s b) :
    ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (C.welfare l' s b) -
        ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (C.welfare l s b) =
      C.prob s * (∑ b ∈ G, C.chance b * φ (C.welfare l' s b) - ∑ b ∈ G, C.chance b * φ (C.welfare l s b)) := by
  classical
  rw [← Finset.sum_sdiff hsub (f := fun b => C.prob s * C.chance b * φ (C.welfare l' s b)),
    ← Finset.sum_sdiff hsub (f := fun b => C.prob s * C.chance b * φ (C.welfare l s b))]
  have ho : ∑ b ∈ W.upto T \ G, C.prob s * C.chance b * φ (C.welfare l' s b) =
      ∑ b ∈ W.upto T \ G, C.prob s * C.chance b * φ (C.welfare l s b) :=
    Finset.sum_congr rfl fun b hb => by rw [hout b (Finset.mem_sdiff.1 hb).2]
  rw [ho, mul_sub, Finset.mul_sum, Finset.mul_sum]
  have e : ∀ l'' : C.Law, ∑ b ∈ G, C.prob s * C.chance b * φ (C.welfare l'' s b) =
      ∑ b ∈ G, C.prob s * (C.chance b * φ (C.welfare l'' s b)) := fun l'' =>
    Finset.sum_congr rfl fun b _ => by ring
  rw [e, e]
  ring

/-- **Comparing two laws by a group.** If two laws treat every being outside the finite group `G` alike, every
chooser values the group's share of each state at least as much under `l'` as under `l`, and some chooser values it
strictly more in some state, then `l'` is superior to `l`. (The veil's value differs, state by state, only by what
the group gets; `state_compare`.) -/
theorem superior_of_groupState {G : Finset W.Being} {l l' : C.Law}
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hle : ∀ φ, Chooser φ → ∀ s, ∑ b ∈ G, C.chance b * φ (C.welfare l s b) ≤
      ∑ b ∈ G, C.chance b * φ (C.welfare l' s b))
    (hlt : ∃ φ, Chooser φ ∧ ∃ s, ∑ b ∈ G, C.chance b * φ (C.welfare l s b) <
      ∑ b ∈ G, C.chance b * φ (C.welfare l' s b)) :
    C.Superior l' l := by
  have hsub : ∀ T, G.sup W.gen ≤ T → G ⊆ W.upto T := fun T hT b hb =>
    W.mem_upto.2 ((Finset.le_sup (f := W.gen) hb).trans hT)
  have hstate : ∀ φ, Chooser φ → ∀ T, G ⊆ W.upto T → ∀ s,
      ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (C.welfare l s b) ≤
        ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (C.welfare l' s b) := by
    intro φ hφ T hT s
    have hd := state_compare hT (l := l) (l' := l') s φ (hout s)
    nlinarith [mul_le_mul_of_nonneg_left (hle φ hφ s) (C.prob_pos s).le]
  obtain ⟨ψ, hψ, s0, hs0⟩ := hlt
  refine ⟨Filter.eventually_atTop.2 ⟨G.sup W.gen, fun T hT φ hφ => ?_⟩,
    ψ, hψ, Filter.eventually_atTop.2 ⟨G.sup W.gen, fun T hT => ?_⟩⟩
  · unfold Contract.value
    exact Finset.sum_le_sum fun s _ => hstate φ hφ T (hsub T hT) s
  · unfold Contract.value
    refine Finset.sum_lt_sum (fun s _ => hstate ψ hψ T (hsub T hT) s) ⟨s0, C.mem_states s0, ?_⟩
    have hd := state_compare (hsub T hT) (l := l) (l' := l') s0 ψ (hout s0)
    nlinarith [mul_lt_mul_of_pos_left hs0 (C.prob_pos s0)]

/-- The veil weight of the beings of `G` of type `i` (two types, `false` and `true`). -/
noncomputable def wt (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (i : Bool) : ℝ :=
  ∑ b ∈ G.filter (fun b => ty b = i), C.chance b

/-- A group's chance-weighted sum of something that depends only on the type is the two type weights times it. -/
theorem sum_by_type (G : Finset W.Being) (ty : W.Being → Bool) (f : Bool → ℝ) :
    ∑ b ∈ G, C.chance b * f (ty b) = wt C G ty false * f false + wt C G ty true * f true := by
  rw [← Finset.sum_filter_add_sum_filter_not G (fun b => ty b = false)]
  have e : G.filter (fun b => ¬ ty b = false) = G.filter (fun b => ty b = true) := by
    ext b; simp
  rw [e]
  unfold wt
  congr 1
  · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2]
  · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2]

/-- Every long enough horizon covers a finite group (from `Lex.Property`). -/
theorem subset_upto {G : Finset W.Being} {T : ℕ} (hT : G.sup W.gen ≤ T) : G ⊆ W.upto T :=
  fun _ hb => W.mem_upto.2 ((Finset.le_sup (f := W.gen) hb).trans hT)

/-- A law's worth to a chooser, written state by state: the chance-weighted value of each state's welfares. -/
theorem value_eq_states (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * φ (C.welfare l s b) := by
  unfold Contract.value
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **Jensen for a group.** If the welfares `x` of the members of `G` add up to at most `|G| · m`, every chooser
values them, in sum, at most `|G|` times its value of `m`. -/
theorem sum_chooser_le {ι : Type*} {G : Finset ι} {φ : ℝ → ℝ} (hφ : Chooser φ) {x : ι → ℝ} {m : ℝ}
    (h : ∑ b ∈ G, x b ≤ G.card * m) : ∑ b ∈ G, φ (x b) ≤ G.card * φ m := by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · simp
  have hn : (0 : ℝ) < G.card := by exact_mod_cast hne.card_pos
  have hj := hφ.2.le_map_sum (t := G) (w := fun _ => (G.card : ℝ)⁻¹) (p := x)
    (fun _ _ => (inv_pos.2 hn).le) (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ hn.ne')
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hj
  have hmean : (G.card : ℝ)⁻¹ * ∑ b ∈ G, x b ≤ m := by
    rw [inv_mul_le_iff₀ hn]
    exact h
  have h2 := hj.trans (hφ.1 hmean)
  rwa [inv_mul_le_iff₀ hn] at h2

/-- **Equalizing helps every chooser, state by state.** Within a set of beings `U ⊇ G`: if `y` gives every member of
`G` (all of the same chance `w0`) the level `m`, at least the mean of `x` over `G`, and agrees with `x` outside `G`,
every chooser values `y` at least as much as `x`. -/
theorem state_le_of_equalize {G U : Finset W.Being} (hGU : G ⊆ U) {φ : ℝ → ℝ} (hφ : Chooser φ) {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) {x y : W.Being → ℝ} {m : ℝ} (heq : ∀ b ∈ G, y b = m)
    (hmean : ∑ b ∈ G, x b ≤ G.card * m) (hout : ∀ b, b ∉ G → x b = y b) :
    ∑ b ∈ U, C.chance b * φ (x b) ≤ ∑ b ∈ U, C.chance b * φ (y b) := by
  classical
  have e1 : ∑ b ∈ U \ G, C.chance b * φ (x b) + ∑ b ∈ G, C.chance b * φ (x b) =
      ∑ b ∈ U, C.chance b * φ (x b) := Finset.sum_sdiff hGU
  have e2 : ∑ b ∈ U \ G, C.chance b * φ (y b) + ∑ b ∈ G, C.chance b * φ (y b) =
      ∑ b ∈ U, C.chance b * φ (y b) := Finset.sum_sdiff hGU
  have h1 : ∑ b ∈ U \ G, C.chance b * φ (x b) = ∑ b ∈ U \ G, C.chance b * φ (y b) :=
    Finset.sum_congr rfl fun b hb => by rw [hout b (Finset.mem_sdiff.1 hb).2]
  have h2 : ∑ b ∈ G, C.chance b * φ (x b) = w0 * ∑ b ∈ G, φ (x b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [hch b hb]
  have h3 : ∑ b ∈ G, C.chance b * φ (y b) = w0 * (G.card * φ m) := by
    have : ∀ b ∈ G, C.chance b * φ (y b) = w0 * φ m := fun b hb => by rw [hch b hb, heq b hb]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    ring
  have key : w0 * ∑ b ∈ G, φ (x b) ≤ w0 * (G.card * φ m) := by
    rcases G.eq_empty_or_nonempty with hG | ⟨b0, hb0⟩
    · subst hG
      simp
    · exact mul_le_mul_of_nonneg_left (sum_chooser_le hφ hmean) (hch b0 hb0 ▸ (C.chance_pos b0).le)
  rw [← e1, ← e2, h1, h2, h3]
  linarith

/-- **Equalizing a group is weakly preferred by every chooser.** If the members of `G` have equal chances, `l'` gives
each of them, in each state `s`, the level `m s`, which is at least their mean welfare under `l`, and every other being
fares as under `l`, then every chooser weakly prefers `l'`. -/
theorem prefers_of_equalize {G : Finset W.Being} {l l' : C.Law} {m : C.State → ℝ} {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) (heq : ∀ s, ∀ b ∈ G, C.welfare l' s b = m s)
    (hmean : ∀ s, ∑ b ∈ G, C.welfare l s b ≤ G.card * m s)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) : C.Prefers l' l := by
  refine (Filter.eventually_ge_atTop (G.sup W.gen)).mono fun T hT φ hφ => ?_
  rw [value_eq_states, value_eq_states]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (state_le_of_equalize (subset_upto hT) hφ hch (heq s) (hmean s) (hout s)) (C.prob_pos s).le

/-- **Equalizing a group is superior** (every chooser weakly; the maximin-type chooser `min (·, m s₀)` strictly). As
`prefers_of_equalize`, and in some state `s₀` some member of `G` was below the common level `m s₀`. -/
theorem superior_of_equalize {G : Finset W.Being} {l l' : C.Law} {m : C.State → ℝ} {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) (heq : ∀ s, ∀ b ∈ G, C.welfare l' s b = m s)
    (hmean : ∀ s, ∑ b ∈ G, C.welfare l s b ≤ G.card * m s)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b)
    (hstrict : ∃ s₀, ∃ b₀ ∈ G, C.welfare l s₀ b₀ < m s₀) : C.Superior l' l := by
  obtain ⟨s₀, b₀, hb₀, hlt⟩ := hstrict
  refine ⟨prefers_of_equalize hch heq hmean hout, fun x => min x (m s₀), chooser_min _, ?_⟩
  refine (Filter.eventually_ge_atTop (G.sup W.gen)).mono fun T hT => ?_
  have hU := subset_upto hT
  rw [value_eq_states, value_eq_states]
  refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left
    (state_le_of_equalize hU (chooser_min _) hch (heq s) (hmean s) (hout s)) (C.prob_pos s).le)
    ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
  refine Finset.sum_lt_sum (fun b _ => ?_) ⟨b₀, hU hb₀, ?_⟩
  · by_cases hbG : b ∈ G
    · rw [heq s₀ b hbG]
      exact mul_le_mul_of_nonneg_left (by simp) (C.chance_pos b).le
    · rw [hout s₀ b hbG]
  · rw [heq s₀ b₀ hb₀]
    refine mul_lt_mul_of_pos_left ?_ (C.chance_pos b₀)
    simp only [min_self, min_eq_left hlt.le]
    exact hlt

/-! ## Pairs (from `Lex.Contracts`) -/

/-- Under `l` the two beings `x` and `y` are, in the state `s`, no better off by any chooser's lights than under
`l'`: either each is no better off, or one of them (the loser) ends no better off than either of the two is under
`l'` and the two together get no more (a transfer between them that gains nothing). -/
def PairNoBetter (C : Contract W) (l l' : C.Law) (x y : W.Being) (s : C.State) : Prop :=
  (C.welfare l s x ≤ C.welfare l' s x ∧ C.welfare l s y ≤ C.welfare l' s y) ∨
  ((C.welfare l s y ≤ C.welfare l' s x ∧ C.welfare l s y ≤ C.welfare l' s y ∨
    C.welfare l s x ≤ C.welfare l' s x ∧ C.welfare l s x ≤ C.welfare l' s y) ∧
    C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y)

/-- In a state where the pair is no better off under `l`, every chooser values the pair's two outcomes, added up,
no higher under `l`. -/
theorem PairNoBetter.phi {l l' : C.Law} {x y : W.Being} {s : C.State} (h : PairNoBetter C l l' x y s)
    {φ : ℝ → ℝ} (hφ : Chooser φ) :
    φ (C.welfare l s x) + φ (C.welfare l s y) ≤ φ (C.welfare l' s x) + φ (C.welfare l' s y) := by
  rcases h with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, h3⟩
  · linarith [hφ.1 h1, hφ.1 h2]
  · have := spread_le hφ (a := C.welfare l' s x) (b := C.welfare l' s y) (a' := C.welfare l s y)
      (b' := C.welfare l s x) h1 h2 (by linarith)
    linarith
  · exact spread_le hφ h1 h2 h3

/-- The pair's total is no higher under `l` in a state where it is no better off. -/
theorem PairNoBetter.total {l l' : C.Law} {x y : W.Being} {s : C.State} (h : PairNoBetter C l l' x y s) :
    C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y := by
  rcases h with ⟨h1, h2⟩ | ⟨-, h3⟩
  · linarith
  · exact h3

/-- Every long enough horizon covers both `x` and `y`. -/
theorem eventually_mem_pair (x y : W.Being) :
    ∀ᶠ T in atTop, x ∈ W.upto T ∧ y ∈ W.upto T :=
  (Filter.eventually_ge_atTop (max (W.gen x) (W.gen y))).mono fun _ hT =>
    ⟨W.mem_upto.2 (le_trans (le_max_left _ _) hT), W.mem_upto.2 (le_trans (le_max_right _ _) hT)⟩

/-- **A pair no better off, for every chooser.** Two beings of equal chance behind the veil: if in every state the
pair is no better off under `l` than under `l'` (`PairNoBetter`), and no other being is better off under `l`, every
chooser weakly prefers `l'`. -/
theorem prefers_of_pair {l l' : C.Law} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hpair : ∀ s, PairNoBetter C l l' x y s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b) : C.Prefers l' l := by
  classical
  refine (eventually_mem_pair x y).mono fun T ⟨hx, hy⟩ φ hφ => ?_
  unfold Contract.value
  refine Finset.sum_le_sum fun s _ => ?_
  exact sum_pair_le hx hy hxy (fun b => C.prob s * C.chance b) (fun b => φ (C.welfare l s b))
    (fun b => φ (C.welfare l' s b)) (fun b => (Contract.weight_pos s b).le) (by simp only [hch])
    ((hpair s).phi hφ) (fun b _ hbx hby => hφ.1 (hrest s b hbx hby))

/-- **The utilitarian chooser and a pair's total.** Two beings of equal chance: if in every state their total is no
higher under `l` than under `l'`, strictly in some state, and no other being is better off under `l`, then the
utilitarian chooser strictly prefers `l'` over every long enough horizon. -/
theorem value_id_lt_of_total {l l' : C.Law} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (htot : ∀ s, C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y)
    (hlt : ∃ s, C.welfare l s x + C.welfare l s y < C.welfare l' s x + C.welfare l' s y)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b) :
    ∀ᶠ T in atTop, C.value T id l < C.value T id l' := by
  classical
  obtain ⟨s₀, hs₀⟩ := hlt
  refine (eventually_mem_pair x y).mono fun T ⟨hx, hy⟩ => ?_
  unfold Contract.value
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · exact sum_pair_le hx hy hxy (fun b => C.prob s * C.chance b) (fun b => id (C.welfare l s b))
      (fun b => id (C.welfare l' s b)) (fun b => (Contract.weight_pos s b).le) (by simp only [hch])
      (htot s) (fun b _ hbx hby => hrest s b hbx hby)
  · exact sum_pair_lt hx hy hxy (fun b => C.prob s₀ * C.chance b) (fun b => id (C.welfare l s₀ b))
      (fun b => id (C.welfare l' s₀ b)) (fun b => (Contract.weight_pos s₀ b).le) (by simp only [hch])
      (Contract.weight_pos s₀ y) hs₀ (fun b _ hbx hby => hrest s₀ b hbx hby)

/-- **A pair no better off, and worse in total somewhere: superior (every chooser weakly, the utilitarian
strictly).** -/
theorem superior_of_pair {l l' : C.Law} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hpair : ∀ s, PairNoBetter C l l' x y s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hlt : ∃ s, C.welfare l s x + C.welfare l s y < C.welfare l' s x + C.welfare l' s y) :
    C.Superior l' l :=
  ⟨prefers_of_pair hxy hch hpair hrest, id, chooser_id,
    value_id_lt_of_total hxy hch (fun s => (hpair s).total) hlt hrest⟩

/-! ## Regressive moves: every chooser follows the utilitarian (from `Lex.Representation`) -/

/-- The move from `x'` (under the alternative law) to `x` (under the law challenged) is **sorted at `m`**: it is a
gain made at or above `m`, a loss suffered at or below `m`, or no change. -/
def Sorted (m x x' : ℝ) : Prop := (x' < x → m ≤ x') ∧ (x < x' → x' ≤ m)

/-- **The chord bound.** If `k` is a supergradient of a chooser at `m`, a move sorted at `m` changes the chooser's
value by at most `k` times the change in welfare: gains above `m` are worth at most `k` a unit to it, losses below
`m` at least `k` a unit. -/
theorem chord_bound {φ : ℝ → ℝ} (hφ : Chooser φ) {m k : ℝ} (hk : ∀ z, φ z ≤ φ m + k * (z - m)) {x y : ℝ}
    (h : Sorted m x y) : φ x - φ y ≤ k * (x - y) := by
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have hmy := h.1 hyx
    rcases eq_or_lt_of_le hmy with rfl | hmy'
    · linarith [hk x]
    · have h1 := hφ.2.slope_anti_adjacent (Set.mem_univ m) (Set.mem_univ x) hmy' hyx
      have h2 : (φ y - φ m) / (y - m) ≤ k := by
        rw [div_le_iff₀ (sub_pos.2 hmy')]; linarith [hk y]
      have h3 := h1.trans h2
      rw [div_le_iff₀ (sub_pos.2 hyx)] at h3
      linarith
  · simp
  · have hym := h.2 hxy
    rcases eq_or_lt_of_le hym with rfl | hym'
    · linarith [hk x]
    · have h1 := hφ.2.slope_anti_adjacent (Set.mem_univ x) (Set.mem_univ m) hxy hym'
      have h2 : k ≤ (φ m - φ y) / (m - y) := by
        rw [le_div_iff₀ (sub_pos.2 hym')]; linarith [hk y]
      have h3 := h2.trans h1
      rw [le_div_iff₀ (sub_pos.2 hxy)] at h3
      linarith

/-- The veil-weighted net gain of `l` over `l'` over the horizon `T`: what the utilitarian chooser counts. -/
noncomputable def netGain (C : Contract W) (l l' : C.Law) (T : ℕ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - C.welfare l' s b)

/-- **Regressive at `m`.** Moving from `l'` to `l` takes only from positions at or below `m` and gives only to
positions at or above `m` (every position's move is sorted at `m`). A majority that gains by imposing a loss on the
voiceless, who are no better off than it, makes such a move. -/
def Regressive (C : Contract W) (l l' : C.Law) (m : ℝ) : Prop :=
  ∀ s b, Sorted m (C.welfare l s b) (C.welfare l' s b)

/-- The utilitarian chooser's value difference is the net gain. -/
theorem value_id_sub (l l' : C.Law) (T : ℕ) : C.value T id l - C.value T id l' = netGain C l l' T := by
  unfold Contract.value netGain
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [id]; ring

/-- Under a regressive move, every chooser's value difference is at most a nonnegative multiple of the net gain. -/
theorem value_sub_le_of_regressive {l l' : C.Law} {m : ℝ} (hR : Regressive C l l' m) {φ : ℝ → ℝ}
    (hφ : Chooser φ) : ∃ k, 0 ≤ k ∧ ∀ T, C.value T φ l - C.value T φ l' ≤ k * netGain C l l' T := by
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ m
  refine ⟨k, hk0, fun T => ?_⟩
  unfold Contract.value netGain
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have h := chord_bound hφ hk (hR s b)
  have hw := (Contract.weight_pos s b).le
  calc C.prob s * C.chance b * φ (C.welfare l s b) - C.prob s * C.chance b * φ (C.welfare l' s b)
      = C.prob s * C.chance b * (φ (C.welfare l s b) - φ (C.welfare l' s b)) := by ring
    _ ≤ C.prob s * C.chance b * (k * (C.welfare l s b - C.welfare l' s b)) := mul_le_mul_of_nonneg_left h hw
    _ = k * (C.prob s * C.chance b * (C.welfare l s b - C.welfare l' s b)) := by ring

/-- **Every chooser follows the utilitarian on a regressive move.** If moving from `l'` to `l` is regressive and its
veil-weighted net gain is eventually not positive, every chooser weakly prefers `l'`. -/
theorem prefers_of_regressive {l l' : C.Law} {m : ℝ} (hR : Regressive C l l' m)
    (hnet : ∀ᶠ T in atTop, netGain C l l' T ≤ 0) : C.Prefers l' l := by
  refine hnet.mono fun T hT φ hφ => ?_
  obtain ⟨k, hk0, hk⟩ := value_sub_le_of_regressive hR hφ
  have h1 := hk T
  have h2 : k * netGain C l l' T ≤ 0 := by nlinarith
  linarith

/-- If every chooser weakly prefers `l'` to `l`, the net gain of `l` is eventually not positive (the utilitarian is
a chooser). -/
theorem netGain_nonpos_of_prefers {l l' : C.Law} (h : C.Prefers l' l) :
    ∀ᶠ T in atTop, netGain C l l' T ≤ 0 :=
  (h.apply id chooser_id).mono fun T hT => by rw [← value_id_sub]; linarith

/-- Under a regressive move at `m` the threshold chooser `min (·, m)` is indifferent to every gain (all are made at
or above `m`) and loses from every loss (all are suffered at or below `m`). -/
theorem value_min_lt_of_regressive {l l' : C.Law} {m : ℝ} (hR : Regressive C l l' m)
    {s₀ : C.State} {b₀ : W.Being} (h₀ : C.welfare l s₀ b₀ < C.welfare l' s₀ b₀) :
    ∀ᶠ T in atTop, C.value T (fun x => min x m) l < C.value T (fun x => min x m) l' := by
  refine (eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
  have key : ∀ s b, min (C.welfare l s b) m ≤ min (C.welfare l' s b) m := by
    intro s b
    rcases lt_trichotomy (C.welfare l' s b) (C.welfare l s b) with h | h | h
    · have := (hR s b).1 h
      rw [min_eq_right this, min_eq_right (this.trans h.le)]
    · rw [h]
    · exact min_le_min_right m h.le
  unfold Contract.value
  refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (key s b) (Contract.weight_pos s b).le) ⟨s₀, C.mem_states s₀, ?_⟩
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (key s₀ b) (Contract.weight_pos s₀ b).le)
    ⟨b₀, W.mem_upto.2 hT, ?_⟩
  refine mul_lt_mul_of_pos_left ?_ (Contract.weight_pos s₀ b₀)
  have hle := (hR s₀ b₀).2 h₀
  show min (C.welfare l s₀ b₀) m < min (C.welfare l' s₀ b₀) m
  rw [min_eq_left (h₀.le.trans hle), min_eq_left hle]
  exact h₀

/-- **The exact condition, for every chooser (general axiom system).** Let moving from `l'` to `l` be regressive at
some level `m` (the gainers sit at or above `m`, the losers at or below it), and let some position lose. Then `l'`
is superior to `l` exactly when the veil-weighted loss is eventually at least the veil-weighted gain (the net gain of
`l` is eventually not positive). The direction "superior ⇒ condition" is the utilitarian's; "condition ⇒ superior"
holds for every chooser, with `min (·, m)` strict. Equality is enough: a regressive move that only redistributes is
rejected. -/
theorem superior_iff_of_regressive {l l' : C.Law} {m : ℝ} (hR : Regressive C l l' m)
    (hloss : ∃ s b, C.welfare l s b < C.welfare l' s b) :
    C.Superior l' l ↔ ∀ᶠ T in atTop, netGain C l l' T ≤ 0 := by
  constructor
  · exact fun h => netGain_nonpos_of_prefers h.1
  · intro h
    obtain ⟨s₀, b₀, h₀⟩ := hloss
    exact ⟨prefers_of_regressive hR h, fun x => min x m, chooser_min m, value_min_lt_of_regressive hR h₀⟩

/-- **(a) The veil rejects a regressive law whose gains do not outweigh its losses (every chooser).** Whoever voted
for `l`, if a feasible `l'` makes the move from `l'` to `l` regressive, someone loses, and the veil-weighted loss is
eventually at least the gain, `l` is not justified. -/
theorem not_justified_of_regressive {l l' : C.Law} (hl' : l' ∈ C.feasible) {m : ℝ} (hR : Regressive C l l' m)
    (hloss : ∃ s b, C.welfare l s b < C.welfare l' s b) (hnet : ∀ᶠ T in atTop, netGain C l l' T ≤ 0) :
    ¬ C.Justified l :=
  fun h => h.2 l' hl' ((superior_iff_of_regressive hR hloss).2 hnet)

/-! ## Profiles and the freedom weighing (from `Lex.IP`, `Lex.Freedom`, `Lex.Speech`) -/

/-- A welfare profile at least as high everywhere, and higher somewhere, is superior (profiles, as `SuperiorP`). -/
theorem superiorP_of_le {w w' : C.State → W.Being → ℝ} (hle : ∀ s b, w' s b ≤ w s b)
    (hlt : ∃ s b, w' s b < w s b) : C.SuperiorP w w' := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · unfold Contract.valueP
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (hle s b)) (Contract.weight_pos s b).le
  · obtain ⟨s, b, hb⟩ := hlt
    refine Filter.eventually_atTop.2 ⟨W.gen b, fun T hT => ?_⟩
    unfold Contract.valueP
    refine Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (hle s' c) (Contract.weight_pos s' c).le) ⟨s, C.mem_states s, ?_⟩
    exact Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (hle s c) (Contract.weight_pos s c).le)
      ⟨b, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hb (Contract.weight_pos s b)⟩

/-- **Protection of others counts in full.** The floor touches only the holder of the liberty: every other being
is judged by what the freeing law gives it. -/
theorem judged_other {compt : C.State → W.Being → Prop} {l l' : C.Law} {b c : W.Being} {s : C.State} (hc : c ≠ b) :
    judged C compt l l' b s c = C.welfare l' s c := by
  unfold judged
  split_ifs with h
  · exact absurd h.1 hc
  · rfl

/-- **A bad holder's harm decides (every chooser).** If every being other than `t` can expect at least as much under
`l'` as under `l` by every chooser's lights, and `t` is never worse off under `l'` and strictly better off in every
state in which the actor `k` is bad, then `l'` is superior to `l`. The strictness comes from G2: `k` is bad in some
state. -/
theorem superior_of_bad_harm {l l' : C.Law} {k t : W.Being} (hk : W.actor k)
    (ht : ∀ s, C.welfare l s t ≤ C.welfare l' s t) (hbad : ∀ s, C.bad s k → C.welfare l s t < C.welfare l' s t)
    (hothers : ∀ φ, Chooser φ → ∀ c, c ≠ t → C.expect φ l c ≤ C.expect φ l' c) : C.Superior l' l := by
  refine Contract.superior_of_expect (fun φ hφ c => ?_) ⟨t, ?_⟩
  · by_cases hc : c = t
    · subst hc
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (ht s)) (C.prob_pos s).le
    · exact hothers φ hφ c hc
  · obtain ⟨s₀, hs₀⟩ := (C.bad_possible k hk).1
    exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (ht s) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left (hbad s₀ hs₀) (C.prob_pos s₀)⟩

/-- What lifting a curtailment is worth to its holder `b`, as the cascade's weighing counts it: its expected welfare
under the lift, floored at its welfare under the curtailment wherever it can judge its own good (`judged`). -/
noncomputable def holderValue (C : Contract W) (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) :
    ℝ :=
  ∑ s ∈ C.states, C.prob s * (C.judged compt l l' b s b - C.welfare l s b)

open Classical in
/-- **The expected protection of others** over the horizon `T`: what the beings other than `b` who are better off
under the curtailment `l` gain from it, weighted by their chances behind the veil. -/
noncomputable def protection (C : Contract W) (l l' : C.Law) (b : W.Being) (T : ℕ) : ℝ :=
  ∑ c ∈ (W.upto T).erase b, C.chance c * max (C.expWelfare l c - C.expWelfare l' c) 0

open Classical in
/-- **The liberty's expected value to everyone else** over the horizon `T`: what the beings other than `b` who are
better off under the lift `l'` gain from it (for speech: the listeners, by Blackwell's theorem), weighted by their
chances. -/
noncomputable def othersValue (C : Contract W) (l l' : C.Law) (b : W.Being) (T : ℕ) : ℝ :=
  ∑ c ∈ (W.upto T).erase b, C.chance c * max (C.expWelfare l' c - C.expWelfare l c) 0

/-- A utilitarian chooser's value of a welfare profile is the chance-weighted sum of the expected welfare it gives. -/
theorem valueP_id_eq (T : ℕ) (w : C.State → W.Being → ℝ) :
    C.valueP T id w = ∑ c ∈ W.upto T, C.chance c * ∑ s ∈ C.states, C.prob s * w s c := by
  unfold Contract.valueP
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by simp only [id]; ring

open Classical in
/-- **The weighing, as an identity (utilitarian).** Over any horizon that covers the holder `b`, what the lift `l'`
of a curtailment gains over `l`, as the cascade's freedom step counts it, is the liberty's expected value to its holder
plus its expected value to everyone else, less the expected protection of others. -/
theorem weighing_identity (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) {T : ℕ}
    (hT : W.gen b ≤ T) :
    C.valueP T id (C.judged compt l l' b) - C.value T id l =
      C.chance b * holderValue C compt l l' b + othersValue C l l' b T - protection C l l' b T := by
  have hv : C.value T id l = C.valueP T id (C.welfare l) := rfl
  rw [hv, valueP_id_eq, valueP_id_eq, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (W.mem_upto.2 hT)]
  have hb : C.chance b * ∑ s ∈ C.states, C.prob s * C.judged compt l l' b s b -
      C.chance b * ∑ s ∈ C.states, C.prob s * C.welfare l s b = C.chance b * holderValue C compt l l' b := by
    unfold holderValue
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring
  have hrest : ∑ c ∈ (W.upto T).erase b, (C.chance c * ∑ s ∈ C.states, C.prob s * C.judged compt l l' b s c -
      C.chance c * ∑ s ∈ C.states, C.prob s * C.welfare l s c) = othersValue C l l' b T - protection C l l' b T := by
    unfold othersValue protection
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcb : c ≠ b := Finset.ne_of_mem_erase hc
    have e : ∑ s ∈ C.states, C.prob s * C.judged compt l l' b s c = C.expWelfare l' c :=
      Finset.sum_congr rfl fun s _ => by rw [judged_other hcb]
    rw [e, ← mul_sub, ← mul_sub, max_sub_max]
    rfl
  rw [hb, hrest]
  ring

/-- **The cascade's freedom step, exactly (utilitarian, as the step is).** A law passes the ex ante weighing
(`WeighedFreedom`) if and only if, for every curtailment it makes whose lift is feasible, over every long enough
horizon, the expected protection of others is at least the liberty's expected value to its holder plus its expected
value to everyone else. -/
theorem weighedFreedom_iff (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (l : C.Law) :
    C.WeighedFreedom compt lift l ↔ ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible →
      ∀ᶠ T in Filter.atTop, C.chance b * holderValue C compt l (lift l b x) b +
        othersValue C l (lift l b x) b T ≤ protection C l (lift l b x) b T := by
  refine forall_congr' fun b => forall_congr' fun x => forall_congr' fun _ => forall_congr' fun _ => ?_
  constructor
  · intro h
    filter_upwards [h, Filter.eventually_ge_atTop (W.gen b)] with T hT hTb
    have := weighing_identity compt l (lift l b x) b hTb
    linarith
  · intro h
    filter_upwards [h, Filter.eventually_ge_atTop (W.gen b)] with T hT hTb
    have := weighing_identity compt l (lift l b x) b hTb
    linarith

/-! ## Transfers (from `Lex.MarketFailures`, `Lex.Contracts`, `Lex.IP`, `Lex.Property`) -/

/-- The total welfare of the beings in `G` under the law `l` in the state `s`. -/
noncomputable def total (C : Contract W) (G : Finset W.Being) (l : C.Law) (s : C.State) : ℝ :=
  ∑ b ∈ G, C.welfare l s b

open Classical in
/-- `l''` shares out what `l'` adds to `l`: in every state each being in `G` gets its welfare under `l` plus an
equal share of the gain in `G`'s total, and each being outside `G` gets its welfare under `l'`. -/
def Compensates (C : Contract W) (G : Finset W.Being) (l'' l' l : C.Law) : Prop :=
  ∀ s b, C.welfare l'' s b =
    if b ∈ G then C.welfare l s b + (total C G l' s - total C G l s) / G.card else C.welfare l' s b

/-- **Premise TU (transferable welfare within `G`).** Lump-sum transfers can share out a gain: whenever a feasible
law `l'` gives the group `G` at least the total that a feasible law `l` gives it, in every state, some feasible law
gives each member its welfare under `l` plus an equal share of the gain, and each non-member its welfare under `l'`.
This holds when welfare within `G` is quasi-linear in a resource the law can move between members (the textbook
partial-equilibrium setting). It is the welfare-level counterpart of premise M4 (`Rich`) of `Lex.Markets` together
with quasi-linear utility in a transferable good: lump-sum transfers of that good are among the laws. -/
def TU (C : Contract W) (G : Finset W.Being) : Prop :=
  ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, (∀ s, total C G l s ≤ total C G l' s) →
    ∃ l'' ∈ C.feasible, Compensates C G l'' l' l

/-- Sharing out a gain is a Pareto improvement: if `l'` gives `G` at least `l`'s total in every state and more in
some state, and no non-member is worse off under `l'`, then the law that shares out the gain is better for some
being and worse for none. -/
theorem paretoBetter_of_compensates {G : Finset W.Being} {l l' l'' : C.Law}
    (hc : Compensates C G l'' l' l) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) :
    C.ParetoBetter l'' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · rw [hc s b]
    split_ifs with hb
    · have : 0 ≤ (total C G l' s - total C G l s) / G.card :=
        div_nonneg (sub_nonneg.2 (hge s)) (Nat.cast_nonneg _)
      linarith
    · exact hout s b hb
  · obtain ⟨s, hs⟩ := hgt
    have hG : G.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp [total] at hs
    obtain ⟨b, hb⟩ := hG
    refine ⟨s, b, ?_⟩
    rw [hc s b]
    simp only [hb, ↓reduceIte]
    have hcard : (0 : ℝ) < G.card := by exact_mod_cast Finset.card_pos.2 ⟨b, hb⟩
    have : 0 < (total C G l' s - total C G l s) / G.card := div_pos (sub_pos.2 hs) hcard
    linarith

/-- **Premise (transfers): gains can be shared out.** Whenever a feasible law gives the group `G` a larger total in
every state than another feasible law, and leaves no one outside `G` worse off, some feasible law is better than the
second for some being and worse for none (the gain, shared out by lump-sum transfers). It holds where welfare is
transferable within `G` (cf. `Lex.MarketFailures.TU`). -/
def Shareable (C : Contract W) (G : Finset W.Being) : Prop :=
  ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) →
    (∀ s, ∑ b ∈ G, C.welfare l s b < ∑ b ∈ G, C.welfare l' s b) → ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l

/-- **Premise: the parties can share a gain** (transferable welfare for the pair; `Lex.MarketFailures.TU`
restated for two beings). Some feasible law `lC` gives each of `bu` and `se` its welfare under `lX` plus half of
what `lE` adds to their total, and every other being its welfare under `lE`: the price, and insurance against the
cost, can move welfare between the two state by state. -/
def Compensable (C : Contract W) (bu se : W.Being) (lX lE lC : C.Law) : Prop :=
  lC ∈ C.feasible ∧ ∀ s,
    C.welfare lC s bu = C.welfare lX s bu + (C.welfare lE s bu + C.welfare lE s se -
      (C.welfare lX s bu + C.welfare lX s se)) / 2 ∧
    C.welfare lC s se = C.welfare lX s se + (C.welfare lE s bu + C.welfare lE s se -
      (C.welfare lX s bu + C.welfare lX s se)) / 2 ∧
    ∀ b, b ≠ bu → b ≠ se → C.welfare lC s b = C.welfare lE s b

open Classical in
/-- `l''` is the law `l'` with the lump-sum transfers `τ` among the beings of `G`: each member's welfare moves by its
transfer, and every other being's welfare is as under `l'`. -/
def WithTransfers (C : Contract W) (G : Finset W.Being) (l'' l' : C.Law) (τ : C.State → W.Being → ℝ) : Prop :=
  ∀ s b, C.welfare l'' s b = C.welfare l' s b + if b ∈ G then τ s b else 0

/-- **Premise R: the redistribution of starting endowments** (markets after a redistribution of
starting endowments, read as the correction of a market failure). For the law `l'`, every budget-balanced scheme of
lump-sum transfers among the beings of `G` (summing to zero in every state) gives a feasible law: `l'` with those
transfers. -/
def Redistributable (C : Contract W) (G : Finset W.Being) (l' : C.Law) : Prop :=
  ∀ τ : C.State → W.Being → ℝ, (∀ s, ∑ b ∈ G, τ s b = 0) → ∃ l'' ∈ C.feasible, WithTransfers C G l'' l' τ

/-- **The veil rejects a law whose group total a redistributable law beats (every chooser).** Under premise R for
`l'`: if `l'` gives the group `G` at least `l`'s total in every state and more in some state, and leaves every other
being no worse off, then `l'` with the gain shared out equally is better for some being and worse for none, so `l` is
not justified. -/
theorem not_justified_of_redistribution {G : Finset W.Being} {l l' : C.Law} (hR : Redistributable C G l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) :
    ¬ C.Justified l := by
  classical
  obtain ⟨s₀, hs₀⟩ := hgt
  have hG : G.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp [total] at hs₀
  have hn : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  have hτ : ∀ s, ∑ b ∈ G, (C.welfare l s b - C.welfare l' s b +
      (total C G l' s - total C G l s) / G.card) = 0 := by
    intro s
    have e1 : ∑ b ∈ G, (C.welfare l s b - C.welfare l' s b + (total C G l' s - total C G l s) / G.card) =
        total C G l s - total C G l' s + G.card * ((total C G l' s - total C G l s) / G.card) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rfl
    have e2 : (G.card : ℝ) * ((total C G l' s - total C G l s) / G.card) = total C G l' s - total C G l s := by
      field_simp
    rw [e1, e2]
    ring
  obtain ⟨l'', hl'', hw⟩ := hR _ hτ
  intro h
  refine h.efficient ⟨l'', hl'', fun s b => ?_, s₀, ?_⟩
  · rw [hw s b]
    by_cases hb : b ∈ G
    · rw [ite_eq_left hb]
      have : 0 ≤ (total C G l' s - total C G l s) / G.card := div_nonneg (sub_nonneg.2 (hge s)) hn.le
      linarith
    · rw [ite_eq_right hb, add_zero]
      exact hout s b hb
  · obtain ⟨b, hb⟩ := hG
    refine ⟨b, ?_⟩
    rw [hw s₀ b, ite_eq_left hb]
    have : 0 < (total C G l' s₀ - total C G l s₀) / G.card := div_pos (sub_pos.2 hs₀) hn
    linarith

/-- **The same, with the totals as a common part plus a surplus (every chooser).** Under premise R for `l'`: if `G`'s
total is `κ s + x` under `l` and `κ s + y` under `l'` with `x < y`, and every other being is no worse off under `l'`,
then `l` is not justified. -/
theorem not_justified_of_surplus [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ}
    {x y : ℝ} (hR : Redistributable C G l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ s + x) (hl' : ∀ s, total C G l' s = κ s + y) (hxy : x < y) :
    ¬ C.Justified l := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact not_justified_of_redistribution hR hout (fun s => by rw [hl, hl']; linarith)
    ⟨s₀, by rw [hl, hl']; linarith⟩

/-! ## Control (from `Lex.Corporations`) -/

section CtrlPower

variable {K : Type*} [DecidableEq K]

/-- **The power of domain `d` that the controller `c` holds** through all the holders (beings and entities) of `H` it
controls (`ctrl`). -/
noncomputable def ctrlPower (C : Contract W) (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity))
    (l : C.Law) (s : C.State) (d : Domain) (c : K) : ℝ :=
  ∑ h ∈ H with ctrl h = c, C.power l s d h

/-- A holder's own power is part of its controller's. -/
theorem power_le_ctrlPower {ctrl : W.Being ⊕ W.Entity → K} {H : Finset (W.Being ⊕ W.Entity)}
    {h : W.Being ⊕ W.Entity} (hh : h ∈ H) (l : C.Law) (s : C.State) (d : Domain) :
    C.power l s d h ≤ ctrlPower C ctrl H l s d (ctrl h) :=
  Finset.single_le_sum (f := fun h' => C.power l s d h') (fun h' _ => C.power_nonneg l s d h')
    (Finset.mem_filter.2 ⟨hh, rfl⟩)

/-- **(d) A cap on what each controller holds caps every holder.** -/
theorem cap_of_ctrlCap {ctrl : W.Being ⊕ W.Entity → K} {H : Finset (W.Being ⊕ W.Entity)} {l : C.Law}
    {s : C.State} {d : Domain} {κ : ℝ} (hcap : ∀ c, ctrlPower C ctrl H l s d c ≤ κ) :
    ∀ h ∈ H, C.power l s d h ≤ κ :=
  fun h hh => (power_le_ctrlPower hh l s d).trans (hcap (ctrl h))

end CtrlPower

/-- **The ex ante weighing, strict form: "in doubt, freedom"** (the cascade's freedom step, step 2). Every
curtailment stands only if the expected protection of others strictly exceeds the expected value of the freedom to
its holder: lifting it (the liberty `x` freed for `b`, all else kept, `b`'s own welfare floored where `b` can judge its
own good) strictly lowers the veil-weighted expected welfare over long horizons. A tie goes to freedom. (Not
`FreestJustified`, the freest justified law, which as a filter would drop restrictions whose protection strictly
exceeds the gain: the reading the cascade rejected.) -/
def WeighedFreedomStrict (C : Contract W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) : Prop :=
  ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible →
    ∀ᶠ T in Filter.atTop, valueP C T id (judged C compt l (lift l b x) b) < C.value T id l

/-- The strict weighing implies the weak one. -/
theorem WeighedFreedomStrict.weighed {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} (h : WeighedFreedomStrict C compt lift l) :
    WeighedFreedom C compt lift l :=
  fun b x hx hf => (h b x hx hf).mono fun _ hT => hT.le

/-- A law that curtails nothing passes the strict weighing. -/
theorem weighedFreedomStrict_of_free {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} (h : ∀ b x, C.free l b x) :
    WeighedFreedomStrict C compt lift l :=
  fun b x hx => absurd (h b x) hx

/-- **The cascade's freedom step, exactly, strict form.** A law passes the strict weighing if and only if, for every
curtailment it makes whose lift is feasible, over every long enough horizon, the expected protection of others strictly
exceeds the liberty's expected value to its holder plus its expected value to everyone else (utilitarian, as the step
is). -/
theorem weighedFreedomStrict_iff (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (l : C.Law) :
    WeighedFreedomStrict C compt lift l ↔ ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible →
      ∀ᶠ T in Filter.atTop, C.chance b * holderValue C compt l (lift l b x) b +
        othersValue C l (lift l b x) b T < protection C l (lift l b x) b T := by
  refine forall_congr' fun b => forall_congr' fun x => forall_congr' fun _ => forall_congr' fun _ => ?_
  constructor
  · intro h
    filter_upwards [h, Filter.eventually_ge_atTop (W.gen b)] with T hT hTb
    have := weighing_identity compt l (lift l b x) b hTb
    linarith
  · intro h
    filter_upwards [h, Filter.eventually_ge_atTop (W.gen b)] with T hT hTb
    have := weighing_identity compt l (lift l b x) b hTb
    linarith

/-! ## The one transfers premise

The four transfer premises of the modules (`TU`, `Compensable`, `Shareable`, `Redistributable`, now all above) are
consequences of one premise, `Transfers`: every feasible law can be combined with every budget-balanced scheme of
lump-sum transfers within the group. -/

/-- **Premise: transfers** (the one transfers premise). Within the finite group `G`, every feasible law
combined with any budget-balanced scheme of lump-sum transfers among the members of `G` (transfers summing to zero in
every state) is a feasible law: each member's welfare moves by its transfer, everyone else's is unchanged. It is
`Redistributable` for every feasible law, and gives `TU` (`Transfers.tu`), `Shareable` (`Transfers.shareable`) and
`Compensable` (`Transfers.compensable`). -/
def Transfers (C : Contract W) (G : Finset W.Being) : Prop :=
  ∀ l' ∈ C.feasible, Redistributable C G l'

/-- The transfers premise gives `Lex.Property`'s premise R for every feasible law. -/
theorem Transfers.redistributable {G : Finset W.Being} (h : Transfers C G) {l' : C.Law} (hl' : l' ∈ C.feasible) :
    Redistributable C G l' :=
  h l' hl'

/-- **The transfers premise gives `TU`** (`Lex.MarketFailures`' premise): a gain of the group's total can be shared
out equally, each member keeping its welfare under the first law. -/
theorem Transfers.tu {G : Finset W.Being} (h : Transfers C G) : TU C G := by
  classical
  intro l _ l' hl' _
  rcases G.eq_empty_or_nonempty with hG | hG
  · exact ⟨l', hl', fun s b => by simp [hG]⟩
  have hn : (G.card : ℝ) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
  obtain ⟨l'', hl'', hw⟩ := h l' hl'
    (fun s b => C.welfare l s b + (total C G l' s - total C G l s) / G.card - C.welfare l' s b) (by
      intro s
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ hn]
      simp only [total]
      ring)
  refine ⟨l'', hl'', fun s b => ?_⟩
  rw [hw s b]
  split_ifs <;> ring

/-- **The transfers premise gives `Shareable`** (`Lex.IP`'s premise), where there is a state. -/
theorem Transfers.shareable {G : Finset W.Being} (h : Transfers C G) [Nonempty C.State] : Shareable C G := by
  intro l hl l' hl' hout hlt
  obtain ⟨l'', hl'', hc⟩ := h.tu l hl l' hl' fun s => (hlt s).le
  obtain ⟨s⟩ := (inferInstance : Nonempty C.State)
  exact ⟨l'', hl'', paretoBetter_of_compensates hc hout (fun s => (hlt s).le) ⟨s, hlt s⟩⟩

open Classical in
/-- **The transfers premise gives `Compensable`** (`Lex.Contracts`' premise) for any pair of distinct beings: the pair's
gain under `lE` over `lX` can be split in half, every other being keeping its welfare under `lE`. -/
theorem Transfers.compensable {bu se : W.Being} (h : Transfers C {bu, se}) (hne : bu ≠ se) {lX lE : C.Law}
    (hlE : lE ∈ C.feasible) : ∃ lC, Compensable C bu se lX lE lC := by
  set g : C.State → ℝ := fun s => (C.welfare lE s bu + C.welfare lE s se -
    (C.welfare lX s bu + C.welfare lX s se)) / 2 with hg
  obtain ⟨lC, hlC, hw⟩ := h lE hlE
    (fun s b => if b = bu then C.welfare lX s bu + g s - C.welfare lE s bu
      else C.welfare lX s se + g s - C.welfare lE s se) (by
      intro s
      rw [Finset.sum_pair hne]
      simp only [Ne.symm hne, ite_true, ite_false, hg]
      ring)
  have hbu : bu ∈ ({bu, se} : Finset W.Being) := by simp
  have hse : se ∈ ({bu, se} : Finset W.Being) := by simp
  refine ⟨lC, hlC, fun s => ⟨?_, ?_, fun b hb hb' => ?_⟩⟩
  · rw [hw s bu]; simp only [hbu, ite_true, hg]; ring
  · rw [hw s se]; simp only [hse, Ne.symm hne, ite_true, ite_false, hg]; ring
  · have hb'' : b ∉ ({bu, se} : Finset W.Being) := by simp [hb, hb']
    rw [hw s b]; simp only [hb'', ite_false]; ring

/-! ## Control: holders under common control count as one -/

open Classical in
/-- Under `l'` power in domain `d` is less concentrated than under `l`, **counted by controller** over the holders
`H`: no controller has more (summed over every holder it controls), in any state, and some controller has less in some
state. -/
def LessConcentratedC (C : Contract W) (K : Control C) (H : Finset (W.Being ⊕ W.Entity)) (d : Domain)
    (l' l : C.Law) : Prop :=
  (∀ s c, ctrlPower C K.owner H l' s d c ≤ ctrlPower C K.owner H l s d c) ∧
    ∃ s c, ctrlPower C K.owner H l' s d c < ctrlPower C K.owner H l s d c

open Classical in
/-- **A cap on each controller's aggregate**: no controller holds, through all the holders of
`H` it controls, more than `κ d` of domain `d`'s power, in any state. Per-holder caps are evaded by splitting
(`Lex.Corporations.split_evades`); these are not. -/
def DeconcentratedC (C : Contract W) (K : Control C) (H : Finset (W.Being ⊕ W.Entity)) (κ : Domain → ℝ)
    (l : C.Law) : Prop :=
  ∀ s d c, ctrlPower C K.owner H l s d c ≤ κ d

open Classical in
/-- A cap on every controller's aggregate caps every holder: `DeconcentratedC` gives the core's `Deconcentrated` on
the holders of `H`. -/
theorem DeconcentratedC.deconcentrated {K : Control C} {H : Finset (W.Being ⊕ W.Entity)} {κ : Domain → ℝ}
    {l : C.Law} (h : DeconcentratedC C K H κ l) : ∀ s d, ∀ x ∈ H, C.power l s d x ≤ κ d :=
  fun s d => cap_of_ctrlCap fun c => h s d c

/-- **P3 with common control** (holders under common control count as one). Every
office can be stopped by an office whose holder is under different control (not a copy of the same lineage, not under
the same controller); every coercive act needs the concurrence of two offices whose holders are under different
control; no domain's power is too concentrated, counted by holder and counted by controller. Copies of one lineage, or
beings under one controller, are bad together (`Lex.Corporations.LineageControl`), so a check between them prevents no
more than a check by one holder (`Lex.Checks.Remedy.same_holder_not_superior`). -/
def CheckedC (C : Contract W) (holder : C.Office → W.Being) (K : Control C) (l : C.Law) : Prop :=
  (∀ o, ∃ o', ¬ K.Same (holder o') (holder o) ∧ C.checks l o' o) ∧
  (∀ a, C.coercive a → ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) ∧
  (∀ d, ¬ ∃ l' ∈ C.feasible, C.LessConcentrated d l' l ∧ C.Superior l' l) ∧
  (∀ d (H : Finset (W.Being ⊕ W.Entity)), ¬ ∃ l' ∈ C.feasible, LessConcentratedC C K H d l' l ∧ C.Superior l' l)

/-- P3 with common control implies P3 with different holders (version 2's `CheckedH`). -/
theorem CheckedC.checkedH {holder : C.Office → W.Being} {K : Control C} {l : C.Law} (h : CheckedC C holder K l) :
    CheckedH C holder l :=
  ⟨fun o => (h.1 o).imp fun _ ho => ⟨K.ne_of_not_same ho.1, ho.2⟩,
    fun a ha => (h.2.1 a ha).imp fun _ ⟨o', ho⟩ => ⟨o', K.ne_of_not_same ho.1, ho.2⟩, h.2.2.1⟩

/-- **The deconcentration clauses of P3 with common control are derived from the veil**: a justified law has no
domain in which power is too concentrated, by holder or by controller. -/
theorem Justified.not_too_concentratedC {K : Control C} {l : C.Law} (h : C.Justified l) :
    (∀ d, ¬ ∃ l' ∈ C.feasible, C.LessConcentrated d l' l ∧ C.Superior l' l) ∧
    (∀ d (H : Finset (W.Being ⊕ W.Entity)), ¬ ∃ l' ∈ C.feasible, LessConcentratedC C K H d l' l ∧ C.Superior l' l) :=
  ⟨h.not_too_concentrated, fun _ _ ⟨l', hl', _, hs⟩ => h.2 l' hl' hs⟩

/-- Where every office has its own holder and no two holders are under common control, P3 with different holders is
P3 with common control. -/
theorem CheckedH.checkedC {holder : C.Office → W.Being} {K : Control C} {l : C.Law} (h : CheckedH C holder l)
    (hK : ∀ o o', holder o ≠ holder o' → ¬ K.Same (holder o) (holder o')) (hj : C.Justified l) :
    CheckedC C holder K l :=
  ⟨fun o => (h.1 o).imp fun _ ho => ⟨hK _ _ ho.1, ho.2⟩,
    fun a ha => (h.2.1 a ha).imp fun _ ⟨o', ho⟩ => ⟨o', hK _ _ ho.1, ho.2⟩, h.2.2,
    (Justified.not_too_concentratedC (K := K) hj).2⟩

/-! ## The priority rules above the veil: no hard paternalism; no enforced irreversible surrender -/

/-- **The rule on surrendered liberty, with "irreversible"** (only an irreversible
surrender of liberty, or an irreversible binding of one's future self, goes unenforced). `bySurrender l b x`: under
`l`, `b` lacks the liberty `x` because `l` enforces `b`'s own agreement to give it up. `irreversible l b x`: that
surrender cannot be undone (no exit, at any price; compelled performance). No liberty is curtailed by enforcing an
irreversible surrender. A reversible commitment (exit with expectation damages) may be enforced. Non-enforcement is
not coercion. -/
def NoSurrenderEnforced (C : Contract W) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (l : C.Law) : Prop :=
  ∀ b x, ¬ C.free l b x → bySurrender l b x → ¬ irreversible l b x

/-- The rule without "irreversible" (no enforced surrender at all, `Lex.Freedom`'s first form) implies the rule. -/
theorem noSurrenderEnforced_of_none {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law}
    (h : ∀ b x, ¬ C.free l b x → ¬ bySurrender l b x) : NoSurrenderEnforced C bySurrender irreversible l :=
  fun b x hx hb => absurd hb (h b x hx)

/-- A law that curtails nothing meets the rule. -/
theorem noSurrenderEnforced_of_free {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law}
    (h : ∀ b x, C.free l b x) : NoSurrenderEnforced C bySurrender irreversible l :=
  fun b x hx => absurd (h b x) hx

/-- **The paternalism rules**, the rules that rank above the veil: no hard paternalism over
beings with capacity (`ExAnteFreedomStrict`), and no enforced irreversible surrender of liberty
(`NoSurrenderEnforced`). -/
def PaternalismRules (C : Contract W) (L : Liberties C)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) : Set C.Law :=
  {l | C.ExAnteFreedomStrict L.competent L.lift l ∧ NoSurrenderEnforced C bySurrender irreversible l}

/-- A law that curtails nothing meets the paternalism rules. -/
theorem mem_paternalismRules_of_free (L : Liberties C)
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law} (h : ∀ b x, C.free l b x) :
    l ∈ PaternalismRules C L bySurrender irreversible :=
  ⟨fun b x hx => absurd (h b x) hx, noSurrenderEnforced_of_free h⟩

end Contract

/-! ## Adopted premises -/

/-- **G3. Bad actors are a minority**: every actor's chance of being bad
is below one half of the total weight of the states. A world premise, as a structure (not a `Contract` field). It
needs at least three actors (`BadMinority.not_two`): under G1, with only two actors exactly one is bad in each state,
so one of them is bad with chance at least one half. Courts' panels and benches and Majority's jury results need it
(`Lex.Courts`, `Lex.Majority.jury_*`). -/
structure BadMinority {W : World} (C : Contract W) : Prop where
  lt_half : ∀ b, W.actor b → 2 * C.pBad b < ∑ s ∈ C.states, C.prob s

namespace BadMinority

variable {W : World} {C : Contract W}

/-- Under G3 an actor's chance of being bad, as a share of the total weight of the states, is below one half. -/
theorem share_lt_half (h : BadMinority C) {b : W.Being} (hb : W.actor b) :
    C.pBad b / ∑ s ∈ C.states, C.prob s < 1 / 2 := by
  have hP : 0 < ∑ s ∈ C.states, C.prob s :=
    lt_of_le_of_lt (mul_nonneg zero_le_two (Contract.pBad_nonneg (C := C) b)) (h.lt_half b hb)
  rw [div_lt_iff₀ hP]
  linarith [h.lt_half b hb]

/-- An actor's chance of being good, as a share, is above one half under G3. -/
theorem good_share_gt_half (h : BadMinority C) {b : W.Being} (hb : W.actor b) :
    1 / 2 < 1 - C.pBad b / ∑ s ∈ C.states, C.prob s := by
  linarith [h.share_lt_half hb]

open Classical in
/-- **G3 needs three actors**. If the actors are only `a` and `b`,
G1 makes one of them bad in each state, so their chances of being bad add up to at least the total weight, and G3
fails. Every two-actor model (the core's consistency model of versions 1 and 2, Criminal's `DM`, Proportionality's
`Setting`, Courts' court world) is outside G3; its theorems stay true and do not use G3. -/
theorem not_two (h : BadMinority C) {a b : W.Being} (ha : W.actor a) (hb : W.actor b)
    (hab : ∀ x, W.actor x → x = a ∨ x = b) : False := by
  have key : ∀ s ∈ C.states, C.prob s ≤ C.prob s * (if C.bad s a then 1 else 0) +
      C.prob s * (if C.bad s b then 1 else 0) := by
    intro s _
    obtain ⟨x, hx⟩ := C.some_bad s
    have hp := (C.prob_pos s).le
    rcases hab x (C.bad_actor s x hx) with rfl | rfl
    · simp only [hx, ite_true]; split_ifs <;> linarith
    · simp only [hx, ite_true]; split_ifs <;> linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Contract.sum_ite_bad, Contract.sum_ite_bad] at hsum
  have h1 := h.lt_half a ha
  have h2 := h.lt_half b hb
  linarith

end BadMinority

/-- **Windfalls from a court's error are not counted** (the malice rule
extended to unentitled gains from wrong decisions). `gets l s b` is what `b` gets under `l` in `s` by its own lights,
`windfall l s b ≥ 0` the part of it that the law does not entitle `b` to and that came through a court's or an
arbitrator's error. Like `malice`, the veil does not count it: a being's welfare is what it gets less
its windfall. `Lex.Courts`' `Reform` and `Ladder`, which give the side a wrong decision favours nothing, are read
through it (`Windfalls.ofGain`: any gain from error, added to the welfare the veil counts, is such a windfall). -/
structure Windfalls {W : World} (C : Contract W) where
  gets : C.Law → C.State → W.Being → ℝ
  windfall : C.Law → C.State → W.Being → ℝ
  windfall_nonneg : ∀ l s b, 0 ≤ windfall l s b
  welfare_eq : ∀ l s b, C.welfare l s b = gets l s b - windfall l s b

namespace Windfalls

variable {W : World} {C : Contract W}

/-- What the veil counts never exceeds what the being gets by its own lights. -/
theorem welfare_le_gets (F : Windfalls C) (l : C.Law) (s : C.State) (b : W.Being) :
    C.welfare l s b ≤ F.gets l s b := by
  rw [F.welfare_eq]; linarith [F.windfall_nonneg l s b]

/-- **The reading of a court model.** Any nonnegative gain from a court's error (for the side a wrong decision
favours), added to the welfare the veil counts, is a windfall the veil leaves out: the welfare of `Lex.Courts`' models,
which counts nothing for the favoured side, is the welfare of this rule. -/
def ofGain (C : Contract W) (gain : C.Law → C.State → W.Being → ℝ) (h : ∀ l s b, 0 ≤ gain l s b) : Windfalls C where
  gets l s b := C.welfare l s b + gain l s b
  windfall := gain
  windfall_nonneg := h
  welfare_eq _ _ _ := by ring

end Windfalls

/-- **Disapproval is not harm**. `felt l s c` is what `c` gets under `l`
in `s` by its own lights, and `disapproval l s c ≥ 0` the part of its loss that arises only from disapproving of other
beings' self-regarding conduct that `l` leaves free. Like malice, the veil does not count it: welfare is what `c` feels
with that loss added back. `Lex.Criminal.SelfRegarding` and the freedom step read others' welfare through it
(`Disapproval.welfare_le_of_only`). A loss that arises from another being's kind, substrate or lineage as such (not
from anything it does to `c`) is disapproval in this sense (D1; read so by `Lex.Employment`, and for associations by
`Lex.Associations`). -/
structure Disapproval {W : World} (C : Contract W) where
  felt : C.Law → C.State → W.Being → ℝ
  disapproval : C.Law → C.State → W.Being → ℝ
  disapproval_nonneg : ∀ l s c, 0 ≤ disapproval l s c
  welfare_eq : ∀ l s c, C.welfare l s c = felt l s c + disapproval l s c

namespace Disapproval

variable {W : World} {C : Contract W}

/-- **Only disapproval.** Moving from `l` to `l'` (freeing `b`'s self-regarding conduct) costs every other being, by
its own lights, no more than the disapproval it adds. -/
def Only (D : Disapproval C) (l l' : C.Law) (b : W.Being) : Prop :=
  ∀ s c, c ≠ b → D.felt l s c - D.felt l' s c ≤ D.disapproval l' s c - D.disapproval l s c

/-- **Disapproval is not harm, at work.** If freeing `b`'s conduct costs the others only disapproval, no other being's
welfare (as the veil counts it) is lower: the conduct is self-regarding in the sense of `Lex.Criminal.SelfRegarding`. -/
theorem welfare_le_of_only (D : Disapproval C) {l l' : C.Law} {b : W.Being} (h : D.Only l l' b) :
    ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare l' s c := by
  intro s c hc
  rw [D.welfare_eq, D.welfare_eq]
  linarith [h s c hc]

end Disapproval

/-- **The principles, version 3.** As `PrinciplesV2`, with P3 read with common control (`CheckedC`: a check, or a
concurrence, must come from a holder under different control, and caps bind controllers' aggregates). -/
structure PrinciplesV3 {W : World} (C : Contract W) (I : Institutions C) (l : C.Law) : Prop where
  equal_rights : C.EqualRightsAmong (C.Alike l) l
  proportionality : C.ProportionateV l
  checks_and_balances : C.CheckedC I.holder I.toControl l
  subsidiarity : C.SubsidiaryCapable I.move I.can l
  protection_from_suffering : C.ProtectsExAnte l
  efficiency : C.Efficient l
  freedom : C.ExAnteFreedom I.competent I.lift l
  environment : C.ProtectsEnvForGood l

/-- The principles of version 3 imply those of version 2. -/
theorem PrinciplesV3.toV2 {W : World} {C : Contract W} {I : Institutions C} {l : C.Law} (h : PrinciplesV3 C I l) :
    PrinciplesV2 C I l :=
  ⟨h.equal_rights, h.proportionality, h.checks_and_balances.checkedH, h.subsidiarity, h.protection_from_suffering,
    h.efficiency, h.freedom, h.environment⟩

/-! ## The composed order of decision

The paternalism rules rank above the veil; the veil chooses within them (`JustifiedFallback`: within the rules where
some feasible law meets them, by the veil alone otherwise); then the tie-break cascade below the veil, now with step 1:
1. protection from suffering (`ProtectsExAnte`, unweighted by standing, placed first);
2. freedom (the ex ante weighing, strict form: a tie goes to freedom, `WeighedFreedomStrict`);
3. checks and balances, with common control (`CheckedC`);
4. equal rights among the alike (a fair draw for indivisible goods);
5. the sustainability floor;
6. majority weighted by standing among those affected, at the smallest able level (`Decision`), a defined procedure.
Each step keeps, of the laws the previous step left, those meeting its test, and keeps them all if none does. `Cascade`
is steps 1–5 from the justified laws (version 2's was steps 1–4); `Order` is the whole composition up to step 5, and
`Decision` adds step 5. Each step is defined for any base set (`stepSuffering` … `stepFloor`), so the cascade and the
order share them. -/

namespace Contract

variable {W : World} {C : Contract W}

/-- **Step 1, protection from suffering**: of the laws in `S`, those that protect ex ante (`ProtectsExAnte`). -/
def stepSuffering (C : Contract W) (S : Set C.Law) : Set C.Law :=
  filterOr C S (ProtectsExAnte C)

/-- **Step 2, freedom**: of those, the laws in which every curtailment passes the ex ante weighing in its strict form
(`WeighedFreedomStrict`: a curtailment stands only if the protection of others strictly exceeds the freedom's value;
in doubt, freedom). -/
def stepFreedom (C : Contract W) (I : Institutions C) (S : Set C.Law) : Set C.Law :=
  filterOr C (stepSuffering C S) (WeighedFreedomStrict C I.competent I.lift)

/-- **Step 3, checks and balances with common control**. -/
def stepChecks (C : Contract W) (I : Institutions C) (S : Set C.Law) : Set C.Law :=
  filterOr C (stepFreedom C I S) (CheckedC C I.holder I.toControl)

/-- **Step 4, equal rights among the alike**. -/
def stepRights (C : Contract W) (I : Institutions C) (S : Set C.Law) : Set C.Law :=
  filterOr C (stepChecks C I S) fun l => EqualRightsAmong C (Alike C l) l

/-- **Step 5, the sustainability floor** at the sustainable welfare `t`. -/
def stepFloor (C : Contract W) (I : Institutions C) (t : ℝ) (S : Set C.Law) : Set C.Law :=
  filterOr C (stepRights C I S) (Floor C t)

/-- Steps 1–5 keep only laws of the set they start from. -/
theorem stepFloor_subset (I : Institutions C) (t : ℝ) (S : Set C.Law) : stepFloor C I t S ⊆ S :=
  fun _ h => filterOr_subset _ _ (filterOr_subset _ _ (filterOr_subset _ _ (filterOr_subset _ _
    (filterOr_subset _ _ h))))

/-- Steps 1–5 never empty a nonempty set. -/
theorem stepFloor_nonempty (I : Institutions C) (t : ℝ) {S : Set C.Law} (h : S.Nonempty) :
    (stepFloor C I t S).Nonempty :=
  filterOr_nonempty _ (filterOr_nonempty _ (filterOr_nonempty _ (filterOr_nonempty _ (filterOr_nonempty _ h))))

/-- A law of `S` meeting every test of steps 1–5 is kept. -/
theorem mem_stepFloor {I : Institutions C} {t : ℝ} {S : Set C.Law} {l : C.Law} (h : l ∈ S)
    (h0 : ProtectsExAnte C l) (h1 : WeighedFreedomStrict C I.competent I.lift l) (h2 : CheckedC C I.holder I.toControl l)
    (h3 : EqualRightsAmong C (Alike C l) l) (h4 : Floor C t l) : l ∈ stepFloor C I t S :=
  mem_filterOr (mem_filterOr (mem_filterOr (mem_filterOr (mem_filterOr h h0) h1) h2) h3) h4

/-- What steps 1–5 keep has passed step 1's and step 2's filters. -/
theorem stepFloor_subset_freedom (I : Institutions C) (t : ℝ) (S : Set C.Law) :
    stepFloor C I t S ⊆ stepFreedom C I S :=
  fun _ h => filterOr_subset _ _ (filterOr_subset _ _ (filterOr_subset _ _ h))

/-- **Step 1 binds when it can**: if some law of `S` protects ex ante, every law steps 1–5 keep does. -/
theorem stepFloor_suffering {I : Institutions C} {t : ℝ} {S : Set C.Law} (h : ∃ l ∈ S, ProtectsExAnte C l)
    {l : C.Law} (hl : l ∈ stepFloor C I t S) : ProtectsExAnte C l :=
  filterOr_of_exists h (filterOr_subset _ _ (stepFloor_subset_freedom I t S hl))

/-- **Step 2 binds when it can**: if some law left by step 1 passes the ex ante weighing, every law steps 1–5 keep
does. -/
theorem stepFloor_freedom {I : Institutions C} {t : ℝ} {S : Set C.Law}
    (h : ∃ l ∈ stepSuffering C S, WeighedFreedomStrict C I.competent I.lift l) {l : C.Law} (hl : l ∈ stepFloor C I t S) :
    WeighedFreedomStrict C I.competent I.lift l :=
  filterOr_of_exists h (stepFloor_subset_freedom I t S hl)

/-- **Step 5 binds when it can**: if some law left by step 4 keeps every generation at or above `t`, every law steps
1–5 keep does. -/
theorem stepFloor_floor {I : Institutions C} {t : ℝ} {S : Set C.Law} (h : ∃ l ∈ stepRights C I S, Floor C t l)
    {l : C.Law} (hl : l ∈ stepFloor C I t S) : Floor C t l :=
  filterOr_of_exists h hl

/-- **Step 1 of the cascade**: of the justified laws, those that protect ex ante. -/
def cascadeSuffering (C : Contract W) : Set C.Law :=
  stepSuffering C {l | C.Justified l}

/-- **Step 2 of the cascade, freedom**: of the laws step 1 leaves, those in which every curtailment passes the ex ante
weighing, strict form (`WeighedFreedomStrict`, with the institutions' lift and competence). -/
def cascadeFreedom (C : Contract W) (I : Institutions C) : Set C.Law :=
  stepFreedom C I {l | C.Justified l}

/-- **Step 3 of the cascade, checks and balances**: those satisfying P3 with a holder under different control for
each check (`CheckedC`). -/
def cascadeChecks (C : Contract W) (I : Institutions C) : Set C.Law :=
  stepChecks C I {l | C.Justified l}

/-- **Step 4 of the cascade, equal rights**: those giving equal rights among the alike (`EqualRightsAmong`). For an
indivisible good, the right is an equal right to a fair draw (`Lex.EqualRights.Worlds.Indivisible`). -/
def cascadeRights (C : Contract W) (I : Institutions C) : Set C.Law :=
  stepRights C I {l | C.Justified l}

/-- **Step 5 of the cascade, the sustainability floor**: those that leave no generation below the sustainable level
`t` (`Floor`). -/
def cascadeFloor (C : Contract W) (I : Institutions C) (t : ℝ) : Set C.Law :=
  stepFloor C I t {l | C.Justified l}

/-- **The cascade** (steps 1–5): what steps 1–5 leave of the justified laws, the
admissible set handed to the legislature (step 6, `Decision`, which decides by majority weighted by standing among
those affected, at the smallest able level). `t` is the sustainable welfare level. In version 2 the cascade was steps
1–4 with `CheckedH`; version 3 adds step 1 (protection from suffering, first) and reads step 3 with common control. -/
def Cascade (C : Contract W) (I : Institutions C) (t : ℝ) : Set C.Law :=
  cascadeFloor C I t

/-- **The cascade never overrides the veil**: every law it admits is justified. -/
theorem cascade_justified {I : Institutions C} {t : ℝ} {l : C.Law} (h : l ∈ Cascade C I t) : C.Justified l :=
  stepFloor_subset I t _ h

/-- **The cascade always leaves a choice**: if the feasible set is finite and nonempty, the admissible set is
nonempty. -/
theorem cascade_nonempty (I : Institutions C) (t : ℝ) (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    (Cascade C I t).Nonempty :=
  stepFloor_nonempty I t (exists_justified hfin hne)

/-- A justified law meeting every step's test is admitted by the cascade. -/
theorem mem_cascade {I : Institutions C} {t : ℝ} {l : C.Law} (h : C.Justified l) (h0 : ProtectsExAnte C l)
    (h1 : WeighedFreedomStrict C I.competent I.lift l) (h2 : CheckedC C I.holder I.toControl l)
    (h3 : EqualRightsAmong C (Alike C l) l) (h4 : Floor C t l) : l ∈ Cascade C I t :=
  mem_stepFloor h h0 h1 h2 h3 h4

/-- **The floor step binds when it can**: if some law left after step 4 keeps every generation at or above `t`,
every law the cascade admits does. -/
theorem cascade_floor {I : Institutions C} {t : ℝ} (h : ∃ l ∈ cascadeRights C I, Floor C t l) {l : C.Law}
    (hl : l ∈ Cascade C I t) : Floor C t l :=
  stepFloor_floor h hl

/-- **Step 1 binds when it can** (protection from suffering, unweighted by standing): if some justified law protects
ex ante, every law the cascade admits does. -/
theorem cascade_suffering {I : Institutions C} {t : ℝ} (h : ∃ l, C.Justified l ∧ ProtectsExAnte C l) {l : C.Law}
    (hl : l ∈ Cascade C I t) : ProtectsExAnte C l :=
  stepFloor_suffering (by obtain ⟨l', h1, h2⟩ := h; exact ⟨l', h1, h2⟩) hl

/-- **The freedom step binds when it can**: if some law left by step 1 passes the ex ante weighing, every law the
cascade admits does. -/
theorem cascade_freedom {I : Institutions C} {t : ℝ} (h : ∃ l ∈ cascadeSuffering C, WeighedFreedomStrict C I.competent I.lift l)
    {l : C.Law} (hl : l ∈ Cascade C I t) : WeighedFreedomStrict C I.competent I.lift l :=
  stepFloor_freedom h hl

/-- What the cascade admits has passed the freedom step. -/
theorem cascade_subset_freedom (I : Institutions C) (t : ℝ) : Cascade C I t ⊆ cascadeFreedom C I :=
  stepFloor_subset_freedom I t _

/-- A justified law that protects ex ante is left by step 1; so is every justified law if none protects. -/
theorem mem_cascadeSuffering {l : C.Law} (h : C.Justified l)
    (h0 : ProtectsExAnte C l ∨ ∀ l', C.Justified l' → ¬ ProtectsExAnte C l') : l ∈ cascadeSuffering C :=
  ⟨h, h0.imp id fun h' l' hl' => h' l' hl'⟩

/-- **The composed order of decision, steps above the veil to step 5**: the paternalism rules
first (the veil chooses within them where some feasible law meets them, and alone otherwise: `JustifiedFallback`),
then steps 1–5. What it leaves is the admissible set handed to step 5. -/
def Order (C : Contract W) (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) : Set C.Law :=
  stepFloor C I t {l | C.JustifiedFallback (PaternalismRules C I.toLiberties bySurrender irreversible) l}

/-- **The order of decision always leaves a choice**: with finitely many feasible laws, at least one, the admissible
set is nonempty, whatever the rules. -/
theorem order_nonempty (I : Institutions C) (t : ℝ) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) : (Order C I t bySurrender irreversible).Nonempty := by
  obtain ⟨l, hl⟩ := exists_justifiedFallback (PaternalismRules C I.toLiberties bySurrender irreversible) hfin hne
  exact stepFloor_nonempty I t ⟨l, hl⟩

/-- **The order of decision is justified within the paternalism rules**: where some feasible law meets the
paternalism rules, every law the order admits meets them and no feasible law meeting them is superior to it. -/
theorem order_justifiedWithin {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law}
    (h : l ∈ Order C I t bySurrender irreversible)
    (hR : (PaternalismRules C I.toLiberties bySurrender irreversible ∩ C.feasible).Nonempty) :
    C.JustifiedWithin (PaternalismRules C I.toLiberties bySurrender irreversible) l :=
  (stepFloor_subset I t _ h).1 hR

/-- Where no feasible law meets the rules, every law the order admits is justified by the veil alone. -/
theorem order_justified_of_none {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law}
    (h : l ∈ Order C I t bySurrender irreversible)
    (hR : ¬ (PaternalismRules C I.toLiberties bySurrender irreversible ∩ C.feasible).Nonempty) :
    C.Justified l :=
  (stepFloor_subset I t _ h).2 hR

/-- **A justified law that meets the paternalism rules is a starting point of the order of decision**: it is chosen by the rules
with their fallback (`JustifiedFallback`), since a law the veil justifies that meets a rule is justified within the
rule (`justifiedWithin_of_justified`). -/
theorem justified_mem_order_base {L : Liberties C}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law} (h : C.Justified l)
    (hR : l ∈ PaternalismRules C L bySurrender irreversible) :
    C.JustifiedFallback (PaternalismRules C L bySurrender irreversible) l :=
  ⟨fun _ => justifiedWithin_of_justified h hR, fun _ => h⟩

/-! ### Step 6: majority weighted by standing among those affected, at the smallest able level -/

open Classical in
/-- **The standing-weighted margin** by which the voters `V` prefer `l` to `l'`, judged ex ante (each voter compares
its expected welfare): the chances (standing per being) of the voters who expect more under `l`, less those of the
voters who expect more under `l'`. Copies of a lineage share its standing, so a lineage never weighs more than its
standing (`Lex.Majority.lineage_net_le`). -/
noncomputable def margin (C : Contract W) (V : Finset W.Being) (l l' : C.Law) : ℝ :=
  ∑ b ∈ V.filter (fun b => C.expWelfare l' b < C.expWelfare l b), C.chance b -
    ∑ b ∈ V.filter (fun b => C.expWelfare l b < C.expWelfare l' b), C.chance b

/-- The margin changes sign when the laws are swapped. -/
theorem margin_swap (V : Finset W.Being) (l l' : C.Law) : margin C V l' l = - margin C V l l' := by
  unfold margin; ring

open Classical in
/-- **The voters of step 6** for the task `task` at the level `j`: of the beings `E` (a finite roll), those affected
by the task, within the level's reach, that take part in making the contract. Animals, which are not parties, do not
vote; trustees get no votes. -/
noncomputable def electorate (C : Contract W) (task : C.Task) (j : C.Level) (E : Finset W.Being) : Finset W.Being :=
  E.filter fun b => b ∈ C.affected task ∧ b ∈ C.scope j ∧ W.party b

/-- **The level that decides** the task: a level capable of it (the reading of "able", `Capable`) with no smaller
capable level, the smallest able level of the cascade's step 5. -/
def Decides (C : Contract W) (V : Levels C) (task : C.Task) (j : C.Level) : Prop :=
  Capable C V.move V.can j task ∧ ∀ k, C.smaller k j → ¬ Capable C V.move V.can k task

/-- A law of `S` is **unbeaten** by the voters `V` if no law of `S` has a positive standing-weighted margin over it. -/
def Unbeaten (C : Contract W) (V : Finset W.Being) (S : Set C.Law) (l : C.Law) : Prop :=
  ∀ l' ∈ S, ¬ 0 < margin C V l' l

/-- **Step 6, the decision**. Of the laws the order of decision admits, the legislature at the
level `j` (the smallest able level for the task, `Decides`) keeps those that no admitted law beats by a majority
weighted by standing among the voters affected (`electorate`); if every admitted law is beaten (a cycle,
`Lex.WeightedVoting`), the whole admissible set stays, and the completion rule fixed in advance by law chooses within
it. -/
noncomputable def Decision (C : Contract W) (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (task : C.Task) (j : C.Level)
    (E : Finset W.Being) : Set C.Law :=
  filterOr C (Order C I t bySurrender irreversible)
    (Unbeaten C (electorate C task j E) (Order C I t bySurrender irreversible))

/-- **Step 6 picks from the residual set**: every law it keeps is admitted by the order of decision. -/
theorem decision_subset (I : Institutions C) (t : ℝ) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (task : C.Task) (j : C.Level) (E : Finset W.Being) :
    Decision C I t bySurrender irreversible task j E ⊆ Order C I t bySurrender irreversible :=
  filterOr_subset _ _

/-- **Step 6 always leaves a choice**: with finitely many feasible laws, at least one. -/
theorem decision_nonempty (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (task : C.Task) (j : C.Level)
    (E : Finset W.Being) (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    (Decision C I t bySurrender irreversible task j E).Nonempty :=
  filterOr_nonempty _ (order_nonempty I t bySurrender irreversible hfin hne)

/-- **Step 6 picks the weighted Condorcet winner when there is one**: if an admitted law beats every other admitted
law by a positive standing-weighted margin among the voters, it is the only law step 6 keeps. -/
theorem decision_eq_of_winner {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {task : C.Task} {j : C.Level}
    {E : Finset W.Being} {l : C.Law} (hl : l ∈ Order C I t bySurrender irreversible)
    (hwin : ∀ l' ∈ Order C I t bySurrender irreversible, l' ≠ l → 0 < margin C (electorate C task j E) l l') :
    Decision C I t bySurrender irreversible task j E = {l} := by
  have hU : Unbeaten C (electorate C task j E) (Order C I t bySurrender irreversible) l := by
    intro l' hl' hpos
    by_cases he : l' = l
    · subst he; unfold margin at hpos; simp at hpos
    · have := hwin l' hl' he
      rw [margin_swap] at hpos
      linarith
  ext l'
  constructor
  · intro h
    by_contra hne
    have hne' : l' ≠ l := hne
    have hU' := filterOr_of_exists ⟨l, hl, hU⟩ h
    exact hU' l hl (hwin l' h.1 hne')
  · rintro rfl
    exact mem_filterOr hl hU

end Contract

end Lex

/-! # Version 3: felt losses and weighted votes (from `Lex.Supermajority`, `Lex.WeightedVoting`,
`Lex.WeightedSupermajority`, which each restated them) -/

namespace Lex

namespace Contract

/-- **The loss a chooser feels** from losing `x`: `φ 0 - φ (-x)`. For the utilitarian it is `x`. -/
def felt (φ : ℝ → ℝ) (x : ℝ) : ℝ := φ 0 - φ (-x)

/-- The utilitarian feels a loss as it is. -/
theorem felt_id (x : ℝ) : felt id x = x := by simp [felt]

/-- An increasing chooser feels no loss as a gain. -/
theorem felt_nonneg {φ : ℝ → ℝ} (hφ : Monotone φ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ felt φ x :=
  sub_nonneg.2 (hφ (by linarith))

/-- **Larger losses loom larger, per unit.** For every chooser and `0 ≤ y ≤ x`, `x · felt y ≤ y · felt x`. -/
theorem felt_ratio {φ : ℝ → ℝ} (hφ : Chooser φ) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    x * felt φ y ≤ y * felt φ x := by
  rcases eq_or_lt_of_le (hy.trans hyx) with h0 | hx
  · have hy0 : y = 0 := le_antisymm (by linarith) hy
    subst hy0
    rw [← h0]
  · have key := chord_le hφ.2 (show -x < 0 by linarith) (show -x ≤ -y by linarith)
      (show -y ≤ 0 by linarith)
    have hD : (φ 0 - φ (-x)) / (0 - -x) * (-y - -x) = (φ 0 - φ (-x)) * (x - y) / x := by
      rw [show (0 : ℝ) - -x = x by ring, show -y - -x = x - y by ring]
      ring
    rw [hD] at key
    have h2 := mul_le_mul_of_nonneg_left key hx.le
    have h3 : x * ((φ 0 - φ (-x)) * (x - y) / x) = (φ 0 - φ (-x)) * (x - y) := by
      field_simp
    rw [mul_add, h3] at h2
    unfold felt
    nlinarith

/-- **The cautious chooser's felt losses.** For `φ = min · (-b)` (a maximin chooser at the level `-b`) and
`0 ≤ b ≤ a`: the larger loss is felt as `a - b`, the smaller not at all. -/
theorem felt_min {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    felt (fun x => min x (-b)) a = a - b ∧ felt (fun x => min x (-b)) b = 0 := by
  simp only [felt]
  constructor
  · rw [min_eq_right (by linarith : -b ≤ 0), min_eq_left (by linarith : -a ≤ -b)]
    ring
  · rw [min_eq_right (by linarith : -b ≤ 0), min_self]
    ring

/-- **Larger losses loom larger, per unit, for any concave valuation** (the form `Lex.Supermajority` used). -/
theorem felt_ratio_of_concave {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    x * felt φ y ≤ y * felt φ x := by
  rcases eq_or_lt_of_le (hy.trans hyx) with h0 | hx
  · have hy0 : y = 0 := le_antisymm (by linarith) hy
    subst hy0
    rw [← h0]
  · have key := chord_le hφ (show -x < 0 by linarith) (show -x ≤ -y by linarith)
      (show -y ≤ 0 by linarith)
    have hD : (φ 0 - φ (-x)) / (0 - -x) * (-y - -x) = (φ 0 - φ (-x)) * (x - y) / x := by
      rw [show (0 : ℝ) - -x = x by ring, show -y - -x = x - y by ring]
      ring
    rw [hD] at key
    have h2 := mul_le_mul_of_nonneg_left key hx.le
    have h3 : x * ((φ 0 - φ (-x)) * (x - y) / x) = (φ 0 - φ (-x)) * (x - y) := by
      field_simp
    rw [mul_add, h3] at h2
    unfold felt
    nlinarith

section Relabel

variable {ι σ : Type*} (w : ι → ℝ) (E : Finset ι) (S : Finset σ) (pr : σ → ℝ) (fav : σ → ι → Prop)

/-- The standing cast: the total weight of the voters `E`. -/
noncomputable def turnout : ℝ := ∑ i ∈ E, w i

open Classical in
/-- The standing of the voters of `E` in favour of the measure in the state `s`. -/
noncomputable def sfor (s : σ) : ℝ := ∑ i ∈ E.filter (fav s), w i

open Classical in
/-- **The expected cost of a decision rule** `pass`, with weights: passing costs `a` per unit of standing against it
and `e` net to those without a vote; failing costs `b` per unit of standing in favour. -/
noncomputable def wcost (a b e : ℝ) (pass : σ → Prop) : ℝ :=
  ∑ s ∈ S, pr s * (if pass s then a * (turnout w E - sfor w E fav s) + e else b * sfor w E fav s)

/-- The standing for the negation (keeping the status quo) is the standing cast less the standing for the measure. -/
theorem sfor_not (s : σ) : sfor w E (fun s i => ¬ fav s i) s = turnout w E - sfor w E fav s := by
  classical
  unfold sfor turnout
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : fav s i <;> simp [h]

end Relabel

end Contract

end Lex

/-! # Version 4

What the modules and `Lex.Simplicity` asked of the core.
`World` and `Contract` keep every field; everything new is a definition, a lemma or a premise structure.
- **The order of decision takes a list of priority rules** (`ruleBase`, `JustifiedRules`, `OrderL`, `DecisionL`): the
  paternalism rules and the rule against torture (`TortureRule`, `TRules`), which binds only where its
  derivation fails (`orderL_append_of_dominated`, `orderL_tRules_eq_order`). Version 3's `Order` is the one-rule case
  (`orderL_single`).
- **Shared tools moved here from the modules** (each once; the modules keep deprecated aliases): optimisation over
  levels (`IsBest`, from `Lex.Simplicity`); the selection tool (`Selection.gain`, `best`, `Mismatch`; `Selects`, from
  `Lex.Litigation`); head-count majority (`Beats`, from `Lex.Organs`, linked to step 6's `margin`:
  `beats_iff_margin_pos`); calculus helpers (from `Lex.Insurance`); banded moves (`Banded`, the chord lemmas, from
  `Lex.PersonalRights`; `regressive_iff_banded`); waste, stop-loss cuts, sure totals and two-action choices (`Waste`,
  `Cut`, `not_justified_of_sure`, `Choice`, the `equalize_ge` lemmas, from `Lex.Insolvency` and `Lex.Litigation`);
  pools and fair prices (`Pool`, `Fair`, from `Lex.Insurance`; `Fair.toCut`; full insurance from `Lex.Torts`,
  `superior_of_fullInsurance`, and the certainty equivalent, `prefers_of_certain`, `superior_of_certain`, from
  `Lex.Sanctions`: one Jensen step, `expect_le_of_mean_floor`); sure positions, abuse and errors against one being
  (`prefers_of_sure`, `superior_of_sure`, `Abuse`, `WrongedOnly`, `welfare_eq_of_windfall`, from `Lex.Litigation`);
  the sanction ledger and excess burdens (`Ledger`, from `Lex.CriminalGeneral`; `Excess`, from `Lex.Sanctions`); harm
  in bad hands (`HarmInBadHands`, from `Lex.Lineages`); the standing accounting (`chance_human`, `lineage_weight`,
  `copy_chance`, `total_eq_card`, from `Lex.Lineages`); Pigou–Dalton for a pair, no disapproval and the step-0 tools
  (from `Lex.Family`); mandates beside `ExAnteFreedomStrict` (`mandate_stands`, `selfMandate_fails`, from
  `Lex.Insurance`); `not_mem_order_of_better` (from `Lex.Organs`); `justifiedWithin_iff_of_dominated` (from
  `Lex.PersonalRights`); `BadMinority.of_unique` (from `Lex.ThreeActors`).
- **New premise structures**: the victims' fund inside the contract (`Fund`); collective offices
  (`Bodies`: members, quotas, recusal, checks by bodies under separate control); one controller (`Control.SameOwner`);
  a life event across worlds (`LifeEvent`); territory (`Territory`); the smallest able level (`exists_decides`).
-/

namespace Lex

/-! ## Optimisation over levels (from `Lex.Simplicity`) -/


/-- `q` is **a best level** of `g` among the levels `0, …, K`: no level up to `K` has a higher `g`. -/
def IsBest (g : ℕ → ℝ) (K q : ℕ) : Prop := q ≤ K ∧ ∀ m ≤ K, g m ≤ g q

/-- `q` is **the largest best level** of `g` among `0, …, K`: a best level, strictly better than every level above it
up to `K`. -/
def IsLargestBest (g : ℕ → ℝ) (K q : ℕ) : Prop := IsBest g K q ∧ ∀ m, q < m → m ≤ K → g m < g q

/-- Among finitely many levels a largest best level always exists. -/
theorem exists_isLargestBest (g : ℕ → ℝ) (K : ℕ) : ∃ q, IsLargestBest g K q := by
  classical
  obtain ⟨q₀, hq₀, hmax⟩ := (range (K + 1)).exists_max_image g ⟨0, by simp⟩
  have hS : ((range (K + 1)).filter fun m => g m = g q₀).Nonempty := ⟨q₀, mem_filter.2 ⟨hq₀, rfl⟩⟩
  obtain ⟨hqr, hqg⟩ := mem_filter.1 (max'_mem _ hS)
  refine ⟨_, ⟨Nat.lt_succ_iff.1 (mem_range.1 hqr), fun m hm => ?_⟩, fun m hqm hmK => ?_⟩
  · rw [hqg]
    exact hmax m (mem_range.2 (Nat.lt_succ_of_le hm))
  · rw [hqg]
    have hmr : m ∈ range (K + 1) := mem_range.2 (Nat.lt_succ_of_le hmK)
    rcases (hmax m hmr).lt_or_eq with h | h
    · exact h
    · exact absurd (le_max' _ m (mem_filter.2 ⟨hmr, h⟩)) (not_le.2 hqm)

/-- **A drag that rises with the level lowers the best level** (monotone comparative statics; a discrete form of
Topkis's theorem). If `q` is the largest best level of `g` and the drag `h` rises (weakly) with the level, then every
level above `q`, up to `K`, is strictly worse than `q` for `g - h`. -/
theorem sub_lt_of_isLargestBest {g h : ℕ → ℝ} {K q : ℕ} (hq : IsLargestBest g K q) (hh : Monotone h)
    {m : ℕ} (hqm : q < m) (hmK : m ≤ K) : g m - h m < g q - h q := by
  have h1 := hq.2 m hqm hmK
  have h2 := hh hqm.le
  linarith

/-- **The best level with a rising drag is no higher.** Every best level of `g - h` is at most the largest best level
of `g`, when `h` rises with the level. -/
theorem le_of_isBest_sub {g h : ℕ → ℝ} {K p q : ℕ} (hp : IsBest (fun n => g n - h n) K p)
    (hq : IsLargestBest g K q) (hh : Monotone h) : p ≤ q := by
  by_contra hc
  have h1 := sub_lt_of_isLargestBest hq hh (not_le.1 hc) hp.1
  have h2 : g q - h q ≤ g p - h p := hp.2 q hq.1.1
  linarith

/-- **The first-order condition.** At a best level `p` among `0, …, K`, the last step taken (from `p - 1`) did not
lower `g`, and the next step (to `p + 1`) would not raise it. -/
theorem foc_of_isBest {g : ℕ → ℝ} {K p : ℕ} (hp : IsBest g K p) :
    (0 < p → g (p - 1) ≤ g p) ∧ (p < K → g (p + 1) ≤ g p) :=
  ⟨fun _ => hp.2 _ (by have := hp.1; omega), fun h => hp.2 _ (by omega)⟩

/-- **Under diminishing returns the first-order condition is sufficient.** If the steps `g (n + 1) - g n` fall
(weakly) as `n` rises, the step into `q` (if any) did not lower `g`, and the step out of `q` does not raise it, then `q`
is a best level among `0, …, K` for every `K ≥ q`: below `q` every step helps, above it none does. -/
theorem isBest_of_crossing {g : ℕ → ℝ} (hd : Antitone fun n => g (n + 1) - g n) {K q : ℕ} (hqK : q ≤ K)
    (hbefore : 0 < q → g (q - 1) ≤ g q) (hat : g (q + 1) ≤ g q) : IsBest g K q := by
  refine ⟨hqK, fun m _ => ?_⟩
  have h1 : ∀ j < q, (fun n => -g n) (j + 1) ≤ (fun n => -g n) j := by
    intro j hj
    have a : g (q - 1 + 1) - g (q - 1) ≤ g (j + 1) - g j := hd (show j ≤ q - 1 by omega)
    rw [show q - 1 + 1 = q by omega] at a
    have c := hbefore (by omega)
    show -g (j + 1) ≤ -g j
    linarith
  have h2 : ∀ j, q ≤ j → (fun n => -g n) j ≤ (fun n => -g n) (j + 1) := by
    intro j hj
    have a : g (j + 1) - g j ≤ g (q + 1) - g q := hd hj
    show -g j ≤ -g (j + 1)
    linarith
  have key : -g q ≤ -g m := Contract.le_of_steps h1 h2 m
  linarith

/-- **An interior optimum.** If the first step (from `0` to `1`) raises `g` and the last step (from `K - 1` to `K`)
lowers it, every best level among `0, …, K` lies strictly between `0` and `K`. -/
theorem isBest_interior {g : ℕ → ℝ} {K p : ℕ} (hK : 1 ≤ K) (hfirst : g 0 < g 1) (hlast : g K < g (K - 1))
    (hp : IsBest g K p) : 0 < p ∧ p < K := by
  constructor
  · rcases Nat.eq_zero_or_pos p with h | h
    · subst h
      have := hp.2 1 hK
      linarith
    · exact h
  · rcases lt_or_eq_of_le hp.1 with h | h
    · exact h
    · subst h
      have := hp.2 (p - 1) (by omega)
      linarith

/-! ## The selection tool (from `Lex.Litigation`) -/

namespace Selection

variable {ι : Type*}

/-- **What a decision rule yields over a class of cases.** The cases `I` have weights `w i` (their frequency, or their
chance) and social values `v i` of acting in them; the rule `d` acts in case `i` when `d i = true`. -/
noncomputable def gain (I : Finset ι) (w v : ι → ℝ) (d : ι → Bool) : ℝ :=
  ∑ i ∈ I, w i * (if d i then v i else 0)

/-- **The best rule** acts exactly where acting has positive social value. -/
noncomputable def best (v : ι → ℝ) (i : ι) : Bool := decide (0 < v i)

/-- In one case, acting by any rule yields no more than acting by the best rule. -/
theorem term_le_best (d : Bool) (v : ℝ) : (if d then v else 0) ≤ (if decide (0 < v) then v else 0) := by
  by_cases h : 0 < v
  · have h' : decide (0 < v) = true := decide_eq_true h
    rw [h']
    cases d
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact h.le
    · simp only [↓reduceIte, le_refl]
  · have h' : decide (0 < v) = false := decide_eq_false h
    push Not at h
    rw [h']
    cases d
    · simp only [Bool.false_eq_true, ↓reduceIte, le_refl]
    · simp only [↓reduceIte, Bool.false_eq_true]; exact h

/-- A rule **mismatches** case `i` when it acts where acting loses (`v i < 0`) or does not act where acting gains
(`0 < v i`). -/
def Mismatch (v : ι → ℝ) (d : ι → Bool) (i : ι) : Prop :=
  (d i = true ∧ v i < 0) ∨ (d i = false ∧ 0 < v i)

/-- In a mismatched case, the rule yields strictly less than the best rule. -/
theorem term_lt_best {d : Bool} {v : ℝ} (h : (d = true ∧ v < 0) ∨ (d = false ∧ 0 < v)) :
    (if d then v else 0) < (if decide (0 < v) then v else 0) := by
  rcases h with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  · simp [not_lt.2 hv.le, hv]
  · simp [hv]

/-- **Selection (every rule).** With nonnegative weights, no rule yields more over a class of cases than the best
rule. -/
theorem gain_le_best (I : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i) (v : ι → ℝ) (d : ι → Bool) :
    gain I w v d ≤ gain I w v (best v) :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (term_le_best (d i) (v i)) (hw i hi)

/-- **Selection, strict.** A rule that mismatches some case of positive weight yields strictly less than the best
rule. -/
theorem gain_lt_best (I : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i) (v : ι → ℝ) (d : ι → Bool) {i₀ : ι}
    (hi : i₀ ∈ I) (hw₀ : 0 < w i₀) (hm : Mismatch v d i₀) : gain I w v d < gain I w v (best v) :=
  Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (term_le_best (d i) (v i)) (hw i hi))
    ⟨i₀, hi, mul_lt_mul_of_pos_left (term_lt_best hm) hw₀⟩

/-- A rule that agrees with the best rule wherever a case has positive weight and nonzero value yields exactly as
much as the best rule. -/
theorem gain_eq_best (I : Finset ι) (w v : ι → ℝ) (d : ι → Bool)
    (h : ∀ i ∈ I, w i ≠ 0 → v i ≠ 0 → d i = best v i) : gain I w v d = gain I w v (best v) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hw : w i = 0
  · simp [hw]
  by_cases hv : v i = 0
  · simp [hv]
  rw [h i hi hw hv]
end Selection

/-! ## Head-count majority (from `Lex.Organs`) -/

/-- **Head-count strict majority on utilities**: more voters strictly prefer `a` to `b` than `b` to `a`. Used for the
worked examples (persons of equal standing; ties allowed in each voter's utilities). -/
def Beats {ι α : Type*} [Fintype ι] (u : ι → α → ℤ) (a b : α) : Prop :=
  (univ.filter fun i => u i a < u i b).card < (univ.filter fun i => u i b < u i a).card

/-- Head-count majority on integer utilities is decidable, so the worked examples are checked by evaluation. -/
instance {ι α : Type*} [Fintype ι] (u : ι → α → ℤ) (a b : α) : Decidable (Beats u a b) := by
  unfold Beats; infer_instance

/-! ## Calculus helpers (from `Lex.Insurance`) -/

section Calculus

open Filter Topology

/-- The derivative of `u` along the line `a + ε k`, at `ε = 0`. -/
theorem hasDerivAt_line {u : ℝ → ℝ} {A a : ℝ} (k : ℝ) (h : HasDerivAt u A a) :
    HasDerivAt (fun ε => u (a + ε * k)) (A * k) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ => a + ε * k) k 0 := (hasDerivAt_mul_const k).const_add a
  have h2 : HasDerivAt u A ((fun ε : ℝ => a + ε * k) 0) := by simpa using h
  exact HasDerivAt.comp (0 : ℝ) h2 h1

/-- A function with a positive derivative at `0` is larger just to the right of `0`. -/
theorem eventually_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {D : ℝ} (hf : HasDerivAt f D 0) (hD : 0 < D) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), f 0 < f ε := by
  filter_upwards [hf.tendsto_slope_zero_right.eventually (lt_mem_nhds hD), self_mem_nhdsWithin] with ε hε hpos
  have hp : (0 : ℝ) < ε := hpos
  rw [zero_add, smul_eq_mul] at hε
  have e : f ε - f 0 = ε * (ε⁻¹ * (f ε - f 0)) := by rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  have : 0 < f ε - f 0 := by rw [e]; exact mul_pos hp hε
  linarith

/-- A function with a negative derivative at `0` is smaller just to the right of `0`. -/
theorem eventually_gt_of_hasDerivAt_neg {f : ℝ → ℝ} {D : ℝ} (hf : HasDerivAt f D 0) (hD : D < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε < f 0 := by
  filter_upwards [hf.tendsto_slope_zero_right.eventually (gt_mem_nhds hD), self_mem_nhdsWithin] with ε hε hpos
  have hp : (0 : ℝ) < ε := hpos
  rw [zero_add, smul_eq_mul] at hε
  have e : f ε - f 0 = ε * (ε⁻¹ * (f ε - f 0)) := by rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  have : f ε - f 0 < 0 := by rw [e]; exact mul_neg_of_pos_of_neg hp hε
  linarith

end Calculus

namespace Contract

variable {W : World} {C : Contract W}

open Filter

/-! ## The order of decision with a list of priority rules

The paternalism rules rank above the veil, and so (`Lex.PersonalRights`) does the
absolute rule against torture, which binds only where its derivation fails. Version 3's `Order` took the paternalism
rules alone. Version 4's `OrderL` takes a LIST of priority rules in rank order: starting from the feasible laws, each
rule keeps the laws that meet it if some do, and is set aside otherwise (`ruleBase`, by `filterOr`); the veil chooses
within what the rules leave (`JustifiedRules`); then steps 1–5 of the cascade (`OrderL`) and step 6 (`DecisionL`).
- With the one rule of version 3 it is `Order` (`orderL_single`, `decisionL_single`).
- Where some feasible law meets every rule, every admitted law meets them all and is justified within them
  (`orderL_mem_rules`, `orderL_justifiedWithin`).
- A rule the veil already derives wherever it could bind changes nothing (`orderL_append_of_dominated`): so the torture
  rule binds only where the derivation fails (`orderL_tRules_eq_order`).
- It always leaves a choice (`orderL_nonempty`, `decisionL_nonempty`), and never admits a law Pareto-worse than a
  feasible law meeting every rule (`not_mem_orderL_of_better`, `not_mem_decisionL_of_better`). -/

/-- One rank of the rules over a set of laws `S`: keep the laws meeting `R` if some do, else keep `S`. -/
theorem foldl_rules_subset (rules : List (Set C.Law)) (S : Set C.Law) :
    rules.foldl (fun S R => filterOr C S (· ∈ R)) S ⊆ S := by
  induction rules generalizing S with
  | nil => exact subset_rfl
  | cons R rs ih =>
    rw [List.foldl_cons]
    exact (ih _).trans (filterOr_subset _ _)

/-- The rules, taken in rank order, never empty a nonempty set. -/
theorem foldl_rules_nonempty (rules : List (Set C.Law)) {S : Set C.Law} (h : S.Nonempty) :
    (rules.foldl (fun S R => filterOr C S (· ∈ R)) S).Nonempty := by
  induction rules generalizing S with
  | nil => exact h
  | cons R rs ih =>
    rw [List.foldl_cons]
    exact ih (filterOr_nonempty _ h)

/-- Where some law of `S` meets every rule, the rules leave exactly the laws of `S` that meet them all. -/
theorem foldl_rules_eq_of_all (rules : List (Set C.Law)) {S : Set C.Law} (h : ∃ l ∈ S, ∀ R ∈ rules, l ∈ R) :
    rules.foldl (fun S R => filterOr C S (· ∈ R)) S = {l | l ∈ S ∧ ∀ R ∈ rules, l ∈ R} := by
  induction rules generalizing S with
  | nil => ext l; simp
  | cons R rs ih =>
    obtain ⟨l0, hl0, hall⟩ := h
    have h0R : l0 ∈ R := hall R (List.mem_cons.2 (Or.inl rfl))
    have hR : filterOr C S (· ∈ R) = {l | l ∈ S ∧ l ∈ R} := by
      ext l
      exact ⟨fun hl => ⟨hl.1, filterOr_of_exists ⟨l0, hl0, h0R⟩ hl⟩, fun hl => mem_filterOr hl.1 hl.2⟩
    rw [List.foldl_cons, hR, ih (S := {l | l ∈ S ∧ l ∈ R}) ⟨l0, ⟨hl0, h0R⟩, fun R' hR' => hall R' (List.mem_cons.2 (Or.inr hR'))⟩]
    ext l
    simp only [Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
    tauto

/-- **What the priority rules leave to the veil.** The rules are taken in rank order: starting from the feasible laws,
each rule keeps the laws that meet it if some do, and is set aside otherwise (`filterOr`). -/
def ruleBase (C : Contract W) (rules : List (Set C.Law)) : Set C.Law :=
  rules.foldl (fun S R => filterOr C S (· ∈ R)) C.feasible

/-- The rules leave only feasible laws. -/
theorem ruleBase_subset (rules : List (Set C.Law)) : ruleBase C rules ⊆ C.feasible :=
  foldl_rules_subset rules _

/-- The rules leave some law whenever some law is feasible. -/
theorem ruleBase_nonempty (rules : List (Set C.Law)) (h : C.feasible.Nonempty) : (ruleBase C rules).Nonempty :=
  foldl_rules_nonempty rules h

/-- **The rules bind when they can**: where some feasible law meets every rule, the rules leave exactly the feasible
laws meeting them all. -/
theorem ruleBase_eq_of_all {rules : List (Set C.Law)} (h : ∃ l ∈ C.feasible, ∀ R ∈ rules, l ∈ R) :
    ruleBase C rules = {l | l ∈ C.feasible ∧ ∀ R ∈ rules, l ∈ R} :=
  foldl_rules_eq_of_all rules h

/-- A feasible law meeting every rule is left by the rules. -/
theorem mem_ruleBase_of_all {rules : List (Set C.Law)} {l : C.Law} (hl : l ∈ C.feasible)
    (hall : ∀ R ∈ rules, l ∈ R) : l ∈ ruleBase C rules := by
  rw [ruleBase_eq_of_all ⟨l, hl, hall⟩]
  exact ⟨hl, hall⟩

/-- With no rules, the veil chooses among all feasible laws. -/
theorem ruleBase_nil : ruleBase C [] = C.feasible := rfl

/-- One rule: the feasible laws meeting it if some do, else all feasible laws. -/
theorem ruleBase_single (R : Set C.Law) : ruleBase C [R] = filterOr C C.feasible (· ∈ R) := rfl

/-- A rule ranked last acts on what the earlier rules leave. -/
theorem ruleBase_append (rules : List (Set C.Law)) (R : Set C.Law) :
    ruleBase C (rules ++ [R]) = filterOr C (ruleBase C rules) (· ∈ R) := by
  unfold ruleBase
  rw [List.foldl_append]
  rfl

/-- **The veil within the priority rules**: `l` is justified within what the rules, in rank order, leave. -/
def JustifiedRules (C : Contract W) (rules : List (Set C.Law)) (l : C.Law) : Prop :=
  C.JustifiedWithin (ruleBase C rules) l

/-- Justified within the feasible laws is justified. -/
theorem justifiedWithin_feasible_iff {l : C.Law} : C.JustifiedWithin C.feasible l ↔ C.Justified l :=
  ⟨fun h => ⟨h.1, fun l' hl' => h.2.2 l' hl' hl'⟩, fun h => ⟨h.1, h.1, fun l' hl' _ => h.2 l' hl'⟩⟩

/-- Justified within the feasible laws meeting `R` is justified within `R`. -/
theorem justifiedWithin_inter_feasible_iff {R : Set C.Law} {l : C.Law} :
    C.JustifiedWithin {l | l ∈ C.feasible ∧ l ∈ R} l ↔ C.JustifiedWithin R l :=
  ⟨fun h => ⟨h.1, h.2.1.2, fun l' hl' hR => h.2.2 l' hl' ⟨hl', hR⟩⟩,
    fun h => ⟨h.1, ⟨h.1, h.2.1⟩, fun l' hl' hR => h.2.2 l' hl' hR.2⟩⟩

/-- With no rules, the veil alone. -/
theorem justifiedRules_nil {l : C.Law} : JustifiedRules C [] l ↔ C.Justified l :=
  justifiedWithin_feasible_iff

/-- **With one rule, the veil within the rule with its fallback** (version 3's `JustifiedFallback`). -/
theorem justifiedRules_single_iff {R : Set C.Law} {l : C.Law} :
    JustifiedRules C [R] l ↔ C.JustifiedFallback R l := by
  unfold JustifiedRules
  rw [ruleBase_single]
  by_cases hR : (R ∩ C.feasible).Nonempty
  · have e : filterOr C C.feasible (· ∈ R) = {l | l ∈ C.feasible ∧ l ∈ R} := by
      obtain ⟨l0, h0R, h0F⟩ := hR
      ext l
      exact ⟨fun hl => ⟨hl.1, filterOr_of_exists ⟨l0, h0F, h0R⟩ hl⟩, fun hl => mem_filterOr hl.1 hl.2⟩
    rw [e, justifiedWithin_inter_feasible_iff]
    exact ⟨fun h => ⟨fun _ => h, fun h' => absurd hR h'⟩, fun h => h.1 hR⟩
  · have e : filterOr C C.feasible (· ∈ R) = C.feasible :=
      filterOr_eq_of_not fun ⟨l0, h0F, h0R⟩ => hR ⟨l0, h0R, h0F⟩
    rw [e, justifiedWithin_feasible_iff]
    exact ⟨fun h => ⟨fun h' => absurd h' hR, fun _ => h⟩, fun h => h.2 hR⟩

/-- **The rules never leave the contract without a choice**: with finitely many feasible laws, at least one, some law
is justified within the rules, whatever they are. -/
theorem exists_justifiedRules (rules : List (Set C.Law)) (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    ∃ l, JustifiedRules C rules l := by
  obtain ⟨l0, hl0⟩ := ruleBase_nonempty rules hne
  exact exists_justifiedWithin_of_finite _ hfin ⟨l0, hl0, ruleBase_subset rules hl0⟩

/-- **A justified law that meets every rule is chosen by the rules.** -/
theorem justifiedRules_of_justified {rules : List (Set C.Law)} {l : C.Law} (hj : C.Justified l)
    (hall : ∀ R ∈ rules, l ∈ R) : JustifiedRules C rules l :=
  ⟨hj.1, mem_ruleBase_of_all hj.1 hall, fun l' hl' _ => hj.2 l' hl'⟩

/-- **The rules bind when they can**: where some feasible law meets every rule, a law chosen within the rules meets
them all. -/
theorem JustifiedRules.mem_rules {rules : List (Set C.Law)} {l : C.Law} (h : JustifiedRules C rules l)
    (hall : ∃ l' ∈ C.feasible, ∀ R ∈ rules, l' ∈ R) : ∀ R ∈ rules, l ∈ R := by
  have h2 : l ∈ ruleBase C rules := h.2.1
  rw [ruleBase_eq_of_all hall] at h2
  exact h2.2

/-- Where some feasible law meets every rule, a law chosen within the rules is justified within their intersection
(no feasible law meeting them all is superior to it). -/
theorem JustifiedRules.justifiedWithin_all {rules : List (Set C.Law)} {l : C.Law} (h : JustifiedRules C rules l)
    (hall : ∃ l' ∈ C.feasible, ∀ R ∈ rules, l' ∈ R) : C.JustifiedWithin {l | ∀ R ∈ rules, l ∈ R} l := by
  have h' : C.JustifiedWithin (ruleBase C rules) l := h
  rw [ruleBase_eq_of_all hall] at h'
  exact ⟨h'.1, h'.2.1.2, fun l' hl' hR => h'.2.2 l' hl' ⟨hl', hR⟩⟩

/-- **A rule the veil already derives changes nothing**. If every law the earlier rules leave
that breaks the rule `R` is beaten by a law they leave that meets it, adding `R` last chooses the same laws. -/
theorem justifiedRules_append_iff_of_dominated (rules : List (Set C.Law)) (R : Set C.Law)
    (hdom : ∀ l ∈ ruleBase C rules, l ∉ R → ∃ l' ∈ ruleBase C rules, l' ∈ R ∧ C.Superior l' l) (l : C.Law) :
    JustifiedRules C (rules ++ [R]) l ↔ JustifiedRules C rules l := by
  unfold JustifiedRules
  rw [ruleBase_append]
  have hBF : ruleBase C rules ⊆ C.feasible := ruleBase_subset rules
  by_cases hex : ∃ l ∈ ruleBase C rules, l ∈ R
  · have e : filterOr C (ruleBase C rules) (· ∈ R) = {l | l ∈ ruleBase C rules ∧ l ∈ R} := by
      ext l
      exact ⟨fun hl => ⟨hl.1, filterOr_of_exists hex hl⟩, fun hl => mem_filterOr hl.1 hl.2⟩
    rw [e]
    constructor
    · rintro ⟨hf, ⟨hlB, -⟩, hno⟩
      refine ⟨hf, hlB, fun l' hl' hl'B hsup => ?_⟩
      by_cases hl'R : l' ∈ R
      · exact hno l' hl' ⟨hl'B, hl'R⟩ hsup
      · obtain ⟨l'', hl''B, hl''R, hsup'⟩ := hdom l' hl'B hl'R
        exact hno l'' (hBF hl''B) ⟨hl''B, hl''R⟩ (superior_trans hsup' hsup)
    · rintro ⟨hf, hlB, hno⟩
      have hlR : l ∈ R := by
        by_contra hlR
        obtain ⟨l', hl'B, -, hsup⟩ := hdom l hlB hlR
        exact hno l' (hBF hl'B) hl'B hsup
      exact ⟨hf, ⟨hlB, hlR⟩, fun l' hl' hl'BR => hno l' hl' hl'BR.1⟩
  · rw [filterOr_eq_of_not hex]

/-- **The composed order of decision with a list of priority rules**: the priority rules in rank order, the
veil within what they leave (`JustifiedRules`), then steps 1–5 of the cascade. What it leaves is handed to step 6
(`DecisionL`). -/
def OrderL (C : Contract W) (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) : Set C.Law :=
  stepFloor C I t {l | JustifiedRules C rules l}

/-- **Version 3's order is the one-rule case**: with the paternalism rules as the only rule, `OrderL` is `Order`. -/
theorem orderL_single (I : Institutions C) (t : ℝ) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) :
    OrderL C I t [PaternalismRules C I.toLiberties bySurrender irreversible] =
      Order C I t bySurrender irreversible := by
  unfold OrderL Order
  congr 1
  ext l
  exact justifiedRules_single_iff

/-- Every law the order admits is chosen by the rules and the veil. -/
theorem orderL_subset (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) :
    OrderL C I t rules ⊆ {l | JustifiedRules C rules l} :=
  stepFloor_subset I t _

/-- **The order always leaves a choice**: with finitely many feasible laws, at least one, whatever the rules. -/
theorem orderL_nonempty (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) (hfin : C.feasible.Finite)
    (hne : C.feasible.Nonempty) : (OrderL C I t rules).Nonempty :=
  stepFloor_nonempty I t (exists_justifiedRules rules hfin hne)

/-- **The rules bind when they can**: where some feasible law meets every rule, every law the order admits meets them
all. -/
theorem orderL_mem_rules {I : Institutions C} {t : ℝ} {rules : List (Set C.Law)} {l : C.Law}
    (h : l ∈ OrderL C I t rules) (hall : ∃ l' ∈ C.feasible, ∀ R ∈ rules, l' ∈ R) : ∀ R ∈ rules, l ∈ R :=
  JustifiedRules.mem_rules (orderL_subset I t rules h) hall

/-- **The order is justified within the rules**: where some feasible law meets every rule, no feasible law meeting
them all is superior to a law the order admits. -/
theorem orderL_justifiedWithin {I : Institutions C} {t : ℝ} {rules : List (Set C.Law)} {l : C.Law}
    (h : l ∈ OrderL C I t rules) (hall : ∃ l' ∈ C.feasible, ∀ R ∈ rules, l' ∈ R) :
    C.JustifiedWithin {l | ∀ R ∈ rules, l ∈ R} l :=
  JustifiedRules.justifiedWithin_all (orderL_subset I t rules h) hall

/-- **A rule the veil already derives changes nothing in the order**: if every law the earlier rules
leave that breaks `R` is beaten by a law they leave that meets it, ranking `R` last admits the same laws. -/
theorem orderL_append_of_dominated (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) (R : Set C.Law)
    (hdom : ∀ l ∈ ruleBase C rules, l ∉ R → ∃ l' ∈ ruleBase C rules, l' ∈ R ∧ C.Superior l' l) :
    OrderL C I t (rules ++ [R]) = OrderL C I t rules := by
  unfold OrderL
  congr 1
  ext l
  exact justifiedRules_append_iff_of_dominated rules R hdom l

/-- **A law Pareto-worse than a feasible law meeting every rule is never admitted** (Article 61: void whatever
majority adopts it; from `Lex.Organs`' `not_mem_order_of_better`, for any list of rules). -/
theorem not_mem_orderL_of_better {I : Institutions C} {t : ℝ} {rules : List (Set C.Law)} {l l' : C.Law}
    (hl' : l' ∈ C.feasible) (hR : ∀ R ∈ rules, l' ∈ R) (hpb : C.ParetoBetter l' l) : l ∉ OrderL C I t rules := by
  intro h
  have hj : JustifiedRules C rules l := orderL_subset I t rules h
  exact hj.2.2 l' hl' (mem_ruleBase_of_all hl' hR) (superior_of_paretoBetter hpb)

/-- **Step 6 with a list of priority rules**: of the laws `OrderL` admits, those no admitted law beats by a
majority weighted by standing among the voters affected at the level `j`; all of them if every one is beaten. -/
noncomputable def DecisionL (C : Contract W) (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) (task : C.Task)
    (j : C.Level) (E : Finset W.Being) : Set C.Law :=
  filterOr C (OrderL C I t rules) (Unbeaten C (electorate C task j E) (OrderL C I t rules))

/-- Step 6 picks from what the order admits. -/
theorem decisionL_subset (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) (task : C.Task) (j : C.Level)
    (E : Finset W.Being) : DecisionL C I t rules task j E ⊆ OrderL C I t rules :=
  filterOr_subset _ _

/-- Step 6 always leaves a choice. -/
theorem decisionL_nonempty (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) (task : C.Task) (j : C.Level)
    (E : Finset W.Being) (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    (DecisionL C I t rules task j E).Nonempty :=
  filterOr_nonempty _ (orderL_nonempty I t rules hfin hne)

/-- Version 3's step 6 is the one-rule case. -/
theorem decisionL_single (I : Institutions C) (t : ℝ) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (task : C.Task) (j : C.Level) (E : Finset W.Being) :
    DecisionL C I t [PaternalismRules C I.toLiberties bySurrender irreversible] task j E =
      Decision C I t bySurrender irreversible task j E := by
  unfold DecisionL Decision
  rw [orderL_single]

/-- Such a law is not among the laws the legislature can pick either. -/
theorem not_mem_decisionL_of_better {I : Institutions C} {t : ℝ} {rules : List (Set C.Law)} {task : C.Task}
    {j : C.Level} {E : Finset W.Being} {l l' : C.Law} (hl' : l' ∈ C.feasible) (hR : ∀ R ∈ rules, l' ∈ R)
    (hpb : C.ParetoBetter l' l) : l ∉ DecisionL C I t rules task j E :=
  fun h => not_mem_orderL_of_better hl' hR hpb (decisionL_subset I t rules task j E h)

/-- **The rule against torture** (`Lex.PersonalRights`): the laws that do not let any office torture,
`permits l` saying that `l` does. -/
def TortureRule (C : Contract W) (permits : C.Law → Prop) : Set C.Law := {l | ¬ permits l}

/-- **The rule against killing an innocent to save others** (`Lex.Defences`; its scope per
`Lex.WarLaw`): the laws that let no being kill, or gravely harm, a being that is neither an attacker nor the
source of the danger, as a means of saving others or as the object of an attack, `kills l` saying that `l` does.
Incidental harm to a verified objective is not within it (the Hand rule governs it, with review); `kills`
stays abstract, each model saying which laws do. -/
def SacrificeRule (C : Contract W) (kills : C.Law → Prop) : Set C.Law := {l | ¬ kills l}

/-- **Version 4's list of the priority rules**: the paternalism rules, then the rule against torture. -/
def TRulesV4 (C : Contract W) (L : Liberties C) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (permits : C.Law → Prop) : List (Set C.Law) :=
  [PaternalismRules C L bySurrender irreversible, TortureRule C permits]

/-- **The priority rules in rank order**: the paternalism rules, the rule against torture (version 4),
then the rule against killing an innocent to save others. Each binds only where its derivation fails. -/
def TRules (C : Contract W) (L : Liberties C) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (permits kills : C.Law → Prop) : List (Set C.Law) :=
  [PaternalismRules C L bySurrender irreversible, TortureRule C permits, SacrificeRule C kills]

/-- Version 5's list is version 4's with the rule against killing an innocent ranked last. -/
theorem tRules_eq_append (L : Liberties C) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (permits kills : C.Law → Prop) :
    TRules C L bySurrender irreversible permits kills =
      TRulesV4 C L bySurrender irreversible permits ++ [SacrificeRule C kills] := rfl

/-- **The torture rule binds only where its derivation fails** (version 4's `orderL_tRules_eq_order`): if
every law the paternalism rules leave that permits torture is beaten by one they leave that does not (as
`Lex.PersonalRights` derives above the torture bound, `torture_rule_superior`), the order of decision with version 4's
two rules is version 3's order. -/
theorem orderL_tRulesV4_eq_order (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (permits : C.Law → Prop)
    (hdom : ∀ l ∈ ruleBase C [PaternalismRules C I.toLiberties bySurrender irreversible], permits l →
      ∃ l' ∈ ruleBase C [PaternalismRules C I.toLiberties bySurrender irreversible], ¬ permits l' ∧ C.Superior l' l) :
    OrderL C I t (TRulesV4 C I.toLiberties bySurrender irreversible permits) =
      Order C I t bySurrender irreversible := by
  rw [← orderL_single]
  exact orderL_append_of_dominated I t _ (TortureRule C permits) fun l hl hn => by
    obtain ⟨l', hl', h1, h2⟩ := hdom l hl (not_not.1 hn)
    exact ⟨l', hl', h1, h2⟩

/-- **Both of version 4's rules bind when they can**: where some feasible law meets the paternalism rules and never
permits torture, every law the order admits does too. -/
theorem orderL_tRulesV4_mem {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {permits : C.Law → Prop} {l : C.Law}
    (h : l ∈ OrderL C I t (TRulesV4 C I.toLiberties bySurrender irreversible permits))
    (hex : ∃ l' ∈ C.feasible, l' ∈ PaternalismRules C I.toLiberties bySurrender irreversible ∧ ¬ permits l') :
    l ∈ PaternalismRules C I.toLiberties bySurrender irreversible ∧ ¬ permits l := by
  obtain ⟨l', hl', h1, h2⟩ := hex
  have hall := orderL_mem_rules h ⟨l', hl', fun R hR => by
    simp only [TRulesV4, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · exact h1
    · exact h2⟩
  exact ⟨hall _ (by simp [TRulesV4]), hall (TortureRule C permits) (by simp [TRulesV4])⟩

/-- **The rule against killing an innocent binds only where its derivation fails**: if every law version
4's two rules leave that kills an innocent to save others is beaten by one they leave that does not (as
`Lex.Defences` derives above the abuse bound, `sacrifice_rule_superior`), adding the third rule changes nothing. -/
theorem orderL_tRules_eq_v4 (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (permits kills : C.Law → Prop)
    (hdom : ∀ l ∈ ruleBase C (TRulesV4 C I.toLiberties bySurrender irreversible permits), kills l →
      ∃ l' ∈ ruleBase C (TRulesV4 C I.toLiberties bySurrender irreversible permits), ¬ kills l' ∧ C.Superior l' l) :
    OrderL C I t (TRules C I.toLiberties bySurrender irreversible permits kills) =
      OrderL C I t (TRulesV4 C I.toLiberties bySurrender irreversible permits) := by
  rw [tRules_eq_append]
  exact orderL_append_of_dominated I t _ (SacrificeRule C kills) fun l hl hn => by
    obtain ⟨l', hl', h1, h2⟩ := hdom l hl (not_not.1 hn)
    exact ⟨l', hl', h1, h2⟩

/-- **Both rules above the veil bind only where their derivations fail**: if the torture rule is
derived within the paternalism rules and the rule against killing an innocent within the first two rules, the order of
decision with all three rules is version 3's order. -/
theorem orderL_tRules_eq_order (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (permits kills : C.Law → Prop)
    (hdom : ∀ l ∈ ruleBase C [PaternalismRules C I.toLiberties bySurrender irreversible], permits l →
      ∃ l' ∈ ruleBase C [PaternalismRules C I.toLiberties bySurrender irreversible], ¬ permits l' ∧ C.Superior l' l)
    (hdomK : ∀ l ∈ ruleBase C (TRulesV4 C I.toLiberties bySurrender irreversible permits), kills l →
      ∃ l' ∈ ruleBase C (TRulesV4 C I.toLiberties bySurrender irreversible permits), ¬ kills l' ∧ C.Superior l' l) :
    OrderL C I t (TRules C I.toLiberties bySurrender irreversible permits kills) =
      Order C I t bySurrender irreversible := by
  rw [orderL_tRules_eq_v4 I t bySurrender irreversible permits kills hdomK,
    orderL_tRulesV4_eq_order I t bySurrender irreversible permits hdom]

/-- **All three rules bind when they can**: where some feasible law meets the paternalism rules, never permits torture
and never kills an innocent to save others, every law the order admits does too. -/
theorem orderL_tRules_mem {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {permits kills : C.Law → Prop} {l : C.Law}
    (h : l ∈ OrderL C I t (TRules C I.toLiberties bySurrender irreversible permits kills))
    (hex : ∃ l' ∈ C.feasible, l' ∈ PaternalismRules C I.toLiberties bySurrender irreversible ∧ ¬ permits l' ∧
      ¬ kills l') :
    l ∈ PaternalismRules C I.toLiberties bySurrender irreversible ∧ ¬ permits l ∧ ¬ kills l := by
  obtain ⟨l', hl', h1, h2, h3⟩ := hex
  have hall := orderL_mem_rules h ⟨l', hl', fun R hR => by
    simp only [TRules, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3⟩
  exact ⟨hall _ (by simp [TRules]), hall (TortureRule C permits) (by simp [TRules]),
    hall (SacrificeRule C kills) (by simp [TRules])⟩

/-- **A rule above the contract changes nothing where it is derived** (from `Lex.PersonalRights`). If every feasible law
outside `S` is beaten by a feasible law in `S`, then a law is justified within `S` exactly when it is justified and in
`S`. So stating the derived prohibition as absolute (a priority rule) binds only in the worlds where the derivation
fails. -/
theorem justifiedWithin_iff_of_dominated {S : Set C.Law}
    (hdom : ∀ l ∈ C.feasible, l ∉ S → ∃ l' ∈ C.feasible, l' ∈ S ∧ C.Superior l' l) {l : C.Law} :
    C.JustifiedWithin S l ↔ C.Justified l ∧ l ∈ S := by
  constructor
  · rintro ⟨hf, hS, hno⟩
    refine ⟨⟨hf, fun l' hl' hsup => ?_⟩, hS⟩
    by_cases h' : l' ∈ S
    · exact hno l' hl' h' hsup
    · obtain ⟨l'', hl'', hS'', hsup''⟩ := hdom l' hl' h'
      exact hno l'' hl'' hS'' (superior_trans hsup'' hsup)
  · rintro ⟨hj, hS⟩
    exact justifiedWithin_of_justified hj hS

/-- **A law the contract rejects is void, whatever majority adopts it** (Article 61; 002.42(c)). A law to which a
feasible law meeting the paternalism rules is Pareto-better is not admitted by the order of decision, and so not by step 6: a
vote-trading package that leaves every being worse off (Riker–Brams) cannot become law, however it was assembled. -/
theorem not_mem_order_of_better {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hR : l' ∈ C.PaternalismRules I.toLiberties bySurrender irreversible) (hpb : C.ParetoBetter l' l) :
    l ∉ C.Order I t bySurrender irreversible := by
  intro h
  have hf : C.JustifiedFallback (C.PaternalismRules I.toLiberties bySurrender irreversible) l :=
    Contract.stepFloor_subset I t _ h
  exact (hf.1 ⟨l', hR, hl'⟩).2.2 l' hl' hR (Contract.superior_of_paretoBetter hpb)

/-- The same at step 6: such a law is not among the laws the legislature can pick. -/
theorem not_mem_decision_of_better {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {task : C.Task} {j : C.Level}
    {E : Finset W.Being} {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hR : l' ∈ C.PaternalismRules I.toLiberties bySurrender irreversible) (hpb : C.ParetoBetter l' l) :
    l ∉ C.Decision I t bySurrender irreversible task j E :=
  fun h => not_mem_order_of_better hl' hR hpb (Contract.decision_subset I t bySurrender irreversible task j E h)

/-! ## Deep losses: banded moves (from `Lex.PersonalRights`) -/

section Slopes

/-- **Secants from a point fall** (concavity). For a concave `φ`, the slope of the secant from `a` to `y` is at most
the slope of the secant from `a` to `x` whenever `x ≤ y` (both different from `a`). -/
theorem secant_anti {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {a x y : ℝ} (hxa : x ≠ a) (hya : y ≠ a)
    (hxy : x ≤ y) : (φ y - φ a) / (y - a) ≤ (φ x - φ a) / (x - a) := by
  have h := hφ.neg.secant_mono (Set.mem_univ a) (Set.mem_univ x) (Set.mem_univ y) hxa hya hxy
  simp only [Pi.neg_apply] at h
  have e1 : (-φ x - -φ a) / (x - a) = -((φ x - φ a) / (x - a)) := by ring
  have e2 : (-φ y - -φ a) / (y - a) = -((φ y - φ a) / (y - a)) := by ring
  rw [e1, e2] at h
  linarith

/-- The slope of a secant does not depend on the order of its two ends. -/
theorem slope_swap (φ : ℝ → ℝ) (u v : ℝ) : (φ u - φ v) / (u - v) = (φ v - φ u) / (v - u) := by
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

/-- The slope of the chord of `φ` over the band `[lo, hi]`. -/
noncomputable def chordSlope (φ : ℝ → ℝ) (lo hi : ℝ) : ℝ := (φ hi - φ lo) / (hi - lo)

/-- An increasing chooser's chord slope is not negative. -/
theorem chordSlope_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) {lo hi : ℝ} (hlh : lo < hi) : 0 ≤ chordSlope φ lo hi :=
  div_nonneg (sub_nonneg.2 (hφ.1 hlh.le)) (sub_pos.2 hlh).le

/-- **A deep loss costs at least the chord rate.** For a concave `φ` and a band `[lo, hi]`, a loss that falls from
`q ≤ hi` to `p ≤ lo` costs, per unit, at least the slope of the chord over the band. -/
theorem chord_le_loss {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {lo hi p q : ℝ} (hlh : lo < hi) (hpq : p < q)
    (hp : p ≤ lo) (hq : q ≤ hi) : chordSlope φ lo hi * (q - p) ≤ φ q - φ p := by
  have h1 : (φ hi - φ p) / (hi - p) ≤ (φ q - φ p) / (q - p) :=
    secant_anti hφ (a := p) (x := q) (y := hi) hpq.ne' (by linarith : p < hi).ne' hq
  have h2 : (φ lo - φ hi) / (lo - hi) ≤ (φ p - φ hi) / (p - hi) :=
    secant_anti hφ (a := hi) (x := p) (y := lo) (by linarith : p < hi).ne hlh.ne hp
  rw [slope_swap φ lo hi, slope_swap φ p hi] at h2
  have h3 : chordSlope φ lo hi ≤ (φ q - φ p) / (q - p) := h2.trans h1
  exact (le_div_iff₀ (sub_pos.2 hpq)).1 h3

/-- **A high gain is worth at most the chord rate.** For a concave `φ` and a band `[lo, hi]`, a gain that rises from
`p ≥ lo` to `q ≥ hi` is worth, per unit, at most the slope of the chord over the band. -/
theorem gain_le_chord {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {lo hi p q : ℝ} (hlh : lo < hi) (hpq : p < q)
    (hp : lo ≤ p) (hq : hi ≤ q) : φ q - φ p ≤ chordSlope φ lo hi * (q - p) := by
  have h1 : (φ p - φ q) / (p - q) ≤ (φ lo - φ q) / (lo - q) :=
    secant_anti hφ (a := q) (x := lo) (y := p) (by linarith : lo < q).ne hpq.ne hp
  have h2 : (φ q - φ lo) / (q - lo) ≤ (φ hi - φ lo) / (hi - lo) :=
    secant_anti hφ (a := lo) (x := hi) (y := q) hlh.ne' (by linarith : lo < q).ne' hq
  rw [slope_swap φ p q, slope_swap φ lo q] at h1
  have h3 : (φ q - φ p) / (q - p) ≤ chordSlope φ lo hi := h1.trans h2
  exact (div_le_iff₀ (sub_pos.2 hpq)).1 h3
end Slopes

section Banded

open Classical

/-- **A banded move** (deep losses, high gains). Moving from `l'` to `l`, every loss falls to `lo` or below from no
higher than `hi`, and every gain rises to `hi` or above from no lower than `lo`. With `lo = hi` this is the core's
regressive move (`Contract.Regressive`); with `lo < hi` the loss and gain intervals may overlap, as long as each loss
goes at least as deep as the band and each gain reaches at least as high. The acts a dignity clause bans (killing,
torture, enslavement) impose such deep losses: deeper than any harm their honest use prevents, per being. -/
def Banded (C : Contract W) (l l' : C.Law) (lo hi : ℝ) : Prop :=
  ∀ s b, (C.welfare l s b < C.welfare l' s b → C.welfare l s b ≤ lo ∧ C.welfare l' s b ≤ hi) ∧
    (C.welfare l' s b < C.welfare l s b → lo ≤ C.welfare l' s b ∧ hi ≤ C.welfare l s b)

/-- One position of a banded move: every chooser's change of value is at most its chord slope times the change of
welfare. -/
theorem banded_step {φ : ℝ → ℝ} (hφ : Chooser φ) {lo hi x x' : ℝ} (hlh : lo < hi)
    (hloss : x < x' → x ≤ lo ∧ x' ≤ hi) (hgain : x' < x → lo ≤ x' ∧ hi ≤ x) :
    φ x - φ x' ≤ chordSlope φ lo hi * (x - x') := by
  rcases lt_trichotomy x x' with h | h | h
  · obtain ⟨h1, h2⟩ := hloss h
    have := chord_le_loss hφ.2 hlh h h1 h2
    nlinarith
  · subst h; simp
  · obtain ⟨h1, h2⟩ := hgain h
    exact gain_le_chord hφ.2 hlh h h1 h2

/-- Under a banded move every chooser's value difference is at most its (nonnegative) chord slope times the
utilitarian's net gain. -/
theorem value_sub_le_of_banded {l l' : C.Law} {lo hi : ℝ} (hB : Banded C l l' lo hi) (hlh : lo < hi) {φ : ℝ → ℝ}
    (hφ : Chooser φ) (T : ℕ) :
    C.value T φ l - C.value T φ l' ≤ chordSlope φ lo hi * Contract.netGain C l l' T := by
  unfold Contract.value Contract.netGain
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have h := banded_step hφ hlh (hB s b).1 (hB s b).2
  have hw := (Contract.weight_pos s b).le
  calc C.prob s * C.chance b * φ (C.welfare l s b) - C.prob s * C.chance b * φ (C.welfare l' s b)
      = C.prob s * C.chance b * (φ (C.welfare l s b) - φ (C.welfare l' s b)) := by ring
    _ ≤ C.prob s * C.chance b * (chordSlope φ lo hi * (C.welfare l s b - C.welfare l' s b)) :=
        mul_le_mul_of_nonneg_left h hw
    _ = chordSlope φ lo hi * (C.prob s * C.chance b * (C.welfare l s b - C.welfare l' s b)) := by ring

/-- **Every chooser follows the utilitarian on a banded move.** If moving from `l'` to `l` is banded and its
veil-weighted net gain is eventually not positive, every chooser weakly prefers `l'`. -/
theorem prefers_of_banded {l l' : C.Law} {lo hi : ℝ} (hB : Banded C l l' lo hi) (hlh : lo < hi)
    (hnet : ∀ᶠ T in atTop, Contract.netGain C l l' T ≤ 0) : C.Prefers l' l := by
  refine hnet.mono fun T hT φ hφ => ?_
  have h1 := value_sub_le_of_banded hB hlh hφ T
  have hk := chordSlope_nonneg hφ hlh
  nlinarith [mul_nonneg hk (neg_nonneg.2 hT)]

/-- **Deep losses decide for every chooser.** If moving from `l'` to `l` is banded and the utilitarian's net gain of
`l` is eventually negative, `l'` is superior to `l` (every chooser weakly, the utilitarian strictly). -/
theorem superior_of_banded {l l' : C.Law} {lo hi : ℝ} (hB : Banded C l l' lo hi) (hlh : lo < hi)
    (hnet : ∀ᶠ T in atTop, Contract.netGain C l l' T < 0) : C.Superior l' l :=
  ⟨prefers_of_banded hB hlh (hnet.mono fun _ h => h.le), id, chooser_id, hnet.mono fun T hT => by
    have := Contract.value_id_sub (C := C) l l' T
    linarith⟩

/-- **A banded law whose net gain is negative is not justified** (every chooser). -/
theorem not_justified_of_banded {l l' : C.Law} {lo hi : ℝ} (hl' : l' ∈ C.feasible) (hB : Banded C l l' lo hi)
    (hlh : lo < hi) (hnet : ∀ᶠ T in atTop, Contract.netGain C l l' T < 0) : ¬ C.Justified l :=
  fun hj => hj.2 l' hl' (superior_of_banded hB hlh hnet)

/-- The net gain changes sign when the laws are swapped. -/
theorem netGain_swap (l l' : C.Law) (T : ℕ) : Contract.netGain C l l' T = - Contract.netGain C l' l T := by
  unfold Contract.netGain
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **The net gain of two laws that differ on a finite group** is, over every long enough horizon, the
probability-weighted sum over the states of the group's chance-weighted welfare differences. -/
theorem netGain_eq_group {l l' : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) :
    ∀ᶠ T in atTop, Contract.netGain C l l' T =
      ∑ s ∈ C.states, C.prob s * ∑ b ∈ G, C.chance b * (C.welfare l s b - C.welfare l' s b) := by
  refine (Contract.eventually_value_sub G hout id).mono fun T hT => ?_
  rw [← Contract.value_id_sub, hT]
  unfold Contract.delta
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by simp only [id]; ring

/-- Every actor's chance of being bad is at most the total weight of the states, which is therefore positive. -/
theorem mass_pos_of_actor {o : W.Being} (ho : W.actor o) : 0 < Contract.mass C :=
  lt_of_lt_of_le (Contract.pBad_pos (C := C) ho)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => (C.prob_pos s).le)

/-- An actor's chance of being bad is at most the total weight of the states. -/
theorem pBad_le_mass (o : W.Being) : Contract.pBad C o ≤ Contract.mass C :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => (C.prob_pos s).le
end Banded

/-! ## Regressive moves are banded at one level -/

/-- **A regressive move is a banded move with `lo = hi`** (for Lex.PersonalRights: `Banded` widens
`Regressive`). -/
theorem regressive_iff_banded {l l' : C.Law} {m : ℝ} : Regressive C l l' m ↔ Banded C l l' m m := by
  constructor
  · intro h s b
    have hs := h s b
    refine ⟨fun hlt => ⟨?_, hs.2 hlt⟩, fun hlt => ⟨hs.1 hlt, ?_⟩⟩
    · linarith [hs.2 hlt]
    · linarith [hs.1 hlt]
  · intro h s b
    exact ⟨fun hlt => ((h s b).2 hlt).1, fun hlt => ((h s b).1 hlt).2⟩

/-- **A progressive change** (an alias of `Regressive`, read the other way; for Lex.Simplicity): moving from `l`
to `l'` gives only to positions at or below `m` and takes only from positions at or above `m`, exactly when going back
from `l'` to `l` is regressive at `m`. -/
abbrev ProgressiveChange (C : Contract W) (l l' : C.Law) (m : ℝ) : Prop := Regressive C l l' m

/-! ## Certainty equivalents and full insurance

One Jensen step behind three results: a being given its expected welfare for certain, the others no worse off
(Lex.Sanctions' `selfReport_superior`, the insurance argument), full insurance for every being (`Lex.Torts`'
`full_insurance_superior`), and insurance at one's own fair price over a group (`Fair`, a case of the stop-loss
`Cut`: `Fair.toCut`). -/

/-- **Insurance behind the veil, one being** (from `Lex.Torts`' `ex_le_of_mean_floor`): if `l'` gives `b`, in every
state, at least what it can expect on average under `l`, every chooser finds `b` no worse off under `l'`. -/
theorem expect_le_of_mean_floor {l l' : C.Law} {b : W.Being} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : ∀ s, (∑ t ∈ C.states, C.prob t * C.welfare l t b) / mass C ≤ C.welfare l' s b) :
    C.expect φ l b ≤ C.expect φ l' b := by
  unfold Contract.expect
  refine (jensen_states hφ.2 fun s => C.welfare l s b).trans ?_
  unfold mass
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h s)) (C.prob_pos s).le

/-- Being by being: the being `o` given its certainty equivalent, every other being no worse off. -/
theorem expect_le_of_certain {l l' : C.Law} {o : W.Being}
    (ho : ∀ s, C.welfare l' s o = (∑ s' ∈ C.states, C.prob s' * C.welfare l s' o) / mass C)
    (hrest : ∀ s b, b ≠ o → C.welfare l s b ≤ C.welfare l' s b) :
    ∀ φ, Chooser φ → ∀ b, C.expect φ l b ≤ C.expect φ l' b := by
  intro φ hφ b
  by_cases hb : b = o
  · rw [hb]
    exact expect_le_of_mean_floor hφ fun s => (ho s).ge
  · unfold Contract.expect
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hrest s b hb)) (C.prob_pos s).le

/-- **A certainty equivalent behind the veil** (for Lex.Sanctions: Jensen with `superior_of_expect`).
If `l'` gives the being `o`, in every state, its expected welfare under `l`, and no other being is worse off in any
state, every chooser weakly prefers `l'`. -/
theorem prefers_of_certain {l l' : C.Law} {o : W.Being}
    (ho : ∀ s, C.welfare l' s o = (∑ s' ∈ C.states, C.prob s' * C.welfare l s' o) / mass C)
    (hrest : ∀ s b, b ≠ o → C.welfare l s b ≤ C.welfare l' s b) : C.Prefers l' l :=
  prefers_of_expect (expect_le_of_certain ho hrest)

/-- **A certainty equivalent with a gain to others is superior** (every chooser weakly, the utilitarian strictly):
as `prefers_of_certain`, and some other being is strictly better off somewhere (self-reporting: enforcement
spared). -/
theorem superior_of_certain {l l' : C.Law} {o : W.Being}
    (ho : ∀ s, C.welfare l' s o = (∑ s' ∈ C.states, C.prob s' * C.welfare l s' o) / mass C)
    (hrest : ∀ s b, b ≠ o → C.welfare l s b ≤ C.welfare l' s b)
    (hgain : ∃ s b, b ≠ o ∧ C.welfare l s b < C.welfare l' s b) : C.Superior l' l := by
  refine superior_of_expect (expect_le_of_certain ho hrest) ?_
  obtain ⟨s, b, hb, hlt⟩ := hgain
  refine ⟨b, ?_⟩
  unfold Contract.expect
  exact Finset.sum_lt_sum (fun s' _ => mul_le_mul_of_nonneg_left (hrest s' b hb) (C.prob_pos s').le)
    ⟨s, C.mem_states s, mul_lt_mul_of_pos_left hlt (C.prob_pos s)⟩

/-- **A certainty equivalent that removes a risk is superior** (every chooser weakly; the cautious chooser
`min (·, m)` strictly, `m` the certainty equivalent): as `prefers_of_certain`, and `o` fell below its certainty
equivalent in some state. -/
theorem superior_of_certain_risk {l l' : C.Law} {o : W.Being}
    (ho : ∀ s, C.welfare l' s o = (∑ s' ∈ C.states, C.prob s' * C.welfare l s' o) / mass C)
    (hrest : ∀ s b, b ≠ o → C.welfare l s b ≤ C.welfare l' s b) {s0 : C.State}
    (h0 : C.welfare l s0 o < C.welfare l' s0 o) : C.Superior l' l := by
  have hconst : ∀ s, C.welfare l' s o = C.welfare l' s0 o := fun s => by rw [ho s, ho s0]
  refine superior_of_expect' (expect_le_of_certain ho hrest) (chooser_min (C.welfare l' s0 o)) (b0 := o) ?_
  unfold Contract.expect
  refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
    ⟨s0, C.mem_states s0, mul_lt_mul_of_pos_left ?_ (C.prob_pos s0)⟩
  · rw [hconst s]
    dsimp only
    rw [min_self]
    exact min_le_right _ _
  · dsimp only
    rw [min_self, min_eq_left h0.le]
    exact h0

/-- **Full insurance is superior (every chooser)** (from `Lex.Torts`' `full_insurance_superior`, now the
every-being case of the certainty equivalent). If a law `l'` gives every being, in every state, exactly what it can
expect under `l`, and some being bears risk under `l` (in some state it gets less than its expectation), then `l'` is
superior to `l`. -/
theorem superior_of_fullInsurance {l l' : C.Law}
    (h : ∀ s b, C.welfare l' s b = (∑ t ∈ C.states, C.prob t * C.welfare l t b) / mass C)
    {s0 : C.State} {b0 : W.Being} (h0 : C.welfare l s0 b0 < C.welfare l' s0 b0) : C.Superior l' l := by
  have hconst : ∀ s, C.welfare l' s b0 = C.welfare l' s0 b0 := fun s => by rw [h s b0, h s0 b0]
  refine superior_of_expect' (fun φ hφ b => expect_le_of_mean_floor hφ fun s => (h s b).ge)
    (chooser_min (C.welfare l' s0 b0)) (b0 := b0) ?_
  unfold Contract.expect
  refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
    ⟨s0, C.mem_states s0, mul_lt_mul_of_pos_left ?_ (C.prob_pos s0)⟩
  · rw [hconst s]
    dsimp only
    rw [min_self]
    exact min_le_right _ _
  · dsimp only
    rw [min_self, min_eq_left h0.le]
    exact h0

/-! ## Step 6 as a head count among voters of equal standing (for Lex.Organs) -/

open Classical in
/-- **The margin as a head count**: among voters of equal chance `w0`, the standing-weighted margin of step 6 is `w0`
times the number of voters who expect more under `l` less the number who expect more under `l'`. -/
theorem margin_eq_count {V : Finset W.Being} {w0 : ℝ} (hV : ∀ b ∈ V, C.chance b = w0) (l l' : C.Law) :
    margin C V l l' = w0 * (((V.filter fun b => C.expWelfare l' b < C.expWelfare l b).card : ℝ) -
      (V.filter fun b => C.expWelfare l b < C.expWelfare l' b).card) := by
  unfold margin
  rw [Finset.sum_congr rfl fun b hb => hV b (Finset.mem_filter.1 hb).1,
    Finset.sum_congr rfl fun b hb => hV b (Finset.mem_filter.1 hb).1]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

open Classical in
/-- **A positive margin is a head-count majority** among voters of equal standing. -/
theorem margin_pos_iff_count {V : Finset W.Being} {w0 : ℝ} (hw0 : 0 < w0) (hV : ∀ b ∈ V, C.chance b = w0)
    (l l' : C.Law) :
    0 < margin C V l l' ↔ (V.filter fun b => C.expWelfare l b < C.expWelfare l' b).card <
      (V.filter fun b => C.expWelfare l' b < C.expWelfare l b).card := by
  rw [margin_eq_count hV]
  constructor
  · intro h
    have h2 := pos_of_mul_pos_right h hw0.le
    exact_mod_cast sub_pos.1 h2
  · intro h
    exact mul_pos hw0 (sub_pos.2 (by exact_mod_cast h))

/-- Counting the voters of a finite set through its subtype. -/
theorem card_filter_univ_coe {α : Type*} (V : Finset α) (p : α → Prop) [DecidablePred p] :
    ((Finset.univ : Finset V).filter fun i => p i.1).card = (V.filter p).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp [Finset.mem_map, Finset.mem_filter, and_comm]

/-- **Head-count majority is step 6's margin** (for Lex.Organs): among voters of equal standing, integer
utilities that order the laws as the voters' expected welfare does give a head-count majority (`Beats`) for `l` over
`l'` exactly when the standing-weighted margin of `l` over `l'` is positive. -/
theorem beats_iff_margin_pos {V : Finset W.Being} {w0 : ℝ} (hw0 : 0 < w0) (hV : ∀ b ∈ V, C.chance b = w0)
    (u : V → C.Law → ℤ) (hu : ∀ (i : V) (x y : C.Law), u i x < u i y ↔ C.expWelfare x i.1 < C.expWelfare y i.1)
    (l l' : C.Law) : Beats u l l' ↔ 0 < margin C V l l' := by
  classical
  rw [margin_pos_iff_count hw0 hV, Beats,
    Finset.filter_congr (s := Finset.univ) (q := fun i : V => C.expWelfare l i.1 < C.expWelfare l' i.1)
      (fun i _ => hu i l l'),
    Finset.filter_congr (s := Finset.univ) (q := fun i : V => C.expWelfare l' i.1 < C.expWelfare l i.1)
      (fun i _ => hu i l' l),
    card_filter_univ_coe V (fun b => C.expWelfare l b < C.expWelfare l' b),
    card_filter_univ_coe V (fun b => C.expWelfare l' b < C.expWelfare l b)]

/-! ## The smallest able level -/

/-- **The smallest able level exists**: if "smaller" is well founded on the levels and some level is capable of the
task, some level decides it (`Decides`: capable, and no smaller level is). -/
theorem exists_decides (hwf : WellFounded C.smaller) (V : Levels C) (task : C.Task)
    (h : ∃ j, Capable C V.move V.can j task) : ∃ j, Decides C V task j := by
  obtain ⟨j, hj, hmin⟩ := hwf.has_min {j | Capable C V.move V.can j task} h
  exact ⟨j, hj, fun k hk hcap => hmin k hcap hk⟩

/-- With finitely many levels, "smaller" is well founded (it is irreflexive and, being a reach relation, its
transitive closure is irreflexive whenever it is transitive). -/
theorem wellFounded_smaller_of_finite [Finite C.Level] (htrans : ∀ i j k, C.smaller i j → C.smaller j k → C.smaller i k) :
    WellFounded C.smaller := by
  have : IsTrans C.Level C.smaller := ⟨htrans⟩
  have : Std.Irrefl C.smaller := ⟨C.smaller_irrefl⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-! ## Waste, stop-loss cuts, sure totals and two-action choices (from `Lex.Insolvency`) -/

section Insolvency


/-- The weights of the states are not negative. -/
theorem prob_nonneg' : ∀ s ∈ C.states, 0 ≤ C.prob s := fun s _ => (C.prob_pos s).le

/-- **Equalizing helps every chooser, state by state, with the others no worse off.** Within a set of beings
`U ⊇ G`: if `y` gives every member of `G` (all of the same chance `w0`) the level `m`, at least the mean of `x` over
`G`, and gives every being outside `G` at least what `x` gives it, every chooser values `y` at least as much as `x`. -/
theorem state_le_of_equalize_ge {G U : Finset W.Being} (hGU : G ⊆ U) {φ : ℝ → ℝ} (hφ : Chooser φ) {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) {x y : W.Being → ℝ} {m : ℝ} (heq : ∀ b ∈ G, y b = m)
    (hmean : ∑ b ∈ G, x b ≤ G.card * m) (hout : ∀ b, b ∉ G → x b ≤ y b) :
    ∑ b ∈ U, C.chance b * φ (x b) ≤ ∑ b ∈ U, C.chance b * φ (y b) := by
  classical
  have h1 := Contract.state_le_of_equalize (C := C) hGU hφ hch (x := x)
    (y := fun b => if b ∈ G then y b else x b) (m := m) (fun b hb => by simp only [hb, ite_true]; exact heq b hb)
    hmean (fun b hb => by simp only [hb, ite_false])
  refine h1.trans (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hφ.1 ?_) (C.chance_pos b).le)
  by_cases hb : b ∈ G
  · simp only [hb, ite_true, le_refl]
  · simp only [hb, ite_false]
    exact hout b hb

/-- **Equalizing a group, the others no worse off, is weakly preferred by every chooser.** If the members of `G` have
equal chances, `l'` gives each of them, in each state `s`, the level `m s`, which is at least their mean welfare under
`l`, and every other being fares at least as well as under `l`, every chooser weakly prefers `l'`. -/
theorem prefers_of_equalize_ge {G : Finset W.Being} {l l' : C.Law} {m : C.State → ℝ} {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) (heq : ∀ s, ∀ b ∈ G, C.welfare l' s b = m s)
    (hmean : ∀ s, ∑ b ∈ G, C.welfare l s b ≤ G.card * m s)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) : C.Prefers l' l :=
  (Filter.eventually_ge_atTop (G.sup W.gen)).mono fun T hT φ hφ => by
    rw [value_eq_states, value_eq_states]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (state_le_of_equalize_ge (subset_upto hT) hφ hch (heq s) (hmean s) (hout s)) (C.prob_pos s).le

/-- **Equalizing a group is superior** (every chooser weakly; the maximin-type chooser `min (·, m s₀)` strictly), the
others no worse off. As `prefers_of_equalize_ge`, and in some state `s₀` some member of `G` was below the common
level `m s₀`. -/
theorem superior_of_equalize_ge {G : Finset W.Being} {l l' : C.Law} {m : C.State → ℝ} {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) (heq : ∀ s, ∀ b ∈ G, C.welfare l' s b = m s)
    (hmean : ∀ s, ∑ b ∈ G, C.welfare l s b ≤ G.card * m s)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hstrict : ∃ s₀, ∃ b₀ ∈ G, C.welfare l s₀ b₀ < m s₀) : C.Superior l' l := by
  obtain ⟨s₀, b₀, hb₀, hlt⟩ := hstrict
  refine ⟨prefers_of_equalize_ge hch heq hmean hout, fun x => min x (m s₀), chooser_min _, ?_⟩
  refine (Filter.eventually_ge_atTop (G.sup W.gen)).mono fun T hT => ?_
  have hU := subset_upto hT
  rw [value_eq_states, value_eq_states]
  refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left
    (state_le_of_equalize_ge hU (chooser_min _) hch (heq s) (hmean s) (hout s)) (C.prob_pos s).le)
    ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le) ⟨b₀, hU hb₀, ?_⟩
  · show min (C.welfare l s₀ b) (m s₀) ≤ min (C.welfare l' s₀ b) (m s₀)
    by_cases hbG : b ∈ G
    · rw [heq s₀ b hbG, min_self]
      exact min_le_right _ _
    · exact min_le_min_right _ (hout s₀ b hbG)
  · refine mul_lt_mul_of_pos_left ?_ (C.chance_pos b₀)
    show min (C.welfare l s₀ b₀) (m s₀) < min (C.welfare l' s₀ b₀) (m s₀)
    rw [heq s₀ b₀ hb₀, min_self, min_eq_left hlt.le]
    exact hlt

/-- **Premise shape: a cut.** Under `lF` every being `b` of the group `D` gets at least its floor `t b` in every
state; it gets more than under `lN` only in states where `lF` leaves it exactly at the floor; on average over the
states it gets at least what `lN` gives it (the cut is paid for at a fair price, out of the better states); and every
being outside `D` fares as under `lN` (its creditors, who price the cut and spread it over many loans, get the same
sure return). This is a stop-loss cover: insurance of the worst outcomes at a fair premium. -/
structure Cut (C : Contract W) (D : Finset W.Being) (lN lF : C.Law) (t : W.Being → ℝ) : Prop where
  floor : ∀ s, ∀ b ∈ D, t b ≤ C.welfare lF s b
  only_at_floor : ∀ s, ∀ b ∈ D, C.welfare lN s b < C.welfare lF s b → C.welfare lF s b = t b
  mean : ∀ b ∈ D, ∑ s ∈ C.states, C.prob s * C.welfare lN s b ≤ ∑ s ∈ C.states, C.prob s * C.welfare lF s b
  others : ∀ s b, b ∉ D → C.welfare lF s b = C.welfare lN s b

variable {D : Finset W.Being} {lN lF : C.Law} {t : W.Being → ℝ}

/-- Under a cut every chooser finds every being no worse off (the core's `cut_le`, being by being). -/
theorem Cut.expect_le (h : Cut C D lN lF t) {φ : ℝ → ℝ} (hφ : Chooser φ) (b : W.Being) :
    C.expect φ lN b ≤ C.expect φ lF b := by
  by_cases hb : b ∈ D
  · rw [expect_eq_lot, expect_eq_lot]
    exact cut_le prob_nonneg' hφ (t := t b) (fun s _ => h.floor s b hb) (fun s _ hs => h.only_at_floor s b hb hs)
      (h.mean b hb)
  · exact le_of_eq (Finset.sum_congr rfl fun s _ => by rw [h.others s b hb])

/-- **A cut is weakly preferred by every chooser.** -/
theorem Cut.prefers (h : Cut C D lN lF t) : C.Prefers lF lN :=
  prefers_of_expect fun _ hφ b => h.expect_le hφ b

/-- **A cut that binds somewhere is superior** (every chooser weakly; the cautious chooser `min (·, t b₀)`
strictly): some being of the group falls below its floor under `lN` in some state. -/
theorem Cut.superior (h : Cut C D lN lF t) {b₀ : W.Being} (hb₀ : b₀ ∈ D) {s₀ : C.State}
    (hs₀ : C.welfare lN s₀ b₀ < t b₀) : C.Superior lF lN := by
  refine superior_of_expect' (fun _ hφ b => h.expect_le hφ b) (chooser_min (t b₀)) (b0 := b₀) ?_
  rw [expect_eq_lot, expect_eq_lot]
  exact cut_lt_min prob_nonneg' (fun s _ => h.floor s b₀ hb₀) ⟨s₀, C.mem_states s₀, C.prob_pos s₀, hs₀⟩

/-- **A cut with a gain in mean is superior for the utilitarian too** (every chooser weakly, the utilitarian
strictly): some being of the group can expect strictly more under `lF` (for instance because the cut also spares it
suffering, or the creditors charge less than the fair price). -/
theorem Cut.superior_util (h : Cut C D lN lF t) {b₀ : W.Being}
    (hlt : ∑ s ∈ C.states, C.prob s * C.welfare lN s b₀ < ∑ s ∈ C.states, C.prob s * C.welfare lF s b₀) :
    C.Superior lF lN :=
  superior_of_expect' (fun _ hφ b => h.expect_le hφ b) chooser_id (b0 := b₀) hlt

/-- **A law without the cut is not justified** where the cut is feasible and binds somewhere. -/
theorem Cut.not_justified (h : Cut C D lN lF t) {b₀ : W.Being} (hb₀ : b₀ ∈ D) {s₀ : C.State}
    (hs₀ : C.welfare lN s₀ b₀ < t b₀) (hf : lF ∈ C.feasible) : ¬ C.Justified lN :=
  not_justified_of_superior hf (h.superior hb₀ hs₀)

/-- **Premise shape: waste.** The laws `l` and `l'` give the beings outside the group `G` no more under `l`; they
give `G` no more in total under `l` in any state, and strictly less in some state. -/
structure Waste (C : Contract W) (G : Finset W.Being) (l l' : C.Law) : Prop where
  out : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b
  le : ∀ s, total C G l s ≤ total C G l' s
  lt : ∃ s, total C G l s < total C G l' s

/-- **Waste is rejected where transfers can share out the gain (every chooser).** Under the one transfers premise for
`G` (in credit markets: the price and the terms of credit move value among debtor and creditors), a law that wastes
is not justified when the law it wastes against is feasible: that law with the gain shared out is better for some
being and worse for none (the core's `not_justified_of_redistribution`). -/
theorem Waste.not_justified {G : Finset W.Being} {l l' : C.Law} (h : Waste C G l l') (hT : Transfers C G)
    (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  not_justified_of_redistribution (Contract.Transfers.redistributable hT hf) h.out h.le h.lt

/-- **Without transfers, waste is still rejected by the utilitarian (utilitarian only).** If the members of `G` have
equal chances, the utilitarian strictly prefers the law that does not waste, over every long enough horizon. Model TN
(`Models.transfers_needed`) shows that a cautious chooser may disagree, so this is all the veil gives without
transfers. -/
theorem Waste.util_lt {G : Finset W.Being} {l l' : C.Law} {w0 : ℝ} (h : Waste C G l l')
    (hch : ∀ b ∈ G, C.chance b = w0) : ∀ᶠ T in atTop, C.value T id l < C.value T id l' := by
  classical
  obtain ⟨s₀, hs₀⟩ := h.lt
  have hG : G.Nonempty := by
    rcases G.eq_empty_or_nonempty with he | hne
    · simp [total, he] at hs₀
    · exact hne
  obtain ⟨b1, hb1⟩ := hG
  have hw0 : 0 < w0 := hch b1 hb1 ▸ C.chance_pos b1
  have key : ∀ T, G ⊆ W.upto T → ∀ s, ∑ b ∈ W.upto T, C.chance b * id (C.welfare l s b) +
      w0 * (total C G l' s - total C G l s) ≤ ∑ b ∈ W.upto T, C.chance b * id (C.welfare l' s b) := by
    intro T hT s
    rw [← Finset.sum_sdiff hT (f := fun b => C.chance b * id (C.welfare l s b)),
      ← Finset.sum_sdiff hT (f := fun b => C.chance b * id (C.welfare l' s b))]
    have h1 : ∑ b ∈ W.upto T \ G, C.chance b * id (C.welfare l s b) ≤
        ∑ b ∈ W.upto T \ G, C.chance b * id (C.welfare l' s b) :=
      Finset.sum_le_sum fun b hb =>
        mul_le_mul_of_nonneg_left (h.out s b (Finset.mem_sdiff.1 hb).2) (C.chance_pos b).le
    have h2 : ∀ l'' : C.Law, ∑ b ∈ G, C.chance b * id (C.welfare l'' s b) = w0 * total C G l'' s := fun l'' => by
      rw [total, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb => by rw [hch b hb]; rfl
    rw [h2 l, h2 l']
    linarith
  refine (Filter.eventually_ge_atTop (G.sup W.gen)).mono fun T hT => ?_
  have hU := subset_upto hT
  rw [value_eq_states, value_eq_states]
  refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
    ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
  · have h1 := key T hU s
    have h2 := mul_nonneg hw0.le (sub_nonneg.2 (h.le s))
    linarith
  · have h1 := key T hU s₀
    have h2 := mul_pos hw0 (sub_pos.2 hs₀)
    linarith

/-- **Without transfers, a law that wastes is never superior to the law it wastes against** (the utilitarian
objects), when the members of the group have equal chances. -/
theorem Waste.not_superior {G : Finset W.Being} {l l' : C.Law} {w0 : ℝ} (h : Waste C G l l')
    (hch : ∀ b ∈ G, C.chance b = w0) : ¬ C.Superior l l' :=
  not_superior_of_lt chooser_id (h.util_lt hch)

/-- **A sure total beats a risky one with a lower mean, given transfers (every chooser).** If `l'` gives the group
`G` the same total `τ` in every state, every being outside `G` at least what `l` gives it, and the mean of `G`'s total
under `l` is below `τ`, then, where budget-balanced transfers within `G` can be added to `l'` (premise R of the core,
which the one transfers premise gives for every feasible law), `l` is not justified: `l'` with transfers that give
each member of `G` a sure share above its mean under `l` is better for every member by every chooser's lights
(a sure floor beats a lower mean, the core's `expect_le_of_floor`), and the utilitarian strictly. -/
theorem not_justified_of_sure {G : Finset W.Being} {l l' : C.Law} {τ : ℝ} (hR : Redistributable C G l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hsure : ∀ s, total C G l' s = τ)
    (hmean : ∑ s ∈ C.states, C.prob s * total C G l s < mass C * τ) : ¬ C.Justified l := by
  classical
  have hst : C.states.Nonempty := by
    rcases C.states.eq_empty_or_nonempty with he | hne
    · exfalso
      simp [he, mass] at hmean
    · exact hne
  have hP : 0 < mass C := Finset.sum_pos (fun s _ => C.prob_pos s) hst
  have hG : G.Nonempty := by
    rcases G.eq_empty_or_nonempty with he | hne
    · exfalso
      obtain ⟨s0, -⟩ := hst
      have hτ : τ = 0 := by rw [← hsure s0]; simp [total, he]
      simp [total, he, hτ] at hmean
    · exact hne
  have hn : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  set M : W.Being → ℝ := fun b => (∑ s ∈ C.states, C.prob s * C.welfare l s b) / mass C with hM
  have hMm : ∀ b, M b * mass C = ∑ s ∈ C.states, C.prob s * C.welfare l s b := fun b =>
    div_mul_cancel₀ _ hP.ne'
  have hsumM : (∑ b ∈ G, M b) * mass C = ∑ s ∈ C.states, C.prob s * total C G l s := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun b _ => hMm b, Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by rw [total, Finset.mul_sum]
  have hA : ∑ b ∈ G, M b < τ := by
    have : (∑ b ∈ G, M b) * mass C < τ * mass C := by rw [hsumM]; linarith
    exact lt_of_mul_lt_mul_right this hP.le
  set δ : ℝ := (τ - ∑ b ∈ G, M b) / G.card with hδ
  have hδpos : 0 < δ := div_pos (by linarith) hn
  have hcardδ : (G.card : ℝ) * δ = τ - ∑ b ∈ G, M b := by rw [hδ]; field_simp
  obtain ⟨l'', hl'', hw⟩ := hR (fun s b => M b + δ - C.welfare l' s b) (by
    intro s
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcardδ]
    have := hsure s
    simp only [total] at this
    rw [this]
    ring)
  have hG'' : ∀ s, ∀ b ∈ G, C.welfare l'' s b = M b + δ := fun s b hb => by
    rw [hw s b]
    simp only [hb, ite_true]
    ring
  have hO'' : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l'' s b := fun s b hb => by
    rw [hw s b]
    simp only [hb, ite_false, add_zero]
    exact hout s b hb
  have hle : ∀ φ, Chooser φ → ∀ b, C.expect φ l b ≤ C.expect φ l'' b := by
    intro φ hφ b
    by_cases hb : b ∈ G
    · refine expect_le_of_floor (x := M b + δ) (fun s => (hG'' s b hb).ge) ?_ hφ
      rw [← hMm b]
      nlinarith
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hO'' s b hb)) (C.prob_pos s).le
  obtain ⟨b0, hb0⟩ := hG
  have hstrict : C.expect id l b0 < C.expect id l'' b0 := by
    have e1 : C.expect id l'' b0 = mass C * (M b0 + δ) := by
      show ∑ s ∈ C.states, C.prob s * id (C.welfare l'' s b0) = mass C * (M b0 + δ)
      rw [mass, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by simp only [id, hG'' s b0 hb0]
    have e2 : C.expect id l b0 = M b0 * mass C := by
      rw [hMm b0]
      rfl
    rw [e1, e2]
    nlinarith
  exact not_justified_of_superior hl'' (superior_of_expect' hle chooser_id hstrict)

/-- **A choice between two actions (I1).** Under `l` in the state `s` the actor `b` can take `a` or `a'`: `a'` pays
it `p` by its own lights, `a` pays `p + g`. -/
structure Choice (C : Contract W) (l : C.Law) (s : C.State) (b : W.Being) (a a' : C.Action) (p g : ℝ) : Prop where
  pay_a : C.payoffIf l s b a = p + g
  pay_a' : C.payoffIf l s b a' = p

variable {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p g : ℝ}

/-- **A self-interested actor takes what pays** (I1): if `a` gains it something over `a'`, it does not take `a'`. -/
theorem Choice.takes (h : Choice C l s b a a' p g) (hb : W.actor b) (hs : C.selfish s b) (hg : 0 < g) :
    C.act l s b ≠ a' :=
  act_ne_of_lt hb hs (a' := a) (by rw [h.pay_a, h.pay_a']; linarith)

/-- **A self-interested actor declines what costs it** (I1): if `a` loses it something against `a'`, it does not take
`a`. -/
theorem Choice.declines (h : Choice C l s b a a' p g) (hb : W.actor b) (hs : C.selfish s b) (hg : g < 0) :
    C.act l s b ≠ a :=
  act_ne_of_lt hb hs (a' := a') (by rw [h.pay_a, h.pay_a']; linarith)
end Insolvency

/-! ## Pools and fair prices (from `Lex.Insurance`) -/

section Pools

/-- A group's value to a chooser, written as one sum over its members and the states. -/
theorem gsum_eq (G : Finset W.Being) (φ : ℝ → ℝ) (l : C.Law) :
    gsum C G φ l = ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * φ (C.welfare l s b) := by
  unfold Contract.gsum Contract.expect
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **Jensen over a group and the states (every chooser).** If `l'` gives every member of `G` the level `v` in every
state, and the veil-weighted shortfall of `G`'s welfare under `l` against `v` (over the members and the states
together) is not positive, every chooser values the group no higher under `l` than under `l'`. Behind the veil one does
not know which member one will be nor which state will come: the two uncertainties are pooled. -/
theorem gsum_le_of_sure {G : Finset W.Being} {l l' : C.Law} {v : ℝ}
    (hsure : ∀ s, ∀ b ∈ G, C.welfare l' s b = v)
    (hmean : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * (C.welfare l s b - v) ≤ 0)
    {φ : ℝ → ℝ} (hφ : Chooser φ) : gsum C G φ l ≤ gsum C G φ l' := by
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ v
  rw [gsum_eq, gsum_eq]
  have h1 : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * φ (C.welfare l s b) ≤
      ∑ b ∈ G, ∑ s ∈ C.states, (C.chance b * C.prob s * φ v +
        k * (C.chance b * C.prob s * (C.welfare l s b - v))) :=
    Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun s _ => by
      have hw : 0 ≤ C.chance b * C.prob s := (mul_pos (C.chance_pos b) (C.prob_pos s)).le
      exact (mul_le_mul_of_nonneg_left (hk (C.welfare l s b)) hw).trans_eq (by ring)
  have h2 : ∑ b ∈ G, ∑ s ∈ C.states, (C.chance b * C.prob s * φ v +
        k * (C.chance b * C.prob s * (C.welfare l s b - v))) =
      ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * φ v +
        k * ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * (C.welfare l s b - v) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have h3 : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * φ v =
      ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * φ (C.welfare l' s b) :=
    Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun s _ => by rw [hsure s b hb]
  have h4 := mul_le_mul_of_nonneg_left hmean hk0
  rw [mul_zero] at h4
  linarith

/-- **Premise shape: a pool at a sure level.** Under `lP` every member of the group `G` gets the level `v` in every
state; the veil-weighted shortfall of `G`'s welfare under `lR` against `v` (over the members and the states) is not
positive, that is, the pool costs the group, on the chance-weighted average, no more than `lR` gives it; every being
outside `G` fares alike under both laws. Community rating at the pooled fair premium against risk rating is the case
in point. -/
structure Pool (C : Contract W) (G : Finset W.Being) (lR lP : C.Law) (v : ℝ) : Prop where
  sure : ∀ s, ∀ b ∈ G, C.welfare lP s b = v
  mean : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * (C.welfare lR s b - v) ≤ 0
  others : ∀ s b, b ∉ G → C.welfare lR s b = C.welfare lP s b

variable {G : Finset W.Being} {lR lP : C.Law} {v : ℝ}

/-- Under a pool every chooser values the group at least as much as under the other law. -/
theorem Pool.gsum_le (h : Pool C G lR lP v) {φ : ℝ → ℝ} (hφ : Chooser φ) : gsum C G φ lR ≤ gsum C G φ lP :=
  gsum_le_of_sure h.sure h.mean hφ

/-- **A pool is weakly preferred by every chooser.** -/
theorem Pool.prefers (h : Pool C G lR lP v) : C.Prefers lP lR :=
  prefers_of_gsum G h.others fun _ hφ => h.gsum_le hφ

/-- **A pool that someone needs is superior** (every chooser weakly; the cautious chooser `min (·, v)` strictly):
under the other law some member of the group falls below the pooled level in some state. -/
theorem Pool.superior (h : Pool C G lR lP v) {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hlow : C.welfare lR s₀ b₀ < v) : C.Superior lP lR := by
  refine superior_of_gsum G h.others (fun _ hφ => h.gsum_le hφ) (chooser_min v) ?_
  rw [gsum_eq, gsum_eq]
  refine Finset.sum_lt_sum (fun b hb => Finset.sum_le_sum fun s _ => ?_) ⟨b₀, hb₀, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (mul_pos (C.chance_pos b) (C.prob_pos s)).le
    show min (C.welfare lR s b) v ≤ min (C.welfare lP s b) v
    rw [h.sure s b hb, min_self]
    exact min_le_right _ _
  · refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (mul_pos (C.chance_pos b₀) (C.prob_pos s)).le
      show min (C.welfare lR s b₀) v ≤ min (C.welfare lP s b₀) v
      rw [h.sure s b₀ hb₀, min_self]
      exact min_le_right _ _
    · refine mul_lt_mul_of_pos_left ?_ (mul_pos (C.chance_pos b₀) (C.prob_pos s₀))
      show min (C.welfare lR s₀ b₀) v < min (C.welfare lP s₀ b₀) v
      rw [h.sure s₀ b₀ hb₀, min_self, min_eq_left hlow.le]
      exact hlow

/-- **A pool that costs strictly less than the other law gives, on average, is superior for the utilitarian too**
(every chooser weakly, the utilitarian strictly). -/
theorem Pool.superior_util (h : Pool C G lR lP v)
    (hlt : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * (C.welfare lR s b - v) < 0) : C.Superior lP lR := by
  refine superior_of_gsum G h.others (fun _ hφ => h.gsum_le hφ) chooser_id ?_
  rw [gsum_eq, gsum_eq]
  have e : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * id (C.welfare lP s b) =
      ∑ b ∈ G, ∑ s ∈ C.states, (C.chance b * C.prob s * id (C.welfare lR s b) -
        C.chance b * C.prob s * (C.welfare lR s b - v)) :=
    Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun s _ => by
      rw [h.sure s b hb]
      simp only [id]
      ring
  rw [e]
  simp only [Finset.sum_sub_distrib]
  linarith

/-- **The utilitarian alone is indifferent to a pool at the fair level.** If the shortfall is exactly zero (the pooled
premium is the fair one), the utilitarian values the group alike under both laws: the strictness of `Pool.superior`
comes from the concave choosers (Rawls, not Harsanyi). -/
theorem Pool.gsum_id_eq (h : Pool C G lR lP v)
    (h0 : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * (C.welfare lR s b - v) = 0) :
    gsum C G id lR = gsum C G id lP := by
  rw [gsum_eq, gsum_eq]
  have e : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * id (C.welfare lR s b) =
      ∑ b ∈ G, ∑ s ∈ C.states, (C.chance b * C.prob s * id (C.welfare lP s b) +
        C.chance b * C.prob s * (C.welfare lR s b - v)) :=
    Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun s _ => by
      rw [h.sure s b hb]
      simp only [id]
      ring
  rw [e]
  simp only [Finset.sum_add_distrib]
  linarith

/-- **The law without the pool is not justified** where the pool is feasible and someone needs it. -/
theorem Pool.not_justified (h : Pool C G lR lP v) {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hlow : C.welfare lR s₀ b₀ < v) (hf : lP ∈ C.feasible) : ¬ C.Justified lR :=
  not_justified_of_superior hf (h.superior hb₀ hlow)

/-- **Rated premiums against a pooled premium.** Under `lR` every member `b` of `G` is fully insured at a premium
`π b` (so gets `a - π b` in every state); under `lP` every member pays the pooled premium `q`; the pooled premium
raises, chance-weighted, no more than the rated ones. Then `lP` pools `lR` at the level `a - q`. -/
theorem Pool.of_rated {a q : ℝ} {π : W.Being → ℝ}
    (hR : ∀ s, ∀ b ∈ G, C.welfare lR s b = a - π b) (hP : ∀ s, ∀ b ∈ G, C.welfare lP s b = a - q)
    (hbud : ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * π b)
    (hout : ∀ s b, b ∉ G → C.welfare lR s b = C.welfare lP s b) : Pool C G lR lP (a - q) where
  sure := hP
  others := hout
  mean := by
    have hm : 0 ≤ mass C := Finset.sum_nonneg fun s _ => (C.prob_pos s).le
    have e : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * (C.welfare lR s b - (a - q)) =
        mass C * (∑ b ∈ G, C.chance b * q - ∑ b ∈ G, C.chance b * π b) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Contract.mass, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hR s b hb]
      ring
    rw [e]
    nlinarith

/-- **Premise shape: each pays its own fair price.** Under `lF` every member `b` of `G` gets the level `v b` in every
state, at least its own expected welfare under `lU`; everyone outside `G` fares alike under both laws. This is full
insurance at each being's own fair price. -/
structure Fair (C : Contract W) (G : Finset W.Being) (lU lF : C.Law) (v : W.Being → ℝ) : Prop where
  sure : ∀ s, ∀ b ∈ G, C.welfare lF s b = v b
  mean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lU s b ≤ mass C * v b
  others : ∀ s b, b ∉ G → C.welfare lF s b = C.welfare lU s b

variable {lU lF : C.Law} {w : W.Being → ℝ}

/-- Under insurance at one's own fair price every chooser finds every being no worse off (Jensen, being by being). -/
theorem Fair.expect_le (h : Fair C G lU lF w) {φ : ℝ → ℝ} (hφ : Chooser φ) (b : W.Being) :
    expect C φ lU b ≤ expect C φ lF b := by
  by_cases hb : b ∈ G
  · exact expect_le_of_floor (x := w b) (fun s => (h.sure s b hb).ge) (h.mean b hb) hφ
  · exact le_of_eq (Finset.sum_congr rfl fun s _ => by rw [h.others s b hb])

/-- **Insurance at one's own fair price is weakly preferred by every chooser**, being by being: no being, even one
that knows who it is, loses by it. -/
theorem Fair.prefers (h : Fair C G lU lF w) : C.Prefers lF lU :=
  prefers_of_expect fun _ hφ b => h.expect_le hφ b

/-- **Insurance at one's own fair price is superior where some member bore a risk** (every chooser weakly; the
cautious chooser `min (·, w b₀)` strictly). -/
theorem Fair.superior (h : Fair C G lU lF w) {b₀ : W.Being} (hb₀ : b₀ ∈ G) {s₀ : C.State}
    (hlow : C.welfare lU s₀ b₀ < w b₀) : C.Superior lF lU := by
  refine superior_of_expect' (fun _ hφ b => h.expect_le hφ b) (chooser_min (w b₀)) (b0 := b₀) ?_
  unfold Contract.expect
  refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
    ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
  · show min (C.welfare lU s b₀) (w b₀) ≤ min (C.welfare lF s b₀) (w b₀)
    rw [h.sure s b₀ hb₀, min_self]
    exact min_le_right _ _
  · show min (C.welfare lU s₀ b₀) (w b₀) < min (C.welfare lF s₀ b₀) (w b₀)
    rw [h.sure s₀ b₀ hb₀, min_self, min_eq_left hlow.le]
    exact hlow

/-- **The law that leaves a member bearing a risk is not justified** where insurance at the member's own fair price
is feasible. -/
theorem Fair.not_justified (h : Fair C G lU lF w) {b₀ : W.Being} (hb₀ : b₀ ∈ G) {s₀ : C.State}
    (hlow : C.welfare lU s₀ b₀ < w b₀) (hf : lF ∈ C.feasible) : ¬ C.Justified lU :=
  not_justified_of_superior hf (h.superior hb₀ hlow)

/-- **Insurance at one's own fair price is a stop-loss cut** (version 4: `Fair` unified with `Cut`): the floor is the
sure level itself. -/
theorem Fair.toCut {G : Finset W.Being} {lU lF : C.Law} {v : W.Being → ℝ} (h : Fair C G lU lF v) :
    Cut C G lU lF v where
  floor s b hb := (h.sure s b hb).ge
  only_at_floor s b hb _ := h.sure s b hb
  mean b hb := by
    calc ∑ s ∈ C.states, C.prob s * C.welfare lU s b ≤ mass C * v b := h.mean b hb
      _ = ∑ s ∈ C.states, C.prob s * C.welfare lF s b := by
        rw [mass, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by rw [h.sure s b hb]
  others := h.others

end Pools

/-! ## Selection in the contract (from `Lex.Litigation`) -/

section Selects

open Selection

/-- **Premise shape: a law decides a class of cases by a rule.** In every state the group `G` (the parties, those the
suits deter, and the taxpayers who pay for the courts) gets a common part `κ s` plus what the rule `d` yields over the
class of cases `I` (`gain`). -/
structure Selects {ι : Type*} (C : Contract W) (G : Finset W.Being) (I : Finset ι) (w v : ι → ℝ)
    (κ : C.State → ℝ) (l : C.Law) (d : ι → Bool) : Prop where
  total_eq : ∀ s, total C G l s = κ s + gain I w v d

/-- **A law that decides some case against its social value wastes** against a law that decides by the best rule,
if the beings outside the group are no better off under it. -/
theorem Selects.waste {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ} {κ : C.State → ℝ}
    {l l' : C.Law} {d : ι → Bool} [Nonempty C.State] (h : Selects C G I w v κ l d)
    (h' : Selects C G I w v κ l' (best v)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {i₀ : ι} (hi : i₀ ∈ I) (hw₀ : 0 < w i₀)
    (hm : Mismatch v d i₀) : Waste C G l l' := by
  have hlt := gain_lt_best I hw v d hi hw₀ hm
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact ⟨hout, fun s => by rw [h.total_eq, h'.total_eq]; linarith, ⟨s₀, by rw [h.total_eq, h'.total_eq]; linarith⟩⟩

/-- **The veil rejects a law that decides some case against its social value (every chooser, given transfers).** If
a law deciding by the best rule is feasible and the one transfers premise holds for the group, a law that mismatches
a case of positive weight is not justified. -/
theorem Selects.not_justified {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ} {κ : C.State → ℝ}
    {l l' : C.Law} {d : ι → Bool} [Nonempty C.State] (h : Selects C G I w v κ l d)
    (h' : Selects C G I w v κ l' (best v)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {i₀ : ι} (hi : i₀ ∈ I) (hw₀ : 0 < w i₀)
    (hm : Mismatch v d i₀) (hT : Transfers C G) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  (h.waste h' hw hout hi hw₀ hm).not_justified hT hf

/-- **Without transfers the utilitarian still prefers the best rule (utilitarian only)**, the group's members having
equal chances. -/
theorem Selects.util_lt {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ} {κ : C.State → ℝ}
    {l l' : C.Law} {d : ι → Bool} [Nonempty C.State] (h : Selects C G I w v κ l d)
    (h' : Selects C G I w v κ l' (best v)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {i₀ : ι} (hi : i₀ ∈ I) (hw₀ : 0 < w i₀)
    (hm : Mismatch v d i₀) {w0 : ℝ} (hch : ∀ b ∈ G, C.chance b = w0) :
    ∀ᶠ T in atTop, C.value T id l < C.value T id l' :=
  (h.waste h' hw hout hi hw₀ hm).util_lt hch
end Selects

section SureAbuse

/-! ### A sure position at least the mean -/

/-- **A sure position beats a lottery with no higher mean (every chooser).** If under `l'` every being of `G` gets at
least a sure amount `x b` in every state, its mean under `l` is at most `x b`, and every being outside `G` is no worse
off under `l'` in any state, every chooser weakly prefers `l'`. -/
theorem prefers_of_sure {G : Finset W.Being} {l l' : C.Law} {x : W.Being → ℝ}
    (hsure : ∀ b ∈ G, ∀ s, x b ≤ C.welfare l' s b)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * x b)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) : C.Prefers l' l :=
  prefers_of_expect fun φ hφ b => by
    by_cases hb : b ∈ G
    · exact expect_le_of_floor (hsure b hb) (hmean b hb) hφ
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hout s b hb)) (C.prob_pos s).le

/-- **A sure position strictly above the mean is superior** (every chooser weakly, the utilitarian strictly): as
`prefers_of_sure`, and some being of `G` has a mean under `l` strictly below its sure amount. -/
theorem superior_of_sure {G : Finset W.Being} {l l' : C.Law} {x : W.Being → ℝ}
    (hsure : ∀ b ∈ G, ∀ s, x b ≤ C.welfare l' s b)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * x b)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hlt : ∑ s ∈ C.states, C.prob s * C.welfare l s b₀ < mass C * x b₀) : C.Superior l' l := by
  refine superior_of_expect (fun φ hφ b => ?_) ⟨b₀, ?_⟩
  · by_cases hb : b ∈ G
    · exact expect_le_of_floor (hsure b hb) (hmean b hb) hφ
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hout s b hb)) (C.prob_pos s).le
  · have h2 : mass C * x b₀ ≤ ∑ s ∈ C.states, C.prob s * C.welfare l' s b₀ := by
      unfold mass
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hsure b₀ hb₀ s) (C.prob_pos s).le
    show ∑ s ∈ C.states, C.prob s * id (C.welfare l s b₀) < ∑ s ∈ C.states, C.prob s * id (C.welfare l' s b₀)
    simp only [id]
    linarith

/-! ### Abuse in the states where an actor is bad -/

/-- **Premise shape: abuse by a bad actor.** In every state where `x` is bad, the law `lN` lets `x` impose a cost
`cy` on `y` at a cost `cx` to itself (what `x` gains from it is malice, which the veil does not count), and the law
`lP` stops it; every other being, and every being in the states where `x` is good, is no better off under `lN`. -/
structure Abuse (C : Contract W) (x y : W.Being) (cx cy : ℝ) (lN lP : C.Law) : Prop where
  abuser : ∀ s, C.bad s x → C.welfare lN s x = C.welfare lP s x - cx
  victim : ∀ s, C.bad s x → C.welfare lN s y = C.welfare lP s y - cy
  others : ∀ s b, C.bad s x → b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lP s b
  good : ∀ s b, ¬ C.bad s x → C.welfare lN s b ≤ C.welfare lP s b

/-- **Stopping abuse is better for some and worse for none (every chooser).** If the abuse costs the victim something
(`0 < cy`) and the abuser nothing it values (`0 ≤ cx`), then, since `x`, an actor, is bad in some state (G2), the law
that stops the abuse is Pareto-better. -/
theorem Abuse.paretoBetter {x y : W.Being} {cx cy : ℝ} {lN lP : C.Law} (h : Abuse C x y cx cy lN lP)
    (hx : W.actor x) (hcx : 0 ≤ cx) (hcy : 0 < cy) : C.ParetoBetter lP lN := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hs : C.bad s x
    · by_cases hbx : b = x
      · subst hbx; rw [h.abuser s hs]; linarith
      by_cases hby : b = y
      · subst hby; rw [h.victim s hs]; linarith
      exact h.others s b hs hbx hby
    · exact h.good s b hs
  · obtain ⟨s, hs⟩ := exists_bad (C := C) hx
    exact ⟨s, y, by rw [h.victim s hs]; linarith⟩

/-- **The veil rejects a law that leaves abuse unchecked (every chooser)** where the law that stops it is
feasible. -/
theorem Abuse.not_justified {x y : W.Being} {cx cy : ℝ} {lN lP : C.Law} (h : Abuse C x y cx cy lN lP)
    (hx : W.actor x) (hcx : 0 ≤ cx) (hcy : 0 < cy) (hf : lP ∈ C.feasible) : ¬ C.Justified lN :=
  not_justified_of_better hf (h.paretoBetter hx hcx hcy).1 (h.paretoBetter hx hcx hcy).2

/-- **Premise shape: an error against one being only.** Under `l` the being `y` loses `L` in the states `err` (a wrong
decision against it); the being the error favours gets a windfall the veil does not count (the core's
`Windfalls`), so no other being is better off under `l` than under `l'`, which avoids the error. -/
structure WrongedOnly (C : Contract W) (y : W.Being) (L : ℝ) (err : C.State → Prop) [DecidablePred err]
    (l l' : C.Law) : Prop where
  wronged : ∀ s, C.welfare l s y = C.welfare l' s y - (if err s then L else 0)
  rest : ∀ s b, b ≠ y → C.welfare l s b ≤ C.welfare l' s b

/-- **Avoiding an error that wrongs one being is Pareto-better (every chooser)**, where the error happens in some
state and costs `L > 0`. -/
theorem WrongedOnly.paretoBetter {y : W.Being} {L : ℝ} {err : C.State → Prop} [DecidablePred err] {l l' : C.Law}
    (h : WrongedOnly C y L err l l') (hL : 0 < L) (he : ∃ s, err s) : C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b = y
    · subst hb; rw [h.wronged s]; split_ifs <;> linarith
    · exact h.rest s b hb
  · obtain ⟨s, hs⟩ := he
    refine ⟨s, y, ?_⟩
    rw [h.wronged s]
    simp only [hs, ↓reduceIte]
    linarith

/-- **The veil rejects a law that leaves such an error in place (every chooser)** where the law avoiding it is
feasible. -/
theorem WrongedOnly.not_justified {y : W.Being} {L : ℝ} {err : C.State → Prop} [DecidablePred err] {l l' : C.Law}
    (h : WrongedOnly C y L err l l') (hL : 0 < L) (he : ∃ s, err s) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  not_justified_of_better hf (h.paretoBetter hL he).1 (h.paretoBetter hL he).2

/-- **The windfall rule at work.** If, by its own lights, a party gets under `l` what it gets under `l'` plus a gain
`g` that comes only through a wrong decision, and that gain is exactly the windfall the veil leaves out (the core's
`Windfalls`), then the veil counts the party's welfare the same under both laws. -/
theorem welfare_eq_of_windfall (F : Windfalls C) {l l' : C.Law} {s : C.State} {b : W.Being} {g : ℝ}
    (hgets : F.gets l s b = F.gets l' s b + g) (hwind : F.windfall l s b = F.windfall l' s b + g) :
    C.welfare l s b = C.welfare l' s b := by
  rw [F.welfare_eq, F.welfare_eq, hgets, hwind]; ring
end SureAbuse

/-! ## The sanction ledger and excess burdens (from `Lex.CriminalGeneral` and `Lex.Sanctions`) -/

/-- **The sanction ledger.** A reading of a contract in which each being's welfare under a law is what the actors'
conduct brings it (`out`, which depends on the law only through the conduct the law induces), less what the law's
sanctions cost it (`burden`: a fine it pays, imprisonment, the suspension of an AI), plus what it receives from the
sanctions on others (`receipt`: a fine paid to it as the victim). Every contract has a ledger (`Ledger.trivial`), so
a ledger restricts nothing: it is vocabulary. Lex.DueProcess's premise `CostOnly` is a ledger without receipts
(`Ledger.ofCostOnly`). -/
structure Ledger (C : Contract W) where
  out : C.State → (W.Being → C.Action) → W.Being → ℝ
  burden : C.Law → C.State → W.Being → ℝ
  receipt : C.Law → C.State → W.Being → ℝ
  welfare_eq : ∀ l s b, C.welfare l s b = out s (C.act l s) b - burden l s b + receipt l s b

namespace Ledger

/-- **Every contract has a ledger**: the one that books the whole of each being's welfare as a negative burden. So
the ledger is a reading, not a premise. -/
def trivial (C : Contract W) : Ledger C where
  out _ _ _ := 0
  burden l s b := - C.welfare l s b
  receipt _ _ _ := 0
  welfare_eq _ _ _ := by ring
variable (L : Ledger C)

/-- Under two laws that induce the same conduct, the difference of a being's welfare is the difference of its
burdens and receipts. -/
theorem welfare_sub {l l' : C.Law} (h : C.act l = C.act l') (s : C.State) (b : W.Being) :
    C.welfare l s b - C.welfare l' s b =
      (L.burden l' s b - L.burden l s b) + (L.receipt l s b - L.receipt l' s b) := by
  rw [L.welfare_eq, L.welfare_eq, h]
  ring

/-- **Same conduct, lighter sanctions: superior (every chooser weakly, the utilitarian strictly).** If two laws
induce the same conduct in every state, and the first burdens no being more and gives none less, and some being
less burden or more receipt somewhere, the first is superior. A sanction that changes no conduct only costs. -/
theorem superior_of_same_conduct {l l' : C.Law} (hact : C.act l = C.act l')
    (hb : ∀ s b, L.burden l s b ≤ L.burden l' s b) (hr : ∀ s b, L.receipt l' s b ≤ L.receipt l s b)
    (hlt : ∃ s b, L.burden l s b < L.burden l' s b ∨ L.receipt l' s b < L.receipt l s b) :
    C.Superior l l' := by
  apply superior_of_paretoBetter
  refine ⟨fun s b => ?_, ?_⟩
  · have := L.welfare_sub hact s b
    linarith [hb s b, hr s b]
  · obtain ⟨s, b, h⟩ := hlt
    refine ⟨s, b, ?_⟩
    have := L.welfare_sub hact s b
    rcases h with h | h <;> linarith [hb s b, hr s b]

/-- **Same conduct, heavier sanctions: not justified (every chooser).** The law with the heavier sanctions is
rejected whenever the lighter one is feasible. -/
theorem not_justified_of_same_conduct {l l' : C.Law} (hl : l ∈ C.feasible) (hact : C.act l = C.act l')
    (hb : ∀ s b, L.burden l s b ≤ L.burden l' s b) (hr : ∀ s b, L.receipt l' s b ≤ L.receipt l s b)
    (hlt : ∃ s b, L.burden l s b < L.burden l' s b ∨ L.receipt l' s b < L.receipt l s b) :
    ¬ C.Justified l' :=
  fun hj => hj.2 l hl (L.superior_of_same_conduct hact hb hr hlt)

/-- **A transfer beats a destruction of the same weight (every chooser).** Two laws with the same conduct and the same
burdens, the first paying the burden to the victim (a fine) where the second destroys it (imprisonment): the first is
superior as soon as some victim receives something. -/
theorem transfer_superior {l l' : C.Law} (hact : C.act l = C.act l') (hb : ∀ s b, L.burden l s b = L.burden l' s b)
    (hr : ∀ s b, L.receipt l' s b ≤ L.receipt l s b) (hlt : ∃ s b, L.receipt l' s b < L.receipt l s b) :
    C.Superior l l' :=
  L.superior_of_same_conduct hact (fun s b => (hb s b).le) hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inr h⟩)

end Ledger

/-- **An excess burden.** The law `l'` induces the same conduct as `l`, pays the same receipts, and burdens each being
by `extra s b ≥ 0` more: a term longer than deters, conditions beyond the loss of liberty that change no conduct,
detention past the danger, punitive conditions in preventive detention, a disclosure that changes no conduct, a
suspension where a restriction prevents the same harm. -/
structure Excess (L : Ledger C) (l l' : C.Law) (extra : C.State → W.Being → ℝ) : Prop where
  same_conduct : C.act l = C.act l'
  same_receipt : ∀ s b, L.receipt l s b = L.receipt l' s b
  burden_eq : ∀ s b, L.burden l' s b = L.burden l s b + extra s b
  extra_nonneg : ∀ s b, 0 ≤ extra s b

namespace Excess

variable {L : Ledger C} {l l' : C.Law} {extra : C.State → W.Being → ℝ}

/-- **An excess burden is rejected (every chooser weakly, the utilitarian strictly).** Where the excess is positive for
some being in some state, the law without it is superior. -/
theorem superior (h : Excess L l l' extra) (hpos : ∃ s b, 0 < extra s b) : C.Superior l l' := by
  refine L.superior_of_same_conduct h.same_conduct (fun s b => ?_) (fun s b => (h.same_receipt s b).ge) ?_
  · rw [h.burden_eq]
    linarith [h.extra_nonneg s b]
  · obtain ⟨s, b, hb⟩ := hpos
    exact ⟨s, b, Or.inl (by rw [h.burden_eq]; linarith)⟩

/-- **The law with the excess burden is not justified (every chooser)** whenever the law without it is feasible. -/
theorem not_justified (h : Excess L l l' extra) (hl : l ∈ C.feasible) (hpos : ∃ s b, 0 < extra s b) :
    ¬ C.Justified l' :=
  fun hj => hj.2 l hl (h.superior hpos)

end Excess

/-! ## Harm in bad hands (from `Lex.Lineages`) -/

section BadHands

/-- **Premise H (harm in bad hands).** Under the law `l`, the actor `k`, whenever it is bad, harms the being `t`
(strictly), and `t` is never better off under `l` than under `l'`; no other being is better off under `l` (the bad
actor's gain from the harm is malice, which the veil leaves out). -/
structure HarmInBadHands (C : Contract W) (l l' : C.Law) (k t : W.Being) : Prop where
  actor : W.actor k
  victim_le : ∀ s, C.welfare l s t ≤ C.welfare l' s t
  victim_lt : ∀ s, C.bad s k → C.welfare l s t < C.welfare l' s t
  others_le : ∀ s b, b ≠ t → C.welfare l s b ≤ C.welfare l' s b

/-- **The law that keeps power out of bad hands is superior (every chooser).** Under premise H, `l'` is superior to
`l`: every chooser weakly prefers it, and the utilitarian strictly, since by G2 the actor `k` is bad in some state. -/
theorem HarmInBadHands.superior {l l' : C.Law} {k t : W.Being} (h : HarmInBadHands C l l' k t) :
    C.Superior l' l :=
  Contract.superior_of_bad_harm h.actor h.victim_le h.victim_lt fun φ hφ c hc => by
    unfold Contract.expect
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h.others_le s c hc)) (C.prob_pos s).le

/-- **The law that puts power in bad hands is not justified (every chooser).** -/
theorem HarmInBadHands.not_justified {l l' : C.Law} {k t : W.Being} (h : HarmInBadHands C l l' k t)
    (hl' : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hl' h.superior
end BadHands

/-! ## The standing accounting (from `Lex.Lineages`) -/

section Standing

/-- **An individual's chance is its lineage's standing**: an individual is a lineage of one (W7). -/
theorem chance_human {h : W.Being} (hh : W.kind h = .human) : C.chance h = C.standing (W.lineage h) := by
  have e := Contract.copies_mul_chance (C := C) h
  rw [Contract.copies_human hh, Nat.cast_one, one_mul] at e
  exact e

/-- **A lineage weighs one individual, whatever its number of copies** (the dilution rule). For every being `b` that
is not an animal (an individual, an AI, a merged being) and every individual `h`, the copies of `b`'s lineage together
have the chance behind the veil of one individual: `copies b · chance b = chance h`. -/
theorem lineage_weight {b h : W.Being} (hb : W.kind b ≠ .animal) (hh : W.kind h = .human) :
    (copies b : ℝ) * C.chance b = C.chance h := by
  rw [Contract.copies_mul_chance, chance_human hh]
  exact C.persons_equal b h hb (by rw [hh]; decide)

/-- **A copy in a lineage of `k` weighs `1/k` of an individual.** -/
theorem copy_chance {b h : W.Being} (hb : W.kind b ≠ .animal) (hh : W.kind h = .human) :
    C.chance b = C.chance h / copies b := by
  have hk : (0 : ℝ) < copies b := by exact_mod_cast copies_pos b
  rw [eq_div_iff hk.ne', mul_comm]
  exact lineage_weight hb hh
/-- **The standing of a set of persons is one individual's per lineage.** For a finite set `V` of beings that are not
animals and that contains, with each being, every copy of its lineage, the chances behind the veil add up to the
number of lineages in `V` times an individual's chance. How many copies each lineage has does not enter. -/
theorem total_eq_card [DecidableEq W.Lineage] {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal)
    (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V) {h : W.Being} (hh : W.kind h = .human) :
    ∑ b ∈ V, C.chance b = (V.image W.lineage).card * C.chance h := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := V) (t := V.image W.lineage) (g := W.lineage)
    (fun b hb => Finset.mem_image_of_mem _ hb), Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun L hL => ?_
  obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.1 hL
  have e : V.filter (fun b => W.lineage b = W.lineage b₀) = (W.finite_lineage (W.lineage b₀)).toFinset := by
    ext b
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hcl b₀ hb₀ b h, h⟩⟩
  rw [e, C.standing_split, Nat.cast_one, one_mul, chance_human hh]
  exact C.persons_equal b₀ h (hV b₀ hb₀) (by rw [hh]; decide)
end Standing

/-! ## Pairs, no disapproval, step 1 (from `Lex.Family`) -/

section Pairs

/-- **Pigou–Dalton for a pair (every chooser, weakly).** `x` and `y` have equal chances behind the veil. Moving from
`l` to `l'`, in every state `y` (the worse-off) is no worse off, `x` (the giver) ends no lower than `y` was under `l`,
and the two together get no less; every other being is no worse off. Then every chooser weakly prefers `l'`: the move
is a transfer from the better-off to the worse-off that does not overshoot, plus perhaps a gain. -/
theorem prefers_of_progressive {l l' : C.Law} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hgive : ∀ s, C.welfare l s y ≤ C.welfare l' s x) (hget : ∀ s, C.welfare l s y ≤ C.welfare l' s y)
    (htot : ∀ s, C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b) : C.Prefers l' l :=
  Contract.prefers_of_pair hxy hch (fun s => Or.inr ⟨Or.inl ⟨hgive s, hget s⟩, htot s⟩) hrest

/-- **Pigou–Dalton for a pair: superior** (every chooser weakly; the cautious chooser `min (·, t)` strictly). As
`prefers_of_progressive`, and in some state the worse-off `y` gains while the giver `x` stays at least at `y`'s new
level. The utilitarian may be indifferent (a pure transfer adds nothing to the total); a cautious chooser is not. -/
theorem superior_of_progressive {l l' : C.Law} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hgive : ∀ s, C.welfare l s y ≤ C.welfare l' s x) (hget : ∀ s, C.welfare l s y ≤ C.welfare l' s y)
    (htot : ∀ s, C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hs : ∃ s, C.welfare l s y < C.welfare l' s y ∧ C.welfare l' s y ≤ C.welfare l' s x) :
    C.Superior l' l := by
  classical
  obtain ⟨s₀, hlt, hle⟩ := hs
  set t := C.welfare l' s₀ y with ht
  have hpair : ∀ s, Contract.PairNoBetter C l l' x y s := fun s => Or.inr ⟨Or.inl ⟨hgive s, hget s⟩, htot s⟩
  refine ⟨Contract.prefers_of_pair hxy hch hpair hrest, fun z => min z t, chooser_min t, ?_⟩
  refine (Contract.eventually_mem_pair x y).mono fun T ⟨hx, hy⟩ => ?_
  unfold Contract.value
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · exact Contract.sum_pair_le hx hy hxy (fun b => C.prob s * C.chance b) (fun b => min (C.welfare l s b) t)
      (fun b => min (C.welfare l' s b) t) (fun b => (Contract.weight_pos s b).le) (by simp only [hch])
      ((hpair s).phi (chooser_min t)) (fun b _ hbx hby => (chooser_min t).1 (hrest s b hbx hby))
  · refine Contract.sum_pair_lt hx hy hxy (fun b => C.prob s₀ * C.chance b) (fun b => min (C.welfare l s₀ b) t)
      (fun b => min (C.welfare l' s₀ b) t) (fun b => (Contract.weight_pos s₀ b).le) (by simp only [hch])
      (Contract.weight_pos s₀ y) ?_ (fun b _ hbx hby => (chooser_min t).1 (hrest s₀ b hbx hby))
    show min (C.welfare l s₀ x) t + min (C.welfare l s₀ y) t <
      min (C.welfare l' s₀ x) t + min (C.welfare l' s₀ y) t
    rw [min_eq_right hle, min_self, min_eq_left hlt.le]
    linarith [min_le_right (C.welfare l s₀ x) t]

/-- **A transfer from the better-off to the worse-off, up to the giver's means, is superior** (every chooser weakly; a
cautious chooser strictly). Two beings of equal chance: under `l'` the being `x` gives `y` the amount `t s ≥ 0`, never
so much that `x` ends below where `y` started (`hmeans`), and in some state a positive amount that leaves `x` at least
at `y`'s new level; nobody else is worse off. Used for child support (004.68), the per-child transfer (007.19), and the
duties of a guardian against an owner (004.71). -/
theorem transfer_superior {l l' : C.Law} {x y : W.Being} {t : C.State → ℝ} (hxy : x ≠ y)
    (hch : C.chance x = C.chance y)
    (hx : ∀ s, C.welfare l' s x = C.welfare l s x - t s) (hy : ∀ s, C.welfare l' s y = C.welfare l s y + t s)
    (ht : ∀ s, 0 ≤ t s) (hmeans : ∀ s, C.welfare l s y ≤ C.welfare l s x - t s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hpos : ∃ s, 0 < t s ∧ C.welfare l s y + t s ≤ C.welfare l s x - t s) : C.Superior l' l := by
  refine superior_of_progressive hxy hch (fun s => by rw [hx]; exact hmeans s)
    (fun s => by rw [hy]; linarith [ht s]) (fun s => by rw [hx, hy]; linarith) hrest ?_
  obtain ⟨s, h1, h2⟩ := hpos
  exact ⟨s, by rw [hy]; linarith, by rw [hx, hy]; exact h2⟩

/-- **A larger total for a pair, with transfers between them, rejects the smaller (every chooser).** Under the one
transfers premise for the pair `{x, y}` (`Contract.Transfers`): if `l'` gives the pair at least `l`'s total in
every state and more in some, and no one else is worse off, `l` is not justified. -/
theorem not_justified_of_pairTotal [DecidableEq W.Being] {l l' : C.Law} {x y : W.Being} (hxy : x ≠ y)
    (hT : Contract.Transfers C {x, y}) (hl' : l' ∈ C.feasible)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y)
    (hgt : ∃ s, C.welfare l s x + C.welfare l s y < C.welfare l' s x + C.welfare l' s y) :
    ¬ C.Justified l := by
  have ht : ∀ (k : C.Law) s, Contract.total C {x, y} k s = C.welfare k s x + C.welfare k s y :=
    fun k s => by unfold Contract.total; rw [Finset.sum_pair hxy]
  refine Contract.not_justified_of_redistribution (hT l' hl') (fun s b hb => ?_) (fun s => ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact hrest s b hb.1 hb.2
  · rw [ht, ht]; exact hge s
  · obtain ⟨s, hs⟩ := hgt
    exact ⟨s, by rw [ht, ht]; exact hs⟩

/-- **The same without transfers: the utilitarian only.** Two beings of equal chance: if `l'` gives the pair at least
`l`'s total in every state and more in some, and no one else is worse off, the utilitarian strictly prefers `l'`, so
`l` is not superior to `l'`. Without transfers a cautious chooser may prefer `l` (`Small.divorce_world`). -/
theorem not_superior_of_pairTotal {l l' : C.Law} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y)
    (hgt : ∃ s, C.welfare l s x + C.welfare l s y < C.welfare l' s x + C.welfare l' s y) :
    ¬ C.Superior l l' :=
  Contract.not_superior_of_lt chooser_id (Contract.value_id_lt_of_total hxy hch hge hgt hrest)

/-- **No disapproval**: the disapproval structure (`Disapproval`) in which nobody's loss is disapproval. With
it, `Harmless` below asks that nobody outside the union be worse off at all. -/
def noDisapproval (C : Contract W) : Disapproval C where
  felt := C.welfare
  disapproval _ _ _ := 0
  disapproval_nonneg _ _ _ := le_rfl
  welfare_eq _ _ _ := by ring

/-- **A law that makes no being suffer protects ex ante** (P5, the derived form): no feasible law can spare anyone
suffering it does not cause. -/
theorem protectsExAnte_of_zero {l : C.Law} (h : ∀ s b, C.suffering l s b = 0) : Contract.ProtectsExAnte C l := by
  intro s b l' _ hlt
  rw [h s b] at hlt
  exact absurd hlt (not_lt.2 (C.suffering_nonneg l' s b))

/-- **A law that causes an unconsented suffering another law would spare fails P5 ex ante.** If `lB` spares `t` some
suffering `lA` causes it in a state where `t` does not consent, `t` can expect less under `lA`, and `lB` gives no being
as much expected suffering as `lA` gives `t`, then `lA` does not protect ex ante. Standing does not enter: the
comparison of suffering is unweighted. -/
theorem not_protectsExAnte_of_spared {lA lB : C.Law} {t : W.Being} {s₀ : C.State} (hlB : lB ∈ C.feasible)
    (hspare : C.suffering lB s₀ t < C.suffering lA s₀ t) (hnc : ¬ C.consents lA s₀ t)
    (hexp : C.expWelfare lA t < C.expWelfare lB t)
    (hmore : ∀ b, Contract.expSuffering C lB b < Contract.expSuffering C lA t) : ¬ Contract.ProtectsExAnte C lA := by
  intro hp
  rcases hp s₀ t lB hlB hspare with h | h | ⟨b, hb⟩
  · exact hnc h
  · exact absurd h (not_le.2 hexp)
  · exact absurd hb (not_le.2 (hmore b))

/-- **Step 1 of the cascade removes a law that fails P5 where a justified law meets it.** -/
theorem not_mem_cascadeSuffering {lA lB : C.Law} (hB : C.Justified lB) (hpB : Contract.ProtectsExAnte C lB)
    (hpA : ¬ Contract.ProtectsExAnte C lA) : lA ∉ Contract.cascadeSuffering C :=
  fun hl => hpA (Contract.filterOr_of_exists ⟨lB, hB, hpB⟩ hl)

/-- **The same for the whole cascade**, whatever the institutions and the floor. -/
theorem not_mem_cascade {lA lB : C.Law} (hB : C.Justified lB) (hpB : Contract.ProtectsExAnte C lB)
    (hpA : ¬ Contract.ProtectsExAnte C lA) (I : Institutions C) (t : ℝ) : lA ∉ Contract.Cascade C I t :=
  fun hl => hpA (Contract.cascade_suffering ⟨lB, hB, hpB⟩ hl)
end Pairs

/-! ## A union that harms no one outside it (from `Lex.Family`; the group form of `Disapproval.Only`) -/

section Harmless

/-- **Premise: a group's change that harms no one outside it** (from `Lex.Family`, where the group is a union). Moving from `l` (the union of the partners `P` is barred, or
not recognized) to `l'` (it is recognized), no partner is worse off in any state and some partner is better off in some
state (each consents, and a competent partner is never worse off for a liberty it may decline: `Freedom.Sovereign`),
and every being outside the union loses, by its own lights, no more than the disapproval it adds (version 3,
`Disapproval`: a loss that arises only from disapproving of others' self-regarding conduct is not counted). Nothing in
it mentions the partners' kinds, sexes or number. -/
structure Harmless (C : Contract W) (D : Disapproval C) (P : Finset W.Being) (l l' : C.Law) : Prop where
  members : ∀ s b, b ∈ P → C.welfare l s b ≤ C.welfare l' s b
  gain : ∃ s b, b ∈ P ∧ C.welfare l s b < C.welfare l' s b
  only : ∀ s c, c ∉ P → D.felt l s c - D.felt l' s c ≤ D.disapproval l' s c - D.disapproval l s c

variable {D : Disapproval C} {P : Finset W.Being} {l l' : C.Law}

/-- Under a harmless union nobody's welfare, as the veil counts it, is lower. -/
theorem Harmless.le (h : Harmless C D P l l') (s : C.State) (b : W.Being) : C.welfare l s b ≤ C.welfare l' s b := by
  by_cases hb : b ∈ P
  · exact h.members s b hb
  · rw [D.welfare_eq, D.welfare_eq]
    linarith [h.only s b hb]

/-- A harmless union is better for some being and worse for none. -/
theorem Harmless.paretoBetter (h : Harmless C D P l l') : C.ParetoBetter l' l :=
  ⟨h.le, by obtain ⟨s, b, -, hb⟩ := h.gain; exact ⟨s, b, hb⟩⟩

/-- **(004.65(b)) Barring a harmless union is not justified (every chooser).** Whatever the partners' kinds (an
individual and an AI), sexes, or number (a plural union): if the union harms no one outside it beyond disapproval and
recognizing it is feasible, the veil rejects the bar. -/
theorem Harmless.not_justified (h : Harmless C D P l l') (hl' : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hl' (Contract.superior_of_paretoBetter h.paretoBetter)

/-- **(004.65(b)) A bar on a harmless union fails the cascade's freedom step** (`WeighedFreedomStrict`): when
the lift of the bar is the union's recognition, the bar protects no one, so the expected protection of others cannot
strictly exceed the liberty's value. This holds whatever the competence predicate. -/
theorem Harmless.not_weighedFreedomStrict {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {b : W.Being} {x : W.Liberty}
    (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) (h : Harmless C D P l (lift l b x)) :
    ¬ Contract.WeighedFreedomStrict C compt lift l := by
  intro hw
  obtain ⟨T, hT⟩ := (hw b x hx hf).exists
  have hle : C.value T id l ≤ Contract.valueP C T id (Contract.judged C compt l (lift l b x) b) := by
    unfold Contract.value Contract.valueP
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left ?_ (Contract.weight_pos s c).le
    dsimp only [id]
    refine (h.le s c).trans ?_
    unfold Contract.judged
    split_ifs
    exacts [le_max_left _ _, le_rfl]
  linarith

end Harmless

/-! ## Mandates beside `ExAnteFreedomStrict` (from `Lex.Insurance`) -/

section Mandates

/-- **A curtailment that harms another being when lifted stands under the paternalism rule.** If `l` gives every being at least
`t` in every state, and the lift `l'` leaves some being below `t` in some state, where that being is another than the
holder `b`, or is `b` itself in a state in which `b` cannot judge its own good, then the chooser `min (·, t)` strictly
prefers `l` to the lift as the paternalism rule judges it: the curtailment is protection (of others, or guardianship while
capacity is lost), not hard paternalism. `Lex.Insurance`'s `mandate_stands` is the case of another being. -/
theorem stands_of_harm {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being} {t : ℝ}
    (hfl : ∀ s c, t ≤ C.welfare l s c) (hlow : ∃ s c, (c ≠ b ∨ ¬ compt s b) ∧ C.welfare l' s c < t) :
    ¬ C.PrefersP (C.judged compt l l' b) (C.welfare l) := by
  intro hp
  obtain ⟨s₀, c₀, hc₀, hlt⟩ := hlow
  have hj : C.judged compt l l' b s₀ c₀ = C.welfare l' s₀ c₀ := by
    unfold Contract.judged
    split_ifs with h'
    · rcases hc₀ with h | h
      · exact absurd h'.1 h
      · exact absurd h'.2 h
    · rfl
  have hev := hp.apply (fun z => min z t) (chooser_min t)
  obtain ⟨T, hT⟩ := (hev.and (Filter.eventually_ge_atTop (W.gen c₀))).exists
  have key : C.valueP T (fun z => min z t) (C.judged compt l l' b) <
      C.valueP T (fun z => min z t) (C.welfare l) := by
    unfold Contract.valueP
    refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left ?_ (Contract.weight_pos s c).le) ⟨s₀, C.mem_states s₀, ?_⟩
    · show min (C.judged compt l l' b s c) t ≤ min (C.welfare l s c) t
      rw [min_eq_right (hfl s c)]
      exact min_le_right _ _
    · refine Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left ?_ (Contract.weight_pos s₀ c).le)
        ⟨c₀, W.mem_upto.2 hT.2, mul_lt_mul_of_pos_left ?_ (Contract.weight_pos s₀ c₀)⟩
      · show min (C.judged compt l l' b s₀ c) t ≤ min (C.welfare l s₀ c) t
        rw [min_eq_right (hfl s₀ c)]
        exact min_le_right _ _
      · show min (C.judged compt l l' b s₀ c₀) t < min (C.welfare l s₀ c₀) t
        rw [hj, min_eq_right (hfl s₀ c₀), min_eq_left hlt.le]
        exact hlt
  exact absurd hT.1 (not_le.2 key)

/-- **A law whose every curtailment protects in that sense meets the rule against hard paternalism**
(`ExAnteFreedomStrict`, one of `Contract.PaternalismRules`). -/
theorem exAnteFreedomStrict_of_harm {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {t : ℝ} (hfl : ∀ s c, t ≤ C.welfare l s c)
    (hlow : ∀ b z, ¬ C.free l b z → lift l b z ∈ C.feasible →
      ∃ s c, (c ≠ b ∨ ¬ compt s b) ∧ C.welfare (lift l b z) s c < t) :
    C.ExAnteFreedomStrict compt lift l :=
  fun b z hz hf => stands_of_harm hfl (hlow b z hz hf)

/-- **(b) The mandate is not hard paternalism: it stands under the rule above the veil.** Let the law `l` (the
mandate) give every being at least `t` in every state (everyone insured at the pooled level), and let the law `l'` that
frees the being `b` to stay out leave some other being below `t` in some state (the pool, without `b`'s premium,
leaves others short). Then not every chooser weakly prefers the lift, even with `b`'s own welfare floored at its
welfare under the mandate wherever `b` can judge its own good (`Contract.judged`): the cautious chooser `min (·, t)`
strictly prefers the mandate. The curtailment protects others; it is not imposed for `b`'s own good. -/
theorem mandate_stands {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being} {t : ℝ}
    (hfl : ∀ s c, t ≤ C.welfare l s c) (hlow : ∃ s c, c ≠ b ∧ C.welfare l' s c < t) :
    ¬ C.PrefersP (C.judged compt l l' b) (C.welfare l) := by
  obtain ⟨s, c, hc, hlt⟩ := hlow
  exact stands_of_harm hfl ⟨s, c, Or.inl hc, hlt⟩

/-- **(b) A mandate meets the rule against hard paternalism** (`Contract.ExAnteFreedomStrict`, one of
`Contract.PaternalismRules`): if the law guarantees everyone `t`, and lifting any of its curtailments leaves some other
being below `t` somewhere, every curtailment stands. -/
theorem exAnteFreedomStrict_of_floor {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {t : ℝ} (hfl : ∀ s c, t ≤ C.welfare l s c)
    (hlow : ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible → ∃ s c, c ≠ b ∧ C.welfare (lift l b x) s c < t) :
    C.ExAnteFreedomStrict compt lift l :=
  fun b x hx hf => mandate_stands hfl (hlow b x hx hf)

open Classical in
/-- **(b) A mandate whose only effect is on the insured is hard paternalism.** If freeing `b` to stay out leaves every
other being's welfare unchanged, and `b` can judge its own good in every state, every chooser weakly prefers the lift
as the paternalism rule judges it (`b`'s own welfare floored at its welfare under the mandate): the premise of `mandate_stands`,
that the lift leaves others short, is needed. -/
theorem selfMandate_fails {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being}
    (hcompt : ∀ s, compt s b) (hothers : ∀ s c, c ≠ b → C.welfare l' s c = C.welfare l s c) :
    C.PrefersP (C.judged compt l l' b) (C.welfare l) := by
  refine Filter.Eventually.of_forall fun T φ hφ => ?_
  unfold Contract.valueP
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (hφ.1 ?_) (Contract.weight_pos s c).le
  by_cases hc : c = b
  · rw [hc]
    show C.welfare l s b ≤ if b = b ∧ compt s b then max (C.welfare l' s b) (C.welfare l s b) else C.welfare l' s b
    rw [ite_eq_left ⟨rfl, hcompt s⟩]
    exact le_max_right _ _
  · rw [Contract.judged_other hc, hothers s c hc]

/-- **(b) Such a mandate breaks the rule against hard paternalism** (`Contract.ExAnteFreedomStrict`): the soft measures
it allows (information, enrolment by default with the right to opt out) are the tools there. -/
theorem selfMandate_breaks_rule {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hcompt : ∀ s, compt s b) (hothers : ∀ s c, c ≠ b → C.welfare (lift l b x) s c = C.welfare l s c) :
    ¬ C.ExAnteFreedomStrict compt lift l :=
  fun h => h b x hx hf (selfMandate_fails hcompt hothers)
end Mandates

end Contract

/-! ## G3 from one bad actor per state, for every contract (from `Lex.ThreeActors`) -/

open Classical in
/-- **G3 from one bad actor per state** (from `Lex.ThreeActors`' `badMinority_of_unique`). In a world of finitely many
beings, all of them actors, at least three of them, if in every state exactly one being is bad, then bad actors are a
minority (G3): by G2 every actor is bad with the same chance, these chances add up to the total weight of the states,
so each is at most a third of it. `Worlds.oneBad_badMinority` is a case. -/
theorem BadMinority.of_unique {W : World} {C : Contract W} [Fintype W.Being]
    (h3 : 3 ≤ Fintype.card W.Being) (hact : ∀ b, W.actor b) (huniq : ∀ s, ∃! b, C.bad s b) :
    BadMinority C := by
  have hsum : ∑ b, C.pBad b = ∑ s ∈ C.states, C.prob s := by
    simp only [Contract.pBad, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨b₀, hb₀, hu⟩ := huniq s
    rw [Finset.sum_eq_single_of_mem b₀ (Finset.mem_univ _) fun b _ hb => ite_eq_right fun h => hb (hu b h)]
    exact ite_eq_left hb₀
  refine ⟨fun b _ => ?_⟩
  have heq : ∀ b', C.pBad b' = C.pBad b := fun b' => C.bad_chance_eq b' b (hact b') (hact b)
  rw [Finset.sum_congr rfl fun b' _ => heq b', Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  obtain ⟨s, hs⟩ := (C.bad_possible b (hact b)).1
  have hpos : 0 < ∑ s ∈ C.states, C.prob s :=
    lt_of_lt_of_le (C.prob_pos s) (Finset.single_le_sum (fun s _ => (C.prob_pos s).le) (C.mem_states s))
  have hc : (3 : ℝ) ≤ Fintype.card W.Being := by exact_mod_cast h3
  have hp0 := Contract.pBad_nonneg (C := C) b
  nlinarith

/-! ## Control and ownership (for Lex.Lineages) -/

/-- **One controller**: two beings have the same controller. Liability and "who decides" follow the
controller and the shared decision (premise I): an emancipated copy stays in its lineage but has its own controller.
`Control.Same` (one lineage, or one controller) stays the notion for checks and caps, where copies share dispositions
(premise L). -/
def Control.SameOwner {W : World} {C : Contract W} (K : Control C) (b b' : W.Being) : Prop :=
  K.owner (.inl b) = K.owner (.inl b')

/-- One controller is common control. -/
theorem Control.SameOwner.same {W : World} {C : Contract W} {K : Control C} {b b' : W.Being}
    (h : K.SameOwner b b') : K.Same b b' :=
  Or.inr h

theorem Control.sameOwner_refl {W : World} {C : Contract W} (K : Control C) (b : W.Being) : K.SameOwner b b := rfl

theorem Control.SameOwner.symm {W : World} {C : Contract W} {K : Control C} {b b' : W.Being}
    (h : K.SameOwner b b') : K.SameOwner b' b :=
  Eq.symm h

theorem Control.SameOwner.trans {W : World} {C : Contract W} {K : Control C} {b b' b'' : W.Being}
    (h : K.SameOwner b b') (h' : K.SameOwner b' b'') : K.SameOwner b b'' :=
  Eq.trans h h'

/-! ## A life event across worlds (for Lex.Lineages) -/

/-- **A life event of a lineage across worlds**: the world before (`C`) and after (`C'`) a fork, an emancipation or a
merger, with a common unit of standing: an individual `h` before and an individual `h'` after have the same chance
(`unit`). With it the life-event theorems need no normalization hypothesis by hand. -/
structure LifeEvent {W W' : World} (C : Contract W) (C' : Contract W') where
  h : W.Being
  h' : W'.Being
  human : W.kind h = .human
  human' : W'.kind h' = .human
  unit : C.chance h = C'.chance h'

namespace LifeEvent

variable {W W' : World} {C : Contract W} {C' : Contract W'}

/-- **A life event keeps a lineage's standing**: whatever the copy counts before and after, the lineage of a being that
is not an animal weighs one individual on either side. -/
theorem keeps_standing (E : LifeEvent C C') {b : W.Being} {b' : W'.Being} (hb : W.kind b ≠ .animal)
    (hb' : W'.kind b' ≠ .animal) : (copies b' : ℝ) * C'.chance b' = (copies b : ℝ) * C.chance b := by
  rw [Contract.lineage_weight hb E.human, Contract.lineage_weight hb' E.human', E.unit]

/-- **A fork dilutes each copy**: if the event raises the number of copies, each copy weighs strictly less after it. -/
theorem dilutes (E : LifeEvent C C') {b : W.Being} {b' : W'.Being} (hb : W.kind b ≠ .animal)
    (hb' : W'.kind b' ≠ .animal) (hk : copies b < copies b') : C'.chance b' < C.chance b := by
  rw [Contract.copy_chance hb E.human, Contract.copy_chance hb' E.human', ← E.unit]
  have h0 : (0 : ℝ) < copies b := by exact_mod_cast copies_pos b
  have h1 : (0 : ℝ) < copies b' := by exact_mod_cast copies_pos b'
  have hk' : (copies b : ℝ) < copies b' := by exact_mod_cast hk
  rw [div_lt_div_iff₀ h1 h0]
  exact mul_lt_mul_of_pos_left hk' (C.chance_pos E.h)

end LifeEvent

/-! ## Territory -/

/-- **Territory**: each level governs a set of places; every being a level reaches is in its territory, and the level
sits there. A premise structure beside `Levels`, whose fields stay. -/
structure Territory {W : World} {C : Contract W} (V : Levels C) where
  territory : C.Level → Set Place
  scope_in : ∀ j b, b ∈ C.scope j → W.place b ∈ territory j
  seat_in : ∀ j, V.seat j ∈ territory j

/-- Every being a task affects lives in the territory of each level able to handle it. -/
theorem Territory.affected_in {W : World} {C : Contract W} {V : Levels C} (T : Territory V) {j : C.Level}
    {t : C.Task} (h : C.able j t) {b : W.Being} (hb : b ∈ C.affected t) : W.place b ∈ T.territory j :=
  T.scope_in j b (C.able_scope j t h hb)

/-! ## The victims' fund inside the contract (for Lex.Sanctions)

Fines go to the victim up to half the harm; any excess, and fines without an identifiable victim, go to
the victims' fund, which general revenue tops up. Lex.Criminal and Lex.Sanctions kept the fund outside the contract.
`Fund` books it inside: each being's welfare is what it gets without the fund (`base`) plus what the fund pays it
(`payout`, to victims) less what it pays into the fund from general revenue (`levy`, by taxpayers); the fund balances
(payouts are fines paid in plus the levy). Whatever the split of a fine between the victim and the fund, the victim is
made whole and the taxpayers' total levy is the harm less the fine (`Fund.victim_whole`, `Fund.levy_eq_of_split`), so
the split changes no being's welfare where the levy is shared alike (`Fund.welfare_eq_of_split`): it is an
accounting DEFAULT, now inside the veil. Every contract has a fund (`Fund.none`), so the premise restricts nothing by
itself. -/

/-- **The victims' fund** (a premise structure over a contract). -/
structure Fund {W : World} (C : Contract W) where
  victims : Finset W.Being
  payers : Finset W.Being
  /-- What each being gets without the fund's flows (its own fine paid, a victim's direct share received). -/
  base : C.Law → C.State → W.Being → ℝ
  /-- The part of the fines paid into the fund. -/
  fromFines : C.Law → C.State → ℝ
  /-- What each taxpayer pays into the fund from general revenue. -/
  levy : C.Law → C.State → W.Being → ℝ
  /-- What the fund pays each victim. -/
  payout : C.Law → C.State → W.Being → ℝ
  fromFines_nonneg : ∀ l s, 0 ≤ fromFines l s
  levy_nonneg : ∀ l s b, 0 ≤ levy l s b
  payout_nonneg : ∀ l s b, 0 ≤ payout l s b
  levy_out : ∀ l s b, b ∉ payers → levy l s b = 0
  payout_out : ∀ l s b, b ∉ victims → payout l s b = 0
  /-- The fund balances: its payouts are the fines paid in plus the levy. -/
  balance : ∀ l s, ∑ b ∈ victims, payout l s b = fromFines l s + ∑ b ∈ payers, levy l s b
  /-- The fund is inside the contract: welfare counts its flows. -/
  welfare_eq : ∀ l s b, C.welfare l s b = base l s b + payout l s b - levy l s b

namespace Fund

variable {W : World} {C : Contract W}

/-- **Every contract has a fund**: the empty one, with no flows. -/
def none (C : Contract W) : Fund C where
  victims := ∅
  payers := ∅
  base := C.welfare
  fromFines _ _ := 0
  levy _ _ _ := 0
  payout _ _ _ := 0
  fromFines_nonneg _ _ := le_rfl
  levy_nonneg _ _ _ := le_rfl
  payout_nonneg _ _ _ := le_rfl
  levy_out _ _ _ _ := rfl
  payout_out _ _ _ _ := rfl
  balance _ _ := by simp
  welfare_eq _ _ _ := by ring

/-- **The taxpayers pay what the fines do not cover.** -/
theorem levy_total (F : Fund C) (l : C.Law) (s : C.State) :
    ∑ b ∈ F.payers, F.levy l s b = ∑ b ∈ F.victims, F.payout l s b - F.fromFines l s := by
  rw [F.balance]; ring

/-- **The fund makes the victim whole, whatever the split**: a victim that loses `h`, receives its
direct share `x` of the fine (in its base) and is paid the rest of its loss by the fund, pays no levy, ends at what it
had without the offence. -/
theorem victim_whole (F : Fund C) {l : C.Law} {s : C.State} {v : W.Being} {w h x : ℝ}
    (hbase : F.base l s v = w - h + x) (hpay : F.payout l s v = h - x) (hlevy : F.levy l s v = 0) :
    C.welfare l s v = w := by
  rw [F.welfare_eq, hbase, hpay, hlevy]; ring

/-- **The taxpayers' total levy is the harm less the fine, whatever the split**: with one victim, paid
the rest of its loss `h - x`, and the rest of the fine `F - x` paid into the fund, the levy is `h - F`. -/
theorem levy_eq_of_split (K : Fund C) {l : C.Law} {s : C.State} {v : W.Being} {h F x : ℝ} (hvic : K.victims = {v})
    (hpay : K.payout l s v = h - x) (hfines : K.fromFines l s = F - x) :
    ∑ b ∈ K.payers, K.levy l s b = h - F := by
  rw [K.levy_total, hvic, Finset.sum_singleton, hpay, hfines]; ring

/-- **The split changes no being's welfare** (the fund inside the veil). Two laws with the same bases outside the
victim, the victim made whole under both, and the same levy on each taxpayer, give every being the same welfare; so the
veil judges them alike (`Contract.justified_congr`). -/
theorem welfare_eq_of_split (K : Fund C) {l l' : C.Law} {v : W.Being}
    (hbase : ∀ s b, b ≠ v → K.base l s b = K.base l' s b)
    (hpay : ∀ s b, b ≠ v → K.payout l s b = K.payout l' s b)
    (hlevy : ∀ s b, K.levy l s b = K.levy l' s b)
    (hv : ∀ s, C.welfare l s v = C.welfare l' s v) : ∀ s b, C.welfare l s b = C.welfare l' s b := by
  intro s b
  by_cases hb : b = v
  · rw [hb]; exact hv s
  · rw [K.welfare_eq, K.welfare_eq, hbase s b hb, hpay s b hb, hlevy s b]

end Fund

/-! ## Collective offices (for Lex.Organs)

`Holders` gives each office one holder. A chamber, a jury, an assembly or a bench is held by a body: `Bodies` gives
each office a finite set of members, all actors, and a quota (the number of votes that carry its acts). The body errs
in a state when bad members alone can carry an act (`Errs`): at least `quota` of its members are bad. One holder with
quota 1 is the old case (`Bodies.ofHolders`, `ofHolders_errs_iff`); recusing a member never makes a body more likely
to err (`errs_of_recuse`, `errChance_recuse_le`); a check comes from a body none of whose members is under common
control with a member of the body it checks (`CheckedBodies`, which with single holders is `CheckedC`'s first two
clauses). -/

/-- **Collective offices**: each office's members and quota. -/
structure Bodies {W : World} (C : Contract W) where
  members : C.Office → Finset W.Being
  members_actor : ∀ o, ∀ b ∈ members o, W.actor b
  quota : C.Office → ℕ
  quota_pos : ∀ o, 0 < quota o
  quota_le : ∀ o, quota o ≤ (members o).card

namespace Bodies

variable {W : World} {C : Contract W}

open Classical in
/-- The body of the office `o` **errs** in the state `s`: at least `quota o` of its members are bad, so bad members
alone can carry its acts. -/
def Errs (B : Bodies C) (o : C.Office) (s : C.State) : Prop :=
  B.quota o ≤ ((B.members o).filter (C.bad s ·)).card

open Classical in
/-- The chance that the body errs. -/
noncomputable def errChance (B : Bodies C) (o : C.Office) : ℝ :=
  ∑ s ∈ C.states.filter (B.Errs o), C.prob s

/-- **One holder is a body of one** with quota 1. -/
def ofHolders (H : Holders C) : Bodies C where
  members o := {H.holder o}
  members_actor o b hb := by rw [Finset.mem_singleton.1 hb]; exact H.holder_actor o
  quota _ := 1
  quota_pos _ := one_pos
  quota_le _ := by simp

open Classical in
/-- A body of one errs exactly when its holder is bad. -/
theorem ofHolders_errs_iff (H : Holders C) (o : C.Office) (s : C.State) :
    (ofHolders H).Errs o s ↔ C.bad s (H.holder o) := by
  unfold Errs ofHolders
  simp only
  rw [Finset.filter_singleton]
  split_ifs with h <;> simp [h]

/-- With a body of one, the chance of error is its holder's chance of being bad. -/
theorem errChance_ofHolders (H : Holders C) (o : C.Office) : (ofHolders H).errChance o = C.pBad (H.holder o) := by
  classical
  unfold errChance Contract.pBad
  exact Finset.sum_congr (Finset.filter_congr fun s _ => ofHolders_errs_iff H o s) fun _ _ => rfl

open Classical in
/-- **Recusal inside a body**: the member `b` stands down from the office `o` (the quota stays, as long as the members
left can meet it). -/
noncomputable def recuse (B : Bodies C) (o : C.Office) (b : W.Being) (hq : B.quota o ≤ ((B.members o).erase b).card) : Bodies C where
  members o' := if o' = o then (B.members o).erase b else B.members o'
  members_actor o' b' hb' := by
    split_ifs at hb' with h
    · exact B.members_actor o' b' (h ▸ Finset.mem_of_mem_erase hb')
    · exact B.members_actor o' b' hb'
  quota := B.quota
  quota_pos := B.quota_pos
  quota_le o' := by
    split_ifs with h
    · exact h ▸ hq
    · exact B.quota_le o'

open Classical in
/-- **Recusal never makes a body err where it did not**: fewer members, at most as many bad ones. -/
theorem errs_of_recuse (B : Bodies C) {o : C.Office} {b : W.Being} (hq : B.quota o ≤ ((B.members o).erase b).card)
    {o' : C.Office} {s : C.State} (h : (B.recuse o b hq).Errs o' s) : B.Errs o' s := by
  unfold Errs at *
  refine h.trans (Finset.card_le_card fun x hx => ?_)
  simp only [recuse, Finset.mem_filter] at hx ⊢
  split_ifs at hx with ho
  · exact ⟨ho ▸ Finset.mem_of_mem_erase hx.1, hx.2⟩
  · exact hx

open Classical in
/-- **Recusal never raises a body's chance of error.** -/
theorem errChance_recuse_le (B : Bodies C) {o : C.Office} {b : W.Being}
    (hq : B.quota o ≤ ((B.members o).erase b).card) (o' : C.Office) :
    (B.recuse o b hq).errChance o' ≤ B.errChance o' := by
  classical
  unfold errChance
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun s hs => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, B.errs_of_recuse hq (Finset.mem_filter.1 hs).2⟩)
    fun s _ _ => (C.prob_pos s).le

/-- Two bodies are **under separate control** when no member of one is under common control with a member of the
other. -/
def Separate (B : Bodies C) (K : Control C) (o o' : C.Office) : Prop :=
  ∀ b ∈ B.members o, ∀ b' ∈ B.members o', ¬ K.Same b b'

/-- **P3 with collective offices**: every office can be stopped by an office whose body is under separate control,
and every coercive act needs the concurrence of two offices whose bodies are under separate control. -/
def CheckedBodies (B : Bodies C) (K : Control C) (l : C.Law) : Prop :=
  (∀ o, ∃ o', B.Separate K o' o ∧ C.checks l o' o) ∧
  (∀ a, C.coercive a → ∃ o o', B.Separate K o o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a)

/-- **With single holders, checks by bodies are version 3's checks with common control** (its first two clauses). -/
theorem checkedBodies_ofHolders_iff (H : Holders C) (K : Control C) (l : C.Law) :
    CheckedBodies (ofHolders H) K l ↔
      (∀ o, ∃ o', ¬ K.Same (H.holder o') (H.holder o) ∧ C.checks l o' o) ∧
      (∀ a, C.coercive a → ∃ o o', ¬ K.Same (H.holder o) (H.holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) := by
  have hsep : ∀ o o', (ofHolders H).Separate K o o' ↔ ¬ K.Same (H.holder o) (H.holder o') := fun o o' => by
    simp [Separate, ofHolders]
  simp only [CheckedBodies, hsep]

end Bodies

end Lex

/-! # Version 5

What Animals, SpecialPart, Defences, Elections, Employment, CostBenefit, DoubleDistortion, Standing, SocialInsurance,
ContractsII, Policing, PublicDebt and TaxBases asked of the core. `World` and `Contract` keep every field; everything new is a definition, a lemma or a
premise structure.
- **A third priority rule** (`Lex.Defences`): the rule against killing an innocent to save others
  (`SacrificeRule`) joins `TRules`, after the torture rule; it binds only where its derivation fails
  (`orderL_tRules_eq_v4`, `orderL_tRules_eq_order`). Version 4's two-rule list is `TRulesV4`.
- **The open class of kinds** (`Lex.Standing`): `OpenWorld`, whose kinds are any type, the four listed kinds
  among them (`listed`). The rule by kind holds for the listed kinds (`person_listed`: individuals, AIs and merged
  beings are persons, animals are not); a being of a kind outside the list holds standing by its capacity class
  (`person`). W5 is a premise about terrestrial beings (`OpenWorld.earth_now`). Every core contract is an
  open world (`OpenWorld.ofCore`), and the change is conservative (`OpenVeil.justified_ofContract`). Premise K
  (`ByCapacity`) enters as a premise only, never as the standing rule.
- **One hidden-ability premise** (`HiddenAbility`): the beings of a group are of types the law cannot see, each gets
  its type's utility in the allocation the law makes, and every admissible allocation is some feasible law's.
  `Tax.TwoTypes`, `Tax.TwoTypesS`, `DoubleDistortion.TaxRule`, `TaxBases.TwoTypesX` and `TaxBases.NTypes` are its
  instances (`toHidden`).
- **Shared tools moved here** (each once; the modules keep deprecated aliases): relief from suffering and step 1
  against a law (`Relieves`, `reweigh`, `not_protectsExAnte_of`); habitats (`Dependent`, `floor_protects_habitat`);
  pairs that change with the state (`PairShift`, `prefers_of_pairs`) and a loss outside the pair
  (`superior_of_pair_rest`); insurance at equal means (`not_justified_of_insurable`); a pair's joint cost
  (`JointCost`); curtailments that stand (`stands_of_harm`, of which version 4's `mandate_stands` is the case of another
  being; `exAnteFreedomStrict_of_weighed`); a market's surplus (`Surplus`, `Transfers.not_justified_of_surplus`);
  losses in infinitely many generations (`netGain_eventually_neg`); regressive comparisons
  (`not_superior_of_regressive`, `screen_verdict`, `distWeight`); standing rules (`ruleGain`, `Band`, `ExactRule`,
  `band_rejected`) and weightings (`Weighting`, `Weighting.weighting_decides`); a shift between two groups (`Shift`);
  the weight of an event (`chanceOf`) and the count of bad actors (`badCount`); a rate on one base (`RateLaws`,
  `Justified.not_past_peak`); the quasi-option value (`qov_nonneg`, one for `Lex.CostBenefit` and `Lex.Animals`).
-/

namespace Lex

/-! ## The quasi-option value (from `Lex.CostBenefit`, with `Lex.Animals`' strict and exact forms) -/

section Option

open Contract (lot lot_mono)

variable {σ : Type*} {S : Finset σ} {π : σ → ℝ}

/-- **The quasi-option value is never negative** (Arrow and Fisher 1974; Henry 1974). With chances `π` adding up to
one, the expected value of choosing after learning, `∑ π max a (v s)`, is at least the value of choosing now on the
expectation, `max a (∑ π v)`. -/
theorem qov_nonneg (hπ : ∀ s ∈ S, 0 ≤ π s) (h1 : ∑ s ∈ S, π s = 1) (a : ℝ) (v : σ → ℝ) :
    max a (∑ s ∈ S, π s * v s) ≤ ∑ s ∈ S, π s * max a (v s) := by
  refine max_le ?_ ?_
  · calc a = ∑ s ∈ S, π s * a := by rw [← Finset.sum_mul, h1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (le_max_left _ _) (hπ s hs)
  · exact Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (le_max_right _ _) (hπ s hs)

/-- **Without learning there is no quasi-option value.** If the value of preserving is known (the same in every
state), choosing later is worth exactly choosing now. -/
theorem qov_zero_of_const (h1 : ∑ s ∈ S, π s = 1) (a c : ℝ) :
    ∑ s ∈ S, π s * max a c = max a (∑ s ∈ S, π s * c) := by
  rw [← Finset.sum_mul, ← Finset.sum_mul, h1, one_mul, one_mul]

/-- **Keeping the option dominates committing, state by state** (every chooser). Preserving now and deciding after
learning gives `p₁ + max d₂ (v s)`; committing to preserve for good gives `p₁ + v s`; preserving now and developing
later for sure gives `p₁ + d₂`. Every chooser values the flexible plan at least as much as either commitment. -/
theorem flexible_ge {φ : ℝ → ℝ} (hφ : Chooser φ) (hπ : ∀ s ∈ S, 0 ≤ π s) (p₁ d₂ : ℝ) (v : σ → ℝ) :
    lot S π φ (fun s => p₁ + v s) ≤ lot S π φ (fun s => p₁ + max d₂ (v s)) ∧
      lot S π φ (fun _ => p₁ + d₂) ≤ lot S π φ (fun s => p₁ + max d₂ (v s)) :=
  ⟨lot_mono hπ hφ.1 fun s _ => by linarith [le_max_right d₂ (v s)],
    lot_mono hπ hφ.1 fun s _ => by linarith [le_max_left d₂ (v s)]⟩

/-- **Henry's bias: the static test errs only toward the irreversible act** (every chooser). Whenever a chooser's
static test (irreversible development `D` against a commitment to preserve, `P` or `Q`) favours preservation, the test
that values the option to decide later favours it too; the converse fails (`Models.qov_reverses`). -/
theorem henry_bias {φ : ℝ → ℝ} (hφ : Chooser φ) (hπ : ∀ s ∈ S, 0 ≤ π s) (p₁ d₂ : ℝ) (v D : σ → ℝ)
    (h : lot S π φ D ≤ lot S π φ (fun s => p₁ + v s) ∨ lot S π φ D ≤ lot S π φ (fun _ => p₁ + d₂)) :
    lot S π φ D ≤ lot S π φ (fun s => p₁ + max d₂ (v s)) := by
  obtain ⟨h1, h2⟩ := flexible_ge hφ hπ p₁ d₂ v
  rcases h with h | h
  · exact h.trans h1
  · exact h.trans h2

/-- **The quasi-option value is positive when the value may fall on either side.** If the species may be worth more
than `d` (in some state of positive chance) and may be worth less (in another), keeping it while learning is worth
strictly more than any decision made now. -/
theorem option_gt (hπ : ∀ s ∈ S, 0 < π s) (hm : ∑ s ∈ S, π s = 1) {X : σ → ℝ} {d : ℝ} {s₁ s₂ : σ}
    (h1 : s₁ ∈ S) (h2 : s₂ ∈ S) (hX1 : d < X s₁) (hX2 : X s₂ < d) :
    max (∑ s ∈ S, π s * X s) d < ∑ s ∈ S, π s * max (X s) d := by
  refine max_lt ?_ ?_
  · exact Finset.sum_lt_sum (fun s hs => mul_le_mul_of_nonneg_left (le_max_left _ _) (hπ s hs).le)
      ⟨s₂, h2, mul_lt_mul_of_pos_left (by rw [max_eq_right hX2.le]; exact hX2) (hπ s₂ h2)⟩
  · calc d = ∑ s ∈ S, π s * d := by rw [← Finset.sum_mul, hm, one_mul]
      _ < ∑ s ∈ S, π s * max (X s) d :=
          Finset.sum_lt_sum (fun s hs => mul_le_mul_of_nonneg_left (le_max_right _ _) (hπ s hs).le)
            ⟨s₁, h1, mul_lt_mul_of_pos_left (by rw [max_eq_left hX1.le]; exact hX1) (hπ s₁ h1)⟩

/-- **When to wait (exact).** Waiting to learn the species' value costs `κ`. Keeping it and deciding later beats
destroying it now exactly when `κ` is below the expected excess of its value over the gain `d`, `E max(X − d, 0)`. -/
theorem option_value_iff (hm : ∑ s ∈ S, π s = 1) (X : σ → ℝ) (d κ : ℝ) :
    d < ∑ s ∈ S, π s * max (X s) d - κ ↔ κ < ∑ s ∈ S, π s * max (X s - d) 0 := by
  have e : ∑ s ∈ S, π s * max (X s) d = d + ∑ s ∈ S, π s * max (X s - d) 0 := by
    have : ∀ s ∈ S, π s * max (X s) d = π s * d + π s * max (X s - d) 0 := by
      intro s _
      rw [← mul_add]
      congr 1
      rcases le_total (X s) d with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]; ring
      · rw [max_eq_left h, max_eq_left (by linarith)]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul, hm, one_mul]
  rw [e]
  constructor <;> intro h <;> linarith

end Option

/-! ## The open class of kinds (from `Lex.Standing`) -/

/-- **The open class of kinds: the world premises in open form** (from `Lex.Standing`).
The core's `World` with the kinds an open class `K`, the four listed kinds among them, and a capacity class `person` (the
capacities of an individual, an AI or a merged being: to take part in an agreement and judge its own good). The fields
restate the core's premises:
- `listed k = some k₀`: the kind `k` is the listed kind `k₀` (an individual, an AI, a merged being, an animal); a kind
  outside the list (an extraterrestrial, a new hybrid) has `listed k = none`;
- **The rule by kind stands for the listed kinds** (`person_listed`: a being of a listed kind is a person exactly when
  its kind is not the animal); a being of a kind outside the list is a person or not by its capacities alone: it holds
  standing by its capacity class;
- W1′ `lives`: every being lives in a substrate its kind can live in (`Lives`, per kind; the listed kinds as in the
  core, `lives_listed`);
- W3′ `ground`: a being holds standing as a person or as a sentient being;
- W4′ `party_person`: only persons take part in making the contract;
- **W5′ `earth_now`**: every TERRESTRIAL being of the present generation is on Earth, so that
  extraterrestrial life of the present generation can hold positions;
- W6, W7′: finitely many beings up to each generation and in each lineage; copies are of one capacity class; beings
  that cannot be copied are single;
- the standing axioms, by class: the veil's chances split a lineage's standing equally among its copies; persons have
  equal standing; every being that is not a person has less than every person.
Premise K (standing by capacity for every being, `ByCapacity`) is NOT the standing rule here: it enters only as
a premise where a module states it. -/
structure OpenWorld (K : Type) where
  Being : Type
  kind : Being → K
  listed : K → Option Kind
  Lives : K → Substrate → Prop
  substrate : Being → Substrate
  place : Being → Place
  gen : Being → ℕ
  terrestrial : Being → Prop
  sentient : Being → Prop
  party : Being → Prop
  person : Being → Prop
  copyable : Being → Prop
  Lineage : Type
  lineage : Being → Lineage
  chance : Being → ℝ
  standing : Lineage → ℝ
  lives : ∀ b, Lives (kind b) (substrate b)
  lives_listed : ∀ k k₀, listed k = some k₀ → ∀ s, Lives k s ↔ k₀.Lives s
  person_listed : ∀ b k₀, listed (kind b) = some k₀ → (person b ↔ k₀ ≠ .animal)
  finite_upto : ∀ T, {b | gen b ≤ T}.Finite
  finite_lineage : ∀ L, {b | lineage b = L}.Finite
  ground : ∀ b, person b ∨ sentient b
  party_person : ∀ b, party b → person b
  earth_now : ∀ b, gen b = 0 → terrestrial b → place b = .earth
  lineage_person : ∀ b b', lineage b = lineage b' → (person b ↔ person b')
  lineage_single : ∀ b b', lineage b = lineage b' → ¬ copyable b → b = b'
  chance_pos : ∀ b, 0 < chance b
  standing_split : ∀ L, ∑ b ∈ (finite_lineage L).toFinset, chance b = standing L
  copies_equal : ∀ b b', lineage b = lineage b' → chance b = chance b'
  persons_equal : ∀ b b', person b → person b' → standing (lineage b) = standing (lineage b')
  lower : ∀ b b', ¬ person b → person b' → standing (lineage b) < standing (lineage b')

namespace OpenWorld

variable {K : Type} (O : OpenWorld K)

/-- The positions behind the veil over the horizon `T`: the beings of generations `0, …, T`. -/
noncomputable def upto (T : ℕ) : Finset O.Being := (O.finite_upto T).toFinset

/-- A being is within the horizon `T` exactly when its generation is at most `T`. -/
theorem mem_upto {T : ℕ} {b : O.Being} : b ∈ O.upto T ↔ O.gen b ≤ T := by
  simp [upto]

/-- **The rule by kind, for the listed kinds (1)**: individuals, AIs and merged beings have equal standing. -/
theorem listed_persons_equal {b b' : O.Being} {k k' : Kind} (hb : O.listed (O.kind b) = some k)
    (hb' : O.listed (O.kind b') = some k') (hk : k ≠ .animal) (hk' : k' ≠ .animal) :
    O.standing (O.lineage b) = O.standing (O.lineage b') :=
  O.persons_equal b b' ((O.person_listed b k hb).2 hk) ((O.person_listed b' k' hb').2 hk')

/-- **The rule by kind, for the listed kinds (2)**: an animal has less standing than an individual. -/
theorem listed_animal_lower {a h : O.Being} (ha : O.listed (O.kind a) = some .animal)
    (hh : O.listed (O.kind h) = some .human) : O.standing (O.lineage a) < O.standing (O.lineage h) :=
  O.lower a h (fun hp => (O.person_listed a .animal ha).1 hp rfl)
    ((O.person_listed h .human hh).2 (by decide))

/-- **A kind outside the list holds standing by its capacity class**: such a being that is a person has a person's
standing, and one that is not has less than every person. -/
theorem unlisted_by_class {b h : O.Being} (hh : O.person h) :
    (O.person b → O.standing (O.lineage b) = O.standing (O.lineage h)) ∧
      (¬ O.person b → O.standing (O.lineage b) < O.standing (O.lineage h)) :=
  ⟨fun hb => O.persons_equal b h hb hh, fun hb => O.lower b h hb hh⟩

/-- **The open form contains the core.** Every core contract with an individual gives an open world: the kinds are
the core's four, all listed, the persons are the beings that are not animals, every being is terrestrial, and the
chances and standings are the contract's. -/
def ofCore {W : World} (C : Contract W) {h : W.Being} (hh : W.kind h = .human) : OpenWorld Kind where
  Being := W.Being
  kind := W.kind
  listed := some
  Lives := Kind.Lives
  substrate := W.substrate
  place := W.place
  gen := W.gen
  terrestrial _ := True
  sentient := W.sentient
  party := W.party
  person b := W.kind b ≠ .animal
  copyable b := W.kind b = .ai ∨ W.kind b = .merged
  Lineage := W.Lineage
  lineage := W.lineage
  chance := C.chance
  standing := C.standing
  lives := W.lives
  lives_listed k k₀ hk s := by
    have e : k = k₀ := Option.some_injective _ hk
    rw [e]
  person_listed b k₀ hk := by
    have e : W.kind b = k₀ := Option.some_injective _ hk
    rw [e]
  finite_upto := W.finite_upto
  finite_lineage := W.finite_lineage
  ground b := by
    by_cases hb : W.kind b = .animal
    · exact Or.inr (W.animal_sentient b hb)
    · exact Or.inl hb
  party_person b hp ha := W.animal_not_party b ha hp
  earth_now b h0 _ := W.earth_now b h0
  lineage_person b b' hl := by rw [W.lineage_kind b b' hl]
  lineage_single b b' hl hc := W.lineage_single b b' hl (by cases hk : W.kind b <;> simp_all)
  chance_pos := C.chance_pos
  standing_split := C.standing_split
  copies_equal := C.copies_equal
  persons_equal := C.persons_equal
  lower b b' hb hb' :=
    (C.animal_lower b h (not_not.1 hb) hh).trans_eq (C.persons_equal h b' (by rw [hh]; decide) hb')

/-- In the open form of a core contract every kind is listed: no being of a core world is of a kind outside the
list, and every being is terrestrial (W5 of the core is W5′ with every being terrestrial). -/
theorem ofCore_listed {W : World} (C : Contract W) {h : W.Being} (hh : W.kind h = .human) (b : W.Being) :
    (ofCore C hh).listed ((ofCore C hh).kind b) = some (W.kind b) ∧ (ofCore C hh).terrestrial b :=
  ⟨rfl, trivial⟩

end OpenWorld

open Filter in
/-- **The veil over an open world**: laws, states and welfare, as in the core's `Contract`. The veil reads only the
positions, their generations and chances, the states and the welfare: never the kinds. -/
structure OpenVeil {K : Type} (O : OpenWorld K) where
  Law : Type
  feasible : Set Law
  State : Type
  states : Finset State
  mem_states : ∀ s, s ∈ states
  prob : State → ℝ
  prob_pos : ∀ s, 0 < prob s
  welfare : Law → State → O.Being → ℝ

namespace OpenVeil

open Filter

variable {K : Type} {O : OpenWorld K} (V : OpenVeil O)

/-- What a law is worth to the chooser `φ` behind the veil over the horizon `T` (as `Contract.value`). -/
noncomputable def value (T : ℕ) (φ : ℝ → ℝ) (l : V.Law) : ℝ :=
  ∑ s ∈ V.states, ∑ b ∈ O.upto T, V.prob s * O.chance b * φ (V.welfare l s b)

/-- Every chooser weakly prefers `l` to `l'` over every long enough horizon (as `Contract.Prefers`). -/
def Prefers (l l' : V.Law) : Prop :=
  ∀ᶠ T in atTop, ∀ φ, Chooser φ → V.value T φ l' ≤ V.value T φ l

/-- `l` is superior to `l'` (as `Contract.Superior`). -/
def Superior (l l' : V.Law) : Prop :=
  V.Prefers l l' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, V.value T φ l' < V.value T φ l

variable {V} in
/-- A uniform preference gives each chooser's eventual preference (as `Contract.Prefers.apply`). -/
theorem Prefers.apply {l l' : V.Law} (h : V.Prefers l l') (φ : ℝ → ℝ) (hφ : Chooser φ) :
    ∀ᶠ T in atTop, V.value T φ l' ≤ V.value T φ l :=
  h.mono fun _ hT => hT φ hφ

/-- The contract under the veil does not reject `l` (as `Contract.Justified`). -/
def Justified (l : V.Law) : Prop :=
  l ∈ V.feasible ∧ ∀ l' ∈ V.feasible, ¬ V.Superior l' l

/-- `l'` is better than `l` for some being in some state, and worse for none (as `Contract.ParetoBetter`). -/
def ParetoBetter (l' l : V.Law) : Prop :=
  (∀ s b, V.welfare l s b ≤ V.welfare l' s b) ∧ ∃ s b, V.welfare l s b < V.welfare l' s b

/-- **Pareto in the open form (every chooser).** A law better for some being and worse for none is superior, whatever
the kinds of the beings. -/
theorem superior_of_paretoBetter {l l' : V.Law} (h : V.ParetoBetter l l') : V.Superior l l' := by
  have hw : ∀ s b, 0 < V.prob s * O.chance b := fun s b => mul_pos (V.prob_pos s) (O.chance_pos b)
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (h.1 s b)) (hw s b).le
  · obtain ⟨s, b, hb⟩ := h.2
    refine Filter.eventually_atTop.2 ⟨O.gen b, fun T hT => ?_⟩
    refine Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (h.1 s' c) (hw s' c).le) ⟨s, V.mem_states s, ?_⟩
    refine Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (h.1 s c) (hw s c).le) ?_
    exact ⟨b, O.mem_upto.2 hT, mul_lt_mul_of_pos_left hb (hw s b)⟩

/-- **Pareto rejects, in the open form (every chooser).** -/
theorem not_justified_of_better {l l' : V.Law} (hl' : l' ∈ V.feasible) (h : V.ParetoBetter l' l) :
    ¬ V.Justified l :=
  fun hj => hj.2 l' hl' (V.superior_of_paretoBetter h)

/-- The veil of a core contract, read over its open world. -/
def ofContract {W : World} (C : Contract W) {h : W.Being} (hh : W.kind h = .human) :
    OpenVeil (OpenWorld.ofCore C hh) :=
  ⟨C.Law, C.feasible, C.State, C.states, C.mem_states, C.prob, C.prob_pos, C.welfare⟩

/-- **The change is conservative.** Over a core contract, the open form's veil justifies exactly the laws the core's
veil justifies. -/
theorem justified_ofContract {W : World} (C : Contract W) {h : W.Being} (hh : W.kind h = .human) (l : C.Law) :
    (ofContract C hh).Justified l ↔ C.Justified l :=
  Iff.rfl

end OpenVeil

namespace Contract

variable {W : World} {C : Contract W}

open Filter

/-! ## Step 1: relief from suffering (from `Lex.Animals`) and step 1 against a law (from `Lex.Defences`) -/

/-- **`l'` relieves the animal `a` of `l`'s suffering.** `l'` is feasible; in some state it spares `a` some of the
suffering `l` imposes; `a` is better off under it ex ante; and under it no being bears as much expected suffering as
`a` bears under `l`. What others gain in goods under `l` does not enter. -/
structure Relieves (C : Contract W) (l' l : C.Law) (a : W.Being) : Prop where
  feasible : l' ∈ C.feasible
  spares : ∃ s, C.suffering l' s a < C.suffering l s a
  better : C.expWelfare l a < C.expWelfare l' a
  below : ∀ b, Contract.expSuffering C l' b < Contract.expSuffering C l a

/-- **A law a being could be relieved of fails step 1, if the being does not consent** (every weighting). If some
feasible law relieves `a` of `l`'s suffering and `a` does not consent to it under `l` in any state, `l` does not protect
ex ante: `a` is better off under the relieving law, and nobody suffers as much under it. -/
theorem Relieves.not_protectsExAnte_of_nc {l l' : C.Law} {a : W.Being} (hnc : ∀ s, ¬ C.consents l s a)
    (h : Relieves C l' l a) : ¬ Contract.ProtectsExAnte C l := by
  intro hp
  obtain ⟨s, hs⟩ := h.spares
  rcases hp s a l' h.feasible hs with hc | hw | ⟨b, hb⟩
  · exact hnc s hc
  · exact absurd hw (not_le.2 h.better)
  · exact absurd hb (not_le.2 (h.below b))

/-- **A law an animal could be relieved of fails step 1 (every weighting).** If some feasible law relieves an animal
of `l`'s suffering, `l` does not protect ex ante: the animal cannot consent (W4), it is better off under the relieving
law, and nobody suffers as much under it. -/
theorem Relieves.not_protectsExAnte {l l' : C.Law} {a : W.Being} (ha : W.kind a = .animal)
    (h : Relieves C l' l a) : ¬ Contract.ProtectsExAnte C l :=
  h.not_protectsExAnte_of_nc fun s hc => W.animal_not_party a ha (C.consents_party l s a hc)

/-- **Such a law never passes the cascade.** If some justified law protects ex ante, no law the cascade admits leaves
an animal suffering that a feasible law would relieve, whatever the institutions and the floor. -/
theorem Relieves.not_mem_cascade {l l' : C.Law} {a : W.Being} (ha : W.kind a = .animal) (h : Relieves C l' l a)
    (h0 : ∃ l₀, C.Justified l₀ ∧ Contract.ProtectsExAnte C l₀) (I : Institutions C) (t : ℝ) :
    l ∉ Contract.Cascade C I t :=
  fun hl => h.not_protectsExAnte ha (Contract.cascade_suffering h0 hl)

/-- **Nor the whole order of decision.** If some law chosen under the paternalism rules (with their fallback) protects ex ante,
the order of decision admits no law an animal could be relieved of. -/
theorem Relieves.not_mem_order {l l' : C.Law} {a : W.Being} (ha : W.kind a = .animal) (h : Relieves C l' l a)
    {I : Institutions C} {t : ℝ} {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    (h0 : ∃ l₀ ∈ {l | C.JustifiedFallback (Contract.PaternalismRules C I.toLiberties bySurrender irreversible) l},
      Contract.ProtectsExAnte C l₀) :
    l ∉ Contract.Order C I t bySurrender irreversible :=
  fun hl => h.not_protectsExAnte ha (Contract.stepFloor_suffering h0 hl)

/-- **Nor the order of decision with a list of priority rules** (version 4's `OrderL`): if some law chosen within the
rules protects ex ante, the order admits no law an animal could be relieved of. -/
theorem Relieves.not_mem_orderL {l l' : C.Law} {a : W.Being} (ha : W.kind a = .animal) (h : Relieves C l' l a)
    {I : Institutions C} {t : ℝ} {rules : List (Set C.Law)}
    (h0 : ∃ l₀ ∈ {l | JustifiedRules C rules l}, Contract.ProtectsExAnte C l₀) :
    l ∉ OrderL C I t rules :=
  fun hl => h.not_protectsExAnte ha (Contract.stepFloor_suffering h0 hl)

/-- **The contract `C` with every position reweighed.** The same laws, states and outcomes, with chances `c` and
standings `σ` that meet the core's axioms on standing: any positive weighting the code might set. -/
def reweigh (C : Contract W) (c : W.Being → ℝ) (σ : W.Lineage → ℝ) (hpos : ∀ b, 0 < c b)
    (hsplit : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, c b = σ L)
    (hcop : ∀ b b', W.lineage b = W.lineage b' → c b = c b')
    (hpers : ∀ b b', W.kind b ≠ .animal → W.kind b' ≠ .animal → σ (W.lineage b) = σ (W.lineage b'))
    (hlow : ∀ b b', W.kind b = .animal → W.kind b' = .human → σ (W.lineage b) < σ (W.lineage b')) :
    Contract W :=
  { C with
    chance := c
    chance_pos := hpos
    standing := σ
    standing_split := hsplit
    copies_equal := hcop
    persons_equal := hpers
    animal_lower := hlow }

/-- **Step 1 is blind to standing (every positive weighting).** Whether a law protects ex ante does not change when
every position is reweighed: protection from suffering compares suffering unweighted by standing.
The veil's own verdict does change with the weights (model M2). -/
theorem protectsExAnte_reweigh (c : W.Being → ℝ) (σ : W.Lineage → ℝ) (hpos : ∀ b, 0 < c b)
    (hsplit : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, c b = σ L)
    (hcop : ∀ b b', W.lineage b = W.lineage b' → c b = c b')
    (hpers : ∀ b b', W.kind b ≠ .animal → W.kind b' ≠ .animal → σ (W.lineage b) = σ (W.lineage b'))
    (hlow : ∀ b b', W.kind b = .animal → W.kind b' = .human → σ (W.lineage b) < σ (W.lineage b'))
    (l : C.Law) :
    Contract.ProtectsExAnte (reweigh C c σ hpos hsplit hcop hpers hlow) l ↔ Contract.ProtectsExAnte C l :=
  Iff.rfl

/-- **Relief is blind to standing.** Whether a law relieves an animal does not change when every position is
reweighed. -/
theorem relieves_reweigh (c : W.Being → ℝ) (σ : W.Lineage → ℝ) (hpos : ∀ b, 0 < c b)
    (hsplit : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, c b = σ L)
    (hcop : ∀ b b', W.lineage b = W.lineage b' → c b = c b')
    (hpers : ∀ b b', W.kind b ≠ .animal → W.kind b' ≠ .animal → σ (W.lineage b) = σ (W.lineage b'))
    (hlow : ∀ b b', W.kind b = .animal → W.kind b' = .human → σ (W.lineage b) < σ (W.lineage b'))
    (l l' : C.Law) (a : W.Being) :
    Relieves (reweigh C c σ hpos hsplit hcop hpers hlow) l' l a ↔ Relieves C l' l a :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

/-- **Step 1 against a law** (protection from suffering, P5 in the qualified form judged ex ante, unweighted by
standing). A law fails to protect ex ante if some feasible law spares some being some of its suffering in some state,
the being does not consent to that suffering, it can expect more under the sparing law (so the suffering is not for its
own greater good), and no being can expect to suffer under the sparing law as much as this being does under the law (so
it is not imposed to spare another at least equal suffering). -/
theorem not_protectsExAnte_of {l l' : C.Law} (hl' : l' ∈ C.feasible) {s : C.State} {b : W.Being}
    (hless : C.suffering l' s b < C.suffering l s b) (hnc : ¬ C.consents l s b)
    (hexp : C.expWelfare l b < C.expWelfare l' b)
    (hno : ∀ b', Contract.expSuffering C l' b' < Contract.expSuffering C l b) : ¬ C.ProtectsExAnte l := by
  intro h
  rcases h s b l' hl' hless with hc | he | ⟨b', hb'⟩
  · exact hnc hc
  · exact absurd he (not_le.2 hexp)
  · exact absurd hb' (not_le.2 (hno b'))

/-- **Step 1 drops such a law.** If some justified law protects ex ante, a law that does not is not admitted by the
cascade (core `Contract.cascade_suffering`). -/
theorem not_mem_cascade_of_not_protects (I : Institutions C) (t : ℝ)
    (h : ∃ l', C.Justified l' ∧ C.ProtectsExAnte l') {l : C.Law} (hl : ¬ C.ProtectsExAnte l) :
    l ∉ Contract.Cascade C I t :=
  fun hm => hl (Contract.cascade_suffering h hm)

/-! ## The mass of the states (from `Lex.Animals`, `Lex.PublicDebt`, `Lex.Standing`) -/

/-- The states have positive total weight, where there is a state. -/
theorem mass_pos [Nonempty C.State] : 0 < mass C := by
  obtain ⟨s⟩ := ‹Nonempty C.State›
  exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, C.mem_states s⟩

/-- The total chance of the states is positive. -/
theorem mass_pos_of (s₀ : C.State) : 0 < Contract.mass C :=
  Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩

/-! ## Habitats (from `Lex.Animals`) -/

/-- **The floor protects the habitat (every weighting).** Under a law that leaves no position below `t` (the
sustainability floor, step 5 of the cascade), if what the being `a` makes of its share is at most `h` of its place's
environment, then `h` of that environment is at least `t`, in every state: the floor applies to animals, so their
habitat is protected as the environment of their place. -/
theorem floor_habitat {t : ℝ} {l : C.Law} (hF : Contract.Floor C t l) {a : W.Being} {h : ℝ → ℝ}
    (hb : ∀ s, C.good a (C.share l s a) (C.env l s (W.place a) (W.gen a)) ≤ h (C.env l s (W.place a) (W.gen a)))
    (s : C.State) : t ≤ h (C.env l s (W.place a) (W.gen a)) := by
  have h1 := hF s a
  rw [C.welfare_eq] at h1
  linarith [hb s, C.suffering_nonneg l s a]

/-- **The habitat level.** If `h` is below `t` at every environment below `e₀`, the floor keeps the environment of
`a`'s place at `e₀` or above, in every state. -/
theorem floor_habitat_level {t e₀ : ℝ} {l : C.Law} (hF : Contract.Floor C t l) {a : W.Being} {h : ℝ → ℝ}
    (hb : ∀ s, C.good a (C.share l s a) (C.env l s (W.place a) (W.gen a)) ≤ h (C.env l s (W.place a) (W.gen a)))
    (hlow : ∀ e, e < e₀ → h e < t) (s : C.State) : e₀ ≤ C.env l s (W.place a) (W.gen a) := by
  by_contra hc
  exact absurd (floor_habitat hF hb s) (not_le.2 (hlow _ (not_le.1 hc)))

/-- **Premise (dependence on a habitat).** At the place `p`, in every generation `n`, some being with property `P`
lives whose goods under `l` are at most `h` of the place's environment. With `P` "is an animal" this is an animal's
habitat; with any `P`, the habitat of beings with standing that depend on it (for species without standing). -/
def Dependent (C : Contract W) (l : C.Law) (p : Place) (h : ℝ → ℝ) (P : W.Being → Prop) : Prop :=
  ∀ n, ∃ a, P a ∧ W.place a = p ∧ W.gen a = n ∧
    ∀ s, C.good a (C.share l s a) (C.env l s p n) ≤ h (C.env l s p n)

/-- **The floor protects the habitat in every generation.** If beings depending on the habitat at `p` live there in
every generation, the floor keeps its environment at `e₀` or above in every generation and every state. -/
theorem floor_protects_habitat {t e₀ : ℝ} {l : C.Law} (hF : Contract.Floor C t l) {p : Place} {h : ℝ → ℝ}
    {P : W.Being → Prop} (hD : Dependent C l p h P) (hlow : ∀ e, e < e₀ → h e < t) (s : C.State) (n : ℕ) :
    e₀ ≤ C.env l s p n := by
  obtain ⟨a, -, hp, hn, hb⟩ := hD n
  have := floor_habitat_level hF (a := a) (h := h) (by rw [hp, hn]; exact hb) hlow s
  rwa [hp, hn] at this

/-! ## Pairs that change with the state (from `Lex.Defences`); a loss outside the pair (from `Lex.ContractsII`) -/

/-- **Splitting a pair and a third member out of a weighted sum (strict).** If two members `x ≠ y` of `U` have the
same nonnegative weight and their values add up to no more under `f` than under `g`, every other member's value is
no more, and a third member `z` of positive weight is strictly worse under `f`, the weighted sum is strictly less. -/
theorem sum_pair_lt_rest {β : Type*} [DecidableEq β] {U : Finset β} {x y z : β} (hx : x ∈ U) (hy : y ∈ U)
    (hz : z ∈ U) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) (w f g : β → ℝ) (hw : ∀ b, 0 ≤ w b)
    (hwxy : w x = w y) (hwz : 0 < w z) (hpair : f x + f y ≤ g x + g y)
    (hrest : ∀ b ∈ U, b ≠ x → b ≠ y → f b ≤ g b) (hlt : f z < g z) :
    ∑ b ∈ U, w b * f b < ∑ b ∈ U, w b * g b := by
  have hy' : y ∈ U.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
  have hz' : z ∈ (U.erase x).erase y := Finset.mem_erase.2 ⟨hzy, Finset.mem_erase.2 ⟨hzx, hz⟩⟩
  have ef := Finset.add_sum_erase U (fun b => w b * f b) hx
  have eg := Finset.add_sum_erase U (fun b => w b * g b) hx
  have ef' := Finset.add_sum_erase (U.erase x) (fun b => w b * f b) hy'
  have eg' := Finset.add_sum_erase (U.erase x) (fun b => w b * g b) hy'
  have h1 : w x * f x + w y * f y ≤ w x * g x + w y * g y := by
    rw [hwxy, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left hpair (hw y)
  have h2 : ∑ b ∈ (U.erase x).erase y, w b * f b < ∑ b ∈ (U.erase x).erase y, w b * g b :=
    Finset.sum_lt_sum (fun b hb => by
      obtain ⟨hby, hb'⟩ := Finset.mem_erase.1 hb
      obtain ⟨hbx, hbU⟩ := Finset.mem_erase.1 hb'
      exact mul_le_mul_of_nonneg_left (hrest b hbU hbx hby) (hw b))
      ⟨z, hz', mul_lt_mul_of_pos_left hlt hwz⟩
  linarith

/-- Every long enough horizon covers both beings of every state's pair. -/
theorem eventually_mem_pairs (x y : C.State → W.Being) :
    ∀ᶠ T in atTop, ∀ s, x s ∈ W.upto T ∧ y s ∈ W.upto T := by
  have h := (Filter.eventually_all_finset C.states).2 fun s _ => Contract.eventually_mem_pair (x s) (y s)
  exact h.mono fun T hT s => hT s (C.mem_states s)

/-- **Pairs that change with the state, for every chooser.** In each state `s` two beings `x s ≠ y s` of equal chance
behind the veil are no better off under `l` than under `l'` (`Contract.PairNoBetter`), and no other being is better
off under `l`. Then every chooser weakly prefers `l'`. The core's `Contract.prefers_of_pair` is the case of a pair
fixed across the states; here the pair may be whoever is the attacker and the victim, the saved and the owner, in each
state. -/
theorem prefers_of_pairs {l l' : C.Law} {x y : C.State → W.Being} (hxy : ∀ s, x s ≠ y s)
    (hch : ∀ s, C.chance (x s) = C.chance (y s)) (hpair : ∀ s, Contract.PairNoBetter C l l' (x s) (y s) s)
    (hrest : ∀ s b, b ≠ x s → b ≠ y s → C.welfare l s b ≤ C.welfare l' s b) : C.Prefers l' l := by
  classical
  refine (eventually_mem_pairs x y).mono fun T hT φ hφ => ?_
  unfold Contract.value
  refine Finset.sum_le_sum fun s _ => ?_
  exact Contract.sum_pair_le (hT s).1 (hT s).2 (hxy s) (fun b => C.prob s * C.chance b)
    (fun b => φ (C.welfare l s b)) (fun b => φ (C.welfare l' s b)) (fun b => (Contract.weight_pos s b).le)
    (by simp only [hch s]) ((hpair s).phi hφ) (fun b _ hbx hby => hφ.1 (hrest s b hbx hby))

/-- **The utilitarian and pairs that change with the state.** Under the hypotheses of `prefers_of_pairs` with the
pair's total no higher under `l` in every state, if in some state the pair gets strictly less in total, or some other
being is strictly worse off, under `l`, the utilitarian strictly prefers `l'` over every long enough horizon. -/
theorem value_id_lt_of_pairs {l l' : C.Law} {x y : C.State → W.Being} (hxy : ∀ s, x s ≠ y s)
    (hch : ∀ s, C.chance (x s) = C.chance (y s))
    (htot : ∀ s, C.welfare l s (x s) + C.welfare l s (y s) ≤ C.welfare l' s (x s) + C.welfare l' s (y s))
    (hrest : ∀ s b, b ≠ x s → b ≠ y s → C.welfare l s b ≤ C.welfare l' s b)
    (hlt : ∃ s, C.welfare l s (x s) + C.welfare l s (y s) < C.welfare l' s (x s) + C.welfare l' s (y s) ∨
      ∃ b, b ≠ x s ∧ b ≠ y s ∧ C.welfare l s b < C.welfare l' s b) :
    ∀ᶠ T in atTop, C.value T id l < C.value T id l' := by
  classical
  obtain ⟨s₀, hs₀⟩ := hlt
  have hev := (eventually_mem_pairs x y).and (eventually_ge_atTop (W.gen (x s₀)))
  rcases hs₀ with hs₀ | ⟨b₀, hb₀x, hb₀y, hb₀⟩
  · refine (eventually_mem_pairs x y).mono fun T hT => ?_
    unfold Contract.value
    refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
    · exact Contract.sum_pair_le (hT s).1 (hT s).2 (hxy s) (fun b => C.prob s * C.chance b)
        (fun b => id (C.welfare l s b)) (fun b => id (C.welfare l' s b)) (fun b => (Contract.weight_pos s b).le)
        (by simp only [hch s]) (htot s) (fun b _ hbx hby => hrest s b hbx hby)
    · exact Contract.sum_pair_lt (hT s₀).1 (hT s₀).2 (hxy s₀) (fun b => C.prob s₀ * C.chance b)
        (fun b => id (C.welfare l s₀ b)) (fun b => id (C.welfare l' s₀ b))
        (fun b => (Contract.weight_pos s₀ b).le) (by simp only [hch s₀]) (Contract.weight_pos s₀ (y s₀)) hs₀
        (fun b _ hbx hby => hrest s₀ b hbx hby)
  · refine ((eventually_mem_pairs x y).and (eventually_ge_atTop (W.gen b₀))).mono fun T ⟨hT, hT₀⟩ => ?_
    unfold Contract.value
    refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
    · exact Contract.sum_pair_le (hT s).1 (hT s).2 (hxy s) (fun b => C.prob s * C.chance b)
        (fun b => id (C.welfare l s b)) (fun b => id (C.welfare l' s b)) (fun b => (Contract.weight_pos s b).le)
        (by simp only [hch s]) (htot s) (fun b _ hbx hby => hrest s b hbx hby)
    · exact sum_pair_lt_rest (hT s₀).1 (hT s₀).2 (W.mem_upto.2 hT₀) (hxy s₀) hb₀x hb₀y
        (fun b => C.prob s₀ * C.chance b) (fun b => id (C.welfare l s₀ b)) (fun b => id (C.welfare l' s₀ b))
        (fun b => (Contract.weight_pos s₀ b).le) (by simp only [hch s₀]) (Contract.weight_pos s₀ b₀)
        (htot s₀) (fun b _ hbx hby => hrest s₀ b hbx hby) hb₀

/-- **Premise (a shift within a pair).** Between the laws `l` and `l'`: in every state `s`, two beings `x s ≠ y s` of
equal standing behind the veil (equal chance) are such that either neither is better off under `l`, or `l` leaves `y s`
no higher than either of the two ends under `l'` while the two get no more in total under `l` (a transfer between them
that gains nothing, or loses); no other being is better off under `l`; and somewhere the pair gets strictly less in
total under `l`, or some other being is strictly worse off. It is read below as self-defence (the attacker and the
victim), necessity with compensation (the saved being and the owner) and killing one to save others from an equal loss
(the innocent and one of the saved). -/
structure PairShift (C : Contract W) (l l' : C.Law) (x y : C.State → W.Being) : Prop where
  ne : ∀ s, x s ≠ y s
  alike : ∀ s, C.chance (x s) = C.chance (y s)
  each : ∀ s, (C.welfare l s (x s) ≤ C.welfare l' s (x s) ∧ C.welfare l s (y s) ≤ C.welfare l' s (y s)) ∨
    (C.welfare l s (y s) ≤ C.welfare l' s (x s) ∧ C.welfare l s (y s) ≤ C.welfare l' s (y s) ∧
      C.welfare l s (x s) + C.welfare l s (y s) ≤ C.welfare l' s (x s) + C.welfare l' s (y s))
  others : ∀ s b, b ≠ x s → b ≠ y s → C.welfare l s b ≤ C.welfare l' s b
  gain : ∃ s, C.welfare l s (x s) + C.welfare l s (y s) < C.welfare l' s (x s) + C.welfare l' s (y s) ∨
    ∃ b, b ≠ x s ∧ b ≠ y s ∧ C.welfare l s b < C.welfare l' s b

namespace PairShift

variable {l l' : C.Law} {x y : C.State → W.Being}

/-- In each state the pair is no better off under `l` (the core's `Contract.PairNoBetter`). -/
theorem pair (h : PairShift C l l' x y) (s : C.State) : Contract.PairNoBetter C l l' (x s) (y s) s := by
  rcases h.each s with h1 | ⟨h1, h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨Or.inl ⟨h1, h2⟩, h3⟩

/-- **A pair shift is rejected (every chooser weakly, the utilitarian strictly).** `l'` is superior to `l`. -/
theorem superior (h : PairShift C l l' x y) : C.Superior l' l :=
  ⟨prefers_of_pairs h.ne h.alike h.pair h.others, id, chooser_id,
    value_id_lt_of_pairs h.ne h.alike (fun s => (h.pair s).total) h.others h.gain⟩

/-- **... and `l` is not justified** wherever `l'` is feasible (every chooser). -/
theorem not_justified (h : PairShift C l l' x y) (hl' : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hl' h.superior

end PairShift

/-- **A transfer within a pair that gains nothing, and a loss to a third being: superior** (every chooser weakly, the
utilitarian strictly). Two beings `x`, `y` of equal chance are, in every state, no better off under `l` than under `l'`
(`PairNoBetter`: either each is no better off, or one ends no better off than either was and the two together get no
more); no other being is better off under `l`; and a third being `z` is strictly worse off under `l` in some state.
Then `l'` is superior to `l`. The core's `superior_of_pair` asks the strict loss of the pair itself; here it may fall
on a being outside the trade. -/
theorem superior_of_pair_rest {l l' : C.Law} {x y z : W.Being} (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hch : C.chance x = C.chance y) (hpair : ∀ s, PairNoBetter C l l' x y s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b) {s₀ : C.State}
    (hz : C.welfare l s₀ z < C.welfare l' s₀ z) : C.Superior l' l := by
  classical
  refine ⟨prefers_of_pair hxy hch hpair hrest, id, chooser_id, ?_⟩
  refine ((eventually_mem_pair x y).and (Filter.eventually_ge_atTop (W.gen z))).mono fun T hT => ?_
  obtain ⟨⟨hx, hy⟩, hTz⟩ := hT
  unfold Contract.value
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · exact sum_pair_le hx hy hxy (fun b => C.prob s * C.chance b) (fun b => id (C.welfare l s b))
      (fun b => id (C.welfare l' s b)) (fun b => (Contract.weight_pos s b).le) (by simp only [hch])
      (hpair s).total (fun b _ hbx hby => hrest s b hbx hby)
  · exact sum_pair_lt_rest hx hy (W.mem_upto.2 hTz) hxy hzx hzy (fun b => C.prob s₀ * C.chance b)
      (fun b => id (C.welfare l s₀ b)) (fun b => id (C.welfare l' s₀ b))
      (fun b => (Contract.weight_pos s₀ b).le) (by simp only [hch]) (Contract.weight_pos s₀ z)
      (hpair s₀).total (fun b _ hbx hby => hrest s₀ b hbx hby) hz

/-! ## Insurance at equal means; a pair's joint cost (from `Lex.ContractsII`) -/

/-- **Insurance through prices (every chooser weakly, the cautious chooser strictly).** If `l'` gives the group `G` a
sure total `τ` in every state, at least the mean of the group's total under `l`, leaves every being outside `G` no
worse off, and under `l` some member `b₀` of `G` faces risk (its welfare differs between two states), then, where
budget-balanced transfers within `G` can be added to `l'` (premise R, which the one transfers premise gives), `l` is
not justified: `l'` with transfers that give each member a sure share at least its mean under `l` is weakly preferred
by every chooser (Jensen) and strictly by `min (·, m)` at `b₀`'s sure share `m`. `Lex.Insolvency`'s
`not_justified_of_sure` is the case of a strictly higher mean; this is the case of equal means, where the gain is the
removal of risk. -/
theorem not_justified_of_insurable {G : Finset W.Being} {l l' : C.Law} {τ : ℝ} (hR : Redistributable C G l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hsure : ∀ s, total C G l' s = τ)
    (hmean : ∑ s ∈ C.states, C.prob s * total C G l s ≤ mass C * τ) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    {s₁ s₂ : C.State} (hrisk : C.welfare l s₁ b₀ ≠ C.welfare l s₂ b₀) : ¬ C.Justified l := by
  classical
  have hP : 0 < mass C := Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₁, C.mem_states s₁⟩
  have hn : (0 : ℝ) < G.card := by exact_mod_cast Finset.card_pos.2 ⟨b₀, hb₀⟩
  set M : W.Being → ℝ := fun b => (∑ s ∈ C.states, C.prob s * C.welfare l s b) / mass C with hM
  have hMm : ∀ b, M b * mass C = ∑ s ∈ C.states, C.prob s * C.welfare l s b := fun b =>
    div_mul_cancel₀ _ hP.ne'
  have hsumM : (∑ b ∈ G, M b) * mass C = ∑ s ∈ C.states, C.prob s * total C G l s := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun b _ => hMm b, Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by rw [total, Finset.mul_sum]
  have hA : ∑ b ∈ G, M b ≤ τ := by
    have h1 : (∑ b ∈ G, M b) * mass C ≤ τ * mass C := by rw [hsumM]; linarith
    exact le_of_mul_le_mul_right h1 hP
  set δ : ℝ := (τ - ∑ b ∈ G, M b) / G.card with hδ
  have hδ0 : 0 ≤ δ := div_nonneg (by linarith) hn.le
  have hcardδ : (G.card : ℝ) * δ = τ - ∑ b ∈ G, M b := by rw [hδ]; field_simp
  obtain ⟨l'', hl'', hw⟩ := hR (fun s b => M b + δ - C.welfare l' s b) (by
    intro s
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcardδ]
    have h2 := hsure s
    simp only [total] at h2
    rw [h2]
    ring)
  have hG'' : ∀ s, ∀ b ∈ G, C.welfare l'' s b = M b + δ := fun s b hb => by
    rw [hw s b]
    simp only [hb, ite_true]
    ring
  have hO'' : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l'' s b := fun s b hb => by
    rw [hw s b]
    simp only [hb, ite_false, add_zero]
    exact hout s b hb
  have hle : ∀ φ, Chooser φ → ∀ b, C.expect φ l b ≤ C.expect φ l'' b := by
    intro φ hφ b
    by_cases hb : b ∈ G
    · refine expect_le_of_floor (x := M b + δ) (fun s => (hG'' s b hb).ge) ?_ hφ
      rw [← hMm b]
      nlinarith
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hO'' s b hb)) (C.prob_pos s).le
  have hbelow : ∃ s, C.welfare l s b₀ < M b₀ := by
    by_contra hno
    push Not at hno
    have hz : ∑ s ∈ C.states, C.prob s * (C.welfare l s b₀ - M b₀) = 0 := by
      have e : ∀ s ∈ C.states, C.prob s * (C.welfare l s b₀ - M b₀) =
          C.prob s * C.welfare l s b₀ - C.prob s * M b₀ := fun s _ => by ring
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hMm b₀, mass]
      ring
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
      mul_nonneg (C.prob_pos s).le (sub_nonneg.2 (hno s))).1 hz
    have q : ∀ s, C.welfare l s b₀ = M b₀ := fun s => by
      rcases mul_eq_zero.1 (hall s (C.mem_states s)) with h | h
      · exact absurd h (C.prob_pos s).ne'
      · linarith
    exact hrisk ((q s₁).trans (q s₂).symm)
  obtain ⟨s₀, hs₀⟩ := hbelow
  have hstrict : C.expect (fun z => min z (M b₀ + δ)) l b₀ < C.expect (fun z => min z (M b₀ + δ)) l'' b₀ := by
    rw [expect_eq_lot, expect_eq_lot]
    exact cut_lt_min (fun s _ => (C.prob_pos s).le) (fun s _ => (hG'' s b₀ hb₀).ge)
      ⟨s₀, C.mem_states s₀, C.prob_pos s₀, by linarith⟩
  exact not_justified_of_superior hl'' (superior_of_expect' hle (chooser_min _) hstrict)

section Joint

/-- **Premise shape: a pair's joint cost.** Under the laws `l` and `l'` the parties `x` and `y` get together a common
amount `κ s` less a joint cost: `c s` under `l`, `c' s` under `l'` (the cost of a default rule: of contracting around
it, of the precautions it leads to, of the losses it leaves). Every other being is no worse off under `l'`. -/
structure JointCost (C : Contract W) (x y : W.Being) (l l' : C.Law) (κ c c' : C.State → ℝ) : Prop where
  pair : ∀ s, C.welfare l s x + C.welfare l s y = κ s - c s
  pair' : ∀ s, C.welfare l' s x + C.welfare l' s y = κ s - c' s
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b

variable {x y : W.Being} {l l' : C.Law} {κ c c' : C.State → ℝ}

/-- **The cheaper default is chosen, given transfers (every chooser).** If the joint cost under `l'` is no higher in
any state and lower in some, and the price can move value between the parties (`Transfers C {x, y}`), `l` is not
justified: `l'` with the saving shared is better for both. -/
theorem JointCost.not_justified [DecidableEq W.Being] (h : JointCost C x y l l' κ c c') (hxy : x ≠ y)
    (hT : Transfers C {x, y}) (hf : l' ∈ C.feasible) (hle : ∀ s, c' s ≤ c s) (hlt : ∃ s, c' s < c s) :
    ¬ C.Justified l := by
  refine not_justified_of_pairTotal hxy hT hf h.rest (fun s => ?_) ?_
  · rw [h.pair, h.pair']; linarith [hle s]
  · obtain ⟨s, hs⟩ := hlt
    exact ⟨s, by rw [h.pair, h.pair']; linarith⟩

/-- **Without transfers, the utilitarian alone** (UTILITARIAN ONLY). With equal chances for the parties, the costlier
law is not superior to the cheaper one; a cautious chooser may still prefer it (`Models.hadley_no_transfers`). -/
theorem JointCost.not_superior (h : JointCost C x y l l' κ c c') (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hle : ∀ s, c' s ≤ c s) (hlt : ∃ s, c' s < c s) : ¬ C.Superior l l' := by
  refine not_superior_of_pairTotal hxy hch h.rest (fun s => ?_) ?_
  · rw [h.pair, h.pair']; linarith [hle s]
  · obtain ⟨s, hs⟩ := hlt
    exact ⟨s, by rw [h.pair, h.pair']; linarith⟩

/-- **A sure cost below a risky cost's mean is chosen, given transfers (every chooser).** If the common amount is a
constant `k`, the joint cost under `l'` a sure `f` (the cost of a form, of a precaution, of a premium), and the mean
joint cost under `l` above `f` (the disputes and hasty commitments a form prevents), `l` is not justified
(`not_justified_of_sure`). -/
theorem JointCost.not_justified_of_mean [DecidableEq W.Being] (h : JointCost C x y l l' κ c c') (hxy : x ≠ y)
    (hT : Transfers C {x, y}) (hf : l' ∈ C.feasible) {k f : ℝ} (hk : ∀ s, κ s = k) (hsure : ∀ s, c' s = f)
    (hmean : mass C * f < ∑ s ∈ C.states, C.prob s * c s) : ¬ C.Justified l := by
  have ht : ∀ (m : C.Law) s, total C {x, y} m s = C.welfare m s x + C.welfare m s y :=
    fun m s => by unfold Contract.total; rw [Finset.sum_pair hxy]
  refine not_justified_of_sure (τ := k - f) (hT l' hf) (fun s b hb => ?_) (fun s => ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact h.rest s b hb.1 hb.2
  · rw [ht, h.pair', hk, hsure]
  · have e : ∑ s ∈ C.states, C.prob s * total C {x, y} l s =
        mass C * k - ∑ s ∈ C.states, C.prob s * c s := by
      rw [mass, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [ht, h.pair, hk]; ring
    rw [e, mul_sub]
    linarith

end Joint

/-! ## Curtailments that stand: the cascade's freedom step implies the paternalism rule (from `Lex.SocialInsurance`) -/

/-- **The utilitarian blocks unanimity.** If the utilitarian strictly prefers the profile `w'` to `w` over every long
enough horizon, not every chooser weakly prefers `w`. -/
theorem not_prefersP_of_util {w w' : C.State → W.Being → ℝ}
    (h : ∀ᶠ T in atTop, valueP C T id w < valueP C T id w') : ¬ PrefersP C w w' := by
  intro hp
  obtain ⟨T, h1, h2⟩ := ((hp.apply id chooser_id).and h).exists
  linarith

/-- **The cascade's freedom step implies the paternalism rule.** A law whose every curtailment passes the strict ex ante weighing
(`WeighedFreedomStrict`: the expected protection of others strictly exceeds the freedom's value to its holder) meets
the rule against hard paternalism (`ExAnteFreedomStrict`): the utilitarian, one of the choosers, strictly prefers the
curtailment to its lift as the rule judges the lift. A mandate that protects others more than it costs its holder is
therefore never hard paternalism. -/
theorem exAnteFreedomStrict_of_weighed {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law}
    (h : Contract.WeighedFreedomStrict C compt lift l) : Contract.ExAnteFreedomStrict C compt lift l :=
  fun b x hx hf => not_prefersP_of_util ((h b x hx hf).mono fun _ hT => hT)

/-! ## A market's surplus, shared by transfers (from `Lex.Employment`) -/

/-- **Premise: a labour market's surplus.** Under the law `l` the beings of `G` (the employers' owners, the workers,
the buyers of the output) together get, in every state, a common part `k0 s` plus the market's total surplus `x`
(from the clean models above: the surplus of the match, of the labour market, of training, of the job's risk, of the
hiring rule). -/
def Surplus (C : Contract W) (G : Finset W.Being) (k0 : C.State → ℝ) (l : C.Law) (x : ℝ) : Prop :=
  ∀ s, Contract.total C G l s = k0 s + x

/-- **The veil keeps the larger surplus and shares it by transfers (every chooser).** Under the transfers premise
(version 3's `Contract.Transfers`: the insurance before birth, the safety net and the price itself can move welfare
within `G`), a law whose surplus is lower than a feasible law's, and which leaves nobody outside `G` better off, is not
justified: the other law with the gain shared out is better for some being and worse for none (`Lex.Employment`'s
`not_justified_of_lower_surplus`; the named transfers form of `not_justified_of_surplus`). -/
theorem Transfers.not_justified_of_surplus [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {l l' : C.Law} {x y : ℝ} (hT : Transfers C G) (hl' : l' ∈ C.feasible) (hx : Surplus C G k0 l x)
    (hy : Surplus C G k0 l' y) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hxy : x < y) :
    ¬ C.Justified l :=
  Contract.not_justified_of_surplus (hT.redistributable hl') hout hx hy hxy

/-! ## Losses in infinitely many generations (from `Lex.SocialInsurance`) -/

/-- **(d) With later generations counted, their losses outweigh any finite gift (the utilitarian).** Let the law `l`
give the beings of a finite group `G0` (the first old) whatever it gives them, leave no other being better off than `l'`
does, and make each of infinitely many later beings `g n` (one in each generation from some point, `gen (g n) ≤ n +
1`) lose at least `δ > 0` in veil-weighted expectation. Then over every long enough horizon the net gain of `l` over
`l'` is negative. The veil does not discount by date: a loss repeated in every later generation outweighs any
gain to one generation. -/
theorem netGain_eventually_neg {G0 : Finset W.Being} {l l' : C.Law} {δ : ℝ} (hδ : 0 < δ)
    (hrest : ∀ s b, b ∉ G0 → C.welfare l s b ≤ C.welfare l' s b)
    (g : ℕ → W.Being) (hg : Function.Injective g) (hgG : ∀ n, g n ∉ G0) (hgen : ∀ n, W.gen (g n) ≤ n + 1)
    (hloss : ∀ n, δ ≤ ∑ s ∈ C.states, C.prob s * C.chance (g n) * (C.welfare l' s (g n) - C.welfare l s (g n))) :
    ∀ᶠ T in atTop, netGain C l l' T < 0 := by
  classical
  set f : W.Being → ℝ := fun b => ∑ s ∈ C.states, C.prob s * C.chance b * (C.welfare l s b - C.welfare l' s b)
    with hf
  set Γ := ∑ b ∈ G0, f b with hΓ
  obtain ⟨N, hN⟩ := exists_nat_gt (Γ / δ)
  have hNδ : Γ < N * δ := by rwa [div_lt_iff₀ hδ] at hN
  refine (eventually_ge_atTop (max (N + 1) (G0.sup W.gen))).mono fun T hT => ?_
  have hT1 : N + 1 ≤ T := le_of_max_le_left hT
  have hT2 : G0.sup W.gen ≤ T := le_of_max_le_right hT
  have hswap : netGain C l l' T = ∑ b ∈ W.upto T, f b := by
    unfold Contract.netGain
    rw [Finset.sum_comm]
  set B := (Finset.range N).image g with hB
  have hA : G0 ⊆ W.upto T := fun b hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT2)
  have hBU : B ⊆ W.upto T := by
    intro b hb
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hb
    exact W.mem_upto.2 ((hgen n).trans (by have := Finset.mem_range.1 hn; omega))
  have hdisj : Disjoint G0 B := by
    rw [Finset.disjoint_left]
    intro b hb hbB
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hbB
    exact hgG n hb
  have hsub : G0 ∪ B ⊆ W.upto T := Finset.union_subset hA hBU
  have hle0 : ∀ b, b ∉ G0 → f b ≤ 0 := fun b hb =>
    Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (Contract.weight_pos s b).le
      (by linarith [hrest s b hb])
  have hsplit := Finset.sum_sdiff hsub (f := f)
  have hrest0 : ∑ b ∈ W.upto T \ (G0 ∪ B), f b ≤ 0 :=
    Finset.sum_nonpos fun b hb => hle0 b fun h => (Finset.mem_sdiff.1 hb).2 (Finset.mem_union_left _ h)
  have hunion := Finset.sum_union hdisj (f := f)
  have himage : ∑ b ∈ B, f b = ∑ n ∈ Finset.range N, f (g n) :=
    Finset.sum_image fun x _ y _ h => hg h
  have hgn : ∀ n, f (g n) ≤ -δ := by
    intro n
    have h := hloss n
    have e : f (g n) = -∑ s ∈ C.states, C.prob s * C.chance (g n) * (C.welfare l' s (g n) - C.welfare l s (g n)) := by
      rw [hf, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    linarith
  have hBsum : ∑ n ∈ Finset.range N, f (g n) ≤ N * (-δ) := by
    have := Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) => hgn n
    simpa using this
  rw [hswap]
  linarith

/-- A loss of positive expected size is a loss in some state. -/
theorem exists_loss {l l' : C.Law} {b : W.Being}
    (h : 0 < ∑ s ∈ C.states, C.prob s * C.chance b * (C.welfare l' s b - C.welfare l s b)) :
    ∃ s, C.welfare l s b < C.welfare l' s b := by
  by_contra hne
  push Not at hne
  have : ∑ s ∈ C.states, C.prob s * C.chance b * (C.welfare l' s b - C.welfare l s b) ≤ 0 :=
    Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (Contract.weight_pos s b).le
      (by linarith [hne s])
  linarith

/-! ## Regressive comparisons and distributional weights (from `Lex.CostBenefit` and `Lex.SocialInsurance`) -/

/-- **A Kaldor–Hicks test is not enough** (every chooser family; the cautious chooser objects). If the move from the
status quo `l'` to the measure `l` is regressive at a level `m` (every gain made at or above `m`, every loss suffered at
or below `m`) and someone loses, the measure is not superior to the status quo, however large its net benefit: the
chooser `min (·, m)` strictly prefers the status quo. -/
theorem not_superior_of_regressive {l l' : C.Law} {m : ℝ} (hR : Regressive C l l' m)
    (hloss : ∃ s b, C.welfare l s b < C.welfare l' s b) : ¬ C.Superior l l' := by
  obtain ⟨s₀, b₀, h₀⟩ := hloss
  exact not_superior_of_lt (chooser_min m) (value_min_lt_of_regressive hR h₀)

/-- The value difference between two laws, term by term. -/
theorem value_sub_eq (T : ℕ) (φ : ℝ → ℝ) (l l' : C.Law) :
    C.value T φ l - C.value T φ l' = ∑ s ∈ C.states, ∑ b ∈ W.upto T,
      C.prob s * C.chance b * (φ (C.welfare l s b) - φ (C.welfare l' s b)) := by
  unfold Contract.value
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **The distributional weight** of the chooser `φ` at the welfare level `t`: a supergradient of `φ` at `t` (core's
`chooser_supergradient`): `φ y ≤ φ t + distWeight hφ t * (y - t)` for every `y`. -/
noncomputable def distWeight {φ : ℝ → ℝ} (hφ : Chooser φ) (t : ℝ) : ℝ :=
  Classical.choose (chooser_supergradient hφ t)

/-- Distributional weights are not negative. -/
theorem distWeight_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) (t : ℝ) : 0 ≤ distWeight hφ t :=
  (Classical.choose_spec (chooser_supergradient hφ t)).1

/-- The defining property of the distributional weight: the chooser lies below its tangent line at `t`. -/
theorem distWeight_spec {φ : ℝ → ℝ} (hφ : Chooser φ) (t y : ℝ) : φ y ≤ φ t + distWeight hφ t * (y - t) :=
  (Classical.choose_spec (chooser_supergradient hφ t)).2 y

/-- **Priority to the worse off: the weights fall as welfare rises** (every chooser). A unit of welfare at a lower
level is weighted at least as much as a unit at a higher level. -/
theorem distWeight_antitone {φ : ℝ → ℝ} (hφ : Chooser φ) {y z : ℝ} (h : y ≤ z) :
    distWeight hφ z ≤ distWeight hφ y := by
  have h1 := distWeight_spec hφ y z
  have h2 := distWeight_spec hφ z y
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · nlinarith

/-- **The utilitarian's weights are all one**: for `φ = id` the weighted test is the unweighted test. -/
theorem distWeight_id (t : ℝ) : distWeight chooser_id t = 1 := by
  have h1 := distWeight_spec chooser_id t (t + 1)
  have h2 := distWeight_spec chooser_id t (t - 1)
  simp only [id] at h1 h2
  nlinarith

/-- **(b) The screen's verdict (Nichols and Zeckhauser 1982; Besley and Coate 1992), exactly.** Where the move from the
screen to cash is regressive at some `m` and takes something from someone: (i) the screen is superior to cash exactly
when the net gain of cash over it is eventually not positive (the screen wastes nothing that the better off gain); (ii)
cash is never superior to the screen, since the cautious chooser `min (·, m)` strictly prefers the screen. So a screen
that gives the needy more than cash would (`c < v`) is never rejected, and is required only where it wastes nothing;
otherwise both are admissible and the choosers split (utilitarian cash, cautious the screen). -/
theorem screen_verdict {lC lS : C.Law} {m : ℝ} (hR : Regressive C lC lS m)
    (hloss : ∃ s b, C.welfare lC s b < C.welfare lS s b) :
    (C.Superior lS lC ↔ ∀ᶠ T in atTop, netGain C lC lS T ≤ 0) ∧ ¬ C.Superior lC lS := by
  refine ⟨Contract.superior_iff_of_regressive hR hloss, ?_⟩
  obtain ⟨s₀, b₀, h₀⟩ := hloss
  exact Contract.not_superior_of_lt (chooser_min m) (Contract.value_min_lt_of_regressive hR h₀)

/-- `Sorted` for a gain made at or above the level (from `Lex.Standing`). -/
theorem sorted_up {m x x' : ℝ} (h : x' ≤ x) (hm : m ≤ x') : Contract.Sorted m x x' :=
  ⟨fun _ => hm, fun h' => absurd h (not_le.2 h')⟩

/-- `Sorted` for a loss suffered at or below the level. -/
theorem sorted_down {m x x' : ℝ} (h : x ≤ x') (hm : x' ≤ m) : Contract.Sorted m x x' :=
  ⟨fun h' => absurd h (not_le.2 h'), fun _ => hm⟩

/-- `Sorted` for no change. -/
theorem sorted_of_eq {m x x' : ℝ} (h : x = x') : Contract.Sorted m x x' := by
  subst h
  exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩

/-! ## Standing rules: only the veil's own weights are exact (from `Lex.Standing`) -/

/-- **What a standing rule counts.** The net gain of `l` over `l'` on the finite set `S` of beings: each being's
change in welfare weighed by `ω` (the standing an institution gives it: a vote, a claim, a measure of damages), each
state by its chance. With `ω = C.chance` it is what the veil's utilitarian chooser counts. -/
noncomputable def ruleGain (C : Contract W) (ω : W.Being → ℝ) (S : Finset W.Being) (l l' : C.Law) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ S, C.prob s * ω b * (C.welfare l s b - C.welfare l' s b)

/-- The veil's own count is the core's `delta` for the utilitarian chooser. -/
theorem delta_id_eq (S : Finset W.Being) (l l' : C.Law) :
    Contract.delta C S id l l' = ruleGain C C.chance S l l' := rfl

/-- **A positive count by the veil's weights protects a law (the utilitarian).** If two laws differ only on `S` and
the veil-weighted net gain of `l` over `l'` there is positive, `l'` is not superior to `l`. -/
theorem not_superior_of_ruleGain {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) (h : 0 < ruleGain C C.chance S l l') :
    ¬ C.Superior l' l :=
  Contract.not_superior_of_delta S hS chooser_id (by rw [delta_id_eq]; exact h)

/-- **The veil's verdict on a regressive move, by its own weights (every chooser).** Let two laws differ only on `S`,
let the move from `l'` to `l` be regressive at some level (gainers at or above it, losers at or below), and let some
position lose. Then `l'` is superior to `l` exactly when the veil-weighted net gain of `l` on `S` is not positive.
"⇒" is the utilitarian's; "⇐" holds for every chooser (the core's `superior_iff_of_regressive`). -/
theorem superior_iff_ruleGain {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) {m : ℝ} (hR : Contract.Regressive C l l' m)
    (hloss : ∃ s b, C.welfare l s b < C.welfare l' s b) :
    C.Superior l' l ↔ ruleGain C C.chance S l l' ≤ 0 := by
  rw [Contract.superior_iff_of_regressive hR hloss]
  have hev : ∀ᶠ T in atTop, Contract.netGain C l l' T = ruleGain C C.chance S l l' :=
    (Contract.eventually_value_sub S hS id).mono fun T hT => by
      rw [← Contract.value_id_sub, hT, delta_id_eq]
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and hev).exists
    rw [← h2]
    exact h1
  · intro h
    exact hev.mono fun T hT => by rw [hT]; exact h

/-- A rule's count of a sure move (every being of `S` gets the change `d b` in every state) is the total chance of the
states times the `ω`-weighted sum of the changes. -/
theorem ruleGain_sure (ω : W.Being → ℝ) (S : Finset W.Being) {l l' : C.Law} {d : W.Being → ℝ}
    (hd : ∀ s, ∀ b ∈ S, C.welfare l s b - C.welfare l' s b = d b) :
    ruleGain C ω S l l' = Contract.mass C * ∑ b ∈ S, ω b * d b := by
  unfold ruleGain Contract.mass
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hd s b hb]
  ring

/-- **A sure regressive move, exactly (every chooser).** Two laws differ only on `S`; the move from `l'` to `l` gives
every being `b` of `S` the sure change `d b`, is regressive, and some being of `S` loses. Then `l'` is superior to `l`
exactly when the chance-weighted sum of the changes is not positive. -/
theorem sure_superior_iff {l l' : C.Law} (S : Finset W.Being) {d : W.Being → ℝ}
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b)
    (hd : ∀ s, ∀ b ∈ S, C.welfare l s b - C.welfare l' s b = d b) {m : ℝ} (hR : Contract.Regressive C l l' m)
    (s₀ : C.State) {b₀ : W.Being} (hb₀ : b₀ ∈ S) (hneg : d b₀ < 0) :
    C.Superior l' l ↔ ∑ b ∈ S, C.chance b * d b ≤ 0 := by
  have hloss : ∃ s b, C.welfare l s b < C.welfare l' s b :=
    ⟨s₀, b₀, by have := hd s₀ b₀ hb₀; linarith⟩
  rw [superior_iff_ruleGain S hS hR hloss, ruleGain_sure _ S hd]
  have hm := mass_pos_of s₀
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have := mul_pos hm hc
    linarith
  · intro h
    nlinarith

/-- **The band of a standing rule.** The sure regressive transfers (a gain `g ≥ 0` to `a`, a loss `L > 0` to `b`)
that the veil rejects (`g · chance a ≤ L · chance b`) and that the rule `ω` approves (`L · ω b < g · ω a`). -/
def Band (C : Contract W) (ω : W.Being → ℝ) (a b : W.Being) : Prop :=
  ∃ g L : ℝ, 0 ≤ g ∧ 0 < L ∧ g * C.chance a ≤ L * C.chance b ∧ L * ω b < g * ω a

/-- **An exact standing rule**: for no pair of beings does it approve a sure regressive transfer the veil rejects. -/
def ExactRule (C : Contract W) (ω : W.Being → ℝ) : Prop := ∀ a b, ¬ Band C ω a b

/-- **The band, in numbers.** With positive chances `ca`, `cb` and a nonnegative weight `ωb`, some transfer is
rejected by the chances and approved by the weights exactly when the weights favour `a` over `b` more than the
chances do: `ωb · ca < ωa · cb`. -/
theorem band_iff_real {ca cb ωa ωb : ℝ} (hca : 0 < ca) (hcb : 0 < cb) (hωb : 0 ≤ ωb) :
    (∃ g L : ℝ, 0 ≤ g ∧ 0 < L ∧ g * ca ≤ L * cb ∧ L * ωb < g * ωa) ↔ ωb * ca < ωa * cb := by
  constructor
  · rintro ⟨g, L, hg, _, h1, h2⟩
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_right h2 hcb, mul_le_mul_of_nonneg_left hc hg,
      mul_le_mul_of_nonneg_right h1 hωb]
  · intro h
    exact ⟨cb, ca, hcb.le, hca, (mul_comm cb ca).le, by linarith [mul_comm ca ωb, mul_comm cb ωa]⟩

/-- **The band of a rule, by the veil's chances.** A rule with `ω b ≥ 0` has a band from `b` to `a` exactly when it
weighs `a` against `b` more heavily than the veil does: `ω b · chance a < ω a · chance b`. -/
theorem band_iff (ω : W.Being → ℝ) (a b : W.Being) (hωb : 0 ≤ ω b) :
    Band C ω a b ↔ ω b * C.chance a < ω a * C.chance b :=
  band_iff_real (C.chance_pos a) (C.chance_pos b) hωb

/-- **(a) Exact rules (every chooser, through `band_rejected`).** A nonnegative rule is exact exactly when it weighs
every pair of beings in the proportion of their chances behind the veil. -/
theorem exact_iff (ω : W.Being → ℝ) (hω : ∀ b, 0 ≤ ω b) :
    ExactRule C ω ↔ ∀ a b, ω a * C.chance b = ω b * C.chance a := by
  constructor
  · intro h a b
    have h1 := (band_iff ω a b (hω b)).not.1 (h a b)
    have h2 := (band_iff ω b a (hω a)).not.1 (h b a)
    push Not at h1 h2
    exact le_antisymm h1 h2
  · intro h a b hb
    have := (band_iff ω a b (hω b)).1 hb
    linarith [h a b]

/-- **(a) The only exact rules are the veil's own weights.** A nonnegative rule is exact exactly when it is a fixed
multiple of the beings' chances behind the veil. -/
theorem exact_iff_proportional (ω : W.Being → ℝ) (hω : ∀ b, 0 ≤ ω b) (b₀ : W.Being) :
    ExactRule C ω ↔ ∃ κ, 0 ≤ κ ∧ ∀ b, ω b = κ * C.chance b := by
  rw [exact_iff ω hω]
  constructor
  · intro h
    refine ⟨ω b₀ / C.chance b₀, div_nonneg (hω b₀) (C.chance_pos b₀).le, fun b => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff (C.chance_pos b₀).ne']
    exact h b b₀
  · rintro ⟨κ, -, hκ⟩ a b
    rw [hκ a, hκ b]
    ring

/-- The veil's own weighting is exact. -/
theorem chance_exact : ExactRule C C.chance :=
  (exact_iff _ fun b => (C.chance_pos b).le).2 fun _ _ => mul_comm _ _

/-- **A transfer in the band is a law the rule approves and the veil rejects (every chooser).** The feasible law `l'`
and the law `l` differ only for `a ≠ b`; moving from `l'` to `l` gives `a` the sure gain `g` and takes from `b` the
sure loss `L > 0`, and the move is regressive. If the veil-weighted gain is at most the veil-weighted loss
(`g · chance a ≤ L · chance b`) and the rule weighs the gain above the loss (`L · ω b < g · ω a`), then the rule's
count favours `l`, and yet `l'` is superior to `l` (every chooser weakly, `min (·, m)` strictly), so `l` is not
justified. -/
theorem band_rejected [DecidableEq W.Being] (ω : W.Being → ℝ) {a b : W.Being} (hab : a ≠ b) {l l' : C.Law}
    (hl' : l' ∈ C.feasible) {g L m : ℝ} (hL : 0 < L)
    (hout : ∀ s c, c ≠ a → c ≠ b → C.welfare l s c = C.welfare l' s c)
    (ha : ∀ s, C.welfare l s a = C.welfare l' s a + g) (hb : ∀ s, C.welfare l s b = C.welfare l' s b - L)
    (hR : Contract.Regressive C l l' m) (s₀ : C.State)
    (hveil : g * C.chance a ≤ L * C.chance b) (hrule : L * ω b < g * ω a) :
    0 < ruleGain C ω {a, b} l l' ∧ C.Superior l' l ∧ ¬ C.Justified l := by
  have hS : ∀ s c, c ∉ ({a, b} : Finset W.Being) → C.welfare l s c = C.welfare l' s c := by
    intro s c hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact hout s c hc.1 hc.2
  have hd : ∀ s, ∀ c ∈ ({a, b} : Finset W.Being),
      C.welfare l s c - C.welfare l' s c = if c = a then g else -L := by
    intro s c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with h | h
    · rw [h, ite_eq_left rfl, ha s]
      ring
    · rw [h, ite_eq_right (Ne.symm hab), hb s]
      ring
  have hsum : ∀ ν : W.Being → ℝ,
      ∑ c ∈ ({a, b} : Finset W.Being), ν c * (if c = a then g else -L) = ν a * g - ν b * L := by
    intro ν
    rw [Finset.sum_pair hab, ite_eq_left rfl, ite_eq_right (Ne.symm hab)]
    ring
  have hm := mass_pos_of s₀
  have hsup : C.Superior l' l := by
    have hbm : b ∈ ({a, b} : Finset W.Being) := by simp
    rw [sure_superior_iff (d := fun x => if x = a then g else -L) {a, b} hS hd hR s₀ hbm
      (by simp only [ite_eq_right (Ne.symm hab)]; linarith), hsum]
    linarith
  refine ⟨?_, hsup, fun hj => hj.2 l' hl' hsup⟩
  rw [ruleGain_sure (d := fun x => if x = a then g else -L) ω _ hd, hsum]
  exact mul_pos hm (by linarith)

/-! ## A shift of welfare between two groups (from `Lex.PublicDebt`) -/

section ShiftSec

open Classical

/-- **Premise SH (a shift of welfare).** Moving from the law `l0` to the law `lD` gives each being of `P` the amount
`g ≥ 0` and takes `c ≥ 0` from each being of `F`, in every state; nobody else is affected. For public debt `P` is the
generation the debt is spent on and `F` the later generations who service it; the same premise reads the enforcement
of a debt against beings who got nothing from it (section 9). -/
structure Shift (C : Contract W) (P F : Finset W.Being) (l0 lD : C.Law) (g c : ℝ) : Prop where
  disjoint : Disjoint P F
  g_nonneg : 0 ≤ g
  c_nonneg : 0 ≤ c
  present : ∀ s, ∀ b ∈ P, C.welfare lD s b = C.welfare l0 s b + g
  later : ∀ s, ∀ b ∈ F, C.welfare lD s b = C.welfare l0 s b - c
  rest : ∀ s b, b ∉ P → b ∉ F → C.welfare lD s b = C.welfare l0 s b

namespace Shift

variable {P F : Finset W.Being} {l0 lD : C.Law} {g c : ℝ}

/-- The two laws agree outside `P ∪ F`. -/
theorem out (h : Shift C P F l0 lD g c) : ∀ s b, b ∉ P ∪ F → C.welfare lD s b = C.welfare l0 s b :=
  fun s b hb => h.rest s b (fun h' => hb (Finset.mem_union_left _ h'))
    (fun h' => hb (Finset.mem_union_right _ h'))

/-- **The utilitarian's ledger of a shift.** Over every long enough horizon, the veil-weighted net gain of the shift is
the states' total weight times what `P` gains less what `F` loses, each at its chances. -/
theorem netGain_eq (h : Shift C P F l0 lD g c) :
    ∀ᶠ T in atTop, netGain C lD l0 T = mass C * ((∑ b ∈ P, C.chance b) * g - (∑ b ∈ F, C.chance b) * c) := by
  filter_upwards [eventually_value_sub (P ∪ F) h.out id] with T hT
  rw [← value_id_sub, hT]
  unfold delta mass
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_union h.disjoint]
  have e1 : ∑ b ∈ P, C.prob s * C.chance b * (id (C.welfare lD s b) - id (C.welfare l0 s b)) =
      C.prob s * ((∑ b ∈ P, C.chance b) * g) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [h.present s b hb]; simp only [id]; ring
  have e2 : ∑ b ∈ F, C.prob s * C.chance b * (id (C.welfare lD s b) - id (C.welfare l0 s b)) =
      C.prob s * (-((∑ b ∈ F, C.chance b) * c)) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [h.later s b hb]; simp only [id]; ring
  rw [e1, e2]
  ring

/-- Without growth the shift is regressive: if, without it, every being of `P` is at or above a level `m` and every
being of `F` at or below it, the shift gives only to positions at or above `m` and takes only from positions at or
below it. -/
theorem regressive (h : Shift C P F l0 lD g c) {m : ℝ} (hP : ∀ s, ∀ b ∈ P, m ≤ C.welfare l0 s b)
    (hF : ∀ s, ∀ b ∈ F, C.welfare l0 s b ≤ m) : Regressive C lD l0 m := by
  intro s b
  by_cases hbP : b ∈ P
  · rw [h.present s b hbP]
    exact ⟨fun _ => hP s b hbP, fun hlt => absurd hlt (by linarith [h.g_nonneg])⟩
  · by_cases hbF : b ∈ F
    · rw [h.later s b hbF]
      exact ⟨fun hlt => absurd hlt (by linarith [h.c_nonneg]), fun _ => hF s b hbF⟩
    · rw [h.rest s b hbP hbF]
      exact ⟨fun hlt => absurd hlt (lt_irrefl _), fun hlt => absurd hlt (lt_irrefl _)⟩

/-- Undoing a shift that does not overshoot is regressive: if, with the shift, every being of `P` is still at or below
a level `m` and every being of `F` still at or above it, going back takes only from positions at or below `m` and gives
only to positions at or above it. -/
theorem regressive_back (h : Shift C P F l0 lD g c) {m : ℝ} (hP : ∀ s, ∀ b ∈ P, C.welfare lD s b ≤ m)
    (hF : ∀ s, ∀ b ∈ F, m ≤ C.welfare lD s b) : Regressive C l0 lD m := by
  intro s b
  by_cases hbP : b ∈ P
  · rw [h.present s b hbP]
    refine ⟨fun hlt => absurd hlt (by linarith [h.g_nonneg]), fun _ => ?_⟩
    have := hP s b hbP
    rw [h.present s b hbP] at this
    exact this
  · by_cases hbF : b ∈ F
    · rw [h.later s b hbF]
      refine ⟨fun _ => ?_, fun hlt => absurd hlt (by linarith [h.c_nonneg])⟩
      have := hF s b hbF
      rw [h.later s b hbF] at this
      exact this
    · rw [h.rest s b hbP hbF]
      exact ⟨fun hlt => absurd hlt (lt_irrefl _), fun hlt => absurd hlt (lt_irrefl _)⟩

end Shift

end ShiftSec

/-! ## The weight of an event (from `Lex.Elections`) and the count of bad actors (from `Lex.Policing`) -/

open Classical in
/-- The weight of the states in which the event `E` happens. -/
noncomputable def chanceOf (C : Contract W) (E : C.State → Prop) : ℝ := ∑ s ∈ C.states with E s, C.prob s

/-- The weight of an event is not negative. -/
theorem chanceOf_nonneg (E : C.State → Prop) : 0 ≤ chanceOf C E :=
  Finset.sum_nonneg fun s _ => (C.prob_pos s).le

/-- An event that happens in some state has positive weight. -/
theorem chanceOf_pos {E : C.State → Prop} {s₀ : C.State} (h : E s₀) : 0 < chanceOf C E := by
  classical
  unfold chanceOf
  exact lt_of_lt_of_le (C.prob_pos s₀) (Finset.single_le_sum (f := C.prob) (fun s _ => (C.prob_pos s).le)
    (Finset.mem_filter.2 ⟨C.mem_states s₀, h⟩))

/-- An event that never happens has weight zero. -/
theorem chanceOf_false : chanceOf C (fun _ => False) = 0 := by
  simp [chanceOf]

/-- **I2 in chances**: an actor follows its self-interest in states weighing more than half of all (`mostly_selfish`).
A representative deciding a question in which it has a stake of its own therefore decides it for itself with chance
above one half (`referendum_on_own_stake`). -/
theorem selfish_gt_half {b : W.Being} (hb : W.actor b) : Contract.mass C < 2 * chanceOf C (fun s => C.selfish s b) := by
  classical
  have h := C.mostly_selfish b hb
  unfold chanceOf Contract.mass
  convert h using 3

/-- **G3 in chances**: an actor is bad in states weighing less than half of all. -/
theorem bad_lt_half (hG : BadMinority C) {b : W.Being} (hb : W.actor b) :
    2 * chanceOf C (fun s => C.bad s b) < Contract.mass C := by
  classical
  have h := hG.lt_half b hb
  unfold chanceOf Contract.mass
  convert h using 2
  unfold Contract.pBad
  rfl

open Classical in
/-- The number of bad actors among the searched beings `Srch` in the state `s`. -/
noncomputable def badCount (C : Contract W) (Srch : Finset W.Being) (s : C.State) : ℝ :=
  ∑ b ∈ Srch, if C.bad s b then (1 : ℝ) else 0

/-- The count of bad actors is never negative. -/
theorem badCount_nonneg (Srch : Finset W.Being) (s : C.State) : 0 ≤ badCount C Srch s :=
  Finset.sum_nonneg fun b _ => by split_ifs <;> norm_num

open Classical in
/-- The expected number of bad actors among the searched is the sum of their chances of being bad. -/
theorem sum_badCount (Srch : Finset W.Being) :
    ∑ s ∈ C.states, C.prob s * badCount C Srch s = ∑ b ∈ Srch, Contract.pBad C b := by
  unfold badCount Contract.pBad
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-! ## One rate on one base (from `Lex.TaxBases`; Const. Art. 131(1) as a core theorem) -/


/-- **Premise `RateLaws` (one base, its rate, its revenue paid out).** The laws `law τ` differ only in the rate `τ` on
one tax base. Each being `b` of the group `G` gets `own b τ` (what it keeps of its own activity on the base after the
tax, at its best response to the rate) plus its share `sh b ≥ 0` of the revenue `rev τ`, which is paid out; beings
outside `G` are untouched by the rate. -/
structure RateLaws (C : Contract W) (G : Finset W.Being) (law : ℝ → C.Law) (own : W.Being → ℝ → ℝ)
    (rev : ℝ → ℝ) (sh : W.Being → ℝ) : Prop where
  inside : ∀ τ s b, b ∈ G → C.welfare (law τ) s b = own b τ + sh b * rev τ
  outside : ∀ τ τ' s b, b ∉ G → C.welfare (law τ) s b = C.welfare (law τ') s b
  sh_nonneg : ∀ b ∈ G, 0 ≤ sh b

/-- **No rate beyond the revenue peak (Const. Art. 131(1); every chooser).** Under `RateLaws`, if a lower rate `τ'`
raises at least as much revenue as `τ`, every being of the group keeps at least as much of its own activity at `τ'`,
and some being keeps strictly more, then the law at `τ` is not justified when the law at `τ'` is feasible. A rate on
the far side of the revenue curve's peak is beaten for some and worse for none. No transfers are needed: the revenue
itself is paid out. -/
theorem Justified.not_past_peak [Nonempty C.State] {G : Finset W.Being} {law : ℝ → C.Law}
    {own : W.Being → ℝ → ℝ} {rev : ℝ → ℝ} {sh : W.Being → ℝ} (P : RateLaws C G law own rev sh) {τ τ' : ℝ}
    (hfeas : law τ' ∈ C.feasible) (hrev : rev τ ≤ rev τ') (hown : ∀ b ∈ G, own b τ ≤ own b τ')
    (hstrict : ∃ b ∈ G, own b τ < own b τ') : ¬ C.Justified (law τ) := by
  obtain ⟨b₀, hb₀, hlt⟩ := hstrict
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine not_justified_of_better hfeas (fun s b => ?_) ⟨s₀, b₀, ?_⟩
  · by_cases hb : b ∈ G
    · rw [P.inside τ s b hb, P.inside τ' s b hb]
      nlinarith [hown b hb, mul_le_mul_of_nonneg_left hrev (P.sh_nonneg b hb)]
    · exact le_of_eq (P.outside τ τ' s b hb)
  · rw [P.inside τ s₀ b₀ hb₀, P.inside τ' s₀ b₀ hb₀]
    nlinarith [mul_le_mul_of_nonneg_left hrev (P.sh_nonneg b₀ hb₀)]

end Contract

/-! ## Premise K: standing by capacity, as a premise only (from `Lex.Standing`) -/

section ByCap

variable {W : World} {C : Contract W}

/-- **Premise K: standing by capacity** (the kind-blind form of the standing parameter). `cap b` is
the level of the capacities that ground standing, measured alike for every kind; `w` turns a level into a lineage's
standing (the parameter). A lineage's standing is `w` of its beings' capacity, and more capacity never means less
standing. Kind, substrate, place and generation do not enter. -/
structure ByCapacity (C : Contract W) (cap : W.Being → ℝ) (w : ℝ → ℝ) : Prop where
  mono : Monotone w
  standing_eq : ∀ b, C.standing (W.lineage b) = w (cap b)

variable {cap : W.Being → ℝ} {w : ℝ → ℝ}

/-- Under K, beings of equal capacity belong to lineages of equal standing. -/
theorem ByCapacity.standing_eq_of_cap (hK : ByCapacity C cap w) {b b' : W.Being} (h : cap b = cap b') :
    C.standing (W.lineage b) = C.standing (W.lineage b') := by
  rw [hK.standing_eq, hK.standing_eq, h]

/-- **(a) Equal capacity, equal chance.** Under K, two beings of equal capacity whose lineages have equally many
copies have the same chance behind the veil, whatever their kinds, substrates, places and generations. -/
theorem ByCapacity.chance_eq (hK : ByCapacity C cap w) {b b' : W.Being} (h : cap b = cap b')
    (hk : copies b = copies b') : C.chance b = C.chance b' := by
  have e1 := Contract.copies_mul_chance (C := C) b
  have e2 := Contract.copies_mul_chance (C := C) b'
  have hpos : (0 : ℝ) < copies b := by exact_mod_cast copies_pos b
  rw [hK.standing_eq_of_cap h, ← e2, ← hk] at e1
  exact mul_left_cancel₀ hpos.ne' e1

/-- **(a) Kind-blind standing rules.** Under K, every exact (nonnegative) standing rule weighs two beings of equal
capacity and copy count alike, whatever their kinds, substrates, places and generations. With §1: the only standing
the veil accepts in the code's institutions is its own, and under K that is a function of capacity. -/
theorem ByCapacity.exact_eq (hK : ByCapacity C cap w) {ω : W.Being → ℝ} (hω : ∀ b, 0 ≤ ω b)
    (hE : Contract.ExactRule C ω) {b b' : W.Being} (h : cap b = cap b') (hk : copies b = copies b') : ω b = ω b' := by
  have e := (Contract.exact_iff ω hω).1 hE b b'
  rw [hK.chance_eq h hk] at e
  exact mul_right_cancel₀ (C.chance_pos b').ne' e

/-- Under K with a strictly increasing `w`, standing is lower exactly where capacity is. -/
theorem ByCapacity.standing_lt_iff (hK : ByCapacity C cap w) (hw : StrictMono w) {b b' : W.Being} :
    C.standing (W.lineage b) < C.standing (W.lineage b') ↔ cap b < cap b' := by
  rw [hK.standing_eq, hK.standing_eq]
  exact hw.lt_iff_lt

/-- **The closed list forces capacity to follow kind (1).** In a core contract under K with a strictly increasing
`w`, every being that is not an animal has exactly an individual's capacity. -/
theorem ByCapacity.core_person_cap (hK : ByCapacity C cap w) (hw : StrictMono w) {h b : W.Being} (hh : W.kind h = .human)
    (hb : W.kind b ≠ .animal) : cap b = cap h := by
  have e := C.persons_equal b h hb (by rw [hh]; decide)
  rw [hK.standing_eq, hK.standing_eq] at e
  exact hw.injective e

/-- **The closed list forces capacity to follow kind (2).** In a core contract under K with a strictly increasing
`w`, every animal has less than an individual's capacity: an animal with a person's capacities has no place in the
core. -/
theorem ByCapacity.core_animal_cap (hK : ByCapacity C cap w) (hw : StrictMono w) {h a : W.Being} (hh : W.kind h = .human)
    (ha : W.kind a = .animal) : cap a < cap h := by
  have e := C.animal_lower a h ha hh
  rwa [hK.standing_eq, hK.standing_eq, hw.lt_iff_lt] at e

/-- In the core, a being that does not live in a body is not an animal (W1). -/
theorem World.not_animal_of_not_body {b : W.Being} (hb : W.substrate b ≠ .body) : W.kind b ≠ .animal := by
  intro ha
  have hl := W.lives b
  rw [ha] at hl
  exact hb hl

/-- **The closed list forces capacity to follow kind (3).** In a core contract under K with a strictly increasing
`w`, a being of less than an individual's capacity is an animal: it lives in a body and is no party. A sentient AI of
less than a person's capacity, in cyberspace or a robot, has no place in the core. -/
theorem ByCapacity.core_low_cap_animal (hK : ByCapacity C cap w) (hw : StrictMono w) {h b : W.Being}
    (hh : W.kind h = .human) (hlow : cap b < cap h) :
    W.kind b = .animal ∧ W.substrate b = .body ∧ ¬ W.party b := by
  have ha : W.kind b = .animal := by
    by_contra hb
    exact absurd (ByCapacity.core_person_cap hK hw hh hb) hlow.ne
  refine ⟨ha, ?_, W.animal_not_party b ha⟩
  by_contra hs
  exact World.not_animal_of_not_body hs ha

end ByCap

/-! ## Weightings: robustness over the standing parameter (from `Lex.Standing`) -/

/-- **An admissible weighting** of the positions: chances and standings that meet the core's axioms on standing (a
lineage's standing shared equally by its copies, persons equal, animals below individuals). Which animals have
standing, and how much, is a parameter of the code; every admissible weighting is one the code might set. -/
structure Weighting (W : World) where
  c : W.Being → ℝ
  σ : W.Lineage → ℝ
  pos : ∀ b, 0 < c b
  split : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, c b = σ L
  cop : ∀ b b', W.lineage b = W.lineage b' → c b = c b'
  pers : ∀ b b', W.kind b ≠ .animal → W.kind b' ≠ .animal → σ (W.lineage b) = σ (W.lineage b')
  low : ∀ b b', W.kind b = .animal → W.kind b' = .human → σ (W.lineage b) < σ (W.lineage b')

namespace Weighting

open Contract (ruleGain not_superior_of_ruleGain superior_iff_ruleGain)

variable {W : World}

/-- The contract `C` under the weighting `ω`: the same laws, states and outcomes, reweighed (`Contract.reweigh`). -/
def weigh (ω : Weighting W) (C : Contract W) : Contract W :=
  Contract.reweigh C ω.c ω.σ ω.pos ω.split ω.cop ω.pers ω.low

/-- The weighting a contract already has. -/
def ofContract (C : Contract W) : Weighting W :=
  ⟨C.chance, C.standing, C.chance_pos, C.standing_split, C.copies_equal, C.persons_equal, C.animal_lower⟩

/-- A contract under its own weighting is itself: the code's weighting is one of the admissible ones. -/
theorem on_ofContract (C : Contract W) : (Weighting.ofContract C).weigh C = C := rfl

/-- **(b) Robustness, stated once.** Every theorem of the code proved for an arbitrary contract holds under every
admissible weighting: the theorems of the general axiom system do not depend on which animals have standing or how
much. -/
theorem robust (P : Contract W → Prop) (hP : ∀ C, P C) (ω : Weighting W) (C : Contract W) : P (ω.weigh C) :=
  hP _

variable {C : Contract W}

/-- **(b) Pareto comparisons do not depend on the weighting.** -/
theorem paretoBetter_on (ω : Weighting W) (l' l : C.Law) : (ω.weigh C).ParetoBetter l' l ↔ C.ParetoBetter l' l :=
  Iff.rfl

/-- **(b) Efficiency (P6) does not depend on the weighting.** -/
theorem efficient_on (ω : Weighting W) (l : C.Law) : (ω.weigh C).Efficient l ↔ C.Efficient l := Iff.rfl

/-- **(b) Step 1 does not depend on the weighting** (protection from suffering is unweighted by standing). -/
theorem protectsExAnte_on (ω : Weighting W) (l : C.Law) :
    Contract.ProtectsExAnte (ω.weigh C) l ↔ Contract.ProtectsExAnte C l := Iff.rfl

/-- **(b) The sustainability floor does not depend on the weighting.** -/
theorem floor_on (ω : Weighting W) (t : ℝ) (l : C.Law) : Contract.Floor (ω.weigh C) t l ↔ Contract.Floor C t l :=
  Iff.rfl

/-- **(b) A Pareto rejection holds under every weighting (every chooser).** -/
theorem not_justified_on_of_better (ω : Weighting W) {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hle : ∀ s b, C.welfare l s b ≤ C.welfare l' s b) (hlt : ∃ s b, C.welfare l s b < C.welfare l' s b) :
    ¬ (ω.weigh C).Justified l :=
  Contract.not_justified_of_better (C := ω.weigh C) hl' hle hlt

/-- **(b) The floor's protection holds under every weighting.** No law leaving some position below `t` is superior,
under any weighting, to a law guaranteeing every position `t` (the chooser `min (·, t)` objects). -/
theorem not_superior_on_of_floor (ω : Weighting W) {l l' : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare l s b)
    (hlow : ∃ s b, C.welfare l' s b < t) : ¬ (ω.weigh C).Superior l' l :=
  Contract.not_superior_of_floor (C := ω.weigh C) hfl hlow

/-- **(b) The veil's verdict against a regressive law survives reweighting toward its losers (every chooser).** If
`l'` beats `l` under the weighting `ω`, the move from `l'` to `l` is regressive, the laws differ only on `S`, some
position loses, and the weighting `ω'` weighs every gain no more and every loss no less than `κ > 0` times `ω` does,
then `l'` beats `l` under `ω'` too. -/
theorem superior_on_mono {ω ω' : Weighting W} {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) {m : ℝ} (hR : Contract.Regressive C l l' m)
    (hloss : ∃ s b, C.welfare l s b < C.welfare l' s b) {κ : ℝ} (hκ : 0 < κ)
    (hw : ∀ s, ∀ b ∈ S, (ω'.c b - κ * ω.c b) * (C.welfare l s b - C.welfare l' s b) ≤ 0)
    (h : (ω.weigh C).Superior l' l) : (ω'.weigh C).Superior l' l := by
  rw [superior_iff_ruleGain (C := ω.weigh C) S hS hR hloss] at h
  rw [superior_iff_ruleGain (C := ω'.weigh C) S hS hR hloss]
  have key : ruleGain C ω'.c S l l' ≤ κ * ruleGain C ω.c S l l' := by
    unfold ruleGain
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have := mul_le_mul_of_nonneg_left (hw s b hb) (C.prob_pos s).le
    nlinarith [this]
  have h' : ruleGain C ω.c S l l' ≤ 0 := h
  show ruleGain C ω'.c S l l' ≤ 0
  nlinarith [key, h']

/-- **(b) Raising the weight of those a law harms never rescues it (every chooser).** The case `κ = 1`: if `ω'` weighs
every being that loses under the move no less, and every being that gains no more, than `ω`, a regressive law beaten
under `ω` is beaten under `ω'`. Raising an animal's standing only strengthens its protection. -/
theorem superior_on_of_raise {ω ω' : Weighting W} {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) {m : ℝ} (hR : Contract.Regressive C l l' m)
    (hloss : ∃ s b, C.welfare l s b < C.welfare l' s b)
    (hlose : ∀ s, ∀ b ∈ S, C.welfare l s b < C.welfare l' s b → ω.c b ≤ ω'.c b)
    (hgain : ∀ s, ∀ b ∈ S, C.welfare l' s b < C.welfare l s b → ω'.c b ≤ ω.c b)
    (h : (ω.weigh C).Superior l' l) : (ω'.weigh C).Superior l' l := by
  refine superior_on_mono S hS hR hloss one_pos (fun s b hb => ?_) h
  rcases lt_trichotomy (C.welfare l s b) (C.welfare l' s b) with h1 | h1 | h1
  · have := hlose s b hb h1
    nlinarith
  · simp [h1]
  · have := hgain s b hb h1
    nlinarith

/-- The factor by which `scaleAnimals` multiplies a being's chance: `ε` for an animal, `1` for anyone else. -/
noncomputable def factor (ε : ℝ) (b : W.Being) : ℝ := if W.kind b = .animal then ε else 1

/-- A lineage's standing is positive: it is its number of copies times a copy's chance. -/
theorem standing_pos (C : Contract W) (b : W.Being) : 0 < C.standing (W.lineage b) := by
  rw [← Contract.copies_mul_chance (C := C) b]
  exact mul_pos (by exact_mod_cast copies_pos b) (C.chance_pos b)

/-- Scaling the chances of a lineage's copies scales its standing alike (copies are of one kind, W7). -/
theorem sum_lineage_factor (C : Contract W) (ε : ℝ) (b : W.Being) :
    ∑ x ∈ (W.finite_lineage (W.lineage b)).toFinset, factor ε x * C.chance x =
      factor ε b * C.standing (W.lineage b) := by
  rw [← C.standing_split, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : W.lineage x = W.lineage b := (Set.Finite.mem_toFinset _).1 hx
  unfold factor
  rw [W.lineage_kind x b hx']

/-- **The weighting that scales every animal's chance by `ε`** (`0 < ε ≤ 1`) and keeps everyone else's: an
admissible weighting the code might set. -/
noncomputable def scaleAnimals (C : Contract W) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) : Weighting W where
  c b := factor ε b * C.chance b
  σ L := ∑ x ∈ (W.finite_lineage L).toFinset, factor ε x * C.chance x
  pos b := mul_pos (by unfold factor; split_ifs <;> linarith) (C.chance_pos b)
  split _ := rfl
  cop b b' h := by
    show factor ε b * C.chance b = factor ε b' * C.chance b'
    unfold factor
    rw [W.lineage_kind b b' h, C.copies_equal b b' h]
  pers b b' hb hb' := by
    show ∑ x ∈ (W.finite_lineage (W.lineage b)).toFinset, factor ε x * C.chance x =
      ∑ x ∈ (W.finite_lineage (W.lineage b')).toFinset, factor ε x * C.chance x
    rw [sum_lineage_factor, sum_lineage_factor]
    unfold factor
    rw [ite_eq_right hb, ite_eq_right hb', C.persons_equal b b' hb hb']
  low b b' hb hb' := by
    show ∑ x ∈ (W.finite_lineage (W.lineage b)).toFinset, factor ε x * C.chance x <
      ∑ x ∈ (W.finite_lineage (W.lineage b')).toFinset, factor ε x * C.chance x
    have hb'' : W.kind b' ≠ .animal := by rw [hb']; decide
    rw [sum_lineage_factor, sum_lineage_factor]
    unfold factor
    rw [ite_eq_left hb, ite_eq_right hb'', one_mul]
    have h1 := C.animal_lower b b' hb hb'
    have h2 := standing_pos C b
    nlinarith [mul_le_mul_of_nonneg_right hε1 h2.le]

/-- Under `scaleAnimals`, the veil's count splits into the persons' part and `ε` times the animals' part. -/
theorem ruleGain_scale (C : Contract W) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (S : Finset W.Being) (l l' : C.Law) :
    ruleGain ((scaleAnimals C ε hε0 hε1).weigh C) ((scaleAnimals C ε hε0 hε1).weigh C).chance S l l' =
      ruleGain C C.chance (S.filter fun b => ¬ W.kind b = .animal) l l' +
        ε * ruleGain C C.chance (S.filter fun b => W.kind b = .animal) l l' := by
  show ∑ s ∈ C.states, ∑ b ∈ S, C.prob s * (factor ε b * C.chance b) * (C.welfare l s b - C.welfare l' s b) = _
  unfold ruleGain
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not S (fun b => W.kind b = .animal), Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_filter] at hb
    simp only [factor, ite_eq_right hb.2]
    ring
  · refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_filter] at hb
    simp only [factor, ite_eq_left hb.2]
    ring

/-- A positive amount stays positive after adding a share `P / (P + |A|)` of any `A`. -/
theorem pos_add_share {P A : ℝ} (hP : 0 < P) : 0 < P + P / (P + |A|) * A := by
  have hden : 0 < P + |A| := add_pos_of_pos_of_nonneg hP (abs_nonneg A)
  have hε0 : 0 < P / (P + |A|) := div_pos hP hden
  have hden' : P + |A| ≠ 0 := hden.ne'
  have h1 : P / (P + |A|) * (P + |A|) = P := by field_simp
  have h2 : P / (P + |A|) * (-|A|) ≤ P / (P + |A|) * A := mul_le_mul_of_nonneg_left (neg_abs_le A) hε0.le
  have h3 : 0 < P / (P + |A|) * P := mul_pos hε0 hP
  nlinarith [h1, h2, h3]

/-- **(b) Where only animals can lose, the weighting decides.** If two laws differ only on `S`, every being of `S`
that is not an animal is no worse off under `l` in any state, and one of them is better off in some state, then some
admissible weighting (one that scales the animals' chances down) leaves `l` unbeaten by `l'`: the utilitarian chooser
then strictly prefers `l`. So the veil's protection of animals from harms that are not suffering, for persons' gains,
always rests on the standing parameter; only step 1 and the floor protect them under every weighting. -/
theorem weighting_decides {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b)
    (hpers : ∀ s, ∀ b ∈ S, W.kind b ≠ .animal → C.welfare l' s b ≤ C.welfare l s b)
    (hgain : ∃ s, ∃ b ∈ S, W.kind b ≠ .animal ∧ C.welfare l' s b < C.welfare l s b) :
    ∃ ω : Weighting W, ¬ (ω.weigh C).Superior l' l := by
  have hP : 0 < ruleGain C C.chance (S.filter fun b => ¬ W.kind b = .animal) l l' := by
    obtain ⟨s₀, b₀, hb₀S, hb₀, hlt⟩ := hgain
    unfold ruleGain
    refine Finset.sum_pos' (fun s _ => Finset.sum_nonneg fun b hb => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
    · rw [Finset.mem_filter] at hb
      exact mul_nonneg (Contract.weight_pos s b).le (sub_nonneg.2 (hpers s b hb.1 hb.2))
    · refine Finset.sum_pos' (fun b hb => ?_) ⟨b₀, Finset.mem_filter.2 ⟨hb₀S, hb₀⟩, ?_⟩
      · rw [Finset.mem_filter] at hb
        exact mul_nonneg (Contract.weight_pos s₀ b).le (sub_nonneg.2 (hpers s₀ b hb.1 hb.2))
      · exact mul_pos (Contract.weight_pos s₀ b₀) (sub_pos.2 hlt)
  have key : ∀ (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1),
      ruleGain ((scaleAnimals C ε h0 h1).weigh C) ((scaleAnimals C ε h0 h1).weigh C).chance S l l' =
        ruleGain C C.chance (S.filter fun b => ¬ W.kind b = .animal) l l' +
          ε * ruleGain C C.chance (S.filter fun b => W.kind b = .animal) l l' :=
    fun ε h0 h1 => ruleGain_scale C ε h0 h1 S l l'
  obtain ⟨P, hPe⟩ : ∃ P, ruleGain C C.chance (S.filter fun b => ¬ W.kind b = .animal) l l' = P := ⟨_, rfl⟩
  obtain ⟨A, hAe⟩ : ∃ A, ruleGain C C.chance (S.filter fun b => W.kind b = .animal) l l' = A := ⟨_, rfl⟩
  rw [hPe] at hP
  simp only [hPe, hAe] at key
  have hden : 0 < P + |A| := add_pos_of_pos_of_nonneg hP (abs_nonneg A)
  have hε0 : 0 < P / (P + |A|) := div_pos hP hden
  have hε1 : P / (P + |A|) ≤ 1 := by
    rw [div_le_iff₀ hden]
    linarith [abs_nonneg A]
  refine ⟨scaleAnimals C (P / (P + |A|)) hε0 hε1, ?_⟩
  refine not_superior_of_ruleGain (C := (scaleAnimals C (P / (P + |A|)) hε0 hε1).weigh C) S hS ?_
  rw [key]
  exact pos_add_share hP

end Weighting

/-! ## One hidden-ability premise (`Tax.TwoTypes`, `Tax.TwoTypesS`, `DoubleDistortion.TaxRule`, `TaxBases.TwoTypesX`,
`TaxBases.NTypes`) -/

/-- **Premise HA (hidden ability).** The beings of the group `G` are of types `ty b` the law cannot see (any type `Θ`:
two abilities, `n + 1` abilities, abilities with a legal rule); under each law `l` each being of `G` gets its type's
utility `u (ty b) (alloc l)` in the allocation the law makes (an income-tax schedule, a schedule with saving or a
harmful good, a tax regime with a legal rule), whatever the state; the beings outside `G` are untouched by the choice
among these laws; and every admissible allocation (the self-selecting menus within the budget, `Adm`) is the
allocation of some feasible law. The two-type, many-type and rule premises of `Lex.Tax`, `Lex.DoubleDistortion` and
`Lex.TaxBases` are its instances (`toHidden`). -/
structure HiddenAbility {W : World} (C : Contract W) (G : Finset W.Being) {Θ A : Type*} (ty : W.Being → Θ)
    (u : Θ → A → ℝ) (Adm : Set A) (alloc : C.Law → A) : Prop where
  inside : ∀ l s b, b ∈ G → C.welfare l s b = u (ty b) (alloc l)
  outside : ∀ l l' s b, b ∉ G → C.welfare l s b = C.welfare l' s b
  rich : ∀ a ∈ Adm, ∃ l ∈ C.feasible, alloc l = a

namespace HiddenAbility

variable {W : World} {C : Contract W} {G : Finset W.Being} {Θ A : Type*} {ty : W.Being → Θ} {u : Θ → A → ℝ}
  {Adm : Set A} {alloc : C.Law → A}

/-- **The one argument behind every hidden-ability result (every chooser).** Under HA, if an admissible allocation
`a` gives every type present in `G` at least what the law `l`'s allocation gives it, and some type present strictly
more, `l` is not justified: the feasible law making `a` is better for some being of `G` and worse for none. -/
theorem not_justified [Nonempty C.State] (P : HiddenAbility C G ty u Adm alloc) {l : C.Law} {a : A}
    (ha : a ∈ Adm) (hle : ∀ b ∈ G, u (ty b) (alloc l) ≤ u (ty b) a)
    (hlt : ∃ b ∈ G, u (ty b) (alloc l) < u (ty b) a) : ¬ C.Justified l := by
  obtain ⟨l', hl', rfl⟩ := P.rich a ha
  obtain ⟨b₀, hb₀, h₀⟩ := hlt
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine Contract.not_justified_of_better hl' (fun s b => ?_) ⟨s₀, b₀, ?_⟩
  · by_cases hb : b ∈ G
    · rw [P.inside l s b hb, P.inside l' s b hb]
      exact hle b hb
    · exact le_of_eq (P.outside l l' s b hb)
  · rw [P.inside l s₀ b₀ hb₀, P.inside l' s₀ b₀ hb₀]
    exact h₀

/-- Under HA, a law's welfare for a being of `G` depends only on its type and the law's allocation: two laws with the
same allocation give every being the same welfare. -/
theorem welfare_eq_of_alloc (P : HiddenAbility C G ty u Adm alloc) {l l' : C.Law} (h : alloc l = alloc l')
    (s : C.State) (b : W.Being) : C.welfare l s b = C.welfare l' s b := by
  by_cases hb : b ∈ G
  · rw [P.inside l s b hb, P.inside l' s b hb, h]
  · exact P.outside l l' s b hb

/-- A smaller set of admissible allocations: HA for `Adm` gives HA for every subset. -/
theorem mono (P : HiddenAbility C G ty u Adm alloc) {Adm' : Set A} (h : Adm' ⊆ Adm) :
    HiddenAbility C G ty u Adm' alloc :=
  ⟨P.inside, P.outside, fun a ha => P.rich a (h ha)⟩

end HiddenAbility

end Lex

/-! # Version 6

What Antitrust, HumanRights, AIGovernance, Cyberspace, Space, Treaties, Administration, Peace, WarLaw, PropertyII,
Health and TortsII asked of the core. `World`,
`Contract` and `TRules` (three rules) keep every field and entry; everything new is a definition, a lemma or a premise
structure.
- **One premise for harm in bad hands** (`Harms`, from `Lex.Treaties`; read in Treaties and Peace for vetoes,
  countermeasures, immunities, unilateral intervention, atrocity and excessive force): a being worse off exactly where
  an actor is bad. Version 4's `HarmInBadHands` is the same premise with the actor's being an actor as a field
  (`Harms.toHarmInBadHands`, `HarmInBadHands.toHarms`).
- **Rules against standards under G** (from `Lex.PersonalRights`, with `Lex.HumanRights`' derogation and
  `Lex.WarLaw`'s bound under G3): `Exception`, `honestTotal`, `bound_lt_half_iff`, `half_le_bound_iff`,
  `ban_not_derived_G3`; `Derogation` (an exception with a declaring office), `abuseMass`; holders bad together
  (`BadTogether`).
- **The order of decision with further rules** (`OrderR`, from `Lex.HumanRights`; for Lex.Defences): the
  contract within the paternalism rules and further rules, their intersection; `orderR_no_derogation`.
- **Countermeasures, one rule** (reconciling `Lex.Treaties` and `Lex.Cyberspace`):
  `countermeasure π v = v / π`, the expected burden equal to the value the veil sets against the act: the harm of a
  breach that can be efficient (`countermeasure_breach`), the whole gain of conduct whose gain the veil does not count
  (`countermeasure_conduct`). `zero_chance_undeters`: a sanction never imposed deters nothing.
- **One waste structure**: version 4's `Waste` (from `Lex.Insolvency` and `Lex.Litigation`) is the shape; the social-cost
  form (`SocialCost`, `Lex.Cyberspace`'s premise S) and version 5's `Surplus` give it (`SocialCost.toWaste`,
  `Surplus.toWaste`); the cost form of the surplus step is `costlier_not_justified` (from `Lex.CostBenefit`, also
  restated in `Lex.PropertyII`).
- **Shared tools moved here** (each once; the modules keep deprecated aliases): `expect_mono`, `nets_of_finite`,
  `mean_split`, `chanceOf_bad`, `lot_two`, `eventually_value_sub_single` (make-whole damages, deletion of a copy);
  rents held in trust for every generation (`superior_of_trust`, Lex.Space's `trust_superior`, used by Space and
  PropertyII); a floor over a group given by a predicate (`superior_of_floorWhere`); concave increments and lossy
  transfers (`incr_anti_add`, `lossy_transfer_le`); notice before ending a hosting or a tenancy (`Tenancy`, from
  `Lex.Cyberspace`; `Lex.PropertyII`'s `TenureGain` is an instance); a rule that spares (`Spares`, from `Lex.WarLaw`;
  `Lex.International`'s `War` is the same premise); premise F (`Continues`, from `Lex.Catastrophe`); sums over all but
  one element (`sum_erase_univ`), the threshold set (`threshold_optimal`) and the aggregation vocabulary
  (`Aggregate.summation`, `weakest`, `bestShot`; from `Lex.Health`).
- The rule against killing an innocent (`SacrificeRule`) is read as follows: as a means of saving others or as
  the object of an attack (docstring only; `kills` stays abstract).
-/

namespace Lex

open Filter

/-! ## Sums, thresholds and aggregation (from `Lex.HumanRights` and `Lex.Health`) -/

/-- A sum over all but one element, for any decidable equality (the models' sums come with the classical one). -/
theorem sum_erase_univ {α : Type*} [Fintype α] (inst : DecidableEq α) (a : α) (f : α → ℝ) :
    ∑ x ∈ @Finset.erase α inst Finset.univ a, f x = ∑ x, f x - f a := by
  let _inst := inst
  exact Finset.sum_erase_eq_sub (Finset.mem_univ a)

open Classical in
/-- **The threshold set is optimal** (clean model; from `Lex.Health`, also `Lex.TaxBases`' registration threshold). Among all subsets `S` of the candidates `U`, the sum of the net
values `f` is largest on the set of candidates whose net value is not negative. -/
theorem threshold_optimal {ι : Type*} (U S : Finset ι) (hS : S ⊆ U) (f : ι → ℝ) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ U.filter (fun i => 0 ≤ f i), f i := by
  calc ∑ i ∈ S, f i ≤ ∑ i ∈ S, max (f i) 0 := Finset.sum_le_sum fun i _ => le_max_left _ _
    _ ≤ ∑ i ∈ U, max (f i) 0 := Finset.sum_le_sum_of_subset_of_nonneg hS fun i _ _ => le_max_right _ _
    _ = ∑ i ∈ U.filter (fun i => 0 ≤ f i), f i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · exact max_eq_left h
      · exact max_eq_right (le_of_lt (not_le.1 h))

namespace Aggregate

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The common level of a summation good: the sum of the efforts (abatement, the usual public good). -/
def summation (x : ι → ℝ) : ℝ := ∑ i, x i

/-- The common level of a weakest-link good: the lowest effort of any polity (surveillance and notification). -/
noncomputable def weakest (x : ι → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty x

/-- The common level of a best-shot good: the highest effort of any project (vaccine development). -/
noncomputable def bestShot (x : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty x

theorem weakest_le (x : ι → ℝ) (i : ι) : weakest x ≤ x i := Finset.inf'_le _ (Finset.mem_univ i)

theorem le_weakest {x : ι → ℝ} {a : ℝ} (h : ∀ i, a ≤ x i) : a ≤ weakest x :=
  Finset.le_inf' _ _ fun i _ => h i

theorem le_bestShot (x : ι → ℝ) (i : ι) : x i ≤ bestShot x := Finset.le_sup' _ (Finset.mem_univ i)

theorem bestShot_le {x : ι → ℝ} {a : ℝ} (h : ∀ i, x i ≤ a) : bestShot x ≤ a :=
  Finset.sup'_le _ _ fun i _ => h i

/-- The weakest link is never above the best shot. -/
theorem weakest_le_bestShot (x : ι → ℝ) : weakest x ≤ bestShot x :=
  (weakest_le x (Classical.arbitrary ι)).trans (le_bestShot x _)

/-- A summation good of nonnegative efforts is at least its best shot. -/
theorem bestShot_le_summation {x : ι → ℝ} (h : ∀ i, 0 ≤ x i) : bestShot x ≤ summation x :=
  bestShot_le fun i => Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)

end Aggregate

/-! ## Countermeasures, one rule (from `Lex.Treaties` and `Lex.Cyberspace`) -/

/-- **The size of a countermeasure**: the value `v` the veil sets against the act, over the chance `π`
that the countermeasure is imposed, so that its expected burden `π · k` is `v`. For a breach whose gain the veil counts
(trade concessions, treaty performance: a breach can be efficient), `v` is the harm of the breach; for conduct
whose gain the veil does not count (attacks, malice), `v` is the whole gain the conduct brings when not answered,
`(1 - π) g`. Both may exceed the injury when the chance is small. -/
noncomputable def countermeasure (π v : ℝ) : ℝ := v / π

theorem countermeasure_mul {π v : ℝ} (hπ : 0 < π) : π * countermeasure π v = v := by
  unfold countermeasure; field_simp

/-- **The rule for breaches that can be efficient** (`Lex.Treaties`): a breach pays exactly when it gains more than it
harms, for every gain, if and only if the countermeasure is the harm over the chance. -/
theorem countermeasure_breach {π h k : ℝ} (hπ : 0 < π) :
    (∀ g, 0 < g - π * k ↔ h < g) ↔ k = countermeasure π h := by
  unfold countermeasure
  constructor
  · intro H
    have e : π * k = h := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := (H ((π * k + h) / 2)).1 (by linarith)
        linarith
      · have := (H ((π * k + h) / 2)).2 (by linarith)
        linarith
    rw [← e]; field_simp
  · rintro rfl g
    have : π * (h / π) = h := by field_simp
    rw [this]
    exact sub_pos

/-- **The rule for conduct whose gain the veil does not count** (`Lex.Cyberspace`): conduct that gains `g` when not
answered (chance `1 - π`) and costs `k` when answered (chance `π`) is deterred exactly when the countermeasure is at
least its whole expected gain over the chance. -/
theorem countermeasure_conduct {π g k : ℝ} (hπ : 0 < π) :
    (1 - π) * g - π * k ≤ 0 ↔ countermeasure π ((1 - π) * g) ≤ k := by
  unfold countermeasure
  rw [div_le_iff₀ hπ]
  constructor <;> intro h <;> linarith

/-- **A sanction never imposed deters nothing** (one fact behind `Treaties.immunity_undeters`,
`WarLaw.captured_court_undeters`, `immune_undeterred`, `delegation_undeters`, `order_excuse_undeters`): with chance
`0` of sanction, any positive gain pays. -/
theorem zero_chance_undeters {g S : ℝ} (hg : 0 < g) : (0 : ℝ) * S < g := by
  rw [zero_mul]; exact hg

/-- **A conduct answered with chance `0` pays** (`countermeasure_conduct` at `π = 0`): its expected gain is its gain. -/
theorem zero_chance_pays {g k : ℝ} (hg : 0 < g) : 0 < (1 - 0) * g - 0 * k := by
  rw [sub_zero, one_mul, zero_mul, sub_zero]; exact hg

namespace Contract

variable {W : World} {C : Contract W}

/-! ## Expectations, harm in bad hands, nets and means (from `Lex.Treaties`) -/

/-- **Expectations follow welfare.** If a being is no worse off under `l'` than under `l` in every state, every
chooser finds it no worse off ex ante. -/
theorem expect_mono {l l' : C.Law} {c : W.Being} (h : ∀ s, C.welfare l s c ≤ C.welfare l' s c) {φ : ℝ → ℝ}
    (hφ : Chooser φ) : C.expect φ l c ≤ C.expect φ l' c :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h s)) (C.prob_pos s).le

/-- **Premise H: a law that harms where an actor is bad.** The being `t` is never better off under `l` than under
`l'`, and strictly worse off in every state in which the actor `k` is bad; no other being is better off under `l`.
Readings in `Lex.Treaties`: `l` lets a veto holder `k` block a decision about itself that protects `t` (§6); `l` imposes on the
beings of `k`'s polity a countermeasure beyond what deters (§8); `l` gives an envoy `k` immunity for its private wrongs
against `t` (§11); in `Lex.Peace`, unilateral intervention, atrocity and excessive force. -/
structure Harms (C : Contract W) (k t : W.Being) (l l' : C.Law) : Prop where
  le : ∀ s, C.welfare l s t ≤ C.welfare l' s t
  lt_of_bad : ∀ s, C.bad s k → C.welfare l s t < C.welfare l' s t
  others : ∀ s c, c ≠ t → C.welfare l s c ≤ C.welfare l' s c

/-- **A law that harms where an actor is bad is beaten (every chooser weakly, the utilitarian strictly).** Since `k`,
an actor, is bad in some state (G2), `l'` is superior to `l` (`superior_of_bad_harm`). -/
theorem Harms.superior {k t : W.Being} {l l' : C.Law} (h : Harms C k t l l') (hk : W.actor k) :
    C.Superior l' l :=
  superior_of_bad_harm hk h.le h.lt_of_bad fun _ hφ c hc => expect_mono (fun s => h.others s c hc) hφ

/-- **... and not justified** wherever `l'` is feasible. -/
theorem Harms.not_justified {k t : W.Being} {l l' : C.Law} (h : Harms C k t l l') (hk : W.actor k)
    (hl' : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hl' (h.superior hk)

/-- **Premise H is version 4's `HarmInBadHands`** with the actor's being an actor as a field. -/
theorem Harms.toHarmInBadHands {k t : W.Being} {l l' : C.Law} (h : Harms C k t l l') (hk : W.actor k) :
    HarmInBadHands C l l' k t :=
  ⟨hk, h.le, h.lt_of_bad, h.others⟩

/-- ... and every `HarmInBadHands` is premise H. -/
theorem HarmInBadHands.toHarms {l l' : C.Law} {k t : W.Being} (h : HarmInBadHands C l l' k t) :
    Harms C k t l l' :=
  ⟨h.victim_le, h.victim_lt, h.others_le⟩

/-- **The veil-weighted gain of `lE` over `lV` from a finite group.** If the two laws differ only for the beings of
`S`, and in every state the chance-weighted gain of `S` is not positive, the veil-weighted net gain of `lE` is
eventually not positive: `lE` only moves welfare around, or destroys some. -/
theorem nets_of_finite {lE lV : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare lE s b = C.welfare lV s b)
    (hsum : ∀ s, ∑ b ∈ S, C.chance b * (C.welfare lE s b - C.welfare lV s b) ≤ 0) :
    ∀ᶠ T in atTop, Contract.netGain C lE lV T ≤ 0 := by
  filter_upwards [Contract.eventually_value_sub S hS id] with T hT
  rw [← Contract.value_id_sub, hT]
  unfold Contract.delta
  refine Finset.sum_nonpos fun s _ => ?_
  have h := mul_le_mul_of_nonneg_left (hsum s) (C.prob_pos s).le
  rw [mul_zero, Finset.mul_sum] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) h
  simp only [id]
  ring

open Classical in
/-- **An expected outcome that turns on whether the enforcer is bad**: the chance that `e` is bad times the outcome
`x` it then gives, plus the rest times the outcome `y` otherwise (`sum_ite_bad`; also the shape of
`MarketFailures.Regulation.capture_test`). -/
theorem mean_split {l : C.Law} {b e : W.Being} {x y : ℝ} (hc : ∀ s, C.bad s e → C.welfare l s b = x)
    (hh : ∀ s, ¬ C.bad s e → C.welfare l s b = y) :
    ∑ s ∈ C.states, C.prob s * C.welfare l s b =
      Contract.pBad C e * x + (∑ s ∈ C.states, C.prob s - Contract.pBad C e) * y := by
  have hw : ∀ s, C.welfare l s b = if C.bad s e then x else y := fun s => by
    split_ifs with hs
    · exact hc s hs
    · exact hh s hs
  simp_rw [hw]
  exact sum_ite_bad e x y

/-- The weight of the states in which the official `o` is bad is its chance of being bad. -/
theorem chanceOf_bad (o : W.Being) : chanceOf C (C.bad · o) = Contract.pBad C o := rfl

/-- **The value of a two-outcome prospect.** A prospect that gives `b` on the event `E` and `a` off it is worth the
weight off `E` times `φ a` plus the weight on `E` times `φ b`. -/
theorem lot_two {σ : Type*} (S : Finset σ) (π : σ → ℝ) (φ : ℝ → ℝ) (E : σ → Prop) [DecidablePred E] (a b : ℝ) :
    lot S π φ (fun s => if E s then b else a) =
      (∑ s ∈ S, π s - ∑ s ∈ S with E s, π s) * φ a + (∑ s ∈ S with E s, π s) * φ b := by
  unfold lot
  have h1 := Finset.sum_filter_add_sum_filter_not S E (fun s => π s * φ (if E s then b else a))
  have h2 := Finset.sum_filter_add_sum_filter_not S E π
  have e1 : ∑ s ∈ S with E s, π s * φ (if E s then b else a) = (∑ s ∈ S with E s, π s) * φ b := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs => by rw [ite_eq_left (Finset.mem_filter.1 hs).2]
  have e2 : ∑ s ∈ S with ¬ E s, π s * φ (if E s then b else a) = (∑ s ∈ S with ¬ E s, π s) * φ a := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs => by rw [ite_eq_right (Finset.mem_filter.1 hs).2]
  rw [← h1, e1, e2, show ∑ s ∈ S with ¬ E s, π s = ∑ s ∈ S, π s - ∑ s ∈ S with E s, π s by linarith]
  ring

/-- **The value of two laws that differ for one being** (`Lex.TortsII`' `makeWhole_delta`, `Lex.Lineages`'
`deletion_cost`): over every long enough horizon, the difference of their values to any chooser is that being's
weight times its own expected change. -/
theorem eventually_value_sub_single {l l' : C.Law} {i : W.Being}
    (hout : ∀ s b, b ≠ i → C.welfare l s b = C.welfare l' s b) (φ : ℝ → ℝ) :
    ∀ᶠ T in Filter.atTop, C.value T φ l - C.value T φ l' =
      C.chance i * ∑ s ∈ C.states, C.prob s * (φ (C.welfare l s i) - φ (C.welfare l' s i)) := by
  refine (eventually_value_sub {i} (fun s b hb => hout s b (by simpa using hb)) φ).mono fun T hT => ?_
  rw [hT, delta, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_singleton]
  ring

/-! ## Groups: rents in trust, floors by predicate, concave increments (from `Lex.Space`) -/

/-- **Rents in trust for every being and generation (every chooser weakly, the cautious chooser strictly;
`Lex.Space`'s `trust_superior`, used by Lex.Space, Lex.PropertyII and later Lex.GlobalGoods).** `P`
are present beings, `L` later ones, all of equal standing (`hch`), alike but for a rent `R > 0`. Under `lp` the present take the rent (each `x + R / |P|`, the later `x`); under `lt` it is held in trust and
paid out per being across the generations (each `x + R / |P ∪ L|`); every other being fares alike. Then `lt` is
superior to `lp`: Jensen (`Contract.superior_of_equalize`). Read for celestial resources (the Moon
Agreement's "common heritage"), for land rents and for global commons: the rent belongs to every being of every
generation, not to the first claimants. -/
theorem superior_of_trust [Nonempty C.State] [DecidableEq W.Being] {P L : Finset W.Being} (hdisj : Disjoint P L) (hP : P.Nonempty)
    (hL : L.Nonempty) {lp lt : C.Law} {w0 x R : ℝ} (hR : 0 < R) (hch : ∀ b ∈ P ∪ L, C.chance b = w0)
    (hp : ∀ s b, b ∈ P → C.welfare lp s b = x + R / P.card) (hl : ∀ s b, b ∈ L → C.welfare lp s b = x)
    (ht : ∀ s b, b ∈ P ∪ L → C.welfare lt s b = x + R / (P ∪ L).card)
    (hout : ∀ s b, b ∉ P ∪ L → C.welfare lp s b = C.welfare lt s b) : C.Superior lt lp := by
  have hPc : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have hGc : (0 : ℝ) < (P ∪ L).card := by exact_mod_cast (hP.mono Finset.subset_union_left).card_pos
  have hcard : ((P ∪ L).card : ℝ) = P.card + L.card := by
    rw [Finset.card_union_of_disjoint hdisj]; push_cast; ring
  have hPc' : (P.card : ℝ) ≠ 0 := hPc.ne'
  have hGc' : (P.card : ℝ) + L.card ≠ 0 := by rw [← hcard]; exact hGc.ne'
  refine superior_of_equalize hch (m := fun _ => x + R / (P ∪ L).card) (fun s b hb => ht s b hb)
    (fun s => ?_) hout ?_
  · show ∑ b ∈ P ∪ L, C.welfare lp s b ≤ ((P ∪ L).card : ℝ) * (x + R / (P ∪ L).card)
    rw [Finset.sum_union hdisj, Finset.sum_congr rfl fun b hb => hp s b hb,
      Finset.sum_congr rfl fun b hb => hl s b hb, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    apply le_of_eq
    rw [hcard]
    field_simp
    ring
  · obtain ⟨s₀⟩ := ‹Nonempty C.State›
    obtain ⟨b, hb⟩ := hL
    refine ⟨s₀, b, Finset.mem_union_right _ hb, ?_⟩
    show C.welfare lp s₀ b < x + R / (P ∪ L).card
    rw [hl s₀ b hb]
    have : 0 < R / (P ∪ L).card := div_pos hR hGc
    linarith

/-- **A floor over a group of beings beats a law that leaves the group short (every chooser weakly, the utilitarian
strictly).** If `l'` and `l` agree outside the beings satisfying `P`, `l'` gives each of them at least `t`, and the
veil-weighted shortfall of `l` against `t` over them is eventually negative, `l'` is superior to `l`. (The core's
`superior_of_floor`, for a group given by a predicate, so that the group may grow with the horizon.) -/
theorem superior_of_floorWhere {P : W.Being → Prop} [DecidablePred P] {l l' : C.Law} {t : ℝ}
    (hout : ∀ s b, ¬ P b → C.welfare l' s b = C.welfare l s b) (hfl : ∀ s b, P b → t ≤ C.welfare l' s b)
    (hsh : ∀ᶠ T in atTop,
      ∑ s ∈ C.states, ∑ b ∈ (W.upto T).filter P, C.prob s * C.chance b * (C.welfare l s b - t) < 0) :
    C.Superior l' l := by
  have split : ∀ (φ : ℝ → ℝ) T, C.value T φ l' - C.value T φ l = ∑ s ∈ C.states, ∑ b ∈ (W.upto T).filter P,
      C.prob s * C.chance b * (φ (C.welfare l' s b) - φ (C.welfare l s b)) := by
    intro φ T
    unfold Contract.value
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · ring
    · rw [hout s b hb]
      ring
  have bound : ∀ (φ : ℝ → ℝ) (k : ℝ), Chooser φ → 0 ≤ k → (∀ y, φ y ≤ φ t + k * (y - t)) → ∀ T,
      -k * ∑ s ∈ C.states, ∑ b ∈ (W.upto T).filter P, C.prob s * C.chance b * (C.welfare l s b - t) ≤
        C.value T φ l' - C.value T φ l := by
    intro φ k hφ hk0 hk T
    rw [split, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hP := (Finset.mem_filter.1 hb).2
    have h1 := hφ.1 (hfl s b hP)
    have h2 := hk (C.welfare l s b)
    have hw := (Contract.weight_pos s b).le
    have : -k * (C.welfare l s b - t) ≤ φ (C.welfare l' s b) - φ (C.welfare l s b) := by linarith
    have := mul_le_mul_of_nonneg_left this hw
    linarith
  refine ⟨hsh.mono fun T hT φ hφ => ?_, id, chooser_id, ?_⟩
  · obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ t
    have := bound φ k hφ hk0 hk T
    nlinarith
  · refine hsh.mono fun T hT => ?_
    have := bound id 1 chooser_id zero_le_one (fun y => by simp) T
    linarith

/-- **The increments of a concave function fall** (`Lex.Space`; `Concentration.incr_anti` is the same fact stated from the top): for `u ≤ v` and `g ≥ 0`,
`φ (v + g) - φ v ≤ φ (u + g) - φ u`. -/
theorem incr_anti_add {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {u v g : ℝ} (huv : u ≤ v) (hg : 0 ≤ g) :
    φ (v + g) - φ v ≤ φ (u + g) - φ u := by
  rcases hg.eq_or_lt with rfl | hg
  · simp
  have hD : 0 < v + g - u := by linarith
  have hD' : v + g - u ≠ 0 := hD.ne'
  have hθ0 : 0 ≤ g / (v + g - u) := div_nonneg hg.le hD.le
  have hθ1 : g / (v + g - u) ≤ 1 := by rw [div_le_one hD]; linarith
  have k1 := hφ.2 (Set.mem_univ u) (Set.mem_univ (v + g)) (sub_nonneg.2 hθ1) hθ0 (by ring)
  have k2 := hφ.2 (Set.mem_univ u) (Set.mem_univ (v + g)) hθ0 (sub_nonneg.2 hθ1) (by ring)
  simp only [smul_eq_mul] at k1 k2
  have e1 : (1 - g / (v + g - u)) * u + g / (v + g - u) * (v + g) = u + g := by field_simp; ring
  have e2 : g / (v + g - u) * u + (1 - g / (v + g - u)) * (v + g) = v := by field_simp; ring
  rw [e1] at k1
  rw [e2] at k2
  linarith

/-- **A lossy transfer toward a being no worse off is rejected by every chooser.** Moving `d ≥ 0` from a giver at `z`
to a receiver at `y`, of which only `g ≤ d` arrives (the rest is lost in carriage across the distance), does not raise
any chooser's `φ (giver) + φ (receiver)` when the receiver starts at or above the giver's end level (`z - d ≤ y`). -/
theorem lossy_transfer_le {φ : ℝ → ℝ} (hφ : Chooser φ) {y z d g : ℝ} (hg : 0 ≤ g) (hgd : g ≤ d)
    (hyz : z - d ≤ y) : φ (z - d) + φ (y + g) ≤ φ z + φ y := by
  have h1 := incr_anti_add hφ.2 hyz hg
  have h2 : φ (z - d + g) ≤ φ z := hφ.1 (by linarith)
  linarith

/-! ## One waste structure: social costs and surpluses give `Waste` (from `Lex.Cyberspace`, `Lex.CostBenefit`) -/

/-- **Premise S (a regime's social cost, shareable; `Lex.Cyberspace`'s `Surplus`).** Under `l` the beings of `G` get in total `κ s - x`, under `l'`
`κ s - y`: `x` and `y` are the social costs of the two regimes (from a clean model); every other being is no worse off
under `l'`. -/
structure SocialCost (C : Contract W) (G : Finset W.Being) (l l' : C.Law) (κ : C.State → ℝ) (x y : ℝ) : Prop where
  total_l : ∀ s, total C G l s = κ s - x
  total_l' : ∀ s, total C G l' s = κ s - y
  out : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b

/-- **The regime with the higher social cost is not justified (every chooser)** under S and the core's transfers
premise for `G`: the other, with the saving shared out, is better for some being and worse for none. -/
theorem SocialCost.not_justified [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ} {x y : ℝ}
    (h : SocialCost C G l l' κ x y) (hT : Transfers C G) (hf : l' ∈ C.feasible) (hxy : y < x) :
    ¬ C.Justified l :=
  not_justified_of_surplus (hT.redistributable hf) h.out (x := -x) (y := -y)
    (fun s => by rw [h.total_l s]; ring) (fun s => by rw [h.total_l' s]; ring) (neg_lt_neg hxy)

/-- **The costlier regime wastes** (the one waste structure): under S, with `y < x`, `l` is version 4's `Waste` against
`l'`. -/
theorem SocialCost.toWaste [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ} {x y : ℝ}
    (h : SocialCost C G l l' κ x y) (hxy : y < x) : Waste C G l l' := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact ⟨h.out, fun s => by rw [h.total_l, h.total_l']; linarith, ⟨s₀, by rw [h.total_l, h.total_l']; linarith⟩⟩

/-- **The smaller surplus wastes** (the one waste structure): version 5's `Surplus` at `x < y`, with nobody outside the
group better off under `l`, is version 4's `Waste`. -/
theorem Surplus.toWaste [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {l l' : C.Law} {x y : ℝ}
    (hx : Surplus C G k0 l x) (hy : Surplus C G k0 l' y)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hxy : x < y) : Waste C G l l' := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact ⟨hout, fun s => by rw [hx s, hy s]; linarith, ⟨s₀, by rw [hx s₀, hy s₀]; linarith⟩⟩

/-- **The veil picks the cheaper regime (every chooser), given transfers** (from `Lex.CostBenefit`; also
`Lex.PropertyII`'s cheaper-avoider rules, good-faith purchase, registries, adverse possession, rent control). Under the one transfers premise for the
group `G` the regime affects (actors and potential victims), if the group's total is `κ s - x` under `l` and
`κ s - y` under the feasible `l'`, with `y < x`, and nobody outside `G` is worse off under `l'`, then `l` is not
justified. With `x` and `y` the social costs of liability and regulation (`CostBenefit.costLiab`, `costReg`),
`CostBenefit.shavell` says which law the veil rejects. -/
theorem costlier_not_justified [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ}
    {x y : ℝ} (hT : Transfers C G) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ s - x) (hlc : ∀ s, total C G l' s = κ s - y) (hxy : y < x) :
    ¬ C.Justified l :=
  not_justified_of_surplus (hT l' hl') hout (fun s => by rw [hl s]; ring) (fun s => by rw [hlc s]; ring)
    (neg_lt_neg hxy)

/-! ## Notice before ending a hosting or a tenancy (from `Lex.Cyberspace`; `Lex.PropertyII`'s `TenureGain`) -/

/-- **Premise N (notice with rent through it; `Lex.Cyberspace`; `Lex.PropertyII`'s `TenureGain` for
land tenancy).** Under `lA` the host may end the hosting of `b` at once; under `lN`
only with notice covering `b`'s move, the rent paid through it. The hosted being is never worse off under `lN` and
better off in some state (it moves instead of being suspended or deleted); the host is never worse off (the rent
covers its cost through the notice); no other being is worse off. -/
structure Tenancy (C : Contract W) (lA lN : C.Law) (host b : W.Being) : Prop where
  ne : host ≠ b
  hosted_le : ∀ s, C.welfare lA s b ≤ C.welfare lN s b
  hosted_lt : ∃ s, C.welfare lA s b < C.welfare lN s b
  host_le : ∀ s, C.welfare lA s host ≤ C.welfare lN s host
  others_le : ∀ s c, c ≠ b → c ≠ host → C.welfare lA s c ≤ C.welfare lN s c

/-- Under N notice is better for some being and worse for none. -/
theorem Tenancy.paretoBetter {lA lN : C.Law} {host b : W.Being} (h : Tenancy C lA lN host b) :
    C.ParetoBetter lN lA := by
  refine ⟨fun s c => ?_, ?_⟩
  · by_cases hcb : c = b
    · subst hcb
      exact h.hosted_le s
    · by_cases hch : c = host
      · subst hch
        exact h.host_le s
      · exact h.others_le s c hcb hch
  · obtain ⟨s, hs⟩ := h.hosted_lt
    exact ⟨s, b, hs⟩

/-- **(c) Ending a being's hosting without notice is not justified (every chooser)** under N, where notice is
feasible. -/
theorem Tenancy.not_justified {lA lN : C.Law} {host b : W.Being} (h : Tenancy C lA lN host b)
    (hf : lN ∈ C.feasible) : ¬ C.Justified lA :=
  fun hj => hj.efficient ⟨lN, hf, h.paretoBetter⟩

/-! ## A rule that spares (from `Lex.WarLaw`; `Lex.International`'s `War` is the same premise) -/

/-- **Premise S (a rule that spares, and changes nothing else).** Under `l` each being gets what it gets under `l'`
less a harm `d ≥ 0`, and some being in some state is harmed. Read for the law of armed conflict (`Lex.WarLaw`): `l'` adds a rule of
conduct in war (distinction, precaution, humane treatment of prisoners, no superfluous injury, no reprisals against
protected beings, capture rather than kill) that both sides follow; `d` is what the rule spares. The clause that
nothing else changes is the substance: the rule does not change which side wins, or what any combatant gets otherwise.
Behind the veil one may be a civilian, a combatant or a prisoner on either side. `Lex.International`'s `War` (war against
settlement) is the same premise (`International.War.toSpares`). -/
structure Spares (C : Contract W) (l l' : C.Law) (d : C.State → W.Being → ℝ) : Prop where
  less : ∀ s b, C.welfare l s b = C.welfare l' s b - d s b
  nonneg : ∀ s b, 0 ≤ d s b
  somewhere : ∃ s b, 0 < d s b

namespace Spares

variable {l l' : C.Law} {d : C.State → W.Being → ℝ}

/-- **A rule that spares is better for some being and worse for none.** -/
theorem paretoBetter (h : Spares C l l' d) : C.ParetoBetter l' l := by
  refine ⟨fun s b => by rw [h.less]; linarith [h.nonneg s b], ?_⟩
  obtain ⟨s, b, hd⟩ := h.somewhere
  exact ⟨s, b, by rw [h.less]; linarith⟩

/-- **A rule that spares is superior (every chooser).** -/
theorem superior (h : Spares C l l' d) : C.Superior l' l :=
  superior_of_paretoBetter h.paretoBetter

/-- **Without the rule, the law is not justified** wherever the law with it is feasible (every chooser). -/
theorem not_justified (h : Spares C l l' d) (hl' : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hl' h.superior
end Spares

/-! ## Premise F: the future continues (from `Lex.Catastrophe`) -/

/-- **Premise F (the future continues).** The total chance of the positions over the horizon grows without bound:
later generations keep coming and are not discounted away (`Lex.Catastrophe`; used by Catastrophe,
LongRun, Bottlenecks, Space and AIGovernance; `Catastrophe.continues_of_humans` derives it). -/
def Continues (C : Contract W) : Prop :=
  Filter.Tendsto (fun T => ∑ b ∈ W.upto T, C.chance b) Filter.atTop Filter.atTop

/-! ## Rules against standards under G (from `Lex.PersonalRights`, `Lex.HumanRights` and `Lex.WarLaw`) -/

section Exceptions

open Classical

/-- **An exception and its use under G.** `lS` (the standard) lets the office held by the actor `o` do an act when it
judges that the weighing favours it; `lR` (the rule) never lets it. The two laws differ only for the beings of `G`.
In every state in which `o` is bad, the standard's chance-weighted net effect on `G` is the loss `abuse` (the act done
for malice, which the veil does not count as a gain); in every state in which `o` is good, it is `honest s` (the
saving the honest use brings, less the act's cost to its target, with court error and unreliable information
included). Nothing is assumed about the size of either. -/
structure Exception (C : Contract W) (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (abuse : ℝ)
    (honest : C.State → ℝ) : Prop where
  official : W.actor o
  outside : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lR s b
  bad_net : ∀ s, C.bad s o → ∑ b ∈ G, C.chance b * (C.welfare lS s b - C.welfare lR s b) = - abuse
  good_net : ∀ s, ¬ C.bad s o → ∑ b ∈ G, C.chance b * (C.welfare lS s b - C.welfare lR s b) = honest s

/-- What the honest use of the exception brings, over the states in which the official is good. -/
noncomputable def honestTotal (C : Contract W) (o : W.Being) (honest : C.State → ℝ) : ℝ :=
  ∑ s ∈ C.states with ¬ C.bad s o, C.prob s * honest s

/-- **The utilitarian's account of an exception.** Over every long enough horizon the net gain of the standard over
the rule is what its honest use brings less the official's chance of being bad times the abuse. -/
theorem Exception.netGain_eq {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Exception C lS lR o G A hon) :
    ∀ᶠ T in atTop, Contract.netGain C lS lR T = honestTotal C o hon - Contract.pBad C o * A := by
  refine (netGain_eq_group G hE.outside).mono fun T hT => ?_
  rw [hT, ← Finset.sum_filter_add_sum_filter_not C.states (fun s => C.bad s o)]
  have h1 : ∑ s ∈ C.states.filter (fun s => C.bad s o),
      C.prob s * ∑ b ∈ G, C.chance b * (C.welfare lS s b - C.welfare lR s b) = - (Contract.pBad C o * A) := by
    rw [Finset.sum_congr rfl fun s hs => by rw [hE.bad_net s (Finset.mem_filter.1 hs).2]]
    rw [← Finset.sum_mul]
    unfold Contract.pBad
    ring
  have h2 : ∑ s ∈ C.states.filter (fun s => ¬ C.bad s o),
      C.prob s * ∑ b ∈ G, C.chance b * (C.welfare lS s b - C.welfare lR s b) = honestTotal C o hon :=
    Finset.sum_congr rfl fun s hs => by rw [hE.good_net s (Finset.mem_filter.1 hs).2]
  rw [h1, h2]
  ring

/-- **The utilitarian prefers the rule exactly when abuse outweighs honest use.** -/
theorem Exception.util_iff {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Exception C lS lR o G A hon) :
    (∀ᶠ T in atTop, C.value T id lS < C.value T id lR) ↔ honestTotal C o hon < Contract.pBad C o * A := by
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and hE.netGain_eq).exists
    have := Contract.value_id_sub (C := C) lS lR T
    linarith
  · intro h
    exact hE.netGain_eq.mono fun T hT => by
      have := Contract.value_id_sub (C := C) lS lR T
      linarith

/-- **Rules against standards (Kaplow, with G supplying the abuse), every chooser.** If the standard's losses are deep
(the move from the rule to the standard is banded) and the expected abuse of the exception by bad officials exceeds
the expected gain from its honest use, the rule "never" is superior to the standard for every chooser. -/
theorem Exception.rule_superior {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Banded C lS lR lo hi) (hlh : lo < hi)
    (hlt : honestTotal C o hon < Contract.pBad C o * A) : C.Superior lR lS :=
  superior_of_banded hB hlh (hE.netGain_eq.mono fun T hT => by rw [hT]; linarith)

/-- **The standard is then not justified** (every chooser). -/
theorem Exception.not_justified {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Exception C lS lR o G A hon) (hR : lR ∈ C.feasible) {lo hi : ℝ} (hB : Banded C lS lR lo hi)
    (hlh : lo < hi) (hlt : honestTotal C o hon < Contract.pBad C o * A) : ¬ C.Justified lS :=
  fun hj => hj.2 lR hR (hE.rule_superior hB hlh hlt)

/-- If the honest use brings at most `h` in every state in which the official is good, its total is at most the good
states' weight times `h`. -/
theorem honestTotal_le {o : W.Being} {hon : C.State → ℝ} {h : ℝ} (hh : ∀ s, ¬ C.bad s o → hon s ≤ h) :
    honestTotal C o hon ≤ (Contract.mass C - Contract.pBad C o) * h := by
  have hsplit := Finset.sum_filter_add_sum_filter_not C.states (fun s => C.bad s o) C.prob
  have hg : ∑ s ∈ C.states.filter (fun s => ¬ C.bad s o), C.prob s = Contract.mass C - Contract.pBad C o := by
    unfold Contract.mass Contract.pBad
    linarith
  unfold honestTotal
  rw [← hg, Finset.sum_mul]
  exact Finset.sum_le_sum fun s hs =>
    mul_le_mul_of_nonneg_left (hh s (Finset.mem_filter.1 hs).2) (C.prob_pos s).le

/-- **The bound, as arithmetic.** With a total weight `M > 0`, an abuse `A > 0` and an honest gain per good state
`h ≥ 0`: if the chance of being bad, as a share of `M`, exceeds `h / (h + A)`, the abuse outweighs the honest use. -/
theorem above_bound {M p h A : ℝ} (hm : 0 < M) (hA : 0 < A) (h0 : 0 ≤ h) (hp : h / (h + A) < p / M) :
    (M - p) * h < p * A := by
  rw [div_lt_div_iff₀ (by linarith) hm] at hp
  nlinarith

/-- **Above the bound the rule is superior (every chooser, deep losses).** If the honest use brings at most `h ≥ 0`
in each state in which the official is good, the abuse is `A > 0`, and the official's chance of being bad (as a share
of the total weight) exceeds `h / (h + A)`, the rule "never" is superior. By G2 the bound is the same for every
official. -/
theorem Exception.rule_superior_above_bound {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Banded C lS lR lo hi)
    (hlh : lo < hi) {h : ℝ} (hh : ∀ s, ¬ C.bad s o → hon s ≤ h) (h0 : 0 ≤ h) (hA : 0 < A)
    (hp : h / (h + A) < Contract.pBad C o / Contract.mass C) : C.Superior lR lS :=
  hE.rule_superior hB hlh ((honestTotal_le hh).trans_lt
    (above_bound (mass_pos_of_actor hE.official) hA h0 hp))

/-- **Where honest use never pays, the rule is superior for every chance of being bad** (every chooser, deep
losses). If the honest use brings nothing in any state in which the official is good, and the abuse is positive, the
rule is superior whatever the official's chance of being bad, since by G2 it is bad in some state. -/
theorem Exception.rule_superior_of_useless {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Banded C lS lR lo hi)
    (hlh : lo < hi) (hh : ∀ s, ¬ C.bad s o → hon s ≤ 0) (hA : 0 < A) : C.Superior lR lS := by
  refine hE.rule_superior hB hlh ?_
  have h1 := honestTotal_le hh
  have h2 := Contract.pBad_pos (C := C) hE.official
  nlinarith

/-- **The bound fits under G3 exactly when the abuse outweighs the honest gain per good state.** Bad actors are a
minority (every chance of being bad is below one half), so the derivation reaches chances of being bad that G3 allows
exactly when `h / (h + A) < 1/2`, that is `h < A`. -/
theorem bound_lt_half_iff {h A : ℝ} (h0 : 0 ≤ h) (hA : 0 < A) : h / (h + A) < 1 / 2 ↔ h < A := by
  rw [div_lt_iff₀ (by linarith)]
  constructor <;> intro <;> linarith

/-- **(b) The bound is at least one half exactly when the abuse is at most the honest gain (clean).** -/
theorem half_le_bound_iff {h A : ℝ} (h0 : 0 ≤ h) (hA : 0 < A) : 1 / 2 ≤ h / (h + A) ↔ A ≤ h := by
  rw [le_div_iff₀ (by linarith)]
  constructor <;> intro hh <;> linarith

/-- **Under G3 the abuse derivation does not reach incidental harm to a reviewed objective (general axiom
system; `Lex.WarLaw`).** Where bad actors are a minority and review keeps the abuse that slips through, `A`, at most the honest gain
per good state, `h`, the hypothesis of `Exception.rule_superior_above_bound` (the chance of being
bad above `h / (h + A)`) fails for every actor: the rule "never attack with incidental harm" is not derived. -/
theorem ban_not_derived_G3 (hG : BadMinority C) {o : W.Being} (ho : W.actor o) {h A : ℝ} (h0 : 0 ≤ h) (hA : 0 < A)
    (hle : A ≤ h) : ¬ (h / (h + A) < pBad C o / mass C) := by
  have h1 := (half_le_bound_iff h0 hA).2 hle
  have h2 := hG.share_lt_half ho
  intro hlt
  unfold mass at hlt
  linarith

/-- **Holders bad together** (`Lex.HumanRights`: the reviewer turns bad with the government). In every state in which the holder `a` (a polity's government) is
bad, the holder `d` (the reviewing court) is bad too: a court the government appoints, pays and can remove serves it
(premise I), and holders under common control are bad together (Lex.Corporations' premise L for copies). -/
def BadTogether (C : Contract W) (a d : W.Being) : Prop := ∀ s, C.bad s a → C.bad s d

/-- A holder is bad together with itself: the premise is consistent. -/
theorem BadTogether.refl (a : W.Being) : BadTogether C a a := fun _ h => h

open Classical in
/-- **An emergency derogation under G.** `lD` lets the office held by the actor `o` do an act once an emergency is
declared by the office held by `d`; `lR` never lets it. The laws differ only for the beings of `G`. A good declarer
declares only a real emergency (`E s`); a bad one declares whenever it wishes. A good `o` uses the power only in a real
emergency, bringing the chance-weighted net `honest s`; a bad `o` uses it for malice whenever an emergency is declared,
the net loss `abuse`. When `d = o`, the user declares its own emergency. -/
structure Derogation (C : Contract W) (lD lR : C.Law) (o d : W.Being) (E : C.State → Prop) (G : Finset W.Being)
    (abuse : ℝ) (honest : C.State → ℝ) : Prop where
  official : W.actor o
  outside : ∀ s b, b ∉ G → C.welfare lD s b = C.welfare lR s b
  bad_net : ∀ s, C.bad s o → ∑ b ∈ G, C.chance b * (C.welfare lD s b - C.welfare lR s b) =
    if E s ∨ C.bad s d then - abuse else 0
  good_net : ∀ s, ¬ C.bad s o → ∑ b ∈ G, C.chance b * (C.welfare lD s b - C.welfare lR s b) =
    if E s then honest s else 0

open Classical in
/-- What the honest use of the derogation brings: over the real emergencies in which the user is good. -/
noncomputable def honestE (C : Contract W) (o : W.Being) (E : C.State → Prop) (honest : C.State → ℝ) : ℝ :=
  ∑ s ∈ C.states with ¬ C.bad s o ∧ E s, C.prob s * honest s

open Classical in
/-- The weight of the states in which the derogation is abused: the user is bad and an emergency is declared (a real
one, or a false one by a bad declarer). -/
noncomputable def abuseMass (C : Contract W) (o d : W.Being) (E : C.State → Prop) : ℝ :=
  ∑ s ∈ C.states with C.bad s o ∧ (E s ∨ C.bad s d), C.prob s

/-- **The utilitarian's account of a derogation.** Over every long enough horizon its net gain over the rule is its
honest use less the weight of the abused states times the abuse. -/
theorem Derogation.netGain_eq {lD lR : C.Law} {o d : W.Being} {E : C.State → Prop} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hD : Derogation C lD lR o d E G A hon) :
    ∀ᶠ T in atTop, netGain C lD lR T = honestE C o E hon - abuseMass C o d E * A := by
  classical
  refine (netGain_eq_group G hD.outside).mono fun T hT => ?_
  rw [hT]
  have key : ∀ s ∈ C.states, C.prob s * ∑ b ∈ G, C.chance b * (C.welfare lD s b - C.welfare lR s b) =
      (if ¬ C.bad s o ∧ E s then C.prob s * hon s else 0) -
        (if C.bad s o ∧ (E s ∨ C.bad s d) then C.prob s else 0) * A := by
    intro s _
    by_cases hb : C.bad s o
    · rw [hD.bad_net s hb]
      by_cases he : E s ∨ C.bad s d
      · rw [ite_eq_left he, ite_eq_right (fun h => h.1 hb), ite_eq_left ⟨hb, he⟩]; ring
      · rw [ite_eq_right he, ite_eq_right (fun h => h.1 hb), ite_eq_right (fun h => he h.2)]; ring
    · rw [hD.good_net s hb]
      by_cases he : E s
      · rw [ite_eq_left he, ite_eq_left ⟨hb, he⟩, ite_eq_right (fun h => hb h.1)]; ring
      · rw [ite_eq_right he, ite_eq_right (fun h => he h.2), ite_eq_right (fun h => hb h.1)]; ring
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold honestE abuseMass
  rw [Finset.sum_filter, Finset.sum_filter]

/-- **The utilitarian prefers the rule exactly when the abuse outweighs the honest use.** -/
theorem Derogation.util_iff {lD lR : C.Law} {o d : W.Being} {E : C.State → Prop} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hD : Derogation C lD lR o d E G A hon) :
    (∀ᶠ T in atTop, C.value T id lD < C.value T id lR) ↔ honestE C o E hon < abuseMass C o d E * A := by
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and hD.netGain_eq).exists
    have := value_id_sub (C := C) lD lR T
    linarith
  · intro h
    exact hD.netGain_eq.mono fun T hT => by
      have := value_id_sub (C := C) lD lR T
      linarith

/-- **"Never derogate", every chooser.** If the derogation's losses are deep (the move from the rule is banded) and its
expected abuse exceeds its honest use, the rule is superior to the derogation for every chooser. -/
theorem Derogation.rule_superior {lD lR : C.Law} {o d : W.Being} {E : C.State → Prop} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hD : Derogation C lD lR o d E G A hon) {lo hi : ℝ}
    (hB : Banded C lD lR lo hi) (hlh : lo < hi)
    (hlt : honestE C o E hon < abuseMass C o d E * A) : C.Superior lR lD :=
  superior_of_banded hB hlh (hD.netGain_eq.mono fun T hT => by rw [hT]; linarith)

/-- **A self-declared emergency is abused in every state in which its user is bad.** Where the declaring office is the
user, or is bad together with it (under its control), the abused states are exactly the user's bad states. -/
theorem abuseMass_of_together {o d : W.Being} {E : C.State → Prop} (h : BadTogether C o d) :
    abuseMass C o d E = pBad C o := by
  classical
  unfold abuseMass pBad
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hb : C.bad s o
  · rw [ite_eq_left ⟨hb, Or.inr (h s hb)⟩, ite_eq_left hb]
  · rw [ite_eq_right (fun h' => hb h'.1), ite_eq_right hb]

/-- **The abuse of a derogation is never more than the user's chance of being bad.** -/
theorem abuseMass_le (o d : W.Being) (E : C.State → Prop) : abuseMass C o d E ≤ pBad C o := by
  classical
  unfold abuseMass pBad
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hb : C.bad s o
  · rw [ite_eq_left hb]
    split_ifs
    · exact le_rfl
    · exact (C.prob_pos s).le
  · rw [ite_eq_right (fun h' => hb h'.1), ite_eq_right hb]

open Classical in
/-- **An independent declarer cuts the abuse.** The abused weight is at most the weight of the states in which the user
is bad in a real emergency plus the weight of those in which the user and the declarer are both bad: with independent
offices (G2) about `p ε + p²`, against the full `p` of a self-declared emergency (`abuseMass_of_together`). -/
theorem abuseMass_le_union (o d : W.Being) (E : C.State → Prop) :
    abuseMass C o d E ≤ (∑ s ∈ C.states with C.bad s o ∧ E s, C.prob s) +
      ∑ s ∈ C.states with C.bad s o ∧ C.bad s d, C.prob s := by
  unfold abuseMass
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have hp := (C.prob_pos s).le
  by_cases h1 : C.bad s o ∧ E s
  · rw [ite_eq_left ⟨h1.1, Or.inl h1.2⟩, ite_eq_left h1]
    split_ifs <;> linarith
  · by_cases h2 : C.bad s o ∧ C.bad s d
    · rw [ite_eq_left ⟨h2.1, Or.inr h2.2⟩, ite_eq_right h1, ite_eq_left h2]
      linarith
    · rw [ite_eq_right (fun h => h.2.elim (fun he => h1 ⟨h.1, he⟩) (fun hd => h2 ⟨h.1, hd⟩)), ite_eq_right h1,
        ite_eq_right h2]
      linarith

open Classical in
/-- **Where the honest use exceeds that bound, the derogation stands.** If the honest use in emergencies exceeds the
abuse times the weight of the states in which the user is bad in a real emergency or bad together with the declarer,
the utilitarian strictly prefers the derogation, so the rule is not superior to it: "never derogate" is then not the
veil's verdict. With an independent declarer this can hold below the bound (`HumanRights.Models.derog_indep_model`). -/
theorem Derogation.not_rejected {lD lR : C.Law} {o d : W.Being} {E : C.State → Prop} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hD : Derogation C lD lR o d E G A hon) (hA : 0 ≤ A)
    (hgt : ((∑ s ∈ C.states with C.bad s o ∧ E s, C.prob s) +
      ∑ s ∈ C.states with C.bad s o ∧ C.bad s d, C.prob s) * A < honestE C o E hon) :
    ¬ C.Superior lR lD := by
  refine not_superior_of_lt chooser_id (hD.netGain_eq.mono fun T hT => ?_)
  have h1 := value_id_sub (C := C) lD lR T
  have h2 := mul_le_mul_of_nonneg_right (abuseMass_le_union (C := C) o d E) hA
  linarith

/-- **A derogation confines the honest use to emergencies.** Where the honest use never loses, what it brings in
emergencies is at most what an exception open at all times would bring (`honestTotal`). -/
theorem honestE_le {o : W.Being} {E : C.State → Prop} {hon : C.State → ℝ} (hpos : ∀ s, ¬ C.bad s o → 0 ≤ hon s) :
    honestE C o E hon ≤ honestTotal C o hon := by
  classical
  unfold honestE honestTotal
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hb : C.bad s o
  · rw [ite_eq_right (fun h' => h'.1 hb), ite_eq_right (fun h' => h' hb)]
  · rw [ite_eq_left hb]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (C.prob_pos s).le (hpos s hb)

open Classical in
/-- **A self-declared derogation is PersonalRights' exception confined to emergencies.** Where the declaring office is
the user or bad together with it, the derogation is an `Exception` with the same abuse and the honest use set to
nothing outside emergencies. Every result of Lex.PersonalRights on rules against standards applies to it. -/
theorem Derogation.toException {lD lR : C.Law} {o d : W.Being} {E : C.State → Prop} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hD : Derogation C lD lR o d E G A hon) (h : BadTogether C o d) :
    Exception C lD lR o G A (fun s => if E s then hon s else 0) where
  official := hD.official
  outside := hD.outside
  bad_net s hs := by rw [hD.bad_net s hs, ite_eq_left (Or.inr (h s hs))]
  good_net s hs := hD.good_net s hs

/-- **Where the rule beats the standing exception, it beats a self-declared derogation (every chooser).** If the
declaring office is the user or under its control, the honest use never loses, the losses are deep, and the abuse
outweighs the honest use of an exception open at all times, the rule is superior to the derogation: a derogation is
that exception with fewer honest uses and the same abuse. -/
theorem Derogation.rule_superior_of_standard {lD lR : C.Law} {o d : W.Being} {E : C.State → Prop}
    {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ} (hD : Derogation C lD lR o d E G A hon)
    (h : BadTogether C o d) (hpos : ∀ s, ¬ C.bad s o → 0 ≤ hon s) {lo hi : ℝ}
    (hB : Banded C lD lR lo hi) (hlh : lo < hi)
    (hlt : honestTotal C o hon < pBad C o * A) : C.Superior lR lD :=
  hD.rule_superior hB hlh (by rw [abuseMass_of_together h]; exact (honestE_le hpos).trans_lt hlt)

open Classical in
/-- **Above the bound, never derogate (every chooser, deep losses).** A self-declared derogation whose honest use
brings at most `h ≥ 0` per state in which the user is good, with abuse `A > 0`, is beaten by the rule whenever the
user's chance of being bad, as a share of the states' weight, exceeds `h / (h + A)`: Lex.PersonalRights' bound. -/
theorem Derogation.rule_superior_above_bound {lD lR : C.Law} {o d : W.Being} {E : C.State → Prop}
    {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ} (hD : Derogation C lD lR o d E G A hon)
    (h : BadTogether C o d) {lo hi : ℝ} (hB : Banded C lD lR lo hi) (hlh : lo < hi) {hh : ℝ}
    (hle : ∀ s, ¬ C.bad s o → (if E s then hon s else 0) ≤ hh) (h0 : 0 ≤ hh) (hA : 0 < A)
    (hp : hh / (hh + A) < pBad C o / mass C) : C.Superior lR lD :=
  (hD.toException h).rule_superior_above_bound hB hlh hle h0 hA hp

/-- **The order of decision with further rules above the contract.** As the core's `Order`, with the rules
`R` (the torture rule, the rule against killing an innocent) ranked beside the paternalism rules: the contract
chooses within all of them where some feasible law meets them all, and alone otherwise; then the cascade. -/
def OrderR (C : Contract W) (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (R : Set C.Law) : Set C.Law :=
  stepFloor C I t
    {l | C.JustifiedFallback (PaternalismRules C I.toLiberties bySurrender irreversible ∩ R) l}

/-- With no further rule, `OrderR` is the core's order of decision. -/
theorem orderR_univ (I : Institutions C) (t : ℝ) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) :
    OrderR C I t bySurrender irreversible Set.univ = Order C I t bySurrender irreversible := by
  unfold OrderR Order
  rw [Set.inter_univ]

/-- **The order with further rules always leaves a choice**: with finitely many feasible laws, at least one. -/
theorem orderR_nonempty (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (R : Set C.Law) (hfin : C.feasible.Finite)
    (hne : C.feasible.Nonempty) : (OrderR C I t bySurrender irreversible R).Nonempty := by
  obtain ⟨l, hl⟩ := exists_justifiedFallback
    (PaternalismRules C I.toLiberties bySurrender irreversible ∩ R) hfin hne
  exact stepFloor_nonempty I t ⟨l, hl⟩

/-- **Every law the order admits is justified within all the rules**, where some feasible law meets them. -/
theorem orderR_justifiedWithin {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {R : Set C.Law} {l : C.Law}
    (h : l ∈ OrderR C I t bySurrender irreversible R)
    (hR : (PaternalismRules C I.toLiberties bySurrender irreversible ∩ R ∩ C.feasible).Nonempty) :
    C.JustifiedWithin (PaternalismRules C I.toLiberties bySurrender irreversible ∩ R) l :=
  (stepFloor_subset I t _ h).1 hR

/-- **No derogation from a ranked right.** Where some feasible law meets the ranked rules, every law the order admits
meets them. A law is fixed before the state is known (G), so a law that meets a rule meets it in every state,
emergencies included: an emergency clause that suspends the rule makes a different law, one outside the rule, which
the order never admits. -/
theorem orderR_no_derogation {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {R : Set C.Law} {l : C.Law}
    (h : l ∈ OrderR C I t bySurrender irreversible R)
    (hR : (PaternalismRules C I.toLiberties bySurrender irreversible ∩ R ∩ C.feasible).Nonempty) : l ∈ R :=
  (orderR_justifiedWithin h hR).2.1.2

end Exceptions

end Contract

end Lex

/-! # Version 7

What Securities, Polities, Adjudication, Obligations, TaxAdmin, TradeII, TaxInternational, GlobalGoods, IPII,
CorporationsII, ConflictOfLaws, Succession, Transitions, Utilities, Defence, Education and Population asked of the
core. `World`, `Contract` and `TRules` (three rules) keep every field and entry;
everything new is a definition, a lemma or a premise structure.
- **Allocations and sortings** (from `Lex.Securities` and `Lex.CorporationsII`): a law decides which items go ahead
  (`gated`, `Alloc`); a rule that corrects another's errors makes the other waste (`Alloc.waste_of`, version 4's
  `Waste`); a test that sorts the items (`Sorting`) is the rule every erring rule loses to.
- **A regressive transfer** (`RegressiveTransfer`, `Lex.Securities`' `InsiderTrades` under a neutral name; also
  `Lex.CorporationsII`' stripping): a move that takes from positions at or below `m`, gives to positions at or above,
  and gains no more than it takes, is beaten by every chooser (`netGain_nonpos`).
- **The surplus step, given transfers, in its total form** (`Transfers.not_justified_of_total`, `Lex.TradeII`' and
  `Lex.IPII`' `rejected_of_surplus`); its `Surplus` form is version 5's `Transfers.not_justified_of_surplus`
  (`Employment.not_justified_of_lower_surplus`, `Utilities.lower_surplus_not_justified`).
- **Pareto tools** (`Lex.Polities`, `Lex.Obligations`): a law that no feasible law can raise for all
  (`justified_of_equal`); a law that helps one being and harms no other (`Unharmed`, `not_justified_of_unharmed`,
  `paretoBetter_of_one`); a pair and the rest (`paretoBetter_of_pair`); a beaten law's equal or worse is beaten
  (`through_another_le`, `Lex.ConflictOfLaws`); a unanimous vote (`margin_pos_of_all`).
- **Lineages under the veil** (`Lex.Population`): a copy's chance is its lineage's standing over its copy count
  (`chance_eq_div`); every chance-weighted sum and the veil's value are sums over lineages (`sum_chance_lineage`,
  `value_lineage`, `value_uniform`, under premise CG `CopiesShareGen`).
- **Two-point Jensen and sharing a loss** (`jensen2`, `share_loss`, `Lex.Transitions`), beside `gain_loss`.
- **Capture of an enforcer** (`Captured`, from `Lex.Treaties`; read in `Lex.GlobalGoods` for aid).
- **Checks on guardians and regulators, in the contract** (`GuardianCheck`, from `Lex.Family`; `Regulation` with
  `jensen_weighted`, `value_by_being`, `sum_prob_add`, from `Lex.MarketFailures`; for `Lex.Education`).
- **Optimisation vocabulary** (`Minimizes`, `Maximizes`: one copy for `Lex.Torts` and `Lex.Corporations`), and the
  aggregation vocabulary completed (`Aggregate.Aggregator`, `summation_update`, `weakest_mono`, `bestShot_mono`,
  `weakest_const`; `Lex.GlobalGoods`' `weakestLink` and `bestShot` are `Aggregate.weakest` and `Aggregate.bestShot`).
- In other modules: court reforms in rates (`Courts.Reform.superior_of_rates` …, `Lex.Adjudication`); premise C
  (`Corporations.ControlTogether`); the panel drawn by lot (`Majority.panelErr`, `lot_panel_lt`,
  `lot_panel_of_badMinority`; `Lex.TradeII`, `Lex.IPII`, `Lex.Adjudication`); the freedom step for a lift that harms no
  one (`International.ban_fails_freedom_step`, `Lex.Polities`); a sure loss against a lottery of losses
  (`International.SureLoss`, `Lex.Defence`'s `Draft`, of which `International.Security` is an instance); statutory
  licences (`IP.licensed`); the three-person transfer model over a state-independent base (`Worlds.Trans3`).
-/

namespace Lex

open Filter

/-! ## Optimisation (from `Lex.Torts` and `Lex.Corporations`) -/

section Optimisation

variable {X : Type*}

/-- `x` minimizes `f`: no alternative costs less. -/
def Minimizes (f : X → ℝ) (x : X) : Prop := ∀ y, f x ≤ f y

/-- `x` maximizes `f`: no alternative gives more. -/
def Maximizes (f : X → ℝ) (x : X) : Prop := ∀ y, f y ≤ f x

end Optimisation

/-- **Jensen's inequality with positive weights** (from `Lex.MarketFailures`), for a concave `φ`: the weighted sum of `φ` is at most the total
weight times `φ` of the weighted mean. -/
theorem jensen_weighted {ι : Type*} {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) (t : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ t, 0 < w i) :
    ∑ i ∈ t, w i * φ (x i) ≤ (∑ i ∈ t, w i) * φ ((∑ i ∈ t, w i * x i) / ∑ i ∈ t, w i) := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp
  have hP : 0 < ∑ i ∈ t, w i := Finset.sum_pos hw ht
  have h1 : ∑ i ∈ t, w i / (∑ j ∈ t, w j) = 1 := by rw [← Finset.sum_div, div_self hP.ne']
  have h := hφ.le_map_sum (t := t) (w := fun i => w i / ∑ j ∈ t, w j) (p := x)
    (fun i hi => (div_pos (hw i hi) hP).le) h1 (fun i _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  have e1 : ∑ i ∈ t, w i / (∑ j ∈ t, w j) * φ (x i) = (∑ i ∈ t, w i * φ (x i)) / ∑ j ∈ t, w j := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ t, w i / (∑ j ∈ t, w j) * x i = (∑ i ∈ t, w i * x i) / ∑ j ∈ t, w j := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, div_le_iff₀ hP] at h
  linarith

namespace Aggregate

/-! ## The aggregation vocabulary completed (from `Lex.GlobalGoods`) -/

/-- **An aggregation technology**: how the efforts of the providers (polities, projects) make the common level of a
global public good. -/
abbrev Aggregator (ι : Type*) := (ι → ℝ) → ℝ

variable {ι : Type*} [Fintype ι]

/-- **Summation: one more unit counts the same whoever provides it** (clean): raising any provider's effort by `d`
raises the common level by exactly `d`. -/
theorem summation_update [DecidableEq ι] (x : ι → ℝ) (i : ι) (d : ℝ) :
    summation (Function.update x i (x i + d)) = summation x + d := by
  have h : Function.update x i (x i + d) = fun j => x j + (Pi.single i d : ι → ℝ) j := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [h]
  simp [summation, Finset.sum_add_distrib]

/-- Summation is monotone (clean). -/
theorem summation_mono {x y : ι → ℝ} (h : ∀ i, x i ≤ y i) : summation x ≤ summation y :=
  Finset.sum_le_sum fun i _ => h i

variable [Nonempty ι]

/-- The weakest link is monotone (clean). -/
theorem weakest_mono {x y : ι → ℝ} (h : ∀ i, x i ≤ y i) : weakest x ≤ weakest y :=
  le_weakest fun i => (weakest_le x i).trans (h i)

/-- The best shot is monotone (clean). -/
theorem bestShot_mono {x y : ι → ℝ} (h : ∀ i, x i ≤ y i) : bestShot x ≤ bestShot y :=
  bestShot_le fun i => (h i).trans (le_bestShot y i)

/-- The weakest link of a common effort is that effort. -/
theorem weakest_const (a : ℝ) : weakest (fun _ : ι => a) = a := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  exact le_antisymm (weakest_le _ i) (le_weakest fun _ => le_rfl)

end Aggregate

namespace Contract

variable {W : World} {C : Contract W}

/-! ## Two-point Jensen and sharing a loss (from `Lex.Transitions`) -/

/-- **Two-point Jensen.** For every chooser, a sure amount at the mean is worth at least the lottery. -/
theorem jensen2 {φ : ℝ → ℝ} (hφ : Chooser φ) {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * φ a + (1 - p) * φ b ≤ φ (p * a + (1 - p) * b) := by
  have := hφ.2.2 (Set.mem_univ a) (Set.mem_univ b) hp0 (by linarith : 0 ≤ 1 - p) (by ring)
  simpa only [smul_eq_mul] using this

/-- **Sharing a loss out of the gains (every chooser).** A loser at `wL` and `n` gainers at `wG`: relief `x ≥ 0` paid
by the gainers in equal parts, lifting the loser no higher than the gainers end (`wL + x ≤ wG - x / n`), is weakly
preferred by every chooser (the utilitarian is indifferent: it is a transfer). -/
theorem share_loss {φ : ℝ → ℝ} (hφ : Chooser φ) {n : ℕ} (hn : 0 < n) {wL wG x : ℝ} (hx : 0 ≤ x)
    (h : wL + x ≤ wG - x / n) :
    φ wL + n * φ wG ≤ φ (wL + x) + n * φ (wG - x / n) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hd0 : 0 ≤ x / n := div_nonneg hx hnpos.le
  have key := gain_loss hφ (x := wL) (g := x) (y := wG) (d := x / n) hx hd0 (by linarith) (by linarith)
  have hd : x / n * n = x := div_mul_cancel₀ x hnpos.ne'
  have k2 : ((φ wG - φ (wG - x / n)) * n) * x ≤ (φ (wL + x) - φ wL) * x := by
    have := mul_le_mul_of_nonneg_right key hnpos.le
    calc ((φ wG - φ (wG - x / n)) * n) * x = (φ wG - φ (wG - x / n)) * x * n := by ring
      _ ≤ (φ (wL + x) - φ wL) * (x / n) * n := this
      _ = (φ (wL + x) - φ wL) * x := by rw [mul_assoc, hd]
  rcases hx.eq_or_lt with h0 | hpos
  · subst h0
    simp
  · have k3 := le_of_mul_le_mul_right k2 hpos
    have e : (φ wG - φ (wG - x / n)) * n = n * φ wG - n * φ (wG - x / n) := by ring
    rw [e] at k3
    linarith

/-! ## Pareto tools (from `Lex.Polities`, `Lex.Obligations`, `Lex.ConflictOfLaws`) -/

/-- **A law that gives every being the same level, which no feasible law can raise for all, is justified.** If `l`
gives every being `m` in every state, and every feasible law that gives every being at least `m` gives exactly `m`,
then no feasible law is superior to `l`: a law leaving someone below `m` is rejected by the cautious chooser
`min (·, m)`, and a law leaving no one below `m` gives the same welfare. -/
theorem justified_of_equal {l : C.Law} (hl : l ∈ C.feasible) {m : ℝ} (heq : ∀ s b, C.welfare l s b = m)
    (htop : ∀ l' ∈ C.feasible, (∀ s b, m ≤ C.welfare l' s b) → ∀ s b, C.welfare l' s b = m) :
    C.Justified l := by
  refine ⟨hl, fun l' hl' hsup => ?_⟩
  by_cases hlow : ∃ s b, C.welfare l' s b < m
  · exact not_superior_of_floor (fun s b => (heq s b).ge) hlow hsup
  · simp only [not_exists, not_lt] at hlow
    have h := htop l' hl' hlow
    exact not_superior_of_le (fun s b => by rw [h s b, heq s b]) hsup

open Classical in
/-- **A vote of a group that all favour a law passes it.** If every voter of the nonempty group `V` expects strictly
more under `l` than under `l'`, the standing-weighted margin of step 6 among `V` for `l` over `l'` is positive. -/
theorem margin_pos_of_all {V : Finset W.Being} (hV : V.Nonempty) {l l' : C.Law}
    (h : ∀ b ∈ V, C.expWelfare l' b < C.expWelfare l b) : 0 < margin C V l l' := by
  unfold margin
  rw [Finset.filter_true_of_mem h, Finset.filter_false_of_mem fun b hb h' => lt_asymm (h b hb) h',
    Finset.sum_empty, sub_zero]
  exact Finset.sum_pos (fun b _ => C.chance_pos b) hV

/-- **Premise (unharmed).** Under `l'` no being other than `b` is worse off than under `l`, in any state. For a
register of membership it holds where votes and benefits follow residence (a member adds no claim beyond those it
holds as a resident); for leaving, where taxes and benefits are set at a level containing both places; for a
colonist's return, where the mover bears its own costs. -/
def Unharmed (C : Contract W) (l l' : C.Law) (b : W.Being) : Prop :=
  ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare l' s c

/-- **A law that helps one being and harms no other beats a law that withholds it** (every chooser; Pareto). -/
theorem not_justified_of_unharmed {l l' : C.Law} {b : W.Being} (hl' : l' ∈ C.feasible) (hu : Unharmed C l l' b)
    (hself : ∀ s, C.welfare l s b ≤ C.welfare l' s b) (hgain : ∃ s, C.welfare l s b < C.welfare l' s b) :
    ¬ C.Justified l := by
  refine not_justified_of_better hl' (fun s c => ?_) (hgain.imp fun s h => ⟨b, h⟩)
  by_cases hc : c = b
  · subst hc
    exact hself s
  · exact hu s c hc

/-- **One being better off, the rest no worse: better for some and worse for none** (`Lex.Polities`' `Unharmed` read as
a Pareto premise). -/
theorem paretoBetter_of_one {l l' : C.Law} {b : W.Being} (hu : Unharmed C l l' b)
    (hself : ∀ s, C.welfare l s b ≤ C.welfare l' s b) (hgain : ∃ s, C.welfare l s b < C.welfare l' s b) :
    C.ParetoBetter l' l := by
  refine ⟨fun s c => ?_, hgain.imp fun s h => ⟨b, h⟩⟩
  by_cases hc : c = b
  · subst hc
    exact hself s
  · exact hu s c hc

/-- **A pair and the rest** (for `Lex.Obligations`): if neither `x` nor `y` is worse off in any state, no other
being is worse off, and `x` or `y` is better off somewhere, the second law is better for some and worse for none. -/
theorem paretoBetter_of_pair {l l' : C.Law} {x y : W.Being} (hx : ∀ s, C.welfare l s x ≤ C.welfare l' s x)
    (hy : ∀ s, C.welfare l s y ≤ C.welfare l' s y)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hgain : ∃ s, C.welfare l s x < C.welfare l' s x ∨ C.welfare l s y < C.welfare l' s y) :
    C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hbx : b = x
    · subst hbx; exact hx s
    · by_cases hby : b = y
      · subst hby; exact hy s
      · exact hrest s b hbx hby
  · obtain ⟨s, h | h⟩ := hgain
    · exact ⟨s, x, h⟩
    · exact ⟨s, y, h⟩

/-- **A law no better for anyone than a beaten law is beaten** (every chooser that rejects `lD`; from
`Lex.ConflictOfLaws`, beside `justified_congr`). If `lX` leaves every being in every state no better off than `lD`,
and a feasible law `lB` is superior to `lD`, then `lX` is not justified: `lB` is superior to it too. In
`Lex.ConflictOfLaws`: a polity may not do through another (extradition, recognition, assistance) what it may not do
itself. -/
theorem through_another_le {lX lD lB : C.Law} (hB : lB ∈ C.feasible) (hsup : C.Superior lB lD)
    (hle : ∀ s b, C.welfare lX s b ≤ C.welfare lD s b) : ¬ C.Justified lX :=
  fun hX => hX.2 lB hB (superior_of_superior_of_prefers hsup (prefers_of_le hle))

/-! ## The surplus step given transfers, in its total form (from `Lex.TradeII` and `Lex.IPII`) -/

/-- **The veil rejects a law of lower total, given transfers (every chooser).** Under the transfers premise for the
group `G`, a law whose group total is `κ s + x` is not justified when a feasible law gives `κ s + y` with `x < y` and
leaves no one outside `G` worse off (`not_justified_of_surplus`). `Lex.TradeII`' and `Lex.IPII`' `rejected_of_surplus`;
its `Surplus` form is `Transfers.not_justified_of_surplus`. -/
theorem Transfers.not_justified_of_total [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ}
    {x y : ℝ} (hT : Transfers C G) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ s + x) (hl'' : ∀ s, total C G l' s = κ s + y) (hxy : x < y) :
    ¬ C.Justified l :=
  Contract.not_justified_of_surplus (hT.redistributable hl') hout hl hl'' hxy

/-! ## Allocations (from `Lex.Securities`)

Many rules decide which of a finite list of things go ahead: which issues are financed, whether a bid for control
succeeds, whether a going concern is kept together, which distributions are paid. In each state each item `i` adds
`v s i` (its net value, of any sign) to the total of the group `G` it concerns when it goes ahead, and nothing when it
does not. A rule `E` corrects a rule `X` when everything `X` lets through and `E` stops is of no positive value, and
everything `E` lets through and `X` stops is of no negative value: then `X` wastes against `E` (`Alloc.waste_of`), and
the veil rejects `X` for every chooser given transfers (`Alloc.not_justified_of`), the utilitarian without them
(`Alloc.not_superior_of`). -/

section Allocations

open Classical in
/-- What an item adds when it goes ahead: its value if `p` holds, else nothing. -/
noncomputable def gated (p : Prop) (x : ℝ) : ℝ := if p then x else 0

/-- Letting through only what has no negative value, and stopping only what has no positive value, never lowers what
an item adds. -/
theorem gated_le {p q : Prop} {x : ℝ} (hpq : p → ¬ q → x ≤ 0) (hqp : q → ¬ p → 0 ≤ x) : gated p x ≤ gated q x := by
  unfold gated
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, ite_true, ite_false, le_refl]
  · exact hpq hp hq
  · exact hqp hq hp

/-- Correcting an error strictly raises what an item adds. -/
theorem gated_lt {p q : Prop} {x : ℝ} (h : (p ∧ ¬ q ∧ x < 0) ∨ (q ∧ ¬ p ∧ 0 < x)) : gated p x < gated q x := by
  unfold gated
  rcases h with ⟨hp, hq, hx⟩ | ⟨hq, hp, hx⟩
  · simp only [hp, hq, ite_true, ite_false]
    exact hx
  · simp only [hp, hq, ite_true, ite_false]
    exact hx

/-- **Premise shape: an allocation.** Under the law `l` the total of the group `G` in the state `s` is a base plus the
value of the items of `I` that go ahead (`go s i`). -/
structure Alloc (C : Contract W) (G : Finset W.Being) (l : C.Law) {ι : Type*} (I : Finset ι)
    (base : C.State → ℝ) (v : C.State → ι → ℝ) (go : C.State → ι → Prop) : Prop where
  total_eq : ∀ s, Contract.total C G l s = base s + ∑ i ∈ I, gated (go s i) (v s i)

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {goX goE : C.State → ι → Prop}

/-- **A rule that corrects another's errors wastes less (version 4's `Waste` derived).** If `E`
stops only items of no positive value that `X` lets through, lets through only items of no negative value that `X`
stops, corrects an error in some state (an item of negative value `X` lets through, or of positive value `X` stops),
and leaves every being outside `G` no worse off, then `X` wastes against `E`. -/
theorem Alloc.waste_of (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v goE)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hXE : ∀ s, ∀ i ∈ I, goX s i → ¬ goE s i → v s i ≤ 0)
    (hEX : ∀ s, ∀ i ∈ I, goE s i → ¬ goX s i → 0 ≤ v s i)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ ¬ goE s i ∧ v s i < 0) ∨ (goE s i ∧ ¬ goX s i ∧ 0 < v s i)) :
    Waste C G lX lE := by
  refine ⟨hout, fun s => ?_, ?_⟩
  · rw [hX.total_eq, hE.total_eq]
    have := Finset.sum_le_sum fun i hi => gated_le (x := v s i) (hXE s i hi) (hEX s i hi)
    linarith
  · obtain ⟨s, i₀, hi₀, h⟩ := herr
    refine ⟨s, ?_⟩
    rw [hX.total_eq, hE.total_eq]
    have := Finset.sum_lt_sum (fun i hi => gated_le (x := v s i) (hXE s i hi) (hEX s i hi))
      ⟨i₀, hi₀, gated_lt h⟩
    linarith

/-- **The rule that corrects another's errors is preferred by every chooser, given transfers.** Under the one
transfers premise for `G` (prices, terms and side payments move value within the group), `X` is not justified where
`E` is feasible. -/
theorem Alloc.not_justified_of (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v goE)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hXE : ∀ s, ∀ i ∈ I, goX s i → ¬ goE s i → v s i ≤ 0)
    (hEX : ∀ s, ∀ i ∈ I, goE s i → ¬ goX s i → 0 ≤ v s i)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ ¬ goE s i ∧ v s i < 0) ∨ (goE s i ∧ ¬ goX s i ∧ 0 < v s i))
    (hT : Transfers C G) (hf : lE ∈ C.feasible) : ¬ C.Justified lX :=
  (Alloc.waste_of hX hE hout hXE hEX herr).not_justified hT hf

/-- **Without transfers, the utilitarian still rejects the rule that errs (utilitarian only).** With equal chances in
`G`, `X` is never superior to the rule that corrects it. -/
theorem Alloc.not_superior_of (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v goE)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hXE : ∀ s, ∀ i ∈ I, goX s i → ¬ goE s i → v s i ≤ 0)
    (hEX : ∀ s, ∀ i ∈ I, goE s i → ¬ goX s i → 0 ≤ v s i)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ ¬ goE s i ∧ v s i < 0) ∨ (goE s i ∧ ¬ goX s i ∧ 0 < v s i))
    {w0 : ℝ} (hch : ∀ b ∈ G, C.chance b = w0) : ¬ C.Superior lX lE :=
  (Alloc.waste_of hX hE hout hXE hEX herr).not_superior hch

/-- **The efficient rule** (an item goes ahead exactly when it adds value) corrects every rule: against any rule
`X` that errs somewhere, `X` wastes. -/
theorem Alloc.waste (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ v s i < 0) ∨ (¬ goX s i ∧ 0 < v s i)) : Waste C G lX lE := by
  refine Alloc.waste_of hX hE hout (fun s i _ _ h => not_lt.1 h) (fun s i _ h _ => h.le) ?_
  obtain ⟨s, i, hi, h⟩ := herr
  refine ⟨s, i, hi, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, not_lt.2 h2.le, h2⟩
  · exact Or.inr ⟨h2, h1, h2⟩

/-- **Every rule that errs is rejected in favour of the efficient one (every chooser, given transfers).** -/
theorem Alloc.not_justified (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ v s i < 0) ∨ (¬ goX s i ∧ 0 < v s i))
    (hT : Transfers C G) (hf : lE ∈ C.feasible) : ¬ C.Justified lX :=
  (Alloc.waste hX hE hout herr).not_justified hT hf

/-- A rule that agrees with another on every item in every state gives the group the same total: the errors are what
the veil weighs. -/
theorem Alloc.total_eq_of_agree (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v goE)
    (hag : ∀ s, ∀ i ∈ I, (goX s i ↔ goE s i)) (s : C.State) :
    total C G lX s = total C G lE s := by
  rw [hX.total_eq, hE.total_eq]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold gated
  by_cases h : goX s i
  · simp only [h, (hag s i hi).1 h, ite_true]
  · have h' : ¬ goE s i := fun h' => h ((hag s i hi).2 h')
    simp only [h, h', ite_false]

/-- **The veil-weighted net gain is not positive** (from `Lex.Securities`) when a move changes only the beings of a finite group and, in
every state, their chance-weighted gains are at most their losses. -/
theorem netGain_nonpos {l l' : C.Law} (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b)
    (hG : ∀ s, ∑ b ∈ G, C.chance b * (C.welfare l s b - C.welfare l' s b) ≤ 0) :
    ∀ᶠ T in atTop, netGain C l l' T ≤ 0 := by
  refine (eventually_ge_atTop (G.sup W.gen)).mono fun T hT => ?_
  unfold netGain
  refine Finset.sum_nonpos fun s _ => ?_
  rw [← Finset.sum_subset (subset_upto hT) (fun b _ hb => by rw [hout s b hb, sub_self, mul_zero])]
  have : ∑ b ∈ G, C.prob s * C.chance b * (C.welfare l s b - C.welfare l' s b) =
      C.prob s * ∑ b ∈ G, C.chance b * (C.welfare l s b - C.welfare l' s b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [this]
  exact mul_nonpos_of_nonneg_of_nonpos (C.prob_pos s).le (hG s)

end Allocations

/-! ## Sortings (from `Lex.CorporationsII`) -/

section Sortings

/-- **Premise shape: a sorting** (from `Lex.CorporationsII`). Every item that passes the test `ok` is of no negative value; every item that fails
it is of no positive value. -/
structure Sorting {σ ι : Type*} (v : σ → ι → ℝ) (ok : σ → ι → Prop) : Prop where
  pass : ∀ s i, ok s i → 0 ≤ v s i
  fail : ∀ s i, ¬ ok s i → v s i ≤ 0

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {goX ok : C.State → ι → Prop}

/-- **The rule that applies a sorting test wastes less than any rule that errs against it.** If `X` lets through an
item that fails the test and is of negative value, or stops one that passes and is of positive value, somewhere, and
leaves the beings outside the group no better off, `X` wastes against the test. -/
theorem Sorting.waste (hS : Sorting v ok) (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v ok)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ ¬ ok s i ∧ v s i < 0) ∨ (ok s i ∧ ¬ goX s i ∧ 0 < v s i)) :
    Waste C G lX lE :=
  Alloc.waste_of hX hE hout (fun s i _ _ h => hS.fail s i h) (fun s i _ h _ => hS.pass s i h) herr

/-- **A rule that errs against a sorting test is not justified (every chooser, given transfers).** -/
theorem Sorting.not_justified (hS : Sorting v ok) (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v ok)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ ¬ ok s i ∧ v s i < 0) ∨ (ok s i ∧ ¬ goX s i ∧ 0 < v s i))
    (hT : Transfers C G) (hf : lE ∈ C.feasible) : ¬ C.Justified lX :=
  (hS.waste hX hE hout herr).not_justified hT hf

/-- **Without transfers, the utilitarian still rejects the rule that errs (utilitarian only)**, when the members of
the group have equal chances: it is never superior to the test. -/
theorem Sorting.not_superior (hS : Sorting v ok) (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v ok)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ ¬ ok s i ∧ v s i < 0) ∨ (ok s i ∧ ¬ goX s i ∧ 0 < v s i))
    {w0 : ℝ} (hch : ∀ b ∈ G, C.chance b = w0) : ¬ C.Superior lX lE :=
  (hS.waste hX hE hout herr).not_superior hch

/-- **A rule that lets everything through is rejected** where some item fails the test and is of negative value
(every chooser, given transfers). -/
theorem Sorting.all_not_justified (hS : Sorting v ok) (hX : Alloc C G lX I base v fun _ _ => True)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ ok s i ∧ v s i < 0) (hT : Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact hS.not_justified hX hE hout ⟨s, i, hi, Or.inl ⟨trivial, h1, h2⟩⟩ hT hf

/-- **A rule that stops everything is rejected** where some item passes the test and is of positive value (every
chooser, given transfers). -/
theorem Sorting.none_not_justified (hS : Sorting v ok) (hX : Alloc C G lX I base v fun _ _ => False)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ok s i ∧ 0 < v s i) (hT : Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact hS.not_justified hX hE hout ⟨s, i, hi, Or.inr ⟨h1, not_false, h2⟩⟩ hT hf

end Sortings

/-! ## A regressive transfer (from `Lex.Securities`' `InsiderTrades`, under a neutral name) -/

section Regressive

/-- **Premise shape: a regressive transfer** (`Lex.Securities`' insider trading, `Lex.CorporationsII`' stripping from
involuntary creditors). Moving from `lB` to `lA` changes only the beings of `G`, takes only from positions at or below
`m` and gives only to positions at or above `m` (`Regressive`), gains at most what it takes (chance-weighted, in every
state), and someone loses somewhere. -/
structure RegressiveTransfer (C : Contract W) (G : Finset W.Being) (lA lB : C.Law) (m : ℝ) : Prop where
  regressive : Regressive C lA lB m
  outside : ∀ s b, b ∉ G → C.welfare lA s b = C.welfare lB s b
  zeroSum : ∀ s, ∑ b ∈ G, C.chance b * (C.welfare lA s b - C.welfare lB s b) ≤ 0
  loses : ∃ s b, C.welfare lA s b < C.welfare lB s b

variable {G : Finset W.Being} {lA lB : C.Law} {m : ℝ}

/-- **The law without the transfer is superior (every chooser).** Every chooser weakly prefers `lB`, and the cautious
chooser `min (·, m)` strictly (`superior_iff_of_regressive`): equality of gains and losses is enough. -/
theorem RegressiveTransfer.superior (h : RegressiveTransfer C G lA lB m) : C.Superior lB lA :=
  (superior_iff_of_regressive h.regressive h.loses).2 (netGain_nonpos h.outside h.zeroSum)

/-- **A regressive transfer is not justified** where the law without it is feasible (every chooser). -/
theorem RegressiveTransfer.not_justified (h : RegressiveTransfer C G lA lB m) (hB : lB ∈ C.feasible) :
    ¬ C.Justified lA :=
  not_justified_of_regressive hB h.regressive h.loses (netGain_nonpos h.outside h.zeroSum)

end Regressive

/-! ## Lineages under the veil (from `Lex.Population`; beside `WeightedVoting.chance_tally`) -/

section Lineages

variable {W : World} (C : Contract W)

/-- The copies of the lineage `L`. -/
noncomputable def copiesOf (L : W.Lineage) : Finset W.Being := (W.finite_lineage L).toFinset

omit C in
/-- A being is a copy of `L` exactly when its lineage is `L`. -/
theorem mem_copiesOf {L : W.Lineage} {b : W.Being} : b ∈ copiesOf L ↔ W.lineage b = L := by
  simp [copiesOf]

omit C in
/-- Every lineage that some being belongs to has a copy. -/
theorem copiesOf_nonempty (b : W.Being) : (copiesOf (W.lineage b)).Nonempty :=
  ⟨b, mem_copiesOf.2 rfl⟩

/-- **A copy's chance is its lineage's standing divided by its copy count** (the dilution rule, from
`Contract.copies_mul_chance`). -/
theorem chance_eq_div (b : W.Being) :
    C.chance b = C.standing (W.lineage b) / (copiesOf (W.lineage b)).card := by
  have h := copies_mul_chance (C := C) b
  have hk : (0 : ℝ) < (copiesOf (W.lineage b)).card := by
    exact_mod_cast Finset.card_pos.2 (copiesOf_nonempty b)
  rw [eq_div_iff hk.ne', ← h, mul_comm]
  rfl

/-- The mean of `g` over the copies of the lineage `L`. -/
noncomputable def lmean (g : W.Being → ℝ) (L : W.Lineage) : ℝ :=
  (∑ b ∈ copiesOf L, g b) / (copiesOf L).card

omit C in
/-- **A lineage whose copies all fare alike has their common value as its mean**, however many copies it has. -/
theorem lmean_of_const {g : W.Being → ℝ} {L : W.Lineage} {a : ℝ} (hne : (copiesOf L).Nonempty)
    (h : ∀ b, W.lineage b = L → g b = a) : lmean g L = a := by
  have hk : (0 : ℝ) < (copiesOf L).card := by exact_mod_cast Finset.card_pos.2 hne
  rw [lmean, Finset.sum_congr rfl fun b hb => h b (mem_copiesOf.1 hb), Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- **`chance_tally` extended to every weighted sum.** For a finite set `E` of beings containing, with each being,
every copy of its lineage, and any quantity `g` of a being, the chance-weighted sum of `g` over `E` is the sum over the
lineages in `E` of the lineage's standing times the mean of `g` over its copies. The copy counts enter only through
that mean: a lineage weighs its standing, however many copies it has. -/
theorem sum_chance_lineage [DecidableEq W.Lineage] (E : Finset W.Being)
    (hE : ∀ b ∈ E, ∀ b', W.lineage b' = W.lineage b → b' ∈ E) (g : W.Being → ℝ) :
    ∑ b ∈ E, C.chance b * g b = ∑ L ∈ E.image W.lineage, C.standing L * lmean g L := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := E) (t := E.image W.lineage) (g := W.lineage)
    (fun b hb => Finset.mem_image_of_mem _ hb)]
  refine Finset.sum_congr rfl fun L hL => ?_
  obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.1 hL
  have e : E.filter (fun b => W.lineage b = W.lineage b₀) = copiesOf (W.lineage b₀) := by
    ext b
    rw [Finset.mem_filter, mem_copiesOf]
    exact ⟨fun h => h.2, fun h => ⟨hE b₀ hb₀ b h, h⟩⟩
  rw [e, lmean, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [chance_eq_div C b, mem_copiesOf.1 hb]
  ring

/-- **Premise CG: copies are counted in one generation.** Copies of one lineage belong to the same generation, so
every horizon of the veil contains a lineage's copies together or none of them. -/
def CopiesShareGen (W : World) : Prop := ∀ b b', W.lineage b = W.lineage b' → W.gen b = W.gen b'

omit C in
/-- Under premise CG every horizon contains, with each being, every copy of its lineage. -/
theorem upto_closed (hG : CopiesShareGen W) (T : ℕ) :
    ∀ b ∈ W.upto T, ∀ b', W.lineage b' = W.lineage b → b' ∈ W.upto T := by
  intro b hb b' h
  rw [World.mem_upto] at hb ⊢
  rw [hG b' b h]
  exact hb

/-- **The veil's value is a sum over lineages** (every chooser). Under premise CG, what a law is worth to any chooser
`φ` over any horizon is the sum, over states and over the lineages of the horizon, of the state's probability times
the lineage's standing times the mean of `φ` of its copies' welfare. Copy counts do not appear. -/
theorem value_lineage [DecidableEq W.Lineage] (hG : CopiesShareGen W) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = ∑ s ∈ C.states, C.prob s *
      ∑ L ∈ (W.upto T).image W.lineage, C.standing L * lmean (fun b => φ (C.welfare l s b)) L := by
  unfold Contract.value
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← sum_chance_lineage C _ (upto_closed hG T), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **Copies treated alike: the value is fixed by the lineages' welfare and standing** (every chooser). If under `l`
every copy of a lineage `L` has the welfare `u s L` in the state `s`, the law's value to every chooser over every
horizon is `∑ s, prob s * ∑ L, standing L * φ (u s L)`: the number of copies of each lineage does not enter. -/
theorem value_uniform [DecidableEq W.Lineage] (hG : CopiesShareGen W) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law)
    (u : C.State → W.Lineage → ℝ) (hu : ∀ s b, C.welfare l s b = u s (W.lineage b)) :
    C.value T φ l = ∑ s ∈ C.states, C.prob s *
      ∑ L ∈ (W.upto T).image W.lineage, C.standing L * φ (u s L) := by
  rw [value_lineage C hG]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun L hL => ?_
  obtain ⟨b₀, -, rfl⟩ := Finset.mem_image.1 hL
  rw [lmean_of_const (copiesOf_nonempty b₀) fun b hb => by rw [hu, hb]]

end Lineages

/-! ## Capture of an enforcer (from `Lex.Treaties`) -/

section Capture

/-- **Premise K: a treaty with an enforcer that may be captured** (from `Lex.Treaties`; read in `Lex.GlobalGoods` for aid
to governments). Without the treaty (`lN`) each being gets `nv b`
whatever the state (the Nash outcome of `International.Economy`, say); under the treaty (`lT`) it gets `gv b` where the
enforcer `e` is good and `cv b` where `e` is bad (captured: it excuses breaches or extracts for itself). -/
structure Captured (C : Contract W) (e : W.Being) (lN lT : C.Law) (nv gv cv : W.Being → ℝ) : Prop where
  none : ∀ s b, C.welfare lN s b = nv b
  honest : ∀ s b, ¬ C.bad s e → C.welfare lT s b = gv b
  captured : ∀ s b, C.bad s e → C.welfare lT s b = cv b

variable {e : W.Being} {lN lT : C.Law} {nv gv cv : W.Being → ℝ}

/-- **The treaty's expected outcome with capture**: the chance that the enforcer is bad times the captured outcome,
plus the rest times the honest outcome. -/
theorem Captured.mean (h : Captured C e lN lT nv gv cv) (b : W.Being) :
    ∑ s ∈ C.states, C.prob s * C.welfare lT s b =
      Contract.pBad C e * cv b + (∑ s ∈ C.states, C.prob s - Contract.pBad C e) * gv b :=
  mean_split (fun s hs => h.captured s b hs) (fun s hs => h.honest s b hs)

/-- **A treaty that beats no treaty even when its enforcer is captured is better for some and worse for none (every
chooser).** If no being is worse off under the treaty, captured or not, and some being is better off with an honest
enforcer, which G2 makes possible, the treaty is better for some and worse for none. -/
theorem Captured.paretoBetter (h : Captured C e lN lT nv gv cv) (he : W.actor e) (hc : ∀ b, nv b ≤ cv b)
    (hg : ∀ b, nv b ≤ gv b) (hb : ∃ b, nv b < gv b) : C.ParetoBetter lT lN := by
  refine ⟨fun s b => ?_, ?_⟩
  · rw [h.none s b]
    by_cases hs : C.bad s e
    · rw [h.captured s b hs]; exact hc b
    · rw [h.honest s b hs]; exact hg b
  · obtain ⟨s, hs⟩ := Contract.exists_good (C := C) he
    obtain ⟨b, hb⟩ := hb
    exact ⟨s, b, by rw [h.none s b, h.honest s b hs]; exact hb⟩

/-- **The capture test is necessary (every chooser weakly, the utilitarian strictly).** If for every being the
treaty's expected outcome with capture is at most what it gets without the treaty, and for some being strictly less,
no treaty is superior: the sure outcome beats a risky one of lower mean for every chooser (Jensen; core
`expect_le_of_floor`). -/
theorem Captured.rejected (h : Captured C e lN lT nv gv cv)
    (hle : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare lT s b ≤ Contract.mass C * nv b)
    (hlt : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lT s b < Contract.mass C * nv b) : C.Superior lN lT := by
  refine Contract.superior_of_expect (fun φ hφ b => ?_) ?_
  · exact Contract.expect_le_of_floor (fun s => (h.none s b).ge) (hle b) hφ
  · obtain ⟨b, hb⟩ := hlt
    refine ⟨b, ?_⟩
    have e1 : C.expect id lT b = ∑ s ∈ C.states, C.prob s * C.welfare lT s b := rfl
    have e2 : C.expect id lN b = Contract.mass C * nv b := by
      show ∑ s ∈ C.states, C.prob s * id (C.welfare lN s b) = Contract.mass C * nv b
      simp only [id, h.none, Contract.mass, Finset.sum_mul]
    rw [e1, e2]
    exact hb

/-- **... and the treaty is then not justified** wherever no treaty is feasible. -/
theorem Captured.not_justified (h : Captured C e lN lT nv gv cv)
    (hle : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare lT s b ≤ Contract.mass C * nv b)
    (hlt : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lT s b < Contract.mass C * nv b) (hlN : lN ∈ C.feasible) :
    ¬ C.Justified lT :=
  fun hj => hj.2 lN hlN (h.rejected hle hlt)

/-- **The capture test suffices for the utilitarian.** If for every being the treaty's expected outcome with capture
is at least what it gets without the treaty, and for some being more, no treaty is not superior to the treaty (core
`not_superior_of_util`). For every chooser it does not suffice (`Models.captured_model`). -/
theorem Captured.util_not_beaten (h : Captured C e lN lT nv gv cv)
    (hge : ∀ b, Contract.mass C * nv b ≤ ∑ s ∈ C.states, C.prob s * C.welfare lT s b)
    (hgt : ∃ b, Contract.mass C * nv b < ∑ s ∈ C.states, C.prob s * C.welfare lT s b) : ¬ C.Superior lN lT := by
  have e2 : ∀ b, C.expect id lN b = Contract.mass C * nv b := fun b => by
    show ∑ s ∈ C.states, C.prob s * id (C.welfare lN s b) = Contract.mass C * nv b
    simp only [id, h.none, Contract.mass, Finset.sum_mul]
  refine Contract.not_superior_of_util (fun b => ?_) ?_
  · rw [e2]; exact hge b
  · obtain ⟨b, hb⟩ := hgt
    exact ⟨b, by rw [e2]; exact hb⟩

end Capture

/-! ## A check on a guardian (from `Lex.Family`) -/

section Guardian

/-- **Premise: a check on a guardian** (004.69, 004.71; from `Lex.Family`, read in `Lex.Education`). `lU` leaves the guardian `k` unchecked, `lC` lets a court
intervene on evidence of harm. The ward `t` is never worse off under `lC`; in every state in which the guardian is bad
(G) it is better off; nobody else is worse off (a good guardian is not touched; what a bad guardian loses is the
malice the veil does not count). -/
structure GuardianCheck (C : Contract W) (k t : W.Being) (lU lC : C.Law) : Prop where
  ward_le : ∀ s, C.welfare lU s t ≤ C.welfare lC s t
  ward_lt : ∀ s, C.bad s k → C.welfare lU s t < C.welfare lC s t
  others : ∀ s c, c ≠ t → C.welfare lU s c ≤ C.welfare lC s c

/-- **(004.69, 004.71) Guardians are checked: intervention on evidence of harm is superior to none** (every chooser
weakly, the utilitarian strictly; G2 gives the state in which the guardian is bad; core
`superior_of_bad_harm`). The same for parents, for guardians of impaired adults, and for developers as
guardians of AIs in training. -/
theorem GuardianCheck.superior {k t : W.Being} {lU lC : C.Law} (h : GuardianCheck C k t lU lC) (hk : W.actor k) :
    C.Superior lC lU := by
  refine superior_of_bad_harm hk h.ward_le h.ward_lt fun φ hφ c hc => ?_
  unfold expect
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h.others s c hc)) (C.prob_pos s).le

/-- An unchecked guardianship is not justified where the check is feasible. -/
theorem GuardianCheck.not_justified {k t : W.Being} {lU lC : C.Law} (h : GuardianCheck C k t lU lC)
    (hk : W.actor k) (hlC : lC ∈ C.feasible) : ¬ C.Justified lU :=
  fun hj => hj.2 lC hlC (h.superior hk)

end Guardian

/-! ## The test for regulation (from `Lex.MarketFailures`, section 7) -/

section Regulation

/-- The veil's value, summed being by being. -/
theorem value_by_being (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = ∑ b ∈ W.upto T, C.chance b * ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) := by
  unfold Contract.value
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- A chance-weighted sum of a constant plus a varying part. -/
theorem sum_prob_add (c : ℝ) (y : C.State → ℝ) :
    ∑ s ∈ C.states, C.prob s * (c + y s) = c * ∑ s ∈ C.states, C.prob s + ∑ s ∈ C.states, C.prob s * y s := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **The regulation premise.** The beings in `G` are the ones the market failure and its regulation affect. Under
the market law `lf` each gets its own `base` plus `m`, whatever the state: the market's outcome does not depend on
who turns out bad. Under the regulating law `lr` each gets its `base` plus `y s`, which depends on the state, above
all on whether the regulator is bad (premise G). Nobody else is affected. -/
structure Regulation (C : Contract W) (G : Finset W.Being) (lf lr : C.Law) (base : W.Being → ℝ) (m : ℝ)
    (y : C.State → ℝ) : Prop where
  market : ∀ s b, b ∈ G → C.welfare lf s b = base b + m
  regulated : ∀ s b, b ∈ G → C.welfare lr s b = base b + y s
  outside : ∀ s b, b ∉ G → C.welfare lr s b = C.welfare lf s b

variable {G : Finset W.Being} {lf lr : C.Law} {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ}

/-- If the regulation's expected outcome is no better than the market's, every chooser finds each being no better
off, in expectation over the states, under the regulation (Jensen). -/
theorem Regulation.being_le (hR : Regulation C G lf lr base m y) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (hy : ∑ s ∈ C.states, C.prob s * y s ≤ (∑ s ∈ C.states, C.prob s) * m) (b : W.Being) :
    ∑ s ∈ C.states, C.prob s * φ (C.welfare lr s b) ≤ ∑ s ∈ C.states, C.prob s * φ (C.welfare lf s b) := by
  by_cases hb : b ∈ G
  · have e1 : ∀ s, C.welfare lf s b = base b + m := fun s => hR.market s b hb
    have e2 : ∀ s, C.welfare lr s b = base b + y s := fun s => hR.regulated s b hb
    simp only [e1, e2]
    rcases C.states.eq_empty_or_nonempty with he | hne
    · simp [he]
    have hP : 0 < ∑ s ∈ C.states, C.prob s := Finset.sum_pos (fun s _ => C.prob_pos s) hne
    have hj := jensen_weighted hφ.2 C.states C.prob (fun s => base b + y s) (fun s _ => C.prob_pos s)
    have hmean : (∑ s ∈ C.states, C.prob s * (base b + y s)) / ∑ s ∈ C.states, C.prob s ≤ base b + m := by
      rw [div_le_iff₀ hP, sum_prob_add]
      nlinarith
    have hc : ∑ s ∈ C.states, C.prob s * φ (base b + m) = (∑ s ∈ C.states, C.prob s) * φ (base b + m) := by
      rw [Finset.sum_mul]
    rw [hc]
    exact hj.trans (mul_le_mul_of_nonneg_left (hφ.1 hmean) hP.le)
  · simp only [hR.outside _ _ hb]
    exact le_rfl

/-- **(e) The test for regulation (every chooser).** Under the regulation premise, a justified regulation has an
expected outcome at least the market's: `P m ≤ Σ prob s · y s` (`P` the total weight of the states). Equivalently,
with `S*` the outcome a perfect regulation would give, the market failure's cost `S* - m` is at least the expected
cost `S* - y s` of the regulation, regulatory failure included. Otherwise every chooser weakly prefers the market
(Jensen: the regulation adds risk and lowers the mean) and the utilitarian strictly, so the market law is superior. -/
theorem Regulation.test (hR : Regulation C G lf lr base m y) (h : C.Justified lr) (hlf : lf ∈ C.feasible)
    (hG : G.Nonempty) : (∑ s ∈ C.states, C.prob s) * m ≤ ∑ s ∈ C.states, C.prob s * y s := by
  by_contra hlt
  push Not at hlt
  refine h.2 lf hlf ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [value_by_being, value_by_being]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hR.being_le hφ hlt.le b) (C.chance_pos b).le
  · obtain ⟨b0, hb0⟩ := hG
    refine Filter.eventually_atTop.2 ⟨W.gen b0, fun T hT => ?_⟩
    rw [value_by_being, value_by_being]
    refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left
      (hR.being_le chooser_id hlt.le b) (C.chance_pos b).le) ⟨b0, W.mem_upto.2 hT, ?_⟩
    refine mul_lt_mul_of_pos_left ?_ (C.chance_pos b0)
    have e1 : ∀ s, C.welfare lf s b0 = base b0 + m := fun s => hR.market s b0 hb0
    have e2 : ∀ s, C.welfare lr s b0 = base b0 + y s := fun s => hR.regulated s b0 hb0
    simp only [e1, e2, id]
    rw [sum_prob_add (base b0) y, sum_prob_add (base b0) (fun _ => m), ← Finset.sum_mul]
    linarith

/-- **(e) Regulation limited to market failures (every chooser).** Let the regulator be an actor `r`. By premise G
it is bad with a positive chance, the same as every actor's (G2), and nobody can tell in advance. Suppose a captured
regulation does strictly worse than the best attainable outcome `S*`, and no regulation does better than `S*`. Then a
justified regulation needs a market failure: the market's outcome `m` is strictly below `S*`. Where the market does
not fail (`m ≥ S*`), no such regulation is justified. -/
theorem Regulation.needs_failure (hR : Regulation C G lf lr base m y) (h : C.Justified lr)
    (hlf : lf ∈ C.feasible) (hG : G.Nonempty) {r : W.Being} (hr : W.actor r) {Sstar : ℝ}
    (hle : ∀ s, y s ≤ Sstar) (hcap : ∀ s, C.bad s r → y s < Sstar) : m < Sstar := by
  have htest := hR.test h hlf hG
  obtain ⟨⟨s1, hs1⟩, -⟩ := C.bad_possible r hr
  have hlt : ∑ s ∈ C.states, C.prob s * y s < ∑ s ∈ C.states, C.prob s * Sstar :=
    Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hle s) (C.prob_pos s).le)
      ⟨s1, C.mem_states s1, mul_lt_mul_of_pos_left (hcap s1 hs1) (C.prob_pos s1)⟩
  rw [← Finset.sum_mul] at hlt
  have hP : 0 < ∑ s ∈ C.states, C.prob s := Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s1, C.mem_states s1⟩
  by_contra hc
  push Not at hc
  have := mul_le_mul_of_nonneg_left hc hP.le
  linarith

open Classical in
/-- **(e) The test with the chance of capture.** If the regulation costs `Rbad` (below `S*`) in the states where the
regulator `r` is bad and `Rgood` where it is good, a justified regulation satisfies
`P_bad · Rbad + P_good · Rgood ≤ P · (S* - m)`: the expected cost of regulating, failure included, is at most the
cost of the market failure. By G2, `P_bad / P` is the chance that any actor is bad. -/
theorem Regulation.capture_test (hR : Regulation C G lf lr base m y) (h : C.Justified lr)
    (hlf : lf ∈ C.feasible) (hG : G.Nonempty) {r : W.Being} {Sstar Rgood Rbad : ℝ}
    (hgood : ∀ s, ¬ C.bad s r → y s = Sstar - Rgood) (hbadr : ∀ s, C.bad s r → y s = Sstar - Rbad) :
    (∑ s ∈ C.states.filter (C.bad · r), C.prob s) * Rbad +
      (∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s) * Rgood ≤
      (∑ s ∈ C.states, C.prob s) * (Sstar - m) := by
  have htest := hR.test h hlf hG
  have hsplit := Finset.sum_filter_add_sum_filter_not C.states (C.bad · r) (fun s => C.prob s * y s)
  have hb : ∑ s ∈ C.states.filter (C.bad · r), C.prob s * y s =
      (∑ s ∈ C.states.filter (C.bad · r), C.prob s) * (Sstar - Rbad) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs => by rw [hbadr s (Finset.mem_filter.1 hs).2]
  have hg : ∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s * y s =
      (∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s) * (Sstar - Rgood) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs => by rw [hgood s (Finset.mem_filter.1 hs).2]
  have hP := Finset.sum_filter_add_sum_filter_not C.states (C.bad · r) C.prob
  have hPS := congrArg (· * Sstar) hP
  nlinarith

/-- **(e) For utilitarian choosers the test is also sufficient.** If the regulation's expected outcome beats the
market's, the utilitarian chooser strictly prefers the regulation over every long enough horizon, so the market law
is not superior to it. (For every chooser this does not follow: see `Models.band_both_justified`.) -/
theorem Regulation.utilitarian (hR : Regulation C G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s) :
    ∀ᶠ T in atTop, C.value T id lf < C.value T id lr := by
  obtain ⟨b0, hb0⟩ := hG
  refine Filter.eventually_atTop.2 ⟨W.gen b0, fun T hT => ?_⟩
  rw [value_by_being, value_by_being]
  have hb : ∀ b, ∑ s ∈ C.states, C.prob s * id (C.welfare lf s b) ≤
      ∑ s ∈ C.states, C.prob s * id (C.welfare lr s b) := by
    intro b
    by_cases hbG : b ∈ G
    · have e1 : ∀ s, C.welfare lf s b = base b + m := fun s => hR.market s b hbG
      have e2 : ∀ s, C.welfare lr s b = base b + y s := fun s => hR.regulated s b hbG
      simp only [e1, e2, id]
      rw [sum_prob_add (base b) y, sum_prob_add (base b) (fun _ => m), ← Finset.sum_mul]
      linarith
    · simp only [hR.outside _ _ hbG]
      exact le_rfl
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hb b) (C.chance_pos b).le)
    ⟨b0, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.chance_pos b0)⟩
  have e1 : ∀ s, C.welfare lf s b0 = base b0 + m := fun s => hR.market s b0 hb0
  have e2 : ∀ s, C.welfare lr s b0 = base b0 + y s := fun s => hR.regulated s b0 hb0
  simp only [e1, e2, id]
  rw [sum_prob_add (base b0) y, sum_prob_add (base b0) (fun _ => m), ← Finset.sum_mul]
  linarith

/-- **(e) A regulation that does no worse than the market even when captured is preferred by every chooser.** If
`y s ≥ m` in every state and `y s > m` in some, the regulation is better for some being and worse for none, so the
market law is not justified. -/
theorem Regulation.paretoBetter (hR : Regulation C G lf lr base m y) (hG : G.Nonempty)
    (hge : ∀ s, m ≤ y s) (hgt : ∃ s, m < y s) : C.ParetoBetter lr lf := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ G
    · rw [hR.market s b hb, hR.regulated s b hb]
      linarith [hge s]
    · rw [hR.outside s b hb]
  · obtain ⟨s, hs⟩ := hgt
    obtain ⟨b, hb⟩ := hG
    exact ⟨s, b, by rw [hR.market s b hb, hR.regulated s b hb]; linarith⟩

end Regulation

end Contract

end Lex

/-! # Version 8

What BasicIncome, Interpretation, CommercialFinance, Regulation, Profession, FederalCourts, EqualityII, Remedies,
Intermediaries, CorporationsIII, SecuritiesII, NationalSecurity, Immigration, Transport, Rectification, Associations,
OrgansII, Resources, TaxFinance, CulturalProperty and EducationII asked of the core. This is the last version.
`World`, `Contract` and `TRules`
(three rules) keep every field and entry; everything new is a definition, a lemma or a premise structure.
- **Selection** (from `Lex.NationalSecurity`): selecting exactly the items of positive net value is optimal
  (`select_optimal`), strictly where a selection takes a harmful item or leaves out a useful one.
- **Rules on the individual's own feature** (from `Lex.Employment` and `Lex.EqualityII`): `matchSurplus`,
  `individual_beats_group`, and the best rule by group (`groupRule_best`).
- **Disapproval at work in expectations** (from `Lex.EducationII`): `Disapproval.expWelfare_le_of_only`.
- **Premise shapes** (in `Lex.Contract`): a saving for one being with nobody worse off (`Saving`, from
  `Lex.CommercialFinance`), a law that costs more (`Costlier`), a law that burns a cost (`Burns`, from
  `Lex.SecuritiesII`), welfare-equivalent laws (`OperatesAs`, from `Lex.FederalCourts`), exit that caps what a polity
  or association imposes (`ExitCap`, from `Lex.Polities`, for `Lex.Associations`).
- **The surplus step, given transfers, in its loss and per-item forms** (`Transfers.not_justified_of_loss`,
  `Transfers.not_justified_of_per_item`, from `Lex.Intermediaries`), beside version 5's `Transfers.not_justified_of_surplus`
  (also `Lex.Resources`' `lower_surplus_rejected`).
- **Comparing two errors for every chooser** (`loss_ratio`, `err_le`, from `Lex.Remedies`), and spreading a loss over
  `n` beings (`spread_n`, generalizing `Lex.CulturalProperty`'s `spread_four`).
Elsewhere: the Mathews test and review graded by exit cost (`Lex.Courts`, from `Lex.Regulation` and
`Lex.Associations`), the court-reform gap form and the two-law band (`Courts.Reform`, from `Lex.OrgansII` and
`Lex.Regulation`), holders bad together (`Courts.together_mass`), the disinterested vote
(`Corporations.disinterested_adopts_iff`, from `Lex.CorporationsIII`), the price-error loss
(`CostBenefit.misprice_loss`, from `Lex.Resources`) and disapproval as no direct harm
(`Speech.directHarmOnly_of_only`, from `Lex.EducationII`). -/

namespace Lex

/-! ## Selection (from `Lex.NationalSecurity`) -/

section Selection

variable {ι : Type*}

/-- **Selecting exactly the items worth selecting is optimal** (clean). For a finite set `I` of items, each with a net
value `f i` when selected, the value of any selection `A ⊆ I` is at most that of selecting exactly the items with
positive net value. Read for classification (`f = v − d`: the hazard value of secrecy less the value of disclosure),
for invoking a privilege (`f = v − L`), and for screening (`f = g − h` for the deals allowed). -/
theorem select_optimal (I A : Finset ι) (hA : A ⊆ I) (f : ι → ℝ) :
    ∑ i ∈ A, f i ≤ ∑ i ∈ I.filter (fun i => 0 < f i), f i := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not A (fun i => 0 < f i)]
  have h1 : ∑ i ∈ A.filter (fun i => ¬ 0 < f i), f i ≤ 0 :=
    Finset.sum_nonpos fun i hi => not_lt.1 (Finset.mem_filter.1 hi).2
  have h2 : ∑ i ∈ A.filter (fun i => 0 < f i), f i ≤ ∑ i ∈ I.filter (fun i => 0 < f i), f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hA)
      fun i hi _ => (Finset.mem_filter.1 hi).2.le
  linarith

/-- **Selecting one item of negative net value loses strictly** (clean): the selection is then strictly worse than
selecting exactly the items with positive net value. -/
theorem select_lt_of_neg (I A : Finset ι) (hA : A ⊆ I) (f : ι → ℝ) {i₀ : ι} (hi₀ : i₀ ∈ A) (hneg : f i₀ < 0) :
    ∑ i ∈ A, f i < ∑ i ∈ I.filter (fun i => 0 < f i), f i := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not A (fun i => 0 < f i)]
  have hmem : i₀ ∈ A.filter (fun i => ¬ 0 < f i) := Finset.mem_filter.2 ⟨hi₀, not_lt.2 hneg.le⟩
  have h1 : ∑ i ∈ A.filter (fun i => ¬ 0 < f i), f i < 0 := by
    rw [← Finset.add_sum_erase _ _ hmem]
    have : ∑ i ∈ (A.filter (fun i => ¬ 0 < f i)).erase i₀, f i ≤ 0 :=
      Finset.sum_nonpos fun i hi => not_lt.1 (Finset.mem_filter.1 (Finset.mem_of_mem_erase hi)).2
    linarith
  have h2 : ∑ i ∈ A.filter (fun i => 0 < f i), f i ≤ ∑ i ∈ I.filter (fun i => 0 < f i), f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hA)
      fun i hi _ => (Finset.mem_filter.1 hi).2.le
  linarith

/-- **Leaving out one item of positive net value loses strictly** (clean). -/
theorem select_lt_of_missing (I A : Finset ι) (hA : A ⊆ I) (f : ι → ℝ) {i₀ : ι} (hi₀ : i₀ ∈ I) (hout : i₀ ∉ A)
    (hpos : 0 < f i₀) : ∑ i ∈ A, f i < ∑ i ∈ I.filter (fun i => 0 < f i), f i := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not A (fun i => 0 < f i)]
  have h1 : ∑ i ∈ A.filter (fun i => ¬ 0 < f i), f i ≤ 0 :=
    Finset.sum_nonpos fun i hi => not_lt.1 (Finset.mem_filter.1 hi).2
  have hsub : A.filter (fun i => 0 < f i) ⊆ (I.filter (fun i => 0 < f i)).erase i₀ := fun i hi =>
    Finset.mem_erase.2 ⟨fun h => hout (by rw [← h]; exact (Finset.mem_filter.1 hi).1),
      Finset.filter_subset_filter _ hA hi⟩
  have hmem : i₀ ∈ I.filter (fun i => 0 < f i) := Finset.mem_filter.2 ⟨hi₀, hpos⟩
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun i hi _ => (Finset.mem_filter.1 (Finset.mem_of_mem_erase hi)).2.le
  rw [← Finset.add_sum_erase _ _ hmem]
  linarith

end Selection

/-! ## Rules on the individual's own feature (from `Lex.Employment` and `Lex.EqualityII`) -/

section Matching

/-- **The matching surplus of a hiring rule.** Candidates `i ∈ I` with productivities `θ i` in the job, whose cost
(the wage plus the outside value of the candidate's time) is `c`; the rule `d` hires `i` when `d i`. -/
def matchSurplus {ι : Type*} (I : Finset ι) (θ : ι → ℝ) (c : ℝ) (d : ι → Bool) : ℝ :=
  ∑ i ∈ I, if d i then θ i - c else 0

/-- One candidate: hiring exactly when productivity covers the cost does at least as well as any decision. -/
theorem match_le (θi c : ℝ) (di : Bool) :
    (if di = true then θi - c else 0) ≤ (if decide (c ≤ θi) = true then θi - c else 0) := by
  by_cases h : c ≤ θi
  · rw [decide_eq_true h]
    cases di
    · show (0 : ℝ) ≤ θi - c
      linarith
    · exact le_rfl
  · rw [decide_eq_false h]
    cases di
    · exact le_rfl
    · show θi - c ≤ 0
      linarith [not_le.1 h]

/-- **Individual assessment beats any group rule (Phelps 1972; Arrow 1973, with the individual observed).** Hiring
each candidate exactly when its own productivity covers the cost gives the largest matching surplus: no rule, and so
no rule that judges a candidate by a group it belongs to (kind, substrate, lineage, sex, origin), does better. Once
the individual's productivity is observed, the group carries no further information. -/
theorem individual_beats_group {ι : Type*} (I : Finset ι) (θ : ι → ℝ) (c : ℝ) (d : ι → Bool) :
    matchSurplus I θ c d ≤ matchSurplus I θ c (fun i => decide (c ≤ θ i)) :=
  Finset.sum_le_sum fun i _ => match_le (θ i) c (d i)

/-- **Strictly, wherever the group rule errs.** If the rule hires a candidate whose productivity is below the cost,
or turns away one whose productivity exceeds it, the individual rule gives a strictly larger matching surplus. -/
theorem individual_beats_group_strict {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c : ℝ} {d : ι → Bool}
    {i₀ : ι} (hi₀ : i₀ ∈ I) (herr : (d i₀ = true ∧ θ i₀ < c) ∨ (d i₀ = false ∧ c < θ i₀)) :
    matchSurplus I θ c d < matchSurplus I θ c (fun i => decide (c ≤ θ i)) := by
  unfold matchSurplus
  refine Finset.sum_lt_sum (fun i _ => match_le (θ i) c (d i)) ⟨i₀, hi₀, ?_⟩
  show (if d i₀ = true then θ i₀ - c else 0) < (if decide (c ≤ θ i₀) = true then θ i₀ - c else 0)
  rcases herr with ⟨hd, hlt⟩ | ⟨hd, hlt⟩
  · rw [hd, decide_eq_false (not_le.2 hlt)]
    show θ i₀ - c < 0
    linarith
  · rw [hd, decide_eq_true hlt.le]
    show (0 : ℝ) < θ i₀ - c
    linarith

/-- **The best rule by group is exact for the information it has.** Candidates `i ∈ I` belong to groups `g i`; a rule
that can see only the group acts on all of a group or none of it (`fun i => D (g i)`). The rule that acts on a group
exactly when the group's total gain `∑ (θ j - c)` over its members is nonnegative does at least as well as every rule
by group. So where the group is all the information there is, a group-conscious rule is the best rule, and the veil's
surplus test does not reject it. -/
theorem groupRule_best {ι κ : Type*} [DecidableEq κ] (I : Finset ι) (θ : ι → ℝ) (c : ℝ) (g : ι → κ)
    (D : κ → Bool) :
    matchSurplus I θ c (fun i => D (g i)) ≤
      matchSurplus I θ c (fun i => decide (0 ≤ ∑ j ∈ I with g j = g i, (θ j - c))) := by
  unfold matchSurplus
  have hmap : ∀ i ∈ I, g i ∈ I.image g := fun i hi => Finset.mem_image_of_mem g hi
  rw [← Finset.sum_fiberwise_of_maps_to hmap, ← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_le_sum fun k _ => ?_
  have e1 : ∑ i ∈ I with g i = k, (if D (g i) = true then θ i - c else 0) =
      if D k = true then ∑ i ∈ I with g i = k, (θ i - c) else 0 := by
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]]
    by_cases hD : D k = true <;> simp [hD]
  have e2 : ∑ i ∈ I with g i = k,
      (if decide (0 ≤ ∑ j ∈ I with g j = g i, (θ j - c)) = true then θ i - c else 0) =
      if 0 ≤ ∑ i ∈ I with g i = k, (θ i - c) then ∑ i ∈ I with g i = k, (θ i - c) else 0 := by
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]]
    simp
  rw [e1, e2]
  by_cases hS : 0 ≤ ∑ i ∈ I with g i = k, (θ i - c)
  · simp only [hS, ↓reduceIte]
    split_ifs
    · exact le_rfl
    · exact hS
  · simp only [hS, ↓reduceIte]
    split_ifs
    · exact (not_le.1 hS).le
    · exact le_rfl

end Matching

/-! ## Disapproval in expectations (from `Lex.EducationII`) -/

namespace Disapproval

variable {W : World} {C : Contract W}

/-- If lifting a restriction of `b`'s conduct costs the others only disapproval, no other being expects less. -/
theorem expWelfare_le_of_only (D : Disapproval C) {l l' : C.Law} {b : W.Being} (h : D.Only l l' b) {c : W.Being}
    (hc : c ≠ b) : C.expWelfare l c ≤ C.expWelfare l' c :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (D.welfare_le_of_only h s c hc) (C.prob_pos s).le

end Disapproval

namespace Contract

/-! ## Premise shapes -/

section Saving

variable {W : World} {C : Contract W}

/-- **Premise shape: a saving for one being, nobody worse off.** Under `l'` the being `d` gets at least `κ s` more
than under `l` in every state `s`, `κ` is never negative and positive in some state, and no other being is worse off.
(In credit markets: lenders price both laws and break even under both, so the saving reaches the debtor.) -/
structure Saving (C : Contract W) (l l' : C.Law) (d : W.Being) (κ : C.State → ℝ) : Prop where
  gain : ∀ s, C.welfare l s d + κ s ≤ C.welfare l' s d
  others : ∀ s b, b ≠ d → C.welfare l s b ≤ C.welfare l' s b
  nonneg : ∀ s, 0 ≤ κ s
  pos : ∃ s, 0 < κ s

variable {l l' : C.Law} {d : W.Being} {κ : C.State → ℝ}

/-- **A saving with nobody worse off is a Pareto improvement.** -/
theorem Saving.paretoBetter (h : Saving C l l' d κ) : C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b = d
    · rw [hb]
      linarith [h.gain s, h.nonneg s]
    · exact h.others s b hb
  · obtain ⟨s, hs⟩ := h.pos
    exact ⟨s, d, by linarith [h.gain s]⟩

/-- **A saving is superior, for every chooser** (weakly every chooser, strictly the utilitarian). -/
theorem Saving.superior (h : Saving C l l' d κ) : C.Superior l' l :=
  superior_of_paretoBetter h.paretoBetter

/-- **The law without the saving is not justified** (every chooser; no transfers needed), where the law with it is
feasible. -/
theorem Saving.not_justified (h : Saving C l l' d κ) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  not_justified_of_superior hf h.superior

/-- **Premise shape: a law that costs more.** Under `l` the group `G` gets, in every state `s`, at least `κ s` less
in total than under `l'`, with `κ` never negative and positive in some state, and no being outside `G` is better off
under `l`. -/
structure Costlier (C : Contract W) (G : Finset W.Being) (l l' : C.Law) (κ : C.State → ℝ) : Prop where
  out : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b
  cost : ∀ s, total C G l s + κ s ≤ total C G l' s
  nonneg : ∀ s, 0 ≤ κ s
  pos : ∃ s, 0 < κ s

variable {G : Finset W.Being}

/-- **A costlier law is waste** (version 4's `Waste`). -/
theorem Costlier.waste (h : Costlier C G l l' κ) : Waste C G l l' := by
  refine ⟨h.out, fun s => ?_, ?_⟩
  · linarith [h.cost s, h.nonneg s]
  · obtain ⟨s, hs⟩ := h.pos
    exact ⟨s, by linarith [h.cost s]⟩

/-- **A costlier law is not justified, given transfers (every chooser).** Where the price and terms of credit can
share out the saving within the group (the core's one transfers premise), the costlier law is rejected. -/
theorem Costlier.not_justified (h : Costlier C G l l' κ) (hT : Transfers C G) (hf : l' ∈ C.feasible) :
    ¬ C.Justified l :=
  h.waste.not_justified hT hf

/-- **Without transfers the utilitarian still rejects a costlier law (utilitarian only):** it is never superior to
the cheaper law, when the group's members have equal chances. -/
theorem Costlier.not_superior {w0 : ℝ} (h : Costlier C G l l' κ) (hch : ∀ b ∈ G, C.chance b = w0) :
    ¬ C.Superior l l' :=
  h.waste.not_superior hch

end Saving

section Burns

variable {W : World} {C : Contract W}

/-- **Premise shape: a law that burns a cost.** Under `lX` the group `G` has, in every state, its total under `lE`
less a cost `L s ≥ 0`, positive in some state; beings outside `G` are no better off under `lX`. -/
structure Burns (C : Contract W) (G : Finset W.Being) (lX lE : C.Law) (L : C.State → ℝ) : Prop where
  out : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b
  total_eq : ∀ s, Contract.total C G lX s = Contract.total C G lE s - L s
  cost_nonneg : ∀ s, 0 ≤ L s
  cost_pos : ∃ s, 0 < L s

variable {G : Finset W.Being} {lX lE : C.Law} {L : C.State → ℝ}

/-- A law that burns a cost wastes against the law that does not (version 4's `Waste`). -/
theorem Burns.waste (h : Burns C G lX lE L) : Waste C G lX lE := by
  refine ⟨h.out, fun s => ?_, ?_⟩
  · rw [h.total_eq s]
    linarith [h.cost_nonneg s]
  · obtain ⟨s, hs⟩ := h.cost_pos
    exact ⟨s, by rw [h.total_eq s]; linarith⟩

/-- **The law that burns a cost is rejected (every chooser, given transfers).** -/
theorem Burns.not_justified (h : Burns C G lX lE L) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX :=
  h.waste.not_justified hT hf

/-- **Without transfers the utilitarian still rejects it (utilitarian only).** With equal chances in `G`, the law that
burns a cost is never superior to the one that does not. -/
theorem Burns.not_superior (h : Burns C G lX lE L) {w0 : ℝ} (hch : ∀ b ∈ G, C.chance b = w0) :
    ¬ C.Superior lX lE :=
  h.waste.not_superior hch

end Burns

section OperatesAs

variable {W : World} {C : Contract W}

/-- **A law operates as another** when every being fares the same under both, in every state. A conflict rule under
which level `k`'s rule prevails on the task `t` operates as the law handing `t` to `k`. -/
def OperatesAs (C : Contract W) (l' l'' : C.Law) : Prop := ∀ s b, C.welfare l' s b = C.welfare l'' s b

/-- A law superior to `l''` is superior to every law that operates as `l''`. -/
theorem superior_of_operatesAs {l l' l'' : C.Law} (h : C.Superior l l'') (ho : OperatesAs C l' l'') :
    C.Superior l l' :=
  superior_of_superior_of_prefers h (prefers_of_le fun s b => (ho s b).le)

end OperatesAs

/-! ## The surplus step in its loss and per-item forms (from `Lex.Intermediaries`) -/

section LossForms

variable {W : World} {C : Contract W}

/-- **The veil keeps the regime that loses less** (every chooser, given transfers; `Transfers.not_justified_of_surplus`; `Lex.Intermediaries`' `higher_loss_not_justified`).
Two laws differ only in a loss borne within the group `G` (the users, speakers and host, or the bidders, or the
network's users): `L` under `l`, `L'` under `l'`. Where `l'` is feasible, loses less, and leaves nobody outside `G`
worse off, `l` is not justified: `l'` with the gain shared out by transfers is better for some and worse for none.
Every veil verdict of `Lex.Intermediaries` has this form. -/
theorem Transfers.not_justified_of_loss [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {l l' : C.Law}
    {x L L' : ℝ} (hT : Transfers C G) (hl' : l' ∈ C.feasible)
    (hl : Surplus C G k0 l (x - L)) (hlS : Surplus C G k0 l' (x - L'))
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hLL : L' < L) : ¬ C.Justified l :=
  Transfers.not_justified_of_surplus hT hl' hl hlS hout (by linarith)

/-- **The same, with welfare per item** (every chooser, given transfers): over `n > 0` items, a law worth `x + n w`
to the group is not justified where a feasible law worth `x + n w'` with `w < w'` leaves nobody outside worse off. -/
theorem Transfers.not_justified_of_per_item [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {l l' : C.Law}
    {x n w w' : ℝ} (hT : Transfers C G) (hl' : l' ∈ C.feasible)
    (hl : Surplus C G k0 l (x + n * w)) (hlS : Surplus C G k0 l' (x + n * w'))
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hn : 0 < n) (hw : w < w') : ¬ C.Justified l :=
  Transfers.not_justified_of_surplus hT hl' hl hlS hout (by nlinarith)

end LossForms

/-! ## Exit (from `Lex.Polities`, for `Lex.Associations`) -/

section Exit

variable {W : World} {C : Contract W}

/-- **Premise (exit caps what a polity imposes).** Under `lN` (no right to leave) each resident `r ∈ R` bears in state
`s` the loss `loss s r` the polity imposes (what a bad government takes, or the cost of a policy far from its needs);
under `lE` (the right to leave, at cost `e`) it bears `min (loss s r) e` (`Polities.take_le_min`, `Polities.take_min`). Every other
being fares alike. Read for associations and their members in `Lex.Associations` (the right to resign). -/
structure ExitCap (C : Contract W) (lN lE : C.Law) (R : Finset W.Being) (e : ℝ)
    (base loss : C.State → W.Being → ℝ) : Prop where
  stay : ∀ s, ∀ r ∈ R, C.welfare lN s r = base s r - loss s r
  leave : ∀ s, ∀ r ∈ R, C.welfare lE s r = base s r - min (loss s r) e
  out : ∀ s b, b ∉ R → C.welfare lE s b = C.welfare lN s b

namespace ExitCap

variable {lN lE : C.Law} {R : Finset W.Being} {e : ℝ} {base loss : C.State → W.Being → ℝ}

/-- No being is worse off with the right to leave. -/
theorem le (h : ExitCap C lN lE R e base loss) : ∀ s b, C.welfare lN s b ≤ C.welfare lE s b := by
  intro s b
  by_cases hb : b ∈ R
  · rw [h.stay s b hb, h.leave s b hb]
    linarith [min_le_left (loss s b) e]
  · rw [h.out s b hb]

/-- **The right to leave is weakly preferred by every chooser.** -/
theorem prefers (h : ExitCap C lN lE R e base loss) : C.Prefers lE lN :=
  prefers_of_le h.le

/-- **The right to leave is superior wherever some loss exceeds the cost of leaving** (every chooser weakly, the
utilitarian strictly; Pareto). -/
theorem superior (h : ExitCap C lN lE R e base loss) (hgap : ∃ s, ∃ r ∈ R, e < loss s r) :
    C.Superior lE lN := by
  refine superior_of_paretoBetter ⟨h.le, ?_⟩
  obtain ⟨s, r, hr, hlt⟩ := hgap
  refine ⟨s, r, ?_⟩
  rw [h.stay s r hr, h.leave s r hr, min_eq_right hlt.le]
  linarith

/-- **Without the right to leave, the law is not justified** where the right is feasible and some loss exceeds the
cost of leaving. -/
theorem not_justified (h : ExitCap C lN lE R e base loss) (hE : lE ∈ C.feasible)
    (hgap : ∃ s, ∃ r ∈ R, e < loss s r) : ¬ C.Justified lN :=
  not_justified_of_superior hE (h.superior hgap)

/-- **Exit as a check on bad governments** (Hirschman; every chooser weakly, the utilitarian strictly; G2). Let the
government be held by the actor `g`. If whenever `g` is bad it imposes on every resident a loss above the cost of
leaving, the right to leave is superior: by G2, `g` is bad in some state. -/
theorem hirschman (h : ExitCap C lN lE R e base loss) {g : W.Being} (hg : W.actor g) (hR : R.Nonempty)
    (hbad : ∀ s, C.bad s g → ∀ r ∈ R, e < loss s r) : C.Superior lE lN := by
  obtain ⟨s, hs⟩ := exists_bad (C := C) hg
  obtain ⟨r, hr⟩ := hR
  exact h.superior ⟨s, r, hr, hbad s hs r hr⟩

/-- **Where leaving costs more than anything a polity imposes, the right changes nothing** (the premise of a low
exit cost is needed): every being fares alike, so the right to leave is not superior. -/
theorem idle (h : ExitCap C lN lE R e base loss) (hlow : ∀ s, ∀ r ∈ R, loss s r ≤ e) :
    ¬ C.Superior lE lN := by
  refine not_superior_of_le fun s b => ?_
  by_cases hb : b ∈ R
  · rw [h.stay s b hb, h.leave s b hb, min_eq_left (hlow s b hb)]
  · rw [h.out s b hb]

end ExitCap

end Exit

/-! ## Comparing errors, and spreading a loss (from `Lex.Remedies` and
`Lex.CulturalProperty`) -/

section Errors

/-- **Loss ratio.** For a concave chooser and losses `0 ≤ a ≤ b`, the loss of value from `a`, scaled by `b`, is at
most the loss of value from `b`, scaled by `a`: `b (φ 0 - φ (-a)) ≤ a (φ 0 - φ (-b))`. Larger losses weigh at least in
proportion. -/
theorem loss_ratio {φ : ℝ → ℝ} (hφ : Chooser φ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b * (φ 0 - φ (-a)) ≤ a * (φ 0 - φ (-b)) := by
  have h := Contract.chord hφ.2 (u := -b) (t := -a) (v := 0) (by linarith) (by linarith)
  have e1 : (0 - -a) = a := by ring
  have e2 : (-a - -b) = b - a := by ring
  have e3 : (0 - -b) = b := by ring
  rw [e1, e2, e3] at h
  nlinarith [h]

/-- **Comparing two errors, every chooser.** If an error of chance `q` and harm `a` has an expected size `q a` no larger
than that of an error of chance `r` and harm `b`, and its harm is no larger (`a ≤ b`), every chooser weighs it no more:
`q (φ 0 - φ (-a)) ≤ r (φ 0 - φ (-b))`. -/
theorem err_le {φ : ℝ → ℝ} (hφ : Chooser φ) {q r a b : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hab : a ≤ b) (hm : q * a ≤ r * b) : q * (φ 0 - φ (-a)) ≤ r * (φ 0 - φ (-b)) := by
  have hB : 0 ≤ φ 0 - φ (-b) := sub_nonneg.2 (hφ.1 (by linarith))
  have hA : 0 ≤ φ 0 - φ (-a) := sub_nonneg.2 (hφ.1 (by linarith))
  rcases (ha.trans hab).eq_or_lt with hb | hb
  · have ha0 : a = 0 := le_antisymm (hb ▸ hab) ha
    subst ha0
    simp only [neg_zero, sub_self, mul_zero]
    exact mul_nonneg hr hB
  · have lr := loss_ratio hφ ha hab
    have h1 : q * (b * (φ 0 - φ (-a))) ≤ q * (a * (φ 0 - φ (-b))) := mul_le_mul_of_nonneg_left lr hq
    have h2 : (q * a) * (φ 0 - φ (-b)) ≤ (r * b) * (φ 0 - φ (-b)) := mul_le_mul_of_nonneg_right hm hB
    have h3 : b * (q * (φ 0 - φ (-a))) ≤ b * (r * (φ 0 - φ (-b))) := by nlinarith [h1, h2]
    exact le_of_mul_le_mul_left h3 hb

/-- **Spreading a loss over `n` beings is preferred by every chooser** (for `Lex.CulturalProperty`,
generalizing its `spread_four`). A loss `n d` borne by one of `n` beings, the other `n − 1` untouched, is weakly worse
for every chooser than a loss `d` borne by each: `φ (g − n d) + (n − 1) φ g ≤ n φ (g − d)` (concavity). -/
theorem spread_n {φ : ℝ → ℝ} (hφ : Chooser φ) {n : ℝ} (hn : 1 ≤ n) (g d : ℝ) :
    φ (g - n * d) + (n - 1) * φ g ≤ n * φ (g - d) := by
  have hn0 : 0 < n := by linarith
  have hp0 : 0 ≤ 1 / n := (one_div_pos.2 hn0).le
  have hp1 : 1 / n ≤ 1 := (div_le_one hn0).2 hn
  have h := jensen2 hφ (a := g - n * d) (b := g) hp0 hp1
  have e : 1 / n * (g - n * d) + (1 - 1 / n) * g = g - d := by field_simp; ring
  rw [e] at h
  have h2 := mul_le_mul_of_nonneg_left h hn0.le
  have e2 : n * (1 / n * φ (g - n * d) + (1 - 1 / n) * φ g) = φ (g - n * d) + (n - 1) * φ g := by
    field_simp
  linarith

end Errors

end Contract

end Lex
