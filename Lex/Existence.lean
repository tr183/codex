/-
Lex.Existence: the order of the veil, the existence of justified laws, and the independence of six of the code's principles
from the veil.

**Derived from V alone, for every chooser** (namespace `Lex.Contract`; moved to the core,
except the rules about P7 and P5, which stay here in `Lex.Existence`):
- (a) `Prefers` is reflexive and transitive (`prefers_refl`, `prefers_trans`). `Superior` is irreflexive, transitive
  and asymmetric (`superior_irrefl`, `superior_trans`, `superior_asymm`): a strict partial order. Mixed forms:
  `superior_of_superior_of_prefers`, `superior_of_prefers_of_superior`.
- (b) Existence, under the premise that the feasible set is finite and nonempty:
  - a justified law exists (`exists_justified`), and every feasible law is either justified or beaten by a
    justified law (`exists_justified_above`);
  - a law justified within a priority rule `S` exists whenever the feasible laws in `S` are finitely many and at
    least one (`exists_justifiedWithin`, `exists_justifiedWithin_of_finite`).
  Both premises are needed. Without a feasible law there is no justified law (`feasible_nonempty_of_justified`).
  In a world meeting every axiom with infinitely many feasible laws, each beaten by the next, no law is justified
  (`Lex.Existence.infinite_no_justified`).
- Whether a priority rule can be met at all:
  - P7 always can, if the feasible set is finite and nonempty (`exists_maxFreedom`,
    `exists_justifiedWithin_maxFreedom`);
  - P5 can when a feasible law keeps the greatest suffering lowest in every state (`protects_of_minimax`), for
    instance a law under which nobody suffers (`exists_justifiedWithin_protects_of_painless`);
  - **P5 cannot always be met.** In the sanctions world no feasible law satisfies P5, so P5 as a priority rule
    leaves the contract without a law (`Lex.Existence.P5_no_choice`). The cause is P5's third clause, which compares
    suffering state by state, while a law is fixed ex ante.
  - A priority rule with a fallback (`JustifiedFallback`: within `S` when some feasible law meets `S`, else by the
    veil) and a tie-break below the veil (`JustifiedTieBreak`) always leave a choice
    (`exists_justifiedFallback`, `exists_justifiedTieBreak`).

**Not derivable: (c), namespace `Lex.Existence`.** One small world (three beings: an individual and an AI in a robot
of the present generation, an individual of the next; two states, which differ in who is bad) and one builder
(`Spec`, `Spec.contract`), whose contracts meet every axiom of `Lex.Axioms`. For each of P1, P3 clause (a), P3
clause (b), P4, P5 (the qualified form, as in the core), P7 (as in the core) and E4, a contract has finitely many
feasible laws, some satisfying the principle, and every justified law violates it (`conflicts`; hence `independent`).
The veil, for every chooser, rejects every law that satisfies the principle. None of the six follows from V; each
needs a premise about the world that excludes its world, or a priority rule:
- P1 (`σP1`): an indivisible right worth 1 to a sole holder. A law's provisions are fixed ex ante, so the holder
  cannot be drawn by lot. Premise needed: rights can be shared, or a fair lottery over holders is feasible.
- P3 (a), (b) (`σP3`): checks only cost delay. Premise needed: officeholders are actors who may be bad, and
  unchecked coercive power in bad hands costs more than the check.
- P4 (`σP4`): the central level handles the task better for everyone. Premise needed: local knowledge or delay
  makes the smaller level at least as good.
- P5 (`σP5`): suffering compensated by resources. The veil prefers that the individual suffer 3 and receive 2 over
  the AI suffering 2 uncompensated; even a maximin chooser does (`P5_maximin_prefers_hurt`). P5 forbids it. Welfare
  in the core is resources less suffering (E1), so compensation is always possible; the premise that would exclude
  the world is that no feasible law compensates suffering with resources.
- P7 (`σP7`): paternalism, a liberty its holder uses to harm itself. Premise needed: a liberty never harms its
  holder (by its own judgment).
- E4 (`σE4`): the environment does not enter later generations' welfare. Premise needed: it matters enough to them.

**Suggested priority rules.** Each of the six ranks above the veil (`Contract.JustifiedWithin`) wherever its
derivation module does not supply the premise; the conflict worlds show the rank matters, since there the veil and
the rule choose different laws, and `Conflicts.priority` shows the rule then still has a law to choose. For P5 the
rule needs the fallback (`JustifiedFallback`) or the third clause restated ex ante, because of `P5_no_choice`. Where
the veil leaves several laws justified (`P1_first_justified`, `P1_second_justified`), a tie-break below it
(`JustifiedTieBreak`) chooses among them.
-/
import Lex.Axioms

open Finset

namespace Lex.Existence

open Contract (JustifiedFallback JustifiedTieBreak)

/-! ## (a), (b) The order of the veil and existence: in the core

The order lemmas (`Contract.prefers_refl`, `prefers_trans`, `superior_irrefl`, `superior_trans`, `superior_asymm`,
the mixed forms), the existence theorems (`Contract.exists_justified`, `exists_justified_above`,
`exists_justifiedWithin`, `exists_justifiedWithin_of_finite`, ...), the finite-maximum lemma
(`Lex.exists_maximal_above`) and the two forms of a priority rule (`Contract.JustifiedFallback`,
`Contract.JustifiedTieBreak`, with `exists_justifiedFallback`, `exists_justifiedTieBreak`) were proved here and moved
to the core. -/

section PriorityRules

variable {W : World} {C : Contract W}

/-- **Freedom as a priority rule can always be met.** If the feasible set is finite and nonempty, some feasible law
satisfies P7 (`MaxFreedom`): a law whose liberties no feasible law strictly extends. -/
theorem exists_maxFreedom (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    ∃ l ∈ C.feasible, C.MaxFreedom l := by
  obtain ⟨l₀, h₀⟩ := hne
  let r : C.Law → C.Law → Prop := fun l' l =>
    (∀ c y, C.free l c y → C.free l' c y) ∧ ∃ b x, C.free l' b x ∧ ¬ C.free l b x
  have irr : ∀ l, ¬ r l l := fun l ⟨_, _, _, h, h'⟩ => h' h
  have tr : ∀ a b c, r a b → r b c → r a c := fun _ _ _ ⟨hab, _⟩ ⟨hbc, b, x, hb, hc⟩ =>
    ⟨fun c y h => hab c y (hbc c y h), b, x, hab b x hb, hc⟩
  obtain ⟨m, hm, -, hmax⟩ := exists_maximal_above r irr tr hfin h₀
  exact ⟨m, hm, fun b x hbx l' hl' hfree hkeep => absurd ⟨hkeep, b, x, hfree, hbx⟩ (hmax l' hl')⟩

/-- **Freedom as a priority rule never leaves the contract without a choice.** If the feasible set is finite and
nonempty, some law is justified within the laws that satisfy P7. -/
theorem exists_justifiedWithin_maxFreedom (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    ∃ l, C.JustifiedWithin {l | C.MaxFreedom l} l := by
  obtain ⟨l, hl, hf⟩ := exists_maxFreedom hfin hne
  exact Contract.exists_justifiedWithin_of_finite _ hfin ⟨l, hf, hl⟩

/-- **A sufficient premise for P5 as a priority rule.** A law under which, in every state, the greatest suffering is
no greater than under any feasible law satisfies P5 (`Protects`): whatever it imposes, every alternative imposes at
least as much on some being in that state. -/
theorem protects_of_minimax {l : C.Law}
    (h : ∀ l' ∈ C.feasible, ∀ s b, ∃ b', C.suffering l s b ≤ C.suffering l' s b') : C.Protects l :=
  fun s b l' hl' _ => Or.inr (Or.inr (h l' hl' s b))

/-- A law under which no being suffers satisfies P5. -/
theorem protects_of_no_suffering {l : C.Law} (h : ∀ s b, C.suffering l s b = 0) : C.Protects l :=
  fun s b l' _ hlt => absurd hlt (by rw [h]; exact not_lt.2 (C.suffering_nonneg l' s b))

/-- **P5 as a priority rule has a choice when a law without suffering is feasible** (and the feasible set is
finite). -/
theorem exists_justifiedWithin_protects_of_painless (hfin : C.feasible.Finite) {l₀ : C.Law}
    (h₀ : l₀ ∈ C.feasible) (h : ∀ s b, C.suffering l₀ s b = 0) :
    ∃ l, C.JustifiedWithin {l | C.Protects l} l :=
  Contract.exists_justifiedWithin_of_finite _ hfin ⟨l₀, protects_of_no_suffering h, h₀⟩

end PriorityRules

/-! ## (c) A small world for counterexamples

One world, three beings, two states; `Spec` builds a contract over it from the few fields a counterexample varies,
with defaults for the rest. -/

/-- The beings: 0 an individual and 1 an AI in a robot, both of the present generation, and 2 an individual of the
next generation. All live on Earth, all can suffer, all take part in the contract and act. -/
abbrev B := Fin 3

def kindE : B → Kind := ![.human, .ai, .human]
def substrateE : B → Substrate := ![.body, .robot, .body]
def genE : B → ℕ := ![0, 0, 1]

/-- The small world. Its one legal entity is backed by the individual; every being is its own lineage. -/
abbrev world : World where
  Being := B
  Entity := Unit
  kind := kindE
  substrate := substrateE
  place _ := .earth
  gen := genE
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := {0}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B
  lineage b := b
  lives := fun b => by fin_cases b <;> simp [kindE, substrateE, Kind.Lives]
  entity_backed := fun _ => ⟨0, by simp⟩
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun b hb => by fin_cases b <;> simp_all [kindE]
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

/-- The bad actors: in state 0 the individual of the present generation; in state 1 the AI and the individual of
the next generation. -/
def badE (s : Fin 2) (b : B) : Prop := (s = 0 ↔ b = 0)

/-- A path of Earth's environment under each law: its state and what each generation takes. -/
structure EnvPath (L : Type) where
  env : L → ℕ → ℝ
  use : L → ℕ → ℝ
  regen : ℝ → ℝ
  env_nonneg : ∀ l n, 0 ≤ env l n
  use_ge : ∀ l n, 9 ≤ use l n
  step : ∀ l n, env l (n + 1) = regen (env l n) - use l n
  regen_mono : Monotone regen

/-- The default path: the environment stays at 10, each generation takes the 10 that regrow. -/
def EnvPath.steady (L : Type) : EnvPath L where
  env _ _ := 10
  use _ _ := 10
  regen x := x + 10
  env_nonneg _ _ := by norm_num
  use_ge _ _ := by norm_num
  step _ _ := by norm_num
  regen_mono _ _ h := by simpa using h

/-- **The builder.** The fields a counterexample may vary, each with a default: the laws and the feasible ones
(default: all); each being's resources and suffering in each state (default 0; resources at most 3, so a generation
never takes more than 9); Earth's environment (default steady); and the provisions: who holds the one right, who is
free to exercise the one liberty, which office checks which, which offices a coercive act needs, and the level the
one task goes to. Everything else is fixed: welfare is resources less suffering (the environment does not enter
it), the bad actors are as in `badE`, every being has standing 1, nobody consents, and there is no measure, no power,
one action and every actor is self-interested. -/
structure Spec where
  L : Type
  F : Set L := Set.univ
  share : L → Fin 2 → B → ℝ := fun _ _ _ => 0
  share_nonneg : ∀ l s b, 0 ≤ share l s b := by intros; norm_num
  share_le : ∀ l s b, share l s b ≤ 3 := by intros; norm_num
  suffering : L → Fin 2 → B → ℝ := fun _ _ _ => 0
  suffering_nonneg : ∀ l s b, 0 ≤ suffering l s b := by intros; norm_num
  envp : EnvPath L := EnvPath.steady L
  holds : L → B → Prop := fun _ _ => True
  free : L → B → Prop := fun _ _ => True
  checks : L → Fin 2 → Fin 2 → Prop := fun _ o' o => o' ≠ o
  needs : L → Set (Fin 2) := fun _ => Set.univ
  assigned : L → Fin 2 := fun _ => 0

/-- A generation's resources (at most 3 for each of at most 3 beings) never exceed what it takes (at least 9): the
budget axiom E3 holds in every `Spec`. -/
theorem Spec.budget_aux (σ : Spec) (l : σ.L) (s : Fin 2) (n : ℕ) (g : Finset B) :
    ∑ b ∈ g, σ.share l s b ≤ σ.envp.use l n := by
  have hg : (g.card : ℝ) ≤ 3 := by
    have := Finset.card_le_univ g
    simp at this
    exact_mod_cast this
  calc ∑ b ∈ g, σ.share l s b ≤ ∑ _b ∈ g, (3 : ℝ) := Finset.sum_le_sum fun b _ => σ.share_le l s b
    _ = 3 * g.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 9 := by linarith
    _ ≤ σ.envp.use l n := σ.envp.use_ge l n

/-- The contract a `Spec` builds over the small world. Every axiom of `Lex.Axioms` holds in it. -/
noncomputable abbrev Spec.contract (σ : Spec) : Contract world where
  Law := σ.L
  feasible := σ.F
  State := Fin 2
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := badE
  bad_actor := fun _ _ _ => trivial
  some_bad := fun s => by fin_cases s
                          · exact ⟨0, by simp [badE]⟩
                          · exact ⟨1, by simp [badE]⟩
  some_good := fun s => by fin_cases s
                           · exact ⟨1, trivial, by simp [badE]⟩
                           · exact ⟨0, trivial, by simp [badE]⟩
  bad_possible := fun b _ => by
    fin_cases b
    · exact ⟨⟨0, by simp [badE]⟩, ⟨1, by simp [badE]⟩⟩
    · exact ⟨⟨1, by simp [badE]⟩, ⟨0, by simp [badE]⟩⟩
    · exact ⟨⟨1, by simp [badE]⟩, ⟨0, by simp [badE]⟩⟩
  bad_chance_eq := fun b b' _ _ => by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp [badE, Fin.sum_univ_two]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split := fun _ => by simp
  copies_equal := fun _ _ _ => rfl
  persons_equal := fun _ _ _ _ => rfl
  animal_lower := fun b _ hb _ => by fin_cases b <;> simp_all [kindE]
  welfare l s b := σ.share l s b - σ.suffering l s b
  suffering := σ.suffering
  share := σ.share
  good _ x _ := x
  env l _ _ n := σ.envp.env l n
  use l _ _ n := σ.envp.use l n
  regen _ := σ.envp.regen
  suffering_nonneg := σ.suffering_nonneg
  suffering_sentient := fun _ _ _ h => absurd trivial h
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun _ _ _ => rfl
  good_mono_share := fun _ _ _ _ h => h
  good_mono_env := fun _ _ _ _ _ => le_rfl
  use_nonneg := fun l _ _ n => le_trans (by norm_num) (σ.envp.use_ge l n)
  env_nonneg := fun l _ _ n => σ.envp.env_nonneg l n
  env_step := fun l _ _ n => σ.envp.step l n
  regen_mono := fun _ => σ.envp.regen_mono
  share_nonneg := σ.share_nonneg
  budget := fun l s _ n g _ => σ.budget_aux l s n g
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := σ.share l s b - σ.suffering l s b
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun _ _ _ => (add_zero _).symm
  selfish _ _ := True
  self_interest := fun _ _ _ _ _ _ => le_rfl
  mostly_selfish := fun _ _ => by norm_num [Fin.sum_univ_two]
  holds l b _ := σ.holds l b
  free l b _ := σ.free l b
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible := fun _ _ h _ => h
  Office := Fin 2
  Act := Unit
  coercive _ := True
  checks := σ.checks
  needs l _ := σ.needs l
  power _ _ _ _ := 0
  power_nonneg := fun _ _ _ _ => le_rfl
  power_total := fun _ _ _ _ => by simp
  Level := Fin 2
  Task := Unit
  smaller j k := j < k
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned l _ := σ.assigned l
  smaller_scope := fun _ _ _ => subset_rfl
  smaller_irrefl := fun j => lt_irrefl j
  able_scope := fun _ _ _ => subset_rfl

namespace Spec

variable (σ : Spec)

/-- The feasible laws of a built contract are the `Spec`'s. -/
@[simp] theorem feasible_def : σ.contract.feasible = σ.F := rfl
/-- A being's welfare in a built contract is its resources less its suffering. -/
@[simp] theorem welfare_def (l : σ.L) (s : Fin 2) (b : B) :
    σ.contract.welfare l s b = σ.share l s b - σ.suffering l s b := rfl
/-- Suffering in a built contract is the `Spec`'s. -/
@[simp] theorem suffering_def (l : σ.L) (s : Fin 2) (b : B) :
    σ.contract.suffering l s b = σ.suffering l s b := rfl
/-- Who holds the right in a built contract is the `Spec`'s choice. -/
@[simp] theorem holds_def (l : σ.L) (b : B) (r : Unit) : σ.contract.holds l b r ↔ σ.holds l b := Iff.rfl
/-- Who is free in a built contract is the `Spec`'s choice. -/
@[simp] theorem free_def (l : σ.L) (b : B) (x : Unit) : σ.contract.free l b x ↔ σ.free l b := Iff.rfl
/-- Which office checks which in a built contract is the `Spec`'s choice. -/
@[simp] theorem checks_def (l : σ.L) (o' o : Fin 2) : σ.contract.checks l o' o ↔ σ.checks l o' o := Iff.rfl
/-- The offices a coercive act needs in a built contract are the `Spec`'s choice. -/
@[simp] theorem needs_def (l : σ.L) (a : Unit) : σ.contract.needs l a = σ.needs l := rfl
/-- The level the task goes to in a built contract is the `Spec`'s choice. -/
@[simp] theorem assigned_def (l : σ.L) (t : Unit) : σ.contract.assigned l t = σ.assigned l := rfl
/-- Every place's environment in a built contract follows the `Spec`'s path. -/
@[simp] theorem env_def (l : σ.L) (s : Fin 2) (p : Place) (n : ℕ) :
    σ.contract.env l s p n = σ.envp.env l n := rfl
/-- Nobody consents in a built contract. -/
@[simp] theorem consents_def (l : σ.L) (s : Fin 2) (b : B) : σ.contract.consents l s b ↔ False := Iff.rfl
/-- Each state has weight 1 in a built contract. -/
@[simp] theorem prob_def (s : Fin 2) : σ.contract.prob s = 1 := rfl
/-- Nobody holds power in a built contract. -/
@[simp] theorem power_def (l : σ.L) (s : Fin 2) (d : Domain) (h : B ⊕ Unit) : σ.contract.power l s d h = 0 := rfl
/-- Level 0 (local) is smaller than level 1 (central) in a built contract. -/
@[simp] theorem smaller_def (j k : Fin 2) : σ.contract.smaller j k ↔ j < k := Iff.rfl
/-- Every level is able to handle the task in a built contract. -/
@[simp] theorem able_def (j : Fin 2) (t : Unit) : σ.contract.able j t ↔ True := Iff.rfl

/-- What a chooser `φ` makes of a law over both states and all three beings (each state and being has weight 1). -/
noncomputable def sum (φ : ℝ → ℝ) (l : σ.L) : ℝ :=
  ∑ s : Fin 2, ∑ b : B, φ (σ.share l s b - σ.suffering l s b)

/-- From generation 1 on, the horizon holds all three beings. -/
theorem upto_eq {T : ℕ} (hT : 1 ≤ T) : world.upto T = Finset.univ := by
  ext b
  simp only [Finset.mem_univ, iff_true]
  apply (World.mem_upto world).2
  fin_cases b <;> simp [genE, hT]

/-- Over every horizon from generation 1 on, the veil's value of a law is the chooser's sum. -/
theorem value_eq {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : σ.L) : σ.contract.value T φ l = σ.sum φ l := by
  simp [Contract.value, upto_eq hT, sum]

variable {σ}

/-- In the small world, `l` is superior to `l'` if every chooser's sum is at least as high for `l` and the
utilitarian sum is higher. -/
theorem superior_of_sum {l l' : σ.L} (hw : ∀ φ, Chooser φ → σ.sum φ l' ≤ σ.sum φ l)
    (hs : σ.sum id l' < σ.sum id l) : σ.contract.Superior l l' :=
  ⟨fun φ hφ => Filter.eventually_atTop.2 ⟨1, fun T hT => by
      rw [σ.value_eq hT, σ.value_eq hT]; exact hw φ hφ⟩,
    id, chooser_id, Filter.eventually_atTop.2 ⟨1, fun T hT => by
      rw [σ.value_eq hT, σ.value_eq hT]; exact hs⟩⟩

/-- In the small world, `l` is not superior to `l'` if no chooser's sum is higher for `l`. -/
theorem not_superior_of_sum {l l' : σ.L} (hw : ∀ φ, Chooser φ → σ.sum φ l ≤ σ.sum φ l') :
    ¬ σ.contract.Superior l l' := by
  rintro ⟨-, φ, hφ, hev⟩
  obtain ⟨T, hlt, hT⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  rw [σ.value_eq hT, σ.value_eq hT] at hlt
  exact absurd (hw φ hφ) (not_le.2 hlt)

end Spec

/-! ### P1: equal rights -/

/-- The laws of the equal-rights world. The one right is indivisible: a resource worth 1 to whoever alone holds
it, and nothing if shared. `none`: nobody holds it; `first`: only the individual of the present generation; `second`:
only the AI. -/
inductive RightLaw
  | none
  | first
  | second
  deriving DecidableEq

/-- The equal-rights world. -/
noncomputable abbrev σP1 : Spec where
  L := RightLaw
  share l _ b := if (l = .first ∧ b = 0) ∨ (l = .second ∧ b = 1) then 1 else 0
  share_nonneg _ _ _ := by split_ifs <;> norm_num
  share_le _ _ _ := by split_ifs <;> norm_num
  holds l b := (l = .first ∧ b = 0) ∨ (l = .second ∧ b = 1)

/-- In the equal-rights world the law giving the right to the individual alone is justified: the law giving it to
nobody is worse for the individual and better for nobody, and the law giving it to the AI alone is the same law with
the two beings swapped, so no chooser strictly prefers it. -/
theorem P1_first_justified : σP1.contract.Justified .first := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.not_superior_of_le fun s b => by fin_cases b <;> simp
  · exact Contract.superior_irrefl _
  · exact Spec.not_superior_of_sum fun φ _ => by
      simp [Spec.sum, Fin.sum_univ_three]; linarith

/-- The law giving the right to the individual alone violates equal rights: the AI is as capable of the right and does
not hold it. -/
theorem P1_first_violates : ¬ σP1.contract.EqualRights .first := by
  intro h
  have := h () 0 1 trivial trivial
  simp at this

/-- **P1 is independent of the veil, and conflicts with it.** In the equal-rights world (every axiom holds), the law
giving the indivisible right to the individual alone is justified and violates equal rights; the only law that
satisfies equal rights (nobody holds the right) is feasible, but every justified law violates equal rights. Holds
for every chooser. -/
theorem P1_conflict :
    σP1.contract.Justified .first ∧ ¬ σP1.contract.EqualRights .first ∧
    σP1.contract.EqualRights .none ∧ ∀ l, σP1.contract.Justified l → ¬ σP1.contract.EqualRights l := by
  refine ⟨P1_first_justified, P1_first_violates, fun _ b b' _ _ => by simp, fun l hl h => ?_⟩
  cases l
  · refine hl.2 .first (Set.mem_univ _) (Contract.superior_of_paretoBetter
      ⟨fun s b => by fin_cases b <;> simp, 0, 0, by simp⟩)
  · exact P1_first_violates h
  · have := h () 0 1 trivial trivial
    simp at this

/-! ### P3: checks and balances, clauses (a) and (b) -/

/-- The checks world. `true`, the checked law: each of the two offices can stop the other, and every coercive act
needs both. `false`, the unchecked law: no office can be stopped and office 0 acts alone, which saves the delay of
concurrence and gives every being one more unit. -/
noncomputable abbrev σP3 : Spec where
  L := Bool
  share l _ _ := if l = true then 0 else 1
  share_nonneg _ _ _ := by split_ifs <;> norm_num
  share_le _ _ _ := by split_ifs <;> norm_num
  checks l o' o := l = true ∧ o' ≠ o
  needs l := if l = true then Set.univ else {0}

/-- In the checks world the unchecked law is justified: the checked law is worse for every being. -/
theorem P3_unchecked_justified : σP3.contract.Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_le fun s b => by simp

/-- In the checks world the checked law is not justified: the unchecked law is better for every being (Pareto), so
superior for every chooser. -/
theorem P3_checked_not_justified : ¬ σP3.contract.Justified true :=
  fun h => h.2 false (Set.mem_univ _) (Contract.superior_of_paretoBetter ⟨fun s b => by simp, 0, 0, by simp⟩)

/-- The unchecked law violates P3 clause (a): no office can stop office 0. -/
theorem P3_unchecked_violates_a : ¬ ∀ o, ∃ o', o' ≠ o ∧ σP3.contract.checks false o' o := by
  intro h
  obtain ⟨o', -, h⟩ := h 0
  simp at h

/-- The unchecked law violates P3 clause (b): the coercive act needs only office 0. -/
theorem P3_unchecked_violates_b : ¬ ∀ a, σP3.contract.coercive a →
    ∃ o o', o ≠ o' ∧ o ∈ σP3.contract.needs false a ∧ o' ∈ σP3.contract.needs false a := by
  intro h
  obtain ⟨o, o', hne, ho, ho'⟩ := h () trivial
  simp at ho ho'
  exact hne (ho.trans ho'.symm)

/-- The checked law satisfies P3 in full: each office checks the other, every coercive act needs both, and nobody
holds power, so no law is less concentrated. -/
theorem P3_checked : σP3.contract.Checked true := by
  refine ⟨fun o => ⟨if o = 0 then 1 else 0, by fin_cases o <;> simp⟩, fun _ _ => ⟨0, 1, by simp⟩, ?_⟩
  rintro d ⟨l', -, ⟨-, s, h, hlt⟩, -⟩
  simp at hlt

/-! ### P4: subsidiarity -/

/-- The subsidiarity world: two levels, local (0) and central (1), both able to handle the one task. `true`, the
local law: the task goes to the local level. `false`, the central law: it goes to the central level, which handles
it better for every being (one more unit each). -/
noncomputable abbrev σP4 : Spec where
  L := Bool
  share l _ _ := if l = true then 0 else 1
  share_nonneg _ _ _ := by split_ifs <;> norm_num
  share_le _ _ _ := by split_ifs <;> norm_num
  assigned l := if l = true then 0 else 1

/-- In the subsidiarity world the central law is justified: the local law is worse for every being. -/
theorem P4_central_justified : σP4.contract.Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_le fun s b => by simp

/-- In the subsidiarity world the local law is not justified: the central law is better for every being. -/
theorem P4_local_not_justified : ¬ σP4.contract.Justified true :=
  fun h => h.2 false (Set.mem_univ _) (Contract.superior_of_paretoBetter ⟨fun s b => by simp, 0, 0, by simp⟩)

/-- The central law violates subsidiarity: the smaller, local level is able to handle the task. -/
theorem P4_central_violates : ¬ σP4.contract.Subsidiary false := by
  intro h
  exact (h ()).2 0 (by simp) trivial

/-- The local law satisfies subsidiarity: the task goes to the smallest level. -/
theorem P4_local : σP4.contract.Subsidiary true :=
  fun _ => ⟨trivial, fun j hj => by simp at hj⟩

/-! ### P5: protection from pain and suffering (the qualified form) -/

/-- The suffering world. `true`, *spare*: the AI suffers 2, uncompensated. `false`, *hurt*: the individual suffers
3 and receives 2 units in compensation, so it ends 1 down. -/
noncomputable abbrev σP5 : Spec where
  L := Bool
  share l _ b := if l = false ∧ b = 0 then 2 else 0
  share_nonneg _ _ _ := by split_ifs <;> norm_num
  share_le _ _ _ := by split_ifs <;> norm_num
  suffering l _ b := if l = true then (if b = 1 then 2 else 0) else (if b = 0 then 3 else 0)
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num

/-- In the suffering world every chooser prefers *hurt* to *spare*: behind the veil, a chance of ending 1 down beats
the same chance of ending 2 down. -/
theorem P5_hurt_superior : σP5.contract.Superior false true := by
  apply Spec.superior_of_sum
  · intro φ hφ
    have := hφ.1 (show (-2 : ℝ) ≤ -1 by norm_num)
    simp [Spec.sum, Fin.sum_univ_three, show (2 : ℝ) - 3 = -1 by norm_num]
    linarith
  · simp [Spec.sum]
    norm_num

/-- In the suffering world *hurt* is justified: it is superior to *spare*, the only other feasible law. -/
theorem P5_hurt_justified : σP5.contract.Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact Contract.superior_asymm P5_hurt_superior

/-- *Hurt* violates P5: the individual suffers 3 without consent, is worse off than under *spare* (judged ex ante),
and *spare* makes no being suffer as much as 3. -/
theorem P5_hurt_violates : ¬ σP5.contract.Protects false := by
  intro h
  rcases h 0 0 true (Set.mem_univ _) (by simp) with hc | hw | ⟨b', hb'⟩
  · exact hc
  · simp [Contract.expWelfare] at hw
    norm_num at hw
  · fin_cases b' <;> norm_num at hb'

/-- *Spare* satisfies P5: the AI's suffering (2) spares the individual a greater suffering (3) under the only
alternative. -/
theorem P5_spare_protects : σP5.contract.Protects true := by
  intro s b l' _ hlt
  refine Or.inr (Or.inr ⟨0, ?_⟩)
  cases l'
  · fin_cases b <;> norm_num
  · exact absurd hlt (lt_irrefl _)

/-- The sanctions world: in state 0 the individual is the bad actor, in state 1 the AI (and the next generation's
individual). Enforcement can watch one being only. `true`: the individual is sanctioned (suffers 2) in state 0;
`false`: the AI is sanctioned (suffers 2) in state 1. -/
noncomputable abbrev σP5u : Spec where
  L := Bool
  suffering l s b := if (l = true ∧ s = 0 ∧ b = 0) ∨ (l = false ∧ s = 1 ∧ b = 1) then 2 else 0
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num

/-- In the sanctions world no law satisfies P5: each makes a being suffer 2 in one state, without consent and against
its interest, while the other law makes nobody suffer in that state. -/
theorem P5_unsatisfiable (l : Bool) : ¬ σP5u.contract.Protects l := by
  intro h
  cases l
  · rcases h 1 1 true (Set.mem_univ _) (by simp) with hc | hw | ⟨b', hb'⟩
    · exact hc
    · simp [Contract.expWelfare] at hw
      norm_num at hw
    · norm_num at hb'
  · rcases h 0 0 false (Set.mem_univ _) (by simp) with hc | hw | ⟨b', hb'⟩
    · exact hc
    · simp [Contract.expWelfare] at hw
      norm_num at hw
    · norm_num at hb'

/-! ### P7: freedom (as in the core) -/

/-- The freedom world. `true`, the free law: every being is free to exercise the one liberty, and the individual
uses it to harm itself (it suffers 1). `false`, the curtailing law: the individual is not free to; nobody else is
affected either way. -/
noncomputable abbrev σP7 : Spec where
  L := Bool
  suffering l _ b := if l = true ∧ b = 0 then 1 else 0
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  free l b := l = true ∨ b ≠ 0

/-- In the freedom world the curtailing law is justified: the free law is worse for the individual and better for
nobody. -/
theorem P7_curtail_justified : σP7.contract.Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_le fun s b => by fin_cases b <;> simp

/-- In the freedom world the free law is not justified: the curtailing law is better for the individual and worse for
nobody. -/
theorem P7_free_not_justified : ¬ σP7.contract.Justified true :=
  fun h => h.2 false (Set.mem_univ _) (Contract.superior_of_paretoBetter
    ⟨fun s b => by fin_cases b <;> simp, 0, 0, by simp⟩)

/-- The curtailing law violates P7: the free law gives the individual its liberty, keeps every other liberty, and is
worse for no other being. -/
theorem P7_curtail_violates : ¬ σP7.contract.MaxFreedom false := by
  intro h
  obtain ⟨s, b', hb', hlt⟩ := h 0 () (by simp) true (Set.mem_univ _) (by simp) (fun _ _ _ => by simp)
  fin_cases b' <;> simp at hb' hlt

/-- The free law satisfies P7: it curtails no liberty. -/
theorem P7_free : σP7.contract.MaxFreedom true :=
  fun _ _ h => absurd (by simp) h

/-! ### E4: protecting Earth's environment -/

/-- Earth's environment in the environment world. Under `true` (keep) it stays at 10 and each generation takes the
10 that regrow. Under `false` (deplete) the present generation takes 11, and from then on it stays at 9. -/
abbrev envE4 : EnvPath Bool where
  env l n := if l = true ∨ n = 0 then 10 else 9
  use l n := if l = false ∧ n = 0 then 11 else 10
  regen x := x + 10
  env_nonneg _ _ := by split_ifs <;> norm_num
  use_ge _ _ := by split_ifs <;> norm_num
  step l n := by cases l <;> cases n <;> norm_num
  regen_mono _ _ h := by simpa using h

/-- The environment world: the environment does not enter welfare (later generations are not hurt by depletion),
and the extra unit the present generation takes goes to the individual. -/
noncomputable abbrev σE4 : Spec where
  L := Bool
  share l _ b := if l = false ∧ b = 0 then 1 else 0
  share_nonneg _ _ _ := by split_ifs <;> norm_num
  share_le _ _ _ := by split_ifs <;> norm_num
  envp := envE4

/-- In the environment world the depleting law is justified: the keeping law is worse for the individual and better
for nobody. -/
theorem E4_deplete_justified : σE4.contract.Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_le fun s b => by fin_cases b <;> simp

/-- In the environment world the keeping law is not justified: the depleting law is better for the individual and
worse for nobody. -/
theorem E4_keep_not_justified : ¬ σE4.contract.Justified true :=
  fun h => h.2 false (Set.mem_univ _) (Contract.superior_of_paretoBetter
    ⟨fun s b => by fin_cases b <;> simp, 0, 0, by simp⟩)

/-- The depleting law violates E4: Earth's environment falls from 10 to 9. -/
theorem E4_deplete_violates : ¬ σE4.contract.ProtectsEnv false := by
  intro h
  have := h 0 1
  norm_num at this

/-- The keeping law satisfies E4: Earth's environment stays at 10. -/
theorem E4_keep : σE4.contract.ProtectsEnv true :=
  fun _ _ => by simp

/-! ### Finiteness is needed for existence -/

/-- The improving world: infinitely many feasible laws `0, 1, 2, …`; law `l` gives the individual
`3 - 1/(l+1)`, so each law is beaten by the next. -/
noncomputable abbrev σInf : Spec where
  L := ℕ
  share l _ b := if b = 0 then 3 - 1 / ((l : ℝ) + 1) else 0
  share_nonneg l _ _ := by
    split_ifs
    · have : 1 / ((l : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
      linarith
    · norm_num
  share_le l _ _ := by
    split_ifs
    · have : 0 ≤ 1 / ((l : ℝ) + 1) := by positivity
      linarith
    · norm_num

/-- **Finiteness cannot be dropped.** In a world meeting every axiom with infinitely many feasible laws, no law is
justified: each is beaten by the next. -/
theorem infinite_no_justified : ¬ ∃ l, σInf.contract.Justified l := by
  rintro ⟨l, hl⟩
  have w0 : ∀ (k : ℕ) (s : Fin 2), σInf.contract.welfare k s 0 = 3 - 1 / ((k : ℝ) + 1) := fun _ _ => by simp
  have key : 3 - 1 / ((l : ℝ) + 1) < 3 - 1 / (((l + 1 : ℕ) : ℝ) + 1) := by
    have : 1 / ((l : ℝ) + 1 + 1) < 1 / ((l : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    push_cast
    linarith
  refine hl.2 (l + 1) (Set.mem_univ _) (Contract.superior_of_paretoBetter ⟨fun s b => ?_, 0, 0, ?_⟩)
  · by_cases hb : b = 0
    · subst hb
      rw [w0, w0]
      exact key.le
    · simp [hb]
  · rw [w0, w0]
    exact key

/-! ### Summary: conflicts and independence -/

/-- The principle `P` **conflicts with the veil** in the contract `C`: the feasible set is finite, some feasible law
satisfies `P`, and no justified law does. Then `P` does not follow from V, and as an axiom of the same rank as V it
would leave the contract without a law. -/
def Conflicts {W : World} (C : Contract W) (P : C.Law → Prop) : Prop :=
  C.feasible.Finite ∧ (∃ l ∈ C.feasible, P l) ∧ ∀ l, C.Justified l → ¬ P l

/-- A conflict gives independence: some law is justified (the feasible set is finite) and it violates the
principle. -/
theorem Conflicts.independent {W : World} {C : Contract W} {P : C.Law → Prop} (h : Conflicts C P) :
    ∃ l, C.Justified l ∧ ¬ P l := by
  obtain ⟨hfin, ⟨l₀, h₀, -⟩, hall⟩ := h
  obtain ⟨l, hl⟩ := Contract.exists_justified hfin ⟨l₀, h₀⟩
  exact ⟨l, hl, hall l hl⟩

/-- A conflict is resolved by a priority rule: some law is justified within the laws that satisfy the principle. -/
theorem Conflicts.priority {W : World} {C : Contract W} {P : C.Law → Prop} (h : Conflicts C P) :
    ∃ l, C.JustifiedWithin {l | P l} l := by
  obtain ⟨hfin, ⟨l₀, h₀, hP⟩, -⟩ := h
  exact Contract.exists_justifiedWithin_of_finite _ hfin ⟨l₀, hP, h₀⟩

/-- The equal-rights world has finitely many laws (three). -/
theorem RightLaw.finite_univ : (Set.univ : Set RightLaw).Finite :=
  (Set.toFinite ({.none, .first, .second} : Set RightLaw)).subset fun l _ => by cases l <;> simp

/-- **Six principles conflict with the veil.** For each of P1 (equal rights), P3 clause (a) (every office is checked),
P3 clause (b) (every coercive act needs two offices), P4 (subsidiarity), P5 (protection from suffering, qualified),
P7 (freedom) and E4 (protecting Earth's environment), there is a contract over the small world, meeting every axiom
of `Lex.Axioms`, with finitely many feasible laws, some of which satisfy the principle, in which no justified law
satisfies it. Every chooser: each justified law here is superior to the laws that satisfy the principle. -/
theorem conflicts :
    Conflicts σP1.contract σP1.contract.EqualRights ∧
    Conflicts σP3.contract (fun l => ∀ o, ∃ o', o' ≠ o ∧ σP3.contract.checks l o' o) ∧
    Conflicts σP3.contract (fun l => ∀ a, σP3.contract.coercive a →
      ∃ o o', o ≠ o' ∧ o ∈ σP3.contract.needs l a ∧ o' ∈ σP3.contract.needs l a) ∧
    Conflicts σP4.contract σP4.contract.Subsidiary ∧
    Conflicts σP5.contract σP5.contract.Protects ∧
    Conflicts σP7.contract σP7.contract.MaxFreedom ∧
    Conflicts σE4.contract σE4.contract.ProtectsEnv := by
  refine ⟨⟨RightLaw.finite_univ, ⟨.none, Set.mem_univ _, P1_conflict.2.2.1⟩, P1_conflict.2.2.2⟩,
    ⟨Set.toFinite _, ⟨true, Set.mem_univ _, P3_checked.1⟩, fun l hl h => ?_⟩,
    ⟨Set.toFinite _, ⟨true, Set.mem_univ _, P3_checked.2.1⟩, fun l hl h => ?_⟩,
    ⟨Set.toFinite _, ⟨true, Set.mem_univ _, P4_local⟩, fun l hl h => ?_⟩,
    ⟨Set.toFinite _, ⟨true, Set.mem_univ _, P5_spare_protects⟩, fun l hl h => ?_⟩,
    ⟨Set.toFinite _, ⟨true, Set.mem_univ _, P7_free⟩, fun l hl h => ?_⟩,
    ⟨Set.toFinite _, ⟨true, Set.mem_univ _, E4_keep⟩, fun l hl h => ?_⟩⟩
  · cases l
    · exact P3_unchecked_violates_a h
    · exact P3_checked_not_justified hl
  · cases l
    · exact P3_unchecked_violates_b h
    · exact P3_checked_not_justified hl
  · cases l
    · exact P4_central_violates h
    · exact P4_local_not_justified hl
  · cases l
    · exact P5_hurt_violates h
    · exact hl.2 false (Set.mem_univ _) P5_hurt_superior
  · cases l
    · exact P7_curtail_violates h
    · exact P7_free_not_justified hl
  · cases l
    · exact E4_deplete_violates h
    · exact E4_keep_not_justified hl

/-- **(c) Independence: the veil alone gives none of the six.** For each of P1, P3 (a), P3 (b), P4, P5, P7 and E4,
some contract over a world meeting every axiom of `Lex.Axioms` has a justified law that violates it. So each needs a
premise about the world, or a priority rule. -/
theorem independent :
    (∃ (C : Contract world) (l : C.Law), C.Justified l ∧ ¬ C.EqualRights l) ∧
    (∃ (C : Contract world) (l : C.Law), C.Justified l ∧ ¬ ∀ o, ∃ o', o' ≠ o ∧ C.checks l o' o) ∧
    (∃ (C : Contract world) (l : C.Law), C.Justified l ∧
      ¬ ∀ a, C.coercive a → ∃ o o', o ≠ o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) ∧
    (∃ (C : Contract world) (l : C.Law), C.Justified l ∧ ¬ C.Subsidiary l) ∧
    (∃ (C : Contract world) (l : C.Law), C.Justified l ∧ ¬ C.Protects l) ∧
    (∃ (C : Contract world) (l : C.Law), C.Justified l ∧ ¬ C.MaxFreedom l) ∧
    (∃ (C : Contract world) (l : C.Law), C.Justified l ∧ ¬ C.ProtectsEnv l) := by
  obtain ⟨h1, h3a, h3b, h4, h5, h7, he⟩ := conflicts
  exact ⟨⟨_, h1.independent⟩, ⟨_, h3a.independent⟩, ⟨_, h3b.independent⟩, ⟨_, h4.independent⟩,
    ⟨_, h5.independent⟩, ⟨_, h7.independent⟩, ⟨_, he.independent⟩⟩

/-- **P5 as a priority rule can leave the contract without a choice.** In the sanctions world (every axiom holds,
two feasible laws) a justified law exists, but no feasible law satisfies P5, so no law is justified within P5. The
cause is P5's third clause, which compares suffering state by state: a law fixed ex ante cannot keep the greatest
suffering lowest in every state at once. -/
theorem P5_no_choice :
    σP5u.contract.feasible.Finite ∧ (∃ l, σP5u.contract.Justified l) ∧
    ¬ ∃ l, σP5u.contract.JustifiedWithin {l | σP5u.contract.Protects l} l := by
  have hfin : σP5u.contract.feasible.Finite := Set.toFinite _
  exact ⟨hfin, Contract.exists_justified hfin ⟨true, Set.mem_univ _⟩,
    fun ⟨l, _, hl, _⟩ => P5_unsatisfiable l hl⟩

/-- In the suffering world even the maximin-like chooser `min x 0` strictly prefers *hurt*: the worst-off under
*spare* (the AI, 2 down) is worse off than the worst-off under *hurt* (the individual, 1 down). -/
theorem P5_maximin_prefers_hurt : σP5.sum (fun x => min x 0) true < σP5.sum (fun x => min x 0) false := by
  simp [Spec.sum, Fin.sum_univ_three]
  norm_num

/-- In the equal-rights world two laws are justified (the right to the individual alone, or to the AI alone): the
veil does not choose between them, so a tie-break is needed below it. -/
theorem P1_second_justified : σP1.contract.Justified .second := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.not_superior_of_le fun s b => by fin_cases b <;> simp
  · exact Spec.not_superior_of_sum fun φ _ => by
      simp [Spec.sum, Fin.sum_univ_three]; linarith
  · exact Contract.superior_irrefl _

/-- **The premises of existence are consistent.** In the checks world the feasible set is finite and nonempty, a
justified law exists, and so does a law justified within P5 (both laws there are painless). -/
theorem premises_consistent :
    σP3.contract.feasible.Finite ∧ σP3.contract.feasible.Nonempty ∧ (∃ l, σP3.contract.Justified l) ∧
    ∃ l, σP3.contract.JustifiedWithin {l | σP3.contract.Protects l} l := by
  have hfin : σP3.contract.feasible.Finite := Set.toFinite _
  exact ⟨hfin, ⟨true, Set.mem_univ _⟩, Contract.exists_justified hfin ⟨true, Set.mem_univ _⟩,
    exists_justifiedWithin_protects_of_painless hfin (Set.mem_univ true) fun _ _ => rfl⟩

end Lex.Existence
