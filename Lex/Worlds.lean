/-
Lex.Worlds: the shared model builders.

Model worlds that several modules build alike live here, so that each is defined once (from Lex.Accountability and
Lex.DueProcess; Lex.Finance's `Models.mk` is of the same shape):
- `humans n`: `n` individuals of the present generation on Earth, all actors and parties, no legal entities;
- `build`: a contract over `humans n` with any laws, any finite states, welfare minus a suffering, and conduct,
  payoffs and malice given, the incentive axioms as hypotheses (from `Lex.Accountability`);
- `oneBad`: the states are the actors, one bad actor per state (each bad with chance `1/n`). With three or more
  actors bad actors are a minority (G3, `BadMinority`; `oneBad_badMinority`); with two they cannot be (core
  `BadMinority.not_two`). `buildOneBad` is `build` over these states.

The modules' own small-world builders (Existence's `Spec`, Contracts' and Freedom's `Small`, Representation's
`Models.Spec`, the economies of Markets, MarketFailures, Torts, Tax and IP) stay in their modules: each is tied to its
module's counterexamples.
-/
import Lex.Axioms

open Finset

namespace Lex.Worlds

open Classical

/-- A world of `n` individuals, all on Earth in the present generation, all of them actors and parties to the
contract, with no legal entities (moved here from `Lex.DueProcess` and `Lex.Accountability`, which both had it). -/
abbrev humans (n : ℕ) : World where
  Being := Fin n
  Entity := Empty
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := ∅
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin n
  lineage b := b
  lives _ := show Substrate.body = Substrate.body from rfl
  entity_backed e := e.elim
  animal_sentient _ _ := trivial
  animal_not_party _ h := by cases h
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind _ _ _ := rfl
  finite_lineage _ := Set.toFinite _
  lineage_single _ _ h _ := h

/-- In a world of individuals of the present generation, every horizon includes everyone. -/
theorem upto_humans (n k : ℕ) : (humans n).upto k = univ :=
  eq_univ_of_forall fun _ => (humans n).mem_upto.2 (Nat.zero_le k)

/-- Of two individuals, each differs from the other one. -/
theorem fin2_ne_succ (k : Fin 2) : ¬ k = k + 1 := by fin_cases k <;> decide

/-- Of two individuals, the other one differs from each. -/
theorem fin2_succ_ne (k : Fin 2) : ¬ k + 1 = k := by fin_cases k <;> decide

/-- **The model builder.** A contract over `humans n` in which every individual has chance and standing 1, the laws
are any type `L` (all feasible), the states any finite type `S`, welfare is minus a suffering `σ ≥ 0`, and conduct,
payoffs and malice are given, with the core's incentive axioms (`payoff_act`, `self_interest`) as hypotheses. Every
axiom of `Lex.Axioms` holds. -/
noncomputable abbrev build {n : ℕ} (L S A : Type) [Fintype S] [Nonempty S]
    (prob : S → ℝ) (prob_pos : ∀ s, 0 < prob s) (bad : S → Fin n → Prop)
    (some_bad : ∀ s, ∃ b, bad s b) (some_good : ∀ s, ∃ b, ¬ bad s b)
    (bad_possible : ∀ b, (∃ s, bad s b) ∧ ∃ s, ¬ bad s b)
    (bad_chance_eq : ∀ b b', ∑ s ∈ univ.filter (bad · b), prob s = ∑ s ∈ univ.filter (bad · b'), prob s)
    (σ : L → S → Fin n → ℝ) (σ_nonneg : ∀ l s b, 0 ≤ σ l s b)
    (act : L → S → Fin n → A) (pay : L → S → Fin n → A → ℝ) (mal : L → S → Fin n → ℝ)
    (mal_nonneg : ∀ l s b, 0 ≤ mal l s b) (mal_good : ∀ l s b, ¬ bad s b → mal l s b = 0)
    (pay_act : ∀ l s b, pay l s b (act l s b) = -σ l s b + mal l s b)
    (best : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)) : Contract (humans n) where
  Law := L
  feasible := Set.univ
  State := S
  states := univ
  mem_states := mem_univ
  prob := prob
  prob_pos := prob_pos
  bad := bad
  bad_actor _ _ _ := trivial
  some_bad := some_bad
  some_good s := (some_good s).imp fun _ hb => ⟨trivial, hb⟩
  bad_possible b _ := bad_possible b
  bad_chance_eq b b' _ _ := bad_chance_eq b b'
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_one]
    exact Finset.card_eq_one.2 ⟨L, by ext; simp⟩
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower _ _ h _ := by cases h
  welfare l s b := -σ l s b
  suffering := σ
  share _ _ _ := 0
  good _ x e := x + e
  env _ _ _ _ := 0
  use _ _ _ _ := 0
  regen _ x := x
  suffering_nonneg := σ_nonneg
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := by simp
  good_mono_share _ _ _ _ h := by simpa using h
  good_mono_env _ _ _ _ h := by simpa using h
  use_nonneg _ _ _ _ := le_rfl
  env_nonneg _ _ _ _ := le_rfl
  env_step _ _ _ _ := by simp
  regen_mono _ _ _ h := h
  share_nonneg _ _ _ := le_rfl
  budget _ _ _ _ _ _ := by simp
  Action := A
  act := act
  payoffIf := pay
  malice := mal
  malice_nonneg := mal_nonneg
  malice_good := mal_good
  payoff_act := pay_act
  selfish _ _ := True
  self_interest l s b _ _ a := best l s b a
  mostly_selfish _ _ := by
    have h : 0 < ∑ s ∈ (univ : Finset S), prob s := sum_pos (fun s _ => prob_pos s) univ_nonempty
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

/-! ## One bad actor per state: a world where bad actors are a minority (G3) -/

/-- **One bad actor per state.** The states are the actors themselves: in state `s` the actor `s` is bad, and no other.
Every actor is bad in exactly one state. -/
def oneBad (n : ℕ) (s b : Fin n) : Prop := b = s

/-- In every state some actor is bad. -/
theorem oneBad_some_bad {n : ℕ} (s : Fin n) : ∃ b, oneBad n s b := ⟨s, rfl⟩

/-- With at least two actors, in every state some actor is good. -/
theorem oneBad_some_good {n : ℕ} (hn : 2 ≤ n) (s : Fin n) : ∃ b, ¬ oneBad n s b := by
  by_cases h : s.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by rw [oneBad, Fin.ext_iff] at e; simp at e; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => by rw [oneBad, Fin.ext_iff] at e; simp at e; omega⟩

/-- With at least two actors, every actor may turn out bad or good. -/
theorem oneBad_possible {n : ℕ} (hn : 2 ≤ n) (b : Fin n) : (∃ s, oneBad n s b) ∧ ∃ s, ¬ oneBad n s b := by
  refine ⟨⟨b, rfl⟩, ?_⟩
  by_cases h : b.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by rw [oneBad, Fin.ext_iff] at e; simp at e; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => by rw [oneBad, Fin.ext_iff] at e; simp at e; omega⟩

/-- With equal state weights, every actor is bad with the same chance (G2). -/
theorem card_oneBad {n : ℕ} (b : Fin n) [DecidablePred (oneBad n · b)] :
    (univ.filter (oneBad n · b)).card = 1 :=
  Finset.card_eq_one.2 ⟨b, Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, fun _ hx => (Finset.mem_filter.1 hx).2.symm⟩⟩

/-- With equal state weights, every actor is bad with the same chance (G2): each is bad in one state. -/
theorem oneBad_chance_eq {n : ℕ} (b b' : Fin n) :
    ∑ _s ∈ univ.filter (oneBad n · b), (1 : ℝ) = ∑ _s ∈ univ.filter (oneBad n · b'), (1 : ℝ) := by
  rw [Finset.sum_const, Finset.sum_const, card_oneBad, card_oneBad]

/-- **The builder with one bad actor per state**: `build` over `humans n`, the states being the actors, each of
weight 1, with `n ≥ 2`. -/
noncomputable abbrev buildOneBad {n : ℕ} (hn : 2 ≤ n) (L A : Type) (σ : L → Fin n → Fin n → ℝ)
    (σ_nonneg : ∀ l s b, 0 ≤ σ l s b) (act : L → Fin n → Fin n → A) (pay : L → Fin n → Fin n → A → ℝ)
    (mal : L → Fin n → Fin n → ℝ) (mal_nonneg : ∀ l s b, 0 ≤ mal l s b)
    (mal_good : ∀ l s b, ¬ oneBad n s b → mal l s b = 0)
    (pay_act : ∀ l s b, pay l s b (act l s b) = -σ l s b + mal l s b)
    (best : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)) : Contract (humans n) :=
  @build n L (Fin n) A _ ⟨⟨0, by omega⟩⟩ (fun _ => 1) (fun _ => one_pos) (oneBad n) oneBad_some_bad
    (oneBad_some_good hn) (oneBad_possible hn) (fun b b' => oneBad_chance_eq b b')
    σ σ_nonneg act pay mal mal_nonneg mal_good pay_act best

/-- **G3 in the builder**: with at least three actors, every actor is bad with chance `1/n < 1/2`, so bad actors are a
minority. -/
theorem oneBad_badMinority {n : ℕ} (hn : 2 ≤ n) (h3 : 3 ≤ n) {L A : Type} {σ : L → Fin n → Fin n → ℝ}
    {σ_nonneg : ∀ l s b, 0 ≤ σ l s b} {act : L → Fin n → Fin n → A} {pay : L → Fin n → Fin n → A → ℝ}
    {mal : L → Fin n → Fin n → ℝ} {mal_nonneg : ∀ l s b, 0 ≤ mal l s b}
    {mal_good : ∀ l s b, ¬ oneBad n s b → mal l s b = 0}
    {pay_act : ∀ l s b, pay l s b (act l s b) = -σ l s b + mal l s b}
    {best : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)} :
    BadMinority (buildOneBad hn L A σ σ_nonneg act pay mal mal_nonneg mal_good pay_act best) := by
  classical
  refine ⟨fun b _ => ?_⟩
  have h1 : Contract.pBad (buildOneBad hn L A σ σ_nonneg act pay mal mal_nonneg mal_good pay_act best) b = 1 := by
    change ∑ s ∈ univ.filter (oneBad n · b), (1 : ℝ) = 1
    rw [Finset.sum_const, card_oneBad, one_smul]
  rw [h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have : (3 : ℝ) ≤ n := by exact_mod_cast h3
  linarith

end Lex.Worlds

/-! # One set of model builders

Builders the modules wrote for themselves, each moved here once; the modules keep deprecated aliases.
- `card_humans`; `buildF`, `build` with a feasible set (for Lex.ThreeActors).
- `OneBad.mk`: `buildOneBad` with no conduct, and its facts (`mk_value`, `mk_pBad`, `mk_mass`, `mk_badMinority`;
  from `Lex.PersonalRights`).
- `pers`, `mkPers`: persons of any kinds but animals, welfare of any size (its positive part a share, its negative
  part a suffering), conduct, payoffs and liberties given (from `Lex.Criminal`, where they were `pers` and `mk`).
- `mk3`: three persons, states `(j, z)` with `j` bad, flat payoffs, with `mk3_value`, `mk3_badMinority`,
  `mk3_justified_iff` (from `Lex.CriminalGeneral`; the builder Lex.Evidence, Lex.Sanctions and Lex.CriminalProcedure
  use); `mkPersOneBad`: `n ≥ 3` persons, one bad per state, welfare of any size (for Lex.Insolvency),
  G3 by `BadMinority.of_unique`.
- `Humans3.mk`: three individuals, states `(k, x)` of weight `q x` (from `Lex.Evidence`).
- `Small`: two adult individuals, an adult AI, a child and a dolphin, one bad adult per state (from `Lex.Family`;
  `Lex.Litigation`'s world is the same).
- `Kinds`: an individual, an AI in a robot and a merged being in cyberspace (from `Lex.Insurance`).
- `Free`: free conduct (any conduct a best reply) and offices (`Free.mk`, `Free.mk2`, and `Free.mkOffices` with any
  offices, checks and concurrences; from `Lex.Organs`).
-/

namespace Lex.Worlds

/-- The individuals of `humans n` number `n` (from `Lex.PersonalRights`). -/
theorem card_humans (n : ℕ) : Fintype.card (humans n).Being = n := Fintype.card_fin n

open Classical in
/-- **`build` with a feasible set** (for Lex.ThreeActors): the same contract, with only the laws of `F`
feasible. -/
noncomputable abbrev buildF {n : ℕ} (L S A : Type) [Fintype S] [Nonempty S] (F : Set L)
    (prob : S → ℝ) (prob_pos : ∀ s, 0 < prob s) (bad : S → Fin n → Prop)
    (some_bad : ∀ s, ∃ b, bad s b) (some_good : ∀ s, ∃ b, ¬ bad s b)
    (bad_possible : ∀ b, (∃ s, bad s b) ∧ ∃ s, ¬ bad s b)
    (bad_chance_eq : ∀ b b', ∑ s ∈ univ.filter (bad · b), prob s = ∑ s ∈ univ.filter (bad · b'), prob s)
    (σ : L → S → Fin n → ℝ) (σ_nonneg : ∀ l s b, 0 ≤ σ l s b)
    (act : L → S → Fin n → A) (pay : L → S → Fin n → A → ℝ) (mal : L → S → Fin n → ℝ)
    (mal_nonneg : ∀ l s b, 0 ≤ mal l s b) (mal_good : ∀ l s b, ¬ bad s b → mal l s b = 0)
    (pay_act : ∀ l s b, pay l s b (act l s b) = -σ l s b + mal l s b)
    (best : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)) : Contract (humans n) :=
  { build L S A prob prob_pos bad some_bad some_good bad_possible bad_chance_eq σ σ_nonneg act pay mal mal_nonneg
      mal_good pay_act best with
    feasible := F
    without_feasible := fun _ _ _ h => h.elim }

/-! ## `buildOneBad` without conduct, and its facts (from `Lex.PersonalRights`) -/

namespace OneBad

open Classical

/-- **The model builder.** `n ≥ 2` individuals of the present generation on Earth, all actors, one bad actor per state
(each bad with chance `1/n`), laws `L` (all feasible), and welfare minus a suffering `σ ≥ 0` (`Worlds.buildOneBad`, in
which every axiom of `Lex.Axioms` holds). -/
noncomputable abbrev mk (n : ℕ) (hn : 2 ≤ n) (L : Type) (σ : L → Fin n → Fin n → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) :
    Contract (Worlds.humans n) :=
  Worlds.buildOneBad hn L Unit σ hσ (fun _ _ _ => ()) (fun l s b _ => -σ l s b) (fun _ _ _ => 0)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => by simp) (fun _ _ _ _ => le_rfl)

/-- A law's worth to a chooser in the builder: the sum over states and beings of its value of each welfare. -/
theorem mk_value {n : ℕ} {hn : 2 ≤ n} {L : Type} {σ : L → Fin n → Fin n → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b} (T : ℕ)
    (φ : ℝ → ℝ) (l : L) : (mk n hn L σ hσ).value T φ l = ∑ s : Fin n, ∑ b : Fin n, φ (-σ l s b) := by
  simp [Contract.value, Worlds.upto_humans]

/-- Every actor of the builder is bad with weight 1. -/
theorem mk_pBad {n : ℕ} {hn : 2 ≤ n} {L : Type} {σ : L → Fin n → Fin n → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b}
    (o : Fin n) : Contract.pBad (mk n hn L σ hσ) o = 1 := by
  change ∑ s ∈ univ.filter (Worlds.oneBad n · o), (1 : ℝ) = 1
  rw [Finset.sum_const, Worlds.card_oneBad, one_smul]

/-- The states of the builder weigh `n` in all. -/
theorem mk_mass {n : ℕ} {hn : 2 ≤ n} {L : Type} {σ : L → Fin n → Fin n → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b} :
    Contract.mass (mk n hn L σ hσ) = n := by
  simp [Contract.mass]

/-- With three or more beings bad actors are a minority (G3). -/
theorem mk_badMinority {n : ℕ} (hn : 2 ≤ n) (h3 : 3 ≤ n) {L : Type} {σ : L → Fin n → Fin n → ℝ}
    {hσ : ∀ l s b, 0 ≤ σ l s b} : BadMinority (mk n hn L σ hσ) :=
  Worlds.oneBad_badMinority hn h3

end OneBad

/-! ## Persons of any kinds (from `Lex.Criminal`) -/

/-- Where a being of each kind lives in the models: AIs in cyberspace, every other kind in a body. -/
def home : Kind → Substrate
  | .ai => .cyber
  | .human => .body
  | .merged => .body
  | .animal => .body

/-- Each kind lives where the models put it (W1). -/
theorem home_lives (k : Kind) : k.Lives (home k) := by
  cases k <;> simp [Kind.Lives, home]

/-- **A world of `n` persons of the kinds `kd`** (no animals: animals are not actors here), all on Earth in the
present generation, all of them actors and parties, each a lineage of one; one legal entity, of which every person
is a member. -/
abbrev pers (n : ℕ) [NeZero n] (kd : Fin n → Kind) (hna : ∀ b, kd b ≠ .animal) : World where
  Being := Fin n
  Entity := Unit
  kind := kd
  substrate b := home (kd b)
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin n
  lineage b := b
  lives b := home_lives (kd b)
  entity_backed _ := ⟨0, trivial⟩
  animal_sentient _ _ := trivial
  animal_not_party b h := absurd h (hna b)
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind _ _ h := congrArg kd h
  finite_lineage _ := Set.toFinite _
  lineage_single _ _ h _ := h

/-- In a world of persons of the present generation, every horizon includes everyone. -/
theorem upto_pers (n : ℕ) [NeZero n] (kd : Fin n → Kind) (hna : ∀ b, kd b ≠ .animal) (T : ℕ) :
    (pers n kd hna).upto T = univ :=
  eq_univ_of_forall fun _ => (pers n kd hna).mem_upto.2 (Nat.zero_le T)

open Classical in
/-- **The model builder.** A contract over `pers n kd hna` in which every person has chance and standing 1, the laws
are any type `L` (all feasible), the states any finite type `S`, welfare is any function `w` (a person's share is its
positive part, its suffering the negative part), and conduct, payoffs, malice and self-interest are given together
with proofs of I1 and I2. The liberties are given by `fr`. Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev mkPers {n : ℕ} [NeZero n] {kd : Fin n → Kind} {hna : ∀ b, kd b ≠ .animal}
    (L S A : Type) [Fintype S] (prob : S → ℝ) (prob_pos : ∀ s, 0 < prob s) (bad : S → Fin n → Prop)
    (some_bad : ∀ s, ∃ b, bad s b) (some_good : ∀ s, ∃ b, ¬ bad s b)
    (bad_possible : ∀ b, (∃ s, bad s b) ∧ ∃ s, ¬ bad s b)
    (bad_chance_eq : ∀ b b', ∑ s ∈ univ.filter (bad · b), prob s = ∑ s ∈ univ.filter (bad · b'), prob s)
    (w : L → S → Fin n → ℝ) (act : L → S → Fin n → A) (pay : L → S → Fin n → A → ℝ)
    (mal : L → S → Fin n → ℝ) (sel : S → Fin n → Prop)
    (mal_nonneg : ∀ l s b, 0 ≤ mal l s b) (mal_good : ∀ l s b, ¬ bad s b → mal l s b = 0)
    (pay_act : ∀ l s b, pay l s b (act l s b) = w l s b + mal l s b)
    (self_int : ∀ l s b, sel s b → ∀ a, pay l s b a ≤ pay l s b (act l s b))
    (mostly : ∀ b, ∑ s, prob s < 2 * ∑ s ∈ univ.filter (sel · b), prob s)
    (fr : L → Fin n → Prop) : Contract (pers n kd hna) where
  Law := L
  feasible := Set.univ
  State := S
  states := univ
  mem_states := mem_univ
  prob := prob
  prob_pos := prob_pos
  bad := bad
  bad_actor _ _ _ := trivial
  some_bad := some_bad
  some_good s := (some_good s).imp fun _ hb => ⟨trivial, hb⟩
  bad_possible b _ := bad_possible b
  bad_chance_eq b b' _ _ := bad_chance_eq b b'
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_one]
    exact Finset.card_eq_one.2 ⟨L, by ext; simp⟩
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower b _ h _ := absurd h (hna b)
  welfare := w
  suffering l s b := max (-(w l s b)) 0
  share l s b := max (w l s b) 0
  good _ x _ := x
  env l s _ _ := ∑ b, max (w l s b) 0
  use l s _ _ := ∑ b, max (w l s b) 0
  regen _ x := 2 * x
  suffering_nonneg _ _ _ := le_max_right _ _
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq l s b := (max_zero_sub_max_neg_zero_eq_self (w l s b)).symm
  good_mono_share _ _ _ _ h := h
  good_mono_env _ _ _ _ _ := le_rfl
  use_nonneg _ _ _ _ := sum_nonneg fun _ _ => le_max_right _ _
  env_nonneg _ _ _ _ := sum_nonneg fun _ _ => le_max_right _ _
  env_step _ _ _ _ := by ring
  regen_mono _ a b h := by show 2 * a ≤ 2 * b; linarith
  share_nonneg _ _ _ := le_max_right _ _
  budget _ _ _ _ g _ := sum_le_sum_of_subset_of_nonneg (subset_univ g) fun _ _ _ => le_max_right _ _
  Action := A
  act := act
  payoffIf := pay
  malice := mal
  malice_nonneg := mal_nonneg
  malice_good := mal_good
  payoff_act := pay_act
  selfish := sel
  self_interest l s b _ hs a := self_int l s b hs a
  mostly_selfish b _ := mostly b
  holds _ _ _ := True
  free l b _ := fr l b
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
  affected _ := ∅
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := Set.empty_subset _

/-! ## Three persons, one bad in each state (from `Lex.CriminalGeneral`) -/

/-- Of three persons, the next one differs from each. -/
theorem fin3_succ_ne (k : Fin 3) : k + 1 ≠ k := by fin_cases k <;> decide

/-- In the three-person models the person `b` is the bad actor in the state `s` when `s` names it. -/
def badJ {X : Type} (s : Fin 3 × X) (b : Fin 3) : Prop := b = s.1

/-- Each person is the bad actor in exactly `|X|` states. -/
theorem card_badJ {X : Type} [Fintype X] (b : Fin 3) [DecidablePred (fun s : Fin 3 × X => badJ s b)] :
    (univ.filter (fun s : Fin 3 × X => badJ s b)).card = Fintype.card X := by
  have : univ.filter (fun s : Fin 3 × X => badJ s b) = ({b} : Finset (Fin 3)) ×ˢ (univ : Finset X) := by
    ext ⟨i, x⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    simp only [mem_univ, true_and, and_true, badJ]
    exact eq_comm
  rw [this, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ]

open Classical in
/-- **The three-person builder.** Persons `0, 1, 2` of the kinds `kd`; states `(j, z)` of weight 1, the person `j`
bad in them; welfare the table `w`; conduct `act`; liberties `fr`; every person self-interested, no malice. Payoffs
are flat in the contract (each person's payoff is its welfare whatever it does), so I1 holds for any conduct; the
incentives that make the conduct what it is are those of the clean model each table cites. -/
noncomputable abbrev mk3 {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal} (X : Type) [Fintype X] [Nonempty X]
    (L A : Type) (w : L → Fin 3 × X → Fin 3 → ℝ) (act : L → Fin 3 × X → Fin 3 → A) (fr : L → Fin 3 → Prop) :
    Contract (pers 3 kd hna) :=
  mkPers L (Fin 3 × X) A (fun _ => 1) (fun _ => one_pos) badJ
    (fun s => ⟨s.1, rfl⟩) (fun s => ⟨s.1 + 1, fin3_succ_ne s.1⟩)
    (fun b => ⟨⟨(b, Classical.arbitrary X), rfl⟩, (b + 1, Classical.arbitrary X), fun h => fin3_succ_ne b h.symm⟩)
    (fun b b' => by simp only [Finset.sum_const, card_badJ])
    w act (fun l s b _ => w l s b) (fun _ _ _ => 0) (fun _ _ => True)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => (add_zero _).symm) (fun _ _ _ _ _ => le_rfl)
    (fun _ => by
      have h : 0 < ∑ _s : Fin 3 × X, (1 : ℝ) := sum_pos (fun _ _ => one_pos) univ_nonempty
      simp only [filter_true]
      linarith)
    fr

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal} {X : Type} [Fintype X] [Nonempty X] {L A : Type}

/-- In the three-person models a law's worth to a chooser is its valuation summed over the states and the three
persons, at every horizon. -/
theorem mk3_value (w : L → Fin 3 × X → Fin 3 → ℝ) (act : L → Fin 3 × X → Fin 3 → A) (fr : L → Fin 3 → Prop)
    (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk3 (kd := kd) (hna := hna) X L A w act fr).value T φ l =
      ∑ s : Fin 3 × X, (φ (w l s 0) + φ (w l s 1) + φ (w l s 2)) := by
  simp only [Contract.value, upto_pers, Fin.sum_univ_three]
  exact sum_congr rfl fun s _ => by ring

open Classical in
/-- **G3 holds in every three-person model**: each person is bad in one state of three for each `z`, a chance of one
third. -/
theorem mk3_badMinority (w : L → Fin 3 × X → Fin 3 → ℝ) (act : L → Fin 3 × X → Fin 3 → A)
    (fr : L → Fin 3 → Prop) : BadMinority (mk3 (kd := kd) (hna := hna) X L A w act fr) := by
  refine ⟨fun b _ => ?_⟩
  have h1 : Contract.pBad (mk3 (kd := kd) (hna := hna) X L A w act fr) b = Fintype.card X := by
    change ∑ s ∈ univ.filter (badJ · b), (1 : ℝ) = _
    rw [Finset.sum_const, card_badJ, nsmul_eq_mul, mul_one]
  have h2 : ∑ s ∈ (mk3 (kd := kd) (hna := hna) X L A w act fr).states,
      (mk3 (kd := kd) (hna := hna) X L A w act fr).prob s = 3 * Fintype.card X := by
    change ∑ _s : Fin 3 × X, (1 : ℝ) = _
    simp [Fintype.card_prod]
  rw [h1, h2]
  have : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  linarith

/-- In a model with two laws, a law is justified exactly when the other one is not superior to it. -/
theorem mk3_justified_iff (w : Bool → Fin 3 × X → Fin 3 → ℝ) (act : Bool → Fin 3 × X → Fin 3 → A)
    (fr : Bool → Fin 3 → Prop) (l : Bool) :
    (mk3 (kd := kd) (hna := hna) X Bool A w act fr).Justified l ↔
      ¬ (mk3 (kd := kd) (hna := hna) X Bool A w act fr).Superior (!l) l := by
  constructor
  · intro h
    exact h.2 _ (Set.mem_univ _)
  · intro h
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l <;> cases l'
    · exact Contract.superior_irrefl _
    · exact h
    · exact h
    · exact Contract.superior_irrefl _

/-- **`n ≥ 3` persons, one bad actor per state** (for Lex.Insolvency): persons of the kinds `kd`,
states the persons themselves (`oneBad`, each of weight 1), welfare `w` of any size, flat payoffs (I1 holds for any
conduct), liberties `fr`. Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev mkPersOneBad {n : ℕ} [NeZero n] {kd : Fin n → Kind} {hna : ∀ b, kd b ≠ .animal} (hn : 2 ≤ n)
    (L A : Type) (w : L → Fin n → Fin n → ℝ) (act : L → Fin n → Fin n → A) (fr : L → Fin n → Prop) :
    Contract (pers n kd hna) :=
  mkPers L (Fin n) A (fun _ => 1) (fun _ => one_pos) (oneBad n) oneBad_some_bad (oneBad_some_good hn)
    (oneBad_possible hn) (fun b b' => oneBad_chance_eq b b')
    w act (fun l s b _ => w l s b) (fun _ _ _ => 0) (fun _ _ => True)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => (add_zero _).symm) (fun _ _ _ _ _ => le_rfl)
    (fun _ => by
      have h : 0 < ∑ _s : Fin n, (1 : ℝ) := sum_pos (fun _ _ => one_pos) univ_nonempty
      simp only [filter_true]
      linarith)
    fr

/-- **G3 in `mkPersOneBad`** with at least three persons (by `BadMinority.of_unique`). -/
theorem mkPersOneBad_badMinority {n : ℕ} [NeZero n] {kd : Fin n → Kind} {hna : ∀ b, kd b ≠ .animal} (hn : 2 ≤ n)
    (h3 : 3 ≤ n) {L A : Type} (w : L → Fin n → Fin n → ℝ) (act : L → Fin n → Fin n → A) (fr : L → Fin n → Prop) :
    BadMinority (mkPersOneBad (kd := kd) (hna := hna) hn L A w act fr) :=
  BadMinority.of_unique (by simpa using h3) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩

/-- In `mkPersOneBad` a law's worth to a chooser is its valuation summed over the states and the persons. -/
theorem mkPersOneBad_value {n : ℕ} [NeZero n] {kd : Fin n → Kind} {hna : ∀ b, kd b ≠ .animal} (hn : 2 ≤ n)
    {L A : Type} (w : L → Fin n → Fin n → ℝ) (act : L → Fin n → Fin n → A) (fr : L → Fin n → Prop) (T : ℕ)
    (φ : ℝ → ℝ) (l : L) :
    (mkPersOneBad (kd := kd) (hna := hna) hn L A w act fr).value T φ l = ∑ s : Fin n, ∑ b : Fin n, φ (w l s b) := by
  simp [Contract.value, upto_pers]

/-! ## Three individuals, states of any weight (from `Lex.Evidence`) -/

namespace Humans3

/-- **The three-individual builder.** States `(k, x)`: individual `k` is the bad actor; `x` (any finite type) carries
the rest, with chance `q x > 0`, the same whoever is bad (G2). Welfare is minus `σ ≥ 0`. -/
noncomputable abbrev mk3 (L X : Type) [Fintype X] [Nonempty X] (q : X → ℝ) (hq : ∀ x, 0 < q x)
    (σ : L → Fin 3 × X → Fin 3 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) : Contract (humans 3) :=
  build L (Fin 3 × X) Unit (fun s => q s.2) (fun s => hq s.2) (fun s b => b = s.1)
    (fun s => ⟨s.1, rfl⟩) (fun s => ⟨s.1 + 1, fin3_succ_ne s.1⟩)
    (fun b => ⟨⟨(b, Classical.arbitrary X), rfl⟩, (b + 1, Classical.arbitrary X), fun h => fin3_succ_ne b h.symm⟩)
    (fun b b' => by
      simp only [sum_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
      fin_cases b <;> fin_cases b' <;> simp)
    σ hσ (fun _ _ _ => ()) (fun l s b _ => -σ l s b) (fun _ _ _ => 0) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => by ring) (fun _ _ _ _ => le_rfl)

/-- **G3 in the builder**: each of the three individuals is bad with chance one third, so bad actors are a
minority. -/
theorem mk3_badMinority {L X : Type} [Fintype X] [Nonempty X] {q : X → ℝ} {hq : ∀ x, 0 < q x}
    {σ : L → Fin 3 × X → Fin 3 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b} : BadMinority (mk3 L X q hq σ hσ) := by
  refine ⟨fun b _ => ?_⟩
  have hQ : 0 < ∑ x, q x := sum_pos (fun x _ => hq x) univ_nonempty
  simp only [Contract.pBad, sum_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases b <;> simp <;> linarith

end Humans3

/-! ## The small world with kinds and non-actors (from `Lex.Family`; `Lex.Litigation`'s world is the same) -/

namespace Small

/-- Five beings: two adult individuals, an adult AI, a child, a dolphin. -/
abbrev B := Fin 5

/-- Six states: which adult is bad, and an independent fact. -/
abbrev S := Fin 3 × Fin 2

/-- The kinds: 2 is an AI, 4 a dolphin, the rest individuals. -/
def kindF (b : B) : Kind := if b = 2 then .ai else if b = 4 then .animal else .human

/-- The AI lives in cyberspace; the others in a body. -/
def subF (b : B) : Substrate := if b = 2 then .cyber else .body

/-- The world of the small models: all on Earth, generation 0; the dolphin is not a party; the adults act. -/
abbrev world : World where
  Being := B
  Entity := Empty
  kind := kindF
  substrate := subF
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party b := b ≠ 4
  actor b := b.val < 3
  members e := e.elim
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B
  lineage b := b
  lives := fun b => by fin_cases b <;> simp [kindF, subF, Kind.Lives]
  entity_backed := fun e => e.elim
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun b hb => by fin_cases b <;> simp_all [kindF]
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

/-- In state `s` the adult `s.1` is the bad actor. -/
def bad (s : S) (b : B) : Prop := b.val = s.1.val

/-- Whether an adult is the bad actor in a state is decidable. -/
instance (s : S) (b : B) : Decidable (bad s b) := inferInstanceAs (Decidable (b.val = s.1.val))

/-- Chances (and standing): 1 for each individual and for the AI, 1/2 for the dolphin. -/
noncomputable def ch (b : B) : ℝ := if b = 4 then 1 / 2 else 1

/-- The contract of a small world with laws `L`, feasible laws `feas`, welfare table `w` and liberties `fr`. -/
noncomputable abbrev mk (L : Type) (feas : Set L) (w : L → S → B → ℝ) (fr : L → B → Unit → Prop) :
    Contract world where
  Law := L
  feasible := feas
  State := S
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := bad
  bad_actor := fun s b h => by
    show b.val < 3
    have h1 := s.1.isLt
    have h2 : b.val = s.1.val := h
    omega
  some_bad := by decide
  some_good := by decide
  bad_possible := by decide
  bad_chance_eq := fun b b' hb hb' => by
    have h1 : b.val < 3 := hb
    have h2 : b'.val < 3 := hb'
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp_all [bad, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
  chance := ch
  chance_pos := fun b => by unfold ch; split_ifs <;> norm_num
  standing := ch
  standing_split := fun L => by simp
  copies_equal := fun b b' h => by rw [show b = b' from h]
  persons_equal := fun b b' hb hb' => by fin_cases b <;> fin_cases b' <;> simp_all [kindF, ch]
  animal_lower := fun b b' hb hb' => by fin_cases b <;> fin_cases b' <;> simp_all [kindF, ch] <;> norm_num
  welfare l s b := w l s b
  suffering l s b := max (-(w l s b)) 0
  share l s b := max (w l s b) 0
  good _ x _ := x
  env l s _ _ := ∑ c : B, max (w l s c) 0
  use l s _ _ := ∑ c : B, max (w l s c) 0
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

variable {L : Type} {feas : Set L} {w : L → S → B → ℝ} {fr : L → B → Unit → Prop}

/-- **G3 holds in every small world**: each adult is bad in two of the six states, so with chance 1/3. -/
theorem badMinority_mk : BadMinority (mk L feas w fr) := by
  refine ⟨fun b hb => ?_⟩
  have hb3 : b.val < 3 := hb
  simp only [Contract.pBad]
  rw [Finset.sum_filter]
  fin_cases b <;> simp_all [bad, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two] <;> norm_num

/-- Every horizon covers all five beings. -/
theorem upto_all (T : ℕ) : world.upto T = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => world.mem_upto.2 (Nat.zero_le T)

/-- A welfare table's value in a small world, the same over every horizon. -/
noncomputable def V (φ : ℝ → ℝ) (v : S → B → ℝ) : ℝ :=
  ∑ s : S, (φ (v s 0) + φ (v s 1) + φ (v s 2) + φ (v s 3) + φ (v s 4) / 2)

/-- In a small world a law's value over any horizon is `V` of its welfare table. -/
theorem value_mk (T : ℕ) (φ : ℝ → ℝ) (l : L) : (mk L feas w fr).value T φ l = V φ (w l) := by
  show ∑ s ∈ (Finset.univ : Finset S), ∑ b ∈ world.upto T, (1 : ℝ) * ch b * φ (w l s b) = V φ (w l)
  rw [upto_all]
  unfold V
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Fin.sum_univ_five, ch]
  ring

/-- If some chooser strictly prefers `l'` on `V`, the law `l` is not superior to it. -/
theorem not_superior_mk {l l' : L} (h : ∃ φ, Chooser φ ∧ V φ (w l) < V φ (w l')) :
    ¬ (mk L feas w fr).Superior l l' := by
  obtain ⟨φ, hφ, hlt⟩ := h
  exact Contract.not_superior_of_lt hφ (Filter.Eventually.of_forall fun T => by
    rw [value_mk, value_mk]; exact hlt)

end Small

/-! ## Three kinds: an individual, an AI in a robot, a merged being in cyberspace (from `Lex.Insurance`) -/

namespace Kinds

open Classical

/-- The beings of the models. -/
abbrev B := Fin 3

/-- Kinds: an individual, an AI, a merged being. -/
def kindK : B → Kind := ![.human, .ai, .merged]

/-- Substrates: a body, a robot, cyberspace. -/
def substrateK : B → Substrate := ![.body, .robot, .cyber]

/-- The models' world: an individual, an AI in a robot and a merged being in cyberspace, all actors and parties on
Earth in the present generation, each a lineage of one; no legal entities. -/
abbrev worldK : World where
  Being := B
  Entity := Empty
  kind := kindK
  substrate := substrateK
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := ∅
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B
  lineage b := b
  lives := fun b => by fin_cases b <;> simp [kindK, substrateK, Kind.Lives]
  entity_backed e := e.elim
  animal_sentient _ _ := trivial
  animal_not_party := fun b hb => by fin_cases b <;> simp_all [kindK]
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage _ := Set.toFinite _
  lineage_single _ _ h _ := h

/-- A number is its positive part less its negative part. -/
theorem pos_sub_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring

/-- **The model builder.** Laws `L`, the feasible ones `F`, welfare `w`. Three states, each equally likely, in which
the being of the same index is bad (G1, G2); every actor self-interested (I2), with one action whose payoff is welfare
(I1); welfare split into a share (its positive part) and a suffering (its negative part). Every axiom of `Lex.Axioms`
holds. -/
noncomputable abbrev mk (L : Type) (F : Set L) (w : L → Fin 3 → B → ℝ) : Contract worldK where
  Law := L
  feasible := F
  State := Fin 3
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := s = b
  bad_actor _ _ _ := trivial
  some_bad s := ⟨s, rfl⟩
  some_good s := ⟨s + 1, trivial, by show ¬ (s = s + 1); fin_cases s <;> decide⟩
  bad_possible b _ := ⟨⟨b, rfl⟩, ⟨b + 1, by show ¬ (b + 1 = b); fin_cases b <;> decide⟩⟩
  bad_chance_eq b b' _ _ := by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_three]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by
    have h : (worldK.finite_lineage L).toFinset = {L} := by
      ext x
      simp
    rw [h, Finset.sum_singleton]
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower := fun b _ hb _ => by fin_cases b <;> simp_all [kindK]
  welfare := w
  suffering l s b := max (-w l s b) 0
  share l s b := max (w l s b) 0
  good _ x _ := x
  env l s _ n := if n = 0 then ∑ b, max (w l s b) 0 else 0
  use l s _ n := if n = 0 then ∑ b, max (w l s b) 0 else 0
  regen _ x := x
  suffering_nonneg _ _ _ := le_max_right _ _
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq l s b := (pos_sub_neg (w l s b)).symm
  good_mono_share _ _ _ _ h := h
  good_mono_env _ _ := monotone_const
  use_nonneg l s _ n := by
    split_ifs
    · exact Finset.sum_nonneg fun b _ => le_max_right _ _
    · exact le_rfl
  env_nonneg l s _ n := by
    split_ifs
    · exact Finset.sum_nonneg fun b _ => le_max_right _ _
    · exact le_rfl
  env_step l s _ n := by simp
  regen_mono _ _ _ h := h
  share_nonneg _ _ _ := le_max_right _ _
  budget l s p n g hg := by
    by_cases hn : n = 0
    · subst hn
      simp only [ite_true]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ g) fun _ _ _ => le_max_right _ _
    · rw [Finset.sum_eq_zero fun b hb => absurd (hg b hb).2.symm hn]
      simp [hn]
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := w l s b
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act l s b := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by
    have h : (0 : ℝ) < ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) := by norm_num
    simp only [Finset.filter_true]
    linarith
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ _ h := h.elim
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

/-- **G3 holds in every model**: each actor is bad in one state of three. -/
theorem mk_badMinority {L : Type} {F : Set L} {w : L → Fin 3 → B → ℝ} : BadMinority (mk L F w) := by
  refine ⟨fun b _ => ?_⟩
  show 2 * Contract.pBad (mk L F w) b < ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ)
  unfold Contract.pBad
  rw [Finset.sum_filter]
  fin_cases b <;> simp <;> norm_num

/-- Every horizon covers the three beings. -/
theorem upto_univ (T : ℕ) : worldK.upto T = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => (World.mem_upto worldK).2 (Nat.zero_le T)

/-- The veil's value in a model. -/
theorem mk_value {L : Type} {F : Set L} {w : L → Fin 3 → B → ℝ} (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk L F w).value T φ l = ∑ s : Fin 3, ∑ b : B, φ (w l s b) := by
  simp only [Contract.value, upto_univ]
  simp

end Kinds

/-! ## Free conduct and offices (from `Lex.Organs`) -/

namespace Free

/-- The payoff that makes any conduct a best reply (I1): what the being gets under the law, and one less for any
other action. -/
noncomputable def pay {L S A : Type} [DecidableEq A] {n : ℕ} (σ : L → S → Fin n → ℝ) (act : L → S → Fin n → A)
    (l : L) (s : S) (b : Fin n) (a : A) : ℝ :=
  if a = act l s b then -σ l s b else -σ l s b - 1

/-- The conduct pays what the law gives. -/
theorem pay_act {L S A : Type} [DecidableEq A] {n : ℕ} (σ : L → S → Fin n → ℝ) (act : L → S → Fin n → A)
    (l : L) (s : S) (b : Fin n) : pay σ act l s b (act l s b) = -σ l s b + 0 := by
  simp [pay]

/-- The conduct is a best reply. -/
theorem pay_best {L S A : Type} [DecidableEq A] {n : ℕ} (σ : L → S → Fin n → ℝ) (act : L → S → Fin n → A)
    (l : L) (s : S) (b : Fin n) (a : A) : pay σ act l s b a ≤ pay σ act l s b (act l s b) := by
  unfold pay
  rw [ite_eq_left (rfl : act l s b = act l s b)]
  split_ifs <;> linarith

/-- **The model builder of this module**: `n` individuals, one bad actor per state (`Worlds.buildOneBad`), welfare
minus a suffering `σ ≥ 0`, the given conduct a best reply, no malice. Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev mk {n : ℕ} (hn : 2 ≤ n) (L A : Type) [DecidableEq A] (σ : L → Fin n → Fin n → ℝ)
    (hσ : ∀ l s b, 0 ≤ σ l s b) (act : L → Fin n → Fin n → A) : Contract (humans n) :=
  buildOneBad hn L A σ hσ act (pay σ act) (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl)
    (pay_act σ act) (pay_best σ act)

/-- The same contract with two offices (`false` and `true`), for the checks of this module. -/
noncomputable abbrev mk2 {n : ℕ} (hn : 2 ≤ n) (L A : Type) [DecidableEq A] (σ : L → Fin n → Fin n → ℝ)
    (hσ : ∀ l s b, 0 ≤ σ l s b) (act : L → Fin n → Fin n → A) : Contract (humans n) :=
  { mk hn L A σ hσ act with
    Office := Bool
    checks := fun _ _ _ => False
    needs := fun _ _ => ∅ }

/-- **G3 holds in these models**: with at least three individuals and one bad actor per state, bad actors are a
minority (`Worlds.oneBad_badMinority`). -/
theorem mk_badMinority {n : ℕ} (hn : 2 ≤ n) (h3 : 3 ≤ n) {L A : Type} [DecidableEq A] {σ : L → Fin n → Fin n → ℝ}
    {hσ : ∀ l s b, 0 ≤ σ l s b} {act : L → Fin n → Fin n → A} : BadMinority (mk hn L A σ hσ act) :=
  oneBad_badMinority hn h3

/-- **G3 holds in the models with two offices** too: the offices change nothing about the states. -/
theorem mk2_badMinority {n : ℕ} (hn : 2 ≤ n) (h3 : 3 ≤ n) {L A : Type} [DecidableEq A] {σ : L → Fin n → Fin n → ℝ}
    {hσ : ∀ l s b, 0 ≤ σ l s b} {act : L → Fin n → Fin n → A} : BadMinority (mk2 hn L A σ hσ act) :=
  ⟨(mk_badMinority hn h3 (L := L) (σ := σ) (hσ := hσ) (act := act)).lt_half⟩

/-- A law's worth to a chooser in these models: every state and every being has weight one. -/
theorem value_mk {n : ℕ} (hn : 2 ≤ n) {L A : Type} [DecidableEq A] {σ : L → Fin n → Fin n → ℝ}
    {hσ : ∀ l s b, 0 ≤ σ l s b} {act : L → Fin n → Fin n → A} (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk hn L A σ hσ act).value T φ l = ∑ s, ∑ b, φ (-σ l s b) := by
  simp [Contract.value, upto_humans]

/-- The same for the contract with two offices. -/
theorem value_mk2 {n : ℕ} (hn : 2 ≤ n) {L A : Type} [DecidableEq A] {σ : L → Fin n → Fin n → ℝ}
    {hσ : ∀ l s b, 0 ≤ σ l s b} {act : L → Fin n → Fin n → A} (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk2 hn L A σ hσ act).value T φ l = ∑ s, ∑ b, φ (-σ l s b) := by
  simp [Contract.value, upto_humans]

/-- **Any offices** (for Lex.Organs): the contract of `mk` with the offices `O`, the checks `chk` and the
concurrences `nd` given. `mk2` is the case of two offices with no checks. -/
noncomputable abbrev mkOffices {n : ℕ} (hn : 2 ≤ n) (L A : Type) [DecidableEq A] (σ : L → Fin n → Fin n → ℝ)
    (hσ : ∀ l s b, 0 ≤ σ l s b) (act : L → Fin n → Fin n → A) (O : Type) (chk : L → O → O → Prop)
    (nd : L → Unit → Set O) : Contract (humans n) :=
  { mk hn L A σ hσ act with
    Office := O
    checks := chk
    needs := nd }

/-- `mk2` is `mkOffices` with two offices, no checks and no concurrences. -/
theorem mk2_eq_mkOffices {n : ℕ} (hn : 2 ≤ n) (L A : Type) [DecidableEq A] (σ : L → Fin n → Fin n → ℝ)
    (hσ : ∀ l s b, 0 ≤ σ l s b) (act : L → Fin n → Fin n → A) :
    mk2 hn L A σ hσ act = mkOffices hn L A σ hσ act Bool (fun _ _ _ => False) (fun _ _ => ∅) := rfl

/-- **G3 holds whatever the offices.** -/
theorem mkOffices_badMinority {n : ℕ} (hn : 2 ≤ n) (h3 : 3 ≤ n) {L A : Type} [DecidableEq A]
    {σ : L → Fin n → Fin n → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b} {act : L → Fin n → Fin n → A} {O : Type}
    {chk : L → O → O → Prop} {nd : L → Unit → Set O} : BadMinority (mkOffices hn L A σ hσ act O chk nd) :=
  ⟨(mk_badMinority hn h3 (L := L) (σ := σ) (hσ := hσ) (act := act)).lt_half⟩

end Free

end Lex.Worlds

/-! # Model builders, continued

Further builders, each defined once here (the modules keep deprecated aliases):
- `Kinds.mkF` (the three-kinds builder with liberties; `Lex.Employment`'s and `Lex.ContractsII`'s `mk`/`mkF`),
  `Kinds.mkT` (the transfer-closed form, `Lex.Employment`) and `Kinds.mkP` (transfers within a pair,
  `Lex.ContractsII`);
- `Gen3` (the three-being world with a later generation, from `Lex.MarketFailures`; `econS` and `allocC`, from
  `Lex.CostBenefit`: state-dependent welfare under G3, and the allocation model in which the transfers premise holds);
- `Gens` (the world of generations, three beings in each, from `Lex.SocialInsurance`; for every module with later
  generations, `Lex.PublicDebt` among them);
- `Animal3` (three individuals and a dolphin of any chance below theirs, G3, from `Lex.Animals`);
- `mkO` (three persons with two offices, a police office and a judge's, from `Lex.Policing`);
- `mk3Inst`, `mk3LibT` (institutions and liberties for three-person models, from `Lex.Defences`) and `mk3C` (the
  three-person builder in which consent can be given, for `Lex.Defences`).
-/

namespace Lex.Worlds

open Classical

/-! ## Three kinds with liberties, transfers, and pairs (from `Lex.ContractsII` and `Lex.Employment`) -/

namespace Kinds

/-- **The model builder with liberties.** `Kinds.mk` with the liberties `fr` (`Lex.ContractsII`'s `Models.mkF`;
`Lex.Employment`'s `Models.mk`). -/
noncomputable abbrev mkF (L : Type) (F : Set L) (w : L → Fin 3 → B → ℝ) (fr : L → B → Unit → Prop) :
    Contract worldK :=
  { mk L F w with free := fr }

variable {L : Type} {F : Set L} {w : L → Fin 3 → B → ℝ} {fr : L → B → Unit → Prop}

/-- **G3 holds in every model**: each actor is bad in one state of three. -/
theorem mkF_badMinority : BadMinority (mkF L F w fr) := by
  refine ⟨fun b _ => ?_⟩
  show 2 * Contract.pBad (mkF L F w fr) b < ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ)
  unfold Contract.pBad
  rw [Finset.sum_filter]
  fin_cases b <;> simp <;> norm_num

/-- What a being can expect in a model. -/
theorem mkF_expect (φ : ℝ → ℝ) (l : L) (b : B) :
    (mkF L F w fr).expect φ l b = ∑ s : Fin 3, φ (w l s b) := by
  show ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) * φ (w l s b) = _
  simp

/-- A welfare profile's value in a model, over any horizon. -/
theorem mkF_valueP (T : ℕ) (φ : ℝ → ℝ) (v : Fin 3 → B → ℝ) :
    Contract.valueP (mkF L F w fr) T φ v = ∑ s : Fin 3, ∑ b : B, φ (v s b) := by
  show ∑ s ∈ (Finset.univ : Finset (Fin 3)), ∑ b ∈ worldK.upto T, (1 : ℝ) * 1 * φ (v s b) = _
  rw [upto_univ]
  simp

/-- A law's value in a model, over any horizon. -/
theorem mkF_value (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mkF L F w fr).value T φ l = ∑ s : Fin 3, ∑ b : B, φ (w l s b) :=
  mkF_valueP (w := w) (fr := fr) (F := F) T φ (w l)

/-- `Kinds.mk` is `mkF` with every liberty free. -/
theorem mk_eq_mkF (L : Type) (F : Set L) (w : L → Fin 3 → B → ℝ) : mk L F w = mkF L F w fun _ _ _ => True := rfl

/-- If some chooser strictly prefers `l'`, `l` is not superior to it (`Lex.Employment`'s `Models.not_superior_mk`). -/
theorem not_superior_mkF {l l' : L} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : ∑ s : Fin 3, ∑ b : Fin 3, φ (w l s b) < ∑ s : Fin 3, ∑ b : Fin 3, φ (w l' s b)) :
    ¬ (mkF L F w fr).Superior l l' :=
  Contract.not_superior_of_lt hφ (Filter.Eventually.of_forall fun T => by rw [mkF_value, mkF_value]; exact h)


/-- Lump-sum transfer schemes: what each being receives in each state. -/
abbrev Tr := Fin 3 → Fin 3 → ℝ

/-- **The transfer-closed builder.** A law is a base law of `L` together with a budget-balanced transfer scheme (the
transfers in each state add up to zero); welfare is the base welfare plus the transfer. -/
noncomputable abbrev mkT (L : Type) (F : Set L) (w : L → Fin 3 → Fin 3 → ℝ) : Contract worldK :=
  mkF (L × Tr) {q | q.1 ∈ F ∧ ∀ s, ∑ b, q.2 s b = 0} (fun q s b => w q.1 s b + q.2 s b) (fun _ _ _ => True)

/-- **The transfers premise holds in the transfer-closed builder.** -/
theorem mkT_transfers : Contract.Transfers (mkT L F w) Finset.univ := by
  rintro ⟨l, τ0⟩ ⟨hl, h0⟩ τ hτ
  refine ⟨(l, τ0 + τ), ⟨hl, fun s => ?_⟩, fun s b => ?_⟩
  · have h1 := h0 s
    have h2 := hτ s
    show ∑ b, (τ0 s b + τ s b) = 0
    rw [Finset.sum_add_distrib]
    simp only at h1
    linarith
  · rw [ite_eq_left (Finset.mem_univ b)]
    show w l s b + (τ0 s b + τ s b) = (w l s b + τ0 s b) + τ s b
    ring


/-- The laws of the transfer models: a base law with a transfer from `1` to `0` in each state. -/
abbrev PLaw := Bool × (Fin 3 → ℝ)

/-- Welfare in a transfer model: the base, with the transfer added for `0` and taken from `1`. -/
noncomputable def pW (base : Bool → Fin 3 → B → ℝ) (l : PLaw) (s : Fin 3) (b : B) : ℝ :=
  base l.1 s b + if b = 0 then l.2 s else if b = 1 then -l.2 s else 0

/-- **A transfer model** over a base. -/
noncomputable abbrev mkP (base : Bool → Fin 3 → B → ℝ) : Contract worldK := mk PLaw Set.univ (pW base)

/-- **The one transfers premise holds for the pair `{0, 1}` in every transfer model.** -/
theorem mkP_transfers (base : Bool → Fin 3 → B → ℝ) : Contract.Transfers (mkP base) {0, 1} := by
  intro l' _ τ hτ
  refine ⟨(l'.1, fun s => l'.2 s + τ s 0), Set.mem_univ _, fun s b => ?_⟩
  have h01 : τ s 0 + τ s 1 = 0 := by
    have h := hτ s
    rwa [Finset.sum_pair (by decide : (0 : B) ≠ 1)] at h
  fin_cases b <;> simp [pW] <;> linarith

end Kinds

/-! ## Three beings, one of a later generation (from `Lex.MarketFailures`); state-dependent welfare under G3 and the
allocation model (from `Lex.CostBenefit`) -/

namespace Gen3


/-- The three beings of the models: 0 a producer, 1 a consumer of the next generation, 2 an official. All are
individuals in a body on Earth, and all are actors. -/
abbrev B3 := Fin 3

/-- Generations: the consumer belongs to the next generation. -/
def genM : B3 → ℕ := ![0, 1, 0]

/-- The models' world. -/
abbrev world : World where
  Being := B3
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen := genM
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := {0}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B3
  lineage b := b
  lives := fun _ => by simp [Kind.Lives]
  entity_backed := fun _ => ⟨0, by simp⟩
  animal_sentient := fun _ h => by cases h
  animal_not_party := fun _ h => by cases h
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun _ _ _ => rfl
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h


/-- From the horizon `1` on, the veil covers all three beings. -/
theorem upto_univ {T : ℕ} (hT : 1 ≤ T) : world.upto T = Finset.univ := by
  refine Finset.eq_univ_of_forall fun b => (World.mem_upto world).2 (show genM b ≤ T from ?_)
  fin_cases b
  · simp [genM]
  · simpa [genM] using hT
  · simp [genM]


/-- **A contract for any economy with state-dependent welfare, under G3.** The three-being world of
`Gen3.world` (from `Lex.MarketFailures`; being 1 belongs to the next generation), laws `L`, feasible laws `F`, welfare `w l s b` in each
of three equally likely states, in each of which exactly one being is bad (`Worlds.oneBad 3`): every being is bad
with chance `1/3` (G1, G2, G3). Welfare is split into a share (its positive part) and a suffering (its negative part),
so every resource axiom holds for welfare of any size. It is `ThreeActors.Tax3.econU3` with welfare allowed to depend
on the state. Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev econS (L : Type) (F : Set L) (w : L → Fin 3 → B3 → ℝ) : Contract world where
  Law := L
  feasible := F
  State := Fin 3
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := Worlds.oneBad 3
  bad_actor _ _ _ := trivial
  some_bad := Worlds.oneBad_some_bad
  some_good s := (Worlds.oneBad_some_good (by norm_num) s).imp fun _ hb => ⟨trivial, hb⟩
  bad_possible b _ := Worlds.oneBad_possible (by norm_num) b
  bad_chance_eq b b' _ _ := Worlds.oneBad_chance_eq b b'
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split := fun L => by
    have h : (world.finite_lineage L).toFinset = {L} := by
      ext x
      simp
    rw [h, Finset.sum_singleton]
  copies_equal := fun _ _ _ => rfl
  persons_equal := fun _ _ _ _ => rfl
  animal_lower := fun _ _ h _ => by cases h
  welfare l s b := w l s b
  suffering l s b := max (-w l s b) 0
  share l s b := max (w l s b) 0
  good _ x _ := x
  env l s _ _ := ∑ b, max (w l s b) 0
  use l s _ _ := ∑ b, max (w l s b) 0
  regen _ x := 2 * x
  suffering_nonneg := fun _ _ _ => le_max_right _ _
  suffering_sentient := fun _ _ _ h => absurd trivial h
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun l s b => (max_zero_sub_max_neg_zero_eq_self (w l s b)).symm
  good_mono_share := fun _ _ _ _ h => h
  good_mono_env := fun _ _ => monotone_const
  use_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_step := fun _ _ _ _ => by ring
  regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
  share_nonneg := fun _ _ _ => le_max_right _ _
  budget := fun l s _ _ g _ => Finset.sum_le_univ_sum_of_nonneg fun _ => le_max_right _ _
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := w l s b
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun _ _ _ => by simp
  selfish _ _ := True
  self_interest := fun _ _ _ _ _ _ => le_rfl
  mostly_selfish := fun _ _ => by simp
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible := fun _ _ _ h => h.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := Set.univ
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

/-- **G3 holds in every `econS` model**: each of the three beings is bad in exactly one of three equally likely
states, so with chance `1/3 < 1/2` (`BadMinority.of_unique`). -/
theorem econS_badMinority {L : Type} {F : Set L} {w : L → Fin 3 → B3 → ℝ} : BadMinority (econS L F w) :=
  BadMinority.of_unique (by simp) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩

/-- The veil's value in an `econS` contract, from the horizon `1` on: the sum over the states and the beings. -/
theorem econS_value {L : Type} {F : Set L} {w : L → Fin 3 → B3 → ℝ} {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : L) :
    (econS L F w).value T φ l = ∑ s : Fin 3, ∑ b : B3, φ (w l s b) := by
  simp only [Contract.value, upto_univ hT]
  simp

/-- Being 1 of the model world belongs to the next generation; beings 0 and 2 to the present one. -/
theorem gen_one : world.gen 1 = 1 ∧ world.gen 0 = 0 ∧ world.gen 2 = 0 := by
  refine ⟨rfl, rfl, rfl⟩

/-- **The allocation model.** Laws are welfare profiles (a welfare for each being in each state); the feasible ones
give the group `{0, 1}` at most `cap s` in each state `s` and being 2 nothing. Lump-sum transfers within `{0, 1}` keep
a profile feasible, so the one transfers premise holds (`allocC_transfers`). -/
noncomputable abbrev allocC (cap : Fin 3 → ℝ) : Contract world :=
  econS (Fin 3 → B3 → ℝ) {w | ∀ s, w s 0 + w s 1 ≤ cap s ∧ w s 2 = 0} fun w s b => w s b

/-- **The transfers premise holds in the allocation model** (the core's `Contract.Transfers` for the group
`{0, 1}`): every feasible profile with any budget-balanced lump-sum transfers within the group is feasible. -/
theorem allocC_transfers (cap : Fin 3 → ℝ) : Contract.Transfers (allocC cap) {0, 1} := by
  intro l' hl' τ hτ
  have hl's : ∀ s, l' s 0 + l' s 1 ≤ cap s ∧ l' s 2 = 0 := hl'
  refine ⟨fun s b => l' s b + if b ∈ ({0, 1} : Finset B3) then τ s b else 0,
    (fun s => ⟨?_, ?_⟩ : ∀ s, _ ∧ _), fun s b => ?_⟩
  · have h := hτ s
    rw [Finset.sum_pair (by decide)] at h
    have := (hl's s).1
    simp only [Finset.mem_insert, Finset.mem_singleton]
    norm_num
    linarith
  · have := (hl's s).2
    simp [this]
  · by_cases hb : b ∈ ({0, 1} : Finset B3) <;> simp [hb]

end Gen3

/-! ## The world of generations (from `Lex.SocialInsurance`) -/

namespace Gens


/-- The kinds of a generation's three members. -/
def kindG : Fin 3 → Kind := ![.human, .ai, .merged]

/-- Their substrates. -/
def substrateG : Fin 3 → Substrate := ![.body, .robot, .cyber]

/-- No member is an animal. -/
theorem kindG_ne_animal (i : Fin 3) : kindG i ≠ .animal := by fin_cases i <;> decide

/-- The site of generation `n`, for the environment's bookkeeping: Earth for the first, a site of its own for each
later one. -/
def site (n : ℕ) : Place := if n = 0 then .earth else .colony n

/-- The generation a site hosts. -/
def host : Place → Option ℕ
  | .earth => some 0
  | .colony 0 => none
  | .colony (n + 1) => some (n + 1)

/-- Each generation's site hosts it. -/
theorem host_site (n : ℕ) : host (site n) = some n := by
  cases n with
  | zero => rfl
  | succ k => simp [site, host]

/-- **The world of generations.** -/
abbrev worldG : World where
  Being := ℕ × Fin 3
  Entity := Empty
  kind b := kindG b.2
  substrate b := substrateG b.2
  place b := site b.1
  gen b := b.1
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := ∅
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := ℕ × Fin 3
  lineage b := b
  lives := fun b => by
    obtain ⟨n, i⟩ := b
    fin_cases i <;> simp [kindG, substrateG, Kind.Lives]
  entity_backed e := e.elim
  animal_sentient _ _ := trivial
  animal_not_party b hb := absurd hb (kindG_ne_animal b.2)
  earth_now b hb := by
    show site b.1 = .earth
    simp [site, show b.1 = 0 from hb]
  finite_upto T := ((Set.finite_Iic T).prod Set.finite_univ).subset fun b hb => ⟨hb, trivial⟩
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage L := (Set.finite_singleton L).subset fun _ hb => hb
  lineage_single _ _ h _ := h

/-- What a generation `m` takes, in all: its members' positive welfare. -/
noncomputable def totG (v : ℕ × Fin 3 → ℝ) (m : ℕ) : ℝ := ∑ i : Fin 3, max (v (m, i)) 0

/-- The environment's bookkeeping at a site: what its generation will take, until it has taken it. -/
noncomputable def envO (f : ℕ → ℝ) : Option ℕ → ℕ → ℝ
  | some m, n => if n ≤ m then f m else 0
  | none, _ => 0

/-- What is taken at a site: its generation's total, in its own generation. -/
noncomputable def useO (f : ℕ → ℝ) : Option ℕ → ℕ → ℝ
  | some m, n => if n = m then f m else 0
  | none, _ => 0

/-- The bookkeeping obeys E2. -/
theorem envO_step (f : ℕ → ℝ) (o : Option ℕ) (n : ℕ) : envO f o (n + 1) = envO f o n - useO f o n := by
  cases o with
  | none => simp [envO, useO]
  | some m =>
    simp only [envO, useO]
    split_ifs <;> first | (exfalso; omega) | simp

/-- The bookkeeping is never negative. -/
theorem envO_nonneg {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (o : Option ℕ) (n : ℕ) : 0 ≤ envO f o n := by
  cases o with
  | none => exact le_rfl
  | some m =>
    simp only [envO]
    split_ifs
    exacts [hf m, le_rfl]

/-- Nor is what is taken. -/
theorem useO_nonneg {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (o : Option ℕ) (n : ℕ) : 0 ≤ useO f o n := by
  cases o with
  | none => exact le_rfl
  | some m =>
    simp only [useO]
    split_ifs
    exacts [hf m, le_rfl]

/-- A generation's total is never negative. -/
theorem totG_nonneg (v : ℕ × Fin 3 → ℝ) (m : ℕ) : 0 ≤ totG v m :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- **The model builder over generations.** Laws `L`, the feasible ones `F`, welfare `w`; three equally likely states,
in state `s` the member `s` of every generation bad; welfare split into a share (its positive part) and a suffering (its
negative part). Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev mkG (L : Type) (F : Set L) (w : L → Fin 3 → ℕ × Fin 3 → ℝ) : Contract worldG where
  Law := L
  feasible := F
  State := Fin 3
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := b.2 = s
  bad_actor _ _ _ := trivial
  some_bad s := ⟨(0, s), rfl⟩
  some_good s := ⟨(0, s + 1), trivial, by show ¬ (s + 1 = s); fin_cases s <;> decide⟩
  bad_possible b _ := ⟨⟨b.2, rfl⟩, ⟨b.2 + 1, by
    show ¬ (b.2 = b.2 + 1)
    generalize b.2 = i
    fin_cases i <;> decide⟩⟩
  bad_chance_eq b b' _ _ := by
    obtain ⟨n, i⟩ := b
    obtain ⟨n', i'⟩ := b'
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases i <;> fin_cases i' <;> simp [Fin.sum_univ_three]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by
    have h : (worldG.finite_lineage L).toFinset = {L} := by
      ext x
      simp
    rw [h, Finset.sum_singleton]
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower b _ hb _ := absurd hb (kindG_ne_animal b.2)
  welfare := w
  suffering l s b := max (-w l s b) 0
  share l s b := max (w l s b) 0
  good _ x _ := x
  env l s p n := envO (totG (w l s)) (host p) n
  use l s p n := useO (totG (w l s)) (host p) n
  regen _ x := x
  suffering_nonneg _ _ _ := le_max_right _ _
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq l s b := (Kinds.pos_sub_neg (w l s b)).symm
  good_mono_share _ _ _ _ h := h
  good_mono_env _ _ := monotone_const
  use_nonneg l s p n := useO_nonneg (totG_nonneg _) _ _
  env_nonneg l s p n := envO_nonneg (totG_nonneg _) _ _
  env_step l s p n := envO_step _ _ _
  regen_mono _ _ _ h := h
  share_nonneg _ _ _ := le_max_right _ _
  budget l s p n g hg := by
    rcases g.eq_empty_or_nonempty with rfl | ⟨b0, hb0⟩
    · rw [Finset.sum_empty]
      exact useO_nonneg (totG_nonneg _) _ _
    · have hp : p = site n := by
        have h1 : site b0.1 = p := (hg b0 hb0).1
        have h2 : b0.1 = n := (hg b0 hb0).2
        rw [← h1, h2]
      subst hp
      show ∑ b ∈ g, max (w l s b) 0 ≤ useO (totG (w l s)) (host (site n)) n
      rw [host_site]
      simp only [useO, totG]
      calc ∑ b ∈ g, max (w l s b) 0 ≤ ∑ b ∈ Finset.univ.image (fun i : Fin 3 => (n, i)), max (w l s b) 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun b hb => Finset.mem_image.2 ⟨b.2, Finset.mem_univ _, Prod.ext (hg b hb).2.symm rfl⟩)
              (fun _ _ _ => le_max_right _ _)
        _ = ∑ i : Fin 3, max (w l s (n, i)) 0 :=
            Finset.sum_image fun x _ y _ h => by simpa using h
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := w l s b
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act l s b := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by
    have h : (0 : ℝ) < ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) := by norm_num
    simp only [Finset.filter_true]
    linarith
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ _ h := h.elim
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

variable {L : Type} {F : Set L} {w : L → Fin 3 → ℕ × Fin 3 → ℝ}

/-- **G3 holds in every model over generations**: each actor is bad in one state of three. -/
theorem mkG_badMinority : BadMinority (mkG L F w) := by
  refine ⟨fun b _ => ?_⟩
  show 2 * Contract.pBad (mkG L F w) b < ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ)
  unfold Contract.pBad
  rw [Finset.sum_filter]
  obtain ⟨n, i⟩ := b
  fin_cases i <;> simp <;> norm_num

/-- The first generation's three members. -/
def firstGen : Finset (ℕ × Fin 3) := Finset.univ.image fun i : Fin 3 => ((0 : ℕ), i)

/-- A being is of the first generation exactly when its generation is `0`. -/
theorem mem_firstGen {b : ℕ × Fin 3} : b ∈ firstGen ↔ b.1 = 0 := by
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    rfl
  · intro h
    exact Finset.mem_image.2 ⟨b.2, Finset.mem_univ _, Prod.ext h.symm rfl⟩

/-- One later being in each generation from the second on: the individual of generation `n + 1`. -/
def later (n : ℕ) : ℕ × Fin 3 := (n + 1, 0)

/-- Different generations' individuals are different beings. -/
theorem later_injective : Function.Injective later := fun a b h => by
  simpa [later] using congrArg Prod.fst h

/-- The later individuals are not of the first generation. -/
theorem later_not_first (n : ℕ) : later n ∉ firstGen := by
  rw [mem_firstGen]
  simp [later]

end Gens

/-! ## Three individuals and a dolphin, with G3, for every chance of the dolphin (from `Lex.Animals`) -/

namespace Animal3

/-- The beings: 0, 1, 2 individuals; 3 a dolphin. -/
abbrev B := Fin 4

/-- Their kinds. -/
def kindM : B → Kind := ![.human, .human, .human, .animal]

/-- The world: everyone on Earth, in a body, in the present generation; the individuals are parties and actors, the
dolphin neither. -/
abbrev world : World where
  Being := B
  Entity := Empty
  kind := kindM
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party b := b ≠ 3
  actor b := b ≠ 3
  members _ := ∅
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B
  lineage b := b
  lives b := by fin_cases b <;> simp [kindM, Kind.Lives]
  entity_backed e := e.elim
  animal_sentient _ _ := trivial
  animal_not_party b hb := by fin_cases b <;> simp_all [kindM]
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind b b' h := by rw [show b = b' from h]
  finite_lineage _ := Set.toFinite _
  lineage_single b b' h _ := h

/-- The chances behind the veil: 1 for each individual, `α` for the dolphin. -/
noncomputable def chanceM (α : ℝ) (b : B) : ℝ := if b = 3 then α else 1

/-- In state `s` the individual `s` is bad, and no other being. -/
def badM (s : Fin 3) (b : B) : Prop := b.val = s.val

/-- **The model builder.** Any laws `L` (all feasible); the dolphin's chance `α ∈ (0, 1)`; goods `γ ∈ [0, 1]`;
an environment `E ≥ 0` that every being enjoys; suffering `σ ≥ 0`; liberties `free`. Nobody consents (nothing below
turns on consent). -/
noncomputable abbrev con (L : Type) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (γ : L → Fin 3 → B → ℝ)
    (hγ0 : ∀ l s b, 0 ≤ γ l s b) (hγ1 : ∀ l s b, γ l s b ≤ 1) (E : L → Fin 3 → ℝ) (hE : ∀ l s, 0 ≤ E l s)
    (σ : L → Fin 3 → B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) (free : L → B → Prop) : Contract world where
  Law := L
  feasible := Set.univ
  State := Fin 3
  states := univ
  mem_states := mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := badM
  bad_actor s b h := by
    show b ≠ 3
    rintro rfl
    have := s.isLt
    simp [badM] at h
    omega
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
    · exact absurd rfl hb
  bad_chance_eq b b' hb hb' := by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp_all [badM, Fin.sum_univ_three]
  chance := chanceM α
  chance_pos b := by unfold chanceM; split_ifs <;> linarith
  standing := chanceM α
  standing_split L := by
    rw [show (world.finite_lineage L).toFinset = {L} by ext b; simp, Finset.sum_singleton]
  copies_equal b b' h := by rw [show b = b' from h]
  persons_equal b b' hb hb' := by
    fin_cases b <;> fin_cases b' <;> simp_all [kindM, chanceM]
  animal_lower b b' hb hb' := by
    fin_cases b <;> fin_cases b' <;> simp_all [kindM, chanceM]
  welfare l s b := γ l s b + E l s - σ l s b
  suffering := σ
  share := γ
  good _ x e := x + e
  env l s _ _ := E l s
  use _ _ _ _ := 4
  regen _ x := x + 4
  suffering_nonneg := hσ
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := rfl
  good_mono_share _ _ _ _ h := by simpa using h
  good_mono_env _ _ _ _ h := by simpa using h
  use_nonneg _ _ _ _ := by norm_num
  env_nonneg l s _ _ := hE l s
  env_step _ _ _ _ := by ring
  regen_mono _ _ _ h := by simpa using h
  share_nonneg := hγ0
  budget l s _ _ g _ := by
    calc ∑ b ∈ g, γ l s b ≤ ∑ _b ∈ g, (1 : ℝ) := Finset.sum_le_sum fun b _ => hγ1 l s b
      _ = g.card := by simp
      _ ≤ 4 := by
        have : g.card ≤ 4 := (Finset.card_le_univ g).trans (by simp)
        exact_mod_cast this
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := γ l s b + E l s - σ l s b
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
  free l b _ := free l b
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

/-- Every horizon includes every being of the model. -/
theorem upto_all (k : ℕ) : world.upto k = univ :=
  eq_univ_of_forall fun _ => world.mem_upto.2 (Nat.zero_le k)

/-- **G3 holds in every model built here**: each individual is bad in one state of three. -/
theorem badMinority {L : Type} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {γ : L → Fin 3 → B → ℝ}
    (hγ0 : ∀ l s b, 0 ≤ γ l s b) (hγ1 : ∀ l s b, γ l s b ≤ 1) {E : L → Fin 3 → ℝ} (hE : ∀ l s, 0 ≤ E l s)
    {σ : L → Fin 3 → B → ℝ} (hσ : ∀ l s b, 0 ≤ σ l s b) {free : L → B → Prop} :
    BadMinority (con L α hα0 hα1 γ hγ0 hγ1 E hE σ hσ free) := by
  refine ⟨fun b hb => ?_⟩
  have hb' : b ≠ 3 := hb
  have h1 : Contract.pBad (con L α hα0 hα1 γ hγ0 hγ1 E hE σ hσ free) b = 1 := by
    unfold Contract.pBad
    rw [Finset.sum_filter]
    fin_cases b <;> simp_all [badM, Fin.sum_univ_three]
  rw [h1]
  show (2 : ℝ) * 1 < ∑ _s ∈ (univ : Finset (Fin 3)), (1 : ℝ)
  simp
  norm_num

end Builder

/-! ### Stateless models: outcomes that do not depend on the state -/

/-- **A stateless model**: goods `g` and suffering `sf` depend on the law and the being only; no environment. -/
noncomputable abbrev sl (L : Type) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (g : L → B → ℝ) (hg0 : ∀ l b, 0 ≤ g l b)
    (hg1 : ∀ l b, g l b ≤ 1) (sf : L → B → ℝ) (hsf : ∀ l b, 0 ≤ sf l b) : Contract world :=
  con L α hα0 hα1 (fun l _ b => g l b) (fun l _ b => hg0 l b) (fun l _ b => hg1 l b) (fun _ _ => 0)
    (fun _ _ => le_rfl) (fun l _ b => sf l b) (fun l _ b => hsf l b) (fun _ _ => True)

/-- What a stateless profile `w` is worth to the chooser `φ` in one state: the three individuals at chance 1 and the
dolphin at `α`. -/
noncomputable def val (α : ℝ) (φ : ℝ → ℝ) (w : B → ℝ) : ℝ := φ (w 0) + φ (w 1) + φ (w 2) + α * φ (w 3)

section Stateless

variable {L : Type} {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1} {g : L → B → ℝ} {hg0 : ∀ l b, 0 ≤ g l b}
  {hg1 : ∀ l b, g l b ≤ 1} {sf : L → B → ℝ} {hsf : ∀ l b, 0 ≤ sf l b}

/-- Welfare in a stateless model. -/
theorem sl_welfare (l : L) (s : Fin 3) (b : B) :
    (sl L α hα0 hα1 g hg0 hg1 sf hsf).welfare l s b = g l b - sf l b := by
  show g l b + 0 - sf l b = g l b - sf l b
  ring

/-- A law's worth in a stateless model: three states, each worth `val`. -/
theorem sl_value (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (sl L α hα0 hα1 g hg0 hg1 sf hsf).value T φ l = 3 * val α φ (fun b => g l b - sf l b) := by
  unfold Contract.value
  rw [upto_all]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three]
  simp [val, chanceM]
  ring

/-- **Justified in a stateless model**: a law that, against each other law, some chooser strictly prefers. -/
theorem sl_justified {l : L}
    (h : ∀ l', l' ≠ l → ∃ φ, Chooser φ ∧ val α φ (fun b => g l' b - sf l' b) < val α φ (fun b => g l b - sf l b)) :
    (sl L α hα0 hα1 g hg0 hg1 sf hsf).Justified l := by
  refine ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩
  by_cases hl : l' = l
  · rw [hl] at hsup
    exact Contract.superior_irrefl _ hsup
  · obtain ⟨φ, hφ, hlt⟩ := h l' hl
    exact Contract.not_superior_of_lt hφ
      (Filter.Eventually.of_forall fun T => by rw [sl_value, sl_value]; linarith) hsup

/-- Expected suffering in a stateless model. -/
theorem sl_expSuffering (l : L) (b : B) :
    Contract.expSuffering (sl L α hα0 hα1 g hg0 hg1 sf hsf) l b = 3 * sf l b := by
  unfold Contract.expSuffering
  show ∑ s ∈ (univ : Finset (Fin 3)), (1 : ℝ) * sf l b = 3 * sf l b
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

/-- Expected welfare in a stateless model. -/
theorem sl_expWelfare (l : L) (b : B) :
    (sl L α hα0 hα1 g hg0 hg1 sf hsf).expWelfare l b = 3 * (g l b - sf l b) := by
  unfold Contract.expWelfare
  show ∑ s ∈ (univ : Finset (Fin 3)), (1 : ℝ) * (g l b + 0 - sf l b) = 3 * (g l b - sf l b)
  simp only [add_zero, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]

/-- **Step 0 in a stateless model**: a law protects ex ante exactly when, whenever another law would spare a being
some suffering, that being is no better off under it, or some being suffers under it at least as much. -/
theorem sl_protects_iff (l : L) :
    Contract.ProtectsExAnte (sl L α hα0 hα1 g hg0 hg1 sf hsf) l ↔
      ∀ b l', sf l' b < sf l b → g l' b - sf l' b ≤ g l b - sf l b ∨
        (sf l b ≤ sf l' 0 ∨ sf l b ≤ sf l' 1 ∨ sf l b ≤ sf l' 2 ∨ sf l b ≤ sf l' 3) := by
  have hex : ∀ l' b, (∃ b', Contract.expSuffering (sl L α hα0 hα1 g hg0 hg1 sf hsf) l b ≤
      Contract.expSuffering (sl L α hα0 hα1 g hg0 hg1 sf hsf) l' b') ↔
      (sf l b ≤ sf l' 0 ∨ sf l b ≤ sf l' 1 ∨ sf l b ≤ sf l' 2 ∨ sf l b ≤ sf l' 3) := by
    intro l' b
    simp only [sl_expSuffering]
    constructor
    · rintro ⟨b', hb'⟩
      have : sf l b ≤ sf l' b' := by linarith
      fin_cases b' <;> simp_all
    · rintro (h | h | h | h)
      · exact ⟨0, by linarith⟩
      · exact ⟨1, by linarith⟩
      · exact ⟨2, by linarith⟩
      · exact ⟨3, by linarith⟩
  constructor
  · intro h b l' hlt
    rcases h 0 b l' (Set.mem_univ _) hlt with hc | hw | hs
    · exact hc.elim
    · left
      rw [sl_expWelfare, sl_expWelfare] at hw
      linarith
    · right
      exact (hex l' b).1 hs
  · intro h s b l' _ hlt
    rcases h b l' hlt with hw | hs
    · right; left
      rw [sl_expWelfare, sl_expWelfare]
      linarith
    · right; right
      exact (hex l' b).2 hs

/-- In a stateless model a law under which nobody suffers protects ex ante. -/
theorem sl_protects_of_zero {l : L} (h : ∀ b, sf l b = 0) :
    Contract.ProtectsExAnte (sl L α hα0 hα1 g hg0 hg1 sf hsf) l := by
  rw [sl_protects_iff]
  intro b l' hlt
  rw [h b] at hlt
  exact absurd hlt (not_lt.2 (hsf l' b))

/-- **The cascade of a stateless model with one protecting law**: if `l₀` is justified and protects ex
ante and every other law fails to protect, the cascade admits exactly `l₀`, whatever the institutions and floor. -/
theorem sl_cascade_eq [Finite L] {l₀ : L} (hj : (sl L α hα0 hα1 g hg0 hg1 sf hsf).Justified l₀)
    (hp : Contract.ProtectsExAnte (sl L α hα0 hα1 g hg0 hg1 sf hsf) l₀)
    (hn : ∀ l, l ≠ l₀ → ¬ Contract.ProtectsExAnte (sl L α hα0 hα1 g hg0 hg1 sf hsf) l)
    (I : Institutions (sl L α hα0 hα1 g hg0 hg1 sf hsf)) (t : ℝ) :
    Contract.Cascade (sl L α hα0 hα1 g hg0 hg1 sf hsf) I t = {l₀} := by
  have hsub : ∀ l, l ∈ Contract.Cascade (sl L α hα0 hα1 g hg0 hg1 sf hsf) I t → l = l₀ := by
    intro l hl
    by_contra hne
    exact hn l hne (Contract.cascade_suffering ⟨l₀, hj, hp⟩ hl)
  obtain ⟨l, hl⟩ := Contract.cascade_nonempty I t (Set.toFinite (Set.univ : Set L)) ⟨l₀, Set.mem_univ _⟩
  ext l'
  constructor
  · intro h; exact hsub l' h
  · intro h
    rw [Set.mem_singleton_iff] at h
    rw [h, ← hsub l hl]
    exact hl

end Stateless


/-- **G3 holds in every stateless model.** -/
theorem sl_badMinority {L : Type} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {g : L → B → ℝ} (hg0 : ∀ l b, 0 ≤ g l b)
    (hg1 : ∀ l b, g l b ≤ 1) {sf : L → B → ℝ} (hsf : ∀ l b, 0 ≤ sf l b) :
    BadMinority (sl L α hα0 hα1 g hg0 hg1 sf hsf) :=
  badMinority hα0 hα1 (fun l _ b => hg0 l b) (fun l _ b => hg1 l b) (fun _ _ => le_rfl) (fun l _ b => hsf l b)

end Animal3

/-! ## Three persons with two offices (from `Lex.Policing`) -/

section Offices

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-- **The three-person model with two offices**: `mk3` with the offices `false` (the police) and `true` (a judge),
one act (a search), coercive; each office checks the other (appeal, removal); under the law `false` a search needs
only the police office, under the law `true` it needs both (a warrant). -/
noncomputable abbrev mkO (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) : Contract (pers 3 kd hna) :=
  { mk3 (kd := kd) (hna := hna) Unit Bool Unit w (fun _ _ _ => ()) (fun _ _ => True) with
    Office := Bool
    Act := Unit
    coercive := fun _ => True
    checks := fun _ o' o => o' ≠ o
    needs := fun l _ => if l then Set.univ else {false} }

/-- The holders: person 0 holds the police office, person 1 the judge's. -/
def holderO (o : Bool) : Fin 3 := if o then 1 else 0

/-- In the model with offices the welfare is the table's. -/
theorem mkO_welfare (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) :
    (mkO (kd := kd) (hna := hna) w).welfare l s b = w l s b := rfl

/-- In the model with offices the person `b` is bad in the state `s` when `s` names it. -/
theorem mkO_bad (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) (s : Fin 3 × Unit) (b : Fin 3) :
    (mkO (kd := kd) (hna := hna) w).bad s b ↔ b = s.1 := Iff.rfl

/-- In the model with offices a law's worth to a chooser is its valuation summed over the states and persons. -/
theorem mkO_value (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) (T : ℕ) (φ : ℝ → ℝ) (l : Bool) :
    (mkO (kd := kd) (hna := hna) w).value T φ l = ∑ s : Fin 3 × Unit, (φ (w l s 0) + φ (w l s 1) + φ (w l s 2)) :=
  mk3_value (kd := kd) (hna := hna) w (fun _ _ _ => ()) (fun _ _ => True) T φ l

/-- G3 in the model with offices. -/
theorem mkO_badMinority (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) : BadMinority (mkO (kd := kd) (hna := hna) w) :=
  ⟨fun b hb => (mk3_badMinority (kd := kd) (hna := hna) (X := Unit) w (fun _ _ _ => ()) (fun _ _ => True)).lt_half b hb⟩

/-- With two laws, a law is justified exactly when the other is not superior to it. -/
theorem mkO_justified_iff (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) (l : Bool) :
    (mkO (kd := kd) (hna := hna) w).Justified l ↔ ¬ (mkO (kd := kd) (hna := hna) w).Superior (!l) l := by
  constructor
  · intro h
    exact h.2 _ (Set.mem_univ _)
  · intro h
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l <;> cases l'
    · exact Contract.superior_irrefl _
    · exact h
    · exact h
    · exact Contract.superior_irrefl _

/-- Every being is its own controller. -/
def ctrlO (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) : Control (mkO (kd := kd) (hna := hna) w) where
  owner h := Sum.elim id (fun _ => 0) h
  owner_member _ := Set.mem_univ _

/-- The judge and the officer are under different control. -/
theorem mkO_holders_differ (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) (o : Bool) :
    ¬ (ctrlO (kd := kd) (hna := hna) w).Same (holderO (!o)) (holderO o) := by
  cases o <;> simp [Control.Same, ctrlO, holderO]

end Offices

/-! ## Institutions, liberties and consent in three-person models (from `Lex.Defences`) -/

section Inst3

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}


/-- In a three-person model the beings' welfare is the table's. -/
theorem mk3_welfare {X : Type} [Fintype X] [Nonempty X] {L A : Type} (w : L → Fin 3 × X → Fin 3 → ℝ)
    (act : L → Fin 3 × X → Fin 3 → A) (fr : L → Fin 3 → Prop) (l : L) (s : Fin 3 × X) (b : Fin 3) :
    (mk3 (kd := kd) (hna := hna) X L A w act fr).welfare l s b = w l s b := rfl

/-- **The institutions of a three-person model**, given its liberties: one office held by person 0, one level that
decides every task, one announced rule, every being its own controller. -/
noncomputable def mk3Inst {X : Type} [Fintype X] [Nonempty X] {L A : Type} {w : L → Fin 3 × X → Fin 3 → ℝ}
    {act : L → Fin 3 × X → Fin 3 → A} {fr : L → Fin 3 → Prop}
    (Lb : Liberties (mk3 (kd := kd) (hna := hna) X L A w act fr)) :
    Institutions (mk3 (kd := kd) (hna := hna) X L A w act fr) :=
  { Lb with
    holder := fun _ => 0
    holder_actor := fun _ => trivial
    move := fun l _ _ => l
    move_assigned := fun _ _ _ => rfl
    can := fun _ _ => True
    seat := fun _ => .earth
    Ann := Unit
    ann := fun _ => ()
    owner := fun _ => 0
    owner_member := fun _ => trivial }

/-- **The liberties of a two-law model in which the law `true` frees every liberty**: the lift of any curtailment is the
law `true`; `compt` says who can judge its own good in which state. -/
def mk3LibT {X : Type} [Fintype X] [Nonempty X] {A : Type} {w : Bool → Fin 3 × X → Fin 3 → ℝ}
    {act : Bool → Fin 3 × X → Fin 3 → A} {fr : Bool → Fin 3 → Prop} (hfr : ∀ b, fr true b)
    (compt : Fin 3 × X → Fin 3 → Prop) : Liberties (mk3 (kd := kd) (hna := hna) X Bool A w act fr) where
  lift _ _ _ := true
  isLift := ⟨fun _ b _ => hfr b, fun _ _ _ c _ _ => hfr c⟩
  competent := compt

/-- **The three-person builder in which consent can be given** (for `Lex.Defences`). As `mk3`, with the
persons' consent given by `cons` (every person is a party, so each may consent): P5's consent clause can be exercised.
-/
noncomputable abbrev mk3C (X : Type) [Fintype X] [Nonempty X] (L A : Type) (w : L → Fin 3 × X → Fin 3 → ℝ)
    (act : L → Fin 3 × X → Fin 3 → A) (fr : L → Fin 3 → Prop) (cons : L → Fin 3 × X → Fin 3 → Prop) :
    Contract (pers 3 kd hna) :=
  { mk3 (kd := kd) (hna := hna) X L A w act fr with
    consents := cons
    consents_party := fun _ _ _ _ => trivial }

variable {X : Type} [Fintype X] [Nonempty X] {L A : Type}

/-- In the builder with consent, a person consents exactly where `cons` says. -/
theorem mk3C_consents (w : L → Fin 3 × X → Fin 3 → ℝ) (act : L → Fin 3 × X → Fin 3 → A) (fr : L → Fin 3 → Prop)
    (cons : L → Fin 3 × X → Fin 3 → Prop) (l : L) (s : Fin 3 × X) (b : Fin 3) :
    (mk3C (kd := kd) (hna := hna) X L A w act fr cons).consents l s b ↔ cons l s b := Iff.rfl

/-- Consent changes no being's welfare: a law's worth is as in `mk3`. -/
theorem mk3C_value (w : L → Fin 3 × X → Fin 3 → ℝ) (act : L → Fin 3 × X → Fin 3 → A) (fr : L → Fin 3 → Prop)
    (cons : L → Fin 3 × X → Fin 3 → Prop) (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk3C (kd := kd) (hna := hna) X L A w act fr cons).value T φ l =
      ∑ s : Fin 3 × X, (φ (w l s 0) + φ (w l s 1) + φ (w l s 2)) :=
  mk3_value (kd := kd) (hna := hna) w act fr T φ l

/-- G3 in the builder with consent. -/
theorem mk3C_badMinority (w : L → Fin 3 × X → Fin 3 → ℝ) (act : L → Fin 3 × X → Fin 3 → A) (fr : L → Fin 3 → Prop)
    (cons : L → Fin 3 × X → Fin 3 → Prop) : BadMinority (mk3C (kd := kd) (hna := hna) X L A w act fr cons) :=
  ⟨fun b hb => (mk3_badMinority (kd := kd) (hna := hna) w act fr).lt_half b hb⟩

end Inst3

end Lex.Worlds

/-! # Model builders, continued

Builders the modules wrote for themselves, each moved here once (the modules keep deprecated aliases):
- `Tab3` (from `Lex.Treaties`; also used by `Lex.Peace`): three individuals, one bad per state, any laws, welfare from
  a table of nonpositive values; `justified_bool` for two laws.
- `Sym3` (from `Lex.TortsII`): three individuals, one bad per state, two laws, welfare the same in every state.
- `Two3` (from `Lex.Administration` and `Lex.Cyberspace`): `mk3` with two laws, its verdicts; with territorial levels
  (`mkJ`, Cyberspace's premise J; the second work-around after Policing's offices, `mkO`); and the transfer model
  (`mkT`, `mkT_transfers`: the core's transfers premise holds, whatever the base).
- `Four` (from `Lex.HumanRights`): four individuals, one bad per state, two laws with liberties.
- `Space4` (from `Lex.Space`; also used by `Lex.PropertyII`): two present individuals, a later one and a colonist, four
  states, one bad actor per state, levels for the colony, Earth and the interplanetary level.
Lex.Space's endless world (`lineC`, over `Environment.earthWorld`) moved to `Lex.Environment`.
-/

namespace Lex.Worlds

/-! ## A two-law model from a welfare table (from `Lex.Treaties`) -/

namespace Tab3

/-- **The model builder.** Three individuals, state `s` the one in which being `s` is bad, laws `L`, and welfare
`w l s b ≤ 0` (it enters as minus a suffering). -/
noncomputable abbrev mk3 (L : Type) (w : L → Fin 3 → Fin 3 → ℝ) (hw : ∀ l s b, w l s b ≤ 0) :
    Contract (Worlds.humans 3) :=
  buildOneBad (n := 3) (by norm_num) L Unit (fun l s b => -w l s b) (fun l s b => by linarith [hw l s b])
    (fun _ _ _ => ()) (fun l s b _ => -(-w l s b) + 0) (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ _ => le_rfl)

variable {L : Type} {w : L → Fin 3 → Fin 3 → ℝ} {hw : ∀ l s b, w l s b ≤ 0}

/-- The welfare of the model is the table. -/
theorem welfare_mk3 (l : L) (s b : Fin 3) : (mk3 L w hw).welfare l s b = w l s b := neg_neg _

/-- Being `b` is bad in state `s` exactly when `b = s`. -/
theorem bad_mk3 (s b : Fin 3) : (mk3 L w hw).bad s b ↔ b = s := Iff.rfl

/-- Every individual has chance 1. -/
theorem chance_mk3 (b : Fin 3) : (mk3 L w hw).chance b = 1 := rfl

/-- Every state has weight 1. -/
theorem prob_mk3 (s : Fin 3) : (mk3 L w hw).prob s = 1 := rfl

/-- **G3 holds**: three actors, each bad with chance one third. -/
theorem badMinority_mk3 : BadMinority (mk3 L w hw) := oneBad_badMinority (by norm_num) le_rfl

/-- The total weight of the states is 3. -/
theorem mass_mk3 : Contract.mass (mk3 L w hw) = 3 := by
  show ∑ _s : Fin 3, (1 : ℝ) = 3
  simp

/-- What a law is worth to a chooser in the model: the sum of its table's values. -/
theorem value_mk3 (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk3 L w hw).value T φ l = ∑ s : Fin 3, ∑ b : Fin 3, φ (w l s b) := by
  unfold Contract.value
  rw [upto_humans]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  rw [welfare_mk3, prob_mk3, chance_mk3, one_mul, one_mul]

/-- **A law is justified in a two-law model** if some chooser strictly prefers it to the other law. -/
theorem justified_bool {w : Bool → Fin 3 → Fin 3 → ℝ} {hw : ∀ l s b, w l s b ≤ 0} {l : Bool} {φ : ℝ → ℝ}
    (hφ : Chooser φ) (h : ∑ s : Fin 3, ∑ b : Fin 3, φ (w (!l) s b) < ∑ s : Fin 3, ∑ b : Fin 3, φ (w l s b)) :
    (mk3 Bool w hw).Justified l := by
  refine ⟨Set.mem_univ _, fun l' _ hs => ?_⟩
  by_cases e : l' = l
  · subst e
    exact Contract.superior_irrefl _ hs
  · have e' : l' = !l := by cases l <;> cases l' <;> simp_all
    subst e'
    exact Contract.not_superior_of_lt hφ (Filter.Eventually.of_forall fun T => by
      rw [value_mk3, value_mk3]; exact h) hs

end Tab3

/-! ## A two-law model with state-independent welfare (from `Lex.TortsII`) -/

namespace Sym3

/-- **The model builder of Lex.TortsII**: three individuals, one bad actor per state (`Worlds.buildOneBad`), two laws
(`true` and `false`), the welfare `-σ l b` in every state, no conduct to choose (`Unit`), no malice. Every axiom of
`Lex.Axioms` holds. -/
noncomputable abbrev mk (σ : Bool → Fin 3 → ℝ) (hσ : ∀ l b, 0 ≤ σ l b) : Contract (humans 3) :=
  buildOneBad (n := 3) (by norm_num) Bool Unit (fun l _ b => σ l b) (fun l _ b => hσ l b) (fun _ _ _ => ())
    (fun l _ b _ => -σ l b) (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => by simp)
    (fun _ _ _ _ => le_rfl)

/-- **G3 holds in these models**: three actors, each bad with chance one third. -/
theorem badMinority_mk (σ : Bool → Fin 3 → ℝ) (hσ : ∀ l b, 0 ≤ σ l b) : BadMinority (mk σ hσ) :=
  oneBad_badMinority (by norm_num) le_rfl

/-- What a law is worth to a chooser in these models: every state and every being has weight one. -/
theorem value_mk (σ : Bool → Fin 3 → ℝ) (hσ : ∀ l b, 0 ≤ σ l b) (T : ℕ) (φ : ℝ → ℝ) (l : Bool) :
    (mk σ hσ).value T φ l = 3 * (φ (-σ l 0) + φ (-σ l 1) + φ (-σ l 2)) := by
  simp [Contract.value, upto_humans, Fin.sum_univ_three]
  ring

/-- In a two-law model, a law superior to the other is justified. -/
theorem justified_of_superior {σ : Bool → Fin 3 → ℝ} {hσ : ∀ l b, 0 ≤ σ l b} {l : Bool}
    (h : (mk σ hσ).Superior l (!l)) : (mk σ hσ).Justified l := by
  refine ⟨Set.mem_univ _, fun l' _ hs => ?_⟩
  cases l <;> cases l' <;> first | exact Contract.superior_irrefl _ hs | exact Contract.superior_asymm h hs

/-- A law superior to another in a two-law model, from the three welfare levels: every chooser weakly prefers the
first law's sum, the utilitarian strictly. -/
theorem superior_mk {σ : Bool → Fin 3 → ℝ} {hσ : ∀ l b, 0 ≤ σ l b} {l l' : Bool}
    (h : ∀ φ, Chooser φ → φ (-σ l' 0) + φ (-σ l' 1) + φ (-σ l' 2) ≤ φ (-σ l 0) + φ (-σ l 1) + φ (-σ l 2))
    (hid : -σ l' 0 + -σ l' 1 + -σ l' 2 < -σ l 0 + -σ l 1 + -σ l 2) : (mk σ hσ).Superior l l' := by
  refine ⟨fun φ hφ => Filter.Eventually.of_forall fun T => ?_, id, chooser_id,
    Filter.Eventually.of_forall fun T => ?_⟩
  · rw [value_mk, value_mk]
    linarith [h φ hφ]
  · rw [value_mk, value_mk]
    simp only [id]
    linarith

end Sym3

/-! ## Two laws over `mk3`; territorial levels; transfers (from `Lex.Administration` and `Lex.Cyberspace`) -/

namespace Two3

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-- **The two-law model** with the welfare table `w`: `mk3` with one state per bad person. -/
noncomputable abbrev M (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) : Contract (pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit Bool Unit w (fun _ _ _ => ()) (fun _ _ => True)

/-- G3 holds in the two-law model. -/
theorem M_badMinority (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) : BadMinority (M (kd := kd) (hna := hna) w) :=
  mk3_badMinority _ _ _

/-- With two laws, a law is justified exactly when the other is not superior to it. -/
theorem M_justified_iff (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) (l : Bool) :
    (M (kd := kd) (hna := hna) w).Justified l ↔ ¬ (M (kd := kd) (hna := hna) w).Superior (!l) l :=
  mk3_justified_iff _ _ _ l

/-- A law's worth to a chooser in the two-law model: its valuation summed over the states and the three persons. -/
theorem M_value (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) (T : ℕ) (φ : ℝ → ℝ) (l : Bool) :
    (M (kd := kd) (hna := hna) w).value T φ l = ∑ s : Fin 3 × Unit, (φ (w l s 0) + φ (w l s 1) + φ (w l s 2)) :=
  mk3_value _ _ _ T φ l

/-- The states of the two-law model weigh 3 in all. -/
theorem M_mass (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) : (M (kd := kd) (hna := hna) w).mass = 3 := by
  change ∑ _s : Fin 3 × Unit, (1 : ℝ) = 3
  simp

open Classical in
/-- Each person is bad in one state of the three. -/
theorem M_pBad (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) (o : Fin 3) : Contract.pBad (M (kd := kd) (hna := hna) w) o = 1 := by
  change ∑ s ∈ univ.filter (badJ · o), (1 : ℝ) = 1
  rw [Finset.sum_const, card_badJ]
  simp

/-- A sum over the three states of the two-law model, written out. -/
theorem sum_states (f : Fin 3 × Unit → ℝ) : ∑ s, f s = f (0, ()) + f (1, ()) + f (2, ()) := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_three]

/-- Person 0 is not person 1 or 2. -/
theorem disj0_12 : Disjoint ({0} : Finset (Fin 3)) {1, 2} := by decide

/-- Person 0 is not person 2. -/
theorem disj0_2 : Disjoint ({0} : Finset (Fin 3)) {2} := by decide

/-- A two-law verdict from a superiority: the superior law is justified and the other is not. -/
theorem M_verdict {w : Bool → Fin 3 × Unit → Fin 3 → ℝ} {l : Bool}
    (h : (M (kd := kd) (hna := hna) w).Superior l (!l)) :
    (M (kd := kd) (hna := hna) w).Justified l ∧ ¬ (M (kd := kd) (hna := hna) w).Justified (!l) := by
  refine ⟨(M_justified_iff w l).2 (Contract.superior_asymm h), fun hj => ?_⟩
  have := (M_justified_iff w (!l)).1 hj
  rw [Bool.not_not] at this
  exact this h

section Explicit

variable (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal)

/-- **Model J (`Lex.Cyberspace`).** The three-person model with two territorial polities: polity `true` holds the sites of persons 0 and
1, polity `false` the site of person 2; each polity's level reaches the persons whose body or hardware is in its
territory. -/
noncomputable abbrev mkJ (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) : Contract (pers 3 kd hna) :=
  { mk3 (kd := kd) (hna := hna) Unit Bool Unit w (fun _ _ _ => ()) (fun _ _ => True) with
    Level := Bool
    Task := Unit
    smaller := fun _ _ => False
    scope := fun j => if j then {0, 1} else {2}
    affected := fun _ => ∅
    able := fun _ _ => True
    assigned := fun _ _ => true
    smaller_scope := fun _ _ h => h.elim
    smaller_irrefl := fun _ h => h
    able_scope := fun _ _ _ => Set.empty_subset _ }

/-- G3 in model J. -/
theorem mkJ_badMinority (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) : BadMinority (mkJ kd hna w) :=
  ⟨fun b hb => (mk3_badMinority (kd := kd) (hna := hna) (X := Unit) w (fun _ _ _ => ()) (fun _ _ => True)).lt_half b hb⟩

/-- The laws of the transfer models: a base law and a scheme of transfers. -/
abbrev TLaw := Bool × (Fin 3 × Unit → Fin 3 → ℝ)

/-- Welfare in the transfer models: the base, plus each person's transfer less the mean transfer, so every scheme is
budget-balanced. -/
noncomputable def tw (base : Bool → Fin 3 × Unit → Fin 3 → ℝ) (l : TLaw) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  base l.1 s b + (l.2 s b - (∑ c, l.2 s c) / 3)

/-- **The transfer model** over a base. -/
noncomputable abbrev mkT (base : Bool → Fin 3 × Unit → Fin 3 → ℝ) : Contract (pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit TLaw Unit (tw base) (fun _ _ _ => ()) (fun _ _ => True)

/-- **The core's transfers premise holds in the transfer model** for the three persons, whatever the base. -/
theorem mkT_transfers (base : Bool → Fin 3 × Unit → Fin 3 → ℝ) :
    Contract.Transfers (mkT kd hna base) Finset.univ := by
  intro l' _ τ hτ
  refine ⟨(l'.1, fun s b => l'.2 s b + τ s b), Set.mem_univ _, fun s b => ?_⟩
  have hs : ∑ c, τ s c = 0 := hτ s
  rw [ite_eq_left (Finset.mem_univ b)]
  show tw base (l'.1, fun s b => l'.2 s b + τ s b) s b = tw base l' s b + τ s b
  simp only [tw, Finset.sum_add_distrib, hs]
  ring

end Explicit

end Two3

/-! ## Four individuals, one bad per state, with liberties (from `Lex.HumanRights`) -/

namespace Four

/-- **The models' contract.** Four individuals; the states are the actors, one bad actor per state, each of weight 1
(so every actor is bad with chance 1/4: G3); two laws, `false` and `true`; welfare given by the table `w` and the
liberties by `fr`. Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev mk (w : Bool → Fin 4 → Fin 4 → ℝ) (fr : Bool → Fin 4 → Unit → Prop) :
    Contract (humans 4) where
  Law := Bool
  feasible := Set.univ
  State := Fin 4
  states := univ
  mem_states := mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := oneBad 4
  bad_actor _ _ _ := trivial
  some_bad := oneBad_some_bad
  some_good s := (oneBad_some_good (by norm_num) s).imp fun _ hb => ⟨trivial, hb⟩
  bad_possible b _ := oneBad_possible (by norm_num) b
  bad_chance_eq b b' _ _ := oneBad_chance_eq b b'
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_one]
    exact Finset.card_eq_one.2 ⟨L, by ext; simp⟩
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower _ _ h _ := by cases h
  welfare l s b := w l s b
  suffering l s b := max (-(w l s b)) 0
  share l s b := max (w l s b) 0
  good _ x _ := x
  env l s _ _ := ∑ c : Fin 4, max (w l s c) 0
  use l s _ _ := ∑ c : Fin 4, max (w l s c) 0
  regen _ x := 2 * x
  suffering_nonneg _ _ _ := le_max_right _ _
  suffering_sentient _ _ _ h := (h trivial).elim
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq l s b := (max_zero_sub_eq_self (w l s b)).symm
  good_mono_share _ _ _ _ h := h
  good_mono_env _ _ _ _ _ := le_rfl
  use_nonneg _ _ _ _ := Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_nonneg _ _ _ _ := Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_step _ _ _ _ := by ring
  regen_mono _ a b h := by show 2 * a ≤ 2 * b; linarith
  share_nonneg _ _ _ := le_max_right _ _
  budget _ _ _ _ g _ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ g) fun _ _ _ => le_max_right _ _
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := w l s b
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by
    simp only [Finset.filter_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  holds _ _ _ := True
  free := fr
  Measure := Empty
  inForce _ _ := False
  without _ m := m.elim
  without_feasible _ m _ _ := m.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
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

variable {w : Bool → Fin 4 → Fin 4 → ℝ} {fr : Bool → Fin 4 → Unit → Prop}

/-- In the models every actor is bad with chance 1 out of a total weight 4. -/
theorem mk_pBad (b : Fin 4) : Contract.pBad (mk w fr) b = 1 := by
  unfold Contract.pBad
  rw [Finset.sum_const, card_oneBad]
  simp

/-- **G3 holds in every model**: bad actors are a minority. -/
theorem mk_badMinority : BadMinority (mk w fr) :=
  ⟨fun b _ => by
    rw [mk_pBad]
    show (2 : ℝ) * 1 < ∑ _s : Fin 4, (1 : ℝ)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num⟩

/-- Over every horizon the veil reaches all four individuals. -/
theorem mk_upto (T : ℕ) : (humans 4).upto T = univ := upto_humans 4 T

/-- A being's expected welfare in the models: four times its (state-independent) welfare when the table does not
depend on the state. -/
theorem mk_expWelfare {w : Bool → Fin 4 → Fin 4 → ℝ} (hw : ∀ l s b, w l s b = w l 0 b) (l : Bool) (b : Fin 4) :
    (mk w fr).expWelfare l b = 4 * w l 0 b := by
  unfold Contract.expWelfare
  show ∑ s : Fin 4, (1 : ℝ) * w l s b = 4 * w l 0 b
  simp only [one_mul, hw l _ b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

end Four

/-! ## Two present individuals, a later one and a colonist (from `Lex.Space`) -/

namespace Space4

/-- The four beings of the models. -/
abbrev B4 := Fin 4

/-- Where they are: 0, 1 and 2 on Earth, 3 in a colony (on Mars, say). -/
def placeS : B4 → Place := ![.earth, .earth, .earth, .colony 0]

/-- Their generations: 0 and 1 of the present one, 2 and 3 of the next. -/
def genS : B4 → ℕ := ![0, 0, 1, 1]

/-- **The models' world**: four individuals in bodies, all actors and parties; 0 and 1 of the present generation on
Earth, 2 of the next generation on Earth, 3 of the next generation in a colony. One legal entity, with 0 behind it.
Every world axiom holds (W5: the present generation is on Earth). -/
abbrev sw : World where
  Being := B4
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place := placeS
  gen := genS
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := {0}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B4
  lineage b := b
  lives := fun _ => by simp [Kind.Lives]
  entity_backed := fun _ => ⟨0, by simp⟩
  animal_sentient := fun _ h => by cases h
  animal_not_party := fun _ h => by cases h
  earth_now := fun b hb => by fin_cases b <;> simp_all [genS, placeS]
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun _ _ _ => rfl
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

/-- The levels' reach: level 0 is the colony's (it reaches the colonist), level 1 Earth's (the beings on Earth),
level 2 the interplanetary level (everyone). -/
def scopeS : Fin 3 → Set B4 := ![{3}, {0, 1, 2}, Set.univ]

/-- The tasks: 0 a task arising in the colony (it affects the colonist), 1 a task arising on Earth, 2 a task shared
by both bodies. -/
def affectedS : Fin 3 → Set B4 := ![{3}, {0, 1, 2}, Set.univ]

/-- **A contract over the models' world for any welfare table** `w` (law, state, being) and any assignment `asg` of
the three tasks to the three levels. Four equally likely states; in state `s` the being `s` is bad, and no other
(`Worlds.oneBad 4`), so each actor is bad with chance `1/4` (G1, G2, G3). Welfare is split into a share (its positive
part) and a suffering (its negative part), so every resource axiom holds for welfare of any size (the pattern of
`CostBenefit.Models.econS`). Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev spaceC (L : Type) (F : Set L) (w : L → Fin 4 → B4 → ℝ) (asg : L → Fin 3 → Fin 3) :
    Contract sw where
  Law := L
  feasible := F
  State := Fin 4
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := Worlds.oneBad 4
  bad_actor _ _ _ := trivial
  some_bad := Worlds.oneBad_some_bad
  some_good s := (Worlds.oneBad_some_good (by norm_num) s).imp fun _ hb => ⟨trivial, hb⟩
  bad_possible b _ := Worlds.oneBad_possible (by norm_num) b
  bad_chance_eq b b' _ _ := Worlds.oneBad_chance_eq b b'
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split := fun L => by simp
  copies_equal := fun _ _ _ => rfl
  persons_equal := fun _ _ _ _ => rfl
  animal_lower := fun _ _ h _ => by cases h
  welfare l s b := w l s b
  suffering l s b := max (-w l s b) 0
  share l s b := max (w l s b) 0
  good _ x _ := x
  env l s _ _ := ∑ b, max (w l s b) 0
  use l s _ _ := ∑ b, max (w l s b) 0
  regen _ x := 2 * x
  suffering_nonneg := fun _ _ _ => le_max_right _ _
  suffering_sentient := fun _ _ _ h => absurd trivial h
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun l s b => (max_zero_sub_max_neg_zero_eq_self (w l s b)).symm
  good_mono_share := fun _ _ _ _ h => h
  good_mono_env := fun _ _ => monotone_const
  use_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_step := fun _ _ _ _ => by ring
  regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
  share_nonneg := fun _ _ _ => le_max_right _ _
  budget := fun l s _ _ g _ => Finset.sum_le_univ_sum_of_nonneg fun _ => le_max_right _ _
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := w l s b
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun _ _ _ => by simp
  selfish _ _ := True
  self_interest := fun _ _ _ _ _ _ => le_rfl
  mostly_selfish := fun _ _ => by simp
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible := fun _ _ _ h => h.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := Set.univ
  power _ _ _ _ := 0
  power_nonneg := fun _ _ _ _ => le_rfl
  power_total := fun _ _ _ _ => by simp
  Level := Fin 3
  Task := Fin 3
  smaller j k := j ≠ 2 ∧ k = 2
  scope := scopeS
  affected := affectedS
  able j t := affectedS t ⊆ scopeS j
  assigned := asg
  smaller_scope := fun _ _ h => by rw [h.2]; simp [scopeS]
  smaller_irrefl := fun _ h => h.1 h.2
  able_scope := fun _ _ h => h

/-- **G3 holds in every `spaceC` model**: each of the four beings is bad in exactly one of four equally likely states,
so with chance `1/4 < 1/2` (`BadMinority.of_unique`). -/
theorem spaceC_badMinority {L : Type} {F : Set L} {w : L → Fin 4 → B4 → ℝ} {asg : L → Fin 3 → Fin 3} :
    BadMinority (spaceC L F w asg) :=
  BadMinority.of_unique (by simp) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩

/-- From the horizon 1 on, every being of the models' world is within the horizon. -/
theorem upto_sw {T : ℕ} (hT : 1 ≤ T) : sw.upto T = Finset.univ := by
  ext b
  refine ⟨fun _ => Finset.mem_univ b, fun _ => sw.mem_upto.2 ?_⟩
  fin_cases b <;> simp [genS] <;> omega

/-- The veil's value in a `spaceC` contract, from the horizon 1 on: the sum over the states and the beings. -/
theorem spaceC_value {L : Type} {F : Set L} {w : L → Fin 4 → B4 → ℝ} {asg : L → Fin 3 → Fin 3} {T : ℕ}
    (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : L) :
    (spaceC L F w asg).value T φ l = ∑ s : Fin 4, ∑ b : B4, φ (w l s b) := by
  simp only [Contract.value, upto_sw hT]
  simp

end Space4

/-! ## Three persons with transfers over a state-independent base (from `Lex.TradeII`, `Lex.IPII`) -/

namespace Trans3

/-- Every person of the models is an individual. -/
def kdH : Fin 3 → Kind := fun _ => .human

theorem hnaH : ∀ b, kdH b ≠ .animal := fun _ => by simp [kdH]

/-- The laws of the transfer models: a base law and a scheme of transfers. -/
abbrev TLaw := Bool × (Fin 3 × Unit → Fin 3 → ℝ)

/-- Welfare in the transfer models: the base, plus each person's transfer less the mean transfer (every scheme is
budget-balanced). -/
noncomputable def tw (base : Bool → Fin 3 → ℝ) (l : TLaw) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  base l.1 b + (l.2 s b - (∑ c, l.2 s c) / 3)

/-- **The transfer model** over a base. -/
noncomputable abbrev mkT (base : Bool → Fin 3 → ℝ) : Contract (pers 3 kdH hnaH) :=
  mk3 (kd := kdH) (hna := hnaH) Unit TLaw Unit (tw base) (fun _ _ _ => ()) (fun _ _ => True)

/-- **The transfers premise holds in the transfer model**, whatever the base. -/
theorem mkT_transfers (base : Bool → Fin 3 → ℝ) : Contract.Transfers (mkT base) Finset.univ := by
  intro l' _ τ hτ
  refine ⟨(l'.1, fun s b => l'.2 s b + τ s b), Set.mem_univ _, fun s b => ?_⟩
  have hs : ∑ c, τ s c = 0 := hτ s
  rw [ite_eq_left (Finset.mem_univ b)]
  show tw base (l'.1, fun s b => l'.2 s b + τ s b) s b = tw base l' s b + τ s b
  simp only [tw, Finset.sum_add_distrib, hs]
  ring

end Trans3

end Lex.Worlds
