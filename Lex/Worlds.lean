import Lex.Axioms
import Lex.Assemble
import Lex.GeneralTheorems

open Finset

namespace Lex.Worlds

open Classical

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
  lives _ := by simp [Kind.Lives]
  entity_backed e := e.elim
  animal_sentient _ _ := trivial
  animal_not_party _ h := by cases h
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind _ _ _ := rfl
  finite_lineage _ := Set.toFinite _
  lineage_single _ _ h _ := h

theorem upto_humans (n k : ℕ) : (humans n).upto k = univ :=
  eq_univ_of_forall fun _ => (humans n).mem_upto.2 (Nat.zero_le k)

theorem fin2_ne_succ (k : Fin 2) : ¬ k = k + 1 := by fin_cases k <;> decide

theorem fin2_succ_ne (k : Fin 2) : ¬ k + 1 = k := by fin_cases k <;> decide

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
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_one]
    exact Finset.card_eq_one.2 ⟨L, by ext; simp⟩
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower _ _ h _ := by apply le_of_lt; cases h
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

def oneBad (n : ℕ) (s b : Fin n) : Prop := b = s

theorem oneBad_some_bad {n : ℕ} (s : Fin n) : ∃ b, oneBad n s b := ⟨s, rfl⟩

theorem oneBad_some_good {n : ℕ} (hn : 2 ≤ n) (s : Fin n) : ∃ b, ¬ oneBad n s b := by
  by_cases h : s.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by rw [oneBad, Fin.ext_iff] at e; simp at e; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => by rw [oneBad, Fin.ext_iff] at e; simp at e; omega⟩

theorem oneBad_possible {n : ℕ} (hn : 2 ≤ n) (b : Fin n) : (∃ s, oneBad n s b) ∧ ∃ s, ¬ oneBad n s b := by
  refine ⟨⟨b, rfl⟩, ?_⟩
  by_cases h : b.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by rw [oneBad, Fin.ext_iff] at e; simp at e; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => by rw [oneBad, Fin.ext_iff] at e; simp at e; omega⟩

theorem card_oneBad {n : ℕ} (b : Fin n) [DecidablePred (oneBad n · b)] :
    (univ.filter (oneBad n · b)).card = 1 :=
  Finset.card_eq_one.2 ⟨b, Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, fun _ hx => (Finset.mem_filter.1 hx).2.symm⟩⟩

theorem oneBad_chance_eq {n : ℕ} (b b' : Fin n) :
    ∑ _s ∈ univ.filter (oneBad n · b), (1 : ℝ) = ∑ _s ∈ univ.filter (oneBad n · b'), (1 : ℝ) := by
  rw [Finset.sum_const, Finset.sum_const, card_oneBad, card_oneBad]

theorem build_equalBadChance {n : ℕ} {L S A : Type} [Fintype S] [Nonempty S] {prob : S → ℝ} {prob_pos : ∀ s, 0 < prob s} {bad : S → Fin n → Prop} {some_bad : ∀ s, ∃ b, bad s b} {some_good : ∀ s, ∃ b, ¬ bad s b} {bad_possible : ∀ b, (∃ s, bad s b) ∧ ∃ s, ¬ bad s b} {bad_chance_eq : ∀ b b', ∑ s ∈ univ.filter (bad · b), prob s = ∑ s ∈ univ.filter (bad · b'), prob s} {σ : L → S → Fin n → ℝ} {σ_nonneg : ∀ l s b, 0 ≤ σ l s b} {act : L → S → Fin n → A} {pay : L → S → Fin n → A → ℝ} {mal : L → S → Fin n → ℝ} {mal_nonneg : ∀ l s b, 0 ≤ mal l s b} {mal_good : ∀ l s b, ¬ bad s b → mal l s b = 0} {pay_act : ∀ l s b, pay l s b (act l s b) = -σ l s b + mal l s b} {best : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)} :
    (build L S A prob prob_pos bad some_bad some_good bad_possible bad_chance_eq σ σ_nonneg act pay mal mal_nonneg mal_good pay_act best).EqualBadChance := fun b b' _ _ => bad_chance_eq b b'

noncomputable abbrev buildOneBad {n : ℕ} (hn : 2 ≤ n) (L A : Type) (σ : L → Fin n → Fin n → ℝ)
    (σ_nonneg : ∀ l s b, 0 ≤ σ l s b) (act : L → Fin n → Fin n → A) (pay : L → Fin n → Fin n → A → ℝ)
    (mal : L → Fin n → Fin n → ℝ) (mal_nonneg : ∀ l s b, 0 ≤ mal l s b)
    (mal_good : ∀ l s b, ¬ oneBad n s b → mal l s b = 0)
    (pay_act : ∀ l s b, pay l s b (act l s b) = -σ l s b + mal l s b)
    (best : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)) : Contract (humans n) :=
  @build n L (Fin n) A _ ⟨⟨0, by omega⟩⟩ (fun _ => 1) (fun _ => one_pos) (oneBad n) oneBad_some_bad
    (oneBad_some_good hn) (oneBad_possible hn) (fun b b' => oneBad_chance_eq b b')
    σ σ_nonneg act pay mal mal_nonneg mal_good pay_act best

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

namespace Lex.Worlds

theorem card_humans (n : ℕ) : Fintype.card (humans n).Being = n := Fintype.card_fin n

open Classical in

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

open Classical in

theorem buildF_equalBadChance {n : ℕ} {L S A : Type} [Fintype S] [Nonempty S] {F : Set L} {prob : S → ℝ} {prob_pos : ∀ s, 0 < prob s} {bad : S → Fin n → Prop} {some_bad : ∀ s, ∃ b, bad s b} {some_good : ∀ s, ∃ b, ¬ bad s b} {bad_possible : ∀ b, (∃ s, bad s b) ∧ ∃ s, ¬ bad s b} {bad_chance_eq : ∀ b b', ∑ s ∈ univ.filter (bad · b), prob s = ∑ s ∈ univ.filter (bad · b'), prob s} {σ : L → S → Fin n → ℝ} {σ_nonneg : ∀ l s b, 0 ≤ σ l s b} {act : L → S → Fin n → A} {pay : L → S → Fin n → A → ℝ} {mal : L → S → Fin n → ℝ} {mal_nonneg : ∀ l s b, 0 ≤ mal l s b} {mal_good : ∀ l s b, ¬ bad s b → mal l s b = 0} {pay_act : ∀ l s b, pay l s b (act l s b) = -σ l s b + mal l s b} {best : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)} :
    (buildF L S A F prob prob_pos bad some_bad some_good bad_possible bad_chance_eq σ σ_nonneg act pay mal mal_nonneg mal_good pay_act best).EqualBadChance := fun b b' _ _ => bad_chance_eq b b'

namespace OneBad

open Classical

noncomputable abbrev mk (n : ℕ) (hn : 2 ≤ n) (L : Type) (σ : L → Fin n → Fin n → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) :
    Contract (Worlds.humans n) :=
  Worlds.buildOneBad hn L Unit σ hσ (fun _ _ _ => ()) (fun l s b _ => -σ l s b) (fun _ _ _ => 0)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => by simp) (fun _ _ _ _ => le_rfl)

theorem mk_value {n : ℕ} {hn : 2 ≤ n} {L : Type} {σ : L → Fin n → Fin n → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b} (T : ℕ)
    (φ : ℝ → ℝ) (l : L) : (mk n hn L σ hσ).value T φ l = ∑ s : Fin n, ∑ b : Fin n, φ (-σ l s b) := by
  simp [Contract.value, Worlds.upto_humans]

theorem mk_pBad {n : ℕ} {hn : 2 ≤ n} {L : Type} {σ : L → Fin n → Fin n → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b}
    (o : Fin n) : Contract.pBad (mk n hn L σ hσ) o = 1 := by
  change ∑ s ∈ univ.filter (Worlds.oneBad n · o), (1 : ℝ) = 1
  rw [Finset.sum_const, Worlds.card_oneBad, one_smul]

theorem mk_equalBadChance {n : ℕ} {hn : 2 ≤ n} {L : Type} {σ : L → Fin n → Fin n → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b} :
    (mk n hn L σ hσ).EqualBadChance := fun b b' _ _ => (mk_pBad b).trans (mk_pBad b').symm

theorem mk_mass {n : ℕ} {hn : 2 ≤ n} {L : Type} {σ : L → Fin n → Fin n → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b} :
    Contract.mass (mk n hn L σ hσ) = n := by
  simp [Contract.mass]

theorem mk_badMinority {n : ℕ} (hn : 2 ≤ n) (h3 : 3 ≤ n) {L : Type} {σ : L → Fin n → Fin n → ℝ}
    {hσ : ∀ l s b, 0 ≤ σ l s b} : BadMinority (mk n hn L σ hσ) :=
  Worlds.oneBad_badMinority hn h3

end OneBad

def home : Kind → Substrate
  | .ai => .cyber
  | .human => .body
  | .merged => .body
  | .animal => .body

theorem home_lives (k : Kind) : k.Lives (home k) := by
  cases k <;> simp [Kind.Lives, home]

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

theorem upto_pers (n : ℕ) [NeZero n] (kd : Fin n → Kind) (hna : ∀ b, kd b ≠ .animal) (T : ℕ) :
    (pers n kd hna).upto T = univ :=
  eq_univ_of_forall fun _ => (pers n kd hna).mem_upto.2 (Nat.zero_le T)

open Classical in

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
    (fr : L → Fin n → Prop) : Contract (pers n kd hna) :=
  Assemble.assemble L Set.univ
    { State := S, states := univ, prob := prob, prob_pos := prob_pos, bad := bad, some_bad := some_bad
      some_good := fun s => (some_good s).imp fun _ hb => ⟨trivial, hb⟩
      bad_possible := fun b _ => bad_possible b
      standing_split := fun L => by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_one]
        exact Finset.card_eq_one.2 ⟨L, by ext; simp⟩
      animal_lower := fun b _ h _ => absurd h (hna b) }
    (.table w fun _ _ _ h => absurd trivial h)
    { Action := A, act := act, payoffIf := pay, malice := mal, malice_nonneg := mal_nonneg
      malice_good := mal_good, payoff_act := pay_act, selfish := sel
      self_interest := fun l s b _ hs a => self_int l s b hs a, mostly_selfish := fun b _ => mostly b }
    (.basic (free := fun l b _ => fr l b) (chk := False) (nd := ∅) (aff := ∅))

open Classical in

theorem mkPers_equalBadChance {n : ℕ} [NeZero n] {kd : Fin n → Kind} {hna : ∀ b, kd b ≠ .animal} {L S A : Type} [Fintype S] {prob : S → ℝ} {prob_pos : ∀ s, 0 < prob s} {bad : S → Fin n → Prop} {some_bad : ∀ s, ∃ b, bad s b} {some_good : ∀ s, ∃ b, ¬ bad s b} {bad_possible : ∀ b, (∃ s, bad s b) ∧ ∃ s, ¬ bad s b} {bad_chance_eq : ∀ b b', ∑ s ∈ univ.filter (bad · b), prob s = ∑ s ∈ univ.filter (bad · b'), prob s} {w : L → S → Fin n → ℝ} {act : L → S → Fin n → A} {pay : L → S → Fin n → A → ℝ} {mal : L → S → Fin n → ℝ} {sel : S → Fin n → Prop} {mal_nonneg : ∀ l s b, 0 ≤ mal l s b} {mal_good : ∀ l s b, ¬ bad s b → mal l s b = 0} {pay_act : ∀ l s b, pay l s b (act l s b) = w l s b + mal l s b} {self_int : ∀ l s b, sel s b → ∀ a, pay l s b a ≤ pay l s b (act l s b)} {mostly : ∀ b, ∑ s, prob s < 2 * ∑ s ∈ univ.filter (sel · b), prob s} {fr : L → Fin n → Prop} :
    (mkPers (kd := kd) (hna := hna) L S A prob prob_pos bad some_bad some_good bad_possible bad_chance_eq w act pay mal sel mal_nonneg mal_good pay_act self_int mostly fr).EqualBadChance := fun b b' _ _ => bad_chance_eq b b'

theorem fin3_succ_ne (k : Fin 3) : k + 1 ≠ k := by fin_cases k <;> decide

def badJ {X : Type} (s : Fin 3 × X) (b : Fin 3) : Prop := b = s.1

theorem card_badJ {X : Type} [Fintype X] (b : Fin 3) [DecidablePred (fun s : Fin 3 × X => badJ s b)] :
    (univ.filter (fun s : Fin 3 × X => badJ s b)).card = Fintype.card X := by
  have : univ.filter (fun s : Fin 3 × X => badJ s b) = ({b} : Finset (Fin 3)) ×ˢ (univ : Finset X) := by
    ext ⟨i, x⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    simp only [mem_univ, true_and, and_true, badJ]
    exact eq_comm
  rw [this, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ]

open Classical in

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

theorem mk3_value (w : L → Fin 3 × X → Fin 3 → ℝ) (act : L → Fin 3 × X → Fin 3 → A) (fr : L → Fin 3 → Prop)
    (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk3 (kd := kd) (hna := hna) X L A w act fr).value T φ l =
      ∑ s : Fin 3 × X, (φ (w l s 0) + φ (w l s 1) + φ (w l s 2)) := by
  simp only [Contract.value, upto_pers, Fin.sum_univ_three]
  exact sum_congr rfl fun s _ => by ring

open Classical in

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

theorem mk3_justified_iff (w : Bool → Fin 3 × X → Fin 3 → ℝ) (act : Bool → Fin 3 × X → Fin 3 → A)
    (fr : Bool → Fin 3 → Prop) (l : Bool) :
    (mk3 (kd := kd) (hna := hna) X Bool A w act fr).Justified l ↔
      ¬ (mk3 (kd := kd) (hna := hna) X Bool A w act fr).Superior (!l) l :=
  General.justified_iff_bool (C := mk3 (kd := kd) (hna := hna) X Bool A w act fr) (fun b : Bool => b)
    (fun m => ⟨m, rfl⟩) (fun _ => Set.mem_univ _) l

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

theorem mkPersOneBad_badMinority {n : ℕ} [NeZero n] {kd : Fin n → Kind} {hna : ∀ b, kd b ≠ .animal} (hn : 2 ≤ n)
    (h3 : 3 ≤ n) {L A : Type} (w : L → Fin n → Fin n → ℝ) (act : L → Fin n → Fin n → A) (fr : L → Fin n → Prop) :
    BadMinority (mkPersOneBad (kd := kd) (hna := hna) hn L A w act fr) :=
  BadMinority.of_unique (fun b b' _ _ => oneBad_chance_eq b b') (by simpa using h3) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩

theorem mkPersOneBad_value {n : ℕ} [NeZero n] {kd : Fin n → Kind} {hna : ∀ b, kd b ≠ .animal} (hn : 2 ≤ n)
    {L A : Type} (w : L → Fin n → Fin n → ℝ) (act : L → Fin n → Fin n → A) (fr : L → Fin n → Prop) (T : ℕ)
    (φ : ℝ → ℝ) (l : L) :
    (mkPersOneBad (kd := kd) (hna := hna) hn L A w act fr).value T φ l = ∑ s : Fin n, ∑ b : Fin n, φ (w l s b) := by
  simp [Contract.value, upto_pers]

namespace Humans3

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

theorem mk3_badMinority {L X : Type} [Fintype X] [Nonempty X] {q : X → ℝ} {hq : ∀ x, 0 < q x}
    {σ : L → Fin 3 × X → Fin 3 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b} : BadMinority (mk3 L X q hq σ hσ) := by
  refine ⟨fun b _ => ?_⟩
  have hQ : 0 < ∑ x, q x := sum_pos (fun x _ => hq x) univ_nonempty
  simp only [Contract.pBad, sum_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases b <;> simp <;> linarith

end Humans3

namespace Small

abbrev B := Fin 5

abbrev S := Fin 3 × Fin 2

def kindF (b : B) : Kind := if b = 2 then .ai else if b = 4 then .animal else .human

def subF (b : B) : Substrate := if b = 2 then .cyber else .body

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

def bad (s : S) (b : B) : Prop := b.val = s.1.val

instance (s : S) (b : B) : Decidable (bad s b) := inferInstanceAs (Decidable (b.val = s.1.val))

noncomputable def ch (b : B) : ℝ := if b = 4 then 1 / 2 else 1

noncomputable abbrev mk (L : Type) (feas : Set L) (w : L → S → B → ℝ) (fr : L → B → Unit → Prop) :
    Contract world :=
  Assemble.assemble L feas
    { State := S, states := Finset.univ, bad := bad
      bad_actor := fun s b h => by
        show b.val < 3
        have h1 := s.1.isLt
        have h2 : b.val = s.1.val := h
        omega
      some_bad := by decide, some_good := by decide, bad_possible := by decide
      chance := ch, chance_pos := fun b => by unfold ch; split_ifs <;> norm_num, standing := ch
      standing_split := fun L => by simp, copies_equal := fun b b' h => by rw [show b = b' from h]
      persons_equal := fun b b' hb hb' => by fin_cases b <;> fin_cases b' <;> simp_all [kindF, ch]
      animal_lower := fun b b' hb hb' => by apply le_of_lt; fin_cases b <;> fin_cases b' <;> simp_all [kindF, ch] <;> norm_num }
    (.table w fun _ _ _ h => (h trivial).elim)
    (N := { free := fr, Measure := Empty, without := fun _ m => m.elim, needs := fun _ _ => ∅ })

variable {L : Type} {feas : Set L} {w : L → S → B → ℝ} {fr : L → B → Unit → Prop}

theorem badMinority_mk : BadMinority (mk L feas w fr) := by
  refine ⟨fun b hb => ?_⟩
  have hb3 : b.val < 3 := hb
  simp only [Contract.pBad]
  rw [Finset.sum_filter]
  fin_cases b <;> simp_all [bad, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two] <;> norm_num

theorem upto_all (T : ℕ) : world.upto T = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => world.mem_upto.2 (Nat.zero_le T)

noncomputable def V (φ : ℝ → ℝ) (v : S → B → ℝ) : ℝ :=
  ∑ s : S, (φ (v s 0) + φ (v s 1) + φ (v s 2) + φ (v s 3) + φ (v s 4) / 2)

theorem value_mk (T : ℕ) (φ : ℝ → ℝ) (l : L) : (mk L feas w fr).value T φ l = V φ (w l) := by
  show ∑ s ∈ (Finset.univ : Finset S), ∑ b ∈ world.upto T, (1 : ℝ) * ch b * φ (w l s b) = V φ (w l)
  rw [upto_all]
  unfold V
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Fin.sum_univ_five, ch]
  ring

theorem not_superior_mk {l l' : L} (h : ∃ φ, Chooser φ ∧ V φ (w l) < V φ (w l')) :
    ¬ (mk L feas w fr).Superior l l' := by
  obtain ⟨φ, hφ, hlt⟩ := h
  exact Contract.not_superior_of_lt hφ (Filter.Eventually.of_forall fun T => by
    rw [value_mk, value_mk]; exact hlt)

end Small

namespace Kinds

open Classical

abbrev B := Fin 3

def kindK : B → Kind := ![.human, .ai, .merged]

def substrateK : B → Substrate := ![.body, .robot, .cyber]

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

theorem pos_sub_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring

noncomputable abbrev mk (L : Type) (F : Set L) (w : L → Fin 3 → B → ℝ) : Contract worldK :=
  Assemble.assemble L F
    { State := Fin 3, states := Finset.univ, bad := fun s b => s = b, some_bad := fun s => ⟨s, rfl⟩
      some_good := fun s => ⟨s + 1, trivial, by show ¬ (s = s + 1); fin_cases s <;> decide⟩
      bad_possible := fun b _ => ⟨⟨b, rfl⟩, ⟨b + 1, by show ¬ (b + 1 = b); fin_cases b <;> decide⟩⟩
      standing_split := fun L => by
        have h : (worldK.finite_lineage L).toFinset = {L} := by
          ext x
          simp
        rw [h, Finset.sum_singleton]
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp_all [kindK] }
    { welfare := w, suffering := fun l s b => max (-w l s b) 0, share := fun l s b => max (w l s b) 0
      good := fun _ x _ => x, env := fun l s _ n => if n = 0 then ∑ b, max (w l s b) 0 else 0
      use := fun l s _ n => if n = 0 then ∑ b, max (w l s b) 0 else 0, regen := fun _ x => x
      welfare_eq := fun l s b => (pos_sub_neg (w l s b)).symm, good_mono_share := fun _ _ _ _ h => h
      use_nonneg := fun l s _ n => by
        split_ifs
        · exact Finset.sum_nonneg fun b _ => le_max_right _ _
        · exact le_rfl
      env_nonneg := fun l s _ n => by
        split_ifs
        · exact Finset.sum_nonneg fun b _ => le_max_right _ _
        · exact le_rfl
      env_step := fun l s _ n => by simp, regen_mono := fun _ _ _ h => h
      budget := fun l s p n g hg => by
        by_cases hn : n = 0
        · subst hn
          simp only [ite_true]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ g) fun _ _ _ => le_max_right _ _
        · rw [Finset.sum_eq_zero fun b hb => absurd (hg b hb).2.symm hn]
          simp [hn] }

theorem mk_badMinority {L : Type} {F : Set L} {w : L → Fin 3 → B → ℝ} : BadMinority (mk L F w) := by
  refine ⟨fun b _ => ?_⟩
  show 2 * Contract.pBad (mk L F w) b < ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ)
  unfold Contract.pBad
  rw [Finset.sum_filter]
  fin_cases b <;> simp <;> norm_num

theorem upto_univ (T : ℕ) : worldK.upto T = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => (World.mem_upto worldK).2 (Nat.zero_le T)

theorem mk_value {L : Type} {F : Set L} {w : L → Fin 3 → B → ℝ} (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk L F w).value T φ l = ∑ s : Fin 3, ∑ b : B, φ (w l s b) := by
  simp only [Contract.value, upto_univ]
  simp

end Kinds

namespace Free

noncomputable def pay {L S A : Type} [DecidableEq A] {n : ℕ} (σ : L → S → Fin n → ℝ) (act : L → S → Fin n → A)
    (l : L) (s : S) (b : Fin n) (a : A) : ℝ :=
  if a = act l s b then -σ l s b else -σ l s b - 1

theorem pay_act {L S A : Type} [DecidableEq A] {n : ℕ} (σ : L → S → Fin n → ℝ) (act : L → S → Fin n → A)
    (l : L) (s : S) (b : Fin n) : pay σ act l s b (act l s b) = -σ l s b + 0 := by
  simp [pay]

theorem pay_best {L S A : Type} [DecidableEq A] {n : ℕ} (σ : L → S → Fin n → ℝ) (act : L → S → Fin n → A)
    (l : L) (s : S) (b : Fin n) (a : A) : pay σ act l s b a ≤ pay σ act l s b (act l s b) := by
  unfold pay
  rw [ite_eq_left (rfl : act l s b = act l s b)]
  split_ifs <;> linarith

noncomputable abbrev mk {n : ℕ} (hn : 2 ≤ n) (L A : Type) [DecidableEq A] (σ : L → Fin n → Fin n → ℝ)
    (hσ : ∀ l s b, 0 ≤ σ l s b) (act : L → Fin n → Fin n → A) : Contract (humans n) :=
  buildOneBad hn L A σ hσ act (pay σ act) (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl)
    (pay_act σ act) (pay_best σ act)

noncomputable abbrev mk2 {n : ℕ} (hn : 2 ≤ n) (L A : Type) [DecidableEq A] (σ : L → Fin n → Fin n → ℝ)
    (hσ : ∀ l s b, 0 ≤ σ l s b) (act : L → Fin n → Fin n → A) : Contract (humans n) :=
  { mk hn L A σ hσ act with
    Office := Bool
    checks := fun _ _ _ => False
    needs := fun _ _ => ∅ }

theorem mk_badMinority {n : ℕ} (hn : 2 ≤ n) (h3 : 3 ≤ n) {L A : Type} [DecidableEq A] {σ : L → Fin n → Fin n → ℝ}
    {hσ : ∀ l s b, 0 ≤ σ l s b} {act : L → Fin n → Fin n → A} : BadMinority (mk hn L A σ hσ act) :=
  oneBad_badMinority hn h3

theorem mk2_badMinority {n : ℕ} (hn : 2 ≤ n) (h3 : 3 ≤ n) {L A : Type} [DecidableEq A] {σ : L → Fin n → Fin n → ℝ}
    {hσ : ∀ l s b, 0 ≤ σ l s b} {act : L → Fin n → Fin n → A} : BadMinority (mk2 hn L A σ hσ act) :=
  ⟨(mk_badMinority hn h3 (L := L) (σ := σ) (hσ := hσ) (act := act)).lt_half⟩

theorem value_mk {n : ℕ} (hn : 2 ≤ n) {L A : Type} [DecidableEq A] {σ : L → Fin n → Fin n → ℝ}
    {hσ : ∀ l s b, 0 ≤ σ l s b} {act : L → Fin n → Fin n → A} (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk hn L A σ hσ act).value T φ l = ∑ s, ∑ b, φ (-σ l s b) := by
  simp [Contract.value, upto_humans]

theorem value_mk2 {n : ℕ} (hn : 2 ≤ n) {L A : Type} [DecidableEq A] {σ : L → Fin n → Fin n → ℝ}
    {hσ : ∀ l s b, 0 ≤ σ l s b} {act : L → Fin n → Fin n → A} (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk2 hn L A σ hσ act).value T φ l = ∑ s, ∑ b, φ (-σ l s b) := by
  simp [Contract.value, upto_humans]

noncomputable abbrev mkOffices {n : ℕ} (hn : 2 ≤ n) (L A : Type) [DecidableEq A] (σ : L → Fin n → Fin n → ℝ)
    (hσ : ∀ l s b, 0 ≤ σ l s b) (act : L → Fin n → Fin n → A) (O : Type) (chk : L → O → O → Prop)
    (nd : L → Unit → Set O) : Contract (humans n) :=
  { mk hn L A σ hσ act with
    Office := O
    checks := chk
    needs := nd }

theorem mk2_eq_mkOffices {n : ℕ} (hn : 2 ≤ n) (L A : Type) [DecidableEq A] (σ : L → Fin n → Fin n → ℝ)
    (hσ : ∀ l s b, 0 ≤ σ l s b) (act : L → Fin n → Fin n → A) :
    mk2 hn L A σ hσ act = mkOffices hn L A σ hσ act Bool (fun _ _ _ => False) (fun _ _ => ∅) := rfl

theorem mkOffices_badMinority {n : ℕ} (hn : 2 ≤ n) (h3 : 3 ≤ n) {L A : Type} [DecidableEq A]
    {σ : L → Fin n → Fin n → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b} {act : L → Fin n → Fin n → A} {O : Type}
    {chk : L → O → O → Prop} {nd : L → Unit → Set O} : BadMinority (mkOffices hn L A σ hσ act O chk nd) :=
  ⟨(mk_badMinority hn h3 (L := L) (σ := σ) (hσ := hσ) (act := act)).lt_half⟩

end Free

end Lex.Worlds

namespace Lex.Worlds

open Classical

namespace Kinds

noncomputable abbrev mkF (L : Type) (F : Set L) (w : L → Fin 3 → B → ℝ) (fr : L → B → Unit → Prop) :
    Contract worldK :=
  { mk L F w with free := fr }

variable {L : Type} {F : Set L} {w : L → Fin 3 → B → ℝ} {fr : L → B → Unit → Prop}

theorem mkF_badMinority : BadMinority (mkF L F w fr) := by
  refine ⟨fun b _ => ?_⟩
  show 2 * Contract.pBad (mkF L F w fr) b < ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ)
  unfold Contract.pBad
  rw [Finset.sum_filter]
  fin_cases b <;> simp <;> norm_num

theorem mkF_expect (φ : ℝ → ℝ) (l : L) (b : B) :
    (mkF L F w fr).expect φ l b = ∑ s : Fin 3, φ (w l s b) := by
  show ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) * φ (w l s b) = _
  simp

theorem mkF_valueP (T : ℕ) (φ : ℝ → ℝ) (v : Fin 3 → B → ℝ) :
    Contract.valueP (mkF L F w fr) T φ v = ∑ s : Fin 3, ∑ b : B, φ (v s b) := by
  show ∑ s ∈ (Finset.univ : Finset (Fin 3)), ∑ b ∈ worldK.upto T, (1 : ℝ) * 1 * φ (v s b) = _
  rw [upto_univ]
  simp

theorem mkF_value (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mkF L F w fr).value T φ l = ∑ s : Fin 3, ∑ b : B, φ (w l s b) :=
  mkF_valueP (w := w) (fr := fr) (F := F) T φ (w l)

theorem mk_eq_mkF (L : Type) (F : Set L) (w : L → Fin 3 → B → ℝ) : mk L F w = mkF L F w fun _ _ _ => True := rfl

theorem not_superior_mkF {l l' : L} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : ∑ s : Fin 3, ∑ b : Fin 3, φ (w l s b) < ∑ s : Fin 3, ∑ b : Fin 3, φ (w l' s b)) :
    ¬ (mkF L F w fr).Superior l l' :=
  Contract.not_superior_of_lt hφ (Filter.Eventually.of_forall fun T => by rw [mkF_value, mkF_value]; exact h)

abbrev Tr := Fin 3 → Fin 3 → ℝ

noncomputable abbrev mkT (L : Type) (F : Set L) (w : L → Fin 3 → Fin 3 → ℝ) : Contract worldK :=
  mkF (L × Tr) {q | q.1 ∈ F ∧ ∀ s, ∑ b, q.2 s b = 0} (fun q s b => w q.1 s b + q.2 s b) (fun _ _ _ => True)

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

abbrev PLaw := Bool × (Fin 3 → ℝ)

noncomputable def pW (base : Bool → Fin 3 → B → ℝ) (l : PLaw) (s : Fin 3) (b : B) : ℝ :=
  base l.1 s b + if b = 0 then l.2 s else if b = 1 then -l.2 s else 0

noncomputable abbrev mkP (base : Bool → Fin 3 → B → ℝ) : Contract worldK := mk PLaw Set.univ (pW base)

theorem mkP_transfers (base : Bool → Fin 3 → B → ℝ) : Contract.Transfers (mkP base) {0, 1} := by
  intro l' _ τ hτ
  refine ⟨(l'.1, fun s => l'.2 s + τ s 0), Set.mem_univ _, fun s b => ?_⟩
  have h01 : τ s 0 + τ s 1 = 0 := by
    have h := hτ s
    rwa [Finset.sum_pair (by decide : (0 : B) ≠ 1)] at h
  fin_cases b <;> simp [pW] <;> linarith

end Kinds

namespace Gen3

abbrev B3 := Fin 3

def genM : B3 → ℕ := ![0, 1, 0]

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

theorem upto_univ {T : ℕ} (hT : 1 ≤ T) : world.upto T = Finset.univ := by
  refine Finset.eq_univ_of_forall fun b => (World.mem_upto world).2 (show genM b ≤ T from ?_)
  fin_cases b
  · simp [genM]
  · simpa [genM] using hT
  · simp [genM]

noncomputable abbrev econS (L : Type) (F : Set L) (w : L → Fin 3 → B3 → ℝ) : Contract world :=
  Assemble.assemble L F
    { State := Fin 3, states := Finset.univ, bad := Worlds.oneBad 3, some_bad := Worlds.oneBad_some_bad
      some_good := fun s => (Worlds.oneBad_some_good (by norm_num) s).imp fun _ hb => ⟨trivial, hb⟩
      bad_possible := fun b _ => Worlds.oneBad_possible (by norm_num) b
      standing_split := fun L => by
        have h : (world.finite_lineage L).toFinset = {L} := by
          ext x
          simp
        rw [h, Finset.sum_singleton]
      animal_lower := fun _ _ h _ => by apply le_of_lt; cases h }
    (.table w fun _ _ _ h => absurd trivial h)

theorem econS_badMinority {L : Type} {F : Set L} {w : L → Fin 3 → B3 → ℝ} : BadMinority (econS L F w) :=
  BadMinority.of_unique (fun b b' _ _ => Worlds.oneBad_chance_eq b b') (by simp) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩

theorem econS_value {L : Type} {F : Set L} {w : L → Fin 3 → B3 → ℝ} {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : L) :
    (econS L F w).value T φ l = ∑ s : Fin 3, ∑ b : B3, φ (w l s b) := by
  simp only [Contract.value, upto_univ hT]
  simp

theorem gen_one : world.gen 1 = 1 ∧ world.gen 0 = 0 ∧ world.gen 2 = 0 := by
  refine ⟨rfl, rfl, rfl⟩

noncomputable abbrev allocC (cap : Fin 3 → ℝ) : Contract world :=
  econS (Fin 3 → B3 → ℝ) {w | ∀ s, w s 0 + w s 1 ≤ cap s ∧ w s 2 = 0} fun w s b => w s b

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

namespace Gens

def kindG : Fin 3 → Kind := ![.human, .ai, .merged]

def substrateG : Fin 3 → Substrate := ![.body, .robot, .cyber]

theorem kindG_ne_animal (i : Fin 3) : kindG i ≠ .animal := by fin_cases i <;> decide

def site (n : ℕ) : Place := if n = 0 then .earth else .colony n

def host : Place → Option ℕ
  | .earth => some 0
  | .colony 0 => none
  | .colony (n + 1) => some (n + 1)

theorem host_site (n : ℕ) : host (site n) = some n := by
  cases n with
  | zero => rfl
  | succ k => simp [site, host]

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

noncomputable def totG (v : ℕ × Fin 3 → ℝ) (m : ℕ) : ℝ := ∑ i : Fin 3, max (v (m, i)) 0

noncomputable def envO (f : ℕ → ℝ) : Option ℕ → ℕ → ℝ
  | some m, n => if n ≤ m then f m else 0
  | none, _ => 0

noncomputable def useO (f : ℕ → ℝ) : Option ℕ → ℕ → ℝ
  | some m, n => if n = m then f m else 0
  | none, _ => 0

theorem envO_step (f : ℕ → ℝ) (o : Option ℕ) (n : ℕ) : envO f o (n + 1) = envO f o n - useO f o n := by
  cases o with
  | none => simp [envO, useO]
  | some m =>
    simp only [envO, useO]
    split_ifs <;> first | (exfalso; omega) | simp

theorem envO_nonneg {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (o : Option ℕ) (n : ℕ) : 0 ≤ envO f o n := by
  cases o with
  | none => exact le_rfl
  | some m =>
    simp only [envO]
    split_ifs
    exacts [hf m, le_rfl]

theorem useO_nonneg {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (o : Option ℕ) (n : ℕ) : 0 ≤ useO f o n := by
  cases o with
  | none => exact le_rfl
  | some m =>
    simp only [useO]
    split_ifs
    exacts [hf m, le_rfl]

theorem totG_nonneg (v : ℕ × Fin 3 → ℝ) (m : ℕ) : 0 ≤ totG v m :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

noncomputable abbrev mkG (L : Type) (F : Set L) (w : L → Fin 3 → ℕ × Fin 3 → ℝ) : Contract worldG :=
  Assemble.assemble L F
    { State := Fin 3, states := Finset.univ, bad := fun s b => b.2 = s, some_bad := fun s => ⟨(0, s), rfl⟩
      some_good := fun s => ⟨(0, s + 1), trivial, by show ¬ (s + 1 = s); fin_cases s <;> decide⟩
      bad_possible := fun b _ => ⟨⟨b.2, rfl⟩, ⟨b.2 + 1, by
        show ¬ (b.2 = b.2 + 1)
        generalize b.2 = i
        fin_cases i <;> decide⟩⟩
      standing_split := fun L => by
        have h : (worldG.finite_lineage L).toFinset = {L} := by
          ext x
          simp
        rw [h, Finset.sum_singleton]
      animal_lower := fun b _ hb _ => absurd hb (kindG_ne_animal b.2) }
    { welfare := w, suffering := fun l s b => max (-w l s b) 0, share := fun l s b => max (w l s b) 0
      good := fun _ x _ => x, env := fun l s p n => envO (totG (w l s)) (host p) n
      use := fun l s p n => useO (totG (w l s)) (host p) n, regen := fun _ x => x
      welfare_eq := fun l s b => (Kinds.pos_sub_neg (w l s b)).symm, good_mono_share := fun _ _ _ _ h => h
      use_nonneg := fun l s p n => useO_nonneg (totG_nonneg _) _ _
      env_nonneg := fun l s p n => envO_nonneg (totG_nonneg _) _ _
      env_step := fun l s p n => envO_step _ _ _, regen_mono := fun _ _ _ h => h
      budget := fun l s p n g hg => by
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
                Finset.sum_image fun x _ y _ h => by simpa using h }

variable {L : Type} {F : Set L} {w : L → Fin 3 → ℕ × Fin 3 → ℝ}

theorem mkG_badMinority : BadMinority (mkG L F w) := by
  refine ⟨fun b _ => ?_⟩
  show 2 * Contract.pBad (mkG L F w) b < ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ)
  unfold Contract.pBad
  rw [Finset.sum_filter]
  obtain ⟨n, i⟩ := b
  fin_cases i <;> simp <;> norm_num

def firstGen : Finset (ℕ × Fin 3) := Finset.univ.image fun i : Fin 3 => ((0 : ℕ), i)

theorem mem_firstGen {b : ℕ × Fin 3} : b ∈ firstGen ↔ b.1 = 0 := by
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    rfl
  · intro h
    exact Finset.mem_image.2 ⟨b.2, Finset.mem_univ _, Prod.ext h.symm rfl⟩

def later (n : ℕ) : ℕ × Fin 3 := (n + 1, 0)

theorem later_injective : Function.Injective later := fun a b h => by
  simpa [later] using congrArg Prod.fst h

theorem later_not_first (n : ℕ) : later n ∉ firstGen := by
  rw [mem_firstGen]
  simp [later]

end Gens

namespace Animal3

abbrev B := Fin 4

def kindM : B → Kind := ![.human, .human, .human, .animal]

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

noncomputable def chanceM (α : ℝ) (b : B) : ℝ := if b = 3 then α else 1

def badM (s : Fin 3) (b : B) : Prop := b.val = s.val

noncomputable abbrev con (L : Type) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (γ : L → Fin 3 → B → ℝ)
    (hγ0 : ∀ l s b, 0 ≤ γ l s b) (hγ1 : ∀ l s b, γ l s b ≤ 1) (E : L → Fin 3 → ℝ) (hE : ∀ l s, 0 ≤ E l s)
    (σ : L → Fin 3 → B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) (free : L → B → Prop) : Contract world :=
  Assemble.assemble L Set.univ
    { State := Fin 3, states := univ, bad := badM
      bad_actor := fun s b h => by
        show b ≠ 3
        rintro rfl
        have := s.isLt
        simp [badM] at h
        omega
      some_bad := fun s => ⟨⟨s.val, by omega⟩, rfl⟩
      some_good := fun s => by
        fin_cases s
        exacts [⟨1, by decide, by unfold badM; decide⟩, ⟨0, by decide, by unfold badM; decide⟩,
          ⟨0, by decide, by unfold badM; decide⟩]
      bad_possible := fun b hb => by
        fin_cases b
        · exact ⟨⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩⟩
        · exact ⟨⟨1, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩⟩
        · exact ⟨⟨2, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩⟩
        · exact absurd rfl hb
      chance := chanceM α, chance_pos := fun b => by unfold chanceM; split_ifs <;> linarith
      standing := chanceM α
      standing_split := fun L => by
        rw [show (world.finite_lineage L).toFinset = {L} by ext b; simp, Finset.sum_singleton]
      copies_equal := fun b b' h => by rw [show b = b' from h]
      persons_equal := fun b b' hb hb' => by
        fin_cases b <;> fin_cases b' <;> simp_all [kindM, chanceM]
      animal_lower := fun b b' hb hb' => by
        apply le_of_lt
        fin_cases b <;> fin_cases b' <;> simp_all [kindM, chanceM] }
    { welfare := fun l s b => γ l s b + E l s - σ l s b, suffering := σ, share := γ, good := fun _ x e => x + e
      env := fun l s _ _ => E l s, use := fun _ _ _ _ => 4, regen := fun _ x => x + 4, suffering_nonneg := hσ
      welfare_eq := fun _ _ _ => rfl, good_mono_share := fun _ _ _ _ h => by simpa using h
      good_mono_env := fun _ _ _ _ h => by simpa using h, env_nonneg := fun l s _ _ => hE l s
      regen_mono := fun _ _ _ h => by simpa using h, share_nonneg := hγ0
      budget := fun l s _ _ g _ => by
        calc ∑ b ∈ g, γ l s b ≤ ∑ _b ∈ g, (1 : ℝ) := Finset.sum_le_sum fun b _ => hγ1 l s b
          _ = g.card := by simp
          _ ≤ 4 := by
            have : g.card ≤ 4 := (Finset.card_le_univ g).trans (by simp)
            exact_mod_cast this }
    (N := .basic (free := fun l b _ => free l b) (chk := False) (nd := ∅))

section Builder

theorem upto_all (k : ℕ) : world.upto k = univ :=
  eq_univ_of_forall fun _ => world.mem_upto.2 (Nat.zero_le k)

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

noncomputable abbrev sl (L : Type) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (g : L → B → ℝ) (hg0 : ∀ l b, 0 ≤ g l b)
    (hg1 : ∀ l b, g l b ≤ 1) (sf : L → B → ℝ) (hsf : ∀ l b, 0 ≤ sf l b) : Contract world :=
  con L α hα0 hα1 (fun l _ b => g l b) (fun l _ b => hg0 l b) (fun l _ b => hg1 l b) (fun _ _ => 0)
    (fun _ _ => le_rfl) (fun l _ b => sf l b) (fun l _ b => hsf l b) (fun _ _ => True)

noncomputable def val (α : ℝ) (φ : ℝ → ℝ) (w : B → ℝ) : ℝ := φ (w 0) + φ (w 1) + φ (w 2) + α * φ (w 3)

section Stateless

variable {L : Type} {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1} {g : L → B → ℝ} {hg0 : ∀ l b, 0 ≤ g l b}
  {hg1 : ∀ l b, g l b ≤ 1} {sf : L → B → ℝ} {hsf : ∀ l b, 0 ≤ sf l b}

theorem sl_welfare (l : L) (s : Fin 3) (b : B) :
    (sl L α hα0 hα1 g hg0 hg1 sf hsf).welfare l s b = g l b - sf l b := by
  show g l b + 0 - sf l b = g l b - sf l b
  ring

theorem sl_value (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (sl L α hα0 hα1 g hg0 hg1 sf hsf).value T φ l = 3 * val α φ (fun b => g l b - sf l b) := by
  unfold Contract.value
  rw [upto_all]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three]
  simp [val, chanceM]
  ring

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

theorem sl_expSuffering (l : L) (b : B) :
    Contract.expSuffering (sl L α hα0 hα1 g hg0 hg1 sf hsf) l b = 3 * sf l b := by
  unfold Contract.expSuffering
  show ∑ s ∈ (univ : Finset (Fin 3)), (1 : ℝ) * sf l b = 3 * sf l b
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

theorem sl_expWelfare (l : L) (b : B) :
    (sl L α hα0 hα1 g hg0 hg1 sf hsf).expWelfare l b = 3 * (g l b - sf l b) := by
  unfold Contract.expWelfare
  show ∑ s ∈ (univ : Finset (Fin 3)), (1 : ℝ) * (g l b + 0 - sf l b) = 3 * (g l b - sf l b)
  simp only [add_zero, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]

theorem sl_protects_iff (l : L) :
    Contract.ProtectsExAnte (sl L α hα0 hα1 g hg0 hg1 sf hsf) l ↔
      ∀ b l', sf l' b < sf l b → g l' b - sf l' b ≤ g l b - sf l b ∨
        ((sf l 0 < sf l' 0 ∧ sf l b ≤ sf l' 0) ∨ (sf l 1 < sf l' 1 ∧ sf l b ≤ sf l' 1) ∨
          (sf l 2 < sf l' 2 ∧ sf l b ≤ sf l' 2) ∨ (sf l 3 < sf l' 3 ∧ sf l b ≤ sf l' 3)) := by
  have hex : ∀ l' b, (∃ b', Contract.expSuffering (sl L α hα0 hα1 g hg0 hg1 sf hsf) l b' <
      Contract.expSuffering (sl L α hα0 hα1 g hg0 hg1 sf hsf) l' b' ∧
      Contract.expSuffering (sl L α hα0 hα1 g hg0 hg1 sf hsf) l b ≤
      Contract.expSuffering (sl L α hα0 hα1 g hg0 hg1 sf hsf) l' b') ↔
      ((sf l 0 < sf l' 0 ∧ sf l b ≤ sf l' 0) ∨ (sf l 1 < sf l' 1 ∧ sf l b ≤ sf l' 1) ∨
        (sf l 2 < sf l' 2 ∧ sf l b ≤ sf l' 2) ∨ (sf l 3 < sf l' 3 ∧ sf l b ≤ sf l' 3)) := by
    intro l' b
    simp only [sl_expSuffering]
    constructor
    · rintro ⟨b', hb1, hb2⟩
      have h1 : sf l b' < sf l' b' := by linarith
      have h2 : sf l b ≤ sf l' b' := by linarith
      fin_cases b' <;> simp_all
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨0, by linarith, by linarith⟩
      · exact ⟨1, by linarith, by linarith⟩
      · exact ⟨2, by linarith, by linarith⟩
      · exact ⟨3, by linarith, by linarith⟩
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

theorem sl_protects_of_zero {l : L} (h : ∀ b, sf l b = 0) :
    Contract.ProtectsExAnte (sl L α hα0 hα1 g hg0 hg1 sf hsf) l := by
  rw [sl_protects_iff]
  intro b l' hlt
  rw [h b] at hlt
  exact absurd hlt (not_lt.2 (hsf l' b))

theorem sl_valueP_neg (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    Contract.valueP (sl L α hα0 hα1 g hg0 hg1 sf hsf) T φ (Contract.negS (sl L α hα0 hα1 g hg0 hg1 sf hsf) l) =
      3 * val α φ (fun b => - sf l b) := by
  unfold Contract.valueP Contract.negS
  rw [upto_all]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three]
  simp [val, chanceM]
  ring

theorem sl_vSuperior {l' l : L}
    (hle : ∀ φ, Chooser φ → val α φ (fun b => - sf l b) ≤ val α φ (fun b => - sf l' b))
    (hlt : ∃ φ, Chooser φ ∧ val α φ (fun b => - sf l b) < val α φ (fun b => - sf l' b)) :
    Contract.VSuperior (sl L α hα0 hα1 g hg0 hg1 sf hsf) l' l := by
  obtain ⟨φ, hφ, h⟩ := hlt
  refine ⟨Filter.Eventually.of_forall fun T ψ hψ => ?_, φ, hφ, Filter.Eventually.of_forall fun T => ?_⟩
  · rw [sl_valueP_neg, sl_valueP_neg]; linarith [hle ψ hψ]
  · rw [sl_valueP_neg, sl_valueP_neg]; linarith

theorem sl_not_vSuperior {l' l : L}
    (h : ∃ φ, Chooser φ ∧ val α φ (fun b => - sf l' b) < val α φ (fun b => - sf l b)) :
    ¬ Contract.VSuperior (sl L α hα0 hα1 g hg0 hg1 sf hsf) l' l := by
  rintro ⟨hP, -⟩
  obtain ⟨φ, hφ, hlt⟩ := h
  obtain ⟨T, hT⟩ := (hP.apply φ hφ).exists
  rw [sl_valueP_neg, sl_valueP_neg] at hT
  linarith

theorem sl_cascade_eq [Finite L] {l₀ : L} (hj : (sl L α hα0 hα1 g hg0 hg1 sf hsf).Justified l₀)
    (hp : Contract.VeiledProtects (sl L α hα0 hα1 g hg0 hg1 sf hsf) l₀)
    (hn : ∀ l, l ≠ l₀ → ¬ Contract.VeiledProtects (sl L α hα0 hα1 g hg0 hg1 sf hsf) l)
    (I : Institutions (sl L α hα0 hα1 g hg0 hg1 sf hsf)) (t : ℝ) :
    Contract.Cascade (sl L α hα0 hα1 g hg0 hg1 sf hsf) I t = {l₀} :=
  General.cascade_eq_singleton_of_protects I t (Set.toFinite (Set.univ : Set L)) ⟨l₀, Set.mem_univ _⟩ hj hp hn

end Stateless

theorem sl_badMinority {L : Type} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {g : L → B → ℝ} (hg0 : ∀ l b, 0 ≤ g l b)
    (hg1 : ∀ l b, g l b ≤ 1) {sf : L → B → ℝ} (hsf : ∀ l b, 0 ≤ sf l b) :
    BadMinority (sl L α hα0 hα1 g hg0 hg1 sf hsf) :=
  badMinority hα0 hα1 (fun l _ b => hg0 l b) (fun l _ b => hg1 l b) (fun _ _ => le_rfl) (fun l _ b => hsf l b)

end Animal3

section Offices

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable abbrev mkO (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) : Contract (pers 3 kd hna) :=
  { mk3 (kd := kd) (hna := hna) Unit Bool Unit w (fun _ _ _ => ()) (fun _ _ => True) with
    Office := Bool
    Act := Unit
    coercive := fun _ => True
    checks := fun _ o' o => o' ≠ o
    needs := fun l _ => if l then Set.univ else {false} }

def holderO (o : Bool) : Fin 3 := if o then 1 else 0

theorem mkO_welfare (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) :
    (mkO (kd := kd) (hna := hna) w).welfare l s b = w l s b := rfl

theorem mkO_bad (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) (s : Fin 3 × Unit) (b : Fin 3) :
    (mkO (kd := kd) (hna := hna) w).bad s b ↔ b = s.1 := Iff.rfl

theorem mkO_value (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) (T : ℕ) (φ : ℝ → ℝ) (l : Bool) :
    (mkO (kd := kd) (hna := hna) w).value T φ l = ∑ s : Fin 3 × Unit, (φ (w l s 0) + φ (w l s 1) + φ (w l s 2)) :=
  mk3_value (kd := kd) (hna := hna) w (fun _ _ _ => ()) (fun _ _ => True) T φ l

theorem mkO_badMinority (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) : BadMinority (mkO (kd := kd) (hna := hna) w) :=
  ⟨fun b hb => (mk3_badMinority (kd := kd) (hna := hna) (X := Unit) w (fun _ _ _ => ()) (fun _ _ => True)).lt_half b hb⟩

theorem mkO_justified_iff (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) (l : Bool) :
    (mkO (kd := kd) (hna := hna) w).Justified l ↔ ¬ (mkO (kd := kd) (hna := hna) w).Superior (!l) l :=
  General.justified_iff_bool (C := mkO (kd := kd) (hna := hna) w) (fun b : Bool => b) (fun m => ⟨m, rfl⟩)
    (fun _ => Set.mem_univ _) l

def ctrlO (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) : Control (mkO (kd := kd) (hna := hna) w) where
  owner h := Sum.elim id (fun _ => 0) h
  owner_member _ := Set.mem_univ _

theorem mkO_holders_differ (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) (o : Bool) :
    ¬ (ctrlO (kd := kd) (hna := hna) w).Same (holderO (!o)) (holderO o) := by
  cases o <;> simp [Control.Same, ctrlO, holderO]

end Offices

section Inst3

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

theorem mk3_welfare {X : Type} [Fintype X] [Nonempty X] {L A : Type} (w : L → Fin 3 × X → Fin 3 → ℝ)
    (act : L → Fin 3 × X → Fin 3 → A) (fr : L → Fin 3 → Prop) (l : L) (s : Fin 3 × X) (b : Fin 3) :
    (mk3 (kd := kd) (hna := hna) X L A w act fr).welfare l s b = w l s b := rfl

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

theorem curtailsOne (k : Fin 3) :
    ∀ (l : Bool) (b c : Fin 3), ¬ (l = true ∨ b ≠ k) → c ≠ b → (l = true ∨ c ≠ k) :=
  fun _ _ _ hb hc => Or.inr fun e => hb (Or.inr fun e' => hc (e.trans e'.symm))

def mk3LibT {X : Type} [Fintype X] [Nonempty X] {A : Type} {w : Bool → Fin 3 × X → Fin 3 → ℝ}
    {act : Bool → Fin 3 × X → Fin 3 → A} {fr : Bool → Fin 3 → Prop} (hfr : ∀ b, fr true b)
    (hone : ∀ l b c, ¬ fr l b → c ≠ b → fr l c)
    (compt : Fin 3 × X → Fin 3 → Prop) : Liberties (mk3 (kd := kd) (hna := hna) X Bool A w act fr) where
  lift _ _ _ := true
  isLift := ⟨fun _ b _ => hfr b, fun _ _ _ c _ _ => hfr c⟩
  competent := compt
  exact l b x hx _ :=
    { frees := hfr b
      free_else := fun c y hc =>
        iff_of_true (hfr c) (hone l b c hx fun e => hc ⟨e, Subsingleton.elim _ _⟩)
      holds_eq := fun _ _ => Iff.rfl
      checks_eq := fun _ _ => Iff.rfl
      needs_eq := fun _ => rfl
      assigned_eq := fun _ => rfl
      inForce_eq := fun _ => Iff.rfl }
  feasible_of_exact _ _ _ _ _ _ _ _ := Set.mem_univ _

noncomputable abbrev mk3C (X : Type) [Fintype X] [Nonempty X] (L A : Type) (w : L → Fin 3 × X → Fin 3 → ℝ)
    (act : L → Fin 3 × X → Fin 3 → A) (fr : L → Fin 3 → Prop) (cons : L → Fin 3 × X → Fin 3 → Prop) :
    Contract (pers 3 kd hna) :=
  { mk3 (kd := kd) (hna := hna) X L A w act fr with
    consents := cons
    consents_party := fun _ _ _ _ => trivial }

variable {X : Type} [Fintype X] [Nonempty X] {L A : Type}

theorem mk3C_consents (w : L → Fin 3 × X → Fin 3 → ℝ) (act : L → Fin 3 × X → Fin 3 → A) (fr : L → Fin 3 → Prop)
    (cons : L → Fin 3 × X → Fin 3 → Prop) (l : L) (s : Fin 3 × X) (b : Fin 3) :
    (mk3C (kd := kd) (hna := hna) X L A w act fr cons).consents l s b ↔ cons l s b := Iff.rfl

theorem mk3C_value (w : L → Fin 3 × X → Fin 3 → ℝ) (act : L → Fin 3 × X → Fin 3 → A) (fr : L → Fin 3 → Prop)
    (cons : L → Fin 3 × X → Fin 3 → Prop) (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk3C (kd := kd) (hna := hna) X L A w act fr cons).value T φ l =
      ∑ s : Fin 3 × X, (φ (w l s 0) + φ (w l s 1) + φ (w l s 2)) :=
  mk3_value (kd := kd) (hna := hna) w act fr T φ l

theorem mk3C_badMinority (w : L → Fin 3 × X → Fin 3 → ℝ) (act : L → Fin 3 × X → Fin 3 → A) (fr : L → Fin 3 → Prop)
    (cons : L → Fin 3 × X → Fin 3 → Prop) : BadMinority (mk3C (kd := kd) (hna := hna) X L A w act fr cons) :=
  ⟨fun b hb => (mk3_badMinority (kd := kd) (hna := hna) w act fr).lt_half b hb⟩

end Inst3

end Lex.Worlds

namespace Lex.Worlds

namespace Tab3

noncomputable abbrev mk3 (L : Type) (w : L → Fin 3 → Fin 3 → ℝ) (hw : ∀ l s b, w l s b ≤ 0) :
    Contract (Worlds.humans 3) :=
  buildOneBad (n := 3) (by norm_num) L Unit (fun l s b => -w l s b) (fun l s b => by linarith [hw l s b])
    (fun _ _ _ => ()) (fun l s b _ => -(-w l s b) + 0) (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ _ => le_rfl)

variable {L : Type} {w : L → Fin 3 → Fin 3 → ℝ} {hw : ∀ l s b, w l s b ≤ 0}

theorem welfare_mk3 (l : L) (s b : Fin 3) : (mk3 L w hw).welfare l s b = w l s b := neg_neg _

theorem bad_mk3 (s b : Fin 3) : (mk3 L w hw).bad s b ↔ b = s := Iff.rfl

theorem chance_mk3 (b : Fin 3) : (mk3 L w hw).chance b = 1 := rfl

theorem prob_mk3 (s : Fin 3) : (mk3 L w hw).prob s = 1 := rfl

theorem badMinority_mk3 : BadMinority (mk3 L w hw) := oneBad_badMinority (by norm_num) le_rfl

theorem mass_mk3 : Contract.mass (mk3 L w hw) = 3 := by
  show ∑ _s : Fin 3, (1 : ℝ) = 3
  simp

theorem value_mk3 (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk3 L w hw).value T φ l = ∑ s : Fin 3, ∑ b : Fin 3, φ (w l s b) := by
  unfold Contract.value
  rw [upto_humans]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  rw [welfare_mk3, prob_mk3, chance_mk3, one_mul, one_mul]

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

namespace Sym3

noncomputable abbrev mk (σ : Bool → Fin 3 → ℝ) (hσ : ∀ l b, 0 ≤ σ l b) : Contract (humans 3) :=
  buildOneBad (n := 3) (by norm_num) Bool Unit (fun l _ b => σ l b) (fun l _ b => hσ l b) (fun _ _ _ => ())
    (fun l _ b _ => -σ l b) (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => by simp)
    (fun _ _ _ _ => le_rfl)

theorem badMinority_mk (σ : Bool → Fin 3 → ℝ) (hσ : ∀ l b, 0 ≤ σ l b) : BadMinority (mk σ hσ) :=
  oneBad_badMinority (by norm_num) le_rfl

theorem value_mk (σ : Bool → Fin 3 → ℝ) (hσ : ∀ l b, 0 ≤ σ l b) (T : ℕ) (φ : ℝ → ℝ) (l : Bool) :
    (mk σ hσ).value T φ l = 3 * (φ (-σ l 0) + φ (-σ l 1) + φ (-σ l 2)) := by
  simp [Contract.value, upto_humans, Fin.sum_univ_three]
  ring

theorem justified_of_superior {σ : Bool → Fin 3 → ℝ} {hσ : ∀ l b, 0 ≤ σ l b} {l : Bool}
    (h : (mk σ hσ).Superior l (!l)) : (mk σ hσ).Justified l := by
  refine ⟨Set.mem_univ _, fun l' _ hs => ?_⟩
  cases l <;> cases l' <;> first | exact Contract.superior_irrefl _ hs | exact Contract.superior_asymm h hs

theorem superior_mk {σ : Bool → Fin 3 → ℝ} {hσ : ∀ l b, 0 ≤ σ l b} {l l' : Bool}
    (h : ∀ φ, Chooser φ → φ (-σ l' 0) + φ (-σ l' 1) + φ (-σ l' 2) ≤ φ (-σ l 0) + φ (-σ l 1) + φ (-σ l 2))
    (hid : -σ l' 0 + -σ l' 1 + -σ l' 2 < -σ l 0 + -σ l 1 + -σ l 2) : (mk σ hσ).Superior l l' := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id,
    Filter.Eventually.of_forall fun T => ?_⟩
  · rw [value_mk, value_mk]
    linarith [h φ hφ]
  · rw [value_mk, value_mk]
    simp only [id]
    linarith

end Sym3

namespace Two3

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable abbrev M (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) : Contract (pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit Bool Unit w (fun _ _ _ => ()) (fun _ _ => True)

theorem M_badMinority (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) : BadMinority (M (kd := kd) (hna := hna) w) :=
  mk3_badMinority _ _ _

theorem M_justified_iff (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) (l : Bool) :
    (M (kd := kd) (hna := hna) w).Justified l ↔ ¬ (M (kd := kd) (hna := hna) w).Superior (!l) l :=
  mk3_justified_iff _ _ _ l

theorem M_value (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) (T : ℕ) (φ : ℝ → ℝ) (l : Bool) :
    (M (kd := kd) (hna := hna) w).value T φ l = ∑ s : Fin 3 × Unit, (φ (w l s 0) + φ (w l s 1) + φ (w l s 2)) :=
  mk3_value _ _ _ T φ l

theorem M_mass (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) : (M (kd := kd) (hna := hna) w).mass = 3 := by
  change ∑ _s : Fin 3 × Unit, (1 : ℝ) = 3
  simp

open Classical in

theorem M_pBad (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) (o : Fin 3) : Contract.pBad (M (kd := kd) (hna := hna) w) o = 1 := by
  change ∑ s ∈ univ.filter (badJ · o), (1 : ℝ) = 1
  rw [Finset.sum_const, card_badJ]
  simp

theorem sum_states (f : Fin 3 × Unit → ℝ) : ∑ s, f s = f (0, ()) + f (1, ()) + f (2, ()) := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_three]

theorem disj0_12 : Disjoint ({0} : Finset (Fin 3)) {1, 2} := by decide

theorem disj0_2 : Disjoint ({0} : Finset (Fin 3)) {2} := by decide

theorem M_verdict {w : Bool → Fin 3 × Unit → Fin 3 → ℝ} {l : Bool}
    (h : (M (kd := kd) (hna := hna) w).Superior l (!l)) :
    (M (kd := kd) (hna := hna) w).Justified l ∧ ¬ (M (kd := kd) (hna := hna) w).Justified (!l) := by
  refine ⟨(M_justified_iff w l).2 (Contract.superior_asymm h), fun hj => ?_⟩
  have := (M_justified_iff w (!l)).1 hj
  rw [Bool.not_not] at this
  exact this h

section Explicit

variable (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal)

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

theorem mkJ_badMinority (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) : BadMinority (mkJ kd hna w) :=
  ⟨fun b hb => (mk3_badMinority (kd := kd) (hna := hna) (X := Unit) w (fun _ _ _ => ()) (fun _ _ => True)).lt_half b hb⟩

abbrev TLaw := Bool × (Fin 3 × Unit → Fin 3 → ℝ)

noncomputable def tw (base : Bool → Fin 3 × Unit → Fin 3 → ℝ) (l : TLaw) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  base l.1 s b + (l.2 s b - (∑ c, l.2 s c) / 3)

noncomputable abbrev mkT (base : Bool → Fin 3 × Unit → Fin 3 → ℝ) : Contract (pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit TLaw Unit (tw base) (fun _ _ _ => ()) (fun _ _ => True)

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

namespace Four

noncomputable abbrev mk (w : Bool → Fin 4 → Fin 4 → ℝ) (fr : Bool → Fin 4 → Unit → Prop) :
    Contract (humans 4) :=
  Assemble.assemble Bool Set.univ
    { State := Fin 4, states := univ, bad := oneBad 4, some_bad := oneBad_some_bad
      some_good := fun s => (oneBad_some_good (by norm_num) s).imp fun _ hb => ⟨trivial, hb⟩
      bad_possible := fun b _ => oneBad_possible (by norm_num) b
      standing_split := fun L => by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_one]
        exact Finset.card_eq_one.2 ⟨L, by ext; simp⟩
      animal_lower := fun _ _ h _ => by apply le_of_lt; cases h }
    (.table w fun _ _ _ h => (h trivial).elim)
    (N := { free := fr, Measure := Empty, without := fun _ m => m.elim, needs := fun _ _ => ∅ })

variable {w : Bool → Fin 4 → Fin 4 → ℝ} {fr : Bool → Fin 4 → Unit → Prop}

theorem mk_pBad (b : Fin 4) : Contract.pBad (mk w fr) b = 1 := by
  unfold Contract.pBad
  rw [Finset.sum_const, card_oneBad]
  simp

theorem mk_badMinority : BadMinority (mk w fr) :=
  ⟨fun b _ => by
    rw [mk_pBad]
    show (2 : ℝ) * 1 < ∑ _s : Fin 4, (1 : ℝ)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num⟩

theorem mk_upto (T : ℕ) : (humans 4).upto T = univ := upto_humans 4 T

theorem mk_expWelfare {w : Bool → Fin 4 → Fin 4 → ℝ} (hw : ∀ l s b, w l s b = w l 0 b) (l : Bool) (b : Fin 4) :
    (mk w fr).expWelfare l b = 4 * w l 0 b := by
  unfold Contract.expWelfare
  show ∑ s : Fin 4, (1 : ℝ) * w l s b = 4 * w l 0 b
  simp only [one_mul, hw l _ b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

end Four

namespace Space4

abbrev B4 := Fin 4

def placeS : B4 → Place := ![.earth, .earth, .earth, .colony 0]

def genS : B4 → ℕ := ![0, 0, 1, 1]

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

def scopeS : Fin 3 → Set B4 := ![{3}, {0, 1, 2}, Set.univ]

def affectedS : Fin 3 → Set B4 := ![{3}, {0, 1, 2}, Set.univ]

noncomputable abbrev spaceC (L : Type) (F : Set L) (w : L → Fin 4 → B4 → ℝ) (asg : L → Fin 3 → Fin 3) :
    Contract sw :=
  Assemble.assemble L F
    { State := Fin 4, states := Finset.univ, bad := Worlds.oneBad 4, some_bad := Worlds.oneBad_some_bad
      some_good := fun s => (Worlds.oneBad_some_good (by norm_num) s).imp fun _ hb => ⟨trivial, hb⟩
      bad_possible := fun b _ => Worlds.oneBad_possible (by norm_num) b
      standing_split := fun L => by simp, animal_lower := fun _ _ h _ => by apply le_of_lt; cases h }
    (.table w fun _ _ _ h => absurd trivial h)
    (N := { Level := Fin 3, Task := Fin 3, smaller := fun j k => j ≠ 2 ∧ k = 2, scope := scopeS
            affected := affectedS, able := fun j t => affectedS t ⊆ scopeS j, assigned := asg
            smaller_scope := fun _ _ h => by rw [h.2]; simp [scopeS]
            smaller_irrefl := fun _ h => h.1 h.2, able_scope := fun _ _ h => h })

theorem spaceC_badMinority {L : Type} {F : Set L} {w : L → Fin 4 → B4 → ℝ} {asg : L → Fin 3 → Fin 3} :
    BadMinority (spaceC L F w asg) :=
  BadMinority.of_unique (fun b b' _ _ => Worlds.oneBad_chance_eq b b') (by simp) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩

theorem upto_sw {T : ℕ} (hT : 1 ≤ T) : sw.upto T = Finset.univ := by
  ext b
  refine ⟨fun _ => Finset.mem_univ b, fun _ => sw.mem_upto.2 ?_⟩
  fin_cases b <;> simp [genS] <;> omega

theorem spaceC_value {L : Type} {F : Set L} {w : L → Fin 4 → B4 → ℝ} {asg : L → Fin 3 → Fin 3} {T : ℕ}
    (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : L) :
    (spaceC L F w asg).value T φ l = ∑ s : Fin 4, ∑ b : B4, φ (w l s b) := by
  simp only [Contract.value, upto_sw hT]
  simp

end Space4

namespace Trans3

def kdH : Fin 3 → Kind := fun _ => .human

theorem hnaH : ∀ b, kdH b ≠ .animal := fun _ => by simp [kdH]

abbrev TLaw := Bool × (Fin 3 × Unit → Fin 3 → ℝ)

noncomputable def tw (base : Bool → Fin 3 → ℝ) (l : TLaw) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  base l.1 b + (l.2 s b - (∑ c, l.2 s c) / 3)

noncomputable abbrev mkT (base : Bool → Fin 3 → ℝ) : Contract (pers 3 kdH hnaH) :=
  mk3 (kd := kdH) (hna := hnaH) Unit TLaw Unit (tw base) (fun _ _ _ => ()) (fun _ _ => True)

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
