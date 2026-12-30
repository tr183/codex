import Lex.FloorScope
import Lex.SmallTable

namespace Lex.BeatenFloor

open Contract MinCascade

variable {W : World} {C : Contract W} {t : ℝ}

def Beaten (C : Contract W) : Prop := ∀ l ∈ C.feasible, C.Justified l ∨ ∃ l', C.Justified l' ∧ C.Superior l' l

theorem beaten_of_finite (hfin : C.feasible.Finite) : Beaten C := fun l hl => by
  obtain ⟨m, hm, h | h⟩ := exists_justified_above hfin hl
  · exact Or.inl (h ▸ hm)
  · exact Or.inr ⟨m, hm, h⟩

theorem exists_justified_floor_of_beaten (hab : Beaten C) (h : ∃ l ∈ C.feasible, Floor C t l) :
    ∃ l, C.Justified l ∧ Floor C t l := by
  obtain ⟨l, hl, hf⟩ := h
  rcases hab l hl with hj | ⟨l', hj, hs⟩
  · exact ⟨l, hj, hf⟩
  · exact ⟨l', hj, floor_of_superior hf hs⟩

theorem not_all_below (hab : Beaten C) (h : ∃ l ∈ C.feasible, Floor C t l) {S : Set C.Law}
    (hS : ∀ l, C.Justified l → l ∈ S) : ¬ ∀ l ∈ S, ¬ Floor C t l := by
  obtain ⟨l, hj, hf⟩ := exists_justified_floor_of_beaten hab h
  exact fun hn => hn l (hS l hj) hf

theorem pair_not_both_below (hab : Beaten C) (h : ∃ l ∈ C.feasible, Floor C t l) {a b : C.Law}
    (hS : ∀ l, C.Justified l → l = a ∨ l = b) : Floor C t a ∨ Floor C t b := by
  obtain ⟨l, hj, hf⟩ := exists_justified_floor_of_beaten hab h
  rcases hS l hj with rfl | rfl
  · exact Or.inl hf
  · exact Or.inr hf

theorem sustainable_of_beaten (hab : Beaten C) :
    Sustainable.SustainableOn C {l | C.Justified l} t ↔ Sustainable.SustainableLevel C t := by
  constructor
  · rintro ⟨⟨l, hl, hf⟩, hmax⟩
    refine ⟨⟨l, hl.1, hf⟩, fun m hm t' hf' => ?_⟩
    obtain ⟨k, hk, hfk⟩ := exists_justified_floor_of_beaten hab ⟨m, hm, hf'⟩
    exact hmax k hk t' hfk
  · rintro ⟨h, hmax⟩
    exact ⟨exists_justified_floor_of_beaten hab h, fun l hl => hmax l hl.1⟩

theorem exists_justified_near (hab : Beaten C) {L : ℝ} (h : ∀ ε > 0, ∃ l ∈ C.feasible, Floor C (L - ε) l) :
    ∀ ε > 0, ∃ l, C.Justified l ∧ Floor C (L - ε) l :=
  fun ε hε => exists_justified_floor_of_beaten hab (h ε hε)

theorem od_meets_floor_of_beaten (hab : Beaten C) (h : ∃ l ∈ C.feasible, Floor C t l)
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (compt : C.State → W.Being → Prop) :
    ∃ l ∈ OrderOfDecision C A {l | C.Justified l} compt t, Floor C t l :=
  FloorScope.exists_undom_of_test_any ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))))
    (exists_justified_floor_of_beaten hab h)

section Generic

variable {α : Type*}

theorem undom_cons_of_follows (Q : α → Prop) (Ps : List (α → Prop)) {S : Set α}
    (h : ∀ a ∈ S, ∀ b ∈ S, (∀ P ∈ Ps, P a → P b) → Q a → Q b) : undom (Q :: Ps) S = undom Ps S := by
  have key : ∀ a ∈ S, ∀ b ∈ S, (Dom (Q :: Ps) a b ↔ Dom Ps a b) := by
    intro a ha b hb
    constructor
    · rintro ⟨h1, P, hP, h2, h3⟩
      have h1' : ∀ P ∈ Ps, P a → P b := fun P hP => h1 P (List.mem_cons_of_mem _ hP)
      refine ⟨h1', ?_⟩
      rcases List.mem_cons.1 hP with rfl | hP
      · by_contra hn
        push Not at hn
        exact h3 (h b hb a ha hn h2)
      · exact ⟨P, hP, h2, h3⟩
    · rintro ⟨h1, P, hP, h2⟩
      refine ⟨fun R hR => ?_, P, List.mem_cons_of_mem _ hP, h2⟩
      rcases List.mem_cons.1 hR with rfl | hR
      · exact h a ha b hb h1
      · exact h1 R hR
  ext a
  exact ⟨fun ⟨ha, hd⟩ => ⟨ha, fun b hb d => hd b hb ((key a ha b hb).2 d)⟩,
    fun ⟨ha, hd⟩ => ⟨ha, fun b hb d => hd b hb ((key a ha b hb).1 d)⟩⟩

theorem undom_append_of_follows (Qs Ps : List (α → Prop)) {S : Set α}
    (h : ∀ Q ∈ Qs, ∀ a ∈ S, ∀ b ∈ S, (∀ P ∈ Ps, P a → P b) → Q a → Q b) : undom (Qs ++ Ps) S = undom Ps S := by
  induction Qs with
  | nil => rfl
  | cons Q Qs ih =>
    rw [List.cons_append, undom_cons_of_follows Q _ fun a ha b hb hP =>
      h Q (List.mem_cons_self ..) a ha b hb fun P hP' => hP P (List.mem_append_right _ hP')]
    exact ih fun R hR => h R (List.mem_cons_of_mem _ hR)

theorem undom_cons_of_const (Q : α → Prop) (Ps : List (α → Prop)) {S : Set α}
    (hc : ∀ a ∈ S, ∀ b ∈ S, (Q a ↔ Q b)) : undom (Q :: Ps) S = undom Ps S :=
  undom_cons_of_follows Q Ps fun a ha b hb _ => (hc a ha b hb).1

theorem follows_example : undom [fun n : ℕ => 2 ≤ n, fun n => 3 ≤ n, fun n => n ≤ 4] {0, 1, 3, 4, 5} =
      undom [fun n : ℕ => 3 ≤ n, fun n => n ≤ 4] {0, 1, 3, 4, 5} ∧ ¬ (2 ≤ 1 ↔ 2 ≤ 3) := by
  refine ⟨undom_cons_of_follows _ _ fun a ha b hb h h2 => ?_, by norm_num⟩
  have h3 := h _ (List.mem_cons_self ..)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  have : 3 ≤ b := h3 (by omega)
  show 2 ≤ b
  omega

end Generic

namespace Example

open Checks.TwoOffices (world)

noncomputable abbrev con (f : ℕ → ℝ) : Contract world := SmallTable.mk fun n (_ : Fin 3) (_ : Fin 5) => f n

theorem superior_of_lt {f : ℕ → ℝ} {m n : ℕ} (h : f n < f m) : (con f).Superior m n :=
  superiorP_of_le (fun _ _ => h.le) ⟨(0 : Fin 3), (0 : Fin 5), h⟩

theorem not_superior_of_le {f : ℕ → ℝ} {m n : ℕ} (h : f m ≤ f n) : ¬ (con f).Superior m n := fun hs => by
  obtain ⟨φ, hφ, hT⟩ := hs.2
  obtain ⟨T, hT⟩ := hT.exists
  rw [SmallTable.value_eq, SmallTable.value_eq] at hT
  exact absurd hT (not_lt.2 (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hφ.1 h))

theorem infinite_example : Beaten (con fun n => -(n : ℝ)) ∧ ¬ (con fun n => -(n : ℝ)).feasible.Finite ∧
    ∃ l, (con fun n => -(n : ℝ)).Justified l ∧ Floor (con fun n => -(n : ℝ)) 0 l := by
  have h0 : (con fun n => -(n : ℝ)).Justified (0 : ℕ) := ⟨Set.mem_univ _, fun m _ =>
    not_superior_of_le (f := fun n => -(n : ℝ)) (m := m) (n := 0) (by simp)⟩
  have hab : Beaten (con fun n => -(n : ℝ)) := fun (l : ℕ) _ => by
    rcases Nat.eq_zero_or_pos l with e | e
    · exact Or.inl (by rw [e]; exact h0)
    · exact Or.inr ⟨(0 : ℕ), h0, superior_of_lt (f := fun n => -(n : ℝ)) (by simpa using e)⟩
  refine ⟨hab, fun h => Set.infinite_univ (α := ℕ) h, exists_justified_floor_of_beaten hab ⟨(0 : ℕ), Set.mem_univ _,
    fun _ _ => ?_⟩⟩
  show (0 : ℝ) ≤ -((0 : ℕ) : ℝ)
  simp

theorem condition_needed : (∀ t : ℝ, ∃ l ∈ (con fun n => (n : ℝ)).feasible, Floor (con fun n => (n : ℝ)) t l) ∧
    ∀ l, ¬ (con fun n => (n : ℝ)).Justified l := by
  refine ⟨fun t => ?_, fun (l : ℕ) h => h.2 (l + 1 : ℕ) (Set.mem_univ _)
    (superior_of_lt (f := fun n => (n : ℝ)) (by push_cast; linarith))⟩
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact ⟨n, Set.mem_univ _, fun _ _ => hn⟩

end Example

end Lex.BeatenFloor
