import Lex.MinCascade

namespace Lex.PairRule

open MinCascade

variable {α : Type*}

theorem mem_undom_iff (Ps : List (α → Prop)) (S : Set α) (a : α) :
    a ∈ undom Ps S ↔ a ∈ S ∧ ∀ b ∈ S, ¬ Dom Ps a b := Iff.rfl

theorem crossing_not_dom {Ps : List (α → Prop)} {a b : α} {P Q : α → Prop} (hP : P ∈ Ps) (hQ : Q ∈ Ps)
    (ha : P a) (hb : ¬ P b) (hb' : Q b) (ha' : ¬ Q a) : ¬ Dom Ps a b ∧ ¬ Dom Ps b a :=
  ⟨fun h => hb (h.1 P hP ha), fun h => ha' (h.1 Q hQ hb')⟩

theorem pair_both {Ps : List (α → Prop)} {a b : α} {P Q : α → Prop} (hP : P ∈ Ps) (hQ : Q ∈ Ps)
    (ha : P a) (hb : ¬ P b) (hb' : Q b) (ha' : ¬ Q a) : undom Ps {a, b} = {a, b} :=
  undom_conflict Ps hP hQ ha hb hb' ha'

theorem crossing_mem_iff {Ps : List (α → Prop)} {S : Set α} {a b : α} {P Q : α → Prop} (hP : P ∈ Ps)
    (hQ : Q ∈ Ps) (ha : P a) (hb : ¬ P b) (hb' : Q b) (ha' : ¬ Q a) (haS : a ∈ S) :
    a ∈ undom Ps S ↔ ∀ c ∈ S, c ≠ b → ¬ Dom Ps a c :=
  ⟨fun h c hc _ => h.2 c hc, fun h => ⟨haS, fun c hc => by
    by_cases hcb : c = b
    · subst hcb; exact (crossing_not_dom hP hQ ha hb hb' ha').1
    · exact h c hc hcb⟩⟩

theorem crossing_both_removed {Ps : List (α → Prop)} {S : Set α} {a b c : α} (hc : c ∈ S)
    (hac : Dom Ps a c) (hbc : Dom Ps b c) : a ∉ undom Ps S ∧ b ∉ undom Ps S :=
  ⟨fun h => h.2 c hc hac, fun h => h.2 c hc hbc⟩

theorem _root_.Lex.Contract.mem_orderOfDecision_iff {W : World} (C : Contract W)
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) (l : C.Law) :
    l ∈ C.OrderOfDecision A S compt lift t ↔
      l ∈ S ∧ ∀ l' ∈ S, ¬ Dom (C.odTests A S compt lift t) l l' := Iff.rfl

def tests (pr : α → Finset (Fin 4)) : List (α → Prop) := List.ofFn fun i : Fin 4 => fun a => i ∈ pr a

theorem mem_tests_iff (pr : α → Finset (Fin 4)) (P : α → Prop) :
    P ∈ tests pr ↔ ∃ i : Fin 4, (fun x => i ∈ pr x) = P := by
  constructor
  · intro h
    simp only [tests] at h
    simp at h
    rcases h with rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  · rintro ⟨i, rfl⟩
    simp only [tests]
    fin_cases i <;> simp

theorem dom_tests_iff (pr : α → Finset (Fin 4)) (a b : α) : Dom (tests pr) a b ↔ pr a ⊂ pr b := by
  constructor
  · rintro ⟨h1, P, hP, hPb, hPa⟩
    obtain ⟨i, rfl⟩ := (mem_tests_iff pr P).1 hP
    have hb : i ∈ pr b := hPb
    have ha : i ∉ pr a := hPa
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun h => ha (h ▸ hb)⟩
    exact h1 (fun x => j ∈ pr x) ((mem_tests_iff pr _).2 ⟨j, rfl⟩) hj
  · intro h
    obtain ⟨i, hib, hia⟩ := Finset.exists_of_ssubset h
    refine ⟨fun P hP hPa => ?_, fun x => i ∈ pr x, (mem_tests_iff pr _).2 ⟨i, rfl⟩, hib, hia⟩
    obtain ⟨j, rfl⟩ := (mem_tests_iff pr P).1 hP
    exact h.1 hPa

def prof127 : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1, 2}
  | 1 => {0, 2, 3}
  | 2 => {0, 1, 2, 3}

def prof21 : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1, 2}
  | 1 => {1, 2, 3}
  | 2 => {0, 1, 2, 3}

theorem undom_tests_iff (pr : Fin 3 → Finset (Fin 4)) (S : Set (Fin 3)) (a : Fin 3) :
    a ∈ undom (tests pr) S ↔ a ∈ S ∧ ∀ b ∈ S, ¬ pr a ⊂ pr b := by
  simp only [mem_undom_iff, dom_tests_iff]

def pair : Finset (Fin 3) := {0, 1}

theorem art127_pair : undom (tests prof127) (pair : Set (Fin 3)) = (pair : Set (Fin 3)) := by
  ext a; rw [undom_tests_iff]; simp only [Finset.mem_coe]; revert a; decide

theorem art127_with_price : undom (tests prof127) Set.univ = {2} := by
  ext a; rw [undom_tests_iff]; simp only [Set.mem_univ, true_and, Set.mem_singleton_iff, forall_const]; revert a; decide

theorem art21_pair : undom (tests prof21) (pair : Set (Fin 3)) = (pair : Set (Fin 3)) := by
  ext a; rw [undom_tests_iff]; simp only [Finset.mem_coe]; revert a; decide

theorem art21_with_rival : undom (tests prof21) Set.univ = {2} := by
  ext a; rw [undom_tests_iff]; simp only [Set.mem_univ, true_and, Set.mem_singleton_iff, forall_const]; revert a; decide

end Lex.PairRule
