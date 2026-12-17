import Mathlib
import Lex.Capacity

namespace Lex.Viability

open Lex.Capacity

section General

variable {S Act : Type}

def oneStep (menu : S → List Act) (next : S → Act → List (Option S)) : Arena S S Act where
  start := id
  menu := menu
  out s a := (next s a).map fun o => match o with
    | some t => Res.done t
    | none => Res.fail

def okNext (K : S → Bool) : Option S → Bool
  | some t => K t
  | none => false

def Op (menu : S → List Act) (next : S → Act → List (Option S)) (K : S → Bool) : S → Bool :=
  fun s => (menu s).any fun a => (next s a).all (okNext K)

theorem Phi_oneStep (menu : S → List Act) (next : S → Act → List (Option S)) (K : S → Bool) :
    Phi (oneStep menu next) false 1 K = Op menu next K := by
  funext s
  simp only [Phi, B, oneStep, Op, id, Bool.false_eq_true, ↓reduceIte]
  congr 1
  funext a
  simp only [good, List.all_map]
  congr 1
  funext o
  cases o <;> rfl

theorem Kj_oneStep (menu : S → List Act) (next : S → Act → List (Option S)) (j : ℕ) :
    Kj (oneStep menu next) false 1 (j + 1) = Op menu next (Kj (oneStep menu next) false 1 j) := by
  rw [Kj_succ, Phi_oneStep]

theorem refute_succ (menu : S → List Act) (next : S → Act → List (Option S)) (j : ℕ) (s : S) :
    Kj (oneStep menu next) false 1 (j + 1) s = false ↔
      ∀ a ∈ menu s, ∃ o ∈ next s a, o = none ∨ ∃ t, o = some t ∧ Kj (oneStep menu next) false 1 j t = false := by
  rw [Kj_oneStep]
  simp only [Op, List.any_eq_false, List.all_eq_true, not_forall, Bool.not_eq_true]
  constructor
  · intro h a ha
    obtain ⟨o, ho, hf⟩ := h a ha
    refine ⟨o, ho, ?_⟩
    cases o with
    | none => exact Or.inl rfl
    | some t => exact Or.inr ⟨t, rfl, hf⟩
  · intro h a ha
    obtain ⟨o, ho, hf⟩ := h a ha
    refine ⟨o, ho, ?_⟩
    rcases hf with rfl | ⟨t, rfl, ht⟩
    · rfl
    · exact ht

variable [Fintype S]

theorem kernel_fixed (menu : S → List Act) (next : S → Act → List (Option S)) :
    Op menu next (Kstar (oneStep menu next) false 1) = Kstar (oneStep menu next) false 1 := by
  rw [← Phi_oneStep]; exact Kstar_fixed _ false 1

theorem kernel_greatest (menu : S → List Act) (next : S → Act → List (Option S)) {K : S → Bool}
    (hK : Sub K (Op menu next K)) : Sub K (Kstar (oneStep menu next) false 1) := by
  apply Kstar_greatest
  rw [Phi_oneStep]; exact hK

theorem kernel_iff (menu : S → List Act) (next : S → Act → List (Option S)) (s : S) :
    Kstar (oneStep menu next) false 1 s = true ↔ ∀ j, Kj (oneStep menu next) false 1 j s = true :=
  mem_Kstar_iff _ false 1 s

theorem refute_kernel (menu : S → List Act) (next : S → Act → List (Option S)) (s : S) :
    Kstar (oneStep menu next) false 1 s = false ↔
      ∀ a ∈ menu s, ∃ o ∈ next s a, o = none ∨ ∃ t, o = some t ∧ Kstar (oneStep menu next) false 1 t = false := by
  conv_lhs => rw [← kernel_fixed]
  simp only [Op, List.any_eq_false, List.all_eq_true, not_forall, Bool.not_eq_true]
  constructor
  · intro h a ha
    obtain ⟨o, ho, hf⟩ := h a ha
    refine ⟨o, ho, ?_⟩
    cases o with
    | none => exact Or.inl rfl
    | some t => exact Or.inr ⟨t, rfl, hf⟩
  · intro h a ha
    obtain ⟨o, ho, hf⟩ := h a ha
    refine ⟨o, ho, ?_⟩
    rcases hf with rfl | ⟨t, rfl, ht⟩
    · rfl
    · exact ht

end General

abbrev St := Bool × Fin 9

def arrivals : Bool → Bool → ℕ
  | true, false => 1
  | false, false => 11
  | _, true => 13

def regNext (s : St) (e : Bool) : List (Option St) :=
  if h : s.2.val + arrivals s.1 e - 8 ≤ 8 then [some (e, ⟨s.2.val + arrivals s.1 e - 8, by omega⟩)] else [none]

def regMenu : St → List Bool := fun _ => [false, true]

abbrev Reg := oneStep regMenu regNext

def allSt : List St := [true, false].flatMap fun m => (List.finRange 9).map fun q => (m, q)

theorem hallSt : ∀ s, s ∈ allSt := by decide

def KL : List St := [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (true, 8),
  (false, 0), (false, 1), (false, 2), (false, 3)]

def L1 : List St := KL ++ [(false, 4), (false, 5)]

theorem reg_kernel : Kstar Reg false 1 = ofList KL := by
  rw [Kstar_cert Reg false 1 hallSt [L1, KL] (by decide)]; rfl

theorem reg_round_one : Kj Reg false 1 1 = ofList L1 :=
  Kj_step Reg false 1 hallSt (Kj_zero Reg false 1 hallSt) (by decide)

theorem stale_max (q : Fin 9) : Kstar Reg false 1 (false, q) = decide (q.val ≤ 3) := by
  rw [reg_kernel]; revert q; decide

theorem current_all (q : Fin 9) : Kstar Reg false 1 (true, q) = true := by
  rw [reg_kernel]; revert q; decide

theorem three_standard :
    regNext (true, 0) false = [some (false, 0)] ∧ regNext (false, 0) false = [some (false, 3)] ∧
      regNext (false, 3) false = [some (false, 6)] := by decide

theorem warning_before_breach :
    (6 : ℕ) ≤ 8 ∧ (∀ e, regNext (false, 6) e = [none]) ∧ Kj Reg false 1 1 (false, 6) = false ∧
      Kstar Reg false 1 (false, 6) = false := by
  refine ⟨by norm_num, by decide, ?_, ?_⟩
  · rw [reg_round_one]; decide
  · rw [reg_kernel]; decide

theorem repair_at_three :
    Kstar Reg false 1 (false, 3) = true ∧ regNext (false, 3) false = [some (false, 6)] ∧
      Kstar Reg false 1 (false, 6) = false ∧ regNext (false, 3) true = [some (true, 8)] ∧
      Kstar Reg false 1 (true, 8) = true := by
  rw [reg_kernel]; decide

theorem pending_not_sufficient : Kstar Reg false 1 (true, 8) = true ∧ Kstar Reg false 1 (false, 6) = false := by
  rw [reg_kernel]; decide

theorem two_enhanced_fail : ∀ s : St, ∀ t : St, some t ∈ regNext s true → regNext t true = [none] := by decide

def run : St → List Bool → Option St
  | s, [] => some s
  | s, e :: es => match regNext s e with
    | [some t] => if t ∈ KL then run t es else none
    | _ => none

theorem run_append : ∀ (s : St) (xs ys : List Bool), run s (xs ++ ys) = (run s xs).bind fun t => run t ys
  | s, [], ys => rfl
  | s, e :: xs, ys => by
    simp only [List.cons_append, run]
    split
    · split
      · exact run_append _ xs ys
      · rfl
    · rfl

def R7 : List St := [(true, 0), (false, 0), (true, 5), (false, 3), (true, 8), (false, 1), (true, 6)]

def pot : St → ℤ
  | (true, 0) => 0
  | (false, 0) => -2
  | (true, 5) => 1
  | (false, 3) => -4
  | (true, 8) => -1
  | (false, 1) => -3
  | (true, 6) => 0
  | _ => 0

theorem step_pot : ∀ s ∈ R7, ∀ e : Bool, ∀ t : St, regNext s e = [some t] → t ∈ KL →
    t ∈ R7 ∧ pot t ≤ pot s + 5 * (e.toNat : ℤ) - 2 := by decide

theorem pot_ge : ∀ s ∈ R7, -4 ≤ pot s := by decide

theorem run_pot : ∀ (es : List Bool) (s t : St), s ∈ R7 → run s es = some t →
    2 * (es.length : ℤ) ≤ 5 * (es.count true : ℤ) + pot s + 4
  | [], s, t, hs, _ => by have := pot_ge s hs; simp; omega
  | e :: es, s, t, hs, h => by
    simp only [run] at h
    split at h
    · rename_i u hu
      split at h
      · rename_i huK
        obtain ⟨hu7, hpot⟩ := step_pot s hs e u hu huK
        have ih := run_pot es u t hu7 h
        cases e <;> simp at ih hpot ⊢ <;> omega
      · exact absurd h (by simp)
    · exact absurd h (by simp)

theorem least_share (es : List Bool) (t : St) (h : run (true, 0) es = some t) :
    2 * es.length ≤ 5 * es.count true + 4 := by
  have := run_pot es (true, 0) t (by decide) h
  simp [pot] at this
  omega

def blk : List Bool := [false, false, true, false, true]

theorem blk_first : run (true, 0) blk = some (true, 6) := by decide

theorem blk_cycle : run (true, 6) blk = some (true, 6) := by decide

theorem late_schedule : ∀ k : ℕ, run (true, 0) (List.flatten (List.replicate (k + 1) blk)) = some (true, 6)
  | 0 => by simpa using blk_first
  | k + 1 => by
    rw [List.replicate_succ', List.flatten_append, run_append, late_schedule k]
    simpa using blk_cycle

theorem blk_share : blk.length = 5 ∧ blk.count true = 2 := by decide

end Lex.Viability
