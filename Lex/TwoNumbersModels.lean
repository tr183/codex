import Lex.TwoNumbers
import Lex.CaptureChance
import Lex.ClearingSurplus
import Lex.Worlds

namespace Lex.TwoNumbersModels

open Finset Contract TwoNumbers CaptureChance

theorem trait_splits :
    (¬ ∀ φ, Chooser φ → 0 ≤ (-20 : ℝ) * (φ (-2) - φ (-2 - 1)) - (-15) * (φ 0 - φ (0 - 2))) ∧
      (¬ ∀ φ, Chooser φ → 0 ≤ (20 : ℝ) * (φ (-2) - φ (-2 - 1)) - 15 * (φ 0 - φ (0 - 2))) ∧
      (-20 : ℝ) * (-2 - (-2 - 1)) - (-15) * (0 - (0 - 2)) = 10 := by
  refine ⟨?_, ?_, by norm_num⟩ <;>
  · rw [gain_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num

theorem trait_weighed : ∀ φ, Chooser φ → 0 ≤ (-20 : ℝ) * (φ 3 - φ (3 - 1)) - (-15) * (φ 0 - φ (0 - 2)) :=
  (gain_iff_deep_harm (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

def guilty (s : Fin 3) (_ : Unit) : Prop := s = 0 ∨ s = 1

def found (l : Bool) (s : Fin 3) (_ : Unit) : Prop := s = 0 ∨ (l = true ∧ s = 2)

def wFind (l : Bool) (s b : Fin 3) : ℝ :=
  if b = 0 then (if s = 0 ∨ (l = true ∧ s = 2) then -3 else 0) else if b = 1 then (if s = 1 then -1 else 0) else 0

theorem cases_find : Cases (Worlds.Gen3.econS Bool Set.univ wFind) (univ : Finset Unit) (fun _ => (0 : Fin 3))
    (fun _ => (1 : Fin 3)) guilty (found true) true false (found false) 0 3 0 1 1 where
  acc_inj := fun _ _ _ _ _ => rfl
  vic_inj := fun _ _ _ _ _ => rfl
  apart := fun _ _ _ _ => by decide
  weight := fun _ _ => by norm_num
  party := fun s _ _ => by
    change (found true s () → wFind true s 0 = 0 - 3) ∧ (¬ found true s () → wFind true s 0 = 0)
    fin_cases s <;> simp [found, wFind]
  party' := fun s _ _ => by
    change (found false s () → wFind false s 0 = 0 - 3) ∧ (¬ found false s () → wFind false s 0 = 0)
    fin_cases s <;> simp [found, wFind]
  victim := fun s _ _ => by
    change (guilty s () ∧ ¬ found true s () → wFind true s 1 = 0 - 1) ∧
      (¬ (guilty s () ∧ ¬ found true s ()) → wFind true s 1 = 0)
    fin_cases s <;> simp [found, guilty, wFind]
  victim' := fun s _ _ => by
    change (guilty s () ∧ ¬ found false s () → wFind false s 1 = 0 - 1) ∧
      (¬ (guilty s () ∧ ¬ found false s ()) → wFind false s 1 = 0)
    fin_cases s <;> simp [found, guilty, wFind]
  outside := fun s x h => by
    have h0 : x ≠ (0 : Fin 3) := (h () (mem_univ _)).1
    have h1 : x ≠ (1 : Fin 3) := (h () (mem_univ _)).2
    change wFind false s x = wFind true s x
    simp [wFind, h0, h1]

example : (Worlds.Gen3.econS Bool Set.univ wFind).Superior false true := by
  classical
  refine (cases_superior_iff cases_find one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 ?_
  have c1 : count (Worlds.Gen3.econS Bool Set.univ wFind) (univ : Finset Unit) (fun _ => (0 : Fin 3)) (found true) =
    2 := by
    unfold count
    simp only [Finset.univ_unique, Finset.sum_singleton]
    refine (Fin.sum_univ_three _).trans ?_
    simp +decide [found]; norm_num
  have c2 : count (Worlds.Gen3.econS Bool Set.univ wFind) (univ : Finset Unit) (fun _ => (0 : Fin 3)) (found false) =
    1 := by
    unfold count
    simp only [Finset.univ_unique, Finset.sum_singleton]
    refine (Fin.sum_univ_three _).trans ?_
    simp +decide [found]
  have c3 : ∀ l, count (Worlds.Gen3.econS Bool Set.univ wFind) (univ : Finset Unit) (fun _ => (0 : Fin 3))
      (fun s k => guilty s k ∧ found l s k) = 1 := fun l => by
    unfold count
    simp only [Finset.univ_unique, Finset.sum_singleton]
    refine (Fin.sum_univ_three _).trans ?_
    cases l <;> simp +decide [found, guilty]
  rw [c1, c2, c3, c3]
  norm_num

def wDeep (l : Bool) (s b : Fin 3) : ℝ :=
  if b = 0 then (if s = 0 ∨ (l = true ∧ s = 1) then 4 else 5)
  else if b = 1 then (if s = 1 ∧ l = false then -4 else 0) else 0

def foundD (l : Bool) (s : Fin 3) (_ : Unit) : Prop := s = 0 ∨ (l = true ∧ s = 1)

example : (Worlds.Gen3.econS Bool Set.univ wDeep).Prefers true false := by
  classical
  have hc : Cases (Worlds.Gen3.econS Bool Set.univ wDeep) (univ : Finset Unit) (fun _ => (0 : Fin 3))
      (fun _ => (1 : Fin 3)) guilty (foundD false) false true (foundD true) 5 1 0 4 1 :=
    { acc_inj := fun _ _ _ _ _ => rfl
      vic_inj := fun _ _ _ _ _ => rfl
      apart := fun _ _ _ _ => by decide
      weight := fun _ _ => by norm_num
      party := fun s _ _ => by
        change (foundD false s () → wDeep false s 0 = 5 - 1) ∧ (¬ foundD false s () → wDeep false s 0 = 5)
        fin_cases s <;> simp [foundD, wDeep]
        norm_num
      party' := fun s _ _ => by
        change (foundD true s () → wDeep true s 0 = 5 - 1) ∧ (¬ foundD true s () → wDeep true s 0 = 5)
        fin_cases s <;> simp [foundD, wDeep] <;> norm_num
      victim := fun s _ _ => by
        change (guilty s () ∧ ¬ foundD false s () → wDeep false s 1 = 0 - 4) ∧
          (¬ (guilty s () ∧ ¬ foundD false s ()) → wDeep false s 1 = 0)
        fin_cases s <;> simp [foundD, guilty, wDeep]
      victim' := fun s _ _ => by
        change (guilty s () ∧ ¬ foundD true s () → wDeep true s 1 = 0 - 4) ∧
          (¬ (guilty s () ∧ ¬ foundD true s ()) → wDeep true s 1 = 0)
        fin_cases s <;> simp [foundD, guilty, wDeep]
      outside := fun s x h => by
        have h0 : x ≠ (0 : Fin 3) := (h () (mem_univ _)).1
        have h1 : x ≠ (1 : Fin 3) := (h () (mem_univ _)).2
        change wDeep true s x = wDeep false s x
        simp [wDeep, h0, h1] }
  refine (cases_prefers_iff_deep_harm hc one_pos one_pos (by norm_num) (by norm_num) (by norm_num)).2 ?_
  have c1 : ∀ l, count (Worlds.Gen3.econS Bool Set.univ wDeep) (univ : Finset Unit) (fun _ => (0 : Fin 3)) (foundD l) =
      if l then 2 else 1 := fun l => by
    unfold count
    simp only [Finset.univ_unique, Finset.sum_singleton]
    refine (Fin.sum_univ_three _).trans ?_
    cases l <;> simp +decide [foundD]
    norm_num
  have c2 : ∀ l, count (Worlds.Gen3.econS Bool Set.univ wDeep) (univ : Finset Unit) (fun _ => (0 : Fin 3))
      (fun s k => guilty s k ∧ foundD l s k) = if l then 2 else 1 := fun l => by
    unfold count
    simp only [Finset.univ_unique, Finset.sum_singleton]
    refine (Fin.sum_univ_three _).trans ?_
    cases l <;> simp +decide [foundD, guilty]
    norm_num
  rw [c1, c1, c2, c2]
  norm_num

example : ¬ (Worlds.Gen3.econS Bool Set.univ wFind).Superior true false := by
  classical
  refine trait_aside_unbeaten (G := ({0, 1} : Finset (Fin 3))) (v := -3)
    (found := fun s b => b = (0 : Fin 3) ∧ s = (0 : Fin 3))
    (found' := fun s b => b = (0 : Fin 3) ∧ (s = (0 : Fin 3) ∨ s = (2 : Fin 3))) ?_ ?_ ?_ ?_ (Or.inl ?_)
  · intro s b hb
    have h0 : b ≠ (0 : Fin 3) := fun h => hb (by rw [h]; decide)
    have h1 : b ≠ (1 : Fin 3) := fun h => hb (by rw [h]; decide)
    change wFind true s b = wFind false s b
    simp [wFind, h0, h1]
  · rintro s b - ⟨rfl, rfl⟩
    change wFind false 0 0 = -3
    simp [wFind]
  · intro s b hb hn
    change -3 < wFind false s b
    fin_cases s <;> fin_cases b <;> simp_all [wFind]
  · rintro s b - ⟨rfl, h⟩
    change wFind true s 0 ≤ -3
    rcases h with rfl | rfl <;> simp [wFind]
  · unfold findings
    rw [Finset.sum_product, Finset.sum_product]
    refine ((Fin.sum_univ_three _).trans_lt ?_).trans_eq (Fin.sum_univ_three _).symm
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp +decide

def wDread (l : Bool) (s b : Fin 3) : ℝ := if b = 0 ∧ s = 0 then (if l then -4 else -3) else 0

example : ¬ (Worlds.Gen3.econS Bool Set.univ wDread).Prefers true false := by
  refine not_prefers_of_dread (G := ({0} : Finset (Fin 3))) (v := -3) (s := (0 : Fin 3)) (b := (0 : Fin 3)) ?_ ?_
    (Finset.mem_singleton_self _) ?_
  · intro s b hb
    have h0 : b ≠ (0 : Fin 3) := fun h => hb (Finset.mem_singleton.2 h)
    change wDread true s b = wDread false s b
    simp [wDread, h0]
  · intro s b _
    change -3 ≤ wDread false s b
    unfold wDread
    by_cases h : b = 0 ∧ s = 0
    · rw [ite_eq_left h]; norm_num
    · rw [ite_eq_right h]; norm_num
  · change wDread true 0 0 < -3
    norm_num [wDread]

def sTrial (l : Bool) (s b : Fin 2) : ℝ := if b = 0 then (if l = true ∨ s = 0 then 3 else 0) else 0

theorem sTrial_nonneg (l : Bool) (s b : Fin 2) : 0 ≤ sTrial l s b := by unfold sTrial; split_ifs <;> norm_num

noncomputable def vTrial : DueProcess.Verdicts (DueProcess.mk2 Bool Unit sTrial sTrial_nonneg fun _ _ _ => ()) true
    false where
  accused := (0 : Fin 2)
  victim := (1 : Fin 2)
  ne := by decide
  off := fun s => s = (0 : Fin 2)
  off' := fun s => s = (0 : Fin 2)
  conv := fun _ => True
  conv' := fun s => s = (0 : Fin 2)
  wA := 0
  pen := 3
  wV := 0
  harm := 1
  pen_pos := by norm_num
  harm_pos := by norm_num
  acc := fun s => by change -sTrial true s 0 = _; simp [sTrial]
  acc' := fun s => by change -sTrial false s 0 = _; simp [sTrial]
  vic := fun s => by change -sTrial true s 1 = _; simp [sTrial]
  vic' := fun s => by change -sTrial false s 1 = _; simp [sTrial]
  other := fun s b h0 h1 => by
    fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1

example : (DueProcess.mk2 Bool Unit sTrial sTrial_nonneg fun _ _ _ => ()).Superior false true := by
  classical
  have h1 : vTrial.dConv = 1 := by
    unfold DueProcess.Verdicts.dConv
    refine (Fin.sum_univ_two _).trans ?_
    simp +decide [vTrial]
  have h2 : vTrial.dG = 0 := by
    unfold DueProcess.Verdicts.dG
    refine (Fin.sum_univ_two _).trans ?_
    simp +decide [vTrial]
  refine (vTrial.superior_iff_two_numbers ⟨fun s => Iff.rfl, fun s => Iff.rfl⟩ le_rfl (by norm_num [vTrial])).2 ?_
  rw [h1, h2]
  refine ⟨⟨zero_le_one, ?_⟩, Or.inl one_ne_zero⟩
  have := (DueProcess.mk2 Bool Unit sTrial sTrial_nonneg fun _ _ _ => ()).chance_pos vTrial.accused
  have := (DueProcess.mk2 Bool Unit sTrial sTrial_nonneg fun _ _ _ => ()).chance_pos vTrial.victim
  have := vTrial.pen_pos
  have := vTrial.harm_pos
  positivity

def wCapt (l : Bool) (s b : Fin 3) : ℝ := if b = 1 then (if l then (if s = 0 then -5 else 0) else -1) else 0

theorem suff_capt (l : Bool) (s b : Fin 3) :
    (Worlds.Gen3.econS Bool Set.univ wCapt).suffering l s b = max (-(wCapt l s b)) 0 := rfl

theorem capture_model : Capture (Worlds.Gen3.econS Bool Set.univ wCapt) true false ({1} : Finset (Fin 3))
    (fun s => s = (0 : Fin 3)) (1 / 3) 5 1 where
  state := ⟨(0 : Fin 3)⟩
  some := ⟨_, Finset.mem_singleton_self _⟩
  market := fun s b hb => by rw [Finset.mem_singleton.1 hb, suff_capt]; simp [wCapt]
  captured := fun s b hb h => by rw [Finset.mem_singleton.1 hb, suff_capt, h]; simp [wCapt]
  free := fun s b hb h => by
    rw [Finset.mem_singleton.1 hb, suff_capt]
    have h' : ¬ s = (0 : Fin 3) := h
    simp [wCapt, h']
  others := fun s b hb => by
    have h' : ¬ b = (1 : Fin 3) := fun h => hb (Finset.mem_singleton.2 h)
    rw [suff_capt, suff_capt]
    simp [wCapt, h']
  share := by
    refine (Fin.sum_univ_three _).trans (Eq.trans ?_ (congrArg (1 / 3 * ·) (Fin.sum_univ_three _)).symm)
    simp +decide; norm_num

example : SuperiorP (Worlds.Gen3.econS Bool Set.univ wCapt) (negS _ false) (negS _ true) ∧
    ¬ SuperiorP (Worlds.Gen3.econS Bool Set.univ wCapt) (negS _ true) (negS _ false) :=
  ⟨(market_superior_iff capture_model (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    fun h => absurd ((regulation_superior_iff capture_model (by norm_num) (by norm_num) (by norm_num)).1 h)
        (by norm_num)⟩

example : SufferingTest (Worlds.Gen3.econS Bool Set.univ wCapt) id {true, false} false :=
  (capture_tests capture_model (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example : (∑ k ∈ ({0, 1} : Finset (Fin 3)), ((![10, 6, 2] : Fin 3 → ℝ) k - (![1, 5, 9] : Fin 3 → ℝ) k) =
      ∑ a, max ((![10, 6, 2] : Fin 3 → ℝ) a - 5) 0 + ∑ b, max (5 - (![1, 5, 9] : Fin 3 → ℝ) b) 0) ∧
    ∀ (M : Finset (Fin 3)) (i j : Fin 3 → Fin 3), Set.InjOn i M → Set.InjOn j M →
      ∑ k ∈ M, ((![10, 6, 2] : Fin 3 → ℝ) (i k) - (![1, 5, 9] : Fin 3 → ℝ) (j k)) ≤ 10 := by
  constructor
  · refine ClearingSurplus.clearing_eq _ _ 5 _ id id (Set.injOn_id _) (Set.injOn_id _) ?_ ?_ ?_ ?_
    · intro k hk; fin_cases k <;> simp_all <;> norm_num
    · intro k hk; fin_cases k <;> simp_all
    · intro a ha
      fin_cases a
      · exact absurd rfl (ha 0 (by simp))
      · exact absurd rfl (ha 1 (by simp))
      · norm_num
    · intro b hb
      fin_cases b
      · exact absurd rfl (hb 0 (by simp))
      · exact absurd rfl (hb 1 (by simp))
      · norm_num
  · intro M i j hi hj
    refine (ClearingSurplus.matched_le _ _ 5 M i j hi hj).trans (le_of_eq ?_)
    simp [Fin.sum_univ_three]; norm_num

end Lex.TwoNumbersModels
