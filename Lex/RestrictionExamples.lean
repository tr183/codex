import Lex.Restriction
import Lex.Synthesis
import Lex.CommonOrderMix

noncomputable section

open Classical Finset

namespace Lex

namespace RestrictionExamples

open Synthesis (WeakAll FailsAgainst)

structure Row where
  w0 : ℤ
  w1 : ℤ
  loss : ℤ

variable {Λ : Type} (row : Λ → Row)

def welfare (l : Λ) : Fin 2 → ℝ := ![((row l).w0 : ℝ) / 2, ((row l).w1 : ℝ) / 2]

def sprof (l : Λ) : Fin 2 → ℝ := ![0, ((row l).loss : ℝ) / 2]

def g (l : Λ) : ℝ := ((row l).w0 : ℝ) / 2

def one : Fin 2 → ℝ := fun _ => 1

def J (M : Finset Λ) : Set Λ := {l | l ∈ M ∧ ∀ l' ∈ M, ¬ Synthesis.Beats one (welfare row l') (welfare row l)}

def Suff (M : Finset Λ) (l : Λ) : Prop :=
  ∀ l' ∈ J row M, ¬ FailsAgainst one (welfare row l) (welfare row l') (sprof row l) (sprof row l')

def Q (M : Finset Λ) : Fin 3 → Λ → Prop := ![Suff row M, fun _ => True, fun _ => True]

def Perm (M : Finset Λ) (T : List ℝ) : Set Λ := Restriction.PermT (Q row M) (g row) (J row M) T

def wq (a b : Λ) : Bool := decide ((row b).w0 ≤ (row a).w0) && decide ((row b).w0 + (row b).w1 ≤ (row a).w0 + (row a).w1)

def jq (M : Finset Λ) : Finset Λ := M.filter fun l => ∀ l' ∈ M, ¬ (wq row l' l = true ∧ wq row l l' = false)

def sq (M : Finset Λ) (l : Λ) : Bool :=
  decide (∀ l' ∈ jq row M, ¬ ((row l').loss < (row l).loss ∧ wq row l l' = false))

def domq (M : Finset Λ) (T : List ℤ) (a b : Λ) : Bool :=
  decide ((sq row M a = true → sq row M b = true) ∧ (∀ t ∈ T, t ≤ (row a).w0 → t ≤ (row b).w0) ∧
    ((sq row M b = true ∧ sq row M a = false) ∨ ∃ t ∈ T, t ≤ (row b).w0 ∧ ¬ t ≤ (row a).w0))

def permq (M : Finset Λ) (T : List ℤ) : Finset Λ := (jq row M).filter fun a => ∀ b ∈ jq row M, domq row M T a b = false

theorem sorted_two {a : Fin 2 → ℝ} (h : a 0 ≤ a 1) : CommonOrderMix.Sorted (fun i : Fin 2 => ((i : ℕ) : ℝ)) univ a := by
  intro i _ j _ hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

theorem pre_two (a : Fin 2 → ℝ) :
    CommonOrderMix.pre (fun i : Fin 2 => ((i : ℕ) : ℝ)) univ one a 0 = a 0 ∧
      CommonOrderMix.pre (fun i : Fin 2 => ((i : ℕ) : ℝ)) univ one a 1 = a 0 + a 1 := by
  refine ⟨?_, ?_⟩ <;>
    simp [CommonOrderMix.pre, CommonOrderMix.below, one, Finset.sum_filter, Fin.sum_univ_two]

theorem weakAll_two {a b : Fin 2 → ℝ} (ha : a 0 ≤ a 1) (hb : b 0 ≤ b 1) :
    WeakAll one a b ↔ b 0 ≤ a 0 ∧ b 0 + b 1 ≤ a 0 + a 1 := by
  have key := CommonOrderMix.chooser_le_iff_prefix (r := fun i : Fin 2 => ((i : ℕ) : ℝ)) (I := univ) (w := one)
    (a := a) (b := b) (fun _ _ => zero_le_one) (sorted_two ha) (sorted_two hb)
  have e : WeakAll one a b ↔ ∀ φ, Chooser φ → ∑ i ∈ univ, one i * φ (b i) ≤ ∑ i ∈ univ, one i * φ (a i) :=
    Iff.rfl
  rw [e, key]
  obtain ⟨a0, a1⟩ := pre_two a
  obtain ⟨b0, b1⟩ := pre_two b
  constructor
  · intro h
    have h0 := h 0 (mem_univ _)
    have h1 := h 1 (mem_univ _)
    rw [a0, b0] at h0; rw [a1, b1] at h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ j _
    fin_cases j
    · show CommonOrderMix.pre _ univ one b 0 ≤ CommonOrderMix.pre _ univ one a 0
      rw [a0, b0]; exact h0
    · show CommonOrderMix.pre _ univ one b 1 ≤ CommonOrderMix.pre _ univ one a 1
      rw [a1, b1]; exact h1

theorem half_le (x y : ℤ) : ((x : ℝ) / 2 ≤ (y : ℝ) / 2) ↔ x ≤ y := by
  rw [div_le_div_iff_of_pos_right two_pos]; exact Int.cast_le

theorem half_add_le (x y u v : ℤ) : ((x : ℝ) / 2 + (y : ℝ) / 2 ≤ (u : ℝ) / 2 + (v : ℝ) / 2) ↔ x + y ≤ u + v := by
  rw [← add_div, ← add_div, ← Int.cast_add, ← Int.cast_add]; exact half_le _ _

def Sorted : Prop := ∀ l, (row l).w0 ≤ (row l).w1

variable {row}

theorem weak_row (hs : Sorted row) (a b : Λ) : WeakAll one (welfare row a) (welfare row b) ↔ wq row a b = true := by
  rw [weakAll_two (by simpa [welfare] using (half_le _ _).2 (hs a)) (by simpa [welfare] using (half_le _ _).2 (hs b))]
  simp only [welfare, Matrix.cons_val_zero, Matrix.cons_val_one, wq, Bool.and_eq_true,
    decide_eq_true_eq, half_le, half_add_le]

theorem beats_row (hs : Sorted row) (a b : Λ) :
    Synthesis.Beats one (welfare row a) (welfare row b) ↔ wq row a b = true ∧ wq row b a = false := by
  constructor
  · rintro ⟨h, u, hu, hlt⟩
    refine ⟨(weak_row hs a b).1 h, ?_⟩
    rw [Bool.eq_false_iff]
    intro h'
    exact absurd ((weak_row hs b a).2 h' u hu) (not_le.2 hlt)
  · rintro ⟨h, hn⟩
    have hw := (weak_row hs a b).2 h
    have hn' : ¬ WeakAll one (welfare row b) (welfare row a) := by
      rw [weak_row hs]; simp [hn]
    simp only [WeakAll, not_forall, not_le] at hn'
    obtain ⟨u, hu, hlt⟩ := hn'
    exact ⟨hw, u, hu, hlt⟩

theorem sbeats_two (L L' : ℝ) :
    Synthesis.Beats one (fun i => - (![0, L'] : Fin 2 → ℝ) i) (fun i => - (![0, L] : Fin 2 → ℝ) i) ↔ L' < L := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    refine Synthesis.not_beats_of_le (fun _ => zero_le_one) (fun i => ?_) h
    fin_cases i <;> simp; linarith
  · intro h
    refine Synthesis.beats_of_le (fun _ => zero_le_one) (fun i => ?_) ?_
    · fin_cases i <;> simp; linarith
    · simp [Synthesis.val, one, Fin.sum_univ_two]; linarith

theorem fails_row (hs : Sorted row) (a b : Λ) :
    FailsAgainst one (welfare row a) (welfare row b) (sprof row a) (sprof row b) ↔
      (row b).loss < (row a).loss ∧ wq row a b = false := by
  unfold FailsAgainst sprof
  rw [sbeats_two, weak_row hs, div_lt_div_iff_of_pos_right two_pos, Int.cast_lt, Bool.not_eq_true]

theorem J_eq (hs : Sorted row) (M : Finset Λ) : J row M = ↑(jq row M) := by
  ext l
  simp only [J, jq, Set.mem_ofPred_eq, coe_filter, beats_row hs]

theorem suff_iff (hs : Sorted row) (M : Finset Λ) (l : Λ) : Suff row M l ↔ sq row M l = true := by
  simp only [Suff, sq, J_eq hs, mem_coe, fails_row hs, decide_eq_true_eq]

theorem prof_Q (hs : Sorted row) (M : Finset Λ) (l : Λ) :
    Guarantees.prof (Q row M) l = if sq row M l = true then univ else {1, 2} := by
  ext i
  fin_cases i <;> by_cases h : sq row M l = true <;> simp [Guarantees.prof, Q, suff_iff hs, h]

theorem prof_sub (hs : Sorted row) (M : Finset Λ) (a b : Λ) :
    Guarantees.prof (Q row M) a ⊆ Guarantees.prof (Q row M) b ↔ (sq row M a = true → sq row M b = true) := by
  rw [prof_Q hs, prof_Q hs]
  by_cases ha : sq row M a = true <;> by_cases hb : sq row M b = true <;> simp [ha, hb]
  · intro h
    have := Finset.ext_iff.1 h 0
    simp at this

theorem perm_eq (hs : Sorted row) (M : Finset Λ) (T : List ℤ) :
    Perm row M (T.map fun t : ℤ => (t : ℝ) / 2) = ↑(permq row M T) := by
  ext a
  generalize hT' : T.map (fun t : ℤ => (t : ℝ) / 2) = T'
  simp only [Perm, Restriction.PermT, MinCascade.undom, Set.mem_ofPred_eq, J_eq hs, mem_coe, permq, coe_filter,
    domq, decide_eq_false_iff_not]
  refine and_congr_right fun _ => forall₂_congr fun b _ => not_congr ?_
  rw [Restriction.dom_thr_iff, prof_sub hs, prof_sub hs]
  subst hT'
  have e1 : (∀ t ∈ T.map (fun t : ℤ => (t : ℝ) / 2), t ≤ g row a → t ≤ g row b) ↔
      (∀ t ∈ T, t ≤ (row a).w0 → t ≤ (row b).w0) := by
    constructor
    · intro h t ht
      have := h _ (List.mem_map_of_mem ht)
      rwa [g, g, half_le, half_le] at this
    · intro h t ht
      obtain ⟨s, hs', rfl⟩ := List.mem_map.1 ht
      rw [g, g, half_le, half_le]
      exact h s hs'
  have e2 : (∃ t ∈ T.map (fun t : ℤ => (t : ℝ) / 2), t ≤ g row b ∧ ¬ t ≤ g row a) ↔
      (∃ t ∈ T, t ≤ (row b).w0 ∧ ¬ t ≤ (row a).w0) := by
    constructor
    · rintro ⟨t, ht, h1, h2⟩
      obtain ⟨s, hs', rfl⟩ := List.mem_map.1 ht
      rw [g, half_le] at h1
      rw [g, half_le] at h2
      exact ⟨s, hs', h1, h2⟩
    · rintro ⟨t, ht, h1, h2⟩
      refine ⟨_, List.mem_map_of_mem ht, ?_, ?_⟩
      · rw [g, half_le]; exact h1
      · rw [g, half_le]; exact h2
  rw [e1, e2]
  by_cases ha : sq row M a = true <;> by_cases hb : sq row M b = true <;> simp [ha, hb]

theorem perm_eq' (hs : Sorted row) (M : Finset Λ) (T : List ℤ) {T' : List ℝ}
    (h : T.map (fun t : ℤ => (t : ℝ) / 2) = T') : Perm row M T' = ↑(permq row M T) := h ▸ perm_eq hs M T

theorem Fv_eq (hs : Sorted row) (M : Finset Λ) (h0 : ∃ l ∈ jq row M, sq row M l = true) {x : ℝ}
    (hx : IsGreatest (g row '' {l | l ∈ jq row M ∧ sq row M l = true}) x) :
    Guarantees.Fv (g row) (Q row M) (J row M) = x := by
  have hmax : {B | Guarantees.MaxComb (Q row M) (J row M) B} = {univ} := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Guarantees.MaxComb, J_eq hs, mem_coe]
    obtain ⟨l0, hl0, hs0⟩ := h0
    have hp0 : Guarantees.prof (Q row M) l0 = univ := by simp [prof_Q hs, hs0]
    constructor
    · rintro ⟨-, hB⟩
      have := hB l0 hl0 (hp0 ▸ subset_univ B)
      rw [← this, hp0]
    · rintro rfl
      exact ⟨⟨l0, hl0, hp0⟩, fun l _ hsub => Finset.Subset.antisymm (subset_univ _) hsub⟩
  have hgrp : Guarantees.group (Q row M) (J row M) univ = {l | l ∈ jq row M ∧ sq row M l = true} := by
    ext l
    simp only [Guarantees.group, J_eq hs, mem_coe, Set.mem_ofPred_eq, prof_Q hs]
    by_cases h : sq row M l = true <;> simp [h]
    intro _ hc
    have := Finset.ext_iff.1 hc 0
    simp at this
  rw [Guarantees.Fv, hmax, Set.image_singleton, csInf_singleton, Guarantees.supG, hgrp, hx.csSup_eq]

inductive Six
  | A | B | C | D | R | T
  deriving DecidableEq

def six : Six → Row
  | .A => ⟨0, 12, 0⟩
  | .B => ⟨2, 8, 0⟩
  | .C => ⟨4, 4, 2⟩
  | .D => ⟨2, 9, 1⟩
  | .R => ⟨2, 9, 0⟩
  | .T => ⟨4, 4, 0⟩

theorem six_sorted : Sorted six := by intro l; cases l <;> decide

theorem one_eq : ((2 : ℤ) : ℝ) / 2 = 1 := by norm_num
theorem two_eq : ((4 : ℤ) : ℝ) / 2 = 2 := by norm_num

theorem six_before : Perm six {.A, .B} [1] = {.B} := by
  rw [perm_eq' six_sorted {.A, .B} [2] (by norm_num)]
  have : permq six {.A, .B} [2] = {.B} := by decide
  rw [this, coe_singleton]

theorem six_after : Perm six {.A, .B, .C} [2] = {.A, .B, .C} := by
  rw [perm_eq' six_sorted {.A, .B, .C} [4] (by norm_num)]
  have : permq six {.A, .B, .C} [4] = {.A, .B, .C} := by decide
  rw [this]; simp

theorem six_after_test1 : Perm six {.A, .B, .C} [1] = {.B} := by
  rw [perm_eq' six_sorted {.A, .B, .C} [2] (by norm_num)]
  have : permq six {.A, .B, .C} [2] = {.B} := by decide
  rw [this, coe_singleton]

theorem six_after_both : Perm six {.A, .B, .C} [2, 1] = {.B, .C} := by
  rw [perm_eq' six_sorted {.A, .B, .C} [4, 2] (by norm_num)]
  have : permq six {.A, .B, .C} [4, 2] = {.B, .C} := by decide
  rw [this]; simp

theorem six_W : g six .A = 0 ∧ g six .B = 1 ∧ g six .C = 2 := by norm_num [g, six]

theorem six_response :
    permq six {.A, .B, .C} [0] = {.A, .B} ∧ permq six {.A, .B, .C} [1] = {.B} ∧ permq six {.A, .B, .C} [2] = {.B} ∧
      permq six {.A, .B, .C} [3] = {.A, .B, .C} ∧ permq six {.A, .B, .C} [4] = {.A, .B, .C} ∧
      permq six {.A, .B, .C} [5] = {.A, .B} := by decide

theorem six_H : (∀ l ∈ ({.A, .B, .C} : Finset Six), g six l ≤ 2) ∧ g six .C = 2 ∧
    (∀ l ∈ ({.A, .B} : Finset Six), g six l ≤ 1) ∧ g six .B = 1 := by
  refine ⟨?_, by norm_num [g, six], ?_, by norm_num [g, six]⟩ <;> intro l hl <;> simp at hl <;>
    rcases hl with rfl | rfl | rfl <;> norm_num [g, six]

theorem six_G : J six {.A, .B, .C} = {.A, .B, .C} := by
  rw [J_eq six_sorted]
  have : jq six {.A, .B, .C} = {.A, .B, .C} := by decide
  rw [this]; simp

theorem six_F : Guarantees.Fv (g six) (Q six {.A, .B, .C}) (J six {.A, .B, .C}) = 1 := by
  have hset : {l | l ∈ jq six {.A, .B, .C} ∧ sq six {.A, .B, .C} l = true} = ({.A, .B} : Set Six) := by
    ext l
    cases l <;> simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
  refine Fv_eq six_sorted _ ⟨.A, by decide, by decide⟩ ?_
  rw [hset, Set.image_pair]
  refine ⟨Or.inr (by norm_num [g, six]), ?_⟩
  rintro x (rfl | rfl) <;> norm_num [g, six]

def menu (E : Finset Six) : Finset Six := {.A, .B} ∪ E

def hq (E : Finset Six) : ℤ := if Six.C ∈ E ∨ Six.T ∈ E then 4 else 2

def opts : Finset Six := {.C, .D, .R, .T}

theorem hq_is_H : ∀ E ∈ opts.powerset, (∀ l ∈ menu E, (six l).w0 ≤ hq E) ∧ ∃ l ∈ menu E, (six l).w0 = hq E := by
  decide

def keeps (E : Finset Six) (T : List ℤ) : Bool := decide (∀ l ∈ permq six (menu E) T, 2 ≤ (six l).w0)

theorem design_original : opts.powerset.filter (fun E => keeps E [hq E] = false) =
    {{.C}, {.D}, {.C, .D}, {.C, .R}, {.C, .D, .R}} := by decide

theorem design_extra : opts.powerset.filter (fun E => keeps E [hq E, 2] = false) = {{.D}, {.C, .D}} := by decide

theorem commit_T : ∀ E ∈ opts.powerset, Six.T ∈ E → ∀ l ∈ permq six (menu E) [hq E], 4 ≤ (six l).w0 := by decide

theorem commit_R_fails : keeps {.C, .D, .R} [hq {.C, .D, .R}] = false := by decide

theorem commit_R_extra : ∀ E ∈ opts.powerset, Six.R ∈ E → keeps E [hq E, 2] = true := by decide

theorem keeps_iff (E : Finset Six) (T : List ℤ) :
    keeps E T = true ↔ ∀ l ∈ Perm six (menu E) (T.map fun t : ℤ => (t : ℝ) / 2), 1 ≤ g six l := by
  rw [perm_eq six_sorted, keeps, decide_eq_true_eq]
  refine forall₂_congr fun l _ => ?_
  rw [g, ← one_eq, half_le]

inductive Hist
  | A | B | U | C | D | Z
  deriving DecidableEq

def hist : Hist → Row
  | .A => ⟨0, 40, 0⟩
  | .B => ⟨2, 28, 0⟩
  | .U => ⟨4, 28, 0⟩
  | .C => ⟨6, 22, 2⟩
  | .D => ⟨4, 30, 2⟩
  | .Z => ⟨2, 36, 0⟩

theorem hist_sorted : Sorted hist := by intro l; cases l <;> decide

def st1 : Finset Hist := {.A, .B}
def st2 : Finset Hist := {.A, .B, .U, .C}
def st3 : Finset Hist := {.A, .B, .U, .C, .D, .Z}

theorem stage1 : permq hist st1 [2] = {.B} := by decide
theorem stage2 : permq hist st2 [6] = {.A, .U, .C} := by decide
theorem stage3 : permq hist st3 [6] = {.A, .C, .Z} := by decide

theorem three_eq : ((6 : ℤ) : ℝ) / 2 = 3 := by norm_num

theorem stage2_A : Hist.A ∈ Perm hist st2 [3] := by
  have h := perm_eq' hist_sorted st2 [6] (T' := [3]) (by norm_num)
  rw [h, stage2]; simp

theorem stage2_F : Guarantees.Fv (g hist) (Q hist st2) (J hist st2) = 2 := by
  have hset : {l | l ∈ jq hist st2 ∧ sq hist st2 l = true} = ({.A, .U} : Set Hist) := by
    ext l
    cases l <;> simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
  refine Fv_eq hist_sorted _ ⟨.A, by decide, by decide⟩ ?_
  rw [hset, Set.image_pair]
  refine ⟨Or.inr (by norm_num [g, hist]), ?_⟩
  rintro x (rfl | rfl) <;> norm_num [g, hist]

theorem stage3_F : Guarantees.Fv (g hist) (Q hist st3) (J hist st3) = 1 := by
  have hset : {l | l ∈ jq hist st3 ∧ sq hist st3 l = true} = ({.A, .Z} : Set Hist) := by
    ext l
    cases l <;> simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
  refine Fv_eq hist_sorted _ ⟨.A, by decide, by decide⟩ ?_
  rw [hset, Set.image_pair]
  refine ⟨Or.inr (by norm_num [g, hist]), ?_⟩
  rintro x (rfl | rfl) <;> norm_num [g, hist]

theorem stage2_extra : Perm hist st2 [3, 1] = {.U, .C} := by
  rw [perm_eq' hist_sorted st2 [6, 2] (by norm_num)]
  have : permq hist st2 [6, 2] = {.U, .C} := by decide
  rw [this]; simp

theorem stage2_witness : ∀ B, Guarantees.MaxComb (Q hist st2) (J hist st2) B →
    ∃ l ∈ Guarantees.group (Q hist st2) (J hist st2) B, (1 : ℝ) ≤ g hist l := by
  intro B hB
  have hU : Hist.U ∈ J hist st2 := by rw [J_eq hist_sorted]; decide
  have hpU : Guarantees.prof (Q hist st2) .U = univ := by rw [prof_Q hist_sorted]; decide
  have hBU : B = univ := by
    have := hB.2 .U hU (hpU ▸ subset_univ B)
    rw [← this, hpU]
  subst hBU
  exact ⟨.U, ⟨hU, hpU⟩, by norm_num [g, hist]⟩

theorem stage2_r (E : List ℝ) {l : Hist} (hl : l ∈ Perm hist st2 (3 :: E)) (h1 : (1 : ℝ) ≤ g hist l) :
    (2 : ℝ) ≤ g hist l := by
  have hfin : (J hist st2).Finite := by rw [J_eq hist_sorted]; exact Finset.finite_toSet _
  obtain ⟨l0, hl0, h10, h0l⟩ := Restriction.r_least hfin stage2_witness [3] E hl h1
  have h := perm_eq' hist_sorted st2 [6] (T' := [3]) (by norm_num)
  have hP : l0 ∈ ({.A, .U, .C} : Set Hist) := by
    have : l0 ∈ Perm hist st2 [3] := hl0
    rw [h, stage2] at this; simpa using this
  refine le_trans ?_ h0l
  rcases hP with rfl | rfl | rfl
  · norm_num [g, hist] at h10
  · norm_num [g, hist]
  · norm_num [g, hist]

theorem stage3_no_list : ∃ m, g hist m < 2 ∧ ∀ T : List ℝ, m ∈ Perm hist st3 T := by
  have hfin : (J hist st3).Finite := by rw [J_eq hist_sorted]; exact Finset.finite_toSet _
  have hA : Hist.A ∈ J hist st3 := by rw [J_eq hist_sorted]; decide
  have hpA : Guarantees.prof (Q hist st3) .A = univ := by rw [prof_Q hist_sorted]; decide
  have hB : Guarantees.MaxComb (Q hist st3) (J hist st3) univ :=
    ⟨⟨.A, hA, hpA⟩, fun l _ hsub => Finset.Subset.antisymm (subset_univ _) hsub⟩
  refine Restriction.no_list_protects hfin hB fun l hl => ?_
  obtain ⟨hlJ, hlp⟩ := hl
  rw [J_eq hist_sorted, mem_coe] at hlJ
  rw [prof_Q hist_sorted] at hlp
  have hs : sq hist st3 l = true := by
    by_contra h
    simp only [h] at hlp
    have := Finset.ext_iff.1 hlp 0
    simp at this
  have key : ∀ l ∈ jq hist st3, sq hist st3 l = true → l ∈ ({.A, .Z} : Finset Hist) := by decide
  have := key l hlJ hs
  simp at this
  rcases this with rfl | rfl <;> norm_num [g, hist]

theorem stage3_extra1 : permq hist st3 [6, 2] = {.C, .Z} := by decide

end RestrictionExamples

end Lex
