import Mathlib

namespace TwoLawDominance

open Finset

section Tests

variable {α : Type*}

def Dom (Ps : List (α → Prop)) (a b : α) : Prop :=
  (∀ P ∈ Ps, P a → P b) ∧ ∃ P ∈ Ps, P b ∧ ¬ P a

def undom (Ps : List (α → Prop)) (S : Set α) : Set α := {a | a ∈ S ∧ ∀ b ∈ S, ¬ Dom Ps a b}

end Tests

section Veil

variable {κ : Type*} [Fintype κ]

def Chooser (u : ℝ → ℝ) : Prop := Monotone u ∧ ConcaveOn ℝ Set.univ u

theorem chooser_id : Chooser id := ⟨monotone_id, concaveOn_id convex_univ⟩

theorem chooser_min (c : ℝ) : Chooser (fun y => min y c) :=
  ⟨fun _ _ h => min_le_min_right c h, (concaveOn_id convex_univ).inf (concaveOn_const c convex_univ)⟩

def value (p : κ → ℝ) (u : ℝ → ℝ) (W : Bool → κ → ℝ) (l : Bool) : ℝ := ∑ k, p k * u (W l k)

def Superior (p : κ → ℝ) (W : Bool → κ → ℝ) (l' l : Bool) : Prop :=
  (∀ u, Chooser u → value p u W l ≤ value p u W l') ∧ ∃ u, Chooser u ∧ value p u W l < value p u W l'

def Justified (p : κ → ℝ) (W : Bool → κ → ℝ) (l : Bool) : Prop := ∀ l', ¬ Superior p W l' l

def sval (p : κ → ℝ) (u : ℝ → ℝ) (s : Bool → κ → ℝ) (l : Bool) : ℝ := ∑ k, p k * u (- s l k)

def VSuperior (p : κ → ℝ) (s : Bool → κ → ℝ) (l' l : Bool) : Prop :=
  (∀ u, Chooser u → sval p u s l ≤ sval p u s l') ∧ ∃ u, Chooser u ∧ sval p u s l < sval p u s l'

def Excused (p : κ → ℝ) (W s : Bool → κ → ℝ) (cons : Bool → κ → Prop) (l l' : Bool) : Prop :=
  (∀ k, s l' k < s l k → cons l k) ∨ (∀ u, Chooser u → value p u W l' ≤ value p u W l)

def Step1 (p : κ → ℝ) (W s : Bool → κ → ℝ) (cons : Bool → κ → Prop) (l : Bool) : Prop :=
  ∀ l', VSuperior p s l' l → Excused p W s cons l l'

def Floor (W : Bool → κ → ℝ) (t : ℝ) (l : Bool) : Prop := ∀ k, t ≤ W l k

def depr (θ : ℝ) (W : Bool → κ → ℝ) : Bool → κ → ℝ := fun l k => max (θ - W l k) 0

theorem vsuperior_irrefl {p : κ → ℝ} {s : Bool → κ → ℝ} (l : Bool) : ¬ VSuperior p s l l := by
  rintro ⟨_, u, _, h⟩
  exact lt_irrefl _ h

theorem superior_irrefl {p : κ → ℝ} {W : Bool → κ → ℝ} (l : Bool) : ¬ Superior p W l l := by
  rintro ⟨_, u, _, h⟩
  exact lt_irrefl _ h

theorem vsuperior_of_le {p : κ → ℝ} (hp : ∀ k, 0 ≤ p k) {s : Bool → κ → ℝ} (hle : ∀ k, s true k ≤ s false k)
    {k₀ : κ} (hk₀ : 0 < p k₀) (hlt : s true k₀ < s false k₀) : VSuperior p s true false := by
  refine ⟨fun u hu => Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (hu.1 (neg_le_neg (hle k))) (hp k), id, chooser_id, ?_⟩
  exact Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (neg_le_neg (hle k)) (hp k))
    ⟨k₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (neg_lt_neg hlt) hk₀⟩

theorem not_vsuperior_of_le {p : κ → ℝ} (hp : ∀ k, 0 ≤ p k) {s : Bool → κ → ℝ}
    (hle : ∀ k, s true k ≤ s false k) {k₀ : κ} (hk₀ : 0 < p k₀) (hlt : s true k₀ < s false k₀) :
    ¬ VSuperior p s false true := by
  intro h
  have h1 := h.1 id chooser_id
  have h2 := (vsuperior_of_le hp hle hk₀ hlt).2
  obtain ⟨_, _, _⟩ := h2
  have h3 : sval p id s false < sval p id s true :=
    Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (neg_le_neg (hle k)) (hp k))
      ⟨k₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (neg_lt_neg hlt) hk₀⟩
  linarith

theorem protect_alone {p : κ → ℝ} (hp : ∀ k, 0 ≤ p k) {W s : Bool → κ → ℝ} {cons : Bool → κ → Prop}
    (hle : ∀ k, s true k ≤ s false k) {k₀ : κ} (hk₀ : 0 < p k₀) (hlt : s true k₀ < s false k₀)
    (hnc : ¬ cons false k₀) (hveil : ∃ u, Chooser u ∧ value p u W false < value p u W true)
    (F2 : Bool → Prop) (h2 : F2 false → F2 true) (t : ℝ) (hfl : Floor W t false → Floor W t true) :
    undom [Step1 p W s cons, F2, Floor W t] Set.univ = {true} := by
  have hS1t : Step1 p W s cons true := by
    intro l' h
    cases l'
    · exact absurd h (not_vsuperior_of_le hp hle hk₀ hlt)
    · exact absurd h (vsuperior_irrefl true)
  have hS1f : ¬ Step1 p W s cons false := by
    intro h
    rcases h true (vsuperior_of_le hp hle hk₀ hlt) with hc | hw
    · exact hnc (hc k₀ hlt)
    · obtain ⟨u, hu, hlt'⟩ := hveil
      exact absurd (hw u hu) (not_le.mpr hlt')
  have hdom : Dom [Step1 p W s cons, F2, Floor W t] false true := by
    refine ⟨fun P hP hPf => ?_, Step1 p W s cons, by simp, hS1t, hS1f⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact absurd hPf hS1f
    · exact h2 hPf
    · exact hfl hPf
  ext l
  constructor
  · rintro ⟨_, hnd⟩
    cases l
    · exact absurd hdom (hnd true (Set.mem_univ _))
    · rfl
  · intro hl
    rw [Set.mem_singleton_iff.1 hl]
    refine ⟨Set.mem_univ _, fun b _ hD => ?_⟩
    obtain ⟨h1, P, _, hPb, hPa⟩ := hD
    have hb := h1 (Step1 p W s cons) (by simp) hS1t
    cases b
    · exact hS1f hb
    · exact hPa hPb

theorem tests_constant {p : κ → ℝ} {W s : Bool → κ → ℝ} {cons : Bool → κ → Prop}
    (hs : ∀ k, s true k = s false k) (F2 : Bool → Prop) (h2 : F2 true ↔ F2 false) (t : ℝ)
    (hfl : Floor W t true ↔ Floor W t false) :
    undom [Step1 p W s cons, F2, Floor W t] Set.univ = Set.univ := by
  have hseq : ∀ a b : Bool, s a = s b := by
    intro a b
    cases a <;> cases b <;> first | rfl | exact funext hs | exact (funext hs).symm
  have hS1 : ∀ l, Step1 p W s cons l := by
    intro l l' h
    obtain ⟨_, u, _, hu⟩ := h
    have : sval p u s l = sval p u s l' := by unfold sval; rw [hseq l l']
    exact absurd hu (by rw [this]; exact lt_irrefl _)
  have hF : ∀ a b, (F2 a ↔ F2 b) := by
    intro a b
    cases a <;> cases b <;> first | exact Iff.rfl | exact h2 | exact h2.symm
  have hL : ∀ a b, (Floor W t a ↔ Floor W t b) := by
    intro a b
    cases a <;> cases b <;> first | exact Iff.rfl | exact hfl | exact hfl.symm
  ext l
  refine ⟨fun _ => Set.mem_univ _, fun _ => ⟨Set.mem_univ _, fun b _ hD => ?_⟩⟩
  obtain ⟨_, P, hP, hPb, hPa⟩ := hD
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact hPa (hS1 l)
  · exact hPa ((hF l b).2 hPb)
  · exact hPa ((hL l b).2 hPb)

omit [Fintype κ] in

theorem floor_idle_of_common_shortfall {W : Bool → κ → ℝ} {t : ℝ} {k : κ} (h1 : W true k < t)
    (h2 : W false k < t) : (Floor W t true ↔ Floor W t false) ∧ ¬ Floor W t true :=
  ⟨⟨fun h => absurd (h k) (not_le.mpr h1), fun h => absurd (h k) (not_le.mpr h2)⟩,
    fun h => absurd (h k) (not_le.mpr h1)⟩

theorem both_justified {p : κ → ℝ} {W : Bool → κ → ℝ}
    (ht : ∃ u, Chooser u ∧ value p u W false < value p u W true)
    (hf : ∃ u, Chooser u ∧ value p u W true < value p u W false) : Justified p W true ∧ Justified p W false := by
  obtain ⟨u, hu, hlt⟩ := ht
  obtain ⟨v, hv, hvlt⟩ := hf
  refine ⟨fun l' h => ?_, fun l' h => ?_⟩
  · cases l'
    · exact absurd (h.1 u hu) (not_le.mpr hlt)
    · exact superior_irrefl true h
  · cases l'
    · exact superior_irrefl false h
    · exact absurd (h.1 v hv) (not_le.mpr hvlt)

end Veil

section Waiver

noncomputable def wq : Fin 4 → ℝ := ![1 / 8, 1 / 8, 1 / 4, 1 / 2]

noncomputable def waivW (wA H y a : ℝ) : Bool → Fin 4 → ℝ
  | true => ![wA, wA - H, wA, y - a]
  | false => ![wA - H, wA - H, wA, y]

theorem wq_nonneg : ∀ k, 0 ≤ wq k := by
  intro k; fin_cases k <;> norm_num [wq]

theorem waiver_split :
    value wq id (waivW 1 2 10 3) true < value wq id (waivW 1 2 10 3) false ∧
      value wq (fun y => min y 0) (waivW 1 2 10 3) false < value wq (fun y => min y 0) (waivW 1 2 10 3) true := by
  constructor <;> norm_num [value, waivW, wq, Fin.sum_univ_four]

theorem waiver_both_justified : Justified wq (waivW 1 2 10 3) true ∧ Justified wq (waivW 1 2 10 3) false :=
  both_justified ⟨_, chooser_min 0, waiver_split.2⟩ ⟨id, chooser_id, waiver_split.1⟩

theorem waiver_alone :
    undom [Step1 wq (waivW 1 2 10 3) (depr 0 (waivW 1 2 10 3)) (fun _ _ => False), fun _ => True,
      Floor (waivW 1 2 10 3) 0] Set.univ = {true} := by
  refine protect_alone wq_nonneg (k₀ := 0) ?_ (by norm_num [wq]) ?_ (by simp)
    ⟨_, chooser_min 0, waiver_split.2⟩ (fun _ => True) (fun _ => trivial) 0 ?_
  · intro k; fin_cases k <;> norm_num [depr, waivW]
  · norm_num [depr, waivW]
  · intro h
    have := h 1
    norm_num [waivW] at this

theorem waiver_floor_idle :
    (Floor (waivW 1 2 10 3) 0 true ↔ Floor (waivW 1 2 10 3) 0 false) ∧ ¬ Floor (waivW 1 2 10 3) 0 true :=
  floor_idle_of_common_shortfall (k := 1) (by norm_num [waivW]) (by norm_num [waivW])

theorem waiver_floor_if_infallible :
    Floor (fun l : Bool => (![waivW 1 2 10 3 l 0, waivW 1 2 10 3 l 2, waivW 1 2 10 3 l 3] : Fin 3 → ℝ)) 0 true ∧
      ¬ Floor (fun l : Bool => (![waivW 1 2 10 3 l 0, waivW 1 2 10 3 l 2, waivW 1 2 10 3 l 3] : Fin 3 → ℝ)) 0 false := by
  refine ⟨fun k => ?_, fun h => ?_⟩
  · fin_cases k <;> norm_num [waivW]
  · have := h 0
    norm_num [waivW] at this

theorem waiver_split_above :
    value wq id (waivW 5 2 10 3) true < value wq id (waivW 5 2 10 3) false ∧
      value wq (fun y => min y 4) (waivW 5 2 10 3) false < value wq (fun y => min y 4) (waivW 5 2 10 3) true := by
  constructor <;> norm_num [value, waivW, wq, Fin.sum_univ_four]

theorem waiver_above_line :
    undom [Step1 wq (waivW 5 2 10 3) (depr 0 (waivW 5 2 10 3)) (fun _ _ => False), fun _ => True,
      Floor (waivW 5 2 10 3) 0] Set.univ = Set.univ := by
  refine tests_constant ?_ (fun _ => True) Iff.rfl 0 ⟨fun _ k => ?_, fun _ k => ?_⟩
  · intro k; fin_cases k <;> norm_num [depr, waivW]
  · fin_cases k <;> norm_num [waivW]
  · fin_cases k <;> norm_num [waivW]

end Waiver

section Join

noncomputable def third : Fin 3 → ℝ := fun _ => 1 / 3

theorem third_nonneg : ∀ k, 0 ≤ third k := fun _ => by norm_num [third]

noncomputable def joinW (o x i n g : ℝ) : Bool → Fin 3 → ℝ
  | true => ![o, i, n]
  | false => ![o - x, i + g, n + g]

theorem join_split :
    value third (fun y => min y 0) (joinW 1 2 1 1 2) false < value third (fun y => min y 0) (joinW 1 2 1 1 2) true ∧
      value third id (joinW 1 2 1 1 2) true < value third id (joinW 1 2 1 1 2) false := by
  constructor <;> norm_num [value, joinW, third, Fin.sum_univ_three]

theorem join_both_justified : Justified third (joinW 1 2 1 1 2) true ∧ Justified third (joinW 1 2 1 1 2) false :=
  both_justified ⟨_, chooser_min 0, join_split.1⟩ ⟨id, chooser_id, join_split.2⟩

theorem join_alone :
    undom [Step1 third (joinW 1 2 1 1 2) (depr 0 (joinW 1 2 1 1 2)) (fun _ _ => False), fun _ => True,
      Floor (joinW 1 2 1 1 2) 0] Set.univ = {true} := by
  refine protect_alone third_nonneg (k₀ := 0) ?_ (by norm_num [third]) ?_ (by simp)
    ⟨_, chooser_min 0, join_split.1⟩ (fun _ => True) (fun _ => trivial) 0 ?_
  · intro k; fin_cases k <;> norm_num [depr, joinW]
  · norm_num [depr, joinW]
  · intro _ k; fin_cases k <;> norm_num [joinW]

theorem join_split_above :
    value third (fun y => min y 2) (joinW 3 2 2 2 2) false < value third (fun y => min y 2) (joinW 3 2 2 2 2) true ∧
      value third id (joinW 3 2 2 2 2) true < value third id (joinW 3 2 2 2 2) false := by
  constructor <;> norm_num [value, joinW, third, Fin.sum_univ_three]

theorem join_above_line :
    undom [Step1 third (joinW 3 2 2 2 2) (depr 0 (joinW 3 2 2 2 2)) (fun _ _ => False), fun _ => True,
      Floor (joinW 3 2 2 2 2) 0] Set.univ = Set.univ := by
  refine tests_constant ?_ (fun _ => True) Iff.rfl 0 ⟨fun _ k => ?_, fun _ k => ?_⟩
  · intro k; fin_cases k <;> norm_num [depr, joinW]
  · fin_cases k <;> norm_num [joinW]
  · fin_cases k <;> norm_num [joinW]

end Join

section Default

variable {γ ι : Type*} [Fintype γ] [DecidableEq ι]

def agree (μ : γ → ℝ) (χ : γ → ι) (R : γ → ι) : ℝ := ∑ c, μ c * (if χ c = R c then 1 else 0)

def ruleCost (μ : γ → ℝ) (χ : γ → ι) (m : ℝ) (R : γ → ι) : ℝ := ∑ c, μ c * (if χ c = R c then 0 else m)

theorem ruleCost_eq {μ : γ → ℝ} (hμ : ∑ c, μ c = 1) (χ : γ → ι) (m : ℝ) (R : γ → ι) :
    ruleCost μ χ m R = m * (1 - agree μ χ R) := by
  have h : ∀ c, μ c * (if χ c = R c then 0 else m) = m * μ c - m * (μ c * (if χ c = R c then 1 else 0)) := by
    intro c
    split_ifs <;> ring
  unfold ruleCost agree
  rw [Finset.sum_congr rfl (fun c _ => h c), Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ]
  ring

theorem rule_majoritarian_iff {μ : γ → ℝ} (hμ : ∑ c, μ c = 1) (χ : γ → ι) {m : ℝ} (hm : 0 < m)
    (R R' : γ → ι) : ruleCost μ χ m R ≤ ruleCost μ χ m R' ↔ agree μ χ R' ≤ agree μ χ R := by
  rw [ruleCost_eq hμ, ruleCost_eq hμ]
  constructor <;> intro h <;> nlinarith

theorem admitted_split {M : Type*} (μ : M → γ → ℝ) (χ : M → γ → ι) (hμ : ∀ j, ∑ c, μ j c = 1) {m : ℝ}
    (hm : 0 < m) {R R' : γ → ι} {a b : M} (ha : agree (μ a) (χ a) R' < agree (μ a) (χ a) R)
    (hb : agree (μ b) (χ b) R < agree (μ b) (χ b) R') :
    ¬ (∀ j, ruleCost (μ j) (χ j) m R' ≤ ruleCost (μ j) (χ j) m R) ∧
      ¬ (∀ j, ruleCost (μ j) (χ j) m R ≤ ruleCost (μ j) (χ j) m R') := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (rule_majoritarian_iff (hμ a) (χ a) hm R' R).1 (h a)
    linarith
  · have := (rule_majoritarian_iff (hμ b) (χ b) hm R R').1 (h b)
    linarith

end Default

end TwoLawDominance
