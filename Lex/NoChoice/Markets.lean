import Mathlib

namespace NoChoiceMarkets

section BanAsSuch

variable {U : Type*}

def perUseBans (w : ℝ) (e L : U → ℝ) : Set U := {u | L u < w * e u}

def Idle (R : Set (Set U)) (B : Set U) : Prop := B ∉ R

def narrow : Set (Set U) := {Set.univ}

theorem narrow_idle_iff (B : Set U) : Idle narrow B ↔ B ≠ Set.univ := by
  simp [Idle, narrow]

theorem narrow_idle_of_unbanned {B : Set U} {u : U} (hu : u ∉ B) : Idle narrow B := by
  rw [narrow_idle_iff]
  rintro rfl
  exact hu (Set.mem_univ u)

theorem perUse_ne_univ {w : ℝ} (hw : 0 ≤ w) {e L : U → ℝ} {u : U} (he : e u ≤ 0) (hL : 0 ≤ L u) :
    perUseBans w e L ≠ Set.univ := by
  intro h
  have hu : u ∈ perUseBans w e L := by rw [h]; exact Set.mem_univ u
  have : L u < w * e u := hu
  have : w * e u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw he
  linarith

theorem narrow_idle_perUse {w : ℝ} (hw : 0 ≤ w) {e L : U → ℝ} {u : U} (he : e u ≤ 0) (hL : 0 ≤ L u) :
    Idle narrow (perUseBans w e L) :=
  (narrow_idle_iff _).2 (perUse_ne_univ hw he hL)

open Classical in

theorem perUse_realizes (S : Set U) :
    ∃ e L : U → ℝ, perUseBans 1 e L = S ∧ (∀ u, u ∉ S → e u ≤ 0) ∧ ∀ u, 0 ≤ L u := by
  refine ⟨fun u => if u ∈ S then 1 else 0, fun _ => 0, ?_, ?_, fun _ => le_rfl⟩
  · ext u
    by_cases hu : u ∈ S <;> simp [perUseBans, hu]
  · intro u hu
    simp [hu]

theorem wider_not_idle {R : Set (Set U)} {S : Set U} (hS : S ∈ R) :
    ∃ e L : U → ℝ, perUseBans 1 e L = S ∧ (∀ u, u ∉ S → e u ≤ 0) ∧ ¬ Idle R (perUseBans 1 e L) := by
  obtain ⟨e, L, h, he, -⟩ := perUse_realizes S
  refine ⟨e, L, h, he, fun hi => hi ?_⟩
  rw [h]; exact hS

theorem narrow_unique (R : Set (Set U)) :
    (Set.univ ∈ R ∧ ∀ B : Set U, B ≠ Set.univ → Idle R B) ↔ R = narrow := by
  constructor
  · rintro ⟨hu, hi⟩
    ext B
    simp only [narrow, Set.mem_singleton_iff]
    constructor
    · intro hB
      by_contra hne
      exact hi B hne hB
    · rintro rfl
      exact hu
  · rintro rfl
    exact ⟨rfl, fun B hB => (narrow_idle_iff B).2 hB⟩

theorem not_narrow_not_idle {R : Set (Set U)} (hu : Set.univ ∈ R) (hR : R ≠ narrow) :
    ∃ e L : U → ℝ, perUseBans 1 e L ≠ Set.univ ∧ (∀ u, u ∉ perUseBans 1 e L → e u ≤ 0) ∧
      ¬ Idle R (perUseBans 1 e L) := by
  have : ¬ ∀ B : Set U, B ≠ Set.univ → Idle R B := fun h => hR ((narrow_unique R).1 ⟨hu, h⟩)
  push_neg at this
  obtain ⟨S, hS, hSR⟩ := this
  have hSR' : S ∈ R := by simpa [Idle] using hSR
  obtain ⟨e, L, h, he, hn⟩ := wider_not_idle hSR'
  refine ⟨e, L, ?_, ?_, hn⟩
  · rw [h]; exact hS
  · rw [h]; exact he

end BanAsSuch

end NoChoiceMarkets
