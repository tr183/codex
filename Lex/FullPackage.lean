import Lex.NydMxiMarkets

namespace Lex.FullPackage

open NydMxiMarkets Finset

variable {T : Type*} [DecidableEq T] {B : Finset T → ℝ} {c : T → ℝ} {θ : ℝ}

def Best (B : Finset T → ℝ) (c : T → ℝ) (θ : ℝ) (P : Finset T) : Prop := ∀ Q, net B c θ Q ≤ net B c θ P

def Full (B : Finset T → ℝ) (c : T → ℝ) (θ : ℝ) (P : Finset T) : Prop := Best B c θ P ∧ ∀ Q, Best B c θ Q → P ⊆ Q → Q = P

theorem leaves_nothing_out {P : Finset T} (h : Full B c θ P) :
    (∀ i ∉ P, B (insert i P) - B P < θ * c i) ∧ ∀ i ∈ P, θ * c i ≤ B P - B (P.erase i) := by
  constructor
  · intro i hi
    have h1 : net B c θ (insert i P) < net B c θ P := by
      refine lt_of_le_of_ne (h.1 _) fun e => ?_
      have := h.2 (insert i P) (fun Q => (h.1 Q).trans e.ge) (subset_insert i P)
      exact hi (this ▸ mem_insert_self i P)
    unfold net at h1
    rw [sum_insert hi] at h1
    linarith
  · intro i hi
    have h1 := h.1 (P.erase i)
    unfold net at h1
    rw [← add_sum_erase P c hi] at h1
    linarith

theorem exists_full_above [Fintype T] {P : Finset T} (h : Best B c θ P) : ∃ Q, P ⊆ Q ∧ Full B c θ Q := by
  classical
  obtain ⟨Q, hQ, hmax⟩ := (univ.filter fun Q => Best B c θ Q ∧ P ⊆ Q).exists_max_image card ⟨P, mem_filter.2 ⟨mem_univ _, h, Subset.rfl⟩⟩
  obtain ⟨-, hb, hP⟩ := mem_filter.1 hQ
  exact ⟨Q, hP, hb, fun Q' hb' hs => (eq_of_subset_of_card_le hs (hmax Q' (mem_filter.2 ⟨mem_univ _, hb', hP.trans hs⟩))).symm⟩

theorem exists_full_best [Fintype T] (B : Finset T → ℝ) (c : T → ℝ) (θ : ℝ) : ∃ P, Full B c θ P := by
  obtain ⟨P, hP⟩ := exists_best_package B c θ
  obtain ⟨Q, _, hQ⟩ := exists_full_above hP
  exact ⟨Q, hQ⟩

theorem full_best_unique [Fintype T] {b c : T → ℝ} {θ : ℝ} {P : Finset T} (h : Full (fun P => ∑ i ∈ P, b i) c θ P) (i : T) : i ∈ P ↔ θ * c i ≤ b i := by
  obtain ⟨h1, h2⟩ := leaves_nothing_out h
  constructor
  · intro hi
    have := h2 i hi
    rw [← add_sum_erase P b hi] at this
    linarith
  · intro hi
    by_contra hn
    have := h1 i hn
    rw [sum_insert hn] at this
    linarith

example : Best (fun P : Finset (Fin 2) => ∑ _i ∈ P, (1 : ℝ)) (fun _ => 1) 1 ∅ ∧ ¬ Full (fun P : Finset (Fin 2) => ∑ _i ∈ P, (1 : ℝ)) (fun _ => 1) 1 ∅ ∧
    Full (fun P : Finset (Fin 2) => ∑ _i ∈ P, (1 : ℝ)) (fun _ => 1) 1 univ := by
  have hb : ∀ P, Best (fun P : Finset (Fin 2) => ∑ _i ∈ P, (1 : ℝ)) (fun _ => 1) 1 P := fun P Q => by simp [net]
  refine ⟨hb _, fun h => ?_, hb _, fun Q _ h => univ_subset_iff.1 h⟩
  have := h.2 univ (hb _) (empty_subset _)
  exact absurd (this ▸ mem_univ (0 : Fin 2)) (notMem_empty _)

end Lex.FullPackage
