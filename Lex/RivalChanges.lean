import Lex.Basic

namespace Lex.RivalChanges

def Rejects (F : Set (ℝ → ℝ)) (a b : (ℝ → ℝ) → ℝ) : Prop := (∀ φ ∈ F, b φ ≤ a φ) ∧ ∃ φ ∈ F, b φ < a φ

theorem one_rival_iff {K : Set (ℝ → ℝ)} (hK : ∀ φ ∈ K, Chooser φ) (a b : (ℝ → ℝ) → ℝ) :
    (∀ F : Set (ℝ → ℝ), K ⊆ F → (∀ φ ∈ F, Chooser φ) → Rejects F a b) ↔
      (∀ φ, Chooser φ → b φ ≤ a φ) ∧ ∃ φ ∈ K, b φ < a φ :=
  ⟨fun h => ⟨(h {φ | Chooser φ} hK fun _ hφ => hφ).1, (h K subset_rfl hK).2⟩,
    fun h _ hKF hF => ⟨fun φ hφ => h.1 φ (hF φ hφ), h.2.imp fun _ hφ => ⟨hKF hφ.1, hφ.2⟩⟩⟩

def val (a b c : ℝ) (φ : ℝ → ℝ) : ℝ := φ a + φ b + φ c

theorem second_of_not_first {φ : ℝ → ℝ} (hφ : Chooser φ) (h : ¬ val 0 4 6 φ < val 0 5 6 φ) :
    val 0 4 6 φ ≤ val 1 4 4 φ := by
  unfold val at *
  have h5 : φ 5 ≤ φ 4 := by linarith [not_lt.1 h]
  have h1 : φ 0 ≤ φ 1 := hφ.1 (by norm_num)
  have hc := hφ.2.2 (Set.mem_univ (4 : ℝ)) (Set.mem_univ (6 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at hc
  linarith

theorem rejected {F : Set (ℝ → ℝ)} (hF : ∀ φ ∈ F, Chooser φ) (h1 : (fun x : ℝ => min x 1) ∈ F) :
    Rejects F (val 0 5 6) (val 0 4 6) ∨ Rejects F (val 1 4 4) (val 0 4 6) := by
  by_cases h : ∃ φ ∈ F, val 0 4 6 φ < val 0 5 6 φ
  · refine Or.inl ⟨fun φ hφ => ?_, h⟩
    have : φ 4 ≤ φ 5 := (hF φ hφ).1 (by norm_num)
    unfold val
    linarith
  · refine Or.inr ⟨fun φ hφ => second_of_not_first (hF φ hφ) fun hlt => h ⟨φ, hφ, hlt⟩, _, h1, ?_⟩
    norm_num [val]

theorem rejected_by_no_single_rival :
    (∀ F : Set (ℝ → ℝ), {fun x : ℝ => min x 1} ⊆ F → (∀ φ ∈ F, Chooser φ) →
        Rejects F (val 0 5 6) (val 0 4 6) ∨ Rejects F (val 1 4 4) (val 0 4 6)) ∧
      (¬ ∀ F : Set (ℝ → ℝ), {fun x : ℝ => min x 1} ⊆ F → (∀ φ ∈ F, Chooser φ) → Rejects F (val 0 5 6) (val 0 4 6)) ∧
      ¬ ∀ F : Set (ℝ → ℝ), {fun x : ℝ => min x 1} ⊆ F → (∀ φ ∈ F, Chooser φ) → Rejects F (val 1 4 4) (val 0 4 6) := by
  have hK : ∀ φ ∈ ({fun x : ℝ => min x 1} : Set (ℝ → ℝ)), Chooser φ := fun φ hφ => by
    rw [Set.mem_singleton_iff.1 hφ]; exact chooser_min 1
  refine ⟨fun F h1 hF => rejected hF (h1 rfl), ?_, ?_⟩
  · rw [one_rival_iff hK]
    rintro ⟨-, φ, hφ, hlt⟩
    rw [Set.mem_singleton_iff.1 hφ] at hlt
    norm_num [val] at hlt
  · rw [one_rival_iff hK]
    rintro ⟨h, -⟩
    have := h id chooser_id
    norm_num [val] at this

end Lex.RivalChanges
