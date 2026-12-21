import Lex.Axioms
import Mathlib

namespace Lex.TransitionCost

open Contract

variable {W : World} {C : Contract W}

structure CostlyMove (C : Contract W) (l1 move : C.Law) where
  cost : C.State → W.Being → ℝ
  cost_nonneg : ∀ s b, 0 ≤ cost s b
  welfare_eq : ∀ s b, C.welfare move s b = C.welfare l1 s b - cost s b

theorem continue_superior {l0 l1 move : C.Law} (h : CostlyMove C l1 move)
    (hgain : ∀ s b, C.welfare l1 s b - C.welfare l0 s b ≤ h.cost s b)
    (hstrict : ∃ s b, C.welfare l1 s b - C.welfare l0 s b < h.cost s b) :
    C.Superior l0 move :=
  superior_of_paretoBetter
    ⟨fun s b => by rw [h.welfare_eq]; linarith [hgain s b],
     let ⟨s, b, hb⟩ := hstrict; ⟨s, b, by rw [h.welfare_eq]; linarith⟩⟩

theorem move_not_justified {l0 l1 move : C.Law} (h : CostlyMove C l1 move)
    (hgain : ∀ s b, C.welfare l1 s b - C.welfare l0 s b ≤ h.cost s b)
    (hstrict : ∃ s b, C.welfare l1 s b - C.welfare l0 s b < h.cost s b) (h0 : l0 ∈ C.feasible) :
    ¬ C.Justified move :=
  not_justified_of_superior h0 (continue_superior h hgain hstrict)

end Lex.TransitionCost

namespace Lex.TransitionCostToy

noncomputable def val (φ : ℝ → ℝ) (w : Fin 2 → ℝ) : ℝ := (1 / 2) * φ (w 0) + (1 / 2) * φ (w 1)

def L0 : Fin 2 → ℝ := ![3, 0]
noncomputable def move : Fin 2 → ℝ := ![9 / 10, 9 / 10]

noncomputable def cautious (x : ℝ) : ℝ := min x (9 / 10)

theorem cautious_mono : Monotone cautious := fun _ _ h => min_le_min_right _ h

theorem cautious_concave : ConcaveOn ℝ Set.univ cautious :=
  (concaveOn_id convex_univ).inf (concaveOn_const _ convex_univ)

theorem util_prefers_continue : val id move < val id L0 := by
  simp [val, move, L0]; norm_num

theorem cautious_prefers_move : val cautious L0 < val cautious move := by
  simp [val, move, L0, cautious]; norm_num

theorem split :
    (∃ φ : ℝ → ℝ, Monotone φ ∧ ConcaveOn ℝ Set.univ φ ∧ val φ move < val φ L0) ∧
    (∃ φ : ℝ → ℝ, Monotone φ ∧ ConcaveOn ℝ Set.univ φ ∧ val φ L0 < val φ move) :=
  ⟨⟨id, monotone_id, concaveOn_id convex_univ, util_prefers_continue⟩,
   ⟨cautious, cautious_mono, cautious_concave, cautious_prefers_move⟩⟩

end Lex.TransitionCostToy
