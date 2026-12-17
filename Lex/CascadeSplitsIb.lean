import Lex.CascadePlain
import Lex.AppealsOscillating

namespace Lex.CascadeSplitsI

open Contract MinCascade CascadePlain

section Layers

open AppealsOscillating

noncomputable abbrev cO := CO (1 / 4) (by norm_num)

theorem cO_plain : Plain cO := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cO_J : {n | cO.Justified n} = ({0, 1} : Set ℕ) := by
  refine Set.ext fun (n : ℕ) => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hn : n ≤ 2
  · rw [model_osc_dear hn]; constructor <;> intro h <;> omega
  · have h2 : ¬ (n = 0 ∨ n = 1) := by omega
    exact iff_of_false (fun h => hn h.1) h2

theorem σO_le (m : ℕ) (hm : m ≤ 1) (s : Fin 2 × Fin 4) (b : Fin 2) : σO (1 / 4) m s b ≤ 2 := by
  have : (m : ℝ) ≤ 1 := by exact_mod_cast hm
  unfold σO; split_ifs <;> nlinarith

theorem cO_floor (m : ℕ) (hm : m ≤ 1) (t : ℝ) : Floor cO t m ↔ t ≤ -2 :=
  floor_iff_of_min (C := cO) (l := m) (fun s b => by show (-2:ℝ) ≤ -σO (1 / 4) m s b; linarith [σO_le m hm s b])
    ((0, 0) : Fin 2 × Fin 4) (0 : Fin 2) (by show -σO (1 / 4) m (0, 0) 0 = -2; simp [σO, wrongO]; norm_num) t

theorem cO_cascade (I : Institutions cO) (t : ℝ) : cO.Cascade I t = ({0, 1} : Set ℕ) := by
  have j0 : cO.Justified 0 := by have := cO_J ▸ (show (0:ℕ) ∈ ({0, 1} : Set ℕ) from Or.inl rfl); exact this
  have j1 : cO.Justified 1 := by
    have := cO_J ▸ (show (1:ℕ) ∈ ({0, 1} : Set ℕ) from Or.inr rfl); exact this
  exact cO_plain.cascade_pair_same I t cO_J
    (iff_of_true (veiledProtects_of_justified_welfare_neg (fun _ _ _ => rfl) j0)
      (veiledProtects_of_justified_welfare_neg (fun _ _ _ => rfl) j1))
    (cO_floor 0 (by norm_num)) (cO_floor 1 le_rfl)

theorem cO_undom (I : Institutions cO) (t : ℝ) : undom (TieBreaks.tests cO I t) {0, 1} = ({0, 1} : Set ℕ) := by
  have j0 : cO.Justified 0 := by have := cO_J ▸ (show (0:ℕ) ∈ ({0, 1} : Set ℕ) from Or.inl rfl); exact this
  have j1 : cO.Justified 1 := by
    have := cO_J ▸ (show (1:ℕ) ∈ ({0, 1} : Set ℕ) from Or.inr rfl); exact this
  exact cO_plain.undom_pair_tie I t j0 j1
    (iff_of_true (veiledProtects_of_justified_welfare_neg (fun _ _ _ => rfl) j0)
      (veiledProtects_of_justified_welfare_neg (fun _ _ _ => rfl) j1))
    (by rw [cO_floor 0 (by norm_num), cO_floor 1 le_rfl])

end Layers

end Lex.CascadeSplitsI
