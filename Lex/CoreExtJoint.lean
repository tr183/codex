import Lex.HumansOnly

open Finset

namespace Lex.CoreExtJoint

open Lineages.M Population.RecountModel

def σJ (l : Bool × Bool) (s : Fin 4) (b : B) : ℝ := σ₁ l.1 s b + (if l.2 then 1 else 2)

theorem σJ_nonneg (l : Bool × Bool) (s : Fin 4) (b : B) : 0 ≤ σJ l s b := by
  unfold σJ
  have := σ₁_nonneg l.1 s b
  split_ifs <;> linarith

noncomputable abbrev CJ : Contract HumansOnly.RecountH.worldR :=
  { Lineages.M.con (Bool × Bool) σJ σJ_nonneg (fun _ _ => True) with
    persons_equal := fun _ _ _ _ => rfl
    animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [HumansOnly.RecountH.kindR] at hb }

def σ₂J (l : Bool × Bool) (s : Fin 4) (b : Fin 4) : ℝ := σ₂ l.1 s b + (if l.2 then 1 else 2)

theorem σ₂J_nonneg (l : Bool × Bool) (s : Fin 4) (b : Fin 4) : 0 ≤ σ₂J l s b := by
  unfold σ₂J
  have := σ₂_nonneg l.1 s b
  split_ifs <;> linarith

noncomputable abbrev C₂J : Contract (Worlds.humans 4) :=
  Worlds.buildOneBad (n := 4) (by norm_num) (Bool × Bool) Unit σ₂J σ₂J_nonneg (fun _ _ _ => ())
    (fun l s b _ => -σ₂J l s b) (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => by simp)
    (fun _ _ _ _ => le_rfl)

noncomputable def recountJ : Population.Recount CJ C₂J where
  law := Equiv.refl _
  feasible_iff _ := Iff.rfl
  state := Equiv.refl _
  prob_eq _ := rfl
  lin := Equiv.refl _
  standing_eq _ := rfl
  horizon T L := by
    constructor
    · intro _
      exact ⟨L, Nat.zero_le T, rfl⟩
    · intro _
      fin_cases L
      exacts [⟨0, Nat.zero_le T, rfl⟩, ⟨1, Nat.zero_le T, rfl⟩, ⟨2, Nat.zero_le T, rfl⟩, ⟨3, Nat.zero_le T, rfl⟩]
  gen₁ _ _ _ := rfl
  gen₂ _ _ _ := rfl
  u l _ L := -((if l.1 = true ∧ L = 3 then 1 else 0) + (if l.2 then 1 else 2))
  uniform₁ _ _ _ := rfl
  uniform₂ _ _ _ := rfl

theorem concernJ (a : Bool) : HumansOnly.AnimalConcern CJ (a, true) (a, false) (fun _ _ => 1) (fun _ _ => 2) :=
  ⟨fun s b => by
    show -σJ (a, true) s b = -σJ (a, false) s b - 1 + 2
    simp only [σJ, if_true, Bool.false_eq_true, if_false]
    ring⟩

theorem badMinorityJ : BadMinority CJ :=
  ⟨fun b hb => (Lineages.M.badMinority (Bool × Bool) σJ σJ_nonneg (fun _ _ => True)).lt_half b hb⟩

theorem best_le (l : Bool × Bool) (s : Fin 4) (b : B) : CJ.welfare l s b ≤ CJ.welfare (false, true) s b := by
  show -σJ l s b ≤ -σJ (false, true) s b
  rcases l with ⟨x, y⟩
  have h1 : σ₁ false s b = 0 := by simp [σ₁]
  have h2 := σ₁_nonneg x s b
  unfold σJ
  rw [h1]
  cases y <;> simp <;> linarith

theorem joint_cg_r_aw :
    (∀ b : B, HumansOnly.RecountH.worldR.kind b = .human ∨ HumansOnly.RecountH.worldR.kind b = .merged) ∧
    Contract.CopiesShareGen HumansOnly.RecountH.worldR ∧ Contract.CopiesShareGen (Worlds.humans 4) ∧
    BadMinority CJ ∧
    (HumansOnly.RecountH.worldR.kind 3 = .merged ∧ HumansOnly.RecountH.worldR.actor 3 ∧
      copies (W := HumansOnly.RecountH.worldR) (3 : B) = 2 ∧ (∃ s, CJ.bad s 3) ∧ ∃ s, ¬ CJ.bad s 3) ∧
    (∀ l, C₂J.Justified (recountJ.law l) ↔ CJ.Justified l) ∧
    HumansOnly.AnimalConcern CJ (false, true) (false, false) (fun _ _ => 1) (fun _ _ => 2) ∧
    CJ.Superior (false, true) (false, false) ∧ ¬ CJ.Justified (false, false) ∧
    CJ.Justified (false, true) ∧ C₂J.Justified (false, true) := by
  have hJ : CJ.Justified (false, true) :=
    ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => best_le l' s b⟩
  have hS : CJ.Superior (false, true) (false, false) :=
    (concernJ false).superior (fun _ _ => by norm_num) ⟨0, 0, by norm_num⟩
  refine ⟨fun b => ?_, recountJ.gen₁, recountJ.gen₂, badMinorityJ, ⟨rfl, trivial, Lineages.M.copies_ai,
    ⟨3, show linM 3 = 3 from rfl⟩, ⟨0, show ¬ linM 3 = 0 by decide⟩⟩, recountJ.justified_iff, concernJ false, hS,
    (concernJ false).unprotected_rejected (Set.mem_univ _) (fun _ _ => by norm_num) ⟨0, 0, by norm_num⟩, hJ,
    (recountJ.justified_iff (false, true)).2 hJ⟩
  fin_cases b <;> simp [HumansOnly.RecountH.kindR]

end Lex.CoreExtJoint
