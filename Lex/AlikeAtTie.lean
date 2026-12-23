import Lex.AlikeAtLaw

namespace Lex

namespace AlikeAtLaw

open Contract AlikeEligible AlikeReading

variable {W : World} {C : Contract W}

namespace Split

open Lex.Checks.TwoOffices (world kindT)
open Lex.Inst.Restriction.UnequalModel (badU)
open Third (LeavesSure swap_eq)

def H (l : Fin 3) (b : Fin 5) : Prop := (l ≠ 1 → b ≠ 1) ∧ (l = 1 → b ≠ 0)

noncomputable def loss (l : Fin 3) (b : Fin 5) : ℝ := if l = 2 ∧ b = 0 then 1 else 0

theorem loss_nonneg (l : Fin 3) (b : Fin 5) : 0 ≤ loss l b := by unfold loss; split_ifs <;> norm_num

noncomputable abbrev D : Contract world :=
  mkS (fun _ : Fin 3 => 1) (fun _ => one_pos) badU
    (fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩)
    (fun s => ⟨if s = 0 then 1 else 0, by fin_cases s <;> decide⟩)
    (fun b => by fin_cases b <;> decide) (Fin 3) (fun l _ b => loss l b) (fun l _ b => loss_nonneg l b) H

variable {A : (D.State → world.Being → ℝ) → D.State → world.Being → ℝ}

theorem full_eq (hA : LeavesSure D A) (l : Fin 3) (s : Fin 3) (c : Fin 5) :
    full D A l s c = (((0 - loss l c, loss l c), fun _ => 0), (0 - loss l c, -loss l c)) := by
  have e1 : A (D.welfare l) = fun _ b => 0 - loss l b := hA fun b => 0 - loss l b
  have e2 : A (negS D l) = fun _ b => -loss l b := hA fun b => -loss l b
  unfold full obsJ
  rw [e1, e2]; rfl

noncomputable def same : Coupling D where
  γ := fun (s s' : Fin 3) => if s' = s then 1 else 0
  nonneg s s' := by split_ifs <;> norm_num
  left s := by show ∑ s' : Fin 3, (if s' = s then (1 : ℝ) else 0) = 1; simp
  right s' := by show ∑ s : Fin 3, (if s' = s then (1 : ℝ) else 0) = 1; simp

theorem same_rights_differ (hA : LeavesSure D A) :
    (∀ b r, D.holds (0 : Fin 3) b r ↔ D.holds (2 : Fin 3) b r) ∧
    ¬ RightsTestR D A (0 : Fin 3) ∧ RightsTestR D A (2 : Fin 3) := by
  refine ⟨fun b r => ?_, ?_, ?_⟩
  · show H 0 b ↔ H 2 b; simp [H]
  · have hal : AlikeAt D A (0 : Fin 3) (0 : Fin 5) (1 : Fin 5) := by
      refine ⟨rfl, fun _ => Iff.rfl, (1 : Fin 3), Set.mem_univ _, same, fun c r => ?_, fun s s' _ c => ?_⟩
      · rw [swap_eq]
        show H 1 c ↔ H 0 (Equiv.swap 0 1 c)
        revert c; unfold H; decide
      · show full D A (1 : Fin 3) s' c = full D A (0 : Fin 3) s _
        rw [full_eq hA, full_eq hA]
        simp only [loss]
        norm_num
    exact not_rightsTestR_of_alike (r := ()) hal trivial trivial (show H 0 0 by simp [H]) (show ¬ H 0 1 by simp [H])
  · have key : ∀ b : Fin 5, b ≠ 1 → ¬ AlikeAt D A (2 : Fin 3) b (1 : Fin 5) := by
      rintro b hb ⟨-, -, k, -, m, hm⟩
      obtain ⟨s, hs⟩ := m.exists_left (0 : Fin 3)
      have h1 : H k 1 ↔ H 2 b := by
        have := hm.holds (1 : Fin 5) (); rw [swap_eq, Equiv.swap_apply_right] at this; exact this
      have h2 : ∀ c : Fin 5, loss k c = loss 2 (Equiv.swap b 1 c) := fun c => by
        have : full D A k (0 : Fin 3) c = full D A (2 : Fin 3) s _ := hm.obs s _ hs c
        rw [full_eq hA, full_eq hA, swap_eq] at this
        exact congrArg (·.1.1.2) this
      have hk : k = (1 : Fin 3) := by
        by_contra hn
        exact (h1.2 ⟨fun _ => hb, fun e => absurd e (by decide)⟩).1 hn rfl
      have h3 := h2 (Equiv.swap b 1 0)
      rw [Equiv.swap_apply_self, hk] at h3
      simp [loss] at h3
    intro r b b' _ _ hal
    by_cases h1 : b = 1
    · subst h1
      by_cases h2 : b' = 1
      · subst h2; exact Iff.rfl
      · exact absurd (AlikeAtO.symm hal) (key b' h2)
    · by_cases h2 : b' = 1
      · subst h2; exact absurd hal (key b h1)
      · exact iff_of_true (show H 2 b from ⟨fun _ => h1, fun e => absurd e (by decide)⟩)
          (show H 2 b' from ⟨fun _ => h2, fun e => absurd e (by decide)⟩)

end Split

end AlikeAtLaw

end Lex

#print axioms Lex.AlikeAtLaw.Split.same_rights_differ
