import Lex.GroupLift

namespace Lex.SmallTable

open Contract Finset Filter
open Lex.Checks.TwoOffices (world kindT)
open GroupLift.Example (badE freeE)

noncomputable abbrev mk {Law : Type} (w : Law → Fin 3 → Fin 5 → ℝ) (free : Law → Fin 5 → Prop := fun _ _ => True) :
    Contract world :=
  Assemble.assemble Law Set.univ
    { State := Fin 3, states := Finset.univ, bad := badE
      some_bad := fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩
      some_good := fun s => ⟨if s = 0 then 1 else 0, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [kindT] at hb }
    (Assemble.Economy.table w fun _ _ _ h => absurd trivial h)
    (N := { free := fun l b _ => free l b })

variable {Law : Type} {w : Law → Fin 3 → Fin 5 → ℝ} {free : Law → Fin 5 → Prop}

theorem valueP_eq (T : ℕ) (φ : ℝ → ℝ) (v : Fin 3 → Fin 5 → ℝ) :
    valueP (mk w free) T φ v = ∑ s : Fin 3, ∑ b : Fin 5, φ (v s b) := by
  unfold Contract.valueP
  rw [Checks.TwoOffices.upto_eq T]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by
    show (1 : ℝ) * 1 * φ _ = _
    rw [one_mul, one_mul]

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (l : Law) :
    (mk w free).value T φ l = ∑ s : Fin 3, ∑ b : Fin 5, φ (w l s b) := valueP_eq T φ (w l)

theorem rights (l : Law) : RightsTest (mk w free) l := rightsTest_of_same_holds _ fun _ _ _ _ _ => Iff.rfl

theorem negS_zero {l : Law} (h : ∀ s b, 0 ≤ w l s b) : negS (mk w free) l = fun _ _ => 0 := by
  funext s b
  show -max (-(w l s b)) 0 = 0
  rw [max_eq_right (by linarith [h s b]), neg_zero]

theorem negS_eq (l : Law) : negS (mk w free) l = fun s b => min (w l s b) 0 := by
  funext s b
  show -max (-(w l s b)) 0 = min (w l s b) 0
  rw [← min_neg_neg, neg_neg, neg_zero]

section Four

variable {w : Bool × Bool → Fin 3 → Fin 5 → ℝ}

theorem lift_zero (y : Bool) : ExactLift (mk w freeE) (false, y) (0 : Fin 5) () (true, y) := by
  refine ⟨⟨fun _ => rfl, fun h => absurd h (by decide)⟩, fun c z hn => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
  have hc : c ≠ 0 := fun e => hn ⟨e, rfl⟩
  exact and_congr (iff_of_true (fun e => absurd e hc) fun e => absurd e hc) Iff.rfl

theorem lift_one (y : Bool) : ExactLift (mk w freeE) (y, false) (1 : Fin 5) () (y, true) := by
  refine ⟨⟨fun h => absurd h (by decide), fun _ => rfl⟩, fun c z hn => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
  have hc : c ≠ 1 := fun e => hn ⟨e, rfl⟩
  exact and_congr Iff.rfl (iff_of_true (fun e => absurd e hc) fun e => absurd e hc)

theorem provisions : ProvisionsComplete (mk w freeE) := by
  rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
  have h0 := h.free_eq (0 : Fin 5) ()
  have h1 := h.free_eq (1 : Fin 5) ()
  have e0 : a = a' := by
    have : (a = true) ↔ (a' = true) := by simpa [freeE] using h0
    cases a <;> cases a' <;> simp_all
  have e1 : b = b' := by
    have : (b = true) ↔ (b' = true) := by simpa [freeE] using h1
    cases b <;> cases b' <;> simp_all
  rw [e0, e1]

theorem free_all (c : world.Being) (z : world.Liberty) : (mk w freeE).free (true, true) c z :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem not_free_zero (y : Bool) : ¬ (mk w freeE).free (false, y) (0 : Fin 5) () := fun h => absurd (h.1 rfl) (by simp)

theorem not_free_one (y : Bool) : ¬ (mk w freeE).free (y, false) (1 : Fin 5) () := fun h => absurd (h.2 rfl) (by simp)

theorem curtailed {l : Bool × Bool} {c : Fin 5} {z : Unit} (h : ¬ (mk w freeE).free l c z) :
    (c = 0 ∧ l.1 = false) ∨ (c = 1 ∧ l.2 = false) :=
  GroupLift.Example.not_free h

end Four

end Lex.SmallTable
