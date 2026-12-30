import Lex.Axioms

namespace Lex.SanctionLeft

variable {A : Type*} {u S : A → ℝ} {m : ℝ} {o : Set A}

theorem same_best (a : A) : IsMaxOn (fun x => u x - (S x - m)) o a ↔ IsMaxOn (fun x => u x - S x) o a := by
  refine forall₂_congr fun x _ => ?_
  show u x - (S x - m) ≤ u a - (S a - m) ↔ u x - S x ≤ u a - S a
  constructor <;> intro h <;> linarith

theorem saved (least : IsLeast (S '' o) m) : (∀ a ∈ o, u a - (S a - m) = u a - S a + m) ∧ (∀ a ∈ o, 0 ≤ S a - m) ∧ ∃ a ∈ o, S a - m = 0 := by
  refine ⟨fun a _ => by ring, fun a ha => sub_nonneg.2 (least.2 ⟨a, ha, rfl⟩), ?_⟩
  obtain ⟨a, ha, h⟩ := least.1
  exact ⟨a, ha, sub_eq_zero.2 h⟩

theorem struck_superior {W : World} {C : Contract W} {l l' : C.Law} {b : W.Being} {m : C.State → ℝ} (h0 : ∀ s, 0 ≤ m s) (h1 : ∃ s, 0 < m s)
    (own : ∀ s, C.welfare l' s b = C.welfare l s b + m s) (rest : ∀ s b', b' ≠ b → C.welfare l' s b' = C.welfare l s b') : C.Superior l' l := by
  obtain ⟨s, hs⟩ := h1
  exact Contract.superior_of_paretoBetter (Contract.paretoBetter_of_one (b := b) (fun s b' h => (rest s b' h).ge) (fun s => by rw [own]; linarith [h0 s]) ⟨s, by rw [own]; linarith⟩)

def missing (n : ℕ) : ℝ := 10 - n

def cost (n : ℕ) : ℝ := if n = 0 then 0 else -2

theorem nine_of_ten : IsMaxOn (fun n => cost n - missing n) {0, 9} 9 ∧ IsMaxOn (fun n => cost n - (missing n - 1)) {0, 9} 9 ∧ IsLeast (missing '' {0, 9}) 1 := by
  have h : IsMaxOn (fun n => cost n - missing n) {0, 9} 9 := by
    rintro n (rfl | rfl)
    · show cost 0 - missing 0 ≤ cost 9 - missing 9
      norm_num [cost, missing]
    · show cost 9 - missing 9 ≤ cost 9 - missing 9
      exact le_rfl
  refine ⟨h, (same_best 9).2 h, ⟨9, by simp, by norm_num [missing]⟩, ?_⟩
  rintro x ⟨n, rfl | rfl, rfl⟩ <;> norm_num [missing]

end Lex.SanctionLeft
