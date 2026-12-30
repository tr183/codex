import Lex.BareExchange
import Lex.Contracts
import Lex.Obligations
import Lex.Corporations

namespace Lex.BareExplained

open Finset Contract Contracts

theorem kept_iff (p c d μ : ℝ) : sellerPay p c d μ false ≤ sellerPay p c d μ true ↔ c + μ ≤ d := by
  simp only [sellerPay]; constructor <;> intro h <;> linarith

variable {W : World} {C : Contract W} {l l' : C.Law}

theorem not_kept {se : W.Being} (hse : W.actor se) {keep brk : C.Action} {p c d : ℝ} {μ : C.State → ℝ}
    (hk : ∀ s, C.payoffIf l s se keep = p - c) (hb : ∀ s, C.payoffIf l s se brk = p - d + μ s) (h : ∀ s, d < c + μ s) :
    (∀ s, C.selfish s se → C.act l s se ≠ keep) ∧ ∃ s, C.act l s se ≠ keep := by
  have k : ∀ s, C.selfish s se → C.act l s se ≠ keep := fun s hs => act_ne_of_lt hse hs (a' := brk) (by rw [hk, hb]; linarith [h s])
  obtain ⟨s, hs⟩ := exists_selfish (C := C) hse
  exact ⟨k, s, k s hs⟩

theorem trust_iff (v p d : ℝ) (kept : C.State → Bool) :
    0 ≤ ∑ s ∈ C.states, C.prob s * buyerPay v p d true (kept s) ↔
      p * ∑ s ∈ C.states, C.prob s ≤ v * ∑ s ∈ C.states with kept s = true, C.prob s + d * ∑ s ∈ C.states with ¬ kept s = true, C.prob s := by
  have e : ∑ s ∈ C.states, C.prob s * buyerPay v p d true (kept s) = v * ∑ s ∈ C.states with kept s = true, C.prob s +
      d * ∑ s ∈ C.states with ¬ kept s = true, C.prob s - p * ∑ s ∈ C.states, C.prob s := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    cases kept s <;> simp [buyerPay] <;> ring
  rw [e]; exact sub_nonneg

theorem restitution_safe {v p : ℝ} (h : p ≤ v) (q : Bool) : 0 ≤ buyerPay v p p true q := by
  cases q <;> simp only [buyerPay] <;> linarith

theorem no_bite {a₁ a₂ : W.Being} (h : ∀ s, ¬ (C.bad s a₁ ∧ C.bad s a₂) → ∀ b, C.welfare l' s b = C.welfare l s b)
    (hno : ∀ s, ¬ (C.bad s a₁ ∧ C.bad s a₂)) : (∀ s b, C.welfare l' s b = C.welfare l s b) ∧ ¬ C.Superior l' l ∧ ¬ C.Superior l l' := by
  have e : ∀ s b, C.welfare l' s b = C.welfare l s b := fun s => h s (hno s)
  exact ⟨e, not_superior_of_le fun s b => (e s b).le, not_superior_of_le fun s b => (e s b).ge⟩

theorem owners_bear {V u pay taken waste : ℝ} (h : pay + taken = u) : V - (taken + waste) - pay = V - u - waste := by linarith

theorem counted_alike (F : Windfalls C) {y : W.Being} {s : C.State}
    (h : F.gets l s y - F.windfall l s y = F.gets l' s y - F.windfall l' s y) : C.welfare l s y = C.welfare l' s y := by
  rw [F.welfare_eq, F.welfare_eq]; exact h

theorem receipt_restored (F : Windfalls C) {x y : W.Being} {t : C.State → ℝ} (hx : ∀ s, C.welfare l' s x = C.welfare l s x + t s)
    (ht : ∀ s, 0 ≤ t s) (hy : ∀ s, F.gets l s y - F.windfall l s y = F.gets l' s y - F.windfall l' s y)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b) (hocc : ∃ s, 0 < t s) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨s₀, h0⟩ := hocc
  have hS : C.Superior l' l := superior_of_paretoBetter ⟨fun s b => by
    by_cases hbx : b = x
    · subst hbx; rw [hx]; linarith [ht s]
    · by_cases hby : b = y
      · subst hby; exact (counted_alike F (hy s)).le
      · exact hrest s b hbx hby, s₀, x, by rw [hx]; linarith⟩
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

theorem bothSides_case {a₁ a₂ x y : W.Being} {t : C.State → ℝ} (h : Obligations.BothSides C a₁ a₂ x y l l' t) {s : C.State}
    (hs : ¬ (C.bad s a₁ ∧ C.bad s a₂)) : C.welfare l' s x = C.welfare l s x ∧ C.welfare l' s y = C.welfare l s y := by
  have ht : t s = 0 := ((h.nonneg s).lt_or_eq.resolve_left fun hp => hs (h.collusion s hp)).symm
  exact ⟨by rw [h.winner, ht, sub_zero], by rw [h.loser, ht, add_zero]⟩

end Lex.BareExplained
