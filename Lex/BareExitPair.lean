import Lex.BareLifeGives

namespace Lex.BareExitPair

open Finset Filter Contract BareLifeFacts BareLifeGives

variable {W : World} {C : Contract W}

theorem paid_sub_spared (u v : C.State → W.Being → ℝ) (G : Finset W.Being) :
    paid C G u v (fun s b => v s b - u s b) - sparedSum C G (fun s b => v s b < u s b) (fun s b => u s b - v s b) =
      ∑ s ∈ C.states, C.prob s * ∑ b ∈ G, C.chance b * (v s b - u s b) := by
  classical
  unfold BareLifeFacts.paid sparedSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy (v s b) (u s b) with h | h | h
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]; ring
  · rw [ite_eq_right (not_lt.2 h.ge), ite_eq_right (not_lt.2 h.le), h]; ring
  · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le)]; ring

theorem pair_gives_total [DecidableEq W.Being] {u v : C.State → W.Being → ℝ} {x y : W.Being} (hxy : x ≠ y)
    (never : ∀ s, C.chance x * v s x + C.chance y * v s y ≤ C.chance x * u s x + C.chance y * u s y)
    (once : ∃ s, C.chance x * v s x + C.chance y * v s y < C.chance x * u s x + C.chance y * u s y) :
    paid C {x, y} u v (fun s b => v s b - u s b) < sparedSum C {x, y} (fun s b => v s b < u s b) (fun s b => u s b - v s b) := by
  rw [← sub_neg, paid_sub_spared]
  obtain ⟨s₀, h₀⟩ := once
  refine Finset.sum_neg' (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · rw [Finset.sum_pair hxy]
    exact mul_nonpos_of_nonneg_of_nonpos (C.prob_pos s).le (by linarith [never s])
  · rw [Finset.sum_pair hxy]
    exact mul_neg_of_pos_of_neg (C.prob_pos s₀) (by linarith)

theorem divorce_pair [DecidableEq W.Being] {x y : W.Being} {lM lU : C.Law} (hxy : x ≠ y)
    (others : ∀ s b, b ≠ x → b ≠ y → C.welfare lM s b ≤ C.welfare lU s b)
    (never : ∀ s, C.chance x * C.welfare lM s x + C.chance y * C.welfare lM s y ≤
      C.chance x * C.welfare lU s x + C.chance y * C.welfare lU s y)
    (once : ∃ s, C.chance x * C.welfare lM s x + C.chance y * C.welfare lM s y <
      C.chance x * C.welfare lU s x + C.chance y * C.welfare lU s y) : ¬ C.Superior lM lU := by
  refine divorce_total (G := {x, y}) (P := fun s b => C.welfare lM s b < C.welfare lU s b)
    (g := fun s b => C.welfare lU s b - C.welfare lM s b) (c := fun s b => C.welfare lM s b - C.welfare lU s b)
    (fun s b h => sub_nonneg.2 (le_of_lt h)) (fun s b _ => by linarith) (fun s b h => ⟨?_, by linarith⟩)
    (pair_gives_total hxy never once)
  by_contra hb
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  exact absurd (others s b hb.1 hb.2) (not_le.2 h)

theorem divorceRules_gives {x y : W.Being} {lM lU : C.Law} (h : Family.DivorceRules C x y lM lU) (hch : C.chance x = C.chance y) :
    (∀ s b, b ≠ x → b ≠ y → C.welfare lM s b ≤ C.welfare lU s b) ∧
    (∀ s, C.chance x * C.welfare lM s x + C.chance y * C.welfare lM s y ≤
      C.chance x * C.welfare lU s x + C.chance y * C.welfare lU s y) ∧
    ∃ s, C.chance x * C.welfare lM s x + C.chance y * C.welfare lM s y <
      C.chance x * C.welfare lU s x + C.chance y * C.welfare lU s y := by
  refine ⟨h.rest, fun s => ?_, ?_⟩
  · rw [hch, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h.total_le s) (C.chance_pos y).le
  · obtain ⟨s, -, hs⟩ := h.holdout
    refine ⟨s, ?_⟩
    rw [hch, ← mul_add, ← mul_add]
    exact mul_lt_mul_of_pos_left hs (C.chance_pos y)

example : ¬ Family.Small.dvM.Superior false true := by
  obtain ⟨h1, h2, h3⟩ := divorceRules_gives Family.Small.divorce_world.1 rfl
  exact divorce_pair (by decide) h1 h2 h3

end Lex.BareExitPair

#print axioms Lex.BareExitPair.paid_sub_spared
#print axioms Lex.BareExitPair.pair_gives_total
#print axioms Lex.BareExitPair.divorce_pair
#print axioms Lex.BareExitPair.divorceRules_gives
