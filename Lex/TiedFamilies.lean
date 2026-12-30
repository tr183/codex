import Lex.Axioms
import Lex.CostlyTwoGroup

namespace Lex.TiedFamilies

theorem two_of_four : MinCascade.undom [fun p : Bool × Bool => p.1 = true ∧ p.2 = true, fun p => p.1 = false ∧ p.2 = false] Set.univ =
    {(true, true), (false, false)} := by
  ext ⟨x, y⟩
  cases x <;> cases y <;> simp [MinCascade.undom, MinCascade.Dom]

section Tie

open CostlyTwoGroup

variable {u v G L lam q r r' : ℝ}

theorem same_points (tie : G = lam * L) : Rr u v G L lam (L + q) = Fq₂ u v lam q := by
  unfold Rr Fq₂
  refine Prod.ext ?_ ?_
  · show u + G - lam * (L + q) = u - lam * q
    rw [tie]; ring
  · show v - L + (L + q) = v + q
    ring

theorem none_beaten (hlam : 1 < lam) (hr : (lam + 1) * r ≤ u + G - v + L) (hr' : (lam + 1) * r' ≤ u + G - v + L) :
    ¬ CostlyTwoGroup.Beats (Rr u v G L lam r') (Rr u v G L lam r) := by
  intro h
  rw [CostlyTwoGroup.beats_iff] at h
  have m : ∀ x, (lam + 1) * x ≤ u + G - v + L → min (Rr u v G L lam x).1 (Rr u v G L lam x).2 = v - L + x := fun x hx => by
    simp only [Rr]; exact min_eq_right (by linarith)
  obtain ⟨h1, h2, h3⟩ := h
  rw [m r hr, m r' hr'] at h1 h3
  simp only [Rr] at h2 h3
  have h4 : r' ≤ r := by
    have : (lam - 1) * r' ≤ (lam - 1) * r := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have e : r = r' := le_antisymm (by linarith) h4
  subst e
  rcases h3 with h3 | h3 <;> exact lt_irrefl _ h3

theorem families_tie (hlam : 1 < lam) (tie : G = lam * L) (hq : (lam + 1) * q ≤ u - v)
    (hr : (lam + 1) * r ≤ u + G - v + L) :
    ¬ CostlyTwoGroup.Beats (Fq₂ u v lam q) (Rr u v G L lam r) ∧ ¬ CostlyTwoGroup.Beats (Rr u v G L lam r) (Fq₂ u v lam q) := by
  have hq' : (lam + 1) * (L + q) ≤ u + G - v + L := by rw [tie]; linarith
  rw [← same_points (u := u) (v := v) (q := q) tie]
  exact ⟨none_beaten hlam hr hq', none_beaten hlam hq' hr⟩

end Tie

example : ¬ CostlyTwoGroup.Beats (CostlyTwoGroup.Fq₂ 10 0 2 1) (CostlyTwoGroup.Rr 10 0 2 1 2 3) ∧
    ¬ CostlyTwoGroup.Beats (CostlyTwoGroup.Rr 10 0 2 1 2 3) (CostlyTwoGroup.Fq₂ 10 0 2 1) :=
  families_tie (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Lex.TiedFamilies
