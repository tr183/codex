import Lex.UniformHorizon

namespace Lex.UHRobust

open Filter

variable {W : World} {C : Contract W}

theorem superior_both_iff (l l' : C.Law) :
    (C.Superior l l' ∧ UniformHorizon.OldSuperior C l l') ↔ C.Superior l l' :=
  ⟨And.left, fun h => ⟨h, UniformHorizon.superior_old h⟩⟩

theorem justified_of_oldJustified {l : C.Law} (hf : l ∈ C.feasible)
    (h : ∀ x ∈ C.feasible, ¬ UniformHorizon.OldSuperior C x l) : C.Justified l :=
  ⟨hf, fun x hx hs => h x hx (UniformHorizon.superior_old hs)⟩

end Lex.UHRobust

namespace Lex.UHRobust

open Finset

theorem chance_sum_unbounded (ch : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (hch : ∀ n, c ≤ ch n) (M : ℝ) :
    ∃ N, M < ∑ n ∈ range N, ch n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (M / c)
  refine ⟨N, ?_⟩
  have h1 : (N : ℝ) * c ≤ ∑ n ∈ range N, ch n := by
    have := Finset.card_nsmul_le_sum (range N) ch c (fun n _ => hch n)
    simpa [nsmul_eq_mul] using this
  have h2 : M < N * c := by rwa [div_lt_iff₀ hc] at hN
  linarith

end Lex.UHRobust
