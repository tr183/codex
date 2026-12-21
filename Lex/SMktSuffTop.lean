import Lex.CostlyTwoGroupOrder

namespace Lex.CostlyTwoGroupOrder

open CostlyTwoGroup MinCascade

variable {u v G L lam : ℝ}

theorem od_R_of_suff (hl : 1 < lam) (hlt : gF u v lam < gR u v G L lam) {Suff Rights : Law → Prop} {phi : Prop}
    (hphi : phi) (hSuff : Suff (Rstar u v G L lam))
    (hRt : ∀ a ∈ Jm u v G L lam, ∀ b ∈ Jm u v G L lam, (Rights a ↔ Rights b)) :
    undom (tests u v G L lam Suff Rights phi) (Jm u v G L lam) = {Rstar u v G L lam} := by
  have ht : tstar u v G L lam = gR u v G L lam := max_eq_right hlt.le
  have hM : tstar u v G L lam ≤ guar (lev u v G L lam (Rstar u v G L lam)) := by
    rw [guar_Rstar hl]; exact le_of_eq ht
  have hMJ := top_mem_J hl hM
  refine undom_eq_singleton _ hMJ fun l hl' hne => ⟨fun P hP hPl => ?_, ?_⟩
  · rcases mem_tests.1 hP with rfl | rfl | rfl | rfl
    · exact hSuff
    · exact Or.inr hphi
    · exact (hRt l hl' _ hMJ).1 hPl
    · exact hM
  · refine ⟨_, mem_tests.2 (Or.inr (Or.inr (Or.inr rfl))), hM, fun hfl => hne ?_⟩
    rcases top_cases hl hfl with ⟨-, -, e⟩ | ⟨-, rfl, -⟩
    · rw [ht] at e; exact absurd e (ne_of_lt hlt)
    · rfl

theorem od_F_of_suff (hl : 1 < lam) (hlt : gR u v G L lam < gF u v lam) {Suff Rights : Law → Prop} {phi : Prop}
    (hSuff : Suff (Fstar u v lam))
    (hRt : ∀ a ∈ Jm u v G L lam, ∀ b ∈ Jm u v G L lam, (Rights a ↔ Rights b)) :
    undom (tests u v G L lam Suff Rights phi) (Jm u v G L lam) = {Fstar u v lam} := by
  have ht : tstar u v G L lam = gF u v lam := max_eq_left hlt.le
  have hM : tstar u v G L lam ≤ guar (lev u v G L lam (Fstar u v lam)) := by
    rw [guar_Fstar hl]; exact le_of_eq ht
  have hMJ := top_mem_J hl hM
  refine undom_eq_singleton _ hMJ fun l hl' hne => ⟨fun P hP hPl => ?_, ?_⟩
  · rcases mem_tests.1 hP with rfl | rfl | rfl | rfl
    · exact hSuff
    · exact Or.inl rfl
    · exact (hRt l hl' _ hMJ).1 hPl
    · exact hM
  · refine ⟨_, mem_tests.2 (Or.inr (Or.inr (Or.inr rfl))), hM, fun hfl => hne ?_⟩
    rcases top_cases hl hfl with ⟨-, rfl, -⟩ | ⟨-, -, e⟩
    · rfl
    · rw [ht] at e; exact absurd e (ne_of_lt hlt)

end Lex.CostlyTwoGroupOrder
