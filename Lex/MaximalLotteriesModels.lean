import Lex.ChoiceConsistencyModels
import Lex.MaximalLotteries

set_option linter.unusedSectionVars false

namespace Lex
namespace MaxLotModels

open MaximalLotteries Contract Suffering ChoiceConsistency ChoiceConsistency.Models

namespace CE3

noncomputable def M : Fin 4 → Fin 4 → ℝ := ![![0, -1, 1, 1], ![1, 0, -1, 1], ![-1, 1, 0, 1], ![-1, -1, -1, 0]]

theorem margin_eq (a b : Fin 4) :
    margin (contract ChoiceConsistency.Models.CE3.S) voters a b = M a b := by
  fin_cases a <;> fin_cases b <;> rw [ChoiceConsistency.Models.CE3.margin_S] <;> simp only [Fin.sum_univ_three] <;>
    norm_num [ChoiceConsistency.Models.CE3.g, ChoiceConsistency.Models.CE3.s, M]

theorem margin_fun : (fun a b => margin (contract ChoiceConsistency.Models.CE3.S) voters a b) = M := by
  funext a b
  exact margin_eq a b

theorem skew : Skew M := by
  intro a b
  fin_cases a <;> fin_cases b <;> norm_num [M]

theorem left_univ :
    s1On (contract ChoiceConsistency.Models.CE3.S) (Set.univ : Set (Fin 4)) = Set.univ := by
  rw [ChoiceConsistency.Models.CE3.s1On_S, ChoiceConsistency.Models.CE3.J_eq]

noncomputable def u : Fin 4 → ℝ := ![1 / 3, 1 / 3, 1 / 3, 0]

theorem loser : CondorcetLoser M Finset.univ 3 := by
  refine ⟨Finset.mem_univ _, fun b _ hb => ?_⟩
  fin_cases b
  · norm_num [M]
  · norm_num [M]
  · norm_num [M]
  · exact absurd rfl hb

theorem u_maximal : Maximal M Finset.univ u := by
  refine ⟨⟨fun a => ?_, fun a ha => absurd (Finset.mem_univ a) ha, ?_⟩, fun b _ => ?_⟩
  · fin_cases a <;> norm_num [u]
  · norm_num [u, Fin.sum_univ_four]
  · fin_cases b <;> norm_num [adv, Fin.sum_univ_four, u, M]

theorem maximal_M_iff (p : Fin 4 → ℝ) : Maximal M Finset.univ p ↔ p = u := by
  constructor
  · intro hp
    have h3 : p 3 = 0 := zero_condorcet_loser skew loser (Finset.mem_univ 0) (by decide) hp
    have h0 := hp.2 0 (Finset.mem_univ _)
    have h1 := hp.2 1 (Finset.mem_univ _)
    have h2 := hp.2 2 (Finset.mem_univ _)
    have hs := hp.1.2.2
    simp only [adv, Fin.sum_univ_four] at h0 h1 h2 hs
    norm_num [M] at h0 h1 h2
    funext a
    fin_cases a <;> norm_num [u] <;> linarith
  · rintro rfl
    exact u_maximal

theorem maximal_iff (p : Fin 4 → ℝ) :
    Maximal (fun a b => margin (contract ChoiceConsistency.Models.CE3.S) voters a b) Finset.univ p ↔ p = u := by
  rw [margin_fun]
  exact maximal_M_iff p

theorem maximal_smith_iff (p : Fin 4 → ℝ) : Maximal M {0, 1, 2} p ↔ p = u := by
  constructor
  · intro hp
    have h3 : p 3 = 0 := hp.1.2.1 3 (by decide)
    have h0 := hp.2 0 (by decide)
    have h1 := hp.2 1 (by decide)
    have h2 := hp.2 2 (by decide)
    have hs := hp.1.2.2
    simp only [adv, Fin.sum_univ_four] at h0 h1 h2 hs
    norm_num [M] at h0 h1 h2
    funext a
    fin_cases a <;> norm_num [u] <;> linarith
  · rintro rfl
    refine maximal_restrict u_maximal (Finset.subset_univ _) fun a ha => ?_
    fin_cases a <;> simp_all [u]

theorem maximal_AB_iff (p : Fin 4 → ℝ) : Maximal M {0, 1} p ↔ p = delta 1 := by
  rw [Finset.pair_comm]
  exact maximal_pair_pos skew (by norm_num [M]) p

theorem not_regular (f : Finset (Fin 4) → Fin 4 → ℝ) (hf : ∀ A : Finset (Fin 4), A.Nonempty → Maximal M A (f A)) :
    ¬ Regular f :=
  maximal_not_regular skew f hf (x := 1) (y := 0) (z := 2) (by norm_num [M]) (by norm_num [M]) (by norm_num [M])
    (by decide) (by decide) (by decide)

end CE3

namespace X3

noncomputable def M : Fin 3 → Fin 3 → ℝ := ![![0, -1, 1], ![1, 0, 0], ![-1, 0, 0]]

theorem margin_eq (a b : Fin 3) :
    margin (contract ChoiceConsistency.Models.X3.S) voters a b = M a b := by
  fin_cases a <;> fin_cases b <;> rw [ChoiceConsistency.Models.X3.margin_S] <;> simp only [Fin.sum_univ_three] <;>
    norm_num [ChoiceConsistency.Models.X3.g, ChoiceConsistency.Models.X3.s, M]

theorem margin_fun : (fun a b => margin (contract ChoiceConsistency.Models.X3.S) voters a b) = M := by
  funext a b
  exact margin_eq a b

theorem skew : Skew M := by
  intro a b
  fin_cases a <;> fin_cases b <;> norm_num [M]

theorem after_veil_univ (p : Fin 3 → ℝ) : Maximal M {0, 2} p ↔ p = delta 0 :=
  maximal_pair_pos skew (by norm_num [M]) p

theorem after_veil_xw (p : Fin 3 → ℝ) : Maximal M {0, 1} p ↔ p = delta 1 := by
  rw [Finset.pair_comm]
  exact maximal_pair_pos skew (by norm_num [M]) p

theorem composite_not_alpha : Maximal M {0, 2} (delta (0 : Fin 3)) ∧ Lottery ({0, 1} : Finset (Fin 3)) (delta 0) ∧
    ¬ Maximal M {0, 1} (delta (0 : Fin 3)) := by
  refine ⟨(after_veil_univ _).2 rfl, lottery_delta (by decide), fun h => ?_⟩
  have := congrFun ((after_veil_xw _).1 h) 0
  norm_num [MaximalLotteries.delta] at this

theorem any_condorcet (f : Finset (Fin 3) → Fin 3 → ℝ) (hcw : ∀ A c, CondorcetWinner M A c → f A = delta c) :
    f {0, 2} = delta 0 ∧ f {0, 1} = delta 1 := by
  refine ⟨hcw _ _ ⟨by decide, fun b hb hb0 => ?_⟩, hcw _ _ ⟨by decide, fun b hb hb1 => ?_⟩⟩
  · fin_cases b <;> simp_all [M]
  · fin_cases b <;> simp_all [M]

theorem whole_menu_w :
    Maximal M Finset.univ (delta 1) ∧ (contract ChoiceConsistency.Models.X3.S).Superior (2 : Fin 3) (1 : Fin 3) := by
  refine ⟨⟨lottery_delta (Finset.mem_univ _), fun b _ => ?_⟩, ChoiceConsistency.Models.X3.sup21⟩
  rw [adv_delta]
  fin_cases b <;> norm_num [M]

end X3

end MaxLotModels
end Lex
