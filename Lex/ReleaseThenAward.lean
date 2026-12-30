import Lex.Sanctions
import Lex.Courts
import Lex.ExchangeMoves

namespace Lex.ReleaseThenAward

open Contract Courts Sanctions

variable {W : World} {C : Contract W} {L : Ledger C} {lI lR lA : C.Law}

theorem release_prefers (E : ErrorSanction L lR lI) : C.Prefers lR lI :=
  Filter.Eventually.of_forall fun T _ hφ => value_le_of_le (fun s b => by
    have := L.welfare_sub E.same_conduct s b
    linarith [E.burden_le s b, E.same_receipt s b]) hφ T

theorem superior (E : ErrorSanction L lR lI) (R : Transfer C lR lA) (hp : R.Progressive) (h : R.levy ≤ R.relief)
    (hs : (∃ s b, E.wrong s b ∧ E.served s b < E.D b) ∨ 0 < R.relief) : C.Superior lA lI := by
  rcases hs with ⟨s, b, hw, hlt⟩ | hr
  · exact superior_of_prefers_of_superior ((R.prefers_iff hp).2 h) (E.superior ⟨s, b, hw, Or.inr hlt⟩)
  · exact superior_of_superior_of_prefers (R.superior hp h hr) (release_prefers E)

theorem not_justified (E : ErrorSanction L lR lI) (R : Transfer C lR lA) (hp : R.Progressive) (h : R.levy ≤ R.relief)
    (hs : (∃ s b, E.wrong s b ∧ E.served s b < E.D b) ∨ 0 < R.relief) (hA : lA ∈ C.feasible) : ¬ C.Justified lI :=
  fun hj => hj.2 lA hA (superior E R hp h hs)

theorem payer_worse (R : Transfer C lR lA) {s : C.State} {j : W.Being} (hj : j ∈ R.payers) (ht : 0 < R.tax s j) :
    C.welfare lA s j < C.welfare lR s j := by
  rw [R.payer_l' s j hj]; linarith

open FiniteLots in

theorem numbers : Sup Finset.univ ![1, 1] ![(-2 : ℝ), 0] ![-3, 0] ∧ Sup Finset.univ ![1, 1] ![(-1 : ℝ), -1] ![-2, 0] ∧
    Sup Finset.univ ![1, 1] ![(-1 : ℝ), -1] ![-3, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [ExchangeMoves.band_sup_iff one_pos one_pos (by norm_num) (by norm_num)] <;> norm_num

end Lex.ReleaseThenAward
