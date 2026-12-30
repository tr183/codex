import Lex.FiniteLots
import Lex.CoreAPG

namespace Lex.SureTable

open Finset Filter Contract FiniteLots
open Lex.Checks.TwoOffices (world)

variable {Law : Type} {tab : Law → Fin 5 → ℝ}

noncomputable abbrev con (tab : Law → Fin 5 → ℝ) : Contract world := SmallTable.mk fun l _ b => tab l b

theorem apg_eq (cap : world.Being → Prop) (l : Law) :
    (con tab).apgProfile cap ((con tab).welfare l) = fun _ b => tab l b := by
  funext s b
  unfold apgProfile
  split_ifs
  · rw [conductPart_eq, div_eq_iff (classWeight_pos s).ne']
    unfold classSum classWeight
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  · rfl

theorem onLots (cap : world.Being → Prop) (l l' : Law) :
    OnLots (con tab) ((con tab).apgProfile cap ((con tab).welfare l)) ((con tab).apgProfile cap ((con tab).welfare l'))
      univ (fun _ => 1) (tab l) (tab l') := by
  refine ⟨fun _ => 3, fun _ _ => 0, Eventually.of_forall fun T => ⟨by norm_num, fun φ => ?_⟩⟩
  rw [apg_eq, apg_eq]
  constructor <;> · rw [SmallTable.valueP_eq]; simp

theorem superiorAPG_iff_rows (cap : world.Being → Prop) (l l' : Law) :
    (con tab).SuperiorAPG cap l l' ↔ Sup univ (fun _ => 1) (tab l) (tab l') := by
  rw [superiorAPG_iff, superiorP_iff (onLots cap l l')]

end Lex.SureTable
