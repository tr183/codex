import Lex.CascadePlain
import Lex.EqualityII

namespace Lex.CascadeEqualityModel

open Contract MinCascade CascadePlain EqualityII EqualityII.Models

theorem cS_plain : Plain cS := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cS_J : {l | cS.Justified l} = ({LS.surplus, LS.equal} : Set LS) := by
  ext l; cases l <;> simp [split_results.1, split_results.2.1]

theorem cS_suffering_zero (l : LS) (s : Fin 3) (b : Fin 3) : cS.suffering l s b = 0 := by
  show max (-(wS l s b)) 0 = 0
  cases l <;> simp only [wS] <;> split_ifs <;> norm_num

theorem cS_vp (l : LS) : VeiledProtects cS l := veiledProtects_of_suffering_zero (cS_suffering_zero l)

theorem cS_floor_surplus (t : ℝ) : Floor cS t LS.surplus ↔ t ≤ 0 :=
  floor_iff_of_min (C := cS) (l := LS.surplus)
    (fun s b => by show (0:ℝ) ≤ wS LS.surplus s b; simp only [wS]; split_ifs <;> norm_num) (0 : Fin 3) (1 : Fin 3)
    (by show wS LS.surplus 0 1 = 0; simp [wS]) t

theorem cS_floor_equal (t : ℝ) : Floor cS t LS.equal ↔ t ≤ 1 :=
  floor_iff_of_min (C := cS) (l := LS.equal)
    (fun s b => by show (1:ℝ) ≤ wS LS.equal s b; simp only [wS]; split_ifs <;> norm_num) (0 : Fin 3) (1 : Fin 3)
    (by show wS LS.equal 0 1 = 1; simp [wS]) t

theorem cS_cascade (I : Institutions cS) :
    (∀ t, t ≤ 0 → cS.Cascade I t = {LS.surplus, LS.equal}) ∧
    (∀ t, 1 < t → cS.Cascade I t = {LS.surplus, LS.equal}) ∧
    (∀ t, 0 < t → t ≤ 1 → cS.Cascade I t = {LS.equal}) :=
  cS_plain.cascade_pair_band I cS_J (iff_of_true (cS_vp _) (cS_vp _)) cS_floor_surplus cS_floor_equal
    (by norm_num)

end Lex.CascadeEqualityModel
