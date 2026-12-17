import Lex.CascadePlain
import Lex.CascadeRemedies
import Lex.MarketGaps

namespace Lex.CascadeRemedies

open Contract MinCascade CascadePlain Finset

section Merger

open Worlds MarketGaps MarketGaps.Models

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

theorem merger_J : {l | (cM (kd := kd) (hna := hna)).Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [merger_kept.1, merger_kept.2.1]

theorem merger_vp (l : Bool) : VeiledProtects (cM (kd := kd) (hna := hna)) l := by
  refine veiledProtects_of_suffering_zero fun s b => ?_
  show max (-(wMg l s b)) 0 = 0
  refine max_eq_right ?_
  unfold wMg
  split_ifs <;> norm_num

theorem merger_lift (I : Institutions (cM (kd := kd) (hna := hna))) : I.lift false 1 () = true := by
  have h := I.isLift.frees false 1 ()
  cases e : I.lift false 1 ()
  · rw [e] at h; exact absurd h (fun h' => h'.elim (by simp) (by simp))
  · rfl

theorem merger_util : ∀ᶠ T in Filter.atTop,
    (cM (kd := kd) (hna := hna)).value T id false ≤ (cM (kd := kd) (hna := hna)).value T id true := by
  refine Filter.Eventually.of_forall fun T => ?_
  rw [mk3_value, mk3_value]
  simp [wMg]
  norm_num

theorem merger_block_curtails : ¬ (cM (kd := kd) (hna := hna)).free false 1 () :=
  fun h => h.elim (by simp) (by simp)

theorem merger_cascade (I : Institutions (cM (kd := kd) (hna := hna))) (t : ℝ) :
    (cM (kd := kd) (hna := hna)).Cascade I t = {true} :=
  (SettledFamilies.freedom_settles (I := I) (t := t) merger_J merger_block_curtails (merger_lift I)
    (Set.mem_univ _) merger_util (weighedFreedomStrict_of_free fun _ _ => Or.inl rfl)).2
    fun h => h.2 (merger_vp true)

theorem merger_floor (l : Bool) (t : ℝ) : Floor (cM (kd := kd) (hna := hna)) t l ↔ t ≤ 0 :=
  floor_iff_of_min (C := cM (kd := kd) (hna := hna)) (l := l)
    (fun s b => by show (0:ℝ) ≤ wMg l s b; unfold wMg; split_ifs <;> norm_num) ((0 : Fin 3), ()) (2 : Fin 3)
    (by show wMg l ((0 : Fin 3), ()) 2 = 0; cases l <;> simp [wMg]) t

theorem merger_undom (I : Institutions (cM (kd := kd) (hna := hna))) (t : ℝ) :
    undom (TieBreaks.tests (cM (kd := kd) (hna := hna)) I t) {false, true} = {true} := by
  have jf : (cM (kd := kd) (hna := hna)).Justified false := merger_kept.2.1
  have jt : (cM (kd := kd) (hna := hna)).Justified true := merger_kept.1
  have hK : ¬ WeighedFreedomStrict (cM (kd := kd) (hna := hna)) I.competent I.lift false :=
    ChoicesSettled.weighing_fails merger_block_curtails (merger_lift I) (Set.mem_univ _) merger_util
  have hF : WeighedFreedomStrict (cM (kd := kd) (hna := hna)) I.competent I.lift true :=
    weighedFreedomStrict_of_free fun _ _ => Or.inl rfl
  refine undom_pair_single (Q := WeighedFreedomStrict (cM (kd := kd) (hna := hna)) I.competent I.lift)
    (by simp [TieBreaks.tests]) (fun P hP hne => ?_) hK hF
  simp only [TieBreaks.tests, List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (merger_vp _) (merger_vp _)
  · exact absurd rfl hne
  · exact iff_of_true (justified_checkedWorth jf) (justified_checkedWorth jt)
  · exact iff_of_true (equalRights_of_holds (fun _ _ => trivial) _) (equalRights_of_holds (fun _ _ => trivial) _)
  · rw [merger_floor, merger_floor]

end Merger

section Supervision

open Worlds MarketGaps MarketGaps.Models

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

theorem supervision_cascade (I : Institutions (MarketGaps.Models.cS (kd := kd) (hna := hna))) (t : ℝ) :
    (MarketGaps.Models.cS (kd := kd) (hna := hna)).Cascade I t = {true} := by
  have h1 : cascadeSuffering (MarketGaps.Models.cS (kd := kd) (hna := hna)) = {true} :=
    supervision_freedom_step.2.2.2.2.2.2.1
  show stepFloor _ I t _ = _
  unfold stepFloor stepRights stepChecks stepFreedom
  rw [show stepSuffering (MarketGaps.Models.cS (kd := kd) (hna := hna))
      {l | (MarketGaps.Models.cS (kd := kd) (hna := hna)).Justified l} = {true} from h1,
    filterOr_singleton, filterOr_singleton, filterOr_singleton, filterOr_singleton]

end Supervision

end Lex.CascadeRemedies
