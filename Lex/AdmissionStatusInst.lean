import Lex.AdmissionStatus
import Lex.LambdaRatios
import Lex.EvidenceBreakpoint

open Set

namespace AdmissionStatusInst

open Lex Admission AdmissionStatus

theorem filterOr_eq_step {W : World} (C : Contract W) (S : Set C.Law) (P : C.Law → Prop) :
    Contract.filterOr C S P = AdmissionStatus.step S P := rfl

theorem order_cons {L : Type*} (S : Set L) (P : L → Prop) (Ps : List (L → Prop)) :
    order S (P :: Ps) = order (step S P) Ps := rfl

section Lambda

open LambdaRatios

variable {g L S : ℝ}

theorem holds_eq_admitted (P : ℝ → Prop) : Holds (Icc (103 / 100) 4) P ↔ ∀ lam, Admitted lam → P lam := Iff.rfl

theorem fails_eq_admitted (P : ℝ → Prop) : Fails (Icc (103 / 100) 4) P ↔ ∀ lam, Admitted lam → ¬ P lam := Iff.rfl

theorem switches_eq_admitted (P : ℝ → Prop) :
    Switches (Icc (103 / 100) 4) P ↔ (∃ lam, Admitted lam ∧ P lam) ∧ ∃ lam, Admitted lam ∧ ¬ P lam := by
  unfold Switches
  simp only [mem_Icc, Admitted]

theorem lambda_holds (hL : 0 < L) : Holds (Icc (103 / 100) 4) (fun lam => Passes lam g L) ↔ 4 < g / L :=
  holds_Icc_iff (fun _ => passes_iff_lt_ratio hL) (by norm_num)

theorem lambda_fails (hL : 0 < L) : Fails (Icc (103 / 100) 4) (fun lam => Passes lam g L) ↔ g / L ≤ 103 / 100 :=
  fails_Icc_iff (fun _ => passes_iff_lt_ratio hL) (by norm_num)

theorem lambda_switches (hL : 0 < L) :
    Switches (Icc (103 / 100) 4) (fun lam => Passes lam g L) ↔ 103 / 100 < g / L ∧ g / L ≤ 4 :=
  switches_Icc_iff (fun _ => passes_iff_lt_ratio hL) (by norm_num)

theorem holds_iff_again (hL : 0 < L) : (∀ lam, Admitted lam → Passes lam g L) ↔ 4 < g / L :=
  (holds_eq_admitted _).symm.trans (lambda_holds hL)

theorem fails_iff_again (hL : 0 < L) : (∀ lam, Admitted lam → ¬ Passes lam g L) ↔ g / L ≤ 103 / 100 :=
  (fails_eq_admitted _).symm.trans (lambda_fails hL)

theorem depends_iff_again (hL : 0 < L) :
    ((∃ lam, Admitted lam ∧ Passes lam g L) ∧ (∃ lam, Admitted lam ∧ ¬ Passes lam g L)) ↔
      103 / 100 < g / L ∧ g / L ≤ 4 :=
  (switches_eq_admitted _).symm.trans (lambda_switches hL)

theorem lambda_total_status (hL : 0 < L) :
    (Holds (Icc (103 / 100) 4) (fun lam => Passes lam (S + L) L) ↔ 4 < 1 + S / L) ∧
      (Fails (Icc (103 / 100) 4) (fun lam => Passes lam (S + L) L) ↔ 1 + S / L ≤ 103 / 100) ∧
      (Switches (Icc (103 / 100) 4) (fun lam => Passes lam (S + L) L) ↔ 103 / 100 < 1 + S / L ∧ 1 + S / L ≤ 4) :=
  ⟨holds_Icc_iff (fun _ => passes_total_iff hL) (by norm_num),
    fails_Icc_iff (fun _ => passes_total_iff hL) (by norm_num),
    switches_Icc_iff (fun _ => passes_total_iff hL) (by norm_num)⟩

end Lambda

section Torture

open AdmissionPremises EvidenceBreakpoint

noncomputable def tortureVal : Bool → ℝ → (ℝ → ℝ) → ℝ := pairVal true ban permit

theorem torture_permit_rejected_iff {A : Set ℝ} (hne : A.Nonempty) :
    RobustRejected A ({true, false} : Set Bool) tortureVal false ↔ A ⊆ Iic 2 := by
  unfold RobustRejected Rejected tortureVal
  constructor
  · rintro ⟨l', hl', hb⟩
    rcases hl' with rfl | rfl
    · rw [pairVal_y ban permit (by decide : true ≠ false), pairVal_x] at hb
      exact (ban_beats_iff hne).1 hb
    · exact absurd hb beats_self_false
  · intro hA
    refine ⟨true, mem_insert true _, ?_⟩
    rw [pairVal_y ban permit (by decide : true ≠ false), pairVal_x]
    exact (ban_beats_iff hne).2 hA

theorem torture_permit_rejected_reference :
    RobustRejected (Band (1 / 2) 1 1) ({true, false} : Set Bool) tortureVal false := by
  unfold RobustRejected Rejected tortureVal
  refine ⟨true, mem_insert true _, ?_⟩
  rw [pairVal_y ban permit (by decide : true ≠ false), pairVal_x]
  exact torture_reference

theorem torture_ban_not_rejected :
    ¬ RobustRejected (Band (1 / 2) 1 1) ({true, false} : Set Bool) tortureVal true := by
  unfold RobustRejected Rejected tortureVal
  rintro ⟨l', hl', hb⟩
  rcases hl' with rfl | rfl
  · exact beats_self_false hb
  · rw [pairVal_y ban permit (by decide : true ≠ false), pairVal_x] at hb
    exact beats_asymm torture_reference hb

end Torture

end AdmissionStatusInst
