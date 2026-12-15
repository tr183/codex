import Lex.ExportRenewal
import Lex.BasicIncome

open Finset Filter

namespace Lex.ConstGapsIII

open Contract

variable {W : World} {C : Contract W}

section Renewal

open ExportRenewal TermsEmergencies

theorem renewal_not_superior_of_joint_worst (R : RenewalCost C) (hj : ∃ s, C.bad s R.exec ∧ C.bad s R.leg)
    {b₀ : W.Being} (hb₀ : b₀ ∈ R.S) (hc : 0 < R.cost b₀) (hmin : ∀ b ∈ R.S, R.xs b₀ ≤ R.xs b) :
    ¬ C.Superior R.concur R.solo := by
  have hsolo : ∀ s, ∀ b ∈ R.S, R.xs b₀ ≤ C.welfare R.solo s b := by
    intro s b hb
    have h1 := hmin b hb
    have hs := R.scale_pos b hb
    unfold Renewal.xs at h1 ⊢
    rw [R.welfare_solo s b hb]
    split_ifs
    · exact h1
    · nlinarith [mul_pos hs R.hH, mul_nonneg hs.le R.hG]
  refine not_superior_of_delta R.S (fun s b hb => (R.concur_out s b hb).symm) (chooser_min (R.xs b₀)) ?_
  unfold Contract.delta
  obtain ⟨s₀, h1, h2⟩ := hj
  have hnn : ∀ s, ∀ b ∈ R.S, 0 ≤ C.prob s * C.chance b *
      (min (C.welfare R.solo s b) (R.xs b₀) - min (C.welfare R.concur s b) (R.xs b₀)) := by
    intro s b hb
    rw [min_eq_right (hsolo s b hb)]
    exact mul_nonneg (mul_pos (C.prob_pos s) (C.chance_pos b)).le (sub_nonneg.2 (min_le_right _ _))
  refine Finset.sum_pos' (fun s _ => Finset.sum_nonneg fun b hb => hnn s b hb)
    ⟨s₀, C.mem_states s₀, Finset.sum_pos' (fun b hb => hnn s₀ b hb) ⟨b₀, hb₀, ?_⟩⟩
  have hw : C.welfare R.concur s₀ b₀ = R.xs b₀ - R.cost b₀ := by
    rw [R.welfare_concur _ _ hb₀, R.welfare_renewed _ _ hb₀, ite_eq_left h1, ite_eq_left h2]
    rfl
  beta_reduce
  rw [min_eq_right (hsolo s₀ b₀ hb₀), hw, min_eq_left (by linarith)]
  exact mul_pos (mul_pos (C.prob_pos s₀) (C.chance_pos b₀)) (by linarith)

end Renewal

section Derogation

variable {lD lR lS : C.Law} {o d : W.Being} {E : C.State → Prop} {G : Finset W.Being} {A : ℝ}
  {hon : C.State → ℝ}

open Classical in

def BelowIndep (C : Contract W) (o d : W.Being) (E : C.State → Prop) (A : ℝ) (hon : C.State → ℝ) : Prop :=
  ((∑ s ∈ C.states with C.bad s o ∧ E s, C.prob s) +
    ∑ s ∈ C.states with C.bad s o ∧ C.bad s d, C.prob s) * A < honestE C o E hon

theorem derogation_justified_of_menu (hD : Derogation C lD lR o d E G A hon) (hA : 0 ≤ A)
    (hgt : BelowIndep C o d E A hon) (hfe : lD ∈ C.feasible)
    (hmenu : ∀ l ∈ C.feasible, l = lR ∨ ∀ s b, C.welfare l s b ≤ C.welfare lD s b) : C.Justified lD := by
  refine ⟨hfe, fun l hl => ?_⟩
  rcases hmenu l hl with h | h
  · rw [h]; exact hD.not_rejected hA hgt
  · exact not_superior_of_le h

structure SelfVsIndep (C : Contract W) (lD lR lS : C.Law) (o d : W.Being) (E : C.State → Prop) : Prop where
  same : ∀ s b, ¬ (C.bad s o ∧ ¬ E s ∧ ¬ C.bad s d) → C.welfare lD s b = C.welfare lS s b
  none : ∀ s b, C.bad s o ∧ ¬ E s ∧ ¬ C.bad s d → C.welfare lD s b = C.welfare lR s b
  abuse_hurts : ∀ s b, C.bad s o ∧ ¬ E s ∧ ¬ C.bad s d → C.welfare lS s b ≤ C.welfare lR s b

theorem self_le_independent (h : SelfVsIndep C lD lR lS o d E) (s : C.State) (b : W.Being) :
    C.welfare lS s b ≤ C.welfare lD s b := by
  by_cases hs : C.bad s o ∧ ¬ E s ∧ ¬ C.bad s d
  · rw [h.none s b hs]; exact h.abuse_hurts s b hs
  · rw [h.same s b hs]

theorem independent_superior_self (h : SelfVsIndep C lD lR lS o d E)
    (hst : ∃ s b, C.bad s o ∧ ¬ E s ∧ ¬ C.bad s d ∧ C.welfare lS s b < C.welfare lR s b) :
    C.Superior lD lS := by
  obtain ⟨s, b, h1, h2, h3, h4⟩ := hst
  exact superior_of_paretoBetter ⟨fun s b => self_le_independent h s b, s, b, by
    rw [h.none s b ⟨h1, h2, h3⟩]; exact h4⟩

theorem independent_justified_three (hD : Derogation C lD lR o d E G A hon) (hA : 0 ≤ A)
    (hgt : BelowIndep C o d E A hon) (hS : SelfVsIndep C lD lR lS o d E) (hfe : lD ∈ C.feasible)
    (hmenu : ∀ l ∈ C.feasible, l = lR ∨ l = lS ∨ ∀ s b, C.welfare l s b ≤ C.welfare lD s b) :
    C.Justified lD :=
  derogation_justified_of_menu hD hA hgt hfe fun l hl => by
    rcases hmenu l hl with h | h | h
    · exact Or.inl h
    · exact Or.inr fun s b => by rw [h]; exact self_le_independent hS s b
    · exact Or.inr h

end Derogation

section Credit

open BasicIncome Worlds.Gen3

open Classical in

noncomputable def welH (X Y w q : ℝ) (l : ℝ × ℝ) (b : B3) : ℝ :=
  if b = 0 then Y + X - 2 * l.1 - (if 0 ≤ w - q + l.2 then l.2 else 0)
  else if b = 1 then l.1 + (if 0 ≤ w - q + l.2 then w - q + l.2 else 0)
  else l.1

noncomputable abbrev autoH (X Y w q : ℝ) : Contract world := K3 (ℝ × ℝ) Set.univ (welH X Y w q)

theorem autoH_badMinority (X Y w q : ℝ) : BadMinority (autoH X Y w q) := K3_badMinority

theorem welH_work {X Y w q f c : ℝ} (h : 0 ≤ w - q + c) :
    welH X Y w q (f, c) 0 = Y + X - 2 * f - c ∧ welH X Y w q (f, c) 1 = f + (w - q + c) ∧
      welH X Y w q (f, c) 2 = f := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [welH, h]

theorem floor_superior_credit {X Y w q f c : ℝ} (hqw : q < w) (hc : 0 < c) :
    (autoH X Y w q).Superior (f + c / 2, 0) (f, c) := by
  obtain ⟨a0, a1, a2⟩ := welH_work (X := X) (Y := Y) (f := f) (show 0 ≤ w - q + c by linarith)
  obtain ⟨b0, b1, b2⟩ := welH_work (X := X) (Y := Y) (f := f + c / 2) (show 0 ≤ w - q + 0 by linarith)
  refine K3_superior (fun φ hφ => ?_) (chooser_min (f + c / 2)) ?_
  · simp only [Fin.sum_univ_three, a0, a1, a2, b0, b1, b2]
    have := chooser_incr hφ (a := f) (b := f + c / 2) (c := f + c / 2 + (w - q + 0))
      (d := f + (w - q + c)) (by linarith) (by linarith) (by ring)
    have e : Y + X - 2 * (f + c / 2) - 0 = Y + X - 2 * f - c := by ring
    rw [e]
    linarith
  · simp only [Fin.sum_univ_three, a0, a1, a2, b0, b1, b2]
    have e : Y + X - 2 * (f + c / 2) - 0 = Y + X - 2 * f - c := by ring
    rw [e, min_eq_right (show f + c / 2 ≤ f + (w - q + c) by linarith),
      min_eq_right (show f + c / 2 ≤ f + c / 2 + (w - q + 0) by linarith), min_eq_left (show f ≤ f + c / 2 by linarith),
      min_self]
    linarith

theorem credit_not_justified_high {X Y w q f c : ℝ} (hqw : q < w) (hc : 0 < c) :
    ¬ (autoH X Y w q).Justified (f, c) :=
  fun hj => hj.2 _ (Set.mem_univ _) (floor_superior_credit hqw hc)

theorem credit_superior_none {X Y w q f c : ℝ} (hqw : q < w) (hc : 0 < c)
    (hrich : f + (w - q + c) ≤ Y + X - 2 * f - c) :
    (autoH X Y w q).Superior (f, c) (f, 0) := by
  obtain ⟨a0, a1, a2⟩ := welH_work (X := X) (Y := Y) (f := f) (show 0 ≤ w - q + c by linarith)
  obtain ⟨b0, b1, b2⟩ := welH_work (X := X) (Y := Y) (f := f) (show 0 ≤ w - q + 0 by linarith)
  refine K3_superior (fun φ hφ => ?_) (chooser_min (f + (w - q + c))) ?_
  · simp only [Fin.sum_univ_three, a0, a1, a2, b0, b1, b2]
    have := chooser_incr hφ (a := f + (w - q + 0)) (b := f + (w - q + c)) (c := Y + X - 2 * f - c)
      (d := Y + X - 2 * f - 0) (by linarith) (by linarith) (by ring)
    linarith
  · simp only [Fin.sum_univ_three, a0, a1, a2, b0, b1, b2]
    rw [min_eq_right hrich, min_eq_right (show f + (w - q + c) ≤ Y + X - 2 * f - 0 by linarith), min_self,
      min_eq_left (show f + (w - q + 0) ≤ f + (w - q + c) by linarith)]
    linarith

theorem high_earner_example :
    (autoH 0 30 2 1).Superior (1, 2) (1, 0) ∧ (autoH 0 30 2 1).Superior (1 + 2 / 2, 0) (1, 2) ∧
      ¬ (autoH 0 30 2 1).Justified (1, 2) ∧ BadMinority (autoH 0 30 2 1) :=
  ⟨credit_superior_none (by norm_num) (by norm_num) (by norm_num), floor_superior_credit (by norm_num) (by norm_num),
    credit_not_justified_high (by norm_num) (by norm_num), autoH_badMinority _ _ _ _⟩

end Credit

end Lex.ConstGapsIII
