/-
Lex.ConstGapsIII: further results for open points of Chapter 1 (the constitution): renewal of emergency powers at a
cost (Article 102(4)), derogation with an independent declarer (Articles 102(8), 22), and the in-work credit with a taxed
high earner (Article 130(7)). Every result holds in the general axiom system, for every increasing concave chooser, or
is a model.

1. Renewal by the legislature at a cost not in proportion to the stake (Article 102(4)). Where the executive and the
   legislature can be bad together, requiring concurrence is not every chooser's rule as soon as a governed being with
   the lowest outcome of a pretext bears a positive cost, whatever the others bear
   (`renewal_not_superior_of_joint_worst`). Lex.ExportRenewal needed every governed being to bear a positive cost.
2. Derogation with an independent declarer over the eligible laws (Articles 102(8), 22). Where the honest use exceeds
   the abuse over the states in which the user is bad in a real emergency or bad together with the declarer, the
   derogation is justified on every menu whose other laws are the rule or laws no better for any being in any state
   (`derogation_justified_of_menu`). A self-declared derogation that abuses where the independent declarer would not
   is such a law (`self_le_independent`); where the abuse hurts some being, the independent derogation is superior to
   it (`independent_superior_self`), and the menu of the rule and both derogations admits the independent one
   (`independent_justified_three`).
3. The in-work credit above the automation threshold with a taxed high earner (Article 130(7)). Three beings: a high
   earner who pays for every law, a low-skilled worker whose work pays (`q < w`), and a being who cannot work. A law
   sets the floor `f` paid to all and the in-work credit `c`. A credit paid from the high earner's tax beats leaving the
   money with the high earner where the high earner stays at least as well off as the worker (`credit_superior_none`),
   but the same tax paid as a floor beats the credit, for every chooser (`floor_superior_credit`): no positive in-work
   credit is justified (`credit_not_justified_high`). G3 holds (`autoH_badMinority`).
-/
import Lex.ExportRenewal
import Lex.BasicIncome

open Finset Filter

namespace Lex.ConstGapsIII

open Contract

variable {W : World} {C : Contract W}

/-! ## 1. Renewal at a cost not in proportion to the stake (Article 102(4)) -/

section Renewal

open ExportRenewal TermsEmergencies

/-- **Bad together, a positive cost to a worst-off being is enough to defeat concurrence as every chooser's rule**
(Article 102(4)). Where the executive and the legislature can be bad together, and some governed being `b₀` with the
lowest outcome of a pretext under the executive's own renewal (`xs`) bears a positive cost of concurrence, requiring
concurrence is not superior to the executive's own renewal, whatever the costs to the others and whatever `G` and
`H`: the chooser `min (·, xs b₀)` loses the cost in the state where both are bad and gains nowhere. -/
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

/-! ## 2. Derogation with an independent declarer over the eligible laws (Articles 102(8), 22) -/

section Derogation

variable {lD lR lS : C.Law} {o d : W.Being} {E : C.State → Prop} {G : Finset W.Being} {A : ℝ}
  {hon : C.State → ℝ}

open Classical in
/-- **The bound for an independent declarer.** The weight of the states in which the user is bad in a real emergency
plus the weight of those in which the user and the declarer are both bad, times the abuse, is below the honest use. -/
def BelowIndep (C : Contract W) (o d : W.Being) (E : C.State → Prop) (A : ℝ) (hon : C.State → ℝ) : Prop :=
  ((∑ s ∈ C.states with C.bad s o ∧ E s, C.prob s) +
    ∑ s ∈ C.states with C.bad s o ∧ C.bad s d, C.prob s) * A < honestE C o E hon

/-- **A derogation with an independent declarer is justified over the eligible laws** (Articles 102(8), 22; every
chooser). Under the derogation premise, with the abuse not negative and the honest use above the bound for an
independent declarer, the derogation is justified on every menu whose other laws are the rule or are no better than
the derogation for any being in any state. -/
theorem derogation_justified_of_menu (hD : Derogation C lD lR o d E G A hon) (hA : 0 ≤ A)
    (hgt : BelowIndep C o d E A hon) (hfe : lD ∈ C.feasible)
    (hmenu : ∀ l ∈ C.feasible, l = lR ∨ ∀ s b, C.welfare l s b ≤ C.welfare lD s b) : C.Justified lD := by
  refine ⟨hfe, fun l hl => ?_⟩
  rcases hmenu l hl with h | h
  · rw [h]; exact hD.not_rejected hA hgt
  · exact not_superior_of_le h

/-- **A self-declared derogation, against an independent declarer.** `lS` is the same derogation with the user
declaring its own emergency: it differs from `lD` (independent declarer) only in the states in which the user is bad,
the emergency is not real and the declarer is good, where `lD` is the rule (no declaration) and `lS` is the abuse. -/
structure SelfVsIndep (C : Contract W) (lD lR lS : C.Law) (o d : W.Being) (E : C.State → Prop) : Prop where
  same : ∀ s b, ¬ (C.bad s o ∧ ¬ E s ∧ ¬ C.bad s d) → C.welfare lD s b = C.welfare lS s b
  none : ∀ s b, C.bad s o ∧ ¬ E s ∧ ¬ C.bad s d → C.welfare lD s b = C.welfare lR s b
  abuse_hurts : ∀ s b, C.bad s o ∧ ¬ E s ∧ ¬ C.bad s d → C.welfare lS s b ≤ C.welfare lR s b

/-- **The self-declared derogation is no better than the independent one for any being in any state.** -/
theorem self_le_independent (h : SelfVsIndep C lD lR lS o d E) (s : C.State) (b : W.Being) :
    C.welfare lS s b ≤ C.welfare lD s b := by
  by_cases hs : C.bad s o ∧ ¬ E s ∧ ¬ C.bad s d
  · rw [h.none s b hs]; exact h.abuse_hurts s b hs
  · rw [h.same s b hs]

/-- **Where the abuse hurts some being, the independent derogation is superior to the self-declared one** (every
chooser). -/
theorem independent_superior_self (h : SelfVsIndep C lD lR lS o d E)
    (hst : ∃ s b, C.bad s o ∧ ¬ E s ∧ ¬ C.bad s d ∧ C.welfare lS s b < C.welfare lR s b) :
    C.Superior lD lS := by
  obtain ⟨s, b, h1, h2, h3, h4⟩ := hst
  exact superior_of_paretoBetter ⟨fun s b => self_le_independent h s b, s, b, by
    rw [h.none s b ⟨h1, h2, h3⟩]; exact h4⟩

/-- **The rule and both derogations: the independent one is admitted** (Articles 102(8), 22; every chooser). On a menu
of the rule, the self-declared derogation, the derogation with an independent declarer, and laws no better than the
latter for any being in any state, the derogation with an independent declarer is justified when its honest use is
above the bound for an independent declarer. -/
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

/-! ## 3. The in-work credit with a taxed high earner (Article 130(7)) -/

section Credit

open BasicIncome Worlds.Gen3

open Classical in
/-- **Welfare in the high-earner model.** A law `(f, c)` pays the floor `f` to all three beings and the in-work credit
`c` to the low-skilled worker if it works; the high earner (being 0, income `Y`) pays for both, over the rents `X`:
its tax is `3 f + c − X` when the worker works. The worker (being 1, wage `w`, cost of work `q`) works when
`w − q + c ≥ 0`. Being 2 cannot work. -/
noncomputable def welH (X Y w q : ℝ) (l : ℝ × ℝ) (b : B3) : ℝ :=
  if b = 0 then Y + X - 2 * l.1 - (if 0 ≤ w - q + l.2 then l.2 else 0)
  else if b = 1 then l.1 + (if 0 ≤ w - q + l.2 then w - q + l.2 else 0)
  else l.1

/-- **The contract of the high-earner model.** Every law is feasible; welfare does not depend on the state. -/
noncomputable abbrev autoH (X Y w q : ℝ) : Contract world := K3 (ℝ × ℝ) Set.univ (welH X Y w q)

/-- **G3 holds in the high-earner model.** -/
theorem autoH_badMinority (X Y w q : ℝ) : BadMinority (autoH X Y w q) := K3_badMinority

theorem welH_work {X Y w q f c : ℝ} (h : 0 ≤ w - q + c) :
    welH X Y w q (f, c) 0 = Y + X - 2 * f - c ∧ welH X Y w q (f, c) 1 = f + (w - q + c) ∧
      welH X Y w q (f, c) 2 = f := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [welH, h]

/-- **The same tax paid as a floor beats an in-work credit** (Article 130(7), every chooser). Above the threshold
(`q < w`, so the worker works under every credit `c ≥ 0`), the law paying the floor `f + c/2` and no credit costs the
high earner exactly what the floor `f` and the credit `c > 0` cost it; it moves `c/2` from the worker to the being
that cannot work, who is the worse off. -/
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

/-- **No positive in-work credit is justified above the threshold, even paid from a high earner's tax** (Article
130(7), every chooser; G3). -/
theorem credit_not_justified_high {X Y w q f c : ℝ} (hqw : q < w) (hc : 0 < c) :
    ¬ (autoH X Y w q).Justified (f, c) :=
  fun hj => hj.2 _ (Set.mem_univ _) (floor_superior_credit hqw hc)

/-- **A credit from the high earner's tax beats leaving the money with the high earner** (every chooser), where the
high earner stays at least as well off as the worker: a transfer from the richer to the poorer. So the credit
improves on doing nothing, and is still beaten by the floor (`floor_superior_credit`). -/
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

/-- **The model is not empty** (Article 130(7)): with rents `0`, a high earner's income `30`, wage `2`, cost of work
`1`, floor `1` and credit `2`, the credit beats leaving the money with the high earner and is beaten by the floor `2`. -/
theorem high_earner_example :
    (autoH 0 30 2 1).Superior (1, 2) (1, 0) ∧ (autoH 0 30 2 1).Superior (1 + 2 / 2, 0) (1, 2) ∧
      ¬ (autoH 0 30 2 1).Justified (1, 2) ∧ BadMinority (autoH 0 30 2 1) :=
  ⟨credit_superior_none (by norm_num) (by norm_num) (by norm_num), floor_superior_credit (by norm_num) (by norm_num),
    credit_not_justified_high (by norm_num) (by norm_num), autoH_badMinority _ _ _ _⟩

end Credit

end Lex.ConstGapsIII
