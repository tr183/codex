import Lex.BareStops
import Lex.BareLevels

namespace Lex.BareStops

open Finset Contract Filter Classical BareAnyTwo APCommonFactor HybridRisk

variable {W : World} {C : Contract W} {l l' : C.Law} {K : Type*} {cap : W.Being → Prop} {κ : W.Being → C.State → K}

theorem flat_amounts {u v H c : C.State → W.Being → ℝ} (h : ∀ s b, v s b + H s b ≤ u s b + c s b) (s : C.State) (b : W.Being) :
    flatF C cap κ v s b + flatF C cap κ H s b ≤ flatF C cap κ u s b + flatF C cap κ c s b := by
  unfold flatF
  by_cases hb : cap b
  · simp only [hb, ite_true]
    unfold cmean
    rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (Finset.sum_nonneg fun x _ => (C.prob_pos x).le)
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h x b) (C.prob_pos x).le
  · simp only [hb, ite_false]
    exact h s b

theorem flat_total (T : ℕ) (x : C.State → W.Being → ℝ) :
    ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * flatF C cap κ x s b =
      ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * x s b := by
  have e : ∀ z : C.State → W.Being → ℝ, valueP C T id z = ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * z s b :=
    fun z => by
      unfold valueP
      exact Finset.sum_congr rfl fun s _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by simp only [id_eq]; ring
  rw [← e, ← e, ← valueF_eq_flat, valueF_id]

theorem superiorF_of_amounts {H c : C.State → W.Being → ℝ}
    (hall : ∀ s b, C.welfare l s b + H s b ≤ C.welfare l' s b + c s b)
    (hb : Borne (C := C) (flatF C cap κ (C.welfare l')) (flatF C cap κ (C.welfare l)))
    (hlt : ∀ᶠ T in atTop, ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * c s b <
      ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * H s b) : SuperiorFL C cap κ l' l := by
  refine (BareLevels.superiorF_iff_flat _ _).2 (superiorP_of_amounts (H := flatF C cap κ H) (c := flatF C cap κ c)
    (flat_amounts hall) hb (hlt.mono fun T hT => ?_))
  rw [flat_total, flat_total]
  exact hT

variable {E : C.State → Prop} {V Q : Finset W.Being} {h : W.Being → ℝ} {m : C.State → W.Being → ℝ}

theorem averaged_superior (h1 : ∀ s, E s → ∀ b ∈ V, C.welfare l s b + h b ≤ C.welfare l' s b)
    (h2 : ∀ s, ∀ b, b ∉ Q → C.welfare l s b ≤ C.welfare l' s b)
    (h3 : ∀ s, ∀ b ∈ Q, 0 ≤ m s b ∧ C.welfare l s b ≤ C.welfare l' s b + m s b)
    (hb : Borne (C := C) (flatF C cap κ (C.welfare l')) (flatF C cap κ (C.welfare l)))
    (hlt : cost C Q m < Checks.mass C E * BareChecks.harmAt C h V) : SuperiorFL C cap κ l' l := by
  have hm : ∀ s b, 0 ≤ (if b ∈ Q then m s b else 0) := fun s b => by
    split_ifs with hb
    exacts [(h3 s b hb).1, le_rfl]
  refine superiorF_of_amounts (H := fun s b => if E s ∧ b ∈ V then h b else 0) (c := fun s b => if b ∈ Q then m s b else 0)
    (fun s b => ?_) hb ?_
  · by_cases hE : E s ∧ b ∈ V
    · rw [ite_eq_left hE]
      linarith [h1 s hE.1 b hE.2, hm s b]
    · rw [ite_eq_right hE, add_zero]
      by_cases hQ : b ∈ Q
      · rw [ite_eq_left hQ]
        exact (h3 s b hQ).2
      · rw [ite_eq_right hQ, add_zero]
        exact h2 s b hQ
  · filter_upwards [(Filter.eventually_all_finset (V ∪ Q)).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hT
    have hsub : V ∪ Q ⊆ W.upto T := fun c hc => W.mem_upto.2 (hT c hc)
    have hsV : V ⊆ W.upto T := subset_union_left.trans hsub
    have hsQ : Q ⊆ W.upto T := subset_union_right.trans hsub
    have eQ : ∀ s, ∑ b ∈ W.upto T, C.chance b * (if b ∈ Q then m s b else 0) = ∑ b ∈ Q, C.chance b * m s b := fun s => by
      rw [← Finset.sum_subset hsQ fun b _ hb => by rw [ite_eq_right hb, mul_zero]]
      exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_left hb]
    have eV : ∀ s, ∑ b ∈ W.upto T, C.chance b * (if E s ∧ b ∈ V then h b else 0) =
        if E s then BareChecks.harmAt C h V else 0 := fun s => by
      by_cases hE : E s
      · rw [ite_eq_left hE]
        unfold BareChecks.harmAt
        rw [← Finset.sum_subset hsV fun b _ hb => by rw [ite_eq_right fun hh => hb hh.2, mul_zero]]
        exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_left ⟨hE, hb⟩]
      · rw [ite_eq_right hE]
        exact Finset.sum_eq_zero fun b _ => by rw [ite_eq_right fun hh => hE hh.1, mul_zero]
    simp only [eQ, eV]
    refine lt_of_lt_of_eq hlt ?_
    unfold Checks.mass
    rw [Finset.sum_filter, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring

theorem averaged_not_justified (hf : l' ∈ C.feasible)
    (h1 : ∀ s, E s → ∀ b ∈ V, C.welfare l s b + h b ≤ C.welfare l' s b)
    (h2 : ∀ s, ∀ b, b ∉ Q → C.welfare l s b ≤ C.welfare l' s b)
    (h3 : ∀ s, ∀ b ∈ Q, 0 ≤ m s b ∧ C.welfare l s b ≤ C.welfare l' s b + m s b)
    (hb : Borne (C := C) (flatF C cap κ (C.welfare l')) (flatF C cap κ (C.welfare l)))
    (hlt : cost C Q m < Checks.mass C E * BareChecks.harmAt C h V) : ¬ JustifiedF C cap κ l :=
  fun hj => hj.2 l' hf (averaged_superior h1 h2 h3 hb hlt)

theorem free_rule_averaged {s : C.State} {t : W.Being} (hall : ∀ s b, C.welfare l s b ≤ C.welfare l' s b)
    (hlt : C.welfare l s t < C.welfare l' s t) : SuperiorFL C cap κ l' l :=
  BareLevels.superiorF_of_better hall ⟨s, t, hlt⟩

theorem harmInBadHands_averaged {k t : W.Being} (h : Contract.HarmInBadHands C l l' k t) (hf : l' ∈ C.feasible) :
    ¬ JustifiedF C cap κ l := fun hj => by
  obtain ⟨H, hH, h1, -, h3⟩ := doer_of_harmInBadHands h
  obtain ⟨s, hs⟩ := (C.bad_possible k h.actor).1
  exact hj.2 l' hf (free_rule_averaged h3 (s := s) (t := t) (by linarith [h1 s hs]))

end Lex.BareStops
