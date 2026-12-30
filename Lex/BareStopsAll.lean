import Lex.BareStopsMore
import Lex.BareStopsTrial
import Lex.BareStopsExamples

namespace Lex.BareStops

open Finset Contract Filter Classical BareAnyTwo APCommonFactor HybridRisk

variable {W : World} {C : Contract W} {l l' : C.Law} {E : C.State → Prop} {V Q : Set W.Being} {h : W.Being → ℝ}
  {m : C.State → W.Being → ℝ}

def Outweighs (C : Contract W) (E : C.State → Prop) (V Q : Set W.Being) (h : W.Being → ℝ) (m : C.State → W.Being → ℝ) : Prop :=
  ∀ᶠ T in atTop, ∑ s ∈ C.states, C.prob s * ∑ b ∈ (W.upto T).filter (· ∈ Q), C.chance b * m s b <
    Checks.mass C E * ∑ b ∈ (W.upto T).filter (· ∈ V), C.chance b * h b

theorem outweighs_of_finite {V Q : Finset W.Being} (hlt : cost C Q m < Checks.mass C E * BareChecks.harmAt C h V) :
    Outweighs C E V Q h m := by
  have key : ∀ᶠ T in atTop, V ∪ Q ⊆ W.upto T := by
    filter_upwards [(Filter.eventually_all_finset (V ∪ Q)).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hT
    exact fun c hc => W.mem_upto.2 (hT c hc)
  refine key.mono fun T hsub => ?_
  refine lt_of_eq_of_lt (Finset.sum_congr rfl fun s _ => ?_) (lt_of_lt_of_eq hlt ?_)
  · refine congrArg _ (Finset.sum_congr ?_ fun _ _ => rfl)
    ext b
    simp only [Finset.mem_filter, Finset.mem_coe]
    exact ⟨And.right, fun hb => ⟨hsub (Finset.mem_union_right _ hb), hb⟩⟩
  · refine congrArg _ (Finset.sum_congr ?_ fun _ _ => rfl)
    ext b
    simp only [Finset.mem_filter, Finset.mem_coe]
    exact ⟨fun hb => ⟨hsub (Finset.mem_union_left _ hb), hb⟩, And.right⟩

theorem rule_superior (hS : Stops C l l' E V Q h m) (hlt : Outweighs C E V Q h m) : C.Superior l' l :=
  stops_superior_upto hS hlt

theorem rule_not_justified (hf : l' ∈ C.feasible) (hS : Stops C l l' E V Q h m) (hlt : Outweighs C E V Q h m) : ¬ C.Justified l :=
  fun hj => hj.2 l' hf (rule_superior hS hlt)

theorem office_has_check {a : W.Being} {P : Prop} (hj : C.Justified l)
    (hfacts : ¬ P → ∃ l' ∈ C.feasible, ∃ (c : W.Being) (V Q : Set W.Being) (h : W.Being → ℝ) (m : C.State → W.Being → ℝ),
      Stops C l l' (fun s => C.bad s a ∧ ¬ C.bad s c) V Q h m ∧ Outweighs C (fun s => C.bad s a ∧ ¬ C.bad s c) V Q h m) : P := by
  by_contra hn
  obtain ⟨l', hf, c, V, Q, h, m, hS, hlt⟩ := hfacts hn
  exact rule_not_justified hf hS hlt hj

theorem level_reaches_all (hj : C.Justified l) {reach G : Set W.Being} (hfacts : ∀ x ∈ G, x ∉ reach →
    ∃ l' ∈ C.feasible, ∃ (E : C.State → Prop) (V Q : Set W.Being) (h : W.Being → ℝ) (m : C.State → W.Being → ℝ),
      x ∈ V ∧ Stops C l l' E V Q h m ∧ Outweighs C E V Q h m) : G ⊆ reach := by
  intro x hx
  by_contra hn
  obtain ⟨l', hf, E, V, Q, h, m, -, hS, hlt⟩ := hfacts x hx hn
  exact rule_not_justified hf hS hlt hj

theorem level_answers_in_time (hj : C.Justified l) (hf : l' ∈ C.feasible) {delay resp : ℝ}
    (hlate : resp < delay → Stops C l l' E V Q h m) (hlt : Outweighs C E V Q h m) : delay ≤ resp := by
  by_contra hn
  exact rule_not_justified hf (hlate (not_le.1 hn)) hlt hj

theorem mars_decides_itself (hf : l' ∈ C.feasible) {d resp : ℝ} (hd : 5.46e10 ≤ d) (hr : resp ≤ 180)
    (hlate : resp < d / Subsidiarity.lightSpeed → Stops C l l' E V Q h m) (hlt : Outweighs C E V Q h m) : ¬ C.Justified l :=
  rule_not_justified hf (hlate (hr.trans_lt (Subsidiarity.delay_gt_180 hd))) hlt

theorem doer_rule_not_justified {k : W.Being} (hk : k ∉ Q) {g : ℝ} (hg : 0 ≤ g) {p : W.Being → ℝ} (hp : ∀ b ∈ Q, 0 ≤ p b)
    (hv : ∀ s, C.bad s k → ∀ b ∈ V, C.welfare l s b + h b ≤ C.welfare l' s b)
    (hd : ∀ s, C.welfare l s k ≤ C.welfare l' s k + if C.bad s k then g else 0)
    (hq : ∀ s, ∀ b ∈ Q, C.welfare l s b ≤ C.welfare l' s b + p b)
    (ho : ∀ s b, b ≠ k → b ∉ Q → C.welfare l s b ≤ C.welfare l' s b)
    (hlev : Borne (C := C) (C.welfare l') (C.welfare l))
    (hlt : ∀ᶠ T in atTop, Checks.total C * ∑ b ∈ (W.upto T).filter (· ∈ Q), C.chance b * p b <
      C.pBad k * (∑ b ∈ (W.upto T).filter (· ∈ V), C.chance b * h b - C.chance k * g))
    (hf : l' ∈ C.feasible) : ¬ C.Justified l := by
  refine rule_not_justified (E := (C.bad · k)) (V := V) (Q := insert k Q) (h := h) (m := doerCost C k g p) hf
    ⟨hv, fun s b hb => ?_, fun s b hb => ?_, fun s b s' b' _ => hlev s b s' b'⟩ ?_
  · rw [Set.mem_insert_iff, not_or] at hb
    exact ho s b hb.1 hb.2
  · unfold doerCost
    by_cases hbk : b = k
    · subst hbk
      rw [ite_eq_left rfl]
      exact ⟨by split_ifs; exacts [hg, le_rfl], hd s⟩
    · rw [ite_eq_right hbk]
      have hbQ := (Set.mem_insert_iff.1 hb).resolve_left hbk
      exact ⟨hp b hbQ, hq s b hbQ⟩
  · filter_upwards [hlt, eventually_ge_atTop (W.gen k)] with T hT hkT
    have hk' : k ∉ (W.upto T).filter (· ∈ Q) := fun hh => hk (Finset.mem_filter.1 hh).2
    have hc := cost_doer (C := C) hk' g p
    unfold cost at hc
    have e' : Checks.mass C (C.bad · k) = C.pBad k := rfl
    refine lt_of_eq_of_lt ((Finset.sum_congr rfl fun s _ => congrArg _ (Finset.sum_congr ?_ fun _ _ => rfl)).trans hc) ?_
    · ext b
      simp only [Finset.mem_filter, Set.mem_insert_iff, Finset.mem_insert]
      constructor
      · rintro ⟨hb, rfl | hbQ⟩
        exacts [Or.inl rfl, Or.inr ⟨hb, hbQ⟩]
      · rintro (rfl | ⟨hb, hbQ⟩)
        exacts [⟨W.mem_upto.2 hkT, Or.inl rfl⟩, ⟨hb, Or.inr hbQ⟩]
    · rw [e']
      linarith [mul_sub (C.pBad k) (∑ b ∈ (W.upto T).filter (· ∈ V), C.chance b * h b) (C.chance k * g)]

theorem joint_cap_all {a b : W.Being} (hS : Stops C l l' (fun s => C.bad s a ∧ C.bad s b) V Q h m)
    (hlt : Outweighs C (fun s => C.bad s a ∧ C.bad s b) V Q h m) : C.Superior l' l :=
  rule_superior hS hlt

variable {K : Type*} {cap : W.Being → Prop} {κ : W.Being → C.State → K}

theorem averaged_rule_superior (h1 : ∀ s, E s → ∀ b ∈ V, C.welfare l s b + h b ≤ C.welfare l' s b)
    (h2 : ∀ s, ∀ b, b ∉ Q → C.welfare l s b ≤ C.welfare l' s b)
    (h3 : ∀ s, ∀ b ∈ Q, 0 ≤ m s b ∧ C.welfare l s b ≤ C.welfare l' s b + m s b)
    (hb : Borne (C := C) (flatF C cap κ (C.welfare l')) (flatF C cap κ (C.welfare l)))
    (hlt : Outweighs C E V Q h m) : SuperiorFL C cap κ l' l := by
  have hm : ∀ s b, 0 ≤ (if b ∈ Q then m s b else 0) := fun s b => by
    split_ifs with hb
    exacts [(h3 s b hb).1, le_rfl]
  refine superiorF_of_amounts (H := fun s b => if E s ∧ b ∈ V then h b else 0) (c := fun s b => if b ∈ Q then m s b else 0)
    (fun s b => ?_) hb (hlt.mono fun T hT => ?_)
  · by_cases hE : E s ∧ b ∈ V
    · rw [ite_eq_left hE]
      linarith [h1 s hE.1 b hE.2, hm s b]
    · rw [ite_eq_right hE, add_zero]
      by_cases hQ : b ∈ Q
      · rw [ite_eq_left hQ]
        exact (h3 s b hQ).2
      · rw [ite_eq_right hQ, add_zero]
        exact h2 s b hQ
  · have eQ : ∀ s, ∑ b ∈ W.upto T, C.chance b * (if b ∈ Q then m s b else 0) =
        ∑ b ∈ (W.upto T).filter (· ∈ Q), C.chance b * m s b := fun s => by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    have eV : ∀ s, ∑ b ∈ W.upto T, C.chance b * (if E s ∧ b ∈ V then h b else 0) =
        if E s then ∑ b ∈ (W.upto T).filter (· ∈ V), C.chance b * h b else 0 := fun s => by
      by_cases hE : E s
      · rw [ite_eq_left hE, Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hbV : b ∈ V
        · rw [ite_eq_left ⟨hE, hbV⟩, ite_eq_left hbV]
        · rw [ite_eq_right fun hh => hbV hh.2, ite_eq_right hbV, mul_zero]
      · rw [ite_eq_right hE]
        exact Finset.sum_eq_zero fun b _ => by rw [ite_eq_right fun hh => hE hh.1, mul_zero]
    simp only [eQ, eV]
    refine lt_of_lt_of_eq hT ?_
    unfold Checks.mass
    rw [Finset.sum_filter, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring

theorem averaged_rule_not_justified (hf : l' ∈ C.feasible) (h1 : ∀ s, E s → ∀ b ∈ V, C.welfare l s b + h b ≤ C.welfare l' s b)
    (h2 : ∀ s, ∀ b, b ∉ Q → C.welfare l s b ≤ C.welfare l' s b)
    (h3 : ∀ s, ∀ b ∈ Q, 0 ≤ m s b ∧ C.welfare l s b ≤ C.welfare l' s b + m s b)
    (hb : Borne (C := C) (flatF C cap κ (C.welfare l')) (flatF C cap κ (C.welfare l)))
    (hlt : Outweighs C E V Q h m) : ¬ JustifiedF C cap κ l :=
  fun hj => hj.2 l' hf (averaged_rule_superior h1 h2 h3 hb hlt)

end Lex.BareStops
