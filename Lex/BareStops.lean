import Lex.BareHarm
import Lex.BareChecks

namespace Lex.BareStops

open Finset Contract Filter Classical BareAnyTwo

variable {W : World} {C : Contract W} {l l' : C.Law}

theorem superiorP_of_amounts {u v H c : C.State → W.Being → ℝ} (hall : ∀ s b, v s b + H s b ≤ u s b + c s b)
    (hb : Borne u v)
    (hlt : ∀ᶠ T in atTop, ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * c s b <
      ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * H s b) : SuperiorP C u v := by
  have hu : ∀ᶠ T in atTop, valueP C T id v < valueP C T id u := by
    filter_upwards [hlt] with T hT
    have e : valueP C T id u - valueP C T id v =
        ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * (u s b - v s b) := by
      unfold valueP
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by simp only [id_eq]; ring
    have h1 : ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * H s b -
        ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * c s b ≤ valueP C T id u - valueP C T id v := by
      rw [e, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (C.prob_pos s).le
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith [hall s b]) (C.chance_pos b).le
    linarith
  refine ⟨hu.mono fun T hT φ hφ => ?_, id, chooser_id, hu⟩
  have e : ∀ (ψ : ℝ → ℝ) (z : C.State → W.Being → ℝ), valueP C T ψ z =
      ∑ i ∈ C.states ×ˢ W.upto T, C.prob i.1 * C.chance i.2 * ψ (z i.1 i.2) := fun ψ z => by
    unfold valueP
    rw [Finset.sum_product]
  rw [e, e] at hT ⊢
  exact ExchangeMoves.exchange_weak (P := C.states ×ˢ W.upto T) (w := fun i => C.prob i.1 * C.chance i.2)
    (x := fun i => u i.1 i.2) (y := fun i => v i.1 i.2)
    (fun i _ => (Contract.weight_pos i.1 i.2).le) (fun i _ j _ => hb i.1 i.2 j.1 j.2) hT.le φ hφ

def Stops (C : Contract W) (l l' : C.Law) (E : C.State → Prop) (V Q : Set W.Being) (h : W.Being → ℝ)
    (m : C.State → W.Being → ℝ) : Prop :=
  (∀ s, E s → ∀ b ∈ V, C.welfare l s b + h b ≤ C.welfare l' s b) ∧
  (∀ s, ∀ b, b ∉ Q → C.welfare l s b ≤ C.welfare l' s b) ∧
  (∀ s, ∀ b ∈ Q, 0 ≤ m s b ∧ C.welfare l s b ≤ C.welfare l' s b + m s b) ∧
  ∀ s b s', ∀ b' ∈ Q, C.welfare l s b < C.welfare l' s b → C.welfare l' s' b' < C.welfare l s' b' →
    C.welfare l s b ≤ C.welfare l' s' b' ∧ C.welfare l' s b ≤ C.welfare l s' b'

noncomputable def cost (C : Contract W) (Q : Finset W.Being) (m : C.State → W.Being → ℝ) : ℝ :=
  ∑ s ∈ C.states, C.prob s * ∑ b ∈ Q, C.chance b * m s b

variable {E : C.State → Prop} {V Q : Finset W.Being} {h : W.Being → ℝ} {m : C.State → W.Being → ℝ}

theorem stops_superior_upto {V Q : Set W.Being} (hS : Stops C l l' E V Q h m)
    (hlt : ∀ᶠ T in atTop, ∑ s ∈ C.states, C.prob s * ∑ b ∈ (W.upto T).filter (· ∈ Q), C.chance b * m s b <
      Checks.mass C E * ∑ b ∈ (W.upto T).filter (· ∈ V), C.chance b * h b) : C.Superior l' l := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  have hm : ∀ s b, 0 ≤ (if b ∈ Q then m s b else 0) := fun s b => by
    split_ifs with hb
    exacts [(h3 s b hb).1, le_rfl]
  refine superiorP_of_amounts (H := fun s b => if E s ∧ b ∈ V then h b else 0) (c := fun s b => if b ∈ Q then m s b else 0)
    (fun s b => ?_) (fun s b s' b' hg hl => ?_) (hlt.mono fun T hT => ?_)
  · by_cases hE : E s ∧ b ∈ V
    · rw [ite_eq_left hE]
      linarith [h1 s hE.1 b hE.2, hm s b]
    · rw [ite_eq_right hE, add_zero]
      by_cases hQ : b ∈ Q
      · rw [ite_eq_left hQ]
        exact (h3 s b hQ).2
      · rw [ite_eq_right hQ, add_zero]
        exact h2 s b hQ
  · have hQ : b' ∈ Q := by
      by_contra hn
      exact absurd (h2 s' b' hn) (not_le.2 hl)
    exact h4 s b s' b' hQ hg hl
  · have eQ : ∀ s, ∑ b ∈ W.upto T, C.chance b * (if b ∈ Q then m s b else 0) =
        ∑ b ∈ (W.upto T).filter (· ∈ Q), C.chance b * m s b := fun s => by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    have eV : ∀ s, ∑ b ∈ W.upto T, C.chance b * (if E s ∧ b ∈ V then h b else 0) =
        if E s then ∑ b ∈ (W.upto T).filter (· ∈ V), C.chance b * h b else 0 := fun s => by
      by_cases hE : E s
      · rw [ite_eq_left hE, Finset.sum_filter]
        exact Finset.sum_congr rfl fun b _ => by by_cases hb : b ∈ V <;> simp [hE, hb]
      · rw [ite_eq_right hE]
        exact Finset.sum_eq_zero fun b _ => by rw [ite_eq_right fun hh => hE hh.1, mul_zero]
    simp only [eQ, eV]
    refine lt_of_lt_of_eq hT ?_
    unfold Checks.mass
    rw [Finset.sum_filter, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring

theorem stops_superior (hS : Stops C l l' E V Q h m)
    (hlt : cost C Q m < Checks.mass C E * BareChecks.harmAt C h V) : C.Superior l' l := by
  refine stops_superior_upto hS ?_
  filter_upwards [(Filter.eventually_all_finset (V ∪ Q)).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hT
  have hsub : V ∪ Q ⊆ W.upto T := fun c hc => W.mem_upto.2 (hT c hc)
  refine lt_of_eq_of_lt (Finset.sum_congr rfl fun s _ => ?_) (lt_of_lt_of_eq hlt ?_)
  · refine congrArg _ (Finset.sum_congr ?_ fun _ _ => rfl)
    ext b
    simp only [Finset.mem_filter, Finset.mem_coe]
    exact ⟨And.right, fun hb => ⟨hsub (Finset.mem_union_right _ hb), hb⟩⟩
  · refine congrArg _ (Finset.sum_congr ?_ fun _ _ => rfl)
    ext b
    simp only [Finset.mem_filter, Finset.mem_coe]
    exact ⟨fun hb => ⟨hsub (Finset.mem_union_left _ hb), hb⟩, And.right⟩

theorem stops_not_justified (hf : l' ∈ C.feasible) (hS : Stops C l l' E V Q h m)
    (hlt : cost C Q m < Checks.mass C E * BareChecks.harmAt C h V) : ¬ C.Justified l :=
  fun hj => hj.2 l' hf (stops_superior hS hlt)

theorem justified_has {P : Prop} (hj : C.Justified l) (hfacts : ¬ P → ∃ l' ∈ C.feasible, ∃ (E : C.State → Prop)
    (V Q : Finset W.Being) (h : W.Being → ℝ) (m : C.State → W.Being → ℝ), Stops C l l' E V Q h m ∧
      cost C Q m < Checks.mass C E * BareChecks.harmAt C h V) : P := by
  by_contra hn
  obtain ⟨l', hf, E, V, Q, h, m, hS, hlt⟩ := hfacts hn
  exact stops_not_justified hf hS hlt hj

theorem free_rule_superior {s : C.State} {t : W.Being} (hall : ∀ s b, C.welfare l s b ≤ C.welfare l' s b)
    (hlt : C.welfare l s t < C.welfare l' s t) : C.Superior l' l :=
  (BareHarm.better_superior_iff hall).2 ⟨s, t, hlt⟩

open Classical in

noncomputable def doerCost (C : Contract W) (k : W.Being) (g : ℝ) (p : W.Being → ℝ) (s : C.State) (b : W.Being) : ℝ :=
  if b = k then (if C.bad s k then g else 0) else p b

theorem cost_doer {k : W.Being} (hk : k ∉ Q) (g : ℝ) (p : W.Being → ℝ) :
    cost C (insert k Q) (doerCost C k g p) =
      C.pBad k * (C.chance k * g) + Checks.total C * ∑ b ∈ Q, C.chance b * p b := by
  have e : ∀ s, ∑ b ∈ insert k Q, C.chance b * doerCost C k g p s b =
      (if C.bad s k then C.chance k * g else 0) + ∑ b ∈ Q, C.chance b * p b := fun s => by
    rw [Finset.sum_insert hk]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun b hb => ?_)
    · unfold doerCost
      rw [ite_eq_left rfl]
      split_ifs <;> simp
    · unfold doerCost
      rw [ite_eq_right fun e : b = k => hk (e ▸ hb)]
  unfold cost Contract.pBad Checks.total
  simp only [e, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_filter, Finset.sum_mul, Finset.sum_mul]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ => by split_ifs <;> ring) rfl

theorem doer_superior {k : W.Being} (hk : k ∉ Q) {g : ℝ} (hg : 0 ≤ g) {p : W.Being → ℝ} (hp : ∀ b ∈ Q, 0 ≤ p b)
    (hv : ∀ s, C.bad s k → ∀ b ∈ V, C.welfare l s b + h b ≤ C.welfare l' s b)
    (hd : ∀ s, C.welfare l s k ≤ C.welfare l' s k + if C.bad s k then g else 0)
    (hq : ∀ s, ∀ b ∈ Q, C.welfare l s b ≤ C.welfare l' s b + p b)
    (ho : ∀ s b, b ≠ k → b ∉ Q → C.welfare l s b ≤ C.welfare l' s b)
    (hlev : Borne (C := C) (C.welfare l') (C.welfare l))
    (hlt : Checks.total C * ∑ b ∈ Q, C.chance b * p b < C.pBad k * (BareChecks.harmAt C h V - C.chance k * g)) :
    C.Superior l' l := by
  refine stops_superior (E := (C.bad · k)) (V := V) (Q := insert k Q) (h := h) (m := doerCost C k g p)
    ⟨fun s hs b hb => hv s hs b (Finset.mem_coe.1 hb), fun s b hb => ?_, fun s b hb => ?_, fun s b s' b' _ => hlev s b s' b'⟩ ?_
  · rw [Finset.mem_coe, Finset.mem_insert, not_or] at hb
    exact ho s b hb.1 hb.2
  · rw [Finset.mem_coe] at hb
    unfold doerCost
    by_cases hbk : b = k
    · subst hbk
      rw [ite_eq_left rfl]
      exact ⟨by split_ifs; exacts [hg, le_rfl], hd s⟩
    · rw [ite_eq_right hbk]
      have hbQ := (Finset.mem_insert.1 hb).resolve_left hbk
      exact ⟨hp b hbQ, hq s b hbQ⟩
  · rw [cost_doer hk]
    have e : Checks.mass C (C.bad · k) = C.pBad k := rfl
    rw [e]
    linarith [mul_sub (C.pBad k) (BareChecks.harmAt C h V) (C.chance k * g)]

theorem doer_not_justified {k : W.Being} (hk : k ∉ Q) {g : ℝ} (hg : 0 ≤ g) {p : W.Being → ℝ} (hp : ∀ b ∈ Q, 0 ≤ p b)
    (hv : ∀ s, C.bad s k → ∀ b ∈ V, C.welfare l s b + h b ≤ C.welfare l' s b)
    (hd : ∀ s, C.welfare l s k ≤ C.welfare l' s k + if C.bad s k then g else 0)
    (hq : ∀ s, ∀ b ∈ Q, C.welfare l s b ≤ C.welfare l' s b + p b)
    (ho : ∀ s b, b ≠ k → b ∉ Q → C.welfare l s b ≤ C.welfare l' s b)
    (hlev : Borne (C := C) (C.welfare l') (C.welfare l))
    (hlt : Checks.total C * ∑ b ∈ Q, C.chance b * p b < C.pBad k * (BareChecks.harmAt C h V - C.chance k * g))
    (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hf (doer_superior hk hg hp hv hd hq ho hlev hlt)

theorem gain_below_harm {k t : W.Being} (hka : W.actor k) (hch : C.chance k = C.chance t) {g H : ℝ} (hg : 0 ≤ g) (hgH : g < H)
    (hv : ∀ s, C.bad s k → C.welfare l s t + H ≤ C.welfare l' s t)
    (hd : ∀ s, C.welfare l s k ≤ C.welfare l' s k + if C.bad s k then g else 0)
    (ho : ∀ s b, b ≠ k → C.welfare l s b ≤ C.welfare l' s b)
    (hlev : ∀ s b s', C.welfare l s b < C.welfare l' s b → C.welfare l' s' k < C.welfare l s' k →
      C.welfare l s b ≤ C.welfare l' s' k ∧ C.welfare l' s b ≤ C.welfare l s' k) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hs : C.Superior l' l := by
    refine doer_superior (Q := ∅) (V := {t}) (h := fun _ => H) (p := fun _ => 0) (Finset.notMem_empty k) hg
      (fun b hb => absurd hb (Finset.notMem_empty b)) (fun s hs b hb => ?_) hd
      (fun s b hb => absurd hb (Finset.notMem_empty b)) (fun s b hb _ => ho s b hb) (fun s b s' b' h1 h2 => ?_) ?_
    · rw [Finset.mem_singleton.1 hb]
      exact hv s hs
    · have hb' : b' = k := by
        by_contra hne
        exact absurd (ho s' b' hne) (not_le.2 h2)
      subst hb'
      exact hlev s b s' h1 h2
    · unfold BareChecks.harmAt
      rw [Finset.sum_empty, mul_zero, Finset.sum_singleton, hch, ← mul_sub]
      exact mul_pos (Contract.pBad_pos hka) (mul_pos (C.chance_pos t) (sub_pos.2 hgH))
  exact ⟨hs, fun hf hj => hj.2 l' hf hs⟩

theorem doer_of_harmInBadHands {k t : W.Being} (h : Contract.HarmInBadHands C l l' k t) : ∃ H : ℝ, 0 < H ∧
    (∀ s, C.bad s k → C.welfare l s t + H ≤ C.welfare l' s t) ∧
    (∀ s, C.welfare l s k ≤ C.welfare l' s k + if C.bad s k then 0 else 0) ∧
    (∀ s b, C.welfare l s b ≤ C.welfare l' s b) := by
  have hall : ∀ s b, C.welfare l s b ≤ C.welfare l' s b := fun s b => by
    by_cases hb : b = t
    · rw [hb]; exact h.victim_le s
    · exact h.others_le s b hb
  obtain ⟨s₀, hs₀⟩ := (C.bad_possible k h.actor).1
  have hne : (C.states.filter (C.bad · k)).Nonempty := ⟨s₀, Finset.mem_filter.2 ⟨C.mem_states s₀, hs₀⟩⟩
  obtain ⟨s₁, h1, h2⟩ := Finset.exists_min_image _ (fun s => C.welfare l' s t - C.welfare l s t) hne
  refine ⟨C.welfare l' s₁ t - C.welfare l s₁ t, sub_pos.2 (h.victim_lt s₁ (Finset.mem_filter.1 h1).2), fun s hs => ?_, fun s => ?_,
    hall⟩
  · linarith [h2 s (Finset.mem_filter.2 ⟨C.mem_states s, hs⟩)]
  · rw [ite_self, add_zero]
    exact hall s k

theorem harmInBadHands_back {k t : W.Being} (h : Contract.HarmInBadHands C l l' k t) (hf : l' ∈ C.feasible) : ¬ C.Justified l := by
  obtain ⟨H, hH, h1, h2, h3⟩ := doer_of_harmInBadHands h
  refine doer_not_justified (Q := ∅) (V := {t}) (h := fun _ => H) (p := fun _ => 0) (g := 0) (Finset.notMem_empty k) le_rfl
    (fun b hb => absurd hb (Finset.notMem_empty b)) (fun s hs b hb => ?_) h2 (fun s b hb => absurd hb (Finset.notMem_empty b))
    (fun s b _ _ => h3 s b) (fun s b s' b' _ hl => absurd (h3 s' b') (not_le.2 hl)) ?_ hf
  · rw [Finset.mem_singleton.1 hb]
    exact h1 s hs
  · unfold BareChecks.harmAt
    rw [Finset.sum_empty, mul_zero, Finset.sum_singleton, mul_zero, sub_zero]
    exact mul_pos (Contract.pBad_pos h.actor) (mul_pos (C.chance_pos t) hH)

theorem check_superior {a c : W.Being} (hZ : 0 < Checks.total C) (hS : Stops C l l' (fun s => C.bad s a ∧ ¬ C.bad s c) V Q h m)
    (hlt : cost C Q m / Checks.total C < (Checks.badChance C a - Checks.jointBad C a c) * BareChecks.harmAt C h V) :
    C.Superior l' l := by
  refine stops_superior hS ?_
  rw [BareChecks.mass_stops]
  unfold Checks.badChance Checks.jointBad at hlt
  rw [← sub_div, div_lt_iff₀ hZ, div_mul_eq_mul_div, div_mul_cancel₀ _ hZ.ne'] at hlt
  exact hlt

theorem office_checked {a : W.Being} {P : Prop} (hZ : 0 < Checks.total C) (hj : C.Justified l)
    (hfacts : ¬ P → ∃ l' ∈ C.feasible, ∃ (c : W.Being) (V Q : Finset W.Being) (h : W.Being → ℝ) (m : C.State → W.Being → ℝ),
      Stops C l l' (fun s => C.bad s a ∧ ¬ C.bad s c) V Q h m ∧
      cost C Q m / Checks.total C < (Checks.badChance C a - Checks.jointBad C a c) * BareChecks.harmAt C h V) : P := by
  by_contra hn
  obtain ⟨l', hf, c, V, Q, h, m, hS, hlt⟩ := hfacts hn
  exact hj.2 l' hf (check_superior hZ hS hlt)

theorem stops_of_remedy {holder : C.Office → W.Being} (R : Checks.Remedy C holder l l') (hp : R.Progressive) :
    Stops C l l' (fun s => C.bad s (holder R.acting) ∧ ¬ C.bad s (holder R.checking)) (R.affected.filter fun b => ∀ s, R.cost s b = 0 : Finset W.Being)
      (R.affected : Set W.Being) R.harm R.cost := by
  refine ⟨fun s hE b hb => ?_, fun s b hb => ?_, fun s b _ => ⟨R.cost_nonneg s b, ?_⟩, fun s b s' b' _ h1 h2 => ?_⟩
  · have e := R.welfare_eq s b
    rw [ite_eq_left hE, (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2 s] at e
    linarith
  · rw [Finset.mem_coe] at hb
    rw [R.welfare_eq', R.prevented_out s hb, R.cost_out s b hb]
    linarith
  · have e := R.welfare_eq' s b
    linarith [R.prevented_nonneg s b]
  · have e := R.welfare_eq' s b
    have e' := R.welfare_eq' s' b'
    have c0 := R.cost_nonneg s b
    have p0' := R.prevented_nonneg s' b'
    have hpos : 0 < R.prevented s b := by linarith
    have hcost : 0 < R.cost s' b' := by linarith
    have hz : R.prevented s' b' = 0 := by
      by_contra hne
      have := (hp s' b' s' b' (lt_of_le_of_ne p0' (Ne.symm hne)) hcost).1
      linarith
    obtain ⟨g1, g2⟩ := hp s b s' b' hpos hcost
    exact ⟨g1, by linarith⟩

end Lex.BareStops
