import Lex.BareStopsCases
import Lex.BareStopsAveraged
import Lex.BareExposure
import Lex.Bottlenecks

namespace Lex.BareStops

open Finset Contract Filter Classical BareAnyTwo APCommonFactor HybridRisk

variable {W : World} {C : Contract W} {l l' : C.Law}

variable {K : Type*} {cap : W.Being → Prop} {κ : W.Being → C.State → K}

theorem flat_mean (x : C.State → W.Being → ℝ) (b : W.Being) :
    ∑ s ∈ C.states, C.prob s * flatF C cap κ x s b = ∑ s ∈ C.states, C.prob s * x s b := by
  have h := posF_id (cap := cap) (κ := κ) (C := C) x b
  unfold posF at h
  unfold flatF
  by_cases hb : cap b
  · simp only [hb, ite_true, id] at h ⊢
    exact h
  · simp only [hb, ite_false]

theorem flat_mono {x y : C.State → W.Being → ℝ} {b : W.Being} (h : ∀ s, x s b ≤ y s b) (s : C.State) :
    flatF C cap κ x s b ≤ flatF C cap κ y s b := by
  unfold flatF
  by_cases hb : cap b
  · simp only [hb, ite_true]
    unfold cmean
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (h s') (C.prob_pos s').le)
      (Finset.sum_nonneg fun s' _ => (C.prob_pos s').le)
  · simp only [hb, ite_false]
    exact h s

theorem flat_floor {x : C.State → W.Being → ℝ} {b : W.Being} {d : ℝ} (h : ∀ s, d ≤ x s b) (s : C.State) :
    d ≤ flatF C cap κ x s b := by
  unfold flatF
  by_cases hb : cap b
  · simp only [hb, ite_true]
    unfold cmean
    have hpos : 0 < ∑ s' ∈ C.states.filter (fun s' => κ b s' = κ b s), C.prob s' :=
      Finset.sum_pos (fun s' _ => C.prob_pos s') ⟨s, Finset.mem_filter.2 ⟨C.mem_states s, rfl⟩⟩
    rw [le_div_iff₀ hpos, Finset.mul_sum]
    exact Finset.sum_le_sum fun s' _ => by rw [mul_comm d]; exact mul_le_mul_of_nonneg_left (h s') (C.prob_pos s').le
  · simp only [hb, ite_false]
    exact h s

theorem sure_on_superiorP {u v : C.State → W.Being → ℝ} {G : Set W.Being} {d : W.Being → ℝ} (hfl : ∀ s, ∀ b ∈ G, d b ≤ u s b)
    (hle : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * v s b ≤ (∑ s ∈ C.states, C.prob s) * d b)
    (hlt : ∃ b ∈ G, ∑ s ∈ C.states, C.prob s * v s b < (∑ s ∈ C.states, C.prob s) * d b)
    (hout : ∀ s, ∀ b ∉ G, v s b ≤ u s b) : SuperiorP C u v := by
  have key : ∀ φ, Chooser φ → ∀ c, ∑ s ∈ C.states, C.prob s * φ (v s c) ≤ ∑ s ∈ C.states, C.prob s * φ (u s c) := by
    intro φ hφ c
    by_cases hc : c ∈ G
    · obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ (d c)
      have h1 : ∑ s ∈ C.states, C.prob s * φ (v s c) ≤ ∑ s ∈ C.states, C.prob s * (φ (d c) + k * (v s c - d c)) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hk _) (C.prob_pos s).le
      have h2 : ∑ s ∈ C.states, C.prob s * (φ (d c) + k * (v s c - d c)) = (∑ s ∈ C.states, C.prob s) * φ (d c) +
          k * (∑ s ∈ C.states, C.prob s * v s c - (∑ s ∈ C.states, C.prob s) * d c) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      have h3 : (∑ s ∈ C.states, C.prob s) * φ (d c) ≤ ∑ s ∈ C.states, C.prob s * φ (u s c) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hfl s c hc)) (C.prob_pos s).le
      have h4 := mul_nonpos_of_nonneg_of_nonpos hk0 (sub_nonpos.2 (hle c hc))
      linarith
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hout s c hc)) (C.prob_pos s).le
  have e : ∀ (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ), valueP C T φ w =
      ∑ b ∈ W.upto T, C.chance b * ∑ s ∈ C.states, C.prob s * φ (w s b) := fun T φ w => by
    unfold valueP
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [e, e]
    exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (key φ hφ b) (C.chance_pos b).le
  · obtain ⟨b, hbG, hb⟩ := hlt
    filter_upwards [eventually_ge_atTop (W.gen b)] with T hT
    rw [e, e]
    refine Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (key id chooser_id c) (C.chance_pos c).le)
      ⟨b, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.chance_pos b)⟩
    refine lt_of_lt_of_le hb ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hfl s b hbG) (C.prob_pos s).le

theorem sure_on_averaged {G : Set W.Being} {d : W.Being → ℝ} (hfl : ∀ s, ∀ b ∈ G, d b ≤ C.welfare l' s b)
    (hle : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ (∑ s ∈ C.states, C.prob s) * d b)
    (hlt : ∃ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b < (∑ s ∈ C.states, C.prob s) * d b)
    (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) : SuperiorFL C cap κ l' l := by
  refine (BareLevels.superiorF_iff_flat _ _).2 (sure_on_superiorP (G := G) (d := d)
    (fun s b hb => flat_floor (fun s => hfl s b hb) s) (fun b hb => ?_) ?_ fun s b hb => flat_mono (fun s => hout s b hb) s)
  · rw [flat_mean]; exact hle b hb
  · obtain ⟨b, hb, h⟩ := hlt
    exact ⟨b, hb, by rw [flat_mean]; exact h⟩

theorem sure_payment_averaged {e : W.Being} {G : Set W.Being} {d g c : W.Being → ℝ}
    (hd : ∀ s, ∀ b ∈ G, d b ≤ C.welfare l' s b) (hg : ∀ s, ¬ C.bad s e → ∀ b ∈ G, C.welfare l s b ≤ g b)
    (hc : ∀ s, C.bad s e → ∀ b ∈ G, C.welfare l s b ≤ c b)
    (hle : ∀ b ∈ G, (∑ s ∈ C.states, C.prob s - C.pBad e) * (g b - d b) ≤ C.pBad e * (d b - c b))
    (hlt : ∃ b ∈ G, (∑ s ∈ C.states, C.prob s - C.pBad e) * (g b - d b) < C.pBad e * (d b - c b))
    (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) : SuperiorFL C cap κ l' l := by
  have key : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤
      C.pBad e * c b + (∑ s ∈ C.states, C.prob s - C.pBad e) * g b := fun b hb =>
    route_mean_le (fun s hs => hg s hs b hb) fun s hs => hc s hs b hb
  have e1 : ∀ b, (∑ s ∈ C.states, C.prob s) * d b - (C.pBad e * c b + (∑ s ∈ C.states, C.prob s - C.pBad e) * g b) =
      C.pBad e * (d b - c b) - (∑ s ∈ C.states, C.prob s - C.pBad e) * (g b - d b) := fun b => by ring
  refine sure_on_averaged hd (fun b hb => (key b hb).trans (by linarith [hle b hb, e1 b])) ?_ hout
  obtain ⟨b, hb, h1⟩ := hlt
  exact ⟨b, hb, lt_of_le_of_lt (key b hb) (by linarith [e1 b])⟩

theorem idle_vote_superior {k : W.Being} {x : C.State → ℝ} {w : ℝ} {V : ℝ} (hV : 0 < V) [Nonempty C.State]
    (hl : ∀ s, C.welfare l s k ≤ w + x s) (hl' : ∀ s, w + x s + V ≤ C.welfare l' s k)
    (ho : ∀ s b, b ≠ k → C.welfare l s b ≤ C.welfare l' s b) : C.Superior l' l := by
  refine free_rule_superior (fun s b => ?_) (s := Classical.arbitrary _) (t := k) ?_
  · by_cases hb : b = k
    · subst hb
      linarith [hl s, hl' s]
    · exact ho s b hb
  · linarith [hl (Classical.arbitrary _), hl' (Classical.arbitrary _)]

theorem prohibition_leaves_cascade (I : Institutions C) (t : ℝ) {lP lV : C.Law} {X : C.State → W.Being → Prop} {v V H c : ℝ}
    (hP : ∀ s b, C.welfare lP s b = v - V) (hV : BareExposure.Two lV X (v - c) (v - H)) {b : W.Being} {x : W.Liberty}
    (hfree : ¬ C.free lP b x) (hlift : I.lift lP b x = lV) (hVf : lV ∈ C.feasible) [Nonempty C.State]
    (hu : ∀ᶠ T in atTop, (1 - BareExposure.mean C X T) * c + BareExposure.mean C X T * H ≤ V)
    (hpass : ∃ l' ∈ Contract.cascadeSuffering C, Contract.WeighedFreedomStrict C I.competent I.lift l') :
    lP ∉ Contract.Cascade C I t := by
  refine Bottlenecks.not_mem_cascade_strict I t (Bottlenecks.prohibition_fails_weighing_strict I hfree hlift hVf ?_) hpass
  filter_upwards [BareExposure.wt_pos (C := C) inferInstance, hu] with T hT h1
  rw [BareExposure.value_sure hP, BareExposure.value_two hV hT]
  refine mul_le_mul_of_nonneg_left ?_ hT.le
  simp only [Concentration.lv, id]
  linarith

end Lex.BareStops
