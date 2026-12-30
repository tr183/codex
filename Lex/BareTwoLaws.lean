import Lex.CoreAPG

open Finset Filter

namespace Lex.BareTwoLaws

open Contract

variable {W : World} {C : Contract W}

def Gains (C : Contract W) (l l' : C.Law) (b : W.Being) : Prop :=
  ∃ φ, Chooser φ ∧ C.expect φ l b < C.expect φ l' b

theorem not_gains {l l' : C.Law} {b : W.Being} :
    ¬ Gains C l l' b ↔ ∀ φ, Chooser φ → C.expect φ l' b ≤ C.expect φ l b := by
  constructor
  · intro h φ hφ
    by_contra hlt
    exact h ⟨φ, hφ, not_le.1 hlt⟩
  · rintro h ⟨φ, hφ, hlt⟩
    exact absurd (h φ hφ) (not_le.2 hlt)

theorem not_gains_iff {l l' : C.Law} {b : W.Being} :
    ¬ Gains C l l' b ↔
      ∀ t ∈ C.states.image (fun s => C.welfare l s b) ∪ C.states.image (fun s => C.welfare l' s b),
        ∑ s ∈ C.states, C.prob s * min (C.welfare l' s b) t ≤ ∑ s ∈ C.states, C.prob s * min (C.welfare l s b) t := by
  rw [not_gains]
  exact Chooser.chooser_le_iff_stopLoss_of_breakpoints C.states C.prob (fun s => C.welfare l s b)
    (fun s => C.welfare l' s b)

theorem superior_of_gains {l l' : C.Law} (hno : ∀ b, ¬ Gains C l' l b) (hsome : ∃ b, Gains C l l' b) :
    C.Superior l' l := by
  refine ⟨prefers_of_expect fun φ hφ b => not_gains.1 (hno b) φ hφ, ?_⟩
  obtain ⟨b₀, φ, hφ, hlt⟩ := hsome
  refine ⟨φ, hφ, (Filter.eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_⟩
  rw [value_eq, value_eq]
  exact Finset.sum_lt_sum
    (fun b _ => mul_le_mul_of_nonneg_left (not_gains.1 (hno b) φ hφ) (C.chance_pos b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hlt (C.chance_pos b₀)⟩

theorem justified_protects_or_same {l l' : C.Law} (h : C.Justified l) (hf : l' ∈ C.feasible) :
    (∃ c, Gains C l' l c) ∨ ∀ c φ, Chooser φ → C.expect φ l c = C.expect φ l' c := by
  by_cases hg : ∃ c, Gains C l' l c
  · exact Or.inl hg
  · refine Or.inr fun c φ hφ => ?_
    have hno : ∀ b, ¬ Gains C l' l b := fun b hb => hg ⟨b, hb⟩
    refine le_antisymm (not_gains.1 (hno c) φ hφ) ?_
    by_contra hlt
    exact h.2 l' hf (superior_of_gains hno ⟨c, φ, hφ, not_le.1 hlt⟩)

theorem justified_protects {l l' : C.Law} (h : C.Justified l) (hf : l' ∈ C.feasible) {t : W.Being}
    (ht : Gains C l l' t) : ∃ c, Gains C l' l c := by
  rcases justified_protects_or_same h hf with hg | hs
  · exact hg
  · obtain ⟨φ, hφ, hlt⟩ := ht
    exact absurd (hs t φ hφ) hlt.ne

theorem gains_of_better {l l' : C.Law} {t : W.Being} (hle : ∀ s, C.welfare l s t ≤ C.welfare l' s t)
    (hlt : ∃ s, C.welfare l s t < C.welfare l' s t) : Gains C l l' t ∧ ¬ Gains C l' l t := by
  constructor
  · obtain ⟨s₀, hs₀⟩ := hlt
    exact ⟨id, chooser_id, Finset.sum_lt_sum
      (fun s _ => mul_le_mul_of_nonneg_left (hle s) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left hs₀ (C.prob_pos s₀)⟩⟩
  · exact not_gains.2 fun φ hφ =>
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hle s)) (C.prob_pos s).le

theorem justified_protects_another {l l' : C.Law} (h : C.Justified l) (hf : l' ∈ C.feasible) {t : W.Being}
    (hle : ∀ s, C.welfare l s t ≤ C.welfare l' s t) (hlt : ∃ s, C.welfare l s t < C.welfare l' s t) :
    ∃ c, c ≠ t ∧ Gains C l' l c := by
  obtain ⟨hg, hn⟩ := gains_of_better hle hlt
  obtain ⟨c, hc⟩ := justified_protects h hf hg
  exact ⟨c, fun e => hn (e ▸ hc), hc⟩

theorem not_justified_of_gains {l l' : C.Law} (hf : l' ∈ C.feasible) (hno : ∀ b, ¬ Gains C l' l b)
    (hsome : ∃ b, Gains C l l' b) : ¬ C.Justified l :=
  fun h => h.2 l' hf (superior_of_gains hno hsome)

def GainsP (C : Contract W) (w w' : C.State → W.Being → ℝ) (b : W.Being) : Prop :=
  ∃ φ, Chooser φ ∧ ∑ s ∈ C.states, C.prob s * φ (w s b) < ∑ s ∈ C.states, C.prob s * φ (w' s b)

theorem not_gainsP {w w' : C.State → W.Being → ℝ} {b : W.Being} :
    ¬ GainsP C w w' b ↔ ∀ φ, Chooser φ →
      ∑ s ∈ C.states, C.prob s * φ (w' s b) ≤ ∑ s ∈ C.states, C.prob s * φ (w s b) := by
  constructor
  · intro h φ hφ
    by_contra hlt
    exact h ⟨φ, hφ, not_le.1 hlt⟩
  · rintro h ⟨φ, hφ, hlt⟩
    exact absurd (h φ hφ) (not_le.2 hlt)

theorem superiorP_of_gainsP {w w' : C.State → W.Being → ℝ} (hno : ∀ b, ¬ GainsP C w' w b)
    (hsome : ∃ b, GainsP C w w' b) : SuperiorP C w' w := by
  constructor
  · refine PrefersP.of_forall fun T φ hφ => ?_
    rw [valueP_eq_beings, valueP_eq_beings]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (not_gainsP.1 (hno b) φ hφ) (C.chance_pos b).le
  · obtain ⟨b₀, φ, hφ, hlt⟩ := hsome
    refine ⟨φ, hφ, (Filter.eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_⟩
    rw [valueP_eq_beings, valueP_eq_beings]
    exact Finset.sum_lt_sum
      (fun b _ => mul_le_mul_of_nonneg_left (not_gainsP.1 (hno b) φ hφ) (C.chance_pos b).le)
      ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hlt (C.chance_pos b₀)⟩

theorem justifiedAPG_protects_or_same {cap : W.Being → Prop} {l l' : C.Law} (h : C.JustifiedAPG cap l)
    (hf : l' ∈ C.feasible) :
    (∃ c, GainsP C (C.apgProfile cap (C.welfare l')) (C.apgProfile cap (C.welfare l)) c) ∨
      ∀ c φ, Chooser φ → ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare l) s c) =
        ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare l') s c) := by
  by_cases hg : ∃ c, GainsP C (C.apgProfile cap (C.welfare l')) (C.apgProfile cap (C.welfare l)) c
  · exact Or.inl hg
  · refine Or.inr fun c φ hφ => ?_
    have hno : ∀ b, ¬ GainsP C (C.apgProfile cap (C.welfare l')) (C.apgProfile cap (C.welfare l)) b :=
      fun b hb => hg ⟨b, hb⟩
    refine le_antisymm (not_gainsP.1 (hno c) φ hφ) ?_
    by_contra hlt
    exact h.2 l' hf (superiorP_of_gainsP hno ⟨c, φ, hφ, not_le.1 hlt⟩)

theorem justifiedAPG_protects_another {cap : W.Being → Prop} {l l' : C.Law} (h : C.JustifiedAPG cap l)
    (hf : l' ∈ C.feasible) {t : W.Being} (hle : ∀ s, C.welfare l s t ≤ C.welfare l' s t)
    (hlt : ∃ s, C.welfare l s t < C.welfare l' s t) :
    ∃ c, c ≠ t ∧ GainsP C (C.apgProfile cap (C.welfare l')) (C.apgProfile cap (C.welfare l)) c := by
  have hp : ∀ s, C.apgProfile cap (C.welfare l) s t ≤ C.apgProfile cap (C.welfare l') s t := fun s => by
    unfold Contract.apgProfile
    split_ifs
    · exact conductPart_le fun x _ => hle x
    · exact hle s
  have hid : ∀ k : C.Law, ∑ s ∈ C.states, C.prob s * C.apgProfile cap (C.welfare k) s t =
      ∑ s ∈ C.states, C.prob s * C.welfare k s t := fun k => by
    unfold Contract.apgProfile
    by_cases ht : cap t
    · simp only [ht, ite_true, conductPart_eq]
      exact tower (fun x => C.welfare k x t)
    · simp only [ht, ite_false]
  rcases justifiedAPG_protects_or_same h hf with ⟨c, hc⟩ | hs
  · refine ⟨c, fun e => ?_, hc⟩
    subst e
    exact not_gainsP.2 (fun φ hφ => Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (hp s)) (C.prob_pos s).le) hc
  · exfalso
    have h1 := hs t id chooser_id
    simp only [id] at h1
    rw [hid, hid] at h1
    obtain ⟨s₀, hs₀⟩ := hlt
    exact absurd h1 (Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hle s) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left hs₀ (C.prob_pos s₀)⟩).ne

theorem freedomTest_bar {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being} {x : W.Liberty}
    (h : C.FreedomTest compt l) (hx : ¬ C.free l b x) (hf : l' ∈ C.feasible) (hL : ExactLift C l b x l') :
    ∀ᶠ T in atTop, C.chance b * holderValue C compt l l' b + othersValue C l l' b T < protection C l l' b T := by
  filter_upwards [h b x hx l' hf hL, Filter.eventually_ge_atTop (W.gen b)] with T hT hTb
  have := weighing_identity compt l l' b hTb
  linarith

theorem holderValue_ge (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) :
    C.expWelfare l' b - C.expWelfare l b ≤ holderValue C compt l l' b ∧
      ((∀ s, compt s b) → 0 ≤ holderValue C compt l l' b) := by
  constructor
  · unfold Contract.expWelfare Contract.holderValue
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have h1 : C.welfare l' s b ≤ C.judged compt l l' b s b := by
      unfold Contract.judged
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    have := mul_le_mul_of_nonneg_left h1 (C.prob_pos s).le
    linarith
  · intro hc
    unfold Contract.holderValue
    refine Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le ?_
    have h1 : C.welfare l s b ≤ C.judged compt l l' b s b := by
      unfold Contract.judged
      rw [ite_eq_left ⟨rfl, hc s⟩]
      exact le_max_right _ _
    linarith

theorem freedomTest_protects {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being} {x : W.Liberty}
    (h : C.FreedomTest compt l) (hx : ¬ C.free l b x) (hf : l' ∈ C.feasible) (hL : ExactLift C l b x l')
    (hb : (∀ s, compt s b) ∨ C.expWelfare l b ≤ C.expWelfare l' b) :
    ∃ c, c ≠ b ∧ C.expWelfare l' c < C.expWelfare l c := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨T, hT⟩ := (freedomTest_bar h hx hf hL).exists
  have hv : 0 ≤ holderValue C compt l l' b := by
    obtain ⟨h1, h2⟩ := holderValue_ge (C := C) compt l l' b
    rcases hb with hb | hb
    · exact h2 hb
    · linarith
  have hp : protection C l l' b T = 0 := Finset.sum_eq_zero fun c hc => by
    rw [max_eq_right (by linarith [hno c (Finset.ne_of_mem_erase hc)]), mul_zero]
  have ho : 0 ≤ othersValue C l l' b T :=
    Finset.sum_nonneg fun c _ => mul_nonneg (C.chance_pos c).le (le_max_right _ _)
  have := mul_nonneg (C.chance_pos b).le hv
  linarith

end Lex.BareTwoLaws
