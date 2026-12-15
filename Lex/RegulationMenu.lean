import Lex.MarketFailures

open Finset Filter

namespace Lex.RegulationMenu

open Contract

variable {W : World} {C : Contract W}

section General

variable {G : Finset W.Being} {lf lr : C.Law} {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ}

def MixBounded (C : Contract W) (lf lr : C.Law) (t : ℝ) (w : C.State → W.Being → ℝ) : Prop :=
  ∀ s b, w s b ≤ t * C.welfare lf s b + (1 - t) * C.welfare lr s b

theorem Regulation.cautious_lt (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty) {s1 : C.State}
    (hs1 : y s1 < m) : ∃ c : ℝ, ∀ {t : ℝ} {w : C.State → W.Being → ℝ}, t < 1 → MixBounded C lf lr t w →
      ∀ᶠ T in atTop, valueP C T (fun x => min x c) w < C.value T (fun x => min x c) lf := by
  obtain ⟨b0, hb0, hmin⟩ := G.exists_min_image base hG
  refine ⟨base b0 + m, fun {t w} ht hw => ?_⟩
  have key : ∀ s b, min (w s b) (base b0 + m) ≤ min (C.welfare lf s b) (base b0 + m) := by
    intro s b
    by_cases hb : b ∈ G
    · rw [hR.market s b hb, min_eq_right (show base b0 + m ≤ base b + m by linarith [hmin b hb])]
      exact min_le_right _ _
    · have h := hw s b
      rw [hR.outside s b hb] at h
      have e : t * C.welfare lf s b + (1 - t) * C.welfare lf s b = C.welfare lf s b := by ring
      exact min_le_min_right _ (h.trans e.le)
  have strict : min (w s1 b0) (base b0 + m) < min (C.welfare lf s1 b0) (base b0 + m) := by
    have h := hw s1 b0
    rw [hR.market s1 b0 hb0, hR.regulated s1 b0 hb0] at h
    rw [hR.market s1 b0 hb0, min_self]
    have hp : 0 < (1 - t) * (m - y s1) := mul_pos (sub_pos.2 ht) (sub_pos.2 hs1)
    calc min (w s1 b0) (base b0 + m) ≤ w s1 b0 := min_le_left _ _
      _ < base b0 + m := by nlinarith
  exact General.eventually_valueP_lt (φ := fun x => min x (base b0 + m)) (w' := C.welfare lf) key strict

theorem Regulation.utilitarian_mix (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s) {t : ℝ}
    {w : C.State → W.Being → ℝ} (ht : 0 < t) (hw : MixBounded C lf lr t w) :
    ∀ᶠ T in atTop, valueP C T id w < C.value T id lr := by
  filter_upwards [hR.utilitarian hG hgt] with T hT
  have h1 : valueP C T id w ≤ t * C.value T id lf + (1 - t) * C.value T id lr := by
    simp only [valueP, Contract.value, id, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => ?_
    calc C.prob s * C.chance b * w s b
        ≤ C.prob s * C.chance b * (t * C.welfare lf s b + (1 - t) * C.welfare lr s b) :=
          mul_le_mul_of_nonneg_left (hw s b) (weight_pos s b).le
      _ = _ := by ring
  have h2 := mul_lt_mul_of_pos_left hT ht
  linarith

theorem Regulation.not_superior_of_mixBounded (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s) {s1 : C.State} (hs1 : y s1 < m)
    {l : C.Law} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hw : MixBounded C lf lr t (C.welfare l)) :
    ¬ C.Superior l lf ∧ ¬ C.Superior l lr := by
  constructor
  · rcases h1.lt_or_eq with ht | ht
    · obtain ⟨c, hc⟩ := Regulation.cautious_lt hR hG hs1
      exact not_superior_of_lt (chooser_min c) (hc ht hw)
    · subst ht
      exact not_superior_of_le fun s b => by have := hw s b; linarith
  · rcases h0.lt_or_eq with ht | ht
    · exact not_superior_of_lt chooser_id (Regulation.utilitarian_mix hR hG hgt ht hw)
    · subst ht
      exact not_superior_of_le fun s b => by have := hw s b; linarith

theorem Regulation.opposite_choosers (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s) {s1 : C.State} (hs1 : y s1 < m) :
    (∀ᶠ T in atTop, C.value T id lf < C.value T id lr) ∧
      ∃ c : ℝ, ∀ᶠ T in atTop, C.value T (fun x => min x c) lr < C.value T (fun x => min x c) lf := by
  refine ⟨hR.utilitarian hG hgt, ?_⟩
  obtain ⟨c, hc⟩ := Regulation.cautious_lt hR hG hs1
  exact ⟨c, hc (t := 0) zero_lt_one fun s b => by simp⟩

theorem Regulation.incomparable (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s) {s1 : C.State} (hs1 : y s1 < m) :
    ¬ C.Superior lf lr ∧ ¬ C.Superior lr lf :=
  ⟨(Regulation.not_superior_of_mixBounded hR hG hgt hs1 zero_le_one le_rfl fun s b => by simp).2,
    (Regulation.not_superior_of_mixBounded hR hG hgt hs1 le_rfl zero_le_one fun s b => by simp).1⟩

theorem Regulation.incomparable_of_capture (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s) {r : W.Being} (hr : W.actor r)
    (hcap : ∀ s, C.bad s r → y s < m) : ¬ C.Superior lf lr ∧ ¬ C.Superior lr lf := by
  obtain ⟨⟨s1, hs1⟩, -⟩ := C.bad_possible r hr
  exact Regulation.incomparable hR hG hgt (hcap s1 hs1)

theorem Regulation.superior_iff (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s) :
    C.Superior lr lf ↔ ∀ s, m ≤ y s := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨s1, hs1⟩ := hn
    exact (Regulation.incomparable hR hG hgt hs1).2 h
  · intro hge
    refine superior_of_paretoBetter (hR.paretoBetter hG hge ?_)
    by_contra hn
    push Not at hn
    have : ∑ s ∈ C.states, C.prob s * y s ≤ ∑ s ∈ C.states, C.prob s * m :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hn s) (C.prob_pos s).le
    rw [← Finset.sum_mul] at this
    linarith

theorem Regulation.justified_iff (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s) {s1 : C.State} (hs1 : y s1 < m)
    (hf : lf ∈ C.feasible) (hr : lr ∈ C.feasible) :
    (C.Justified lf ↔ ∀ l ∈ C.feasible, l ≠ lf → l ≠ lr → ¬ C.Superior l lf) ∧
      (C.Justified lr ↔ ∀ l ∈ C.feasible, l ≠ lf → l ≠ lr → ¬ C.Superior l lr) := by
  have hi := Regulation.incomparable hR hG hgt hs1
  refine ⟨⟨fun h l hl _ _ => h.2 l hl, fun h => ⟨hf, fun l hl => ?_⟩⟩,
    ⟨fun h l hl _ _ => h.2 l hl, fun h => ⟨hr, fun l hl => ?_⟩⟩⟩
  · by_cases e1 : l = lf
    · rw [e1]; exact superior_irrefl lf
    by_cases e2 : l = lr
    · rw [e2]; exact hi.2
    exact h l hl e1 e2
  · by_cases e1 : l = lf
    · rw [e1]; exact hi.1
    by_cases e2 : l = lr
    · rw [e2]; exact superior_irrefl lr
    exact h l hl e1 e2

theorem Regulation.both_justified_of_mixtures (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s) {s1 : C.State} (hs1 : y s1 < m)
    (hf : lf ∈ C.feasible) (hr : lr ∈ C.feasible)
    (hmix : ∀ l ∈ C.feasible, ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ MixBounded C lf lr t (C.welfare l)) :
    C.Justified lf ∧ C.Justified lr := by
  refine ⟨⟨hf, fun l hl => ?_⟩, ⟨hr, fun l hl => ?_⟩⟩ <;>
  · obtain ⟨t, h0, h1, hw⟩ := hmix l hl
    have := Regulation.not_superior_of_mixBounded hR hG hgt hs1 h0 h1 hw
    first | exact this.1 | exact this.2

theorem Regulation.both_justified_of_dominated (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s) {s1 : C.State} (hs1 : y s1 < m)
    (hf : lf ∈ C.feasible) (hr : lr ∈ C.feasible)
    (hdom : ∀ l ∈ C.feasible, (∀ s b, C.welfare l s b ≤ C.welfare lf s b) ∨
      (∀ s b, C.welfare l s b ≤ C.welfare lr s b)) :
    C.Justified lf ∧ C.Justified lr := by
  refine Regulation.both_justified_of_mixtures hR hG hgt hs1 hf hr fun l hl => ?_
  rcases hdom l hl with h | h
  · exact ⟨1, zero_le_one, le_rfl, fun s b => by simpa using h s b⟩
  · exact ⟨0, le_rfl, zero_le_one, fun s b => by simpa using h s b⟩

theorem Regulation.both_justified_of_pair (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s) {s1 : C.State} (hs1 : y s1 < m)
    (hF : C.feasible = {lf, lr}) : C.Justified lf ∧ C.Justified lr := by
  have hf : lf ∈ C.feasible := by rw [hF]; exact Or.inl rfl
  have hr : lr ∈ C.feasible := by rw [hF]; exact Or.inr rfl
  refine Regulation.both_justified_of_dominated hR hG hgt hs1 hf hr fun l hl => ?_
  rw [hF] at hl
  rcases hl with e | e
  · exact Or.inl fun s b => by rw [e]
  · exact Or.inr fun s b => by rw [Set.mem_singleton_iff.1 e]

theorem neither_justified_of_paretoBetter {lf lr l : C.Law} (hl : l ∈ C.feasible) (hf : C.ParetoBetter l lf)
    (hr : C.ParetoBetter l lr) : ¬ C.Justified lf ∧ ¬ C.Justified lr :=
  ⟨fun h => h.2 l hl (superior_of_paretoBetter hf), fun h => h.2 l hl (superior_of_paretoBetter hr)⟩

theorem Regulation.utilitarian_iff (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty) :
    (∀ᶠ T in atTop, C.value T id lf < C.value T id lr) ↔
      (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s := by
  refine ⟨fun h => ?_, hR.utilitarian hG⟩
  by_contra hn
  push Not at hn
  obtain ⟨T, hT⟩ := h.exists
  have hle : C.value T id lr ≤ C.value T id lf := by
    rw [value_by_being, value_by_being]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hR.being_le chooser_id hn b) (C.chance_pos b).le
  linarith

theorem Regulation.utilitarian_tie (hR : C.Regulation G lf lr base m y)
    (heq : (∑ s ∈ C.states, C.prob s) * m = ∑ s ∈ C.states, C.prob s * y s) (T : ℕ) :
    C.value T id lf = C.value T id lr := by
  rw [value_by_being, value_by_being]
  refine Finset.sum_congr rfl fun b _ => congrArg (C.chance b * ·) ?_
  by_cases hb : b ∈ G
  · have e1 : ∀ s, C.welfare lf s b = base b + m := fun s => hR.market s b hb
    have e2 : ∀ s, C.welfare lr s b = base b + y s := fun s => hR.regulated s b hb
    simp only [e1, e2, id]
    rw [sum_prob_add (base b) y, sum_prob_add (base b) (fun _ => m), ← Finset.sum_mul]
    linarith
  · simp only [hR.outside _ _ hb]

theorem Regulation.weighedFreedomStrict (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s)
    {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    (hlift : ∀ b x, ¬ C.free lr b x → lift lr b x ∈ C.feasible →
      b ∉ G ∧ ∀ s c, C.welfare (lift lr b x) s c ≤ C.welfare lf s c) :
    WeighedFreedomStrict C compt lift lr := by
  intro b x hx hfe
  obtain ⟨hbG, hle⟩ := hlift b x hx hfe
  filter_upwards [hR.utilitarian hG hgt] with T hT
  refine lt_of_le_of_lt ?_ hT
  simp only [valueP, Contract.value]
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left ?_ (weight_pos s c).le
  simp only [id, judged]
  split_ifs with h
  · rw [h.1]
    exact max_le (hle s b) (hR.outside s b hbG).le
  · exact hle s c

theorem Regulation.freedom_step_keeps_both (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s) {I : Institutions C}
    (hsf : lf ∈ cascadeSuffering C) (hsr : lr ∈ cascadeSuffering C) (hfree : ∀ b x, C.free lf b x)
    (hlift : ∀ b x, ¬ C.free lr b x → I.lift lr b x ∈ C.feasible →
      b ∉ G ∧ ∀ s c, C.welfare (I.lift lr b x) s c ≤ C.welfare lf s c) :
    lf ∈ cascadeFreedom C I ∧ lr ∈ cascadeFreedom C I :=
  ⟨mem_filterOr hsf (weighedFreedomStrict_of_free hfree),
    mem_filterOr hsr (Regulation.weighedFreedomStrict hR hG hgt hlift)⟩

end General

namespace Models

open MarketFailures.Models

noncomputable def wM (z : Fin 3 → ℝ) (l : Fin 3) (s : Fin 3) (b : Worlds.Gen3.B3) : ℝ :=
  if b = 1 then (if l = 0 then 0 else if l = 1 then gC3 s else z s) else 0

theorem wM_bounds {z : Fin 3 → ℝ} (hz : ∀ s, -100 ≤ z s ∧ z s ≤ 200) (l s : Fin 3) (b : Worlds.Gen3.B3) :
    -100 ≤ wM z l s b ∧ wM z l s b ≤ 200 := by
  unfold wM
  split_ifs
  · norm_num
  · exact gC3_bounds s
  · exact hz s
  · norm_num

noncomputable abbrev menu3 (z : Fin 3 → ℝ) (hz : ∀ s, -100 ≤ z s ∧ z s ≤ 200) : Contract Worlds.Gen3.world :=
  econ3 (Fin 3) Set.univ (wM z) (wM_bounds hz) (fun _ _ _ => 0) (fun l s b _ => wM z l s b)
    (fun _ _ _ => rfl) (fun _ _ _ _ => le_rfl)

theorem menu3_regulation (z : Fin 3 → ℝ) (hz : ∀ s, -100 ≤ z s ∧ z s ≤ 200) :
    Regulation (menu3 z hz) {1} 0 1 (fun _ => 0) 0 gC3 where
  market := fun s b hb => by
    rw [Finset.mem_singleton] at hb
    subst hb
    simp [wM]
  regulated := fun s b hb => by
    rw [Finset.mem_singleton] at hb
    subst hb
    simp [wM]
  outside := fun s b hb => by
    rw [Finset.mem_singleton] at hb
    simp [wM, hb]

theorem menu3_band (z : Fin 3 → ℝ) (hz : ∀ s, -100 ≤ z s ∧ z s ≤ 200) :
    (∑ s ∈ (menu3 z hz).states, (menu3 z hz).prob s) * 0 < ∑ s ∈ (menu3 z hz).states, (menu3 z hz).prob s * gC3 s ∧
      (∀ s, (menu3 z hz).bad s 2 → gC3 s < 0) ∧ BadMinority (menu3 z hz) := by
  refine ⟨?_, fun s hs => ?_, econ3_badMinority⟩
  · simp [gC3, Fin.sum_univ_three]
    norm_num
  · have h : s = 2 := (show (2 : Fin 3) = s from hs).symm
    subst h
    norm_num [gC3]

noncomputable def zS : Fin 3 → ℝ := fun s => if s = 2 then 0 else 3

theorem zS_bounds : ∀ s, -100 ≤ zS s ∧ zS s ≤ 200 := fun s => by
  unfold zS; split_ifs <;> norm_num

theorem menu3_counterexample :
    ¬ (menu3 zS zS_bounds).Superior 0 1 ∧ ¬ (menu3 zS zS_bounds).Superior 1 0 ∧
      ¬ (menu3 zS zS_bounds).Justified 0 ∧ ¬ (menu3 zS zS_bounds).Justified 1 ∧
        (menu3 zS zS_bounds).Justified 2 := by
  have hb := menu3_band zS zS_bounds
  have hs1 : gC3 2 < 0 := by norm_num [gC3]
  obtain ⟨h1, h2⟩ := Regulation.incomparable (menu3_regulation zS zS_bounds) ⟨1, Finset.mem_singleton_self 1⟩ hb.1 hs1
  have hle : ∀ l s b, (menu3 zS zS_bounds).welfare l s b ≤ (menu3 zS zS_bounds).welfare 2 s b := by
    intro l s b
    show wM zS l s b ≤ wM zS 2 s b
    fin_cases l <;> fin_cases s <;> fin_cases b <;> norm_num [wM, gC3, zS]
  have hpf : (menu3 zS zS_bounds).ParetoBetter 2 0 :=
    ⟨fun s b => hle 0 s b, 0, 1, by show wM zS 0 0 1 < wM zS 2 0 1; norm_num [wM, zS]⟩
  have hpr : (menu3 zS zS_bounds).ParetoBetter 2 1 :=
    ⟨fun s b => hle 1 s b, 0, 1, by show wM zS 1 0 1 < wM zS 2 0 1; norm_num [wM, zS, gC3]⟩
  obtain ⟨n0, n1⟩ := neither_justified_of_paretoBetter (Set.mem_univ 2) hpf hpr
  exact ⟨h1, h2, n0, n1, Set.mem_univ _, fun l _ => not_superior_of_le (hle l)⟩

noncomputable def zMix : Fin 3 → ℝ := fun s => gC3 s / 2

theorem zMix_bounds : ∀ s, -100 ≤ zMix s ∧ zMix s ≤ 200 := fun s => by
  unfold zMix gC3; split_ifs <;> norm_num

theorem menu3_mixture_both_justified :
    (menu3 zMix zMix_bounds).Justified 0 ∧ (menu3 zMix zMix_bounds).Justified 1 := by
  have hb := menu3_band zMix zMix_bounds
  have hs1 : gC3 2 < 0 := by norm_num [gC3]
  refine Regulation.both_justified_of_mixtures (menu3_regulation zMix zMix_bounds) ⟨1, Finset.mem_singleton_self 1⟩ hb.1 hs1
    (Set.mem_univ _) (Set.mem_univ _) fun l _ => ?_
  fin_cases l
  · exact ⟨1, zero_le_one, le_rfl, fun s b => by
      show wM zMix 0 s b ≤ 1 * wM zMix 0 s b + (1 - 1) * wM zMix 1 s b; norm_num⟩
  · exact ⟨0, le_rfl, zero_le_one, fun s b => by
      show wM zMix 1 s b ≤ 0 * wM zMix 0 s b + (1 - 0) * wM zMix 1 s b; norm_num⟩
  · refine ⟨1 / 2, by norm_num, by norm_num, fun s b => ?_⟩
    show wM zMix 2 s b ≤ 1 / 2 * wM zMix 0 s b + (1 - 1 / 2) * wM zMix 1 s b
    by_cases hb : b = 1
    · simp [wM, zMix, hb]
      linarith
    · simp [wM, hb]

theorem band3_of_pair : bandC3.Justified false ∧ bandC3.Justified true := by
  have hs1 : gC3 2 < 0 := by norm_num [gC3]
  refine Regulation.both_justified_of_pair bandC3_regulation ⟨1, Finset.mem_singleton_self 1⟩ ?_ hs1 ?_
  · simp [gC3, Fin.sum_univ_three]
    norm_num
  · ext l
    cases l <;> simp

end Models

end Lex.RegulationMenu
