import Lex.Bottlenecks
import Lex.Finance
import Lex.MarketFailures

open Filter Finset

namespace Lex.CoreInstances

open Contract

theorem chooser_exp {a : ℝ} (ha : 0 ≤ a) (m : ℝ) : Chooser fun x => -Real.exp (a * (m - x)) := by
  refine ⟨fun x y hxy => ?_, ?_⟩
  · exact neg_le_neg (Real.exp_le_exp.2 (by nlinarith))
  · have h : ConvexOn ℝ Set.univ fun x => Real.exp (a * (m - x)) := by
      refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ => ?_⟩
      have key := convexOn_exp.2 (Set.mem_univ (a * (m - x))) (Set.mem_univ (a * (m - y))) hα hβ hαβ
      have e : a * (m - (α • x + β • y)) = α • (a * (m - x)) + β • (a * (m - y)) := by
        simp only [smul_eq_mul]
        linear_combination (-(a * m)) * hαβ
      simp only [e]
      exact key
    exact h.neg

variable {W : World} {C : Contract W}

section Band

variable {G : Finset W.Being} {lf lr : C.Law} {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ}

theorem Regulation.not_superior_of_capture (hR : Contract.Regulation C G lf lr base m y) (hG : G.Nonempty)
    {s0 : C.State} (hs0 : y s0 < m) : ¬ C.Superior lr lf := by
  have hd : 0 < m - y s0 := sub_pos.2 hs0
  have hp0 := C.prob_pos s0
  have hM : 0 < mass C := Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s0, C.mem_states s0⟩
  set a : ℝ := mass C / (C.prob s0 * (m - y s0)) with ha_def
  have ha : 0 < a := div_pos hM (mul_pos hp0 hd)
  set φ : ℝ → ℝ := fun x => -Real.exp (a * (m - x)) with hφ_def
  have hφ : Chooser φ := chooser_exp ha.le m

  have hkey : mass C < ∑ s ∈ C.states, C.prob s * Real.exp (a * (m - y s)) := by
    have h1 : C.prob s0 * Real.exp (a * (m - y s0)) ≤ ∑ s ∈ C.states, C.prob s * Real.exp (a * (m - y s)) :=
      Finset.single_le_sum (f := fun s => C.prob s * Real.exp (a * (m - y s)))
        (fun s _ => (mul_pos (C.prob_pos s) (Real.exp_pos _)).le) (C.mem_states s0)
    have h2 : C.prob s0 * (a * (m - y s0) + 1) ≤ C.prob s0 * Real.exp (a * (m - y s0)) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp0.le
    have h3 : C.prob s0 * (a * (m - y s0)) = mass C := by
      rw [ha_def]
      field_simp
    nlinarith
  have hin : ∀ b ∈ G, C.expect φ lr b < C.expect φ lf b := by
    intro b hb
    have e1 : C.expect φ lf b = -(Real.exp (-(a * base b)) * mass C) := by
      unfold Contract.expect mass
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hR.market s b hb, hφ_def]
      simp only
      rw [show a * (m - (base b + m)) = -(a * base b) by ring]
      ring
    have e2 : C.expect φ lr b =
        -(Real.exp (-(a * base b)) * ∑ s ∈ C.states, C.prob s * Real.exp (a * (m - y s))) := by
      unfold Contract.expect
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hR.regulated s b hb, hφ_def]
      simp only
      rw [show a * (m - (base b + y s)) = -(a * base b) + a * (m - y s) by ring, Real.exp_add]
      ring
    rw [e1, e2]
    exact neg_lt_neg (mul_lt_mul_of_pos_left hkey (Real.exp_pos _))
  have hall : ∀ b, C.expect φ lr b ≤ C.expect φ lf b := by
    intro b
    by_cases hb : b ∈ G
    · exact (hin b hb).le
    · unfold Contract.expect
      simp only [hR.outside _ b hb]
      exact le_rfl
  obtain ⟨b0, hb0⟩ := hG
  rintro ⟨hp, -⟩
  obtain ⟨T, hT, hT0⟩ := ((hp.apply φ hφ).and (eventually_ge_atTop (W.gen b0))).exists
  have key : C.value T φ lr < C.value T φ lf := by
    rw [Contract.value_eq, Contract.value_eq]
    exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hall b) (C.chance_pos b).le)
      ⟨b0, W.mem_upto.2 hT0, mul_lt_mul_of_pos_left (hin b0 hb0) (C.chance_pos b0)⟩
  exact absurd hT (not_le.2 key)

theorem Regulation.incomparable (hR : Contract.Regulation C G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s) {s0 : C.State} (hs0 : y s0 < m) :
    ¬ C.Superior lf lr ∧ ¬ C.Superior lr lf := by
  refine ⟨fun ⟨hp, _⟩ => ?_, Regulation.not_superior_of_capture hR hG hs0⟩
  obtain ⟨T, h1, h2⟩ := ((hp.apply id chooser_id).and (hR.utilitarian hG hgt)).exists
  exact absurd h1 (not_le.2 h2)

theorem Regulation.both_justified (hR : Contract.Regulation C G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s) {s0 : C.State} (hs0 : y s0 < m)
    (hlf : lf ∈ C.feasible) (hlr : lr ∈ C.feasible) (only : ∀ l ∈ C.feasible, l = lf ∨ l = lr) :
    C.Justified lf ∧ C.Justified lr := by
  obtain ⟨h1, h2⟩ := Regulation.incomparable hR hG hgt hs0
  refine ⟨⟨hlf, fun l hl hs => ?_⟩, ⟨hlr, fun l hl hs => ?_⟩⟩
  · rcases only l hl with rfl | rfl
    · exact superior_irrefl _ hs
    · exact h2 hs
  · rcases only l hl with rfl | rfl
    · exact h1 hs
    · exact superior_irrefl _ hs

theorem bandC3_not_superior : ¬ MarketFailures.Models.bandC3.Superior true false :=
  Regulation.not_superior_of_capture MarketFailures.Models.bandC3_regulation ⟨1, Finset.mem_singleton_self 1⟩
    (s0 := 2) (by norm_num [MarketFailures.Models.gC3])

end Band

section Weighing

open Classical

variable {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {G : Finset W.Being}
  {lf l : C.Law} {D Lb : ℝ}

theorem judged_diff (b : W.Being) (l' : C.Law) (T : ℕ) :
    C.valueP T id (C.judged compt l l' b) - C.value T id l =
      ∑ c ∈ W.upto T, C.chance c * ∑ s ∈ C.states, C.prob s * (C.judged compt l l' b s c - C.welfare l s c) := by
  have hv : C.value T id l = C.valueP T id (C.welfare l) := rfl
  rw [hv, valueP_id_eq, valueP_id_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

theorem judged_ne {l' : C.Law} {b c : W.Being} (hcb : c ≠ b) (s : C.State) :
    C.judged compt l l' b s c = C.welfare l' s c := by
  unfold Contract.judged
  rw [ite_eq_right fun h => hcb h.1]

theorem judged_self_bounds (l' : C.Law) (b : W.Being) (s : C.State) :
    C.welfare l' s b ≤ C.judged compt l l' b s b ∧
      C.judged compt l l' b s b - C.welfare l s b ≤ max (C.welfare l' s b - C.welfare l s b) 0 := by
  unfold Contract.judged
  by_cases hc : compt s b
  · rw [ite_eq_left ⟨rfl, hc⟩]
    refine ⟨le_max_left _ _, ?_⟩
    rcases le_total (C.welfare l' s b) (C.welfare l s b) with h | h
    · rw [max_eq_right h, sub_self]; exact le_max_right _ _
    · rw [max_eq_left h]; exact le_max_left _ _
  · rw [ite_eq_right fun h => hc h.2]
    exact ⟨le_rfl, le_max_left _ _⟩

theorem weighedFreedomStrict_of_gain
    (hlift : ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible → ∀ s c, C.welfare (lift l b x) s c = C.welfare lf s c)
    (hout : ∀ s c, c ∉ G → C.welfare l s c = C.welfare lf s c)
    (hgain : ∀ c ∈ G, ∑ s ∈ C.states, C.prob s * (C.welfare l s c - C.welfare lf s c) = D)
    (hloss : ∀ c ∈ G, ∑ s ∈ C.states, C.prob s * max (C.welfare lf s c - C.welfare l s c) 0 ≤ Lb)
    (hG : G.Nonempty) (hD : 0 < D) (hprot : ∀ b ∈ G, C.chance b * (Lb + D) < D * ∑ c ∈ G, C.chance c) :
    WeighedFreedomStrict C compt lift l := by
  intro b x hx hf
  have hl := hlift b x hx hf
  filter_upwards [eventually_ge_atTop (W.gen b),
    (Filter.eventually_all_finset G).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hTb hTG
  rw [← sub_neg, judged_diff]
  set δ : W.Being → ℝ := fun c =>
    ∑ s ∈ C.states, C.prob s * (C.judged compt l (lift l b x) b s c - C.welfare l s c) with hδ
  set ε : W.Being → ℝ := fun c => if c ∈ G then -D else 0 with hε
  have hne : ∀ c, c ≠ b → δ c = ε c := by
    intro c hcb
    simp only [hδ, hε, judged_ne hcb, hl]
    split_ifs with hc
    · rw [← hgain c hc, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    · exact Finset.sum_eq_zero fun s _ => by rw [hout s c hc]; ring
  have hbb : δ b ≤ ε b + if b ∈ G then Lb + D else 0 := by
    have h1 : δ b ≤ ∑ s ∈ C.states, C.prob s * max (C.welfare lf s b - C.welfare l s b) 0 := by
      refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
      have := (judged_self_bounds (compt := compt) (l := l) (lift l b x) b s).2
      rwa [hl] at this
    simp only [hε]
    split_ifs with hb
    · linarith [hloss b hb]
    · have h0 : ∑ s ∈ C.states, C.prob s * max (C.welfare lf s b - C.welfare l s b) 0 = 0 :=
        Finset.sum_eq_zero fun s _ => by rw [hout s b hb, sub_self, max_self, mul_zero]
      linarith
  have hU : b ∈ W.upto T := W.mem_upto.2 hTb
  have hsub : G ⊆ W.upto T := fun c hc => W.mem_upto.2 (hTG c hc)
  have hsplit : ∀ f : W.Being → ℝ, ∑ c ∈ W.upto T, C.chance c * f c =
      C.chance b * f b + ∑ c ∈ (W.upto T).erase b, C.chance c * f c :=
    fun f => (Finset.add_sum_erase _ _ hU).symm
  have hrest : ∑ c ∈ (W.upto T).erase b, C.chance c * δ c = ∑ c ∈ (W.upto T).erase b, C.chance c * ε c :=
    Finset.sum_congr rfl fun c hc => by rw [hne c (Finset.ne_of_mem_erase hc)]
  have hεsum : ∑ c ∈ W.upto T, C.chance c * ε c = -D * ∑ c ∈ G, C.chance c := by
    rw [Finset.mul_sum, ← Finset.sum_subset hsub fun c _ hc => by simp only [hε, ite_eq_right hc, mul_zero]]
    exact Finset.sum_congr rfl fun c hc => by simp only [hε, ite_eq_left hc]; ring
  have hχ : 0 < ∑ c ∈ G, C.chance c := Finset.sum_pos (fun c _ => C.chance_pos c) hG
  have hεb := hsplit ε
  rw [hεsum] at hεb
  rw [hsplit δ, hrest]
  have hcb := mul_le_mul_of_nonneg_left hbb (C.chance_pos b).le
  by_cases hb : b ∈ G
  · rw [ite_eq_left hb] at hcb
    have := hprot b hb
    nlinarith
  · rw [ite_eq_right hb] at hcb
    nlinarith

theorem not_weighedFreedomStrict_of_gain
    (hlift : ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible → ∀ s c, C.welfare (lift l b x) s c = C.welfare lf s c)
    (hout : ∀ s c, c ∉ G → C.welfare l s c = C.welfare lf s c)
    (hgain : ∀ c ∈ G, ∑ s ∈ C.states, C.prob s * (C.welfare l s c - C.welfare lf s c) = D) (hD : D ≤ 0)
    {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) :
    ¬ WeighedFreedomStrict C compt lift l := by
  intro h
  have hl := hlift b x hx hf
  obtain ⟨T, hT⟩ := (h b x hx hf).exists
  rw [← sub_neg, judged_diff] at hT
  refine absurd hT (not_lt.2 (Finset.sum_nonneg fun c _ => mul_nonneg (C.chance_pos c).le ?_))
  have hbase : 0 ≤ ∑ s ∈ C.states, C.prob s * (C.welfare lf s c - C.welfare l s c) := by
    by_cases hc : c ∈ G
    · have e : ∑ s ∈ C.states, C.prob s * (C.welfare lf s c - C.welfare l s c) = -D := by
        rw [← hgain c hc, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      linarith
    · exact (Finset.sum_eq_zero fun s _ => by rw [hout s c hc]; ring).ge
  by_cases hcb : c = b
  · subst hcb
    refine hbase.trans (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
    have := (judged_self_bounds (compt := compt) (l := l) (lift l c x) c s).1
    rw [hl] at this
    linarith
  · simp only [judged_ne hcb, hl]
    exact hbase

variable {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ} {lr : C.Law}

theorem Regulation.weighedFreedomStrict (hR : Contract.Regulation C G lf lr base m y) (hG : G.Nonempty)
    (hlift : ∀ b x, ¬ C.free lr b x → lift lr b x ∈ C.feasible →
      ∀ s c, C.welfare (lift lr b x) s c = C.welfare lf s c)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s)
    (hprot : ∀ b ∈ G, C.chance b * (∑ s ∈ C.states, C.prob s * max (m - y s) 0 +
      (∑ s ∈ C.states, C.prob s * y s - (∑ s ∈ C.states, C.prob s) * m)) <
      (∑ s ∈ C.states, C.prob s * y s - (∑ s ∈ C.states, C.prob s) * m) * ∑ c ∈ G, C.chance c) :
    WeighedFreedomStrict C compt lift lr := by
  refine weighedFreedomStrict_of_gain (lf := lf) (G := G) hlift (fun s c hc => hR.outside s c hc)
    (fun c hc => ?_) (fun c hc => le_of_eq ?_) hG (by linarith) hprot
  · simp only [hR.market _ c hc, hR.regulated _ c hc]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [hR.market s c hc, hR.regulated s c hc]
    congr 2
    ring

theorem Regulation.tie_fails_weighing (hR : Contract.Regulation C G lf lr base m y)
    (hlift : ∀ b x, ¬ C.free lr b x → lift lr b x ∈ C.feasible →
      ∀ s c, C.welfare (lift lr b x) s c = C.welfare lf s c)
    (hle : ∑ s ∈ C.states, C.prob s * y s ≤ (∑ s ∈ C.states, C.prob s) * m)
    {b : W.Being} {x : W.Liberty} (hx : ¬ C.free lr b x) (hf : lift lr b x ∈ C.feasible) :
    ¬ WeighedFreedomStrict C compt lift lr := by
  refine not_weighedFreedomStrict_of_gain (lf := lf) (G := G)
    (D := ∑ s ∈ C.states, C.prob s * y s - (∑ s ∈ C.states, C.prob s) * m) hlift
    (fun s c hc => hR.outside s c hc) (fun c hc => ?_) (by linarith) hx hf
  simp only [hR.market _ c hc, hR.regulated _ c hc]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

variable {lK lS : C.Law} {supervisor : W.Being} {κ Δ : ℝ} {caught : C.State → Prop}

theorem Supervision.gain (h : Finance.Supervision C G lK lS supervisor κ Δ caught) {c : W.Being} (hc : c ∈ G) :
    ∑ s ∈ C.states, C.prob s * (C.welfare lS s c - C.welfare lK s c) =
      (∑ s ∈ C.states with caught s, C.prob s) * Δ - κ * mass C := by
  have e : ∀ s, C.prob s * (C.welfare lS s c - C.welfare lK s c) =
      C.prob s * (if caught s then Δ else 0) - κ * C.prob s := fun s => by
    rw [h.supervised s c hc]; ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, sum_ite_prop, ← Finset.mul_sum]
  unfold mass
  ring

theorem Supervision.weighedFreedomStrict (h : Finance.Supervision C G lK lS supervisor κ Δ caught) (hG : G.Nonempty)
    (hlift : ∀ b x, ¬ C.free lS b x → lift lS b x ∈ C.feasible →
      ∀ s c, C.welfare (lift lS b x) s c = C.welfare lK s c)
    (hgt : κ * mass C < (∑ s ∈ C.states with caught s, C.prob s) * Δ)
    (hprot : ∀ b ∈ G, C.chance b * (∑ s ∈ C.states, C.prob s * max (κ - if caught s then Δ else 0) 0 +
      ((∑ s ∈ C.states with caught s, C.prob s) * Δ - κ * mass C)) <
      ((∑ s ∈ C.states with caught s, C.prob s) * Δ - κ * mass C) * ∑ c ∈ G, C.chance c) :
    WeighedFreedomStrict C compt lift lS := by
  refine weighedFreedomStrict_of_gain (lf := lK) (G := G) hlift (fun s c hc => h.outside s c hc)
    (fun c hc => Supervision.gain h hc) (fun c hc => le_of_eq ?_) hG (by linarith) hprot
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h.supervised s c hc]
  congr 2
  ring

theorem Supervision.tie_fails_weighing (h : Finance.Supervision C G lK lS supervisor κ Δ caught)
    (hlift : ∀ b x, ¬ C.free lS b x → lift lS b x ∈ C.feasible →
      ∀ s c, C.welfare (lift lS b x) s c = C.welfare lK s c)
    (hle : (∑ s ∈ C.states with caught s, C.prob s) * Δ ≤ κ * mass C)
    {b : W.Being} {x : W.Liberty} (hx : ¬ C.free lS b x) (hf : lift lS b x ∈ C.feasible) :
    ¬ WeighedFreedomStrict C compt lift lS :=
  not_weighedFreedomStrict_of_gain (lf := lK) (G := G) hlift (fun s c hc => h.outside s c hc)
    (fun c hc => Supervision.gain h hc) (by linarith) hx hf

end Weighing

section Sure

open Classical

theorem Exposure.mean_eq (E : Concentration.Exposure C) {l : C.Law} {g w : ℝ} (hl : E.Gives l g w) (b : W.Being) :
    (∑ t ∈ C.states, C.prob t * C.welfare l t b) / mass C = (1 - E.p) * g + E.p * w := by
  have hM := E.mass_pos
  have hsplit := Finset.sum_filter_add_sum_filter_not C.states (fun s => E.exposed s b)
    (fun s => C.prob s * C.welfare l s b)
  have hsplit' := Finset.sum_filter_add_sum_filter_not C.states (fun s => E.exposed s b) C.prob
  have h1 : ∑ s ∈ C.states.filter (fun s => E.exposed s b), C.prob s * C.welfare l s b =
      (∑ s ∈ C.states.filter (fun s => E.exposed s b), C.prob s) * w := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hl s b, ite_eq_left (Finset.mem_filter.1 hs).2]
  have h2 : ∑ s ∈ C.states.filter (fun s => ¬ E.exposed s b), C.prob s * C.welfare l s b =
      (∑ s ∈ C.states.filter (fun s => ¬ E.exposed s b), C.prob s) * g := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hl s b, ite_eq_right (Finset.mem_filter.1 hs).2]
  have hu : ∑ s ∈ C.states.filter (fun s => E.exposed s b), C.prob s = E.p * mass C := E.uniform b
  have hnot : ∑ s ∈ C.states.filter (fun s => ¬ E.exposed s b), C.prob s = (1 - E.p) * mass C := by
    have : mass C = ∑ s ∈ C.states, C.prob s := rfl
    linarith
  rw [div_eq_iff hM.ne', ← hsplit, h1, h2, hu, hnot]
  ring

theorem Exposure.sure_superior (E : Concentration.Exposure C) {l l' : C.Law} {g w : ℝ} (hl : E.Gives l g w)
    (hl' : ∀ s b, C.welfare l' s b = (1 - E.p) * g + E.p * w) (hp0 : 0 < E.p) (hp1 : E.p < 1) (hwg : w < g) :
    C.Superior l' l := by
  obtain ⟨s0⟩ := E.inhabited
  obtain ⟨b0, -⟩ := C.some_bad s0

  have hex : ∃ s, E.exposed s b0 := by
    by_contra hno
    push Not at hno
    have h0 : ∑ s ∈ C.states.filter (fun s => E.exposed s b0), C.prob s = 0 := by
      rw [Finset.filter_false_of_mem fun s _ => hno s, Finset.sum_empty]
    have := E.uniform b0
    have hM := E.mass_pos
    have hm : mass C = ∑ s ∈ C.states, C.prob s := rfl
    rw [← hm, h0] at this
    nlinarith
  obtain ⟨s1, hs1⟩ := hex
  refine superior_of_fullInsurance (fun s b => by rw [hl' s b, Exposure.mean_eq E hl b]) (s0 := s1) (b0 := b0) ?_
  rw [hl s1 b0, ite_eq_left hs1, hl' s1 b0]
  nlinarith

theorem control_superior_at_tie (E : Concentration.Exposure C) {lL lX : C.Law} {v H c : ℝ}
    (hL : E.Gives lL v (v - H)) (hX : ∀ s b, C.welfare lX s b = v - c) (htie : c = E.p * H) (hH : 0 < H)
    (hp0 : 0 < E.p) (hp1 : E.p < 1) (hXf : lX ∈ C.feasible) :
    C.Superior lX lL ∧ ¬ C.Justified lL := by
  have hs : C.Superior lX lL :=
    Exposure.sure_superior E hL (fun s b => by rw [hX s b, htie]; ring) hp0 hp1 (by linarith)
  exact ⟨hs, fun hj => hj.2 lX hXf hs⟩

theorem prohibition_superior_at_tie (E : Concentration.Exposure C) {lP lV : C.Law} {v V H c : ℝ}
    (hP : ∀ s b, C.welfare lP s b = v - V) (hV : E.Gives lV (v - c) (v - H)) (hVH : V < H)
    (htie : (1 - E.p) * c + E.p * H = V) (hp0 : 0 < E.p) (hPf : lP ∈ C.feasible) :
    C.Superior lP lV ∧ ¬ C.Justified lV := by
  have hp1 : E.p < 1 := by
    by_contra h
    have h1 : E.p = 1 := le_antisymm E.p_mem.2 (not_lt.1 h)
    rw [h1] at htie
    linarith
  have hcH : c < H := by
    by_contra h
    push Not at h
    nlinarith
  have hs : C.Superior lP lV :=
    Exposure.sure_superior E hV (fun s b => by rw [hP s b]; linear_combination htie) hp0 hp1 (by linarith)
  exact ⟨hs, fun hj => hj.2 lP hPf hs⟩

theorem modelA_tie :
    (Bottlenecks.Models.CA (1 / 2) (by norm_num)).Superior false true ∧
      ¬ (Bottlenecks.Models.CA (1 / 2) (by norm_num)).Justified true :=
  control_superior_at_tie (Bottlenecks.Models.EA (1 / 2) (by norm_num)) (Bottlenecks.Models.gives_A _ _)
    (Bottlenecks.Models.control_A _ _) (show (1 / 2 : ℝ) = 1 / 2 * 1 by norm_num) one_pos
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num) (Set.mem_univ _)

end Sure

section Chain

open Classical

theorem expect_le_of_between {l l' : C.Law} {b : W.Being} {u v : ℝ} (huv : u ≤ v)
    (hl : ∀ s, C.welfare l s b = u ∨ C.welfare l s b = v) (hl' : ∀ s, u ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ v)
    (hmean : ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ ∑ s ∈ C.states, C.prob s * C.welfare l' s b)
    {φ : ℝ → ℝ} (hφ : Chooser φ) : C.expect φ l b ≤ C.expect φ l' b := by
  rcases eq_or_lt_of_le huv with he | hlt
  · have h1 : ∀ s, C.welfare l s b = u := fun s => by rcases hl s with h | h <;> [exact h; rw [h, he]]
    have h2 : ∀ s, C.welfare l' s b = u := fun s =>
      le_antisymm (by rw [he]; exact (hl' s).2) (hl' s).1
    unfold Contract.expect
    simp only [h1, h2]
    exact le_rfl
  · have hd : 0 < v - u := sub_pos.2 hlt
    have hk : 0 ≤ φ v - φ u := sub_nonneg.2 (hφ.1 huv)

    set L : ℝ → ℝ := fun t => (v - u) * φ u + (t - u) * (φ v - φ u) with hL
    have hbelow : ∀ s, L (C.welfare l' s b) ≤ (v - u) * φ (C.welfare l' s b) := by
      intro s
      have := Contract.chord hφ.2 (hl' s).1 (hl' s).2
      simp only [hL]
      linarith
    have hon : ∀ s, L (C.welfare l s b) = (v - u) * φ (C.welfare l s b) := by
      intro s
      rcases hl s with h | h <;> rw [h] <;> simp only [hL] <;> ring
    have hlin : ∀ f : C.State → ℝ, ∑ s ∈ C.states, C.prob s * L (f s) =
        (v - u) * φ u * mass C + (φ v - φ u) * (∑ s ∈ C.states, C.prob s * f s) -
          (φ v - φ u) * u * mass C := by
      intro f
      simp only [hL]
      unfold mass
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    have key : (v - u) * C.expect φ l b ≤ (v - u) * C.expect φ l' b := by
      unfold Contract.expect
      rw [Finset.mul_sum, Finset.mul_sum]
      calc ∑ s ∈ C.states, (v - u) * (C.prob s * φ (C.welfare l s b))
          = ∑ s ∈ C.states, C.prob s * L (C.welfare l s b) :=
            Finset.sum_congr rfl fun s _ => by rw [hon s]; ring
        _ ≤ ∑ s ∈ C.states, C.prob s * L (C.welfare l' s b) := by
            rw [hlin (fun s => C.welfare l s b), hlin (fun s => C.welfare l' s b)]
            linarith [mul_le_mul_of_nonneg_left hmean hk]
        _ ≤ ∑ s ∈ C.states, (v - u) * (C.prob s * φ (C.welfare l' s b)) :=
            Finset.sum_le_sum fun s _ => by
              have := mul_le_mul_of_nonneg_left (hbelow s) (C.prob_pos s).le
              linarith
    exact le_of_mul_le_mul_left key hd

noncomputable def failed (K x : ℕ → ℝ) (n : ℕ) : ℝ := (((Finset.range (n + 1)).filter (Finance.Fails K x)).card : ℝ)

structure Chain (C : Contract W) (G : Finset W.Being) (lU lE : C.Law) (fail : C.State → Prop) (g gE lam : ℝ)
    (K xU xE : ℕ → ℝ) (n : ℕ) : Prop where
  unlimited : ∀ s b, b ∈ G → C.welfare lU s b = g - (if fail s then lam * failed K xU n else 0)
  limited : ∀ s b, b ∈ G → C.welfare lE s b = gE - (if fail s then lam * failed K xE n else 0)
  outside : ∀ s b, b ∉ G → C.welfare lE s b = C.welfare lU s b
  spreads : ∀ i, K (i + 1) < xU i
  within : xE 0 ≤ K 1

variable {G : Finset W.Being} {lU lE : C.Law} {fail : C.State → Prop} {g gE lam : ℝ} {K xU xE : ℕ → ℝ} {n : ℕ}

theorem Chain.failed_unlimited (h : Chain C G lU lE fail g gE lam K xU xE n) : failed K xU n = n + 1 := by
  unfold failed
  rw [(Finance.failures_count n).1 h.spreads]
  push_cast
  ring

theorem Chain.failed_limited (h : Chain C G lU lE fail g gE lam K xU xE n) : failed K xE n = 1 := by
  unfold failed
  rw [(Finance.failures_count n).2 h.within]
  norm_num

theorem Chain.systemic (h : Chain C G lU lE fail g gE lam K xU xE n) (hlam : 0 ≤ lam) :
    Finance.Systemic C G lU lE fail g 0 (lam * (n + 1)) (gE - lam) where
  big := fun s b hb => by rw [h.unlimited s b hb, h.failed_unlimited]; ring
  capped := fun s b hb => by
    rw [h.limited s b hb, h.failed_limited]
    split_ifs <;> linarith
  outside := h.outside

theorem Chain.superior (h : Chain C G lU lE fail g gE lam K xU xE n) (hlam : 0 ≤ lam) (hgE : gE ≤ g)
    (hcost : g - gE ≤ lam * n)
    (hmean : mass C * (g - gE) < (∑ s ∈ C.states with fail s, C.prob s) * (lam * n)) (hG : G.Nonempty)
    (hlE : lE ∈ C.feasible) : C.Superior lE lU ∧ ¬ C.Justified lU := by
  have eU : ∀ s b, b ∈ G → C.welfare lU s b = g - (if fail s then lam * (n + 1) else 0) := fun s b hb => by
    rw [h.unlimited s b hb, h.failed_unlimited]
  have eE : ∀ s b, b ∈ G → C.welfare lE s b = gE - (if fail s then lam else 0) := fun s b hb => by
    rw [h.limited s b hb, h.failed_limited, mul_one]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmeanU : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lU s b =
      mass C * g - (∑ s ∈ C.states with fail s, C.prob s) * (lam * (n + 1)) := fun b hb => by
    have e : ∀ s, C.prob s * C.welfare lU s b = C.prob s * g - C.prob s * (if fail s then lam * (n + 1) else 0) :=
      fun s => by rw [eU s b hb]; ring
    rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, sum_ite_prop, ← Finset.sum_mul]
    unfold mass
    ring
  have hmeanE : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lE s b =
      mass C * gE - (∑ s ∈ C.states with fail s, C.prob s) * lam := fun b hb => by
    have e : ∀ s, C.prob s * C.welfare lE s b = C.prob s * gE - C.prob s * (if fail s then lam else 0) :=
      fun s => by rw [eE s b hb]; ring
    rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, sum_ite_prop, ← Finset.sum_mul]
    unfold mass
    ring
  have hlt : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lU s b < ∑ s ∈ C.states, C.prob s * C.welfare lE s b :=
    fun b hb => by rw [hmeanU b hb, hmeanE b hb]; nlinarith
  have hs : C.Superior lE lU := by
    refine superior_of_group h.outside (fun φ hφ b hb => ?_) ?_
    · refine expect_le_of_between (u := g - lam * (n + 1)) (v := g) (by nlinarith) (fun s => ?_) (fun s => ?_)
        (hlt b hb).le hφ
      · rw [eU s b hb]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr (by ring)
      · rw [eE s b hb]
        split_ifs
        · constructor <;> nlinarith
        · constructor <;> linarith
    · obtain ⟨b, hb⟩ := hG
      exact ⟨b, hb, by rw [Finance.expect_id, Finance.expect_id]; exact hlt b hb⟩
  exact ⟨hs, fun hj => hj.2 lE hlE hs⟩

end Chain

end Lex.CoreInstances
