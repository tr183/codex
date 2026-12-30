import Lex.LongRun
import Lex.GeneralTheorems
import Lex.Freedom
import Lex.BareAnyTwo

open Finset Filter

namespace Lex.BareHazard

open Contract Catastrophe LongRun BareAnyTwo

variable {W : World} {C : Contract W}

noncomputable def weight (C : Contract W) (T : ℕ) : ℝ := ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b

open Classical in

noncomputable def struck (C : Contract W) (E : C.State → W.Being → Prop) (T : ℕ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (if E s b then 1 else 0)

open Classical in

noncomputable def chanceOf (C : Contract W) (E : C.State → W.Being → Prop) (b : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * (if E s b then 1 else 0)

def TwoLevels (C : Contract W) (l : C.Law) (E : C.State → W.Being → Prop) (g w : ℝ) : Prop :=
  ∀ s b, (E s b → C.welfare l s b = w) ∧ (¬ E s b → C.welfare l s b = g)

variable {E : C.State → W.Being → Prop} {l l' : C.Law} {g w : ℝ}

theorem struck_eq (T : ℕ) : struck C E T = ∑ b ∈ W.upto T, C.chance b * chanceOf C E b := by
  unfold struck chanceOf
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem weight_eq (T : ℕ) : weight C T = ∑ b ∈ W.upto T, C.chance b * Contract.mass C := by
  unfold weight Contract.mass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem value_two (h : TwoLevels C l E g w) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l = weight C T * φ g - struck C E T * (φ g - φ w) := by
  classical
  unfold Contract.value weight struck
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hE : E s b
  · rw [(h s b).1 hE, ite_eq_left hE]; ring
  · rw [(h s b).2 hE, ite_eq_right hE]; ring

theorem value_same {z : ℝ} (h : ∀ s b, C.welfare l s b = z) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l = weight C T * φ z := by
  have h' : TwoLevels C l (fun _ _ => False) z z := fun s b => ⟨fun _ => h s b, fun _ => h s b⟩
  rw [value_two h']; ring

theorem borne_of_inside (h : TwoLevels C l E g w) (hin : ∀ s b, w ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ g) :
    Borne (C := C) (C.welfare l') (C.welfare l) := by
  intro s b s' b' h1 h2
  have e1 : C.welfare l s b = w := by
    by_cases hE : E s b
    · exact (h s b).1 hE
    · rw [(h s b).2 hE] at h1
      exact absurd h1 (not_lt.2 (hin s b).2)
  have e2 : C.welfare l s' b' = g := by
    by_cases hE : E s' b'
    · rw [(h s' b').1 hE] at h2
      exact absurd h2 (not_lt.2 (hin s' b').1)
    · exact (h s' b').2 hE
  rw [e1, e2]
  exact ⟨(hin s' b').1, (hin s b).2⟩

theorem prefers_at_iff_of_inside (h : TwoLevels C l E g w)
    (hin : ∀ s b, w ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ g) (T : ℕ) :
    (∀ φ, Chooser φ → C.value T φ l ≤ C.value T φ l') ↔ C.value T id l ≤ C.value T id l' :=
  ⟨fun hp => hp id chooser_id, fun hu _ hφ =>
    weak_at (p := C.prob) (fun s => (C.prob_pos s).le) (borne_of_inside h hin) T hu hφ⟩

theorem prefers_iff_of_inside (h : TwoLevels C l E g w)
    (hin : ∀ s b, w ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ g) :
    C.Prefers l' l ↔ ∀ᶠ T in atTop, C.value T id l ≤ C.value T id l' :=
  ⟨fun hp => hp.apply id chooser_id, fun hu =>
    hu.mono fun T hT φ hφ => (prefers_at_iff_of_inside h hin T).2 hT φ hφ⟩

theorem superior_iff_of_inside {k : ℝ} (h : TwoLevels C l E g w) (hk : w < k)
    (hin : ∀ s b, k ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ g) (hpos : ∃ s b, E s b) :
    C.Superior l' l ↔ ∀ᶠ T in atTop, C.value T id l ≤ C.value T id l' := by
  have hin' : ∀ s b, w ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ g := fun s b => ⟨hk.le.trans (hin s b).1, (hin s b).2⟩
  refine ⟨fun hs => (prefers_iff_of_inside h hin').1 hs.1, fun hu => ⟨(prefers_iff_of_inside h hin').2 hu,
    fun x => min x k, chooser_min k, ?_⟩⟩
  obtain ⟨s₀, b₀, h0⟩ := hpos
  filter_upwards [eventually_ge_atTop (W.gen b₀)] with T hT
  unfold Contract.value
  have hle : ∀ s b, C.prob s * C.chance b * min (C.welfare l s b) k ≤ C.prob s * C.chance b * min (C.welfare l' s b) k :=
    fun s b => mul_le_mul_of_nonneg_left (by rw [min_eq_right (hin s b).1]; exact min_le_right _ _) (C.weight_pos s b).le
  refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => hle s b) ⟨s₀, C.mem_states s₀, ?_⟩
  refine Finset.sum_lt_sum (fun b _ => hle s₀ b) ⟨b₀, W.mem_upto.2 hT, ?_⟩
  refine mul_lt_mul_of_pos_left ?_ (C.weight_pos s₀ b₀)
  show min (C.welfare l s₀ b₀) k < min (C.welfare l' s₀ b₀) k
  rw [(h s₀ b₀).1 h0, min_eq_left hk.le, min_eq_right (hin s₀ b₀).1]
  exact hk

theorem sure_at_iff {z : ℝ} (h : TwoLevels C l E g w) (hz : ∀ s b, C.welfare l' s b = z) (hwz : w ≤ z) (hzg : z ≤ g)
    (T : ℕ) : (∀ φ, Chooser φ → C.value T φ l ≤ C.value T φ l') ↔
      (g - z) * weight C T ≤ (g - w) * struck C E T := by
  rw [prefers_at_iff_of_inside h (fun s b => by rw [hz]; exact ⟨hwz, hzg⟩), value_two h, value_same hz]
  simp only [id]
  constructor <;> intro hh <;> linarith

theorem sure_superior_iff {z : ℝ} (h : TwoLevels C l E g w) (hz : ∀ s b, C.welfare l' s b = z) (hwz : w < z)
    (hzg : z ≤ g) (hpos : ∃ s b, E s b) :
    C.Superior l' l ↔ ∀ᶠ T in atTop, (g - z) * weight C T ≤ (g - w) * struck C E T := by
  rw [superior_iff_of_inside h hwz (fun s b => by rw [hz]; exact ⟨le_rfl, hzg⟩) hpos]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)
  rw [value_two h, value_same hz]
  simp only [id]
  constructor <;> intro hh <;> linarith

theorem hazard_not_justified {z : ℝ} (h : TwoLevels C l E g w) (hz : ∀ s b, C.welfare l' s b = z) (hwz : w < z)
    (hzg : z ≤ g) (hpos : ∃ s b, E s b) (hf : l' ∈ C.feasible)
    (hs : ∀ᶠ T in atTop, (g - z) * weight C T ≤ (g - w) * struck C E T) : ¬ C.Justified l :=
  fun hJ => hJ.2 l' hf ((sure_superior_iff h hz hwz hzg hpos).2 hs)

theorem hazard_justified_iff {z : ℝ} (h : TwoLevels C l E g w) (hz : ∀ s b, C.welfare l' s b = z) (hwz : w < z)
    (hzg : z ≤ g) (hpos : ∃ s b, E s b) (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible)
    (only : ∀ m ∈ C.feasible, m = l ∨ m = l') :
    C.Justified l ↔ ∃ᶠ T in atTop, (g - w) * struck C E T < (g - z) * weight C T := by
  rw [General.justified_iff_of_pair hf hf' only, sure_superior_iff h hz hwz hzg hpos, Filter.not_eventually]
  simp only [not_le]

theorem hazard_superior_iff {z : ℝ} (h : TwoLevels C l E g w) (hz : ∀ s b, C.welfare l' s b = z) (hzg : z < g)
    (hsafe : ∃ s b, ¬ E s b) (hpos : ∃ s b, E s b) : C.Superior l l' ↔ z ≤ w := by
  constructor
  · intro hs
    by_contra hwz
    push Not at hwz
    refine not_superior_of_lt (chooser_min z) ?_ hs
    obtain ⟨s₀, b₀, h0⟩ := hpos
    filter_upwards [eventually_ge_atTop (W.gen b₀)] with T hT
    unfold Contract.value
    have hle : ∀ s b, C.prob s * C.chance b * min (C.welfare l s b) z ≤
        C.prob s * C.chance b * min (C.welfare l' s b) z :=
      fun s b => mul_le_mul_of_nonneg_left (by rw [hz, min_self]; exact min_le_right _ _) (C.weight_pos s b).le
    refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => hle s b) ⟨s₀, C.mem_states s₀, ?_⟩
    refine Finset.sum_lt_sum (fun b _ => hle s₀ b) ⟨b₀, W.mem_upto.2 hT, ?_⟩
    refine mul_lt_mul_of_pos_left ?_ (C.weight_pos s₀ b₀)
    show min (C.welfare l s₀ b₀) z < min (C.welfare l' s₀ b₀) z
    rw [(h s₀ b₀).1 h0, hz, min_self, min_eq_left hwz.le]
    exact hwz
  · intro hzw
    obtain ⟨s, b, hsb⟩ := hsafe
    refine superior_of_paretoBetter ⟨fun s b => ?_, s, b, ?_⟩
    · by_cases hE : E s b
      · rw [hz, (h s b).1 hE]; exact hzw
      · rw [hz, (h s b).2 hE]; exact hzg.le
    · rw [hz, (h s b).2 hsb]; exact hzg

theorem struck_le_of_chance {Q : ℝ} (hQ : ∀ b, chanceOf C E b ≤ Q * Contract.mass C) (T : ℕ) :
    struck C E T ≤ Q * weight C T := by
  rw [struck_eq, weight_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have := mul_le_mul_of_nonneg_left (hQ b) (C.chance_pos b).le
  linarith

theorem weights_of_hazard (Z : Hazard C) (T : ℕ) :
    weight C T = Contract.mass C * mass (genW C) T ∧
      struck C (fun s b => Z.after s b = true) T = Contract.mass C * exposed (genW C) Z.q T := by
  constructor
  · rw [weight_eq, mass_genW, ← Finset.sum_mul, mul_comm]
  · have e : ∀ b, chanceOf C (fun s b => Z.after s b = true) b = Contract.mass C * Z.q (W.gen b) := fun b => by
      have h1 : chanceOf C (fun s b => Z.after s b = true) b =
          ∑ s ∈ C.states.filter (fun s => Z.after s b = true), C.prob s := by
        unfold chanceOf
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
      rw [h1, Z.uniform b]
      unfold Contract.mass
      ring
    rw [struck_eq, Finset.sum_congr rfl fun b _ => by rw [e b]]
    have h2 := sum_by_gen C Z.q T
    unfold exposed
    rw [← h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

theorem condition_of_recurs (Z : Hazard C) (hR : Recurs Z) (hF : C.Continues) {z : ℝ} (hwz : w < z) (hzg : z ≤ g) :
    ∀ᶠ T in atTop, (g - z) * weight C T < (g - w) * struck C (fun s b => Z.after s b = true) T := by
  have hgw : 0 < g - w := by linarith
  have hδ : 0 < (z - w) / (2 * (g - w)) := div_pos (by linarith) (by linarith)
  filter_upwards [safe_small (genW_nonneg C) (mass_tendsto hF) (LongRun.Hazard.q_nonneg Z) hR hδ,
    (mass_tendsto hF).eventually_gt_atTop 0] with T hT hM
  obtain ⟨e1, e2⟩ := weights_of_hazard Z T
  rw [e1, e2]
  have hs := Z.stateMass_pos
  have h1 : (g - w) * safe (genW C) Z.q T ≤ (z - w) / 2 * mass (genW C) T := by
    have := mul_le_mul_of_nonneg_left hT hgw.le
    have e : (g - w) * ((z - w) / (2 * (g - w)) * mass (genW C) T) = (z - w) / 2 * mass (genW C) T := by
      field_simp
    linarith
  have h2 : (g - z) * mass (genW C) T < (g - w) * exposed (genW C) Z.q T := by
    have := safe_add_exposed (genW C) Z.q T
    nlinarith [mul_pos (sub_pos.2 hwz) hM]
  calc (g - z) * (Contract.mass C * mass (genW C) T) = Contract.mass C * ((g - z) * mass (genW C) T) := by ring
    _ < Contract.mass C * ((g - w) * exposed (genW C) Z.q T) := mul_lt_mul_of_pos_left h2 hs
    _ = _ := by ring

theorem condition_of_span {a c : ℝ} {T₀ : ℕ} (h0 : a * weight C T₀ ≤ c * struck C E T₀)
    (hlate : ∀ b, T₀ < W.gen b → a * Contract.mass C ≤ c * chanceOf C E b) :
    ∀ T, T₀ ≤ T → a * weight C T ≤ c * struck C E T := by
  classical
  intro T hT
  have hsub : W.upto T₀ ⊆ W.upto T := fun b hb => W.mem_upto.2 ((W.mem_upto.1 hb).trans hT)
  have swap : ∀ S : ℕ, c * struck C E S - a * weight C S =
      ∑ b ∈ W.upto S, C.chance b * (c * chanceOf C E b - a * Contract.mass C) := fun S => by
    rw [struck_eq, weight_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h1 := swap T
  have h2 := swap T₀
  rw [← Finset.sum_sdiff hsub] at h1
  have h3 : 0 ≤ ∑ b ∈ W.upto T \ W.upto T₀, C.chance b * (c * chanceOf C E b - a * Contract.mass C) := by
    refine Finset.sum_nonneg fun b hb => mul_nonneg (C.chance_pos b).le ?_
    rw [Finset.mem_sdiff, W.mem_upto, W.mem_upto] at hb
    have := hlate b (by omega)
    linarith
  linarith

theorem guarded_superior {E' : C.State → W.Being → Prop} {gR gC : ℝ} (hR : TwoLevels C l E gR w)
    (hC : TwoLevels C l' E' gC w) (hw : w ≤ gC) (hg : gC ≤ gR)
    (hs : ∀ᶠ T in atTop, (gR - w) * (weight C T - struck C E T) < (gC - w) * (weight C T - struck C E' T)) :
    C.Superior l' l := by
  refine superior_of_util (borne_of_inside hR fun s b => ?_) (hs.mono fun T hT => ?_)
  · by_cases hE : E' s b
    · rw [(hC s b).1 hE]; exact ⟨le_rfl, hw.trans hg⟩
    · rw [(hC s b).2 hE]; exact ⟨hw, hg⟩
  · rw [value_two hR, value_two hC]
    simp only [id]
    linarith

theorem guarded_superior_of_more {E' : C.State → W.Being → Prop} {gR gC : ℝ} (hR : TwoLevels C l E gR w)
    (hC : TwoLevels C l' E' gC w) (hw : w ≤ gR) (hg : gR ≤ gC)
    (hfew : ∀ᶠ T in atTop, struck C E' T ≤ struck C E T)
    (hs : ∀ᶠ T in atTop, (gR - w) * (weight C T - struck C E T) < (gC - w) * (weight C T - struck C E' T)) :
    C.Superior l' l := by
  have hle : ∀ T, struck C E T ≤ weight C T := fun T => by
    unfold struck weight
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => ?_
    have h0 := (C.weight_pos s b).le
    split_ifs
    · simp
    · simpa using h0
  refine ⟨hfew.mono fun T hT φ hφ => ?_, id, chooser_id, hs.mono fun T hT => ?_⟩
  · rw [value_two hR T φ, value_two hC T φ]
    have h1 : φ w ≤ φ gR := hφ.1 hw
    have h2 : φ gR ≤ φ gC := hφ.1 hg
    nlinarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 ((hT.trans (hle T)))),
      mul_le_mul_of_nonneg_left hT (sub_nonneg.2 h1)]
  · rw [value_two hR T id, value_two hC T id]
    simp only [id]
    linarith

theorem guarded_of_recurs (Z : Hazard C) (hR : Recurs Z) (hF : C.Continues) {E' : C.State → W.Being → Prop}
    {gR gC Q : ℝ} (hw : w < gC) (hg : gC ≤ gR) (h0 : 0 ≤ Q) (h1 : Q < 1)
    (hQ : ∀ b, chanceOf C E' b ≤ Q * Contract.mass C) : ∀ᶠ T in atTop,
    (gR - w) * (weight C T - struck C (fun s b => Z.after s b = true) T) <
      (gC - w) * (weight C T - struck C E' T) := by
  have hz : w < w + (gC - w) * (1 - Q) := by nlinarith [mul_pos (sub_pos.2 hw) (sub_pos.2 h1)]
  have hz' : w + (gC - w) * (1 - Q) ≤ gR := by nlinarith [mul_nonneg (sub_pos.2 hw).le h0]
  filter_upwards [condition_of_recurs Z hR hF hz hz'] with T hT
  have h2 := mul_le_mul_of_nonneg_left (struck_le_of_chance hQ T) (sub_pos.2 hw).le
  nlinarith

theorem late_loss_superior {t a L : ℝ} {N T₀ : ℕ} (hL : 0 ≤ L) (hN : N ≤ T₀) (hfl : ∀ s b, t ≤ C.welfare l' s b)
    (hearly : ∀ b, W.gen b ≤ N → ∑ s ∈ C.states, C.prob s * (C.welfare l s b - t) ≤ a)
    (hlate : ∀ b, N < W.gen b → ∑ s ∈ C.states, C.prob s * (C.welfare l s b - t) ≤ -L)
    (hspan : a * ∑ b ∈ W.upto N, C.chance b < L * (∑ b ∈ W.upto T₀, C.chance b - ∑ b ∈ W.upto N, C.chance b)) :
    C.Superior l' l := by
  classical
  refine superior_of_floor hfl (eventually_atTop.2 ⟨T₀, fun T hT => ?_⟩)
  have hsub : W.upto N ⊆ W.upto T := fun b hb => W.mem_upto.2 ((W.mem_upto.1 hb).trans (hN.trans hT))
  have hsub' : W.upto T₀ ⊆ W.upto T := fun b hb => W.mem_upto.2 ((W.mem_upto.1 hb).trans hT)
  have e1 : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) =
      ∑ b ∈ W.upto T, C.chance b * ∑ s ∈ C.states, C.prob s * (C.welfare l s b - t) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hmono : ∑ b ∈ W.upto T₀, C.chance b ≤ ∑ b ∈ W.upto T, C.chance b :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub' fun b _ _ => (C.chance_pos b).le
  have h1 : ∑ b ∈ W.upto N, C.chance b * ∑ s ∈ C.states, C.prob s * (C.welfare l s b - t) ≤
      a * ∑ b ∈ W.upto N, C.chance b := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b hb => by
      rw [mul_comm a]; exact mul_le_mul_of_nonneg_left (hearly b (W.mem_upto.1 hb)) (C.chance_pos b).le
  have h2 : ∑ b ∈ W.upto T \ W.upto N, C.chance b * ∑ s ∈ C.states, C.prob s * (C.welfare l s b - t) ≤
      -L * ∑ b ∈ W.upto T \ W.upto N, C.chance b := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hgen : N < W.gen b := by
      rw [Finset.mem_sdiff, W.mem_upto, W.mem_upto] at hb; omega
    rw [mul_comm (-L)]
    exact mul_le_mul_of_nonneg_left (hlate b hgen) (C.chance_pos b).le
  have h3 := Finset.sum_sdiff hsub (f := C.chance)
  rw [e1, ← Finset.sum_sdiff hsub]
  have h4 := mul_le_mul_of_nonneg_left hmono hL
  nlinarith

theorem cap_superior_iff {gx wx gy wy : ℝ} (hx : TwoLevels C l E gx wx) (hy : TwoLevels C l' E gy wy)
    (hw : wx < wy) (hyh : wy ≤ gy) (hg : gy ≤ gx) (hpos : ∃ s b, E s b) :
    C.Superior l' l ↔ ∀ᶠ T in atTop,
      (gx - gy) * weight C T ≤ ((gx - wx) - (gy - wy)) * struck C E T := by
  rw [superior_iff_of_inside hx hw (fun s b => ?_) hpos]
  · refine Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)
    rw [value_two hx, value_two hy]
    simp only [id]
    constructor <;> intro hh <;> linarith
  · by_cases hE : E s b
    · rw [(hy s b).1 hE]; exact ⟨le_rfl, hyh.trans hg⟩
    · rw [(hy s b).2 hE]; exact ⟨hyh, hg⟩

theorem least_cap_only {grid : Finset ℝ} {law : ℝ → C.Law} {gain harm : ℝ → ℝ} {m : ℝ} (hm : m ∈ grid)
    (hfeas : ∀ l, l ∈ C.feasible ↔ ∃ x ∈ grid, l = law x)
    (hgives : ∀ x ∈ grid, TwoLevels C (law x) E (gain x) (gain x - harm x)) (hpos : ∃ s b, E s b)
    (hharm : 0 ≤ harm m) (hworse : ∀ x ∈ grid, x ≠ m → gain x - harm x < gain m - harm m)
    (hshare : ∀ x ∈ grid, x ≠ m → ∀ᶠ T in atTop, (gain x - gain m) * weight C T ≤ (harm x - harm m) * struck C E T)
    {x : ℝ} (hx : x ∈ grid) : C.Justified (law x) ↔ x = m := by
  have hmf : law m ∈ C.feasible := (hfeas _).2 ⟨m, hm, rfl⟩
  have key : ∀ y ∈ grid, y ≠ m → C.Superior (law m) (law y) := by
    intro y hy hne
    rcases le_total (gain m) (gain y) with hg | hg
    · refine (cap_superior_iff (hgives y hy) (hgives m hm) (hworse y hy hne) (by linarith) hg hpos).2 ?_
      refine (hshare y hy hne).mono fun T hT => ?_
      linarith
    · obtain ⟨s, b, hsb⟩ := hpos
      refine superior_of_paretoBetter ⟨fun s b => ?_, s, b, ?_⟩
      · by_cases hE : E s b
        · rw [(hgives y hy s b).1 hE, (hgives m hm s b).1 hE]; exact (hworse y hy hne).le
        · rw [(hgives y hy s b).2 hE, (hgives m hm s b).2 hE]; exact hg
      · rw [(hgives y hy s b).1 hsb, (hgives m hm s b).1 hsb]; exact hworse y hy hne
  constructor
  · intro hJ
    by_contra hne
    exact hJ.2 _ hmf (key x hx hne)
  · rintro rfl
    refine ⟨hmf, fun l' hl' hs => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (hfeas l').1 hl'
    by_cases hne : y = x
    · subst hne; exact superior_irrefl _ hs
    · exact superior_asymm (key y hy hne) hs

theorem prohibition_fails_step {I : Institutions C} {lP lV : C.Law} {z : ℝ} (hV : TwoLevels C lV E g w)
    (hP : ∀ s b, C.welfare lP s b = z) {b : W.Being} {x : W.Liberty} (hfree : ¬ C.free lP b x)
    (hlift : I.lift lP b x = lV) (hVf : lV ∈ C.feasible)
    (hs : ∀ᶠ T in atTop, (g - w) * struck C E T ≤ (g - z) * weight C T) :
    ¬ Contract.WeighedFreedomStrict C I.competent I.lift lP := by
  refine Bottlenecks.prohibition_fails_weighing_strict I hfree hlift hVf ?_
  filter_upwards [hs] with T hT
  rw [value_two hV T id, value_same hP T id]
  simp only [id]
  linarith

theorem prohibition_not_kept {I : Institutions C} (t : ℝ) {lP lV : C.Law} {z : ℝ} (hV : TwoLevels C lV E g w)
    (hP : ∀ s b, C.welfare lP s b = z) {b : W.Being} {x : W.Liberty} (hfree : ¬ C.free lP b x)
    (hlift : I.lift lP b x = lV) (hVf : lV ∈ C.feasible)
    (hs : ∀ᶠ T in atTop, (g - w) * struck C E T ≤ (g - z) * weight C T)
    (hpass : ∃ l' ∈ Contract.cascadeSuffering C, Contract.WeighedFreedomStrict C I.competent I.lift l') :
    lP ∉ Contract.Cascade C I t :=
  Bottlenecks.not_mem_cascade_strict I t (prohibition_fails_step hV hP hfree hlift hVf hs) hpass

theorem harm_exceeds_iff {h : ℝ} (hh : 0 < h) (R : ℝ) :
    (∀ᶠ T in atTop, R < h * ∑ b ∈ W.upto T, C.chance b) ↔ ∃ T, R < h * ∑ b ∈ W.upto T, C.chance b := by
  refine ⟨fun H => H.exists, fun ⟨T₀, h0⟩ => eventually_atTop.2 ⟨T₀, fun T hT => h0.trans_le ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (fun b hb => W.mem_upto.2 ((W.mem_upto.1 hb).trans hT)) fun b _ _ => (C.chance_pos b).le) hh.le

theorem harm_exceeds_all_iff {h : ℝ} (hh : 0 < h) :
    (∀ R, ∃ T, R < h * ∑ b ∈ W.upto T, C.chance b) ↔ C.Continues := by
  constructor
  · intro H
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [(harm_exceeds_iff (C := C) hh (h * M)).2 (H (h * M))] with T hT
    exact (lt_of_mul_lt_mul_left hT hh.le).le
  · intro H R
    obtain ⟨T, hT⟩ := (H.eventually_gt_atTop (R / h)).exists
    exact ⟨T, by rwa [div_lt_iff₀ hh, mul_comm] at hT⟩

namespace Models

open Freedom.Small

noncomputable def hitW : Bool → S4 → B3 → ℝ
  | true, _, _ => 9
  | false, s, b => if s.2 = 1 ∧ b ≠ 1 then 0 else 10

noncomputable abbrev hitM : Contract world3 := mk Bool Set.univ hitW (freeR 0)

def hit (s : S4) (b : B3) : Prop := s.2 = 1 ∧ b ≠ 1

theorem hit_two : TwoLevels hitM false hit 10 0 := fun s b =>
  ⟨fun h => by show hitW false s b = 0; exact ite_eq_left h, fun h => by show hitW false s b = 10; exact ite_eq_right h⟩

theorem hit_weight (T : ℕ) : weight hitM T = 20 := by
  have e : weight hitM T = hitM.value T (fun _ => 1) true := by
    unfold weight Contract.value
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e, value_mk]
  simp [V3]
  norm_num

theorem hit_struck (T : ℕ) : struck hitM hit T = 6 := by
  have h1 := value_two hit_two T (fun x => x)
  rw [hit_weight, value_mk] at h1
  have h2 : V3 (fun x => x) (hitW false) = 140 := by
    simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, hitW]
    norm_num
  rw [h2] at h1
  linarith

theorem superior_without_the_old_premises :
    hitM.Superior true false ∧ ¬ hitM.Justified false ∧ ¬ hitM.Continues ∧
      ¬ ∃ Z : Hazard hitM, ∀ s b, Z.after s b = true ↔ hit s b := by
  have hz : ∀ s b, hitM.welfare true s b = 9 := fun _ _ => rfl
  have hpos : ∃ s b, hit s b := ⟨((0 : Fin 2), (1 : Fin 2)), (0 : Fin 3), rfl, by decide⟩
  have hc : ∀ᶠ T in atTop, ((10 : ℝ) - 9) * weight hitM T ≤ (10 - 0) * struck hitM hit T :=
    Filter.Eventually.of_forall fun T => by rw [hit_weight, hit_struck]; norm_num
  refine ⟨(sure_superior_iff hit_two hz (by norm_num) (by norm_num) hpos).2 hc,
    hazard_not_justified hit_two hz (by norm_num) (by norm_num) hpos (Set.mem_univ _) hc, fun hF => ?_, ?_⟩
  · obtain ⟨T, hT⟩ := (hF.eventually_gt_atTop (∑ b ∈ (Finset.univ : Finset B3), chance3 b)).exists
    have e : ∑ b ∈ world3.upto T, hitM.chance b = ∑ b ∈ (Finset.univ : Finset B3), chance3 b := by rw [upto3]
    exact absurd hT (by rw [e]; exact lt_irrefl _)
  · rintro ⟨Z, hZ⟩
    have h0 := Z.uniform (0 : Fin 3)
    have h1 := Z.uniform (1 : Fin 3)
    have hg : world3.gen (0 : Fin 3) = world3.gen (1 : Fin 3) := rfl
    rw [hg, ← h1] at h0
    have e1 : hitM.states.filter (fun s => Z.after s (1 : Fin 3) = true) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun s _ h => ((hZ s 1).1 h).2 rfl
    rw [e1, Finset.sum_empty] at h0
    have h2 : 0 < ∑ s ∈ hitM.states.filter (fun s => Z.after s (0 : Fin 3) = true), hitM.prob s :=
      Finset.sum_pos (fun s _ => hitM.prob_pos s)
        ⟨((0 : Fin 2), (1 : Fin 2)), Finset.mem_filter.2 ⟨hitM.mem_states _, (hZ _ _).2 ⟨rfl, by decide⟩⟩⟩
    linarith

theorem hit_same : ∀ s b, hitM.welfare true s b = 9 := fun _ _ => rfl

example : hitM.Justified false ↔ ∃ᶠ T in atTop, ((10 : ℝ) - 0) * struck hitM hit T < (10 - 9) * weight hitM T :=
  hazard_justified_iff hit_two hit_same (by norm_num) (by norm_num)
    ⟨((0 : Fin 2), (1 : Fin 2)), (0 : Fin 3), rfl, by decide⟩ (Set.mem_univ _) (Set.mem_univ _)
    fun m _ => by cases m <;> simp

example : ¬ hitM.Superior false true := fun h => by
  have := (hazard_superior_iff hit_two hit_same (by norm_num)
    ⟨((0 : Fin 2), (0 : Fin 2)), (0 : Fin 3), fun h => absurd h.1 (by decide)⟩
    ⟨((0 : Fin 2), (1 : Fin 2)), (0 : Fin 3), rfl, by decide⟩).1 h
  norm_num at this

example : ∀ T, 0 ≤ T → ((10 : ℝ) - 9) * weight hitM T ≤ (10 - 0) * struck hitM hit T :=
  condition_of_span (by rw [hit_weight, hit_struck]; norm_num) fun b hb => absurd hb (by simp)

example : ∀ᶠ T in atTop, ((1 : ℝ) - 0) * (weight LongRun.Models.CR T -
      struck LongRun.Models.CR (fun s b => LongRun.Models.ZR.after s b = true) T) <
    (1 / 2 - 0) * (weight LongRun.Models.CR T - struck LongRun.Models.CR (fun _ _ => False) T) :=
  guarded_of_recurs (Q := 0) LongRun.Models.ZR LongRun.Models.qR_tendsto
    (LongRun.Models.continues_endless 0 (by norm_num) LongRun.Models.aftR) (by norm_num) (by norm_num) le_rfl one_pos
    fun b => by unfold chanceOf; simp

example : ∀ᶠ T in atTop, ((1 : ℝ) - 1 / 4) * weight LongRun.Models.CR T <
    (1 - 0) * struck LongRun.Models.CR (fun s b => LongRun.Models.ZR.after s b = true) T :=
  condition_of_recurs LongRun.Models.ZR LongRun.Models.qR_tendsto
    (LongRun.Models.continues_endless 0 (by norm_num) LongRun.Models.aftR) (by norm_num) (by norm_num)

example (T : ℕ) : struck hitM hit T ≤ 1 / 2 * weight hitM T :=
  struck_le_of_chance (fun b => by
    have e : chanceOf hitM hit b = ∑ s : S4, if s.2 = 1 ∧ b ≠ 1 then (1 : ℝ) else 0 := by
      unfold chanceOf
      refine Finset.sum_congr rfl fun s _ => ?_
      show (1 : ℝ) * _ = _
      by_cases h : hit s b
      · rw [ite_eq_left h, ite_eq_left (show s.2 = 1 ∧ b ≠ 1 from h), mul_one]
      · rw [ite_eq_right h, ite_eq_right (show ¬ (s.2 = 1 ∧ b ≠ 1) from h), mul_zero]
    have hm : Contract.mass hitM = 4 := by
      show ∑ _s : S4, (1 : ℝ) = 4
      simp
    rw [e, hm, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    fin_cases b <;> norm_num) T

noncomputable def capW : Bool → S4 → B3 → ℝ
  | true, s, b => if s.2 = 1 ∧ b ≠ 1 then 5 else 9
  | false, s, b => if s.2 = 1 ∧ b ≠ 1 then 0 else 10

noncomputable abbrev capM : Contract world3 := mk Bool Set.univ capW (freeR 0)

theorem cap_weights (T : ℕ) : weight capM T = 20 ∧ struck capM hit T = 6 := ⟨hit_weight T, hit_struck T⟩

example (x : ℝ) (hx : x ∈ ({1, 2} : Finset ℝ)) :
    capM.Justified (if x = 1 then true else false) ↔ x = 1 := by
  refine least_cap_only (C := capM) (E := hit) (grid := {1, 2}) (law := fun x => if x = 1 then true else false)
    (gain := fun x => if x = 1 then 9 else 10) (harm := fun x => if x = 1 then 4 else 10) (m := 1) (by simp)
    (fun l => ?_) (fun x _ s b => ?_) ⟨((0 : Fin 2), (1 : Fin 2)), (0 : Fin 3), rfl, by decide⟩ (by norm_num)
    (fun x _ h => by simp only [ite_eq_right h, ite_true]; norm_num) (fun x _ h => ?_) hx
  · refine ⟨fun _ => ?_, fun _ => Set.mem_univ _⟩
    cases l
    · exact ⟨2, by simp, by norm_num⟩
    · exact ⟨1, by simp, by simp⟩
  · by_cases h : x = 1
    · subst h
      simp only [ite_true]
      refine ⟨fun hE => ?_, fun hE => ?_⟩
      · show capW true s b = 9 - 4
        exact (ite_eq_left hE).trans (by norm_num)
      · show capW true s b = 9
        exact ite_eq_right hE
    · simp only [h, ite_false]
      refine ⟨fun hE => ?_, fun hE => ?_⟩
      · show capW false s b = 10 - 10
        exact (ite_eq_left hE).trans (by norm_num)
      · show capW false s b = 10
        exact ite_eq_right hE
  · refine Filter.Eventually.of_forall fun T => ?_
    rw [(cap_weights T).1, (cap_weights T).2]
    simp only [ite_eq_right h, ite_true]
    norm_num

example : capM.Superior true false := by
  refine (cap_superior_iff (E := hit) (gx := 10) (wx := 0) (gy := 9) (wy := 5) (fun s b => ?_) (fun s b => ?_)
    (by norm_num) (by norm_num) (by norm_num) ⟨((0 : Fin 2), (1 : Fin 2)), (0 : Fin 3), rfl, by decide⟩).2
    (Filter.Eventually.of_forall fun T => by rw [(cap_weights T).1, (cap_weights T).2]; norm_num)
  · exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  · exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

noncomputable def guardW : Bool → S4 → B3 → ℝ
  | true, s, b => if (s.1 = 1 ∧ s.2 = 1) ∧ b ≠ 1 then 0 else 9
  | false, s, b => if s.2 = 1 ∧ b ≠ 1 then 0 else 10

noncomputable abbrev guardM : Contract world3 := mk Bool Set.univ guardW (freeR 0)

def rareHit (s : S4) (b : B3) : Prop := (s.1 = 1 ∧ s.2 = 1) ∧ b ≠ 1

theorem guard_two : TwoLevels guardM true rareHit 9 0 := fun _ _ =>
  ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

theorem release_two : TwoLevels guardM false hit 10 0 := fun s b =>
  ⟨fun h => by show guardW false s b = 0; exact ite_eq_left h,
    fun h => by show guardW false s b = 10; exact ite_eq_right h⟩

theorem guard_struck (T : ℕ) : struck guardM rareHit T = 3 := by
  have h1 := value_two guard_two T (fun x => x)
  rw [show weight guardM T = 20 from hit_weight T, value_mk] at h1
  have h2 : V3 (fun x => x) (guardW true) = 153 := by
    simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, guardW]
    norm_num
  rw [h2] at h1
  linarith

example : guardM.Superior true false :=
  guarded_superior release_two guard_two (by norm_num) (by norm_num)
    (Filter.Eventually.of_forall fun T => by
      rw [show weight guardM T = 20 from hit_weight T, show struck guardM hit T = 6 from hit_struck T, guard_struck T]
      norm_num)

noncomputable def moreW : Bool → S4 → B3 → ℝ
  | true, s, b => if (s.1 = 1 ∧ s.2 = 1) ∧ b ≠ 1 then 0 else 11
  | false, s, b => if s.2 = 1 ∧ b ≠ 1 then 0 else 10

noncomputable abbrev moreM : Contract world3 := mk Bool Set.univ moreW (freeR 0)

theorem more_struck (T : ℕ) : struck moreM rareHit T = 3 := guard_struck T

example : moreM.Superior true false :=
  guarded_superior_of_more (E := hit) (E' := rareHit) (gR := 10) (gC := 11) (w := 0)
    (fun s b => ⟨fun h => by show moreW false s b = 0; exact ite_eq_left h,
      fun h => by show moreW false s b = 10; exact ite_eq_right h⟩)
    (fun s b => ⟨fun h => by show moreW true s b = 0; exact ite_eq_left h,
      fun h => by show moreW true s b = 11; exact ite_eq_right h⟩) (by norm_num) (by norm_num)
    (Filter.Eventually.of_forall fun T => by
      rw [more_struck T, show struck moreM hit T = 6 from hit_struck T]; norm_num)
    (Filter.Eventually.of_forall fun T => by
      rw [show weight moreM T = 20 from hit_weight T, show struck moreM hit T = 6 from hit_struck T, more_struck T]
      norm_num)

end Models

end Lex.BareHazard
