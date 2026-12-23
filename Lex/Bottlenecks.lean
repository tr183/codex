import Lex.Axioms
import Lex.Concentration
import Lex.Catastrophe
import Lex.Torts

open Finset

namespace Lex.Bottlenecks

open Concentration (lv)
open Contract (Continues)
open Catastrophe (Hazard Accumulates genW genW_nonneg sum_by_gen mass_genW)

theorem lv_same (φ : ℝ → ℝ) (p x : ℝ) : lv φ p x x = φ x := by
  unfold Concentration.lv; ring

theorem lv_le_sure {φ : ℝ → ℝ} (hφ : Chooser φ) {p g w x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : (1 - p) * g + p * w ≤ x) : lv φ p g w ≤ φ x := by
  have key := hφ.2.2 (Set.mem_univ g) (Set.mem_univ w) (sub_nonneg.2 hp1) hp0 (by ring)
  simp only [smul_eq_mul] at key
  unfold Concentration.lv
  exact key.trans (hφ.1 hx)

theorem lv_anti_p {φ : ℝ → ℝ} {p p' g w : ℝ} (hpp : p ≤ p') (hwg : φ w ≤ φ g) : lv φ p' g w ≤ lv φ p g w := by
  unfold Concentration.lv
  nlinarith [mul_nonneg (sub_nonneg.2 hpp) (sub_nonneg.2 hwg)]

theorem lv_le_of_within₂ {φ : ℝ → ℝ} (hφ : Chooser φ) {p p' u v a b : ℝ} (hq0 : 0 ≤ p') (hq1 : p' ≤ 1) (ha : u ≤ a) (ha' : a ≤ v) (hb : u ≤ b) (hb' : b ≤ v)
    (hm : (1 - p) * v + p * u ≤ (1 - p') * a + p' * b) : lv φ p v u ≤ lv φ p' a b := by
  unfold Concentration.lv
  rcases eq_or_lt_of_le (ha.trans ha') with h | h
  · have h1 : a = u := le_antisymm (by rw [h]; exact ha') ha
    have h2 : b = u := le_antisymm (by rw [h]; exact hb') hb
    rw [h1, h2, ← h]
    linarith
  · have hd : 0 < v - u := sub_pos.2 h
    have ca := Contract.chord hφ.2 ha ha'
    have cb := Contract.chord hφ.2 hb hb'
    have hgm : φ u ≤ φ v := hφ.1 h.le
    have key : (v - u) * ((1 - p) * φ v + p * φ u) ≤ (v - u) * ((1 - p') * φ a + p' * φ b) := by
      nlinarith [mul_le_mul_of_nonneg_left ca (sub_nonneg.2 hq1), mul_le_mul_of_nonneg_left cb hq0,
        mul_nonneg (sub_nonneg.2 hgm) (sub_nonneg.2 hm)]
    exact le_of_mul_le_mul_left key hd

theorem weighted_le_sure {φ : ℝ → ℝ} (hφ : Chooser φ) {P M g w x : ℝ} (hP : 0 ≤ P) (hPM : P ≤ M) (hM : 0 < M)
    (hx : (M - P) * g + P * w ≤ M * x) : (M - P) * φ g + P * φ w ≤ M * φ x := by
  have hp0 : 0 ≤ P / M := div_nonneg hP hM.le
  have hp1 : P / M ≤ 1 := (div_le_one hM).2 hPM
  have hmean : (1 - P / M) * g + P / M * w ≤ x := by
    have e : (1 - P / M) * g + P / M * w = ((M - P) * g + P * w) / M := by field_simp
    rw [e, div_le_iff₀ hM]
    linarith
  have h := lv_le_sure hφ hp0 hp1 hmean
  unfold Concentration.lv at h
  have e : (M - P) * φ g + P * φ w = M * ((1 - P / M) * φ g + P / M * φ w) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h hM.le

section Bridge

variable {W : World} {C : Contract W}

theorem gives_sure (E : Concentration.Exposure C) {l : C.Law} {x : ℝ} (h : ∀ s b, C.welfare l s b = x) :
    E.Gives l x x :=
  fun s b => by rw [h s b, ite_self]

theorem gives_of (E : Concentration.Exposure C) {l : C.Law} {g w : ℝ}
    (h1 : ∀ s b, E.exposed s b → C.welfare l s b = w) (h0 : ∀ s b, ¬ E.exposed s b → C.welfare l s b = g) :
    E.Gives l g w := by
  intro s b
  by_cases hs : E.exposed s b
  · rw [ite_eq_left hs]; exact h1 s b hs
  · rw [ite_eq_right hs]; exact h0 s b hs

theorem prefers_iff₂ (E E' : Concentration.Exposure C) {l l' : C.Law} {g w g' w' : ℝ} (hl : E.Gives l g w)
    (hl' : E'.Gives l' g' w') : C.Prefers l l' ↔ ∀ φ, Chooser φ → lv φ E'.p g' w' ≤ lv φ E.p g w :=
  General.prefers_iff_of_scaled E.eventually_weight_pos
    (Filter.Eventually.of_forall fun T φ _ => by rw [E'.value_eq hl', E.value_eq hl]; ring)

theorem strict_iff₂ (E E' : Concentration.Exposure C) {l l' : C.Law} {g w g' w' : ℝ} (hl : E.Gives l g w)
    (hl' : E'.Gives l' g' w') (φ : ℝ → ℝ) :
    (∀ᶠ T in Filter.atTop, C.value T φ l' < C.value T φ l) ↔ lv φ E'.p g' w' < lv φ E.p g w :=
  General.eventually_lt_iff_of_scaled E.eventually_weight_pos
    (Filter.Eventually.of_forall fun T => by rw [E'.value_eq hl', E.value_eq hl]; ring)

theorem superior_iff₂ (E E' : Concentration.Exposure C) {l l' : C.Law} {g w g' w' : ℝ} (hl : E.Gives l g w)
    (hl' : E'.Gives l' g' w') :
    C.Superior l l' ↔ (∀ φ, Chooser φ → lv φ E'.p g' w' ≤ lv φ E.p g w) ∧
      ∃ φ, Chooser φ ∧ lv φ E'.p g' w' < lv φ E.p g w :=
  General.superior_iff_of_scaled E.eventually_weight_pos
    (Filter.Eventually.of_forall fun T φ _ => by rw [E'.value_eq hl', E.value_eq hl]; ring)

theorem not_superior_of_lv_lt (E E' : Concentration.Exposure C) {l l' : C.Law} {g w g' w' : ℝ}
    (hl : E.Gives l g w) (hl' : E'.Gives l' g' w') {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : lv φ E.p g w < lv φ E'.p g' w') : ¬ C.Superior l l' := fun hs =>
  absurd (((superior_iff₂ E E' hl hl').1 hs).1 φ hφ) (not_le.2 h)

theorem value_common {l : C.Law} {f : C.State → ℝ} (h : ∀ s b, C.welfare l s b = f s) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l = (∑ b ∈ W.upto T, C.chance b) * ∑ s ∈ C.states, C.prob s * φ (f s) := by
  unfold Contract.value
  simp only [h]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

end Bridge

def recover (θ D A : ℝ) : ℝ := θ * min D A

theorem recover_le {θ D A : ℝ} (hθ : 0 ≤ θ) : recover θ D A ≤ θ * A :=
  mul_le_mul_of_nonneg_left (min_le_right D A) hθ

theorem undeterred {θ A m : ℝ} (hθ : 0 ≤ θ) (hm : θ * A < m) (D : ℝ) : recover θ D A < m :=
  (recover_le hθ).trans_lt hm

theorem deters_iff {θ A m : ℝ} (hθ : 0 ≤ θ) : (∃ D, m ≤ recover θ D A) ↔ m ≤ θ * A :=
  ⟨fun ⟨_, h⟩ => h.trans (recover_le hθ), fun h => ⟨A, by rw [recover, min_self]; exact h⟩⟩

theorem deters_all_iff {θ A H : ℝ} (hθ : 0 ≤ θ) (hH : 0 ≤ H) :
    (∃ D, ∀ m, 0 ≤ m → m ≤ H → m ≤ recover θ D A) ↔ H ≤ θ * A := by
  constructor
  · rintro ⟨D, h⟩
    exact (h H hH le_rfl).trans (recover_le hθ)
  · intro h
    exact ⟨A, fun m _ hm => by rw [recover, min_self]; exact hm.trans h⟩

theorem unrecoverable {m : ℝ} (hm : 0 < m) (D A : ℝ) : recover 0 D A < m := by
  rw [recover, zero_mul]; exact hm

theorem malice_bound_needed :
    ∃ θ A H m : ℝ, 0 ≤ θ ∧ 0 ≤ H ∧ H ≤ θ * A ∧ H < m ∧ ∀ D, recover θ D A < m :=
  ⟨1, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    fun D => undeterred (by norm_num) (by norm_num) D⟩

section Incentives

variable {W : World} {C : Contract W}

theorem undeterred_acts {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {misuse abstain : C.Action} {θ D A m : ℝ}
    (hpay : C.payoffIf l s b misuse = C.payoffIf l s b abstain + (m - recover θ D A))
    (hθ : 0 ≤ θ) (hm : θ * A < m) : C.act l s b ≠ abstain := by
  intro hact
  have h1 := C.self_interest l s b hb hs misuse
  rw [hact, hpay] at h1
  have := undeterred hθ hm D
  linarith

end Incentives

section Liability

variable {W : World} {C : Contract W}

theorem ordinary_liability_superior {lL lX : C.Law} {v : ℝ} (hL : ∀ s b, C.welfare lL s b = v)
    (hX : ∀ s b, C.welfare lX s b ≤ v) (hc : ∃ s b, C.welfare lX s b < v) : C.Superior lL lX := by
  refine Contract.superior_of_paretoBetter ⟨fun s b => (hX s b).trans (hL s b).ge, ?_⟩
  obtain ⟨s, b, h⟩ := hc
  exact ⟨s, b, by rw [hL s b]; exact h⟩

theorem ordinary_control_rejected {lL lX : C.Law} {v : ℝ} (hL : ∀ s b, C.welfare lL s b = v)
    (hX : ∀ s b, C.welfare lX s b ≤ v) (hc : ∃ s b, C.welfare lX s b < v) (hLf : lL ∈ C.feasible) :
    ¬ C.Justified lX :=
  fun hJ => hJ.2 lL hLf (ordinary_liability_superior hL hX hc)

theorem perfect_control (E : Concentration.Exposure C) {lL lX : C.Law} {v H c : ℝ}
    (hL : E.Gives lL v (v - H)) (hX : ∀ s b, C.welfare lX s b = v - c) (hLf : lL ∈ C.feasible)
    (hXf : lX ∈ C.feasible) (hH : 0 ≤ H) (hc : 0 ≤ c) :
    (c < E.p * H → C.Superior lX lL ∧ ¬ C.Justified lL) ∧ (H < c → ¬ C.Justified lX) ∧
    ((∀ l ∈ C.feasible, l = lL ∨ l = lX) → 0 < E.p → E.p * H < c → c < H →
      C.Justified lL ∧ C.Justified lX) := by
  have hX' := gives_sure E hX
  obtain ⟨hp0, hp1⟩ := E.p_mem
  have hpH : E.p * H ≤ H := by nlinarith
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_, fun only hp h1 h2 => ?_⟩
  · rw [superior_iff₂ E E hX' hL]
    refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · rw [lv_same]
      exact lv_le_sure hφ hp0 hp1 (by nlinarith)
    · simp only [Concentration.lv, id]
      nlinarith
  · exact E.not_justified_riskier hL hX' hXf (by linarith) (by linarith) le_rfl (by nlinarith)
  · exact E.not_justified_dominated hL hX' hLf (by linarith) (by linarith)
      (by simp only [Concentration.lv, id]; nlinarith)
  · exact E.justified_both hL hX' hLf hXf only hp le_rfl (by linarith)
      (by simp only [Concentration.lv, id]; nlinarith)

theorem boundary_iff {p v H c θ A m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c) :
    (∀ φ, Chooser φ → lv φ p v (if m ≤ θ * A then v else v - H) ≤ φ (v - c)) ↔
      (θ * A < m ∧ c ≤ p * H) := by
  constructor
  · intro h
    have hid := h id chooser_id
    by_cases hm : m ≤ θ * A
    · rw [ite_eq_left hm] at hid
      simp only [Concentration.lv, id] at hid
      exfalso
      nlinarith
    · rw [ite_eq_right hm] at hid
      simp only [Concentration.lv, id] at hid
      exact ⟨not_le.1 hm, by nlinarith⟩
  · rintro ⟨hm, hcp⟩ φ hφ
    rw [ite_eq_right (not_le.2 hm)]
    exact lv_le_sure hφ hp0 hp1 (by nlinarith)

theorem boundary (E : Concentration.Exposure C) {lL lX : C.Law} {v H c θ A m : ℝ}
    (hL : E.Gives lL v (if m ≤ θ * A then v else v - H)) (hX : ∀ s b, C.welfare lX s b = v - c) (hc : 0 < c) :
    C.Prefers lX lL ↔ (θ * A < m ∧ c ≤ E.p * H) := by
  rw [prefers_iff₂ E E (gives_sure E hX) hL]
  simp only [lv_same]
  exact boundary_iff E.p_mem.1 E.p_mem.2 hc

theorem leaky_control_superior (E E' : Concentration.Exposure C) {lL lX : C.Law} {v H c : ℝ}
    (hL : E.Gives lL v (v - H)) (hX : E'.Gives lX (v - c) (v - H)) (hc0 : 0 ≤ c) (hcH : c ≤ H)
    (hm : (1 - E'.p) * c < (E.p - E'.p) * H) : C.Superior lX lL := by
  obtain ⟨hp0, hp1⟩ := E.p_mem
  obtain ⟨hq0, hq1⟩ := E'.p_mem
  rw [superior_iff₂ E' E hX hL]
  refine ⟨fun φ hφ => lv_le_of_within₂ hφ hq0 hq1 (by linarith) (by linarith) le_rfl (by linarith)
    (by nlinarith), id, chooser_id, ?_⟩
  simp only [Concentration.lv, id]
  nlinarith

theorem regressive_maximin_objects (E E' : Concentration.Exposure C) {lL lX : C.Law} {v H c : ℝ}
    (hL : E.Gives lL v (v - H)) (hX : E'.Gives lX (v - c) (v - c - H)) (hH : 0 ≤ H) (hc : 0 < c)
    (hp' : 0 < E'.p) : ¬ C.Superior lX lL := by
  refine not_superior_of_lv_lt E' E hX hL (chooser_min (v - H)) ?_
  obtain ⟨hq0, hq1⟩ := E'.p_mem
  show (1 - E'.p) * min (v - c) (v - H) + E'.p * min (v - c - H) (v - H) <
    (1 - E.p) * min v (v - H) + E.p * min (v - H) (v - H)
  rw [min_eq_right (by linarith : v - H ≤ v), min_self, min_eq_left (by linarith : v - c - H ≤ v - H)]
  have h4 := mul_le_mul_of_nonneg_left (min_le_right (v - c) (v - H)) (sub_nonneg.2 hq1)
  nlinarith [mul_pos hp' hc]

theorem regressive_util_iff {p p' v H c : ℝ} :
    lv id p v (v - H) < lv id p' (v - c) (v - c - H) ↔ c < (p - p') * H := by
  simp only [Concentration.lv, id]
  constructor <;> intro h <;> nlinarith

end Liability

section Generations

theorem sum_lv {ι : Type*} (P : Finset ι) (w q : ι → ℝ) (φ : ℝ → ℝ) (g v : ℝ) :
    ∑ i ∈ P, w i * lv φ (q i) g v = (∑ i ∈ P, w i * (1 - q i)) * φ g + (∑ i ∈ P, w i * q i) * φ v :=
  Catastrophe.sum_lv P w q φ g v

end Generations

section GenBridge

variable {W : World} {C : Contract W}

theorem being_value_after (Z : Hazard C) {l : C.Law} {b : W.Being} {g w : ℝ}
    (h : ∀ s, C.welfare l s b = if Z.after s b then w else g) (φ : ℝ → ℝ) :
    ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) = Contract.mass C * lv φ (Z.q (W.gen b)) g w := by
  have hsplit := Finset.sum_filter_add_sum_filter_not C.states (fun s => Z.after s b = true)
    (fun s => C.prob s * φ (C.welfare l s b))
  have hsplit' := Finset.sum_filter_add_sum_filter_not C.states (fun s => Z.after s b = true) C.prob
  have h1 : ∑ s ∈ C.states.filter (fun s => Z.after s b = true), C.prob s * φ (C.welfare l s b) =
      (∑ s ∈ C.states.filter (fun s => Z.after s b = true), C.prob s) * φ w := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [h s, ite_eq_left (Finset.mem_filter.1 hs).2]
  have h2 : ∑ s ∈ C.states.filter (fun s => ¬ Z.after s b = true), C.prob s * φ (C.welfare l s b) =
      (∑ s ∈ C.states.filter (fun s => ¬ Z.after s b = true), C.prob s) * φ g := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [h s, ite_eq_right (Finset.mem_filter.1 hs).2]
  have hu := Z.uniform b
  have hnot : ∑ s ∈ C.states.filter (fun s => ¬ Z.after s b = true), C.prob s =
      (1 - Z.q (W.gen b)) * Contract.mass C := by
    unfold Contract.mass
    linarith
  rw [← hsplit, h1, h2, hu, hnot]
  unfold Concentration.lv Contract.mass
  ring

theorem value_after (Z : Hazard C) {l : C.Law} {g w : ℝ}
    (h : ∀ s b, C.welfare l s b = if Z.after s b then w else g) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l = Contract.mass C *
      (Catastrophe.safe (genW C) Z.q T * φ g + Catastrophe.exposed (genW C) Z.q T * φ w) := by
  unfold Contract.value
  rw [Finset.sum_comm]
  have hs := sum_by_gen C (fun n => lv φ (Z.q n) g w) T
  calc ∑ b ∈ W.upto T, ∑ s ∈ C.states, C.prob s * C.chance b * φ (C.welfare l s b)
      = ∑ b ∈ W.upto T, Contract.mass C * (C.chance b * lv φ (Z.q (W.gen b)) g w) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        calc ∑ s ∈ C.states, C.prob s * C.chance b * φ (C.welfare l s b)
            = C.chance b * ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ => by ring
          _ = _ := by rw [being_value_after Z (fun s => h s b) φ]; ring
    _ = Contract.mass C * ∑ n ∈ range (T + 1), genW C n * lv φ (Z.q n) g w := by
        rw [← Finset.mul_sum, hs]
    _ = _ := by rw [sum_lv]; rfl

theorem value_after_const (Z : Hazard C) {p : ℝ} (hR : ∀ b, Z.q (W.gen b) = p) {l : C.Law} {g w : ℝ}
    (h : ∀ s b, C.welfare l s b = if Z.after s b then w else g) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l = Contract.mass C * (∑ b ∈ W.upto T, C.chance b) * lv φ p g w := by
  unfold Contract.value
  rw [Finset.sum_comm]
  calc ∑ b ∈ W.upto T, ∑ s ∈ C.states, C.prob s * C.chance b * φ (C.welfare l s b)
      = ∑ b ∈ W.upto T, Contract.mass C * C.chance b * lv φ p g w := by
        refine Finset.sum_congr rfl fun b _ => ?_
        calc ∑ s ∈ C.states, C.prob s * C.chance b * φ (C.welfare l s b)
            = C.chance b * ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ => by ring
          _ = _ := by rw [being_value_after Z (fun s => h s b) φ, hR b]; ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

theorem catastrophe_exceeds (hF : Continues C) {h : ℝ} (hh : 0 < h) (R : ℝ) :
    ∀ᶠ T in Filter.atTop, R < h * ∑ b ∈ W.upto T, C.chance b := by
  filter_upwards [hF.eventually_gt_atTop (R / h)] with T hT
  rw [div_lt_iff₀ hh] at hT
  linarith

theorem control_superior_longrun (Z : Hazard C) {p : ℝ} (hA : Accumulates Z p) (hF : Continues C)
    {lL lX : C.Law} {v H c : ℝ} (hL : ∀ s b, C.welfare lL s b = if Z.after s b then v - H else v)
    (hX : ∀ s b, C.welfare lX s b = v - c) (hc0 : 0 ≤ c) (hcH : c < H) : C.Superior lX lL := by
  have hX' : ∀ s b, C.welfare lX s b = if Z.after s b then v - c else v - c := fun s b => by
    rw [hX, ite_self]
  have hW : Filter.Tendsto (Catastrophe.mass (genW C)) Filter.atTop Filter.atTop := by
    have e : Catastrophe.mass (genW C) = fun T => ∑ b ∈ W.upto T, C.chance b := funext (mass_genW C)
    rw [e]; exact hF
  have hs : 0 < Contract.mass C := Z.stateMass_pos
  have hq1 : ∀ n, Z.q n ≤ 1 := fun n => (Z.q_mem n).2
  have hsmall : ∀ ε > 0, ∀ᶠ T in Filter.atTop,
      Catastrophe.safe (genW C) Z.q T ≤ ε * Catastrophe.mass (genW C) T :=
    fun ε hε => Catastrophe.safe_small (genW_nonneg C) hW hA.p_pos hA.p_le hA.bound hε
  refine ⟨?_, id, chooser_id, ?_⟩
  · filter_upwards [Catastrophe.eventually_prefers_uniform (Catastrophe.safe_add_exposed _ _)
      (Catastrophe.safe_add_exposed _ _) (Catastrophe.safe_nonneg (genW_nonneg C) hq1)
      (Catastrophe.safe_nonneg (genW_nonneg C) hq1) hsmall (by linarith : v - H ≤ v) (le_refl (v - c))
      (by linarith : v - H < v - c)] with T hT φ hφ
    rw [value_after Z hL, value_after Z hX']
    exact mul_le_mul_of_nonneg_left (hT φ hφ) hs.le
  · filter_upwards [Catastrophe.eventually_strict monotone_id (Catastrophe.safe_add_exposed _ _)
      (Catastrophe.safe_add_exposed _ _) (Catastrophe.safe_nonneg (genW_nonneg C) hq1) hsmall
      (hW.eventually_gt_atTop 0) (by linarith : v - H ≤ v)
      (le_refl (v - c)) (by simp only [id]; linarith : id (v - H) < id (v - c))] with T hT
    rw [value_after Z hL, value_after Z hX']
    exact mul_lt_mul_of_pos_left hT hs

theorem reversible_not_superior (Z : Hazard C) {p : ℝ} (hR : ∀ b, Z.q (W.gen b) = p) {lL lX : C.Law}
    {v H c : ℝ} (hL : ∀ s b, C.welfare lL s b = if Z.after s b then v - H else v)
    (hX : ∀ s b, C.welfare lX s b = v - c) (hc : p * H < c) : ¬ C.Superior lX lL := by
  have hX' : ∀ s b, C.welfare lX s b = if Z.after s b then v - c else v - c := fun s b => by
    rw [hX, ite_self]
  rintro ⟨hpref, -⟩
  obtain ⟨s⟩ := Z.inhabited
  obtain ⟨b₀, -⟩ := C.some_bad s
  obtain ⟨T, hT, hT0⟩ := ((hpref.apply id chooser_id).and (Filter.eventually_ge_atTop (W.gen b₀))).exists
  rw [value_after_const Z hR hL, value_after_const Z hR hX'] at hT
  have hw : 0 < ∑ b ∈ W.upto T, C.chance b :=
    Finset.sum_pos (fun b _ => C.chance_pos b) ⟨b₀, W.mem_upto.2 hT0⟩
  have hpos : 0 < Contract.mass C * ∑ b ∈ W.upto T, C.chance b := mul_pos Z.stateMass_pos hw
  have := le_of_mul_le_mul_left hT hpos
  simp only [Concentration.lv, id] at this
  nlinarith

end GenBridge

section Generality

variable {W : World} {C : Contract W}

theorem no_targeting (ctrl : W.Being → Prop) {b : W.Being} (hb : W.actor b) : ¬ ∀ s, (ctrl b ↔ C.bad s b) := by
  intro h
  obtain ⟨⟨s₁, h₁⟩, ⟨s₂, h₂⟩⟩ := C.bad_possible b hb
  exact h₂ ((h s₂).1 ((h s₁).2 h₁))

theorem general_of_reaches_bad {ctrl : W.Being → Prop} (h : ∀ s b, C.bad s b → ctrl b) {b : W.Being}
    (hb : W.actor b) : ctrl b := by
  obtain ⟨s, hs⟩ := (C.bad_possible b hb).1
  exact h s b hs

theorem exemption_leaks (hE : C.EqualBadChance) {x y : W.Being} (hx : W.actor x) (hy : W.actor y) :
    0 < Contract.pBad C x ∧ Contract.pBad C x = Contract.pBad C y :=
  ⟨Contract.pBad_pos hx, hE x y hx hy⟩

end Generality

noncomputable def leak (d : ℝ → ℝ) (e B m : ℝ) : ℝ := e + (1 - e) * (1 - d (B / m))

theorem bottleneck_leaks_less {d : ℝ → ℝ} (hd : Monotone d) (hd0 : ∀ x, 0 ≤ d x)
    {eB eU B k n : ℝ} (he : eB ≤ eU) (heU : eU ≤ 1) (hB : 0 ≤ B) (hk : 0 < k) (hkn : k ≤ n) :
    leak d eB B k ≤ leak d eU B n := by
  have hdiv : B / n ≤ B / k := div_le_div_of_nonneg_left hB hk hkn
  have h1 := hd hdiv
  have h2 := hd0 (B / n)
  unfold leak
  nlinarith [mul_nonneg (sub_nonneg.2 he) h2, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - eB) (sub_nonneg.2 h1)]

theorem bottleneck_cheaper {k n κ : ℝ} (hκ : 0 < κ) (hkn : k < n) : k * κ < n * κ :=
  mul_lt_mul_of_pos_right hkn hκ

section BottleneckVeil

variable {W : World} {C : Contract W}

theorem superior_of_fosd (E E' : Concentration.Exposure C) {l l' : C.Law} {g w g' w' : ℝ}
    (hl : E.Gives l g w) (hl' : E'.Gives l' g' w') (hg : g' ≤ g) (hw : w' ≤ w) (hwg : w ≤ g)
    (hp : E.p ≤ E'.p) (hu : lv id E'.p g' w' < lv id E.p g w) : C.Superior l l' := by
  rw [superior_iff₂ E E' hl hl']
  exact ⟨fun φ hφ => (Concentration.lv_mono hφ.1 E'.p_mem.1 E'.p_mem.2 hg hw).trans (lv_anti_p hp (hφ.1 hwg)),
    id, chooser_id, hu⟩

theorem bottleneck_superior (EB EU : Concentration.Exposure C) {lB lU : C.Law} {v H cB cU : ℝ}
    (hB : EB.Gives lB (v - cB) (v - cB - H)) (hU : EU.Gives lU (v - cU) (v - cU - H)) (hH : 0 ≤ H)
    (hc : cB ≤ cU) (hp : EB.p ≤ EU.p) (hs : cB < cU ∨ (EB.p < EU.p ∧ 0 < H)) : C.Superior lB lU := by
  refine superior_of_fosd EB EU hB hU (by linarith) (by linarith) (by linarith) hp ?_
  simp only [Concentration.lv, id]
  rcases hs with h | ⟨h, hH'⟩
  · nlinarith [mul_le_mul_of_nonneg_right hp hH]
  · nlinarith [mul_lt_mul_of_pos_right h hH']

end BottleneckVeil

theorem check_gain_indep (p H : ℝ) : (p - p ^ 2) * H = p * (1 - p) * H := by ring

theorem check_same_holder (p H : ℝ) : (p - p) * H = 0 := by ring

theorem check_gain_anti {p q q' H : ℝ} (hH : 0 ≤ H) (hq : q ≤ q') : (p - q') * H ≤ (p - q) * H := by
  nlinarith

theorem bottleneck_verifies_more {k n κ p H : ℝ} (hκ : 0 ≤ κ) (hkn : k ≤ n) (h : n * κ < p * (1 - p) * H) :
    k * κ < p * (1 - p) * H :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right hkn hκ) h

theorem bottleneck_verifies_strictly_more {k n κ p : ℝ} (hκ : 0 < κ) (hkn : k < n) (hp : 0 < p) (hp1 : p < 1) :
    ∃ H, k * κ < p * (1 - p) * H ∧ ¬ n * κ < p * (1 - p) * H := by
  have hq : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have e : p * (1 - p) * (n * κ / (p * (1 - p))) = n * κ := by field_simp
  exact ⟨n * κ / (p * (1 - p)), by rw [e]; exact mul_lt_mul_of_pos_right hkn hκ, by rw [e]; exact lt_irrefl _⟩

theorem split_operators {h : ℝ → ℝ} (hT : StrictMonoOn (fun x => h x / x) (Set.Ioc 0 1)) {k k' : ℕ}
    (hk : 0 < k) (hkk : k < k') {p : ℝ} (hp : 0 < p) :
    (k' : ℝ) * (p * h (1 / k')) < k * (p * h (1 / k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlt : (1 : ℝ) / k' < 1 / k := one_div_lt_one_div_of_lt hk0 (by exact_mod_cast hkk)
  have hmem : ∀ m : ℕ, 0 < m → (1 : ℝ) / m ∈ Set.Ioc 0 1 := fun m hm => by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact ⟨div_pos one_pos (by linarith), (div_le_one (by linarith)).2 h1⟩
  have key := hT (hmem k' (hk.trans hkk)) (hmem k hk) hlt
  simp only [one_div, div_inv_eq_mul] at key ⊢
  nlinarith [mul_lt_mul_of_pos_left key hp]

theorem linear_harm_split (a p : ℝ) {k : ℕ} (hk : 0 < k) : (k : ℝ) * (p * (a * (1 / k))) = p * a := by
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

theorem quadratic_harm_tplus : StrictMonoOn (fun x : ℝ => x ^ 2 / x) (Set.Ioc 0 1) := by
  intro a ha b hb hab
  have e : ∀ y : ℝ, 0 < y → y ^ 2 / y = y := fun y hy => by field_simp
  show a ^ 2 / a < b ^ 2 / b
  rw [e a ha.1, e b hb.1]
  exact hab

section VerifierVeil

variable {W : World} {C : Contract W}

theorem verifier_superior (E₁ E₂ : Concentration.Exposure C) {l₁ l₂ : C.Law} {v H c π p : ℝ}
    (h₁ : E₁.Gives l₁ v (v - H)) (h₂ : E₂.Gives l₂ (v - c) (v - H)) (hp₁ : E₁.p = π * p)
    (hp₂ : E₂.p = π * p ^ 2) (hc0 : 0 ≤ c) (hcH : c ≤ H) (hw : (1 - E₂.p) * c < π * (p * (1 - p)) * H) :
    C.Superior l₂ l₁ := by
  refine leaky_control_superior E₁ E₂ h₁ h₂ hc0 hcH ?_
  have : (E₁.p - E₂.p) * H = π * (p * (1 - p)) * H := by rw [hp₁, hp₂]; ring
  linarith

theorem same_holder_superior (E₁ E₂ : Concentration.Exposure C) {l₁ l₂ : C.Law} {v H c : ℝ}
    (h₁ : E₁.Gives l₁ v (v - H)) (h₂ : E₂.Gives l₂ (v - c) (v - H)) (hp : E₂.p = E₁.p) (hc : 0 < c)
    (hp1 : E₁.p < 1) : C.Superior l₁ l₂ := by
  rw [superior_iff₂ E₁ E₂ h₁ h₂, hp]
  refine ⟨fun φ hφ => Concentration.lv_mono hφ.1 E₁.p_mem.1 E₁.p_mem.2 (by linarith) le_rfl, id, chooser_id, ?_⟩
  simp only [Concentration.lv, id]
  nlinarith [mul_pos (sub_pos.2 hp1) hc]

end VerifierVeil

section Proportion

variable {W : World} {C : Contract W}

theorem verification_paretoBetter {lP lV : C.Law} {v V c : ℝ} (hP : ∀ s b, C.welfare lP s b = v - V)
    (hV : ∀ s b, C.welfare lV s b = v - c) (hc : c < V) (hs : Nonempty C.State) : C.ParetoBetter lV lP := by
  refine ⟨fun s b => by rw [hP, hV]; linarith, ?_⟩
  obtain ⟨s⟩ := hs
  obtain ⟨b, -⟩ := C.some_bad s
  exact ⟨s, b, by rw [hP, hV]; linarith⟩

theorem prohibition_unnecessary {lP lV : C.Law} {v V c : ℝ} (hP : ∀ s b, C.welfare lP s b = v - V)
    (hV : ∀ s b, C.welfare lV s b = v - c) (hc : c < V) (hs : Nonempty C.State) (hVf : lV ∈ C.feasible) :
    ¬ C.Efficient lP ∧ ¬ C.Justified lP :=
  ⟨fun h => h ⟨lV, hVf, verification_paretoBetter hP hV hc hs⟩,
    fun hJ => hJ.efficient ⟨lV, hVf, verification_paretoBetter hP hV hc hs⟩⟩

theorem verification_every_chooser (E : Concentration.Exposure C) {lP lV : C.Law} {v V H c : ℝ}
    (hP : ∀ s b, C.welfare lP s b = v - V) (hV : E.Gives lV (v - c) (v - H)) (hHV : H ≤ V) (hcV : c ≤ V)
    (hu : (1 - E.p) * c + E.p * H < V) : C.Superior lV lP := by
  rw [superior_iff₂ E E hV (gives_sure E hP)]
  refine ⟨fun φ hφ => Concentration.lv_mono hφ.1 E.p_mem.1 E.p_mem.2 (by linarith) (by linarith), id,
    chooser_id, ?_⟩
  simp only [Concentration.lv, id]
  nlinarith

theorem prohibition_maximin (E : Concentration.Exposure C) {lP lV : C.Law} {v V H c : ℝ}
    (hP : ∀ s b, C.welfare lP s b = v - V) (hV : E.Gives lV (v - c) (v - H)) (hVH : V < H) (hp : 0 < E.p) :
    ¬ C.Superior lV lP := by
  refine not_superior_of_lv_lt E E hV (gives_sure E hP) (chooser_min (v - V)) ?_
  show (1 - E.p) * min (v - c) (v - V) + E.p * min (v - H) (v - V) <
    (1 - E.p) * min (v - V) (v - V) + E.p * min (v - V) (v - V)
  rw [min_self, min_eq_left (by linarith : v - H ≤ v - V)]
  have h4 := mul_le_mul_of_nonneg_left (min_le_right (v - c) (v - V)) (sub_nonneg.2 E.p_mem.2)
  nlinarith [mul_lt_mul_of_pos_left (by linarith : v - H < v - V) hp]

theorem verification_prohibition_open (E : Concentration.Exposure C) {lP lV : C.Law} {v V H c : ℝ}
    (hP : ∀ s b, C.welfare lP s b = v - V) (hV : E.Gives lV (v - c) (v - H)) (hPf : lP ∈ C.feasible)
    (hVf : lV ∈ C.feasible) (only : ∀ l ∈ C.feasible, l = lP ∨ l = lV) (hVH : V < H) (hp : 0 < E.p)
    (hu : (1 - E.p) * c + E.p * H < V) : C.Justified lP ∧ C.Justified lV := by
  have hP' := gives_sure E hP
  constructor
  · refine ⟨hPf, fun l hl hs => ?_⟩
    rcases only l hl with rfl | rfl
    · exact Contract.superior_irrefl _ hs
    · exact prohibition_maximin E hP hV hVH hp hs
  · refine ⟨hVf, fun l hl hs => ?_⟩
    rcases only l hl with rfl | rfl
    · exact not_superior_of_lv_lt E E hP' hV chooser_id (by simp only [Concentration.lv, id]; nlinarith) hs
    · exact Contract.superior_irrefl _ hs

theorem detects_enough_iff {π δ H V c : ℝ} (hπH : 0 < π * H) :
    c + π * (1 - δ) * H ≤ V ↔ 1 - (V - c) / (π * H) ≤ δ := by
  have e : 1 - (V - c) / (π * H) ≤ δ ↔ (1 - δ) * (π * H) ≤ V - c := by
    rw [← le_div_iff₀ hπH]
    constructor <;> intro h <;> linarith
  rw [e]
  constructor <;> intro h <;> nlinarith

theorem value_le_judged (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) (T : ℕ) :
    C.value T id l' ≤ Contract.valueP C T id (Contract.judged C compt l l' b) := by
  unfold Contract.value Contract.valueP
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left ?_ (Contract.weight_pos s c).le
  unfold Contract.judged
  dsimp only [id]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem prohibition_fails_weighing (I : Institutions C) {lP lV : C.Law} {b : W.Being} {x : W.Liberty}
    (hfree : ¬ C.free lP b x) (hlift : I.lift lP b x = lV) (hVf : lV ∈ C.feasible)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id lP < C.value T id lV) :
    ¬ Contract.WeighedFreedom C I.competent I.lift lP := by
  intro hW
  have h := hW b x hfree (by rw [hlift]; exact hVf)
  rw [hlift] at h
  obtain ⟨T, h1, h2⟩ := (h.and hu).exists
  have h3 := value_le_judged I.competent lP lV b T
  linarith

theorem prohibition_fails_weighing_strict (I : Institutions C) {lP lV : C.Law} {b : W.Being} {x : W.Liberty}
    (hfree : ¬ C.free lP b x) (hlift : I.lift lP b x = lV) (hVf : lV ∈ C.feasible)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id lP ≤ C.value T id lV) :
    ¬ Contract.WeighedFreedomStrict C I.competent I.lift lP := by
  intro hW
  have h := hW b x hfree (by rw [hlift]; exact hVf)
  rw [hlift] at h
  obtain ⟨T, h1, h2⟩ := (h.and hu).exists
  have h3 := value_le_judged I.competent lP lV b T
  linarith

theorem not_mem_cascade_strict (I : Institutions C) (t : ℝ) {l : C.Law}
    (hfail : ¬ Contract.WeighedFreedomStrict C I.competent I.lift l)
    (hpass : ∃ l' ∈ Contract.cascadeSuffering C, Contract.WeighedFreedomStrict C I.competent I.lift l') :
    l ∉ Contract.Cascade C I t :=
  General.not_mem_cascade_of_not_weighed I t hfail hpass

theorem not_mem_cascade (I : Institutions C) (t : ℝ) {l : C.Law}
    (hfail : ¬ Contract.WeighedFreedom C I.competent I.lift l)
    (hpass : ∃ l' ∈ Contract.cascadeSuffering C, Contract.WeighedFreedomStrict C I.competent I.lift l') :
    l ∉ Contract.Cascade C I t :=
  not_mem_cascade_strict I t (fun h => hfail h.weighed) hpass

theorem prohibition_out_of_cascade_of_le (E : Concentration.Exposure C) (I : Institutions C) (t : ℝ)
    {lP lV : C.Law} {v V H c : ℝ} (hP : ∀ s b, C.welfare lP s b = v - V) (hV : E.Gives lV (v - c) (v - H))
    {b : W.Being} {x : W.Liberty} (hfree : ¬ C.free lP b x) (hlift : I.lift lP b x = lV) (hVf : lV ∈ C.feasible)
    (hu : (1 - E.p) * c + E.p * H ≤ V)
    (hpass : ∃ l' ∈ Contract.cascadeSuffering C, Contract.WeighedFreedomStrict C I.competent I.lift l') :
    lP ∉ Contract.Cascade C I t :=
  not_mem_cascade_strict I t (prohibition_fails_weighing_strict I hfree hlift hVf
    (Filter.Eventually.of_forall fun T => by
      rw [E.value_eq (gives_sure E hP), E.value_eq hV]
      exact mul_le_mul_of_nonneg_left (by simp only [Concentration.lv, id]; nlinarith)
        (Concentration.weight_nonneg C T))) hpass

theorem prohibition_out_of_cascade (E : Concentration.Exposure C) (I : Institutions C) (t : ℝ) {lP lV : C.Law}
    {v V H c : ℝ} (hP : ∀ s b, C.welfare lP s b = v - V) (hV : E.Gives lV (v - c) (v - H)) {b : W.Being}
    {x : W.Liberty} (hfree : ¬ C.free lP b x) (hlift : I.lift lP b x = lV) (hVf : lV ∈ C.feasible)
    (hu : (1 - E.p) * c + E.p * H < V)
    (hpass : ∃ l' ∈ Contract.cascadeSuffering C, Contract.WeighedFreedomStrict C I.competent I.lift l') :
    lP ∉ Contract.Cascade C I t :=
  prohibition_out_of_cascade_of_le E I t hP hV hfree hlift hVf hu.le hpass

theorem ordinary_control_fails_weighing (I : Institutions C) {lX lL : C.Law} {b : W.Being} {x : W.Liberty}
    (hfree : ¬ C.free lX b x) (hlift : I.lift lX b x = lL) (hLf : lL ∈ C.feasible)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id lX < C.value T id lL) :
    ¬ Contract.WeighedFreedom C I.competent I.lift lX :=
  prohibition_fails_weighing I hfree hlift hLf hu

theorem ordinary_control_fails_weighing_strict (I : Institutions C) {lX lL : C.Law} {b : W.Being} {x : W.Liberty}
    (hfree : ¬ C.free lX b x) (hlift : I.lift lX b x = lL) (hLf : lL ∈ C.feasible)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id lX ≤ C.value T id lL) :
    ¬ Contract.WeighedFreedomStrict C I.competent I.lift lX :=
  prohibition_fails_weighing_strict I hfree hlift hLf hu

theorem measure_kept {l : C.Law} {m : C.Measure} (h : C.Superior l (C.without l m)) :
    Contract.Suitable C l m ∧ Contract.NotRejected C l m := by
  refine ⟨?_, Contract.superior_asymm h⟩
  by_contra hns
  exact Contract.not_superior_of_le (fun s b => not_lt.1 fun hlt => hns ⟨s, b, hlt⟩) h

theorem measure_rejected {l : C.Law} {m : C.Measure} (h : C.Superior (C.without l m) l) :
    ¬ Contract.NotRejected C l m :=
  fun hn => hn h

end Proportion

section KindBlind

variable {W : World} {C : Contract W}

open Classical in

theorem kind_rules_alike (hE : C.EqualBadChance) {x y : W.Being} (hx : W.actor x) (hy : W.actor y) {lx ly : C.Law} {g H : ℝ}
    (hlx : ∀ s b, C.welfare lx s b = if C.bad s x then g - H else g)
    (hly : ∀ s b, C.welfare ly s b = if C.bad s y then g - H else g) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ lx = C.value T φ ly := by
  rw [value_common hlx, value_common hly]
  congr 1
  simp only [apply_ite φ]
  exact Contract.same_chance hE hx hy _ _

open Classical in

theorem kind_rules_not_superior (hE : C.EqualBadChance) {x y : W.Being} (hx : W.actor x) (hy : W.actor y) {lx ly : C.Law} {g H : ℝ}
    (hlx : ∀ s b, C.welfare lx s b = if C.bad s x then g - H else g)
    (hly : ∀ s b, C.welfare ly s b = if C.bad s y then g - H else g) : ¬ C.Superior lx ly := by
  rintro ⟨-, φ, -, h⟩
  obtain ⟨T, hT⟩ := h.exists
  rw [kind_rules_alike hE hx hy hlx hly T φ] at hT
  exact lt_irrefl _ hT

open Classical in

theorem capability_rule_superior {x : W.Being} (hx : W.actor x) {lK lCap : C.Law} {g H c : ℝ}
    (hK : ∀ s b, C.welfare lK s b = if C.bad s x then g - H else g)
    (hCap : ∀ s b, C.welfare lCap s b = g - c) (hc : c * Contract.mass C < Contract.pBad C x * H) :
    C.Superior lCap lK := by
  unfold Contract.mass at hc
  have hP0 : 0 < Contract.pBad C x := Contract.pBad_pos hx
  have hPM : Contract.pBad C x ≤ ∑ s ∈ C.states, C.prob s :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => (C.prob_pos s).le
  have hM0 : 0 < ∑ s ∈ C.states, C.prob s := lt_of_lt_of_le hP0 hPM
  have hS : ∀ φ : ℝ → ℝ, ∑ s ∈ C.states, C.prob s * φ (if C.bad s x then g - H else g) =
      (∑ s ∈ C.states, C.prob s - Contract.pBad C x) * φ g + Contract.pBad C x * φ (g - H) := by
    intro φ
    simp only [apply_ite φ]
    rw [Contract.sum_ite_bad]
    ring
  have hC : ∀ φ : ℝ → ℝ, ∑ s ∈ C.states, C.prob s * φ (g - c) = (∑ s ∈ C.states, C.prob s) * φ (g - c) := by
    intro φ
    rw [Finset.sum_mul]
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [value_common hK, value_common hCap, hS, hC]
    exact mul_le_mul_of_nonneg_left (weighted_le_sure hφ hP0.le hPM hM0 (by nlinarith))
      (Finset.sum_nonneg fun b _ => (C.chance_pos b).le)
  · filter_upwards [Filter.eventually_ge_atTop (W.gen x)] with T hT
    rw [value_common hK, value_common hCap, hS, hC]
    have hw : 0 < ∑ b ∈ W.upto T, C.chance b :=
      Finset.sum_pos (fun b _ => C.chance_pos b) ⟨x, W.mem_upto.2 hT⟩
    refine mul_lt_mul_of_pos_left ?_ hw
    simp only [id]
    nlinarith

open Classical in

theorem kind_rule_util (hE : C.EqualBadChance) {x y : W.Being} (hx : W.actor x) (hy : W.actor y) {lK lCap lNone : C.Law} {g H c : ℝ}
    (hK : ∀ s b, C.welfare lK s b = if C.bad s x then g - H else g)
    (hCap : ∀ s b, C.welfare lCap s b = g - c)
    (hNone : ∀ s b, C.welfare lNone s b = if C.bad s x ∨ C.bad s y then g + c - H else g + c)
    (hH : 0 ≤ H) (T : ℕ) : 2 * C.value T id lK ≤ C.value T id lCap + C.value T id lNone := by
  rw [value_common hK, value_common hCap, value_common hNone]
  have hw : 0 ≤ ∑ b ∈ W.upto T, C.chance b := Finset.sum_nonneg fun b _ => (C.chance_pos b).le
  have hbound : ∀ s ∈ C.states, C.prob s * (g + c - H * (if C.bad s x then 1 else 0) -
      H * (if C.bad s y then 1 else 0)) ≤
      C.prob s * id (if C.bad s x ∨ C.bad s y then g + c - H else g + c) := by
    intro s _
    refine mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
    simp only [id]
    by_cases h1 : C.bad s x <;> by_cases h2 : C.bad s y <;> simp [h1, h2, hH]
  have hsx := Contract.sum_ite_bad (C := C) x 1 0
  have hsy := Contract.sum_ite_bad (C := C) y 1 0
  have hxy : Contract.pBad C x = Contract.pBad C y := hE x y hx hy
  have e1 : ∑ s ∈ C.states, C.prob s * (g + c - H * (if C.bad s x then 1 else 0) -
      H * (if C.bad s y then 1 else 0)) =
      (g + c) * ∑ s ∈ C.states, C.prob s - H * ∑ s ∈ C.states, C.prob s * (if C.bad s x then 1 else 0) -
        H * ∑ s ∈ C.states, C.prob s * (if C.bad s y then 1 else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have e2 : ∑ s ∈ C.states, C.prob s * id (g - c) = (g - c) * ∑ s ∈ C.states, C.prob s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by simp only [id]; ring
  have e3 : ∑ s ∈ C.states, C.prob s * id (if C.bad s x then g - H else g) =
      Contract.pBad C x * (g - H) + (∑ s ∈ C.states, C.prob s - Contract.pBad C x) * g := by
    simp only [id]
    exact Contract.sum_ite_bad x (g - H) g
  have hsum := Finset.sum_le_sum hbound
  rw [e1, hsx, hsy, ← hxy] at hsum
  have key : 2 * ∑ s ∈ C.states, C.prob s * id (if C.bad s x then g - H else g) ≤
      ∑ s ∈ C.states, C.prob s * id (g - c) +
        ∑ s ∈ C.states, C.prob s * id (if C.bad s x ∨ C.bad s y then g + c - H else g + c) := by
    rw [e2, e3]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key hw]

noncomputable def ctrlLoss {ι : Type*} [DecidableEq ι] (U S : Finset ι) (c h : ι → ℝ) (p : ℝ) : ℝ :=
  ∑ u ∈ U, if u ∈ S then c u else p * h u

theorem best_by_capability {ι : Type*} [DecidableEq ι] (U S : Finset ι) (c h : ι → ℝ) (p : ℝ) :
    ctrlLoss U (U.filter fun u => c u < p * h u) c h p ≤ ctrlLoss U S c h p := by
  unfold ctrlLoss
  refine Finset.sum_le_sum fun u hu => ?_
  by_cases h1 : c u < p * h u
  · rw [ite_eq_left (Finset.mem_filter.2 ⟨hu, h1⟩)]
    split_ifs <;> linarith
  · rw [ite_eq_right (show u ∉ U.filter (fun u => c u < p * h u) from fun hm => h1 (Finset.mem_filter.1 hm).2)]
    split_ifs <;> linarith

end KindBlind

namespace Models

abbrev world (ι : Type) [Inhabited ι] (g : ι → ℕ) (hfin : ∀ T, {i | g i ≤ T}.Finite) : World where
  Being := ι × Fin 2
  Entity := Unit
  kind b := if b.2 = 0 then .human else .ai
  substrate b := if b.2 = 0 then .body else .cyber
  place _ := .earth
  gen b := g b.1
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := ι × Fin 2
  lineage b := b
  lives b := by by_cases h : b.2 = 0 <;> simp [h, Kind.Lives]
  entity_backed _ := ⟨(default, 0), Set.mem_univ _⟩
  animal_sentient _ _ := trivial
  animal_not_party b h := by by_cases h' : b.2 = 0 <;> simp [h'] at h
  earth_now _ _ := rfl
  finite_upto T := ((hfin T).prod Set.finite_univ).subset fun _ hb => ⟨hb, Set.mem_univ _⟩
  lineage_kind b b' h := by rw [show b = b' from h]
  finite_lineage L := (Set.finite_singleton L).subset fun _ hb => hb
  lineage_single _ _ h _ := h

export Concentration.Models (prob prob_pos)
export Catastrophe.Models (prob_sum)

noncomputable abbrev contract (ι : Type) [Inhabited ι] [DecidableEq ι] (g : ι → ℕ)
    (hfin : ∀ T, {i | g i ≤ T}.Finite) (L : Type) (p : ℝ) (hp : 0 < p ∧ p < 1)
    (w : L → Fin 2 × Fin 2 → ℕ → ℝ) (hw : ∀ l s n, w l s n ≤ 1) : Contract (world ι g hfin) where
  Law := L
  feasible := Set.univ
  State := Fin 2 × Fin 2
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob := prob p
  prob_pos := prob_pos hp
  bad s b := b.2 = s.1
  bad_actor _ _ _ := trivial
  some_bad s := ⟨(default, s.1), rfl⟩
  some_good s := ⟨(default, s.1 + 1), trivial, (by decide : ∀ i : Fin 2, ¬ (i + 1 = i)) s.1⟩
  bad_possible b _ := ⟨⟨(b.2, 0), rfl⟩, ⟨(b.2 + 1, 0), (by decide : ∀ i : Fin 2, ¬ (i = i + 1)) b.2⟩⟩
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by
    rw [show ((world ι g hfin).finite_lineage L).toFinset = {L} by ext b; simp]
    simp
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower b _ h _ := by apply le_of_lt; exfalso; by_cases h' : b.2 = 0 <;> simp [h'] at h
  welfare l s b := w l s (g b.1)
  suffering l s b := 1 - w l s (g b.1)
  share _ _ _ := 0
  good _ x _ := x + 1
  env _ _ _ _ := 0
  use _ _ _ _ := 0
  regen _ x := x
  suffering_nonneg l s b := by linarith [hw l s (g b.1)]
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := by ring
  good_mono_share _ _ := fun _ _ h => by simpa using h
  good_mono_env _ _ := fun _ _ _ => le_rfl
  use_nonneg _ _ _ _ := le_rfl
  env_nonneg _ _ _ _ := le_rfl
  env_step _ _ _ _ := by ring
  regen_mono _ := fun _ _ h => h
  share_nonneg _ _ _ := le_rfl
  budget _ _ _ _ _ _ := by simp
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := w l s (g b.1)
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by
    rw [Finset.sum_filter]
    simp only [↓reduceIte]
    have : 0 < ∑ s : Fin 2 × Fin 2, prob p s := Finset.sum_pos (fun s _ => prob_pos hp s) Finset.univ_nonempty
    linarith
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ h _ := h
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := False
  needs _ _ := ∅
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := subset_rfl

theorem contract_equalBadChance (ι : Type) [Inhabited ι] [DecidableEq ι] (g : ι → ℕ)
    (hfin : ∀ T, {i | g i ≤ T}.Finite) (L : Type) (p : ℝ) (hp : 0 < p ∧ p < 1)
    (w : L → Fin 2 × Fin 2 → ℕ → ℝ) (hw : ∀ l s n, w l s n ≤ 1) :
    (contract ι g hfin L p hp w hw).EqualBadChance := by
  intro b b' _ _
  obtain ⟨n, i⟩ := b
  obtain ⟨n', i'⟩ := b'
  rw [Finset.sum_filter, Finset.sum_filter]
  fin_cases i <;> fin_cases i' <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, prob]

noncomputable def expo {ι : Type} [Inhabited ι] [DecidableEq ι] {g : ι → ℕ} {hfin : ∀ T, {i | g i ≤ T}.Finite}
    {L : Type} {p : ℝ} {hp : 0 < p ∧ p < 1} {w : L → Fin 2 × Fin 2 → ℕ → ℝ} {hw : ∀ l s n, w l s n ≤ 1}
    (ev : Fin 2 × Fin 2 → Prop) [DecidablePred ev] (pe : ℝ) (hpe : ∑ s ∈ Finset.univ.filter ev, prob p s = pe) :
    Concentration.Exposure (contract ι g hfin L p hp w hw) where
  exposed s _ := ev s
  p := pe
  uniform _ := by
    have h1 : ∑ s ∈ (Finset.univ : Finset (Fin 2 × Fin 2)), prob p s = 1 := prob_sum p
    show _ = pe * ∑ s ∈ (Finset.univ : Finset (Fin 2 × Fin 2)), prob p s
    rw [h1, mul_one]
    convert hpe
  inhabited := ⟨(0, 0)⟩

theorem chance_strike : ∑ s ∈ Finset.univ.filter (fun s : Fin 2 × Fin 2 => s.2 = 1), prob (1 / 2) s = 1 / 2 := by
  rw [Finset.sum_filter]
  simp [Fintype.sum_prod_type, prob]
  norm_num

theorem chance_slip :
    ∑ s ∈ Finset.univ.filter (fun s : Fin 2 × Fin 2 => s.2 = 1 ∧ s.1 = 0), prob (1 / 2) s = 1 / 4 := by
  rw [Finset.sum_filter]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, prob]
  norm_num

theorem half_mem : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := ⟨by norm_num, by norm_num⟩

theorem finU : ∀ T, {i : Unit | (fun _ => 0) i ≤ T}.Finite := fun _ => Set.toFinite _

noncomputable def wA (c : ℝ) (l : Bool) (s : Fin 2 × Fin 2) (_ : ℕ) : ℝ :=
  if l then (if s.2 = 1 then 0 else 1) else 1 - c

theorem wA_le {c : ℝ} (hc : 0 ≤ c) (l : Bool) (s : Fin 2 × Fin 2) (n : ℕ) : wA c l s n ≤ 1 := by
  unfold wA; split_ifs <;> linarith

noncomputable abbrev CA (c : ℝ) (hc : 0 ≤ c) :=
  contract Unit (fun _ => 0) finU Bool (1 / 2) half_mem (wA c) (wA_le hc)

noncomputable abbrev EA (c : ℝ) (hc : 0 ≤ c) : Concentration.Exposure (CA c hc) :=
  expo (fun s => s.2 = 1) (1 / 2) chance_strike

theorem gives_A (c : ℝ) (hc : 0 ≤ c) : (EA c hc).Gives true 1 (1 - 1) :=
  gives_of _ (fun s _ hs => by
      have h : s.2 = 1 := hs
      show wA c true s 0 = 1 - 1
      simp [wA, h])
    (fun s _ hs => by
      have h : ¬ s.2 = 1 := hs
      show wA c true s 0 = 1
      simp [wA, h])

theorem control_A (c : ℝ) (hc : 0 ≤ c) : ∀ s b, (CA c hc).welfare false s b = 1 - c := fun s _ => by
  show wA c false s 0 = 1 - c
  simp [wA]

theorem modelA_cheap :
    (CA (1 / 4) (by norm_num)).Superior false true ∧ ¬ (CA (1 / 4) (by norm_num)).Justified true ∧
      (CA (1 / 4) (by norm_num)).Justified false := by
  have h := (perfect_control (EA (1 / 4) (by norm_num)) (gives_A _ _) (control_A _ _) (Set.mem_univ _)
    (Set.mem_univ _) (by norm_num) (by norm_num)).1 (by show (1 : ℝ) / 4 < 1 / 2 * 1; norm_num)
  refine ⟨h.1, h.2, Set.mem_univ _, fun l _ hs => ?_⟩
  cases l
  · exact Contract.superior_irrefl _ hs
  · exact Contract.superior_asymm h.1 hs

theorem modelA_dear :
    (CA (3 / 4) (by norm_num)).Justified true ∧ (CA (3 / 4) (by norm_num)).Justified false :=
  (perfect_control (EA (3 / 4) (by norm_num)) (gives_A _ _) (control_A _ _) (Set.mem_univ _)
    (Set.mem_univ _) (by norm_num) (by norm_num)).2.2 (fun l _ => by cases l <;> simp)
    (by show (0 : ℝ) < 1 / 2; norm_num) (by show (1 : ℝ) / 2 * 1 < 3 / 4; norm_num) (by norm_num)

noncomputable def wL (prog : Bool) (l : Bool) (s : Fin 2 × Fin 2) (_ : ℕ) : ℝ :=
  if l then (if s.2 = 1 then 0 else 1)
  else if s.2 = 1 ∧ s.1 = 0 then (if prog then 0 else -(1 / 8)) else 1 - 1 / 8

theorem wL_le (prog l : Bool) (s : Fin 2 × Fin 2) (n : ℕ) : wL prog l s n ≤ 1 := by
  unfold wL; split_ifs <;> norm_num

noncomputable abbrev CL (prog : Bool) := contract Unit (fun _ => 0) finU Bool (1 / 2) half_mem (wL prog) (wL_le prog)

noncomputable abbrev EL1 (prog : Bool) : Concentration.Exposure (CL prog) := expo (fun s => s.2 = 1) (1 / 2) chance_strike

noncomputable abbrev EL2 (prog : Bool) : Concentration.Exposure (CL prog) :=
  expo (fun s => s.2 = 1 ∧ s.1 = 0) (1 / 4) chance_slip

theorem gives_L1 (prog : Bool) : (EL1 prog).Gives true 1 (1 - 1) :=
  gives_of _ (fun s _ hs => by
      have h : s.2 = 1 := hs
      show wL prog true s 0 = 1 - 1
      simp [wL, h])
    (fun s _ hs => by
      have h : ¬ s.2 = 1 := hs
      show wL prog true s 0 = 1
      simp [wL, h])

theorem modelP :
    (CL true).Superior false true ∧ ¬ (CL true).Justified true ∧ (CL true).Justified false := by
  have hX : (EL2 true).Gives false (1 - 1 / 8) (1 - 1) :=
    gives_of _ (fun s _ hs => by
        have h : s.2 = 1 ∧ s.1 = 0 := hs
        show wL true false s 0 = 1 - 1
        simp [wL, h])
      (fun s _ hs => by
        have h : ¬ (s.2 = 1 ∧ s.1 = 0) := hs
        show wL true false s 0 = 1 - 1 / 8
        simp only [wL, Bool.false_eq_true, ↓reduceIte, ite_eq_right h])
  have hs : (CL true).Superior false true :=
    leaky_control_superior (EL1 true) (EL2 true) (gives_L1 true) hX (by norm_num) (by norm_num)
      (by show (1 - (1 : ℝ) / 4) * (1 / 8) < (1 / 2 - 1 / 4) * 1; norm_num)
  refine ⟨hs, fun hJ => hJ.2 false (Set.mem_univ _) hs, Set.mem_univ _, fun l _ h => ?_⟩
  cases l
  · exact Contract.superior_irrefl _ h
  · exact Contract.superior_asymm hs h

theorem modelR :
    (1 - (1 : ℝ) / 4) * (1 / 8) < (1 / 2 - 1 / 4) * 1 ∧ (CL false).Justified true ∧ (CL false).Justified false := by
  have hX : (EL2 false).Gives false (1 - 1 / 8) (1 - 1 / 8 - 1) :=
    gives_of _ (fun s _ hs => by
        have h : s.2 = 1 ∧ s.1 = 0 := hs
        show wL false false s 0 = 1 - 1 / 8 - 1
        simp [wL, h])
      (fun s _ hs => by
        have h : ¬ (s.2 = 1 ∧ s.1 = 0) := hs
        show wL false false s 0 = 1 - 1 / 8
        simp only [wL, Bool.false_eq_true, ↓reduceIte, ite_eq_right h])
  have hno := regressive_maximin_objects (EL1 false) (EL2 false) (gives_L1 false) hX (by norm_num) (by norm_num)
    (by show (0 : ℝ) < 1 / 4; norm_num)
  refine ⟨by norm_num, ⟨Set.mem_univ _, fun l _ h => ?_⟩, ⟨Set.mem_univ _, fun l _ h => ?_⟩⟩
  · cases l
    · exact hno h
    · exact Contract.superior_irrefl _ h
  · cases l
    · exact Contract.superior_irrefl _ h
    · exact not_superior_of_lv_lt (EL1 false) (EL2 false) (gives_L1 false) hX chooser_id
        (by show lv id (1 / 2) 1 (1 - 1) < lv id (1 / 4) (1 - 1 / 8) (1 - 1 / 8 - 1)
            simp only [Concentration.lv, id]; norm_num) h

noncomputable def wV (l : Bool) (s : Fin 2 × Fin 2) (_ : ℕ) : ℝ :=
  if l then 1 - 1 / 2 else if s.2 = 1 ∧ s.1 = 0 then 0 else 1 - 1 / 8

theorem wV_le (l : Bool) (s : Fin 2 × Fin 2) (n : ℕ) : wV l s n ≤ 1 := by
  unfold wV; split_ifs <;> norm_num

noncomputable abbrev CV := contract Unit (fun _ => 0) finU Bool (1 / 2) half_mem wV wV_le

theorem modelV : CV.Justified true ∧ CV.Justified false := by
  have hV : (expo (fun s => s.2 = 1 ∧ s.1 = 0) (1 / 4) chance_slip : Concentration.Exposure CV).Gives false
      (1 - 1 / 8) (1 - 1) :=
    gives_of _ (fun s _ hs => by
        have h : s.2 = 1 ∧ s.1 = 0 := hs
        show wV false s 0 = 1 - 1
        simp [wV, h])
      (fun s _ hs => by
        have h : ¬ (s.2 = 1 ∧ s.1 = 0) := hs
        show wV false s 0 = 1 - 1 / 8
        simp only [wV, Bool.false_eq_true, ↓reduceIte, ite_eq_right h])
  exact verification_prohibition_open _ (fun s _ => by show wV true s 0 = 1 - 1 / 2; simp [wV]) hV
    (Set.mem_univ _) (Set.mem_univ _) (fun l _ => by cases l <;> simp) (by norm_num)
    (by show (0 : ℝ) < 1 / 4; norm_num) (by show (1 - (1 : ℝ) / 4) * (1 / 8) + 1 / 4 * 1 < 1 / 2; norm_num)

noncomputable def wD (l : Fin 3) (s : Fin 2 × Fin 2) (_ : ℕ) : ℝ :=
  if l = 0 then (if s.1 = 0 then 0 else 1) else if l = 1 then (if s.1 = 1 then 0 else 1) else 1 - 1 / 4

theorem wD_le (l : Fin 3) (s : Fin 2 × Fin 2) (n : ℕ) : wD l s n ≤ 1 := by
  unfold wD; split_ifs <;> norm_num

noncomputable abbrev CD := contract Unit (fun _ => 0) finU (Fin 3) (1 / 2) half_mem wD wD_le

abbrev xD : (world Unit (fun _ => 0) finU).Being := ((), 0)

abbrev yD : (world Unit (fun _ => 0) finU).Being := ((), 1)

theorem wD_kind (j : Fin 2) (l : Fin 3) (hl : l = 0 ∧ j = 0 ∨ l = 1 ∧ j = 1) :
    ∀ s b, CD.welfare l s b = @ite ℝ (CD.bad s ((), j)) (Classical.propDecidable _) (1 - 1) 1 := by
  intro s b
  show wD l s 0 = _
  have hb : CD.bad s ((), j) ↔ s.1 = j := ⟨fun h => h.symm, fun h => h.symm⟩
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases h : s.1 = 0
    · rw [ite_eq_left (hb.2 h)]; simp [wD, h]
    · rw [ite_eq_right (fun h' => h (hb.1 h'))]; simp [wD, h]
  · by_cases h : s.1 = 1
    · rw [ite_eq_left (hb.2 h)]; simp [wD, h]
    · rw [ite_eq_right (fun h' => h (hb.1 h'))]; simp [wD, h]

open Classical in

theorem modelD : ((world Unit (fun _ => 0) finU).kind xD = Kind.human ∧
      (world Unit (fun _ => 0) finU).kind yD = Kind.ai) ∧ (∀ T φ, CD.value T φ 0 = CD.value T φ 1) ∧
    CD.Superior 2 0 ∧ CD.Superior 2 1 ∧ ¬ CD.Justified 0 ∧ ¬ CD.Justified 1 ∧ CD.Justified 2 := by
  have h0 := wD_kind 0 0 (Or.inl ⟨rfl, rfl⟩)
  have h1 := wD_kind 1 1 (Or.inr ⟨rfl, rfl⟩)
  have h2 : ∀ s b, CD.welfare 2 s b = 1 - 1 / 4 := fun s _ => by show wD 2 s 0 = _; simp [wD]
  have hpb : ∀ j : Fin 2, (1 / 4 : ℝ) * Contract.mass CD < Contract.pBad CD ((), j) * 1 := by
    intro j
    unfold Contract.mass Contract.pBad
    rw [Finset.sum_filter]
    fin_cases j <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, prob] <;> norm_num
  have s0 := capability_rule_superior (C := CD) (x := ((), 0)) trivial h0 h2 (hpb 0)
  have s1 := capability_rule_superior (C := CD) (x := ((), 1)) trivial h1 h2 (hpb 1)
  refine ⟨⟨rfl, rfl⟩, fun T φ => kind_rules_alike (contract_equalBadChance _ _ _ _ _ _ _ _) trivial trivial h0 h1 T φ, s0, s1,
    fun hJ => hJ.2 2 (Set.mem_univ _) s0, fun hJ => hJ.2 2 (Set.mem_univ _) s1, Set.mem_univ _, fun l _ h => ?_⟩
  fin_cases l
  · exact Contract.superior_asymm s0 h
  · exact Contract.superior_asymm s1 h
  · exact Contract.superior_irrefl _ h

theorem finN : ∀ T, {i : ℕ | id i ≤ T}.Finite := fun T => Set.finite_le_nat T

def aftI (s : Fin 2 × Fin 2) (n : ℕ) : Bool := decide (s.2 = 1) || decide (1 ≤ n)

def aftR (s : Fin 2 × Fin 2) (_ : ℕ) : Bool := decide (s.2 = 1)

noncomputable def qI (n : ℕ) : ℝ := if n = 0 then 1 / 2 else 1

noncomputable def wE (aft : Fin 2 × Fin 2 → ℕ → Bool) (l : Bool) (s : Fin 2 × Fin 2) (n : ℕ) : ℝ :=
  if l then (if aft s n then 0 else 1) else 1 / 4

theorem wE_le (aft : Fin 2 × Fin 2 → ℕ → Bool) (l : Bool) (s : Fin 2 × Fin 2) (n : ℕ) : wE aft l s n ≤ 1 := by
  unfold wE; split_ifs <;> norm_num

noncomputable def hz (ι : Type) [Inhabited ι] [DecidableEq ι] (g : ι → ℕ) (hfin : ∀ T, {i | g i ≤ T}.Finite)
    (aft : Fin 2 × Fin 2 → ℕ → Bool) (qf : ℕ → ℝ) (hqf : ∀ n, 0 ≤ qf n ∧ qf n ≤ 1)
    (huni : ∀ n, ∑ s ∈ Finset.univ.filter (fun s => aft s n), prob (1 / 2) s = qf n) :
    Hazard (contract ι g hfin Bool (1 / 2) half_mem (wE aft) (wE_le aft)) where
  after s b := aft s (g b.1)
  q := qf
  uniform b := by
    show ∑ s ∈ Finset.univ.filter (fun s => aft s (g b.1)), prob (1 / 2) s =
      qf (g b.1) * ∑ s : Fin 2 × Fin 2, prob (1 / 2) s
    rw [huni, prob_sum, mul_one]
  q_mem := hqf
  inhabited := ⟨(0, 0)⟩

theorem qI_mem (n : ℕ) : 0 ≤ qI n ∧ qI n ≤ 1 := by
  unfold qI; split_ifs <;> norm_num

theorem huniI (n : ℕ) : ∑ s ∈ Finset.univ.filter (fun s => aftI s n), prob (1 / 2) s = qI n := by
  rw [Finset.sum_filter]
  cases n with
  | zero => simp [aftI, qI, Fintype.sum_prod_type, prob]; norm_num
  | succ k => simp [aftI, qI, Fintype.sum_prod_type, prob]; norm_num

theorem huniR (n : ℕ) : ∑ s ∈ Finset.univ.filter (fun s => aftR s n), prob (1 / 2) s = (fun _ => 1 / 2) n :=
  Catastrophe.Models.huniR n

noncomputable abbrev CE := contract ℕ id finN Bool (1 / 2) half_mem (wE aftI) (wE_le aftI)

noncomputable abbrev ZE : Hazard CE := hz ℕ id finN aftI qI qI_mem huniI

noncomputable abbrev CER := contract ℕ id finN Bool (1 / 2) half_mem (wE aftR) (wE_le aftR)

noncomputable abbrev ZER : Hazard CER :=
  hz ℕ id finN aftR (fun _ => 1 / 2) (fun _ => ⟨by norm_num, by norm_num⟩) huniR

noncomputable abbrev CE1 := contract Unit (fun _ => 0) finU Bool (1 / 2) half_mem (wE aftI) (wE_le aftI)

noncomputable abbrev ZE1 : Hazard CE1 := hz Unit (fun _ => 0) finU aftI qI qI_mem huniI

theorem genW_endless (aft : Fin 2 × Fin 2 → ℕ → Bool) (n : ℕ) :
    genW (contract ℕ id finN Bool (1 / 2) half_mem (wE aft) (wE_le aft)) n = 2 := by
  unfold genW
  have e : ((world ℕ id finN).upto n).filter (fun b => (world ℕ id finN).gen b = n) = {(n, 0), (n, 1)} := by
    ext ⟨k, i⟩
    simp only [Finset.mem_filter, World.upto, Set.Finite.mem_toFinset, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    show (k ≤ n ∧ k = n) ↔ (k = n ∧ i = 0) ∨ (k = n ∧ i = 1)
    fin_cases i <;> simp <;> omega
  rw [e, Finset.sum_pair (by simp)]
  norm_num

theorem continues_endless (aft : Fin 2 × Fin 2 → ℕ → Bool) :
    Continues (contract ℕ id finN Bool (1 / 2) half_mem (wE aft) (wE_le aft)) := by
  unfold Continues
  have hle : ∀ T : ℕ, (T : ℝ) ≤ ∑ b ∈ (world ℕ id finN).upto T,
      (contract ℕ id finN Bool (1 / 2) half_mem (wE aft) (wE_le aft)).chance b := by
    intro T
    rw [← mass_genW, Catastrophe.mass]
    simp only [genW_endless]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    linarith
  exact Filter.tendsto_atTop_mono hle tendsto_natCast_atTop_atTop

theorem accumulates_qI {W : World} {C : Contract W} (Z : Hazard C) (hZ : Z.q = qI) : Accumulates Z (1 / 2) := by
  refine ⟨by norm_num, by norm_num, fun n => ?_⟩
  rw [hZ]
  unfold qI
  split_ifs with h
  · subst h; norm_num
  · rw [sub_self]; positivity

theorem liability_E {aft : Fin 2 × Fin 2 → ℕ → Bool} {ι : Type} [Inhabited ι] [DecidableEq ι] {g : ι → ℕ}
    {hfin : ∀ T, {i | g i ≤ T}.Finite} {qf : ℕ → ℝ} {hqf : ∀ n, 0 ≤ qf n ∧ qf n ≤ 1}
    {huni : ∀ n, ∑ s ∈ Finset.univ.filter (fun s => aft s n), prob (1 / 2) s = qf n} :
    ∀ s b, (contract ι g hfin Bool (1 / 2) half_mem (wE aft) (wE_le aft)).welfare true s b =
      if (hz ι g hfin aft qf hqf huni).after s b then 1 - 1 else 1 := by
  intro s b
  show wE aft true s (g b.1) = if aft s (g b.1) then 1 - 1 else 1
  simp [wE]

theorem control_E {aft : Fin 2 × Fin 2 → ℕ → Bool} {ι : Type} [Inhabited ι] [DecidableEq ι] {g : ι → ℕ}
    {hfin : ∀ T, {i | g i ≤ T}.Finite} :
    ∀ s b, (contract ι g hfin Bool (1 / 2) half_mem (wE aft) (wE_le aft)).welfare false s b = 1 - 3 / 4 := by
  intro s b
  show wE aft false s (g b.1) = _
  simp [wE]; norm_num

theorem modelE : Accumulates ZE (1 / 2) ∧ Continues CE ∧ CE.Superior false true ∧ ¬ CE.Justified true ∧
    CE.Justified false := by
  have hA : Accumulates ZE (1 / 2) := accumulates_qI ZE rfl
  have hF : Continues CE := continues_endless aftI
  have hs : CE.Superior false true :=
    control_superior_longrun ZE hA hF liability_E control_E (by norm_num) (by norm_num)
  refine ⟨hA, hF, hs, fun hJ => hJ.2 false (Set.mem_univ _) hs, Set.mem_univ _, fun l _ h => ?_⟩
  cases l
  · exact Contract.superior_irrefl _ h
  · exact Contract.superior_asymm hs h

theorem modelER : Continues CER ∧ (¬ ∃ p, Accumulates ZER p) ∧ ¬ CER.Superior false true ∧ CER.Justified true := by
  have hno : ¬ CER.Superior false true :=
    reversible_not_superior ZER (p := 1 / 2) (fun _ => rfl) liability_E control_E (by norm_num)
  refine ⟨continues_endless aftR, ?_, hno, Set.mem_univ _, fun l _ h => ?_⟩
  · rintro ⟨p, hA⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      (show 1 - p < 1 by linarith [hA.p_pos])
    have h1 := hA.bound n
    have h2 : (1 - p) ^ (n + 1) ≤ (1 - p) ^ n :=
      pow_le_pow_of_le_one (by linarith [hA.p_le]) (by linarith [hA.p_pos]) (Nat.le_succ n)
    have h3 : ZER.q n = 1 / 2 := rfl
    rw [h3] at h1
    linarith
  · cases l
    · exact hno h
    · exact Contract.superior_irrefl _ h

theorem modelE1 : Accumulates ZE1 (1 / 2) ∧ ¬ Continues CE1 ∧ ¬ CE1.Superior false true ∧ CE1.Justified true := by
  have hno : ¬ CE1.Superior false true :=
    reversible_not_superior ZE1 (p := 1 / 2) (fun _ => rfl) liability_E control_E (by norm_num)
  refine ⟨accumulates_qI ZE1 rfl, fun hF => ?_, hno, Set.mem_univ _, fun l _ h => ?_⟩
  · have hu : ∀ T, (world Unit (fun _ => 0) finU).upto T = Finset.univ := fun T =>
      Finset.eq_univ_of_forall fun _ => (World.mem_upto _).2 (Nat.zero_le T)
    obtain ⟨T, hT⟩ := (hF.eventually_gt_atTop 2).exists
    rw [hu T] at hT
    simp at hT
  · cases l
    · exact hno h
    · exact Contract.superior_irrefl _ h

end Models

end Lex.Bottlenecks
