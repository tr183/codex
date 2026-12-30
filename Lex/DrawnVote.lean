import Lex.Representation
import Lex.ChooserFacts
import Lex.SmallTable

namespace Lex.DrawnVote

open Filter Contract Lex.Representation

variable {W : World} {C : Contract W} {P : W.Being → Prop} {τ : W.Being} {p : Params} {err dH dB dX : C.State → Prop} {lR lT : C.Law}

open Classical in

def DrawnShape (C : Contract W) (P : W.Being → Prop) (τ : W.Being) (dH dB dX : C.State → Prop) (p : Params) (l : C.Law) : Prop :=
  Grouped C P l
    (fun s => if C.bad s τ then p.a + p.g + (if dB s then p.G else 0) - (if dX s then p.D else 0) else p.a + p.G + (if dH s then p.g else 0))
    (fun s => if C.bad s τ then p.c - p.L else (if dH s then p.c - p.L else p.c))

open Classical in

theorem value_grouped {l : C.Law} {fP fQ : C.State → ℝ} (h : Grouped C P l fP fQ) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l = ∑ s ∈ C.states, C.prob s * (wIn C P T * φ (fP s) + wOut C P T * φ (fQ s)) := by
  rw [value_eq_states]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  unfold wIn wOut
  rw [← Finset.sum_filter_add_sum_filter_not (W.upto T) P, Finset.sum_mul, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun b hb => ?_ <;> have hb' := (Finset.mem_filter.1 hb).2 <;> rw [h s b]
  · rw [ite_eq_left hb']
  · rw [ite_eq_right hb']

open Classical in
theorem sum_ev (E : C.State → Prop) (x : ℝ) : ∑ s ∈ C.states, C.prob s * (if E s then x else 0) = evWeight C E * x := by
  unfold evWeight
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring

open Classical in

theorem value_sub_ge (hR : ReviewedShape C P τ err p lR) (hT : DrawnShape C P τ dH dB dX p lT) (T : ℕ) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    (evWeight C (fun s => C.bad s τ ∧ ¬ err s) - evWeight C (fun s => C.bad s τ ∧ dB s)) * (wIn C P T * (φ (p.a + p.g + p.G) - φ (p.a + p.g))) +
      (evWeight C (fun s => ¬ C.bad s τ ∧ dH s) - evWeight C (fun s => ¬ C.bad s τ ∧ err s)) *
        (wOut C P T * (φ p.c - φ (p.c - p.L)) - wIn C P T * (φ (p.a + p.g + p.G) - φ (p.a + p.G))) ≤ C.value T φ lR - C.value T φ lT := by
  rw [value_grouped hR, value_grouped hT, ← Finset.sum_sub_distrib, sub_mul, sub_mul, ← sum_ev, ← sum_ev, ← sum_ev, ← sum_ev, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have h0 := (C.prob_pos s).le
  have hw := wIn_nonneg (C := C) P T
  have hD := p.D_pos
  have m1 : φ (p.a + p.g + p.G - p.D) ≤ φ (p.a + p.g + p.G) := hφ (by linarith)
  have m2 : φ (p.a + p.g - p.D) ≤ φ (p.a + p.g) := hφ (by linarith)
  have e : p.a + p.G + p.g = p.a + p.g + p.G := by ring
  have n1 := mul_nonneg h0 (mul_nonneg hw (sub_nonneg.2 m1))
  have n2 := mul_nonneg h0 (mul_nonneg hw (sub_nonneg.2 m2))
  by_cases h1 : C.bad s τ <;> by_cases h2 : err s <;> by_cases h3 : dH s <;> by_cases h4 : dB s <;> by_cases h5 : dX s <;>
    simp only [h1, h2, h3, h4, h5, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true, and_false, add_zero, sub_zero, e] <;> nlinarith

open Classical in

theorem value_id_gt (hR : ReviewedShape C P τ err p lR) (hT : DrawnShape C P τ dH dB dX p lT) (T : ℕ) :
    C.value T id lR - C.value T id lT = (evWeight C (fun s => C.bad s τ ∧ ¬ err s) - evWeight C (fun s => C.bad s τ ∧ dB s)) * (wIn C P T * p.G) +
      (evWeight C (fun s => ¬ C.bad s τ ∧ dH s) - evWeight C (fun s => ¬ C.bad s τ ∧ err s)) * (wOut C P T * p.L - wIn C P T * p.g) +
        evWeight C (fun s => C.bad s τ ∧ dX s) * (wIn C P T * p.D) := by
  rw [value_grouped hR, value_grouped hT, ← Finset.sum_sub_distrib, sub_mul, sub_mul, ← sum_ev, ← sum_ev, ← sum_ev, ← sum_ev, ← sum_ev, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : C.bad s τ <;> by_cases h2 : err s <;> by_cases h3 : dH s <;> by_cases h4 : dB s <;> by_cases h5 : dX s <;>
    simp only [h1, h2, h3, h4, h5, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true, and_false, add_zero, sub_zero, id] <;> ring

theorem reviewed_vs_drawn (hP : ∃ b, P b) (hX : ∃ s, C.bad s τ ∧ dX s) (hR : ReviewedShape C P τ err p lR) (hT : DrawnShape C P τ dH dB dX p lT)
    (hB : evWeight C (fun s => C.bad s τ ∧ dB s) ≤ evWeight C (fun s => C.bad s τ ∧ ¬ err s))
    (hH : evWeight C (fun s => ¬ C.bad s τ ∧ err s) ≤ evWeight C (fun s => ¬ C.bad s τ ∧ dH s))
    (hstake : ∀ᶠ T in atTop, p.g * wIn C P T ≤ p.L * wOut C P T) : C.Superior lR lT := by
  have hg := p.g_pos; have hG := p.G_pos; have hL := p.L_pos; have hca := p.c_le_a; have hD := p.D_pos
  refine ⟨hstake.mono fun T h φ hφ => ?_, id, chooser_id, ?_⟩
  · have h1 := value_sub_ge hR hT T hφ.1
    have hu := wIn_nonneg (C := C) P T; have hv := wOut_nonneg (C := C) P T
    have t1 := mul_nonneg (sub_nonneg.2 hB) (mul_nonneg hu (sub_nonneg.2 (hφ.1 (by linarith : p.a + p.g ≤ p.a + p.g + p.G))))
    have t2 : 0 ≤ wOut C P T * (φ p.c - φ (p.c - p.L)) - wIn C P T * (φ (p.a + p.g + p.G) - φ (p.a + p.G)) := by
      have := Chooser.gain_loss_weighted hφ hu hv (x₁ := p.a + p.G) (y₁ := p.a + p.g + p.G) (x₂ := p.c) (y₂ := p.c - p.L) (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
    linarith [mul_nonneg (sub_nonneg.2 hH) t2]
  · obtain ⟨b, hb⟩ := hP
    obtain ⟨s, hs⟩ := hX
    refine (hstake.and (eventually_ge_atTop (W.gen b))).mono fun T h => ?_
    have h1 := value_id_gt hR hT T
    have hu : 0 < wIn C P T := Finset.sum_pos (fun b _ => C.chance_pos b) ⟨b, by classical exact Finset.mem_filter.2 ⟨W.mem_upto.2 h.2, hb⟩⟩
    have := mul_pos (evWeight_pos (C := C) (E := fun s => C.bad s τ ∧ dX s) hs) (mul_pos hu hD)
    linarith [mul_nonneg (sub_nonneg.2 hB) (mul_nonneg hu.le hG.le), mul_nonneg (sub_nonneg.2 hH) (by linarith [h.1] : 0 ≤ wOut C P T * p.L - wIn C P T * p.g)]

open Classical in

theorem half_of_fair (hdB : 2 * evWeight C (fun s => C.bad s τ ∧ dB s) = trusteeBad C τ) (hdH : 2 * evWeight C (fun s => ¬ C.bad s τ ∧ dH s) = trusteeGood C τ) :
    (evWeight C (fun s => C.bad s τ ∧ dB s) ≤ evWeight C (fun s => C.bad s τ ∧ ¬ err s) ↔ 2 * evWeight C (fun s => C.bad s τ ∧ err s) ≤ trusteeBad C τ) ∧
      (evWeight C (fun s => ¬ C.bad s τ ∧ err s) ≤ evWeight C (fun s => ¬ C.bad s τ ∧ dH s) ↔ 2 * evWeight C (fun s => ¬ C.bad s τ ∧ err s) ≤ trusteeGood C τ) := by
  have := trusteeBad_split (C := C) τ err
  constructor <;> constructor <;> intro h <;> linarith

theorem checked_vs_drawn (hP : ∃ b, P b) (hX : ∃ s, C.bad s τ ∧ dX s) (hR : Implements C P τ p .checkedVeto lR) (hT : DrawnShape C P τ dH dB dX p lT)
    (hstake : ∀ᶠ T in atTop, p.g * wIn C P T ≤ p.L * wOut C P T) : C.Superior lR lT := by
  classical
  refine reviewed_vs_drawn hP hX (ReviewedShape.of_checked hR) hT ?_ ?_ hstake
  · refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
    by_cases h1 : C.bad s τ <;> by_cases h2 : dB s <;> simp [h1, h2]
  · refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
    by_cases h1 : C.bad s τ <;> by_cases h2 : dH s <;> simp [h1, h2]

namespace Example

open SmallTable

def q : Params := ⟨5, 5, 1, 1, 1, 1, 1, 1, le_rfl, one_pos, one_pos, one_pos, one_pos, one_pos, zero_le_one⟩

open Classical in

noncomputable def tab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if l then if b = 1 then (if s = 0 then 7 else if s = 2 then 7 else 6) else (if s = 0 then 4 else if s = 2 then 4 else 5)
  else if b = 1 then (if s = 0 then 5 else if s = 1 then 7 else 6) else (if s = 0 then 4 else if s = 1 then 4 else 5)

theorem reviewed : ReviewedShape (mk tab) (fun b : Fin 5 => b = 1) (0 : Fin 5) (fun s : Fin 3 => s = 2) q true := by
  intro (s : Fin 3) (b : Fin 5)
  show tab true s b = _
  have b0 : GroupLift.Example.badE 0 0 := by decide
  have b1 : ¬ GroupLift.Example.badE 1 0 := by decide
  have b2 : ¬ GroupLift.Example.badE 2 0 := by decide
  simp only [tab, q]
  fin_cases s <;> by_cases hb : b = 1 <;> simp [hb, b0, b1, b2] <;> norm_num

theorem drawn : DrawnShape (mk tab) (fun b : Fin 5 => b = 1) (0 : Fin 5) (fun s : Fin 3 => s = 1) (fun _ => False) (fun s : Fin 3 => s = 0) q false := by
  intro (s : Fin 3) (b : Fin 5)
  show tab false s b = _
  have b0 : GroupLift.Example.badE 0 0 := by decide
  have b1 : ¬ GroupLift.Example.badE 1 0 := by decide
  have b2 : ¬ GroupLift.Example.badE 2 0 := by decide
  simp only [tab, q]
  fin_cases s <;> by_cases hb : b = 1 <;> simp [hb, b0, b1, b2] <;> norm_num

theorem superior : (mk tab).Superior true false := by
  classical
  have hbad : ∀ s : Fin 3, (mk tab).bad s (0 : Fin 5) ↔ s = 0 := by intro s; show GroupLift.Example.badE s 0 ↔ _; revert s; decide
  have b0 : GroupLift.Example.badE 0 0 := by decide
  have b1 : ¬ GroupLift.Example.badE 1 0 := by decide
  have b2 : ¬ GroupLift.Example.badE 2 0 := by decide
  have hev : ∀ E : Fin 3 → Prop, evWeight (mk tab) E = ∑ s : Fin 3, (1 : ℝ) * (if E s then 1 else 0) := fun E => rfl
  refine reviewed_vs_drawn (P := fun b : Fin 5 => b = 1) (dX := fun s : Fin 3 => s = 0) ⟨(1 : Fin 5), rfl⟩ ⟨(0 : Fin 3), (hbad 0).2 rfl, rfl⟩ reviewed drawn ?_ ?_ (Eventually.of_forall fun T => ?_)
  · rw [hev, hev, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [b0, b1, b2]
  · rw [hev, hev, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [b0, b1, b2]
  · have h1 : wIn (mk tab) (fun b : Fin 5 => b = 1) T = 1 := by
      unfold wIn; rw [Checks.TwoOffices.upto_eq T]
      refine (Finset.sum_congr rfl fun b _ => (rfl : _ = (1 : ℝ))).trans ?_
      rw [Finset.sum_const, Finset.card_eq_one.2 ⟨(1 : Fin 5), by ext b; simp⟩]; norm_num
    have h2 : 1 ≤ wOut (mk tab) (fun b : Fin 5 => b = 1) T := by
      unfold wOut; rw [Checks.TwoOffices.upto_eq T]
      exact Finset.single_le_sum (f := fun b => (mk tab).chance b) (fun b _ => ((mk tab).chance_pos b).le) ((@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ (0 : Fin 5), (by decide : ¬ (0 : Fin 5) = 1)⟩)
    rw [h1]; simp only [q]; linarith

end Example

end Lex.DrawnVote
