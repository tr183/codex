import Lex.TrialAveraged
import Lex.LevelRange

namespace Lex.AveragedConvictions

open Finset Contract FiniteLots DueProcess
open Lex.LevelRange (lev Shape)

section Tables

variable {E : Type} [Fintype E]

noncomputable def conv (p r : E → ℝ) : ℝ := (∑ e, r e * p e) / ∑ e, p e

noncomputable def lvl (pG pI : E → ℝ) (wA s wV h : ℝ) (r : E → ℝ) : Fin 3 → ℝ :=
  ![wA - s * conv pG r, wV - h * (1 - conv pG r), wA - s * conv pI r]

noncomputable def wt (pG pI : E → ℝ) (χA χV : ℝ) : Fin 3 → ℝ := ![(∑ e, pG e) * χA, (∑ e, pG e) * χV, (∑ e, pI e) * χA]

variable {pG pI r r' : E → ℝ} {χA χV wA s wV h : ℝ}

theorem conv_mul {p : E → ℝ} (hp : 0 < ∑ e, p e) (r : E → ℝ) : (∑ e, p e) * conv p r = ∑ e, r e * p e := by
  unfold conv; field_simp

theorem total (hG : 0 < ∑ e, pG e) (hI : 0 < ∑ e, pI e) (r : E → ℝ) :
    ∑ i, wt pG pI χA χV i * lvl pG pI wA s wV h r i =
      ((∑ e, pG e) * χA * wA + (∑ e, pG e) * χV * (wV - h) + (∑ e, pI e) * χA * wA) +
        ∑ e, r e * (χV * h * pG e - χA * s * (pG e + pI e)) := by
  have e1 : ∑ e, r e * (χV * h * pG e - χA * s * (pG e + pI e)) =
      (χV * h - χA * s) * ∑ e, r e * pG e - χA * s * ∑ e, r e * pI e := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun e _ => by ring
  rw [e1, ← conv_mul hG, ← conv_mul hI]
  simp only [Fin.sum_univ_three, wt, lvl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  ring

theorem shift [DecidableEq E] (hs : 0 < s) (hA : 0 < χA) (hV : 0 < χV) (hG : 0 < ∑ e, pG e) (hI : 0 < ∑ e, pI e)
    (hG0 : ∀ e, 0 ≤ pG e) (hI0 : ∀ e, 0 ≤ pI e) (hr : ∀ e, r e ∈ Set.Icc (0 : ℝ) 1) {e e' : E}
    (hlt : pG e * pI e' < pG e' * pI e) (he : 0 < r e) (he' : r e' < 1) :
    ∃ r' : E → ℝ, (∀ e, r' e ∈ Set.Icc (0 : ℝ) 1) ∧
      Sup univ (wt pG pI χA χV) (lvl pG pI wA s wV h r') (lvl pG pI wA s wV h r) := by
  have hne : e ≠ e' := fun h => absurd hlt (by rw [h]; exact lt_irrefl _)
  have hGe' : 0 < pG e' := by
    refine lt_of_le_of_ne (hG0 e') fun h => ?_
    rw [← h, zero_mul] at hlt
    exact absurd hlt (not_lt.2 (mul_nonneg (hG0 e) (hI0 e')))

  obtain ⟨a, ha0, ha1, ha2⟩ : ∃ a, 0 < a ∧ a ≤ r e ∧ a * (pG e / pG e') ≤ 1 - r e' := by
    have hq : 0 ≤ pG e / pG e' := div_nonneg (hG0 e) hGe'.le
    refine ⟨min (r e) ((1 - r e') / (1 + pG e / pG e')), lt_min he (div_pos (by linarith) (by linarith)),
      min_le_left _ _, ?_⟩
    calc min (r e) ((1 - r e') / (1 + pG e / pG e')) * (pG e / pG e')
        ≤ (1 - r e') / (1 + pG e / pG e') * (1 + pG e / pG e') :=
          mul_le_mul (min_le_right _ _) (by linarith) hq (div_nonneg (by linarith) (by linarith))
      _ = 1 - r e' := div_mul_cancel₀ _ (by linarith)
  let r' : E → ℝ := fun x => r x + ((if x = e' then a * (pG e / pG e') else 0) - if x = e then a else 0)
  have hsum : ∀ p : E → ℝ, ∑ x, r' x * p x = ∑ x, r x * p x + (a * (pG e / pG e') * p e' - a * p e) := fun p => by
    simp only [r', add_mul, sub_mul, ite_mul, zero_mul, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  have hX : conv pG r' = conv pG r := by
    unfold conv; rw [hsum]; congr 1; field_simp; ring
  have hY : conv pI r' < conv pI r := by
    unfold conv
    rw [hsum]
    refine div_lt_div_of_pos_right ?_ hI
    have : a * (pG e / pG e') * pI e' - a * pI e = a * (pG e * pI e' - pG e' * pI e) / pG e' := by field_simp
    have h2 : a * (pG e * pI e' - pG e' * pI e) / pG e' < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha0 (by linarith)) hGe'
    linarith
  refine ⟨r', fun x => ?_, sup_of_le (fun i _ => ?_) (fun i _ => ?_) (mem_univ 2) ?_ ?_⟩
  · have hx := hr x
    have hq : 0 ≤ a * (pG e / pG e') := mul_nonneg ha0.le (div_nonneg (hG0 e) hGe'.le)
    show r x + _ ∈ _
    by_cases h1 : x = e'
    · have h2 : x ≠ e := fun h => hne (h ▸ h1)
      simp only [h1, ite_true]; rw [ite_eq_right (h1 ▸ h2)]
      subst h1; exact ⟨by linarith [hx.1], by linarith⟩
    · by_cases h2 : x = e
      · simp only [h2, ite_true]; rw [ite_eq_right (h2 ▸ h1)]
        subst h2; exact ⟨by linarith, by linarith [hx.2]⟩
      · simp only [h1, h2, ite_false]; simpa using hx
  · fin_cases i
    · exact (mul_pos hG hA).le
    · exact (mul_pos hG hV).le
    · exact (mul_pos hI hA).le
  · fin_cases i
    · show wA - s * _ ≤ wA - s * _; rw [hX]
    · show wV - h * (1 - _) ≤ wV - h * (1 - _); rw [hX]
    · show wA - s * _ ≤ wA - s * _; nlinarith
  · exact mul_pos hI hA
  · show wA - s * _ < wA - s * _; nlinarith

noncomputable def bar (wA s wV h : ℝ) : ℝ := max 0 (min 1 ((wA - wV + h) / (s + h)))

theorem bar_mem : bar wA s wV h ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem lots_shape {S : Set ℝ} {p m : ℝ} (hs : 0 < s) (hh : 0 < h) (hA : 0 < χA) (hV : 0 < p * χV) (hS : S ⊆ Set.Icc 0 1)
    (hm : m ∈ S) (hl : bar wA s wV h ∈ S) (hcase : (p * χV * h < χA * s ∧ m = 0) ∨ (χA * s < p * χV * h ∧ m = 1)) :
    Shape S χA (p * χV) (fun c => wA - s * c) (fun c => wV - h * (1 - c)) m (bar wA s wV h) := by
  have hsh : 0 < s + h := by linarith
  have key : ∀ c, wA - s * c - (wV - h * (1 - c)) = (s + h) * ((wA - wV + h) / (s + h) - c) := fun c => by
    field_simp; ring
  refine ⟨hA, hV, hm, hl, fun v _ v' _ hlt => ?_, fun v _ v' _ hlt => ?_, fun v hv v' _ hlt hle => ?_,
    fun v _ v' hv' hlt hle => ?_, fun v hv hlt => ?_, fun v hv hlt => ?_⟩
  · show wA - s * v' < wA - s * v; nlinarith
  · show wV - h * (1 - v) < wV - h * (1 - v'); nlinarith
  · rcases hcase with ⟨-, rfl⟩ | ⟨hc, -⟩
    · exact absurd ((hS hv).1.trans_lt hlt) (not_lt.2 hle)
    · have := mul_pos (sub_pos.2 hc) (sub_pos.2 hlt)
      show χA * (wA - s * v) + p * χV * (wV - h * (1 - v)) < χA * (wA - s * v') + p * χV * (wV - h * (1 - v'))
      nlinarith
  · rcases hcase with ⟨hc, -⟩ | ⟨-, rfl⟩
    · have := mul_pos (sub_pos.2 hc) (sub_pos.2 hlt)
      show χA * (wA - s * v') + p * χV * (wV - h * (1 - v')) < χA * (wA - s * v) + p * χV * (wV - h * (1 - v))
      nlinarith
    · exact absurd (hle.trans_lt hlt) (not_lt.2 (hS hv').2)
  · have h1 : (wA - wV + h) / (s + h) ≤ bar wA s wV h := by
      by_contra hc; push Not at hc
      have h2 : (1 : ℝ) ≤ bar wA s wV h := by
        unfold bar at hc ⊢
        rcases le_total 1 ((wA - wV + h) / (s + h)) with h3 | h3
        · rw [min_eq_left h3]; exact le_max_right _ _
        · rw [min_eq_right h3] at hc; exact absurd (le_max_right _ _) (not_le.2 hc)
      exact absurd (hS hv).2 (not_le.2 (h2.trans_lt hlt))
    have := mul_nonneg hsh.le (sub_nonneg.2 h1)
    show wA - s * _ ≤ wV - h * (1 - _)
    nlinarith [key (bar wA s wV h)]
  · have h1 : bar wA s wV h ≤ (wA - wV + h) / (s + h) := by
      unfold bar at hlt ⊢
      rcases le_total (min 1 ((wA - wV + h) / (s + h))) 0 with h2 | h2
      · rw [max_eq_left h2] at hlt; exact absurd (hS hv).1 (not_le.2 hlt)
      · rw [max_eq_right h2]; exact min_le_right _ _
    have := mul_nonneg hsh.le (sub_nonneg.2 h1)
    show wV - h * (1 - _) ≤ wA - s * _
    nlinarith [key (bar wA s wV h)]

theorem conv_flat {ρ : E → ℝ} (h1 : ∑ e, ρ e = 1) {k : ℝ} (hk : k ≠ 0) (r : E → ℝ) :
    conv (fun e => k * ρ e) r = ∑ e, r e * ρ e := by
  unfold conv
  rw [← mul_sum, h1, mul_one, div_eq_iff hk, sum_mul]
  exact sum_congr rfl fun e _ => by ring

theorem flat_sup {ρ : E → ℝ} (h1 : ∑ e, ρ e = 1) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (r r' : E → ℝ) :
    Sup univ (wt (fun e => p * ρ e) (fun e => (1 - p) * ρ e) χA χV) (lvl (fun e => p * ρ e) (fun e => (1 - p) * ρ e) wA s wV h r')
      (lvl (fun e => p * ρ e) (fun e => (1 - p) * ρ e) wA s wV h r) ↔
    Sup univ ![χA, p * χV] (lev (fun c => wA - s * c) (fun c => wV - h * (1 - c)) (∑ e, r' e * ρ e))
      (lev (fun c => wA - s * c) (fun c => wV - h * (1 - c)) (∑ e, r e * ρ e)) := by
  have a := fun r => conv_flat h1 hp.1.ne' r
  have b := fun r => conv_flat h1 (sub_pos.2 hp.2).ne' r
  have key : ∀ (r : E → ℝ) k, ∑ i, wt (fun e => p * ρ e) (fun e => (1 - p) * ρ e) χA χV i *
      min (lvl (fun e => p * ρ e) (fun e => (1 - p) * ρ e) wA s wV h r i) k =
      ∑ i, (![χA, p * χV] : Fin 2 → ℝ) i * min (lev (fun c => wA - s * c) (fun c => wV - h * (1 - c)) (∑ e, r e * ρ e) i) k := by
    intro r k
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, wt, lvl, lev, a, b, ← mul_sum, h1, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  simp only [sup_iff_caps, key]

end Tables

theorem post_lt_iff {E : Type} {pG pI : E → ℝ} {e e' : E} (h1 : 0 < pG e + pI e) (h2 : 0 < pG e' + pI e') :
    pG e / (pG e + pI e) < pG e' / (pG e' + pI e') ↔ pG e * pI e' < pG e' * pI e := by
  rw [div_lt_div_iff₀ h1 h2]; constructor <;> intro h <;> linarith

section InContract

variable {W : World} {C : Contract W} {E : Type} [Fintype E] {cap : W.Being → Prop}
  {pG pI r : E → ℝ} {χA χV wA s wV h : ℝ} {law : (E → ℝ) → C.Law}

structure Averaged (C : Contract W) (cap : W.Being → Prop) (law : (E → ℝ) → C.Law) (pG pI : E → ℝ)
    (χA χV wA s wV h : ℝ) : Prop where
  hs : 0 < s
  hh : 0 < h
  hA : 0 < χA
  hV : 0 < χV
  G0 : ∀ e, 0 ≤ pG e
  I0 : ∀ e, 0 ≤ pI e
  hG : 0 < ∑ e, pG e
  hI : 0 < ∑ e, pI e
  feasible : ∀ r, (∀ e, r e ∈ Set.Icc (0 : ℝ) 1) → law r ∈ C.feasible
  gives : ∀ r r', (∀ e, r e ∈ Set.Icc (0 : ℝ) 1) → (∀ e, r' e ∈ Set.Icc (0 : ℝ) 1) →
    OnLots C (C.apgProfile cap (C.welfare (law r))) (C.apgProfile cap (C.welfare (law r'))) univ (wt pG pI χA χV)
      (lvl pG pI wA s wV h r) (lvl pG pI wA s wV h r')

variable (T : Averaged C cap law pG pI χA χV wA s wV h)
include T

theorem stronger_first (hr : ∀ e, r e ∈ Set.Icc (0 : ℝ) 1) (hj : C.JustifiedAPG cap (law r)) {e e' : E}
    (hlt : pG e * pI e' < pG e' * pI e) (he : 0 < r e) : r e' = 1 := by
  classical
  by_contra hne
  obtain ⟨r', hr', hs⟩ := shift (wA := wA) (wV := wV) (h := h) T.hs T.hA T.hV T.hG T.hI T.G0 T.I0 hr hlt he
    (lt_of_le_of_ne (hr e').2 hne)
  exact hj.2 _ (T.feasible r' hr') ((superiorP_iff (T.gives r' r hr' hr)).2 hs)

theorem freedom_bound [DecidableEq E] {compt : C.State → W.Being → Prop} (hr : ∀ e, r e ∈ Set.Icc (0 : ℝ) 1) {e : E}
    (he : 0 < r e) (hp : 0 < pG e + pI e) {b : W.Being} {x : W.Liberty} (hx : ¬ C.free (law r) b x)
    (hl : ExactLift C (law r) b x (law (Function.update r e 0))) (hF : FreedomTest C compt (law r)) :
    χA * s / (χV * h) < pG e / (pG e + pI e) := by
  have hr' : ∀ x, Function.update r e 0 x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    by_cases hxe : x = e
    · rw [hxe, Function.update_self]; exact ⟨le_rfl, zero_le_one⟩
    · rw [Function.update_of_ne hxe]; exact hr x
  rw [div_lt_div_iff₀ (mul_pos T.hV T.hh) hp]
  by_contra hc
  push Not at hc
  refine GroupLift.fails_of_lift hx hl (T.feasible _ hr') (Filter.Eventually.frequently ?_) hF
  obtain ⟨k, g, hkg⟩ := T.gives r (Function.update r e 0) hr hr'
  filter_upwards [hkg] with n hn
  have h1 := (hn.2 id).1
  have h2 := (hn.2 id).2
  change C.valueAPG cap n id (law r) = _ at h1
  change C.valueAPG cap n id (law (Function.update r e 0)) = _ at h2
  rw [valueAPG_id] at h1 h2
  unfold GroupLift.change
  rw [h1, h2]
  simp only [id]
  rw [total T.hG T.hI, total T.hG T.hI]
  have e1 : ∑ y, r y * (χV * h * pG y - χA * s * (pG y + pI y)) - ∑ y, Function.update r e 0 y *
      (χV * h * pG y - χA * s * (pG y + pI y)) = r e * (χV * h * pG e - χA * s * (pG e + pI e)) := by
    rw [← sum_sub_distrib, sum_eq_single e]
    · rw [Function.update_self]; ring
    · intro y _ hy; rw [Function.update_of_ne hy]; ring
    · intro h; exact absurd (mem_univ e) h
  have h3 : r e * (χV * h * pG e - χA * s * (pG e + pI e)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos he.le (by linarith)
  nlinarith [mul_nonneg hn.1.le (by linarith : 0 ≤ ∑ y, Function.update r e 0 y *
      (χV * h * pG y - χA * s * (pG y + pI y)) - ∑ y, r y * (χV * h * pG y - χA * s * (pG y + pI y)))]

end InContract

section NoEvidence

variable {W : World} {C : Contract W} {E : Type} [Fintype E] {cap : W.Being → Prop}
  {ρ r : E → ℝ} {p χA χV wA s wV h : ℝ} {law : (E → ℝ) → C.Law}

theorem no_evidence_iff (h1 : ∑ e, ρ e = 1) (hρ : ∀ e, 0 ≤ ρ e) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (T : Averaged C cap law (fun e => p * ρ e) (fun e => (1 - p) * ρ e) χA χV wA s wV h)
    (hr : ∀ e, r e ∈ Set.Icc (0 : ℝ) 1) :
    (p < χA * s / (χV * h) → ((∀ r', (∀ e, r' e ∈ Set.Icc (0 : ℝ) 1) → ¬ C.SuperiorAPG cap (law r') (law r)) ↔
      ∑ e, r e * ρ e ≤ bar wA s wV h)) ∧
    (χA * s / (χV * h) < p → ((∀ r', (∀ e, r' e ∈ Set.Icc (0 : ℝ) 1) → ¬ C.SuperiorAPG cap (law r') (law r)) ↔
      bar wA s wV h ≤ ∑ e, r e * ρ e)) := by
  have hvh := mul_pos T.hV T.hh
  have hmem : ∀ r : E → ℝ, (∀ e, r e ∈ Set.Icc (0 : ℝ) 1) → ∑ e, r e * ρ e ∈ Set.Icc (0 : ℝ) 1 := fun r hr =>
    ⟨sum_nonneg fun e _ => mul_nonneg (hr e).1 (hρ e),
      (sum_le_sum fun e _ => mul_le_of_le_one_left (hρ e) (hr e).2).trans h1.le⟩
  have hsup : ∀ r', (∀ e, r' e ∈ Set.Icc (0 : ℝ) 1) → (C.SuperiorAPG cap (law r') (law r) ↔
      Sup univ ![χA, p * χV] (lev (fun c => wA - s * c) (fun c => wV - h * (1 - c)) (∑ e, r' e * ρ e))
        (lev (fun c => wA - s * c) (fun c => wV - h * (1 - c)) (∑ e, r e * ρ e))) := fun r' hr' =>
    (superiorP_iff (T.gives r' r hr' hr)).trans (flat_sup h1 hp r r')
  have hall : (∀ r', (∀ e, r' e ∈ Set.Icc (0 : ℝ) 1) → ¬ C.SuperiorAPG cap (law r') (law r)) ↔
      ∀ c ∈ Set.Icc (0 : ℝ) 1, ¬ Sup univ ![χA, p * χV] (lev (fun c => wA - s * c) (fun c => wV - h * (1 - c)) c)
        (lev (fun c => wA - s * c) (fun c => wV - h * (1 - c)) (∑ e, r e * ρ e)) := by
    constructor
    · intro H c hc hs
      have hconst : ∑ e, c * ρ e = c := by rw [← mul_sum, h1, mul_one]
      exact H (fun _ => c) (fun _ => hc) ((hsup _ fun _ => hc).2 (by rwa [hconst]))
    · intro H r' hr' hs
      exact H _ (hmem r' hr') ((hsup r' hr').1 hs)
  have hb := bar_mem (wA := wA) (s := s) (wV := wV) (h := h)
  constructor
  · intro hlt
    rw [lt_div_iff₀ hvh] at hlt
    have hsh := lots_shape (wA := wA) (wV := wV) T.hs T.hh T.hA (mul_pos hp.1 T.hV) subset_rfl
      (m := 0) ⟨le_rfl, zero_le_one⟩ hb (Or.inl ⟨by linarith, rfl⟩)
    rw [hall, LevelRange.menu_iff hsh (hmem r hr), min_eq_left hb.1, max_eq_right hb.1]
    exact and_iff_right (hmem r hr).1
  · intro hlt
    rw [div_lt_iff₀ hvh] at hlt
    have hsh := lots_shape (wA := wA) (wV := wV) T.hs T.hh T.hA (mul_pos hp.1 T.hV) subset_rfl
      (m := 1) ⟨zero_le_one, le_rfl⟩ hb (Or.inr ⟨by linarith, rfl⟩)
    rw [hall, LevelRange.menu_iff hsh (hmem r hr), min_eq_right hb.2, max_eq_left hb.2]
    exact and_iff_left (hmem r hr).2

theorem bar_example : bar (-1) 1 0 2 = 1 / 3 := by unfold bar; norm_num

end NoEvidence

section Trials

variable {W : World} {C : Contract W} {E : Type} [DecidableEq E] (T : Trial C E)

theorem net_pos_iff {e : E} (hp : 0 < T.pG e + T.pI e) : 0 < T.net id e ↔ T.tOf id < T.post e := by
  rw [T.tOf_id, Trial.post, div_lt_div_iff₀ (mul_pos (C.chance_pos _) T.harm_pos) hp]
  unfold Trial.net
  rw [T.cost₁_id, T.cost₂_id]
  constructor <;> intro h <;> linarith

theorem tstar_justified [Fintype E] {cap : W.Being → Prop} (hall : ∀ l ∈ C.feasible, ∃ r, l = T.law r)
    (hties : ∀ e, T.net id e ≠ 0) : C.JustifiedAPG cap (T.law (T.thr id)) := by
  refine ⟨T.law_feasible _, fun l hl hs => ?_⟩
  obtain ⟨r, rfl⟩ := hall l hl
  by_cases hr : r = T.thr id
  · subst hr; exact CoreOD.superiorP_irrefl _ hs
  · have hlt := T.strictly_worse id r (by
      by_contra hc
      push Not at hc
      refine hr (Finset.ext fun e => ⟨fun h => mem_filter.2 ⟨mem_univ e, lt_of_le_of_ne (hc.1 e h) (hties e).symm⟩, fun h => ?_⟩)
      by_contra hne
      exact absurd (mem_filter.1 h).2 (not_lt.2 (hc.2 e hne)))
    obtain ⟨n, h1, h2⟩ := (hlt.and (PrefersP.apply hs.1 id chooser_id)).exists
    change C.valueAPG cap n id _ ≤ C.valueAPG cap n id _ at h2
    rw [valueAPG_id, valueAPG_id] at h2
    linarith

theorem trial_freedom_bound {compt : C.State → W.Being → Prop} {r : Finset E} {e : E} (he : e ∈ r)
    (hp : 0 < T.pG e + T.pI e) {b : W.Being} {x : W.Liberty} (hx : ¬ C.free (T.law r) b x)
    (hl : ExactLift C (T.law r) b x (T.law (r.erase e))) (hF : FreedomTest C compt (T.law r)) :
    T.tOf id < T.post e := by
  rw [← net_pos_iff T hp]
  by_contra hc
  refine GroupLift.fails_of_lift hx hl (T.law_feasible _) (Filter.Eventually.frequently ?_) hF
  filter_upwards [T.eventually_value_eq id] with n hn
  unfold GroupLift.change
  rw [hn r, hn (r.erase e)]
  unfold Trial.gain
  have := sum_erase_add r (T.net id) he
  linarith

theorem not_kept_below {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law}
    {compt : C.State → W.Being → Prop} {t : ℝ} {l l' : C.Law} (hl' : l' ∈ S) (hF : ¬ FreedomTest C compt l)
    (hF' : FreedomTest C compt l') (hS : SufferingTest C A S l → SufferingTest C A S l')
    (hR : AlikeReading.RightsTestR C A l → AlikeReading.RightsTestR C A l') (hfl : Floor C t l → Floor C t l') :
    l ∉ OrderOfDecision C A S compt t := by
  rintro ⟨-, hn⟩
  refine hn l' hl' ⟨fun P hP h => ?_, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)), hF', hF⟩
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  exacts [hS h, hF', hR h, hfl h]

end Trials

section Drawn

variable {W : World} {C : Contract W} {E : Type} [Fintype E] [DecidableEq E] {cap : W.Being → Prop}
  {pG pI r : E → ℝ} {χ n a s h : ℝ} {law : (E → ℝ) → C.Law}

noncomputable def dlvl (pG pI : E → ℝ) (n a s h : ℝ) (r : E → ℝ) : Fin 2 → ℝ :=
  ![a - s * ∑ e, r e * pG e, a - (h * ∑ e, (1 - r e) * pG e + s * ∑ e, r e * pI e) / n]

structure Drawn (C : Contract W) (cap : W.Being → Prop) (law : (E → ℝ) → C.Law) (pG pI : E → ℝ) (χ n a s h : ℝ) : Prop where
  hs : 0 < s
  hh : 0 < h
  hχ : 0 < χ
  hn : 0 < n
  G0 : ∀ e, 0 ≤ pG e
  I0 : ∀ e, 0 ≤ pI e
  feasible : ∀ r, (∀ e, r e ∈ Set.Icc (0 : ℝ) 1) → law r ∈ C.feasible
  gives : ∀ r r', (∀ e, r e ∈ Set.Icc (0 : ℝ) 1) → (∀ e, r' e ∈ Set.Icc (0 : ℝ) 1) →
    OnLots C (C.apgProfile cap (C.welfare (law r))) (C.apgProfile cap (C.welfare (law r'))) univ ![χ, χ * n]
      (dlvl pG pI n a s h r) (dlvl pG pI n a s h r')

theorem Drawn.bound (T : Drawn C cap law pG pI χ n a s h) (hr : ∀ e, r e ∈ Set.Icc (0 : ℝ) 1)
    (hj : C.JustifiedAPG cap (law r)) {e : E} (hp : 0 < pG e + pI e) (he : pG e / (pG e + pI e) ≤ s / (s + h)) : r e = 0 := by
  have hs := T.hs
  have hh := T.hh
  by_contra hne
  have hpos : 0 < r e := lt_of_le_of_ne (hr e).1 (Ne.symm hne)
  rw [div_le_div_iff₀ hp (by linarith)] at he
  have hbal : h * pG e ≤ s * pI e := by linarith
  have hr' : ∀ x, Function.update r e 0 x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    by_cases hxe : x = e
    · rw [hxe, Function.update_self]; exact ⟨le_rfl, zero_le_one⟩
    · rw [Function.update_of_ne hxe]; exact hr x
  have hup : ∀ (g : ℝ → E → ℝ), ∑ x, g (r x) x - ∑ x, g (Function.update r e 0 x) x = g (r e) e - g 0 e := by
    intro g
    rw [← sum_sub_distrib, sum_eq_single e]
    · rw [Function.update_self]
    · intro y _ hy; rw [Function.update_of_ne hy]; ring
    · intro h; exact absurd (mem_univ e) h
  have u1 := hup fun c x => c * pG x
  have u2 := hup fun c x => (1 - c) * pG x
  have u3 := hup fun c x => c * pI x
  have d0 : dlvl pG pI n a s h (Function.update r e 0) 0 - dlvl pG pI n a s h r 0 = s * (r e * pG e) := by
    simp only [dlvl, Matrix.cons_val_zero]; linear_combination s * u1
  have d1 : dlvl pG pI n a s h (Function.update r e 0) 1 - dlvl pG pI n a s h r 1 = r e * (s * pI e - h * pG e) / n := by
    simp only [dlvl, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [eq_div_iff T.hn.ne']
    have := T.hn.ne'
    field_simp
    linear_combination h * u2 + s * u3
  have h0 : 0 ≤ s * (r e * pG e) := mul_nonneg hs.le (mul_nonneg hpos.le (T.G0 e))
  have h1 : 0 ≤ r e * (s * pI e - h * pG e) / n := div_nonneg (mul_nonneg hpos.le (by linarith)) T.hn.le
  have hwn := mul_pos T.hχ T.hn
  have hsup : Sup univ ![χ, χ * n] (dlvl pG pI n a s h (Function.update r e 0)) (dlvl pG pI n a s h r) := by
    have hw : ∀ i ∈ (univ : Finset (Fin 2)), 0 ≤ (![χ, χ * n] : Fin 2 → ℝ) i := fun i _ => by
      fin_cases i
      · exact T.hχ.le
      · exact hwn.le
    have hle : ∀ i ∈ (univ : Finset (Fin 2)), dlvl pG pI n a s h r i ≤ dlvl pG pI n a s h (Function.update r e 0) i := by
      intro i _
      fin_cases i
      · show dlvl _ _ _ _ _ _ _ 0 ≤ dlvl _ _ _ _ _ _ _ 0; linarith
      · show dlvl _ _ _ _ _ _ _ 1 ≤ dlvl _ _ _ _ _ _ _ 1; linarith
    rcases eq_or_lt_of_le (T.G0 e) with hz | hz
    · refine sup_of_le hw hle (mem_univ 1) hwn ?_
      have hI : 0 < pI e := by linarith
      have : 0 < r e * (s * pI e - h * pG e) / n := by
        rw [← hz]; exact div_pos (mul_pos hpos (by nlinarith)) T.hn
      linarith
    · refine sup_of_le hw hle (mem_univ 0) T.hχ ?_
      have := mul_pos hs (mul_pos hpos hz)
      linarith
  exact hj.2 _ (T.feasible _ hr') ((superiorP_iff (T.gives _ _ hr' hr)).2 hsup)

theorem drawn_below_tstar (hs : 0 < s) (hh : 0 < h) : s / (s + h) < s / h :=
  div_lt_div_of_pos_left hs hh (by linarith)

end Drawn

namespace Example

open ThresholdPolicies TrialAveraged

noncomputable def q (p : ℝ) (x : Fin 2 × Fin 2) : ℝ := ![p, 1 - p] x.1 * ![1 / 3, 2 / 3] x.2

theorem q_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : Fin 2 × Fin 2) : 0 < q p x := by
  obtain ⟨k, e⟩ := x
  have h1 := hp.1
  have h2 := sub_pos.2 hp.2
  fin_cases k <;> fin_cases e <;> simp [q] <;> linarith

noncomputable def chance (r : Finset (Fin 2)) : ℝ := (if (0 : Fin 2) ∈ r then 1 / 3 else 0) + if (1 : Fin 2) ∈ r then 2 / 3 else 0

variable {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)

include hp in
theorem conv_eq (r : Finset (Fin 2)) (k : Fin 2) : TrialAveraged.conv (q p) r k = chance r := by
  have h1 := hp.1.ne'
  have h2 := (sub_pos.2 hp.2).ne'
  unfold TrialAveraged.conv chance q
  fin_cases k <;> simp <;> split_ifs <;> field_simp <;> ring_nf

theorem lots (r r' : Finset (Fin 2)) :
    OnLots (K (q_pos hp)) ((K (q_pos hp)).apgProfile everyone ((K (q_pos hp)).welfare r))
      ((K (q_pos hp)).apgProfile everyone ((K (q_pos hp)).welfare r')) univ ![1 / 2, p * 1]
      (lev (fun c => -1 - 1 * c) (fun c => 0 - 2 * (1 - c)) (chance r))
      (lev (fun c => -1 - 1 * c) (fun c => 0 - 2 * (1 - c)) (chance r')) := by
  have key : ∀ r, ∀ n φ, (K (q_pos hp)).valueAPG everyone n φ r = 1 * ∑ i, (![1 / 2, p * 1] : Fin 2 → ℝ) i *
      φ (lev (fun c => -1 - 1 * c) (fun c => 0 - 2 * (1 - c)) (chance r) i) + (3 / 2 - p) * φ 0 := by
    intro r n φ
    rw [value_formula, conv_eq hp, conv_eq hp]
    have e1 : -1 - 1 * chance r = -1 - chance r := by ring
    have e2 : 0 - 2 * (1 - chance r) = -2 * (1 - chance r) := by ring
    simp only [Fin.sum_univ_two, lev, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2, q]
    ring
  exact ⟨fun _ => 1, fun _ φ => (3 / 2 - p) * φ 0, Filter.Eventually.of_forall fun n => ⟨one_pos, fun φ =>
    ⟨key r n φ, key r' n φ⟩⟩⟩

theorem chances : chance ∅ = 0 ∧ chance {0} = 1 / 3 ∧ chance {1} = 2 / 3 ∧ chance univ = 1 := by
  unfold chance; norm_num

theorem lot_justified (h4 : p < 1 / 4) (r : Finset (Fin 2)) :
    (K (q_pos hp)).JustifiedAPG everyone r ↔ r = ∅ ∨ r = {0} := by
  obtain ⟨c0, c1, c2, c3⟩ := chances
  have hS : ({0, 1 / 3, 2 / 3, 1} : Set ℝ) ⊆ Set.Icc 0 1 := by
    rintro x (rfl | rfl | rfl | rfl) <;> constructor <;> norm_num
  have hc : ∀ r, chance r ∈ ({0, 1 / 3, 2 / 3, 1} : Set ℝ) := fun r => by
    rcases rules_four r with rfl | rfl | rfl | rfl
    · rw [c0]; simp
    · rw [c1]; simp
    · rw [c2]; simp
    · rw [c3]; simp
  have hsh := lots_shape (S := {0, 1 / 3, 2 / 3, 1}) (χA := 1 / 2) (χV := 1) (wA := -1) (s := 1) (wV := 0) (h := 2) (p := p)
    (m := 0) one_pos two_pos (by norm_num) (by linarith [hp.1]) hS (by simp) (by rw [bar_example]; simp)
    (Or.inl ⟨by linarith, rfl⟩)
  have hj : (K (q_pos hp)).JustifiedAPG everyone r ↔ chance r ≤ 1 / 3 := by
    have h1 := LevelRange.menu_iff hsh (hc r)
    rw [bar_example, min_eq_left (by norm_num), max_eq_right (by norm_num), and_iff_right (hS (hc r)).1] at h1
    rw [← h1]
    constructor
    · intro h c hcS hs
      obtain ⟨r', rfl⟩ : ∃ r', chance r' = c := by
        rcases hcS with rfl | rfl | rfl | rfl
        exacts [⟨∅, c0⟩, ⟨{0}, c1⟩, ⟨{1}, c2⟩, ⟨univ, c3⟩]
      exact h.2 r' (Set.mem_univ _) ((superiorP_iff (lots hp r' r)).2 hs)
    · exact fun h => ⟨Set.mem_univ _, fun r' _ hs => h _ (hc r') ((superiorP_iff (lots hp r' r)).1 hs)⟩
  rw [hj]
  rcases rules_four r with rfl | rfl | rfl | rfl
  · rw [c0]; exact iff_of_true (by norm_num) (Or.inl rfl)
  · rw [c1]; exact iff_of_true le_rfl (Or.inr rfl)
  · rw [c2]; exact iff_of_false (by norm_num) (by decide)
  · rw [c3]; exact iff_of_false (by norm_num) (by decide)

end Example

end Lex.AveragedConvictions
