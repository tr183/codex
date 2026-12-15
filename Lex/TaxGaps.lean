import Lex.Tax
import Lex.Bridges
import Lex.Family
import Lex.ThreeActors
import Lex.TaxAdmin
import Lex.Transitions
import Lex.Lineages
import Lex.GeneralTheorems

open Finset Filter

namespace Lex.TaxGaps

open Contract Tax

section Copies

variable {vL vH : ℝ → ℝ}

theorem improve_mean_w {wL wH nL nH E : ℝ} {A : Alloc} {yL' yH' g' : ℝ} (hn : 0 < nL + nH) :
    vval vL vH id wL wH (improve vL vH nL nH E A yL' yH' g') =
      vval vL vH id wL wH A + (UH vH A - UL vL A - g') * (wL * nH - wH * nL) / (nL + nH) +
        (wL + wH) * slack vL vH nL nH E A yL' yH' := by
  unfold vval
  rw [improve_UL, improve_UH]
  simp only [id]
  field_simp
  ring

theorem improve_prefers_w {wL wH nL nH E : ℝ} {A : Alloc} {yL' yH' g' : ℝ} (hwL : 0 ≤ wL) (hwH : 0 ≤ wH)
    (hnL : 0 < nL) (hnH : 0 < nH) (hρ : wH * nL ≤ wL * nH) (hb : Budget nL nH E A) (h0 : 0 ≤ g')
    (hg : g' ≤ UH vH A - UL vL A) (hs : surp vL vH nL nH A.yL A.yH ≤ surp vL vH nL nH yL' yH') {φ : ℝ → ℝ}
    (hφ : Chooser φ) : vval vL vH φ wL wH A ≤ vval vL vH φ wL wH (improve vL vH nL nH E A yL' yH' g') := by
  have hn : 0 < nL + nH := by linarith
  have hδ := slack_nonneg hn hb hs
  set δ := slack vL vH nL nH E A yL' yH'
  set g := UH vH A - UL vL A with hgdef
  set x := UL vL A + nH * (g - g') / (nL + nH)
  set y := UH vH A - nL * (g - g') / (nL + nH)
  have hx1 : UL vL A ≤ x := by
    have : 0 ≤ nH * (g - g') / (nL + nH) := div_nonneg (mul_nonneg hnH.le (by linarith)) hn.le
    linarith
  have hy1 : y ≤ UH vH A := by
    have : 0 ≤ nL * (g - g') / (nL + nH) := div_nonneg (mul_nonneg hnL.le (by linarith)) hn.le
    linarith
  have hxy : y - x = g' := by
    simp only [x, y, g]; field_simp; ring
  have hm : wL * UL vL A + wH * UH vH A ≤ wL * x + wH * y := by
    have e : wL * x + wH * y - (wL * UL vL A + wH * UH vH A) = (g - g') * (wL * nH - wH * nL) / (nL + nH) := by
      simp only [x, y]; field_simp; ring
    have : 0 ≤ (g - g') * (wL * nH - wH * nL) / (nL + nH) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hn.le
    linarith
  have key := two_contract hφ hwL hwH hx1 (by linarith) (by linarith) hy1 hm
  unfold vval
  rw [improve_UL, improve_UH]
  calc wL * φ (UL vL A) + wH * φ (UH vH A) ≤ wL * φ x + wH * φ y := key
    _ ≤ wL * φ (x + δ) + wH * φ (y + δ) := by
      have h1 := hφ.1 (show x ≤ x + δ by linarith)
      have h2 := hφ.1 (show y ≤ y + δ by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h1 hwL, mul_le_mul_of_nonneg_left h2 hwH]

theorem improve_util_lt {wL wH nL nH E : ℝ} {A : Alloc} {yL' yH' g' : ℝ} (hn : 0 < nL + nH)
    (hρ : wL * nH < wH * nL) (hg : g' < UH vH A - UL vL A) (hδ : slack vL vH nL nH E A yL' yH' = 0) :
    vval vL vH id wL wH (improve vL vH nL nH E A yL' yH' g') < vval vL vH id wL wH A := by
  rw [improve_mean_w hn, hδ, mul_zero, add_zero]
  have : (UH vH A - UL vL A - g') * (wL * nH - wH * nL) / (nL + nH) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hn
  linarith

theorem min_strict_w {wL wH : ℝ} (hwL : 0 < wL) (hwH : 0 ≤ wH) {A A' : Alloc} (hlt : UL vL A < UL vL A')
    (hord : UL vL A' ≤ UH vH A') :
    vval vL vH (fun z => min z (UL vL A')) wL wH A < vval vL vH (fun z => min z (UL vL A')) wL wH A' :=
  min_strict hwL hwH hlt hord

variable {yLs yHs : ℝ}

theorem top_undistorted_w (hS : Screening vL vH yLs yHs) {wL wH nL nH E : ℝ} (hwL : 0 < wL) (hwH : 0 < wH)
    (hnL : 0 < nL) (hnH : 0 < nH) (hρ : wH * nL ≤ wL * nH) {A : Alloc} (hA : Admissible vL vH nL nH E A)
    (hy : A.yH ≠ yHs) :
    ∃ A', Admissible vL vH nL nH E A' ∧ A'.yH = yHs ∧
      (∀ φ, Chooser φ → vval vL vH φ wL wH A ≤ vval vL vH φ wL wH A') ∧
      vval vL vH id wL wH A < vval vL vH id wL wH A' := by
  have hn : 0 < nL + nH := by linarith
  obtain ⟨hic, hb, hyL0, hyH0⟩ := hA
  obtain ⟨hlo, hhi⟩ := ic_iff.1 hic
  set g := UH vH A - UL vL A
  set yL' := min A.yL yHs
  have hyL'0 : 0 ≤ yL' := le_min hyL0 hS.top_nonneg
  have hD1 : D vL vH yL' ≤ D vL vH A.yL := hS.cross_mono _ _ hyL'0 (min_le_left _ _)
  have hD2 : D vL vH yL' ≤ D vL vH yHs := hS.cross_mono _ _ hyL'0 (min_le_right _ _)
  have hsL : yL' - vL yL' ≥ A.yL - vL A.yL := by
    rcases le_total A.yL yHs with h | h
    · simp [yL', min_eq_left h]
    · rw [show yL' = yHs from min_eq_right h]; exact hS.low_falls _ h
  have hsH : A.yH - vH A.yH < yHs - vH yHs := hS.top_unique _ hyH0 hy
  have hs : surp vL vH nL nH A.yL A.yH < surp vL vH nL nH yL' yHs := by
    unfold surp; nlinarith [mul_le_mul_of_nonneg_left hsL hnL.le, mul_lt_mul_of_pos_left hsH hnH]
  have hg0 : 0 ≤ min g (D vL vH yHs) :=
    le_min ((hS.cross_nonneg _ hyL0).trans hlo) (hS.cross_nonneg _ hS.top_nonneg)
  refine ⟨improve vL vH nL nH E A yL' yHs (min g (D vL vH yHs)),
    improve_admissible hn hyL'0 hS.top_nonneg (le_min (hD1.trans hlo) hD2) (min_le_right _ _), rfl,
    fun φ hφ => improve_prefers_w hwL.le hwH.le hnL hnH hρ hb hg0 (min_le_left _ _) hs.le hφ, ?_⟩
  rw [improve_mean_w hn]
  have h1 := slack_pos hn hb hs
  have h2 : 0 ≤ (g - min g (D vL vH yHs)) * (wL * nH - wH * nL) / (nL + nH) :=
    div_nonneg (mul_nonneg (by linarith [min_le_left g (D vL vH yHs)]) (by linarith)) hn.le
  have h3 : 0 < (wL + wH) * slack vL vH nL nH E A yL' yHs := mul_pos (by linarith) h1
  linarith

theorem ic_binds_w {wL wH nL nH E : ℝ} (hwL : 0 < wL) (hwH : 0 < wH) (hnL : 0 < nL) (hnH : 0 < nH)
    (hρ : wH * nL ≤ wL * nH) (hS : ∀ y, 0 ≤ y → 0 ≤ D vL vH y) {A : Alloc} (hA : Admissible vL vH nL nH E A)
    (hslack : D vL vH A.yL < UH vH A - UL vL A) :
    ∃ A', Admissible vL vH nL nH E A' ∧ UH vH A' - UL vL A' = D vL vH A.yL ∧ UL vL A < UL vL A' ∧
      (∀ φ, Chooser φ → vval vL vH φ wL wH A ≤ vval vL vH φ wL wH A') ∧
      ∃ φ, Chooser φ ∧ vval vL vH φ wL wH A < vval vL vH φ wL wH A' := by
  have hn : 0 < nL + nH := by linarith
  obtain ⟨hic, hb, hyL0, hyH0⟩ := hA
  obtain ⟨hlo, hhi⟩ := ic_iff.1 hic
  set A' := improve vL vH nL nH E A A.yL A.yH (D vL vH A.yL)
  have hδ : 0 ≤ slack vL vH nL nH E A A.yL A.yH := slack_nonneg hn hb le_rfl
  have hgap : UH vH A' - UL vL A' = D vL vH A.yL := improve_gap hn
  have hlt : UL vL A < UL vL A' := by
    show UL vL A < UL vL (improve vL vH nL nH E A A.yL A.yH (D vL vH A.yL))
    rw [improve_UL]
    have : 0 < nH * (UH vH A - UL vL A - D vL vH A.yL) / (nL + nH) :=
      div_pos (mul_pos hnH (by linarith)) hn
    linarith
  refine ⟨A', improve_admissible hn hyL0 hyH0 le_rfl (hlo.trans hhi), hgap, hlt,
    fun φ hφ => improve_prefers_w hwL.le hwH.le hnL hnH hρ hb (hS _ hyL0) hslack.le le_rfl hφ,
    fun z => min z (UL vL A'), chooser_min _, min_strict_w hwL hwH.le hlt ?_⟩
  linarith [hS _ hyL0]

theorem lf_ordered (hS : Screening vL vH yLs yHs) {nL nH E : ℝ} :
    UL vL (lf nL nH E yLs yHs) ≤ UH vH (lf nL nH E yLs yHs) := by
  have h1 : yLs - vH yLs ≤ yHs - vH yHs := by
    rcases eq_or_ne yLs yHs with e | e
    · rw [e]
    · exact (hS.top_unique _ hS.low_nonneg e).le
  have h2 := hS.cross_nonneg _ hS.low_nonneg
  unfold D at h2
  simp only [UL, UH, lf]
  linarith

theorem costless_redistribution_w (hS : Screening vL vH yLs yHs) (hne : yLs ≠ yHs) {wL wH nL nH E : ℝ}
    (hwL : 0 < wL) (hwH : 0 < wH) (hnL : 0 < nL) (hnH : 0 < nH) (hρ : wH * nL ≤ wL * nH) :
    ∃ R, Admissible vL vH nL nH E R ∧
      (∀ φ, Chooser φ → vval vL vH φ wL wH (lf nL nH E yLs yHs) ≤ vval vL vH φ wL wH R) ∧
      ∃ φ, Chooser φ ∧ vval vL vH φ wL wH (lf nL nH E yLs yHs) < vval vL vH φ wL wH R := by
  have hn : 0 < nL + nH := by linarith
  have hLA := lf_admissible hS (E := E) hn
  have hgap : UH vH (lf nL nH E yLs yHs) - UL vL (lf nL nH E yLs yHs) = (yHs - vH yHs) - (yLs - vL yLs) := by
    simp only [UL, UH, lf]; ring
  have hslackIC : D vL vH yLs < UH vH (lf nL nH E yLs yHs) - UL vL (lf nL nH E yLs yHs) := by
    rw [hgap]; have := hS.top_unique yLs hS.low_nonneg hne; unfold D; linarith
  obtain ⟨R, hR, hgR, hlt, hle, hstr⟩ := ic_binds_w hwL hwH hnL hnH hρ hS.cross_nonneg hLA hslackIC
  exact ⟨R, hR, hle, hstr⟩

theorem lf_unbeaten_w (hS : Screening vL vH yLs yHs) {wL wH nL nH E : ℝ} (hwL : 0 < wL) (hwH : 0 < wH)
    (hnL : 0 < nL) (hnH : 0 < nH) (hρ : wL * nH < wH * nL) {A : Alloc} (hA : Admissible vL vH nL nH E A)
    (hle : ∀ φ, Chooser φ → vval vL vH φ wL wH (lf nL nH E yLs yHs) ≤ vval vL vH φ wL wH A)
    (hlt : ∃ φ, Chooser φ ∧ vval vL vH φ wL wH (lf nL nH E yLs yHs) < vval vL vH φ wL wH A) : False := by
  have hn : 0 < nL + nH := by linarith
  set L := lf nL nH E yLs yHs with hL
  have hord := lf_ordered hS (nL := nL) (nH := nH) (E := E)
  rw [← hL] at hord

  have hge : UL vL L ≤ UL vL A := by
    by_contra hc; push Not at hc
    have k := hle (fun z => min z (UL vL L)) (chooser_min _)
    unfold vval at k
    dsimp only at k
    rw [min_self, min_eq_right hord] at k
    have h1 : min (UL vL A) (UL vL L) = UL vL A := min_eq_left hc.le
    have h2 := min_le_right (UH vH A) (UL vL L)
    rw [h1] at k
    nlinarith [mul_le_mul_of_nonneg_left h2 hwH.le, mul_lt_mul_of_pos_left hc hwL]

  have hsurp : surp vL vH nL nH A.yL A.yH ≤ surp vL vH nL nH yLs yHs := by
    have a1 : A.yL - vL A.yL ≤ yLs - vL yLs := by
      rcases eq_or_ne A.yL yLs with e | e
      · rw [e]
      · exact (hS.low_unique _ hA.2.2.1 e).le
    have a2 : A.yH - vH A.yH ≤ yHs - vH yHs := by
      rcases eq_or_ne A.yH yHs with e | e
      · rw [e]
      · exact (hS.top_unique _ hA.2.2.2 e).le
    unfold surp
    nlinarith [mul_le_mul_of_nonneg_left a1 hnL.le, mul_le_mul_of_nonneg_left a2 hnH.le]
  have hbA := (budget_iff (vL := vL) (vH := vH)).1 hA.2.1
  have hbL : nL * UL vL L + nH * UH vH L + E = surp vL vH nL nH yLs yHs := by
    simp only [hL, UL, UH, lf, surp]; field_simp; ring
  set dL := UL vL A - UL vL L
  set dH := UH vH A - UH vH L
  have hbud : nL * dL + nH * dH ≤ 0 := by simp only [dL, dH]; linarith
  have hdL : 0 ≤ dL := by simp only [dL]; linarith
  rcases hdL.lt_or_eq with hpos | hzero
  ·
    have k := hle id chooser_id
    unfold vval at k; simp only [id] at k
    have hU : wL * dL + wH * dH < 0 := by
      have : nH * (wL * dL + wH * dH) < 0 := by
        nlinarith [mul_le_mul_of_nonneg_left hbud hwH.le, mul_pos hpos (sub_pos.2 hρ)]
      exact neg_of_mul_neg_right this hnH.le
    simp only [dL, dH] at hU
    linarith
  ·
    obtain ⟨φ, hφ, h⟩ := hlt
    have hdH : dH ≤ 0 := by
      have : nH * dH ≤ 0 := by rw [← hzero] at hbud; linarith
      by_contra hc; push Not at hc
      nlinarith [mul_pos hnH hc]
    unfold vval at h
    have e1 : UL vL A = UL vL L := by simp only [dL] at hzero; linarith
    have e2 : φ (UH vH A) ≤ φ (UH vH L) := hφ.1 (by simp only [dH] at hdH; linarith)
    rw [e1] at h
    nlinarith [mul_le_mul_of_nonneg_left e2 hwH.le]

theorem not_laissezFaire_iff_w (hS : Screening vL vH yLs yHs) (hne : yLs ≠ yHs) {wL wH nL nH E : ℝ}
    (hwL : 0 < wL) (hwH : 0 < wH) (hnL : 0 < nL) (hnH : 0 < nH) :
    (∃ R, Admissible vL vH nL nH E R ∧
      (∀ φ, Chooser φ → vval vL vH φ wL wH (lf nL nH E yLs yHs) ≤ vval vL vH φ wL wH R) ∧
      ∃ φ, Chooser φ ∧ vval vL vH φ wL wH (lf nL nH E yLs yHs) < vval vL vH φ wL wH R) ↔
      wH * nL ≤ wL * nH := by
  constructor
  · rintro ⟨R, hR, hle, hlt⟩
    by_contra hc; push Not at hc
    exact lf_unbeaten_w hS hwL hwH hnL hnH hc hR hle hlt
  · intro hρ
    exact costless_redistribution_w hS hne hwL hwH hnL hnH hρ

theorem copies_condition {c k nL nH : ℝ} (hc : 0 < c) (hk : 0 < k) (hnL : 0 < nL) (hnH : 0 < nH) :
    c * nH * nL ≤ c / k * nL * nH ↔ k ≤ 1 := by
  have e : c / k * nL * nH = (c * nH * nL) / k := by field_simp
  rw [e, le_div_iff₀ hk]
  constructor
  · intro h
    have hp : 0 < c * nH * nL := by positivity
    nlinarith
  · intro h
    have hp : 0 < c * nH * nL := by positivity
    nlinarith

end Copies

section CopiesVeil

variable {W : World} {C : Contract W}

structure TwoTypesN (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (vL vH : ℝ → ℝ) (E nL nH : ℝ)
    (alloc : C.Law → Alloc) : Prop where
  wL_pos : 0 < wt C G ty false
  wH_pos : 0 < wt C G ty true
  nL_pos : 0 < nL
  nH_pos : 0 < nH
  inside : ∀ l s b, b ∈ G → C.welfare l s b = if ty b then UH vH (alloc l) else UL vL (alloc l)
  outside : ∀ l l' s b, b ∉ G → C.welfare l s b = C.welfare l' s b
  rich : ∀ A, Admissible vL vH nL nH E A → ∃ l ∈ C.feasible, alloc l = A

variable {G : Finset W.Being} {ty : W.Being → Bool} {vL vH : ℝ → ℝ} {E nL nH : ℝ} {alloc : C.Law → Alloc}

theorem TwoTypesN.group_value (hT : TwoTypesN C G ty vL vH E nL nH alloc) (φ : ℝ → ℝ) (l : C.Law)
    (s : C.State) :
    ∑ b ∈ G, C.chance b * φ (C.welfare l s b) =
      vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) :=
  Tax.group_value_of_inside hT.inside φ l s

theorem TwoTypesN.value_sub_all (hT : TwoTypesN C G ty vL vH E nL nH alloc) (l l' : C.Law) :
    ∀ᶠ T in atTop, ∀ φ : ℝ → ℝ, C.value T φ l' - C.value T φ l =
      Contract.mass C * (vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l') -
        vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l)) := by
  have hev : ∀ᶠ T in atTop, ∀ b ∈ G, b ∈ W.upto T :=
    (Filter.eventually_all_finset _).2 fun b _ =>
      (eventually_ge_atTop (W.gen b)).mono fun T hT => W.mem_upto.2 hT
  refine hev.mono fun T hTG φ => ?_
  have hT' : C.value T φ l' - C.value T φ l =
      ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * (φ (C.welfare l' s b) - φ (C.welfare l s b)) := by
    unfold Contract.value
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_subset (fun b hb => hTG b hb) (fun b _ hb => by
      rw [hT.outside l' l s b hb]; ring)]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hT']
  have e : ∀ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * (φ (C.welfare l' s b) - φ (C.welfare l s b)) =
      C.prob s * (vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l') -
        vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l)) := by
    intro s _
    rw [← hT.group_value φ l' s, ← hT.group_value φ l s, mul_sub, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul, Contract.mass]

theorem TwoTypesN.value_sub (hT : TwoTypesN C G ty vL vH E nL nH alloc) (φ : ℝ → ℝ) (l l' : C.Law) :
    ∀ᶠ T in atTop, C.value T φ l' - C.value T φ l =
      Contract.mass C * (vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l') -
        vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l)) :=
  (hT.value_sub_all l l').mono fun _ h => h φ

theorem TwoTypesN.superior_iff [Nonempty C.State] (hT : TwoTypesN C G ty vL vH E nL nH alloc) {l l' : C.Law} :
    C.Superior l' l ↔
      (∀ φ, Chooser φ → vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) ≤
        vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l')) ∧
      ∃ φ, Chooser φ ∧ vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) <
        vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l') :=
  General.superior_iff_of_scaled (κ := fun _ => Contract.mass C)
    (Filter.Eventually.of_forall fun _ => Contract.mass_pos) ((hT.value_sub_all l l').mono fun _ h φ _ => h φ)

theorem TwoTypesN.unbeaten [Nonempty C.State] (hT : TwoTypesN C G ty vL vH E nL nH alloc) {l : C.Law}
    (h : C.Justified l) {A' : Alloc} (hA' : Admissible vL vH nL nH E A')
    (hle : ∀ φ, Chooser φ → vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) ≤
      vval vL vH φ (wt C G ty false) (wt C G ty true) A')
    (hlt : ∃ φ, Chooser φ ∧ vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) <
      vval vL vH φ (wt C G ty false) (wt C G ty true) A') : False :=
  Tax.unbeaten_of_inside hT.inside hT.outside hT.rich h hA' hle hlt

theorem Justified.mirrleesN [Nonempty C.State] {yLs yHs : ℝ} (hT : TwoTypesN C G ty vL vH E nL nH alloc)
    (hS : Screening vL vH yLs yHs) {l : C.Law} (h : C.Justified l) (hA : Admissible vL vH nL nH E (alloc l)) :
    nL * ((alloc l).cL - (alloc l).yL) + nH * ((alloc l).cH - (alloc l).yH) + E = 0 ∧
      (yLs ≠ yHs → (alloc l).yL ≠ yHs) ∧
      (wt C G ty true * nL ≤ wt C G ty false * nH →
        (alloc l).yH = yHs ∧ UH vH (alloc l) - UL vL (alloc l) = D vL vH (alloc l).yL) := by
  have hwL := hT.wL_pos
  have hwH := hT.wH_pos
  have hnL := hT.nL_pos
  have hnH := hT.nH_pos
  have par : ∀ A', Admissible vL vH nL nH E A' → UL vL (alloc l) < UL vL A' → UH vH (alloc l) < UH vH A' →
      False := fun A' hA' h1 h2 =>
    hT.unbeaten h hA' (vval_pareto hwL hwH h1 h2).1 ⟨id, chooser_id, (vval_pareto hwL hwH h1 h2).2⟩
  refine ⟨?_, ?_, fun hρ => ⟨?_, ?_⟩⟩
  · by_contra hne
    obtain ⟨A', hA', h1, h2⟩ := budget_binds hnL hnH hA (lt_of_le_of_ne hA.2.1 hne)
    exact par A' hA' h1 h2
  · intro hne hpool
    obtain ⟨A', hA', h1, h2⟩ := pooling_improves hS hnL hnH hA hpool hne
    exact par A' hA' h1 h2
  · by_contra hy
    obtain ⟨A', hA', -, hle, hlt⟩ := top_undistorted_w hS hwL hwH hnL hnH hρ hA hy
    exact hT.unbeaten h hA' hle ⟨id, chooser_id, hlt⟩
  · obtain ⟨hlo, -⟩ := ic_iff.1 hA.1
    by_contra hne
    obtain ⟨A', hA', -, -, hle, hlt⟩ :=
      ic_binds_w hwL hwH hnL hnH hρ hS.cross_nonneg hA (lt_of_le_of_ne hlo (Ne.symm hne))
    exact hT.unbeaten h hA' hle hlt

theorem Justified.not_laissezFaireN [Nonempty C.State] {yLs yHs : ℝ} (hT : TwoTypesN C G ty vL vH E nL nH alloc)
    (hS : Screening vL vH yLs yHs) (hne : yLs ≠ yHs) (hρ : wt C G ty true * nL ≤ wt C G ty false * nH)
    {l : C.Law} (h : C.Justified l) : alloc l ≠ lf nL nH E yLs yHs := by
  intro heq
  obtain ⟨R, hR, hle, hlt⟩ := costless_redistribution_w hS hne (E := E) hT.wL_pos hT.wH_pos hT.nL_pos hT.nH_pos hρ
  exact hT.unbeaten h hR (fun φ hφ => heq ▸ hle φ hφ) (heq ▸ hlt)

theorem Justified.lf_of_lowCopies [Nonempty C.State] {yLs yHs : ℝ} (hT : TwoTypesN C G ty vL vH E nL nH alloc)
    (hS : Screening vL vH yLs yHs) (hclosed : ∀ l ∈ C.feasible, Admissible vL vH nL nH E (alloc l))
    (hρ : wt C G ty false * nH < wt C G ty true * nL) {l : C.Law} (hl : l ∈ C.feasible)
    (hlf : alloc l = lf nL nH E yLs yHs) : C.Justified l := by
  refine ⟨hl, fun l' hl' hsup => ?_⟩
  obtain ⟨hle, hlt⟩ := hT.superior_iff.1 hsup
  rw [hlf] at hle hlt
  exact lf_unbeaten_w hS hT.wL_pos hT.wH_pos hT.nL_pos hT.nH_pos hρ (hclosed l' hl') hle hlt

end CopiesVeil

section Children

variable {W : World} {C : Contract W}

open Bridges

open Classical in

theorem per_child_prefers_iff [Nonempty C.State] {lT lD : C.Law} (H : Shift C lT lD) {q r : W.Being}
    (hG : H.G = {q, r}) (hqr : q ≠ r) (hq : 0 ≤ H.gain q) (hr : H.gain r ≤ 0)
    (hno : H.base q + H.gain q ≤ H.base r + H.gain r) :
    C.Prefers lT lD ↔ C.chance r * (-H.gain r) ≤ C.chance q * H.gain q := by
  rw [H.prefers_iff_pair hG hqr hq hr]
  unfold RetreatRegion.GainCovers
  have hmax : max (H.base q + H.gain q - H.base r) 0 = 0 := max_eq_right (by linarith)
  rw [hmax, sub_zero]
  constructor
  · rintro (h | ⟨-, h⟩)
    · rw [h]; exact mul_nonneg (C.chance_pos q).le hq
    · exact h
  · intro h; exact Or.inr ⟨by linarith, h⟩

open Classical in

theorem per_child_superior [Nonempty C.State] {lT lD : C.Law} (H : Shift C lT lD) {q r : W.Being}
    (hG : H.G = {q, r}) (hqr : q ≠ r) (hq : 0 < H.gain q) (hr : H.gain r ≤ 0)
    (hno : H.base q + H.gain q ≤ H.base r + H.gain r)
    (hw : C.chance r * (-H.gain r) ≤ C.chance q * H.gain q) : C.Superior lT lD := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine ((H.superior_iff_pair hG hqr s₀ hq.le hr).1).2 ⟨(H.prefers_iff_pair hG hqr hq.le hr).1
    ((per_child_prefers_iff H hG hqr hq.le hr hno).2 hw), ?_⟩
  unfold RetreatRegion.GainCovers
  rintro (h | ⟨h, -⟩)
  · exact (mul_pos (C.chance_pos q) hq).ne' h
  · linarith

open Classical in

theorem equal_transfer_to_copy_iff [Nonempty C.State] {lT lD : C.Law} (H : Shift C lT lD) {q r : W.Being}
    (hG : H.G = {q, r}) (hqr : q ≠ r) (hqk : W.kind q ≠ .animal) (hrk : W.kind r = .human) (hsr : W.Single r) {t : ℝ} (ht : 0 < t)
    (hgq : H.gain q = t) (hgr : H.gain r = -t) (hno : H.base q + t ≤ H.base r - t) :
    C.Prefers lT lD ↔ copies q = 1 := by
  rw [per_child_prefers_iff H hG hqr (by rw [hgq]; exact ht.le) (by rw [hgr]; linarith)
    (by rw [hgq, hgr]; linarith), hgq, hgr, neg_neg, Contract.copy_chance (C := C) hqk hrk hsr]
  have hk : (0 : ℝ) < copies q := by exact_mod_cast copies_pos q
  have hc := C.chance_pos r
  rw [div_mul_eq_mul_div, le_div_iff₀ hk]
  constructor
  · intro h
    have h1 : (copies q : ℝ) ≤ 1 := by nlinarith [mul_pos hc ht]
    have := copies_pos q
    exact_mod_cast le_antisymm (by exact_mod_cast h1) this
  · intro h; rw [h]; simp

open Classical in

theorem scaled_transfer_to_copy [Nonempty C.State] {lT lD : C.Law} (H : Shift C lT lD) {q r : W.Being}
    (hG : H.G = {q, r}) (hqr : q ≠ r) (hqk : W.kind q ≠ .animal) (hrk : W.kind r = .human) (hsr : W.Single r) {t : ℝ} (ht : 0 < t)
    (hgq : (copies q : ℝ) * t ≤ H.gain q) (hgr : H.gain r = -t)
    (hno : H.base q + H.gain q ≤ H.base r + H.gain r) : C.Superior lT lD := by
  have hk : (0 : ℝ) < copies q := by exact_mod_cast copies_pos q
  have hq : 0 < H.gain q := lt_of_lt_of_le (mul_pos hk ht) hgq
  refine per_child_superior H hG hqr hq (by rw [hgr]; linarith) hno ?_
  rw [hgr, neg_neg, Contract.copy_chance (C := C) hqk hrk hsr]
  have hc := C.chance_pos r
  calc C.chance r * t = C.chance r / copies q * ((copies q : ℝ) * t) := by field_simp
    _ ≤ C.chance r / copies q * H.gain q := mul_le_mul_of_nonneg_left hgq (div_pos hc hk).le

end Children

section ExportCharge

noncomputable def worldW (U CH CF x z : ℝ → ℝ) (h : ℝ) (g : ℝ) : ℝ :=
  U (x g + z g) - CH (x g) - CF (z g) - h * (x g + z g)

theorem worldW_hasDerivAt {U P CH MH CF MF x z : ℝ → ℝ} {h f g x' z' : ℝ}
    (hU : HasDerivAt U (P (x g + z g)) (x g + z g)) (hCH : HasDerivAt CH (MH (x g)) (x g))
    (hCF : HasDerivAt CF (MF (z g)) (z g)) (hx : HasDerivAt x x' g) (hz : HasDerivAt z z' g)
    (eH : P (x g + z g) = MH (x g) + g) (eF : P (x g + z g) = MF (z g) + f) :
    HasDerivAt (worldW U CH CF x z h) ((g - h) * x' + (f - h) * z') g := by
  have hQ : HasDerivAt (fun g => x g + z g) (x' + z') g := hx.add hz
  have h1 := hU.comp g hQ
  have h2 := hCH.comp g hx
  have h3 := hCF.comp g hz
  have h4 := hQ.const_mul h
  have hW := ((h1.sub h2).sub h3).sub h4
  have hfun : worldW U CH CF x z h =
      (U ∘ fun g => x g + z g) - CH ∘ x - CF ∘ z - fun y => h * (x y + z y) := by
    funext y; simp [worldW]
  rw [hfun]
  convert hW using 1
  linear_combination (-x') * eH + (-z') * eF

theorem best_charge_foc {U P CH MH CF MF x z : ℝ → ℝ} {h f g x' z' : ℝ}
    (hU : HasDerivAt U (P (x g + z g)) (x g + z g)) (hCH : HasDerivAt CH (MH (x g)) (x g))
    (hCF : HasDerivAt CF (MF (z g)) (z g)) (hx : HasDerivAt x x' g) (hz : HasDerivAt z z' g)
    (eH : P (x g + z g) = MH (x g) + g) (eF : P (x g + z g) = MF (z g) + f) (hx0 : x' ≠ 0)
    (hmax : IsLocalMax (worldW U CH CF x z h) g) :
    g = h - (-z' / x') * (h - f) := by
  have h0 := hmax.hasDerivAt_eq_zero (worldW_hasDerivAt hU hCH hCF hx hz eH eF)
  field_simp
  linear_combination h0

theorem leakage_local {P MF x z : ℝ → ℝ} {f g x' z' a b : ℝ}
    (hP : HasDerivAt P (-b) (x g + z g)) (hMF : HasDerivAt MF a (z g)) (hx : HasDerivAt x x' g)
    (hz : HasDerivAt z z' g) (eF : ∀ g', P (x g' + z g') = MF (z g') + f) (hx0 : x' ≠ 0) (hab : a + b ≠ 0) :
    -z' / x' = b / (a + b) := by
  have hL : HasDerivAt (fun g' => P (x g' + z g')) (-b * (x' + z')) g := hP.comp g (hx.add hz)
  have hR : HasDerivAt (fun g' => MF (z g') + f) (a * z') g := (hMF.comp g hz).add_const f
  have e : (fun g' => P (x g' + z g')) = fun g' => MF (z g') + f := funext eF
  rw [e] at hL
  have k := hL.unique hR
  rw [div_eq_div_iff hx0 hab]
  linear_combination k

theorem best_charge_local_slopes {U P CH MH CF MF x z : ℝ → ℝ} {h f g x' z' a b : ℝ}
    (hU : HasDerivAt U (P (x g + z g)) (x g + z g)) (hCH : HasDerivAt CH (MH (x g)) (x g))
    (hCF : HasDerivAt CF (MF (z g)) (z g)) (hx : HasDerivAt x x' g) (hz : HasDerivAt z z' g)
    (eH : P (x g + z g) = MH (x g) + g) (eF : ∀ g', P (x g' + z g') = MF (z g') + f)
    (hP : HasDerivAt P (-b) (x g + z g)) (hMF : HasDerivAt MF a (z g)) (hx0 : x' ≠ 0) (hab : a + b ≠ 0)
    (hmax : IsLocalMax (worldW U CH CF x z h) g) :
    g = (a * h + b * f) / (a + b) := by
  have k1 := best_charge_foc hU hCH hCF hx hz eH (eF g) hx0 hmax
  have k2 := leakage_local hP hMF hx hz eF hx0 hab
  rw [k2] at k1
  rw [k1]
  field_simp
  ring

theorem best_charge_corner {U P CH MH CF MF x z : ℝ → ℝ} {h f g x' : ℝ}
    (hU : HasDerivAt U (P (x g + z g)) (x g + z g)) (hCH : HasDerivAt CH (MH (x g)) (x g))
    (hCF : HasDerivAt CF (MF (z g)) (z g)) (hx : HasDerivAt x x' g) (hz : HasDerivAt z 0 g)
    (eH : P (x g + z g) = MH (x g) + g) (eF : P (x g + z g) = MF (z g) + f) (hx0 : x' ≠ 0)
    (hmax : IsLocalMax (worldW U CH CF x z h) g) : g = h := by
  have := best_charge_foc hU hCH hCF hx hz eH eF hx0 hmax
  simpa using this

theorem best_charge_global {U P CH MH CF MF x z x' z' : ℝ → ℝ} {h f gs : ℝ}
    (hU : ∀ g, HasDerivAt U (P (x g + z g)) (x g + z g)) (hCH : ∀ g, HasDerivAt CH (MH (x g)) (x g))
    (hCF : ∀ g, HasDerivAt CF (MF (z g)) (z g)) (hx : ∀ g, HasDerivAt x (x' g) g)
    (hz : ∀ g, HasDerivAt z (z' g) g) (eH : ∀ g, P (x g + z g) = MH (x g) + g)
    (eF : ∀ g, P (x g + z g) = MF (z g) + f) (hneg : ∀ g, x' g < 0)
    (habove : ∀ g, gs ≤ g → 0 ≤ g - (h - (-z' g / x' g) * (h - f)))
    (hbelow : ∀ g, g ≤ gs → g - (h - (-z' g / x' g) * (h - f)) ≤ 0) (g : ℝ) :
    worldW U CH CF x z h g ≤ worldW U CH CF x z h gs := by
  set F := worldW U CH CF x z h
  have hd : ∀ g, HasDerivAt F ((g - h) * x' g + (f - h) * z' g) g := fun g =>
    worldW_hasDerivAt (hU g) (hCH g) (hCF g) (hx g) (hz g) (eH g) (eF g)
  have hform : ∀ g, (g - h) * x' g + (f - h) * z' g = x' g * (g - (h - (-z' g / x' g) * (h - f))) := by
    intro g; have := (hneg g).ne; field_simp; ring
  have hcont : Continuous F := continuous_iff_continuousAt.2 fun g => (hd g).continuousAt
  rcases le_total g gs with hg | hg
  ·
    have hmono : MonotoneOn F (Set.Iic gs) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic gs) hcont.continuousOn
        (fun y _ => (hd y).hasDerivWithinAt) fun y hy => ?_
      rw [interior_Iic] at hy
      rw [hform]
      exact mul_nonneg_of_nonpos_of_nonpos (hneg y).le (hbelow y (le_of_lt hy))
    exact hmono (Set.mem_Iic.2 hg) (Set.mem_Iic.2 le_rfl) hg
  ·
    have hanti : AntitoneOn F (Set.Ici gs) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici gs) hcont.continuousOn
        (fun y _ => (hd y).hasDerivWithinAt) fun y hy => ?_
      rw [interior_Ici] at hy
      rw [hform]
      exact mul_nonpos_of_nonpos_of_nonneg (hneg y).le (habove y (le_of_lt hy))
    exact hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hg) hg

end ExportCharge

section SharedTax

variable {W : World} {C : Contract W}

theorem shared_paretoBetter_iff {J G : Type*} {home : W.Being → J} {best rev : J → G}
    {u : C.State → W.Being → G → ℝ} {lloc lsh : C.Law} (hloc : ∀ s b, C.welfare lloc s b = u s b (best (home b)))
    (hsh : ∀ s b, C.welfare lsh s b = u s b (rev (home b)))
    (hpeak : ∀ s b g', g' ≠ best (home b) → u s b g' < u s b (best (home b))) (s₀ : C.State) :
    C.ParetoBetter lloc lsh ↔ ∃ b, rev (home b) ≠ best (home b) := by
  constructor
  · rintro ⟨-, s, b, hlt⟩
    refine ⟨b, fun he => ?_⟩
    rw [hloc, hsh, he] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨b, hb⟩
    refine ⟨fun s b' => ?_, s₀, b, ?_⟩
    · rw [hloc, hsh]
      by_cases he : rev (home b') = best (home b')
      · rw [he]
      · exact (hpeak s b' _ he).le
    · rw [hloc, hsh]; exact hpeak s₀ b _ hb

theorem shared_not_justified {J G : Type*} {home : W.Being → J} {best rev : J → G}
    {u : C.State → W.Being → G → ℝ} {lloc lsh : C.Law} (hf : lloc ∈ C.feasible)
    (hloc : ∀ s b, C.welfare lloc s b = u s b (best (home b)))
    (hsh : ∀ s b, C.welfare lsh s b = u s b (rev (home b)))
    (hpeak : ∀ s b g', g' ≠ best (home b) → u s b g' < u s b (best (home b))) (s₀ : C.State)
    {b : W.Being} (hb : rev (home b) ≠ best (home b)) : ¬ C.Justified lsh :=
  fun h => h.2 lloc hf (Contract.superior_of_paretoBetter
    ((shared_paretoBetter_iff hloc hsh hpeak s₀).2 ⟨b, hb⟩))

theorem shared_justified_iff_of_hits {J G : Type*} {home : W.Being → J} {best rev : J → G}
    {u : C.State → W.Being → G → ℝ} {lloc lsh : C.Law} (hf : lloc ∈ C.feasible) (hf' : lsh ∈ C.feasible)
    (hloc : ∀ s b, C.welfare lloc s b = u s b (best (home b)))
    (hsh : ∀ s b, C.welfare lsh s b = u s b (rev (home b))) (hhit : ∀ b, rev (home b) = best (home b)) :
    C.Justified lsh ↔ C.Justified lloc :=
  International.justified_iff_of_welfare hf' hf fun s b => by rw [hloc, hsh, hhit]

theorem yieldShare_hits_iff {σ t ρ B : ℝ} (hB : 0 < B) : σ * t * B = ρ * B ↔ σ * t = ρ := by
  constructor
  · intro h; exact mul_right_cancel₀ hB.ne' h
  · intro h; rw [h]

end SharedTax

section Amnesty

theorem amnesty_models_agree {q a p θ te : ℝ} (hte : 0 ≤ te) (ha : a ≤ p * (1 + θ)) :
    Transitions.evadeCost q (1 - a) p te (θ * te) = TaxAdmin.amnestyCost q a p θ te := by
  unfold Transitions.evadeCost TaxAdmin.amnestyCost
  have h1 : te * (1 - (1 - a)) = a * te := by ring
  have h2 : p * (te + θ * te) = p * (1 + θ) * te := by ring
  rw [h1, h2, min_eq_left (by nlinarith [mul_le_mul_of_nonneg_right ha hte])]

theorem amnesty_unravels_both {a p θ te : ℝ} (hte : 0 < te) (ha : a < 1) (hexact : p * (1 + θ) = 1) :
    Transitions.evadeCost 1 (1 - a) p te (θ * te) < te ∧ TaxAdmin.amnestyCost 1 a p θ te < te := by
  have h := TaxAdmin.anticipated_amnesty_pays hexact ha one_pos hte
  refine ⟨?_, h⟩
  rw [amnesty_models_agree hte.le (by rw [hexact]; exact ha.le)]
  exact h

end Amnesty

section Hardship

def complyCostH (t π rc : ℝ) : ℝ := t - π * rc

def evadeCostH (ρ t f π re : ℝ) : ℝ := ρ * (t + f) - π * re

theorem hardship_keeps_compliance {ρ t f π rc re : ℝ} (hπ : 0 ≤ π) (hfav : re ≤ rc) (hdet : t ≤ ρ * (t + f)) :
    complyCostH t π rc ≤ evadeCostH ρ t f π re := by
  unfold complyCostH evadeCostH
  nlinarith [mul_le_mul_of_nonneg_left hfav hπ]

theorem hardship_favouring_evaders_unravels {ρ t f π rc re : ℝ} (hπ : 0 < π) (hfav : rc < re)
    (hexact : t = ρ * (t + f)) : evadeCostH ρ t f π re < complyCostH t π rc := by
  unfold complyCostH evadeCostH
  nlinarith [mul_lt_mul_of_pos_left hfav hπ]

theorem hardship_keeps_iff {ρ t f π rc re : ℝ} (hπ : 0 < π) (hexact : t = ρ * (t + f)) :
    complyCostH t π rc ≤ evadeCostH ρ t f π re ↔ re ≤ rc := by
  constructor
  · intro h; by_contra hc; push Not at hc
    exact absurd h (not_le.2 (hardship_favouring_evaders_unravels hπ hc hexact))
  · intro h; exact hardship_keeps_compliance hπ.le h hexact.le

end Hardship

section MixedBase

def notionalBase (I r : ℝ) (_c : ℝ) : ℝ := (1 + r) * I

noncomputable def proRataBase (I S r c : ℝ) : ℝ := (1 + r) * (I / (I + S) * (I + S - c))

noncomputable def inheritedFirstBase (I r c : ℝ) : ℝ := (1 + r) * max (I - c) 0

theorem notional_neutral (I r a c c' : ℝ) : a * notionalBase I r c = a * notionalBase I r c' := rfl

theorem proRata_not_neutral {I S r a c c' : ℝ} (hI : 0 < I) (hS : 0 ≤ S) (hr : -1 < r) (ha : 0 < a)
    (hcc : c < c') : a * proRataBase I S r c' < a * proRataBase I S r c := by
  unfold proRataBase
  have hIS : 0 < I + S := by linarith
  have hf : 0 < I / (I + S) := div_pos hI hIS
  have h1 : I / (I + S) * (I + S - c') < I / (I + S) * (I + S - c) := mul_lt_mul_of_pos_left (by linarith) hf
  have h2 := mul_lt_mul_of_pos_left h1 (by linarith : (0 : ℝ) < 1 + r)
  exact mul_lt_mul_of_pos_left h2 ha

theorem inheritedFirst_not_neutral {I r a c c' : ℝ} (hr : -1 < r) (ha : 0 < a) (hcc : c < c') (hc' : c' < I) :
    a * inheritedFirstBase I r c' < a * inheritedFirstBase I r c := by
  unfold inheritedFirstBase
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  have := mul_lt_mul_of_pos_left (show I - c' < I - c by linarith) (by linarith : (0 : ℝ) < 1 + r)
  exact mul_lt_mul_of_pos_left this ha

theorem notional_bears_tax {τ r I : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {G : ℕ} (hG : 0 < G) :
    ((1 + r) * (1 - Lineages.annualRate τ G)) ^ G * I = (1 - τ) * ((1 + r) ^ G * I) := by
  rw [mul_pow, (Lineages.annualRate_equiv hτ0 hτ1 hG).1]
  ring

end MixedBase

namespace Models

open Worlds.Gen3 (world B3)

noncomputable abbrev copiesC : Contract world :=
  ThreeActors.Tax3.econU3 Alloc {A | Admissible Tax.Models.vLq Tax.Models.vHq 2 1 0 A}
    fun A b => Tax.Models.wM A 0 b

theorem copies_twoTypesN : TwoTypesN copiesC {0, 1} Tax.Models.tyM Tax.Models.vLq Tax.Models.vHq 0 2 1 id where
  wL_pos := by rw [ThreeActors.Tax3.wt_econU3]; norm_num
  wH_pos := by rw [ThreeActors.Tax3.wt_econU3]; norm_num
  nL_pos := by norm_num
  nH_pos := by norm_num
  inside := fun A s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [Tax.Models.wM, Tax.Models.tyM]
  outside := fun A A' s b hb => by
    fin_cases b <;> simp_all [Tax.Models.wM]
  rich := fun A hA => ⟨A, hA, rfl⟩

theorem lf_justified_copies : copiesC.Justified (lf 2 1 0 1 2) :=
  Justified.lf_of_lowCopies (alloc := id) copies_twoTypesN Tax.Models.screening_q (fun _ h => h)
    (by rw [ThreeActors.Tax3.wt_econU3, ThreeActors.Tax3.wt_econU3]; norm_num)
    (lf_admissible Tax.Models.screening_q (by norm_num)) rfl

theorem copies_badMinority : BadMinority copiesC := ThreeActors.Tax3.econU3_badMinority

end Models

end Lex.TaxGaps
