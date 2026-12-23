import Lex.Assemble
import Lex.MarketFailures
import Lex.SharesGain

open Finset Filter Topology

namespace Lex.Tax

open Contract

section Bridge

variable {W : World} {C : Contract W}

theorem wt_eq_card {G : Finset W.Being} {ty : W.Being → Bool} {c : ℝ} (hc : ∀ b ∈ G, C.chance b = c)
    (i : Bool) : wt C G ty i = c * (G.filter fun b => ty b = i).card := by
  unfold wt
  rw [Finset.sum_congr rfl fun b hb => hc b (Finset.mem_filter.1 hb).1, Finset.sum_const, nsmul_eq_mul, mul_comm]

end Bridge

section Rents

theorem inelastic_no_distortion {X : Type*} {π B : X → ℝ} {x₀ xt : X} {t : ℝ}
    (hB : ∀ x y, B x = B y) (h0 : ∀ x, π x ≤ π x₀) (hbr : ∀ x, π x - t * B x ≤ π xt - t * B xt) :
    π xt = π x₀ := by
  have := hbr x₀
  rw [hB x₀ xt] at this
  exact le_antisymm (h0 xt) (by linarith)

theorem inelastic_same_choice {X : Type*} {π B : X → ℝ} {x₀ : X} (hB : ∀ x y, B x = B y)
    (h0 : ∀ x, π x ≤ π x₀) (t : ℝ) : ∀ x, π x - t * B x ≤ π x₀ - t * B x₀ := fun x => by
  rw [hB x x₀]; linarith [h0 x]

theorem responsive_distorts {π B : ℝ → ℝ} {x₀ xt t dπ dB : ℝ} (h0 : ∀ x, π x ≤ π x₀)
    (huniq : ∀ x, π x = π x₀ → x = x₀) (hπ : HasDerivAt π dπ x₀) (hB : HasDerivAt B dB x₀) (hdB : dB ≠ 0)
    (ht : t ≠ 0) (hbr : ∀ x, π x - t * B x ≤ π xt - t * B xt) : π xt < π x₀ := by
  rcases (h0 xt).lt_or_eq with h | h
  · exact h
  · exfalso
    have hx : xt = x₀ := huniq xt h
    subst hx
    have h1 : dπ = 0 := (MarketFailures.isLocalMax_of_forall h0).hasDerivAt_eq_zero hπ
    have h2 : dπ - t * dB = 0 :=
      (MarketFailures.isLocalMax_of_forall (f := fun x => π x - t * B x) hbr).hasDerivAt_eq_zero
        (hπ.sub (hB.const_mul t))
    exact mul_ne_zero ht hdB (by linarith)

theorem user_best (β tp q : ℝ) : β * q - q ^ 2 / 2 - tp * q ≤ β * (β - tp) - (β - tp) ^ 2 / 2 - tp * (β - tp) := by
  nlinarith [sq_nonneg (q - (β - tp))]

noncomputable def surplus (β h R x tp _τ t : ℝ) : ℝ :=
  ((β - h) * (β - tp) - (β - tp) ^ 2 / 2) + R + x * (1 - t ^ 2) / 2

noncomputable def revenue (β R x tp τ t : ℝ) : ℝ := tp * (β - tp) + τ * R + t * (1 - t) * x

theorem effort_surplus (a t : ℝ) :
    a * ((1 - t) * a) - ((1 - t) * a) ^ 2 / 2 = a ^ 2 * (1 - t ^ 2) / 2 := by ring

theorem surplus_rent_free (β h R x tp τ τ' t : ℝ) : surplus β h R x tp τ t = surplus β h R x tp τ' t := rfl

theorem pigou_best (β h R x tp τ t : ℝ) :
    surplus β h R x h τ t - surplus β h R x tp τ t = (tp - h) ^ 2 / 2 := by
  unfold surplus; ring

theorem effort_dwl (β h R x tp τ t : ℝ) :
    surplus β h R x tp τ 0 - surplus β h R x tp τ t = x * t ^ 2 / 2 := by
  unfold surplus; ring

theorem priority (β h R x : ℝ) (hx : 0 < x) (tp τ t : ℝ) :
    surplus β h R x tp τ t ≤ surplus β h R x h 1 0 ∧
      ((tp ≠ h ∨ t ≠ 0) → surplus β h R x tp τ t < surplus β h R x h 1 0) ∧
      revenue β R x h 1 0 = h * (β - h) + R := by
  have e : surplus β h R x h 1 0 - surplus β h R x tp τ t = (tp - h) ^ 2 / 2 + x * t ^ 2 / 2 := by
    unfold surplus; ring
  refine ⟨by nlinarith [sq_nonneg (tp - h), sq_nonneg t], fun hne => ?_, by unfold revenue; ring⟩
  rcases hne with h1 | h1
  · have : 0 < (tp - h) ^ 2 := by have := sub_ne_zero.2 h1; positivity
    nlinarith [sq_nonneg t]
  · have : 0 < t ^ 2 := by positivity
    nlinarith [sq_nonneg (tp - h), mul_pos hx this]

theorem distortion_needed {β h R x Rev tp τ t : ℝ} (hx : 0 < x) (hR : 0 ≤ R) (hτ : τ ≤ 1)
    (hRev : h * (β - h) + R < Rev) (hraise : Rev ≤ revenue β R x tp τ t) :
    surplus β h R x tp τ t < surplus β h R x h 1 0 := by
  by_contra hcon
  have hle := (priority β h R x hx tp τ t).1
  have heq : surplus β h R x tp τ t = surplus β h R x h 1 0 := le_antisymm hle (not_lt.1 hcon)
  have htp : tp = h := by
    by_contra hne; exact absurd heq ((priority β h R x hx tp τ t).2.1 (Or.inl hne)).ne
  have ht : t = 0 := by
    by_contra hne; exact absurd heq ((priority β h R x hx tp τ t).2.1 (Or.inr hne)).ne
  subst htp ht
  unfold revenue at hraise
  nlinarith [mul_le_mul_of_nonneg_right hτ hR]

theorem rent_before_effort {β h R x tp τ t : ℝ} (hx : 0 < x) (hR : 0 < R) (hτ : τ < 1) (ht : 0 < t) :
    ∃ t', 0 ≤ t' ∧ t' < t ∧ revenue β R x tp τ t ≤ revenue β R x tp 1 t' ∧
      surplus β h R x tp τ t < surplus β h R x tp 1 t' := by
  set δ := min t ((1 - τ) * R / x) with hδ
  have hδt : δ ≤ t := min_le_left _ _
  have hδR : x * δ ≤ (1 - τ) * R := by
    have := min_le_right t ((1 - τ) * R / x)
    rw [← hδ, le_div_iff₀ hx] at this; linarith
  have hδ0 : 0 < δ := lt_min ht (div_pos (mul_pos (by linarith) hR) hx)
  refine ⟨t - δ, by linarith, by linarith, ?_, ?_⟩
  · unfold revenue
    nlinarith [mul_pos hx hδ0]
  · unfold surplus
    nlinarith [mul_pos hx hδ0, mul_pos (mul_pos hx hδ0) (by linarith : (0 : ℝ) < 2 * t - δ)]

theorem pigou_before_effort {β h R x tp τ t : ℝ} (htp : tp < h) (hβ : h + tp ≤ β) :
    surplus β h R x tp τ t < surplus β h R x h τ t ∧ revenue β R x tp τ t ≤ revenue β R x h τ t := by
  constructor
  · have := pigou_best β h R x tp τ t
    have : 0 < (tp - h) ^ 2 := by have := sub_ne_zero.2 htp.ne; positivity
    linarith
  · unfold revenue
    nlinarith [mul_nonneg (sub_nonneg.2 htp.le) (sub_nonneg.2 hβ)]

variable {W : World} {C : Contract W}

theorem distorting_mix_not_justified [Nonempty C.State] {G : Finset W.Being} (hTU : TU C G)
    {l l' : C.Law} {β h R x tp τ t : ℝ} (hx : 0 < x) (hdist : tp ≠ h ∨ t ≠ 0) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - surplus β h R x tp τ t =
      total C G l' s - surplus β h R x h 1 0) : ¬ C.Justified l := by
  have hlt := (priority β h R x hx tp τ t).2.1 hdist
  refine MarketFailures.not_justified_of_total_lt hTU hl' hout (fun s => ?_) ?_
  · linarith [hacc s]
  · obtain ⟨s⟩ := ‹Nonempty C.State›
    exact ⟨s, by linarith [hacc s]⟩

theorem distorting_mix_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being}
    {l l' : C.Law} {β h R x tp τ t : ℝ} (hx : 0 < x) (hdist : tp ≠ h ∨ t ≠ 0) (hS : Contract.SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - surplus β h R x tp τ t =
      total C G l' s - surplus β h R x h 1 0) : ¬ C.Justified l := by
  have hlt := (priority β h R x hx tp τ t).2.1 hdist
  obtain ⟨s⟩ := ‹Nonempty C.State›
  exact hS.not_justified hout ⟨s, by linarith [hacc s]⟩

theorem distorting_mix_not_justified_of_transfers [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G)
    {l l' : C.Law} {β h R x tp τ t : ℝ} (hx : 0 < x) (hdist : tp ≠ h ∨ t ≠ 0) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - surplus β h R x tp τ t =
      total C G l' s - surplus β h R x h 1 0) : ¬ C.Justified l :=
  distorting_mix_not_justified_of_sharesGain hx hdist
    (hTr.sharesGain hl' fun s => by linarith [hacc s, (priority β h R x hx tp τ t).1]) hout hacc

end Rents

section Mirrlees

structure Alloc where
  cL : ℝ
  yL : ℝ
  cH : ℝ
  yH : ℝ

variable (vL vH : ℝ → ℝ)

noncomputable def UL (A : Alloc) : ℝ := A.cL - vL A.yL

noncomputable def UH (A : Alloc) : ℝ := A.cH - vH A.yH

def IC (A : Alloc) : Prop := A.cL - vH A.yL ≤ UH vH A ∧ A.cH - vL A.yH ≤ UL vL A

def Budget (wL wH E : ℝ) (A : Alloc) : Prop := wL * (A.cL - A.yL) + wH * (A.cH - A.yH) + E ≤ 0

def Admissible (wL wH E : ℝ) (A : Alloc) : Prop := IC vL vH A ∧ Budget wL wH E A ∧ 0 ≤ A.yL ∧ 0 ≤ A.yH

noncomputable def vval (φ : ℝ → ℝ) (wL wH : ℝ) (A : Alloc) : ℝ := wL * φ (UL vL A) + wH * φ (UH vH A)

noncomputable def D (y : ℝ) : ℝ := vL y - vH y

noncomputable def surp (wL wH yL yH : ℝ) : ℝ := wL * (yL - vL yL) + wH * (yH - vH yH)

structure Screening (yLs yHs : ℝ) : Prop where
  cross_mono : ∀ y y', 0 ≤ y → y ≤ y' → D vL vH y ≤ D vL vH y'
  cross_nonneg : ∀ y, 0 ≤ y → 0 ≤ D vL vH y
  top_nonneg : 0 ≤ yHs
  top_unique : ∀ y, 0 ≤ y → y ≠ yHs → y - vH y < yHs - vH yHs
  low_nonneg : 0 ≤ yLs
  low_le : yLs ≤ yHs
  low_unique : ∀ y, 0 ≤ y → y ≠ yLs → y - vL y < yLs - vL yLs
  low_falls : ∀ y, yHs ≤ y → y - vL y ≤ yHs - vL yHs

noncomputable def mk (yL yH uL uH : ℝ) : Alloc := ⟨uL + vL yL, yL, uH + vH yH, yH⟩

noncomputable def slack (wL wH E : ℝ) (A : Alloc) (yL' yH' : ℝ) : ℝ :=
  (surp vL vH wL wH yL' yH' - wL * UL vL A - wH * UH vH A - E) / (wL + wH)

noncomputable def improve (wL wH E : ℝ) (A : Alloc) (yL' yH' g' : ℝ) : Alloc :=
  mk vL vH yL' yH'
    (UL vL A + wH * (UH vH A - UL vL A - g') / (wL + wH) + slack vL vH wL wH E A yL' yH')
    (UH vH A - wL * (UH vH A - UL vL A - g') / (wL + wH) + slack vL vH wL wH E A yL' yH')

noncomputable def lf (wL wH E yLs yHs : ℝ) : Alloc :=
  ⟨yLs - E / (wL + wH), yLs, yHs - E / (wL + wH), yHs⟩

variable {vL vH}

theorem UL_mk {yL yH uL uH : ℝ} : UL vL (mk vL vH yL yH uL uH) = uL := by simp [UL, mk]

theorem UH_mk {yL yH uL uH : ℝ} : UH vH (mk vL vH yL yH uL uH) = uH := by simp [UH, mk]

theorem ic_iff {A : Alloc} :
    IC vL vH A ↔ D vL vH A.yL ≤ UH vH A - UL vL A ∧ UH vH A - UL vL A ≤ D vL vH A.yH := by
  unfold IC UL UH D; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem budget_iff {wL wH E : ℝ} {A : Alloc} :
    Budget wL wH E A ↔ wL * UL vL A + wH * UH vH A + E ≤ surp vL vH wL wH A.yL A.yH := by
  unfold Budget UL UH surp; constructor <;> intro h <;> linarith

section Improve

variable {wL wH E : ℝ} {A : Alloc} {yL' yH' g' : ℝ}

theorem improve_UL : UL vL (improve vL vH wL wH E A yL' yH' g') =
    UL vL A + wH * (UH vH A - UL vL A - g') / (wL + wH) + slack vL vH wL wH E A yL' yH' := UL_mk

theorem improve_UH : UH vH (improve vL vH wL wH E A yL' yH' g') =
    UH vH A - wL * (UH vH A - UL vL A - g') / (wL + wH) + slack vL vH wL wH E A yL' yH' := UH_mk

theorem improve_gap (hw : 0 < wL + wH) :
    UH vH (improve vL vH wL wH E A yL' yH' g') - UL vL (improve vL vH wL wH E A yL' yH' g') = g' := by
  rw [improve_UL, improve_UH]
  field_simp
  ring

theorem slack_nonneg (hw : 0 < wL + wH) (hb : Budget wL wH E A)
    (hs : surp vL vH wL wH A.yL A.yH ≤ surp vL vH wL wH yL' yH') : 0 ≤ slack vL vH wL wH E A yL' yH' := by
  have := (budget_iff (vL := vL) (vH := vH)).1 hb
  exact div_nonneg (by linarith) hw.le

theorem slack_pos (hw : 0 < wL + wH) (hb : Budget wL wH E A)
    (hs : surp vL vH wL wH A.yL A.yH < surp vL vH wL wH yL' yH') : 0 < slack vL vH wL wH E A yL' yH' := by
  have := (budget_iff (vL := vL) (vH := vH)).1 hb
  exact div_pos (by linarith) hw

theorem improve_budget (hw : 0 < wL + wH) :
    wL * UL vL (improve vL vH wL wH E A yL' yH' g') + wH * UH vH (improve vL vH wL wH E A yL' yH' g') + E =
      surp vL vH wL wH yL' yH' := by
  rw [improve_UL, improve_UH, slack]
  field_simp
  ring

theorem improve_admissible (hw : 0 < wL + wH) (hyL : 0 ≤ yL') (hyH : 0 ≤ yH') (h1 : D vL vH yL' ≤ g')
    (h2 : g' ≤ D vL vH yH') : Admissible vL vH wL wH E (improve vL vH wL wH E A yL' yH' g') := by
  refine ⟨ic_iff.2 ?_, budget_iff.2 (improve_budget hw).le, hyL, hyH⟩
  rw [improve_gap hw]
  exact ⟨h1, h2⟩

theorem improve_prefers (hwL : 0 < wL) (hwH : 0 < wH) (hA : Admissible vL vH wL wH E A) (h0 : 0 ≤ g')
    (hg : g' ≤ UH vH A - UL vL A) (hs : surp vL vH wL wH A.yL A.yH ≤ surp vL vH wL wH yL' yH') {φ : ℝ → ℝ}
    (hφ : Chooser φ) : vval vL vH φ wL wH A ≤ vval vL vH φ wL wH (improve vL vH wL wH E A yL' yH' g') := by
  have hw : 0 < wL + wH := by linarith
  have hδ := slack_nonneg hw hA.2.1 hs
  set δ := slack vL vH wL wH E A yL' yH'
  set g := UH vH A - UL vL A with hgdef
  set x := UL vL A + wH * (g - g') / (wL + wH)
  set y := UH vH A - wL * (g - g') / (wL + wH)
  have hx1 : UL vL A ≤ x := by
    have : 0 ≤ wH * (g - g') / (wL + wH) := div_nonneg (mul_nonneg hwH.le (by linarith)) hw.le
    linarith
  have hy1 : y ≤ UH vH A := by
    have : 0 ≤ wL * (g - g') / (wL + wH) := div_nonneg (mul_nonneg hwL.le (by linarith)) hw.le
    linarith
  have hxy : y - x = g' := by
    simp only [x, y, g]; field_simp; ring
  have hm : wL * UL vL A + wH * UH vH A = wL * x + wH * y := by
    simp only [x, y]; field_simp; ring
  have key := two_contract hφ hwL.le hwH.le hx1 (by linarith) (by linarith) hy1 hm.le
  unfold vval
  rw [improve_UL, improve_UH]
  calc wL * φ (UL vL A) + wH * φ (UH vH A) ≤ wL * φ x + wH * φ y := key
    _ ≤ wL * φ (x + δ) + wH * φ (y + δ) := by
      have h1 := hφ.1 (show x ≤ x + δ by linarith)
      have h2 := hφ.1 (show y ≤ y + δ by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h1 hwL.le, mul_le_mul_of_nonneg_left h2 hwH.le]

theorem improve_mean (hw : 0 < wL + wH) :
    vval vL vH id wL wH (improve vL vH wL wH E A yL' yH' g') =
      vval vL vH id wL wH A + (wL + wH) * slack vL vH wL wH E A yL' yH' := by
  unfold vval
  rw [improve_UL, improve_UH]
  simp only [id]
  field_simp
  ring

theorem improve_UL_ge (hwL : 0 < wL) (hwH : 0 < wH) (hg : g' ≤ UH vH A - UL vL A)
    (hδ : 0 ≤ slack vL vH wL wH E A yL' yH') :
    UL vL A ≤ UL vL (improve vL vH wL wH E A yL' yH' g') := by
  rw [improve_UL]
  have : 0 ≤ wH * (UH vH A - UL vL A - g') / (wL + wH) :=
    div_nonneg (mul_nonneg hwH.le (by linarith)) (by linarith)
  linarith

end Improve

theorem min_strict {wL wH : ℝ} (hwL : 0 < wL) (hwH : 0 ≤ wH) {A A' : Alloc} (hlt : UL vL A < UL vL A')
    (hord : UL vL A' ≤ UH vH A') :
    vval vL vH (fun z => min z (UL vL A')) wL wH A < vval vL vH (fun z => min z (UL vL A')) wL wH A' := by
  unfold vval
  show wL * min (UL vL A) (UL vL A') + wH * min (UH vH A) (UL vL A') <
    wL * min (UL vL A') (UL vL A') + wH * min (UH vH A') (UL vL A')
  rw [min_self, min_eq_right hord, min_eq_left hlt.le]
  nlinarith [mul_le_mul_of_nonneg_left (min_le_right (UH vH A) (UL vL A')) hwH]

variable {yLs yHs : ℝ}

theorem top_undistorted (hS : Screening vL vH yLs yHs) {wL wH E : ℝ} (hwL : 0 < wL) (hwH : 0 < wH) {A : Alloc}
    (hA : Admissible vL vH wL wH E A) (hy : A.yH ≠ yHs) :
    ∃ A', Admissible vL vH wL wH E A' ∧ A'.yH = yHs ∧
      (∀ φ, Chooser φ → vval vL vH φ wL wH A ≤ vval vL vH φ wL wH A') ∧
      vval vL vH id wL wH A < vval vL vH id wL wH A' := by
  have hw : 0 < wL + wH := by linarith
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
  have hs : surp vL vH wL wH A.yL A.yH < surp vL vH wL wH yL' yHs := by
    unfold surp; nlinarith [mul_le_mul_of_nonneg_left hsL hwL.le, mul_lt_mul_of_pos_left hsH hwH]
  have hg0 : 0 ≤ min g (D vL vH yHs) :=
    le_min ((hS.cross_nonneg _ hyL0).trans hlo) (hS.cross_nonneg _ hS.top_nonneg)
  refine ⟨improve vL vH wL wH E A yL' yHs (min g (D vL vH yHs)),
    improve_admissible hw hyL'0 hS.top_nonneg (le_min (hD1.trans hlo) hD2) (min_le_right _ _), rfl,
    fun φ hφ => improve_prefers hwL hwH ⟨hic, hb, hyL0, hyH0⟩ hg0 (min_le_left _ _) hs.le hφ, ?_⟩
  rw [improve_mean hw]
  have := slack_pos hw hb hs
  nlinarith

theorem ic_binds {wL wH E : ℝ} (hwL : 0 < wL) (hwH : 0 < wH) (hS : ∀ y, 0 ≤ y → 0 ≤ D vL vH y) {A : Alloc}
    (hA : Admissible vL vH wL wH E A) (hslack : D vL vH A.yL < UH vH A - UL vL A) :
    ∃ A', Admissible vL vH wL wH E A' ∧ A'.yL = A.yL ∧ A'.yH = A.yH ∧
      UH vH A' - UL vL A' = D vL vH A.yL ∧ UL vL A < UL vL A' ∧
      (∀ φ, Chooser φ → vval vL vH φ wL wH A ≤ vval vL vH φ wL wH A') ∧
      ∃ φ, Chooser φ ∧ vval vL vH φ wL wH A < vval vL vH φ wL wH A' := by
  have hw : 0 < wL + wH := by linarith
  obtain ⟨hic, hb, hyL0, hyH0⟩ := hA
  obtain ⟨hlo, hhi⟩ := ic_iff.1 hic
  set A' := improve vL vH wL wH E A A.yL A.yH (D vL vH A.yL)
  have hδ : 0 ≤ slack vL vH wL wH E A A.yL A.yH := slack_nonneg hw hb le_rfl
  have hgap : UH vH A' - UL vL A' = D vL vH A.yL := improve_gap hw
  have hlt : UL vL A < UL vL A' := by
    show UL vL A < UL vL (improve vL vH wL wH E A A.yL A.yH (D vL vH A.yL))
    rw [improve_UL]
    have : 0 < wH * (UH vH A - UL vL A - D vL vH A.yL) / (wL + wH) :=
      div_pos (mul_pos hwH (by linarith)) hw
    linarith
  refine ⟨A', improve_admissible hw hyL0 hyH0 le_rfl (hlo.trans hhi), rfl, rfl, hgap, hlt,
    fun φ hφ => improve_prefers hwL hwH ⟨hic, hb, hyL0, hyH0⟩ (hS _ hyL0) hslack.le le_rfl hφ,
    fun z => min z (UL vL A'), chooser_min _, min_strict hwL hwH.le hlt ?_⟩
  linarith [hS _ hyL0]

theorem budget_binds {wL wH E : ℝ} (hwL : 0 < wL) (hwH : 0 < wH) {A : Alloc} (hA : Admissible vL vH wL wH E A)
    (hslack : wL * (A.cL - A.yL) + wH * (A.cH - A.yH) + E < 0) :
    ∃ A', Admissible vL vH wL wH E A' ∧ UL vL A < UL vL A' ∧ UH vH A < UH vH A' := by
  have hw : 0 < wL + wH := by linarith
  obtain ⟨hic, hb, hyL0, hyH0⟩ := hA
  obtain ⟨hlo, hhi⟩ := ic_iff.1 hic
  have hδ : 0 < slack vL vH wL wH E A A.yL A.yH := by
    unfold slack surp
    refine div_pos ?_ hw
    unfold UL UH; linarith
  refine ⟨improve vL vH wL wH E A A.yL A.yH (UH vH A - UL vL A),
    improve_admissible hw hyL0 hyH0 hlo hhi, ?_, ?_⟩
  · rw [improve_UL]; simp only [sub_self, mul_zero, zero_div, add_zero]; linarith
  · rw [improve_UH]; simp only [sub_self, mul_zero, zero_div, sub_zero]; linarith

theorem pooling_improves (hS : Screening vL vH yLs yHs) {wL wH E : ℝ} (hwL : 0 < wL) (hwH : 0 < wH) {A : Alloc}
    (hA : Admissible vL vH wL wH E A) (hpool : A.yL = yHs) (hne : yLs ≠ yHs) :
    ∃ A', Admissible vL vH wL wH E A' ∧ UL vL A < UL vL A' ∧ UH vH A < UH vH A' := by
  have hw : 0 < wL + wH := by linarith
  obtain ⟨hic, hb, hyL0, hyH0⟩ := hA
  obtain ⟨hlo, hhi⟩ := ic_iff.1 hic
  have hD : D vL vH yLs ≤ UH vH A - UL vL A :=
    (hS.cross_mono _ _ hS.low_nonneg hS.low_le).trans (hpool ▸ hlo)
  have hsL : A.yL - vL A.yL < yLs - vL yLs := hS.low_unique _ hyL0 (hpool ▸ hne.symm)
  have hs : surp vL vH wL wH A.yL A.yH < surp vL vH wL wH yLs A.yH := by
    unfold surp; nlinarith [mul_lt_mul_of_pos_left hsL hwL]
  have hδ := slack_pos (E := E) (A := A) hw hb hs
  refine ⟨improve vL vH wL wH E A yLs A.yH (UH vH A - UL vL A),
    improve_admissible hw hS.low_nonneg hyH0 hD hhi, ?_, ?_⟩
  · rw [improve_UL]; simp only [sub_self, mul_zero, zero_div, add_zero]; linarith
  · rw [improve_UH]; simp only [sub_self, mul_zero, zero_div, sub_zero]; linarith

theorem net_transfer {wL wH E : ℝ} {A : Alloc} (hb : wL * (A.cL - A.yL) + wH * (A.cH - A.yH) + E = 0)
    (hic : UH vH A - UL vL A = D vL vH A.yL) :
    (wL + wH) * (A.cL - A.yL) = wH * ((A.yH - vH A.yH) - (A.yL - vH A.yL)) - E := by
  unfold UL UH D at hic
  linear_combination hb - wH * hic

theorem lf_admissible (hS : Screening vL vH yLs yHs) {wL wH E : ℝ} (hw : 0 < wL + wH) :
    Admissible vL vH wL wH E (lf wL wH E yLs yHs) := by
  have hb : ∀ y, 0 ≤ y → y - vH y ≤ yHs - vH yHs := fun y hy => by
    rcases eq_or_ne y yHs with rfl | h
    · exact le_rfl
    · exact (hS.top_unique y hy h).le
  have hl : ∀ y, 0 ≤ y → y - vL y ≤ yLs - vL yLs := fun y hy => by
    rcases eq_or_ne y yLs with rfl | h
    · exact le_rfl
    · exact (hS.low_unique y hy h).le
  refine ⟨ic_iff.2 ⟨?_, ?_⟩, ?_, hS.low_nonneg, hS.top_nonneg⟩
  · have := hb yLs hS.low_nonneg
    simp only [UL, UH, D, lf]; linarith
  · have := hl yHs hS.top_nonneg
    simp only [UL, UH, D, lf]; linarith
  · unfold Budget lf
    simp only
    field_simp
    ring_nf
    exact le_rfl

theorem costless_redistribution (hS : Screening vL vH yLs yHs) (hne : yLs ≠ yHs) {wL wH E : ℝ} (hwL : 0 < wL)
    (hwH : 0 < wH) :
    ∃ R, Admissible vL vH wL wH E R ∧ R.yL = yLs ∧ R.yH = yHs ∧
      UL vL (lf wL wH E yLs yHs) < UL vL R ∧ UH vH R < UH vH (lf wL wH E yLs yHs) ∧
      (lf wL wH E yLs yHs).cL - yLs < R.cL - R.yL ∧
      (∀ φ, Chooser φ → vval vL vH φ wL wH (lf wL wH E yLs yHs) ≤ vval vL vH φ wL wH R) ∧
      (∀ φ, Monotone φ → StrictConcaveOn ℝ Set.univ φ →
        vval vL vH φ wL wH (lf wL wH E yLs yHs) < vval vL vH φ wL wH R) ∧
      (∃ φ, Chooser φ ∧ vval vL vH φ wL wH (lf wL wH E yLs yHs) < vval vL vH φ wL wH R) ∧
      vval vL vH id wL wH R = vval vL vH id wL wH (lf wL wH E yLs yHs) := by
  have hw : 0 < wL + wH := by linarith
  set L := lf wL wH E yLs yHs with hL
  have hLA := lf_admissible hS (E := E) hw
  have hgap : UH vH L - UL vL L = (yHs - vH yHs) - (yLs - vL yLs) := by
    simp only [hL, UL, UH, lf]; ring
  have hslackIC : D vL vH yLs < UH vH L - UL vL L := by
    rw [hgap]; have := hS.top_unique yLs hS.low_nonneg hne; unfold D; linarith
  have hδ0 : slack vL vH wL wH E L yLs yHs = 0 := by
    unfold slack surp
    simp only [hL, UL, UH, lf]
    field_simp
    ring
  set R := improve vL vH wL wH E L yLs yHs (D vL vH yLs) with hR
  have hRL : UL vL R = UL vL L + wH * (UH vH L - UL vL L - D vL vH yLs) / (wL + wH) := by
    rw [hR, improve_UL, hδ0, add_zero]
  have hRH : UH vH R = UH vH L - wL * (UH vH L - UL vL L - D vL vH yLs) / (wL + wH) := by
    rw [hR, improve_UH, hδ0, add_zero]
  have hp1 : 0 < wH * (UH vH L - UL vL L - D vL vH yLs) / (wL + wH) := div_pos (mul_pos hwH (by linarith)) hw
  have hp2 : 0 < wL * (UH vH L - UL vL L - D vL vH yLs) / (wL + wH) := div_pos (mul_pos hwL (by linarith)) hw
  have hlt : UL vL L < UL vL R := by linarith
  have hgt : UH vH R < UH vH L := by linarith
  have hgapR : UH vH R - UL vL R = D vL vH yLs := improve_gap hw
  have hD0 : 0 ≤ D vL vH yLs := hS.cross_nonneg _ hS.low_nonneg
  have hm : wL * UL vL L + wH * UH vH L = wL * UL vL R + wH * UH vH R := by
    rw [hRL, hRH]; field_simp; ring
  refine ⟨R, improve_admissible hw hS.low_nonneg hS.top_nonneg le_rfl
      (hS.cross_mono _ _ hS.low_nonneg hS.low_le), rfl, rfl, hlt, hgt, ?_,
    fun φ hφ => improve_prefers hwL hwH hLA hD0 hslackIC.le le_rfl hφ, fun φ hmono hsc => ?_,
    ⟨fun z => min z (UL vL R), chooser_min _, min_strict hwL hwH.le hlt (by linarith)⟩, ?_⟩
  · have hyR : R.yL = yLs := rfl
    have hyL : L.yL = yLs := by rw [hL]; rfl
    have e1 : R.cL - R.yL = UL vL R + vL yLs - yLs := by simp only [UL, hyR]; ring
    have e2 : L.cL - yLs = UL vL L + vL yLs - yLs := by simp only [UL, hyL]; ring
    rw [e1, e2]; linarith
  · unfold vval
    exact two_contract_strict hmono hsc hwL hwH hlt (by linarith) hgt hm.le
  · unfold vval; simp only [id]; linarith

theorem highest_type_undistorted {v : ℝ → ℝ} {yHs d : ℝ} (hpos : 0 < yHs)
    (hbest : ∀ y, 0 ≤ y → y - v y ≤ yHs - v yHs) (hd : HasDerivAt v d yHs) : 1 - d = 0 :=
  (MarketFailures.isLocalMax_of_forall_ge (f := fun y => y - v y) hpos hbest).hasDerivAt_eq_zero
    ((hasDerivAt_id' yHs).sub hd)

@[deprecated highest_type_undistorted (since := "2026-12-11")]
theorem top_rate_zero {v : ℝ → ℝ} {yHs d : ℝ} (hpos : 0 < yHs) (hbest : ∀ y, 0 ≤ y → y - v y ≤ yHs - v yHs)
    (hd : HasDerivAt v d yHs) : 1 - d = 0 :=
  highest_type_undistorted hpos hbest hd

theorem raise_bottom (hS : Screening vL vH yLs yHs) {wL wH E : ℝ} (hwL : 0 < wL) (hwH : 0 < wH) {A : Alloc}
    (hA : Admissible vL vH wL wH E A) (hic : UH vH A - UL vL A = D vL vH A.yL) {y' : ℝ} (hy0 : 0 ≤ y')
    (hyH : y' ≤ yHs) (hD : D vL vH A.yL ≤ D vL vH y')
    (hf : wL * (A.yL - vL A.yL) - wH * D vL vH A.yL < wL * (y' - vL y') - wH * D vL vH y') :
    ∃ A', Admissible vL vH wL wH E A' ∧ UL vL A < UL vL A' ∧ UH vH A < UH vH A' := by
  have hw : 0 < wL + wH := by linarith
  obtain ⟨-, hb, hyL0, hyH0⟩ := hA
  have hb' := (budget_iff (vL := vL) (vH := vH)).1 hb
  unfold surp at hb'
  have hsH : A.yH - vH A.yH ≤ yHs - vH yHs := by
    rcases eq_or_ne A.yH yHs with e | e
    · rw [e]
    · exact (hS.top_unique _ hyH0 e).le
  set u := (wL * (y' - vL y') + wH * (yHs - vH yHs) - wH * D vL vH y' - E) / (wL + wH) with hu
  have hWu : (wL + wH) * u = wL * (y' - vL y') + wH * (yHs - vH yHs) - wH * D vL vH y' - E := by
    rw [hu]; field_simp
  refine ⟨mk vL vH y' yHs u (u + D vL vH y'), ⟨ic_iff.2 ⟨?_, ?_⟩, ?_, hy0, hS.top_nonneg⟩, ?_, ?_⟩
  · rw [UL_mk, UH_mk]; simp [mk]
  · rw [UL_mk, UH_mk]; simp only [mk]
    have := hS.cross_mono _ _ hy0 hyH
    linarith
  · unfold Budget; simp only [mk]; unfold D at hWu ⊢; nlinarith
  · rw [UL_mk]
    have hUH : UH vH A = UL vL A + D vL vH A.yL := by linarith
    rw [hUH] at hb'
    nlinarith [mul_le_mul_of_nonneg_left hsH hwH.le]
  · rw [UH_mk]
    have hUH : UH vH A = UL vL A + D vL vH A.yL := by linarith
    rw [hUH] at hb'
    have : UL vL A < u := by nlinarith [mul_le_mul_of_nonneg_left hsH hwH.le]
    linarith

theorem lower_to_first_best (hS : Screening vL vH yLs yHs) {wL wH E : ℝ} (hwL : 0 < wL) (hwH : 0 < wH)
    {A : Alloc} (hA : Admissible vL vH wL wH E A) (hy : yLs < A.yL) :
    ∃ A', Admissible vL vH wL wH E A' ∧ UL vL A < UL vL A' ∧ UH vH A < UH vH A' := by
  have hw : 0 < wL + wH := by linarith
  obtain ⟨hic, hb, hyL0, hyH0⟩ := hA
  obtain ⟨hlo, hhi⟩ := ic_iff.1 hic
  have hD : D vL vH yLs ≤ UH vH A - UL vL A := (hS.cross_mono _ _ hS.low_nonneg hy.le).trans hlo
  have hsL : A.yL - vL A.yL < yLs - vL yLs := hS.low_unique _ hyL0 hy.ne'
  have hs : surp vL vH wL wH A.yL A.yH < surp vL vH wL wH yLs A.yH := by
    unfold surp; nlinarith [mul_lt_mul_of_pos_left hsL hwL]
  have hδ := slack_pos (E := E) (A := A) hw hb hs
  refine ⟨improve vL vH wL wH E A yLs A.yH (UH vH A - UL vL A),
    improve_admissible hw hS.low_nonneg hyH0 hD hhi, ?_, ?_⟩
  · rw [improve_UL]; simp only [sub_self, mul_zero, zero_div, add_zero]; linarith
  · rw [improve_UH]; simp only [sub_self, mul_zero, zero_div, sub_zero]; linarith

theorem vval_pareto {wL wH : ℝ} (hwL : 0 < wL) (hwH : 0 < wH) {A A' : Alloc} (h1 : UL vL A < UL vL A')
    (h2 : UH vH A < UH vH A') :
    (∀ φ, Chooser φ → vval vL vH φ wL wH A ≤ vval vL vH φ wL wH A') ∧
      vval vL vH id wL wH A < vval vL vH id wL wH A' := by
  refine ⟨fun φ hφ => ?_, ?_⟩
  · unfold vval
    nlinarith [mul_le_mul_of_nonneg_left (hφ.1 h1.le) hwL.le, mul_le_mul_of_nonneg_left (hφ.1 h2.le) hwH.le]
  · unfold vval; simp only [id]; nlinarith [mul_lt_mul_of_pos_left h1 hwL, mul_lt_mul_of_pos_left h2 hwH]

end Mirrlees

theorem concave_utility_redistribution {u vL vH : ℝ → ℝ} {yL yH wL wH : ℝ} (hmono : Monotone u)
    (hsc : StrictConcaveOn ℝ Set.univ u) (hcont : Continuous u) (hwL : 0 < wL) (hwH : 0 < wH) (hy : yL < yH)
    (hICH : u yL - vH yL < u yH - vH yH) (hICL : u yH - vL yH ≤ u yL - vL yL) (hD : 0 ≤ vL yL - vH yL) :
    ∃ ε > 0, u (yL + wH * ε) - vH yL ≤ u (yH - wL * ε) - vH yH ∧
      u (yH - wL * ε) - vL yH ≤ u (yL + wH * ε) - vL yL ∧
      wL * (yL + wH * ε) + wH * (yH - wL * ε) = wL * yL + wH * yH ∧
      (∀ φ, Chooser φ → wL * φ (u yL - vL yL) + wH * φ (u yH - vH yH) ≤
        wL * φ (u (yL + wH * ε) - vL yL) + wH * φ (u (yH - wL * ε) - vH yH)) ∧
      wL * (u yL - vL yL) + wH * (u yH - vH yH) <
        wL * (u (yL + wH * ε) - vL yL) + wH * (u (yH - wL * ε) - vH yH) := by
  have c1 : Continuous fun ε : ℝ => u (yH - wL * ε) - vH yH - (u (yL + wH * ε) - vH yL) := by fun_prop
  have c2 : Continuous fun ε : ℝ => u (yH - wL * ε) - vH yH - (u (yL + wH * ε) - vL yL) := by fun_prop
  have c3 : Continuous fun ε : ℝ => (yH - wL * ε) - (yL + wH * ε) := by fun_prop
  have h1 : (0 : ℝ) < u (yH - wL * 0) - vH yH - (u (yL + wH * 0) - vH yL) := by
    simp only [mul_zero, sub_zero, add_zero]; linarith
  have h2 : (0 : ℝ) < u (yH - wL * 0) - vH yH - (u (yL + wH * 0) - vL yL) := by
    simp only [mul_zero, sub_zero, add_zero]; linarith
  have h3 : (0 : ℝ) < (yH - wL * 0) - (yL + wH * 0) := by
    simp only [mul_zero, sub_zero, add_zero]; linarith
  have e1 := ((c1.tendsto 0).eventually (lt_mem_nhds h1)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have e2 := ((c2.tendsto 0).eventually (lt_mem_nhds h2)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have e3 := ((c3.tendsto 0).eventually (lt_mem_nhds h3)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have e4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, f1, f2, f3, hε⟩ := (e1.and (e2.and (e3.and e4))).exists
  have hcL : yL < yL + wH * ε := by nlinarith [mul_pos hwH hε]
  have hcH : yH - wL * ε < yH := by nlinarith [mul_pos hwL hε]
  have hm : wL * (yL + wH * ε) + wH * (yH - wL * ε) = wL * yL + wH * yH := by ring
  have hstrict := two_contract_strict hmono hsc hwL hwH hcL (by linarith) hcH hm.ge
  have huL := hmono hcL.le
  have huH := hmono hcH.le
  refine ⟨ε, hε, by linarith, by linarith, hm, fun φ hφ => two_contract hφ hwL.le hwH.le (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith), by linarith⟩

section MirrleesVeil

variable {W : World} {C : Contract W}

structure TwoTypes (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (vL vH : ℝ → ℝ) (E : ℝ)
    (alloc : C.Law → Alloc) : Prop where
  wL_pos : 0 < wt C G ty false
  wH_pos : 0 < wt C G ty true
  inside : ∀ l s b, b ∈ G → C.welfare l s b = if ty b then UH vH (alloc l) else UL vL (alloc l)
  outside : ∀ l l' s b, b ∉ G → C.welfare l s b = C.welfare l' s b
  rich : ∀ A, Admissible vL vH (wt C G ty false) (wt C G ty true) E A → ∃ l ∈ C.feasible, alloc l = A

variable {G : Finset W.Being} {ty : W.Being → Bool} {vL vH : ℝ → ℝ} {E : ℝ} {alloc : C.Law → Alloc}

theorem group_value_of_inside
    (hin : ∀ l s b, b ∈ G → C.welfare l s b = if ty b then UH vH (alloc l) else UL vL (alloc l))
    (φ : ℝ → ℝ) (l : C.Law) (s : C.State) :
    ∑ b ∈ G, C.chance b * φ (C.welfare l s b) =
      vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) := by
  have e : ∀ b ∈ G, C.chance b * φ (C.welfare l s b) =
      C.chance b * (fun i => φ (if i then UH vH (alloc l) else UL vL (alloc l))) (ty b) := by
    intro b hb; rw [hin l s b hb]
  rw [Finset.sum_congr rfl e, sum_by_type G ty (fun i => φ (if i then UH vH (alloc l) else UL vL (alloc l)))]
  simp [vval]

theorem superior_of_inside [Nonempty C.State]
    (hin : ∀ l s b, b ∈ G → C.welfare l s b = if ty b then UH vH (alloc l) else UL vL (alloc l))
    (hout : ∀ l l' s b, b ∉ G → C.welfare l s b = C.welfare l' s b) {l l' : C.Law}
    (hle : ∀ φ, Chooser φ → vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) ≤
      vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l'))
    (hlt : ∃ φ, Chooser φ ∧ vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) <
      vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l')) : C.Superior l' l := by
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine superior_of_groupState (G := G) (fun s b hb => hout l' l s b hb) (fun φ hφ s => ?_) ?_
  · rw [group_value_of_inside hin, group_value_of_inside hin]; exact hle φ hφ
  · obtain ⟨φ, hφ, h⟩ := hlt
    exact ⟨φ, hφ, s0, by rw [group_value_of_inside hin, group_value_of_inside hin]; exact h⟩

theorem unbeaten_of_inside [Nonempty C.State]
    (hin : ∀ l s b, b ∈ G → C.welfare l s b = if ty b then UH vH (alloc l) else UL vL (alloc l))
    (hout : ∀ l l' s b, b ∉ G → C.welfare l s b = C.welfare l' s b) {P : Alloc → Prop}
    (hrich : ∀ A, P A → ∃ l ∈ C.feasible, alloc l = A) {l : C.Law} (h : C.Justified l) {A' : Alloc} (hA' : P A')
    (hle : ∀ φ, Chooser φ → vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) ≤
      vval vL vH φ (wt C G ty false) (wt C G ty true) A')
    (hlt : ∃ φ, Chooser φ ∧ vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) <
      vval vL vH φ (wt C G ty false) (wt C G ty true) A') : False := by
  obtain ⟨l', hl', rfl⟩ := hrich A' hA'
  exact h.2 l' hl' (superior_of_inside hin hout hle hlt)

theorem TwoTypes.toHidden (hT : TwoTypes C G ty vL vH E alloc) :
    HiddenAbility C G ty (fun i A => if i then UH vH A else UL vL A)
      {A | Admissible vL vH (wt C G ty false) (wt C G ty true) E A} alloc :=
  ⟨hT.inside, hT.outside, fun A hA => hT.rich A hA⟩

theorem TwoTypes.of_hidden (P : HiddenAbility C G ty (fun i A => if i then UH vH A else UL vL A)
      {A | Admissible vL vH (wt C G ty false) (wt C G ty true) E A} alloc)
    (hL : 0 < wt C G ty false) (hH : 0 < wt C G ty true) : TwoTypes C G ty vL vH E alloc :=
  ⟨hL, hH, P.inside, P.outside, fun A hA => P.rich A hA⟩

theorem TwoTypes.group_value (hT : TwoTypes C G ty vL vH E alloc) (φ : ℝ → ℝ) (l : C.Law) (s : C.State) :
    ∑ b ∈ G, C.chance b * φ (C.welfare l s b) =
      vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) :=
  group_value_of_inside hT.inside φ l s

theorem TwoTypes.superior [Nonempty C.State] (hT : TwoTypes C G ty vL vH E alloc) {l l' : C.Law}
    (hle : ∀ φ, Chooser φ → vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) ≤
      vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l'))
    (hlt : ∃ φ, Chooser φ ∧ vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) <
      vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l')) : C.Superior l' l :=
  superior_of_inside hT.inside hT.outside hle hlt

theorem TwoTypes.unbeaten [Nonempty C.State] (hT : TwoTypes C G ty vL vH E alloc) {l : C.Law}
    (h : C.Justified l) {A' : Alloc} (hA' : Admissible vL vH (wt C G ty false) (wt C G ty true) E A')
    (hle : ∀ φ, Chooser φ → vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) ≤
      vval vL vH φ (wt C G ty false) (wt C G ty true) A')
    (hlt : ∃ φ, Chooser φ ∧ vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) <
      vval vL vH φ (wt C G ty false) (wt C G ty true) A') : False :=
  unbeaten_of_inside hT.inside hT.outside hT.rich h hA' hle hlt

theorem Justified.mirrlees [Nonempty C.State] {yLs yHs : ℝ} (hT : TwoTypes C G ty vL vH E alloc)
    (hS : Screening vL vH yLs yHs) {l : C.Law} (h : C.Justified l)
    (hA : Admissible vL vH (wt C G ty false) (wt C G ty true) E (alloc l)) :
    (alloc l).yH = yHs ∧ UH vH (alloc l) - UL vL (alloc l) = D vL vH (alloc l).yL ∧
      wt C G ty false * ((alloc l).cL - (alloc l).yL) + wt C G ty true * ((alloc l).cH - (alloc l).yH) + E = 0 ∧
      (yLs ≠ yHs → (alloc l).yL ≠ yHs) := by
  have hwL := hT.wL_pos
  have hwH := hT.wH_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hy
    obtain ⟨A', hA', -, hle, hlt⟩ := top_undistorted hS hwL hwH hA hy
    exact hT.unbeaten h hA' hle ⟨id, chooser_id, hlt⟩
  · obtain ⟨hlo, -⟩ := ic_iff.1 hA.1
    by_contra hne
    obtain ⟨A', hA', -, -, -, -, hle, hlt⟩ :=
      ic_binds hwL hwH hS.cross_nonneg hA (lt_of_le_of_ne hlo (Ne.symm hne))
    exact hT.unbeaten h hA' hle hlt
  · by_contra hne
    obtain ⟨A', hA', h1, h2⟩ := budget_binds hwL hwH hA (lt_of_le_of_ne hA.2.1 hne)
    exact hT.unbeaten h hA' (vval_pareto hwL hwH h1 h2).1 ⟨id, chooser_id, (vval_pareto hwL hwH h1 h2).2⟩
  · intro hne hpool
    obtain ⟨A', hA', h1, h2⟩ := pooling_improves hS hwL hwH hA hpool hne
    exact hT.unbeaten h hA' (vval_pareto hwL hwH h1 h2).1 ⟨id, chooser_id, (vval_pareto hwL hwH h1 h2).2⟩

theorem Justified.redistributes [Nonempty C.State] {yLs yHs : ℝ} (hT : TwoTypes C G ty vL vH 0 alloc)
    (hS : Screening vL vH yLs yHs) (hne : yLs ≠ yHs) {l : C.Law} (h : C.Justified l)
    (hA : Admissible vL vH (wt C G ty false) (wt C G ty true) 0 (alloc l)) :
    (alloc l).yL < (alloc l).cL ∧ (alloc l).cH < (alloc l).yH ∧ (alloc l).yH = yHs := by
  obtain ⟨htop, hic, hb, hpool⟩ := Justified.mirrlees hT hS h hA
  have hwL := hT.wL_pos
  have hwH := hT.wH_pos
  have hnt := net_transfer hb hic
  rw [htop, sub_zero] at hnt
  have hgain := hS.top_unique _ hA.2.2.1 (hpool hne)
  have hpos : 0 < (wt C G ty false + wt C G ty true) * ((alloc l).cL - (alloc l).yL) := by
    rw [hnt]; exact mul_pos hwH (by linarith)
  have hcL : (alloc l).yL < (alloc l).cL := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ wt C G ty false + wt C G ty true)
      (by linarith : (0 : ℝ) ≤ (alloc l).yL - (alloc l).cL)]
  refine ⟨hcL, ?_, htop⟩
  by_contra hc; push Not at hc
  nlinarith [mul_pos hwL (sub_pos.2 hcL), mul_nonneg hwH.le (sub_nonneg.2 hc)]

theorem Justified.not_laissezFaire [Nonempty C.State] {yLs yHs : ℝ} (hT : TwoTypes C G ty vL vH E alloc)
    (hS : Screening vL vH yLs yHs) (hne : yLs ≠ yHs) {l : C.Law} (h : C.Justified l) :
    alloc l ≠ lf (wt C G ty false) (wt C G ty true) E yLs yHs := by
  intro heq
  obtain ⟨R, hR, -, -, -, -, -, hle, -, hlt, -⟩ := costless_redistribution hS hne (E := E) hT.wL_pos hT.wH_pos
  exact hT.unbeaten h hR (fun φ hφ => heq ▸ hle φ hφ) (heq ▸ hlt)

theorem Justified.bottom_band [Nonempty C.State] {yLs yHs : ℝ} (hT : TwoTypes C G ty vL vH E alloc)
    (hS : Screening vL vH yLs yHs) {l : C.Law} (h : C.Justified l)
    (hA : Admissible vL vH (wt C G ty false) (wt C G ty true) E (alloc l)) :
    (alloc l).yL ≤ yLs ∧ ∀ y', 0 ≤ y' → y' ≤ yHs → D vL vH (alloc l).yL ≤ D vL vH y' →
      wt C G ty false * (y' - vL y') - wt C G ty true * D vL vH y' ≤
        wt C G ty false * ((alloc l).yL - vL (alloc l).yL) - wt C G ty true * D vL vH (alloc l).yL := by
  have hwL := hT.wL_pos
  have hwH := hT.wH_pos
  refine ⟨?_, fun y' hy0 hyH hD => ?_⟩
  · by_contra hy; push Not at hy
    obtain ⟨A', hA', h1, h2⟩ := lower_to_first_best hS hwL hwH hA hy
    exact hT.unbeaten h hA' (vval_pareto hwL hwH h1 h2).1 ⟨id, chooser_id, (vval_pareto hwL hwH h1 h2).2⟩
  · by_contra hf; push Not at hf
    obtain ⟨-, hic, -, -⟩ := Justified.mirrlees hT hS h hA
    obtain ⟨A', hA', h1, h2⟩ := raise_bottom hS hwL hwH hA hic hy0 hyH hD hf
    exact hT.unbeaten h hA' (vval_pareto hwL hwH h1 h2).1 ⟨id, chooser_id, (vval_pareto hwL hwH h1 h2).2⟩

end MirrleesVeil

section Saving

theorem capital_bundle_affordable {w r τ c1 : ℝ} (hr : 0 < 1 + r) :
    c1 + (w - c1) * (1 + r * (1 - τ)) / (1 + r) = w - (w - c1) * r * τ / (1 + r) := by
  field_simp; ring

theorem consumption_tax_lumpSum {w r τc c1 c2 : ℝ} (hτ : 0 < 1 + τc) (hb : (1 + τc) * (c1 + c2 / (1 + r)) = w) :
    c1 + c2 / (1 + r) = w - w * τc / (1 + τc) ∧ τc * (c1 + c2 / (1 + r)) = w * τc / (1 + τc) := by
  have h : c1 + c2 / (1 + r) = w / (1 + τc) := by
    rw [eq_div_iff hτ.ne']; linarith
  rw [h]
  exact ⟨by field_simp; ring, by ring⟩

theorem consumption_tax_better {U : ℝ → ℝ → ℝ} {w r τ c1 d1 d2 : ℝ} (hr : 0 < 1 + r)
    (hbest : ∀ e1 e2, e1 + e2 / (1 + r) = w - (w - c1) * r * τ / (1 + r) → U e1 e2 ≤ U d1 d2) :
    U c1 ((w - c1) * (1 + r * (1 - τ))) ≤ U d1 d2 :=
  hbest _ _ (capital_bundle_affordable hr)

noncomputable def Uq (a c1 c2 : ℝ) : ℝ := a * c1 - c1 ^ 2 / 2 + c2

theorem capital_choice (a w ρ' c1 : ℝ) : Uq a c1 ((w - c1) * ρ') ≤ Uq a (a - ρ') ((w - (a - ρ')) * ρ') := by
  unfold Uq; nlinarith [sq_nonneg (c1 - (a - ρ'))]

theorem lumpSum_choice (a ρ W' e1 : ℝ) : Uq a e1 (ρ * (W' - e1)) ≤ Uq a (a - ρ) (ρ * (W' - (a - ρ))) := by
  unfold Uq; nlinarith [sq_nonneg (e1 - (a - ρ))]

theorem saving_tax_loss (a w r τ : ℝ) (hr : 0 < 1 + r) :
    Uq a (a - (1 + r)) ((1 + r) * ((w - (w - (a - (1 + r * (1 - τ)))) * r * τ / (1 + r)) - (a - (1 + r)))) -
      Uq a (a - (1 + r * (1 - τ))) ((w - (a - (1 + r * (1 - τ)))) * (1 + r * (1 - τ))) = (r * τ) ^ 2 / 2 := by
  unfold Uq
  field_simp
  ring

structure SAlloc where
  yL : ℝ
  aL : ℝ
  bL : ℝ
  yH : ℝ
  aH : ℝ
  bH : ℝ

variable (vL vH hL hH : ℝ → ℝ)

noncomputable def SUL (A : SAlloc) : ℝ := A.aL + hL A.bL - vL A.yL

noncomputable def SUH (A : SAlloc) : ℝ := A.aH + hH A.bH - vH A.yH

def SIC (A : SAlloc) : Prop :=
  A.aL + hH A.bL - vH A.yL ≤ SUH vH hH A ∧ A.aH + hL A.bH - vL A.yH ≤ SUL vL hL A

def SBudget (wL wH p E : ℝ) (A : SAlloc) : Prop :=
  wL * (A.aL + p * A.bL - A.yL) + wH * (A.aH + p * A.bH - A.yH) + E ≤ 0

def SAdmissible (wL wH p E : ℝ) (A : SAlloc) : Prop :=
  SIC vL vH hL hH A ∧ SBudget wL wH p E A ∧ 0 ≤ A.yL ∧ 0 ≤ A.yH ∧ 0 ≤ A.bL ∧ 0 ≤ A.bH

noncomputable def asImprove (h : ℝ → ℝ) (wL wH p bs : ℝ) (A : SAlloc) : SAlloc :=
  ⟨A.yL, A.aL + h A.bL - h bs + (wL * ((h bs - p * bs) - (h A.bL - p * A.bL)) +
      wH * ((h bs - p * bs) - (h A.bH - p * A.bH))) / (wL + wH), bs,
    A.yH, A.aH + h A.bH - h bs + (wL * ((h bs - p * bs) - (h A.bL - p * A.bL)) +
      wH * ((h bs - p * bs) - (h A.bH - p * A.bH))) / (wL + wH), bs⟩

variable {vL vH}

theorem atkinson_stiglitz {h : ℝ → ℝ} {wL wH p E bs : ℝ} (hwL : 0 < wL) (hwH : 0 < wH) (hbs0 : 0 ≤ bs)
    (hbs : ∀ b, b ≠ bs → h b - p * b < h bs - p * bs) {A : SAlloc}
    (hA : SAdmissible vL vH h h wL wH p E A) (hd : A.bL ≠ bs ∨ A.bH ≠ bs) :
    ∃ A', SAdmissible vL vH h h wL wH p E A' ∧ A'.bL = bs ∧ A'.bH = bs ∧ A'.yL = A.yL ∧ A'.yH = A.yH ∧
      SUL vL h A < SUL vL h A' ∧ SUH vH h A < SUH vH h A' := by
  have hw : 0 < wL + wH := by linarith
  obtain ⟨⟨h1, h2⟩, hb, hyL, hyH, -, -⟩ := hA
  have hkL : h A.bL - p * A.bL ≤ h bs - p * bs := by
    rcases eq_or_ne A.bL bs with e | e
    · rw [e]
    · exact (hbs _ e).le
  have hkH : h A.bH - p * A.bH ≤ h bs - p * bs := by
    rcases eq_or_ne A.bH bs with e | e
    · rw [e]
    · exact (hbs _ e).le
  set δ := (wL * ((h bs - p * bs) - (h A.bL - p * A.bL)) + wH * ((h bs - p * bs) - (h A.bH - p * A.bH))) /
    (wL + wH) with hδ
  have hδpos : 0 < δ := by
    refine div_pos ?_ hw
    rcases hd with e | e
    · nlinarith [mul_lt_mul_of_pos_left (sub_pos.2 (hbs _ e)) hwL, mul_nonneg hwH.le (sub_nonneg.2 hkH)]
    · nlinarith [mul_lt_mul_of_pos_left (sub_pos.2 (hbs _ e)) hwH, mul_nonneg hwL.le (sub_nonneg.2 hkL)]
  have hWδ : (wL + wH) * δ =
      wL * ((h bs - p * bs) - (h A.bL - p * A.bL)) + wH * ((h bs - p * bs) - (h A.bH - p * A.bH)) := by
    rw [hδ]; field_simp
  refine ⟨asImprove h wL wH p bs A, ⟨⟨?_, ?_⟩, ?_, hyL, hyH, hbs0, hbs0⟩, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [SUH, asImprove] at h1 ⊢; rw [← hδ]; linarith
  · simp only [SUL, asImprove] at h2 ⊢; rw [← hδ]; linarith
  · unfold SBudget at hb ⊢; simp only [asImprove]; rw [← hδ]; nlinarith [hWδ]
  · simp only [SUL, asImprove]; rw [← hδ]; linarith
  · simp only [SUH, asImprove]; rw [← hδ]; linarith

theorem saving_wedge_zero {h : ℝ → ℝ} {p bs d : ℝ} (hpos : 0 < bs) (hbest : ∀ b, 0 ≤ b → h b - p * b ≤ h bs - p * bs)
    (hd : HasDerivAt h d bs) : d - p = 0 :=
  (MarketFailures.isLocalMax_of_forall_ge (f := fun b => h b - p * b) hpos hbest).hasDerivAt_eq_zero
    (hd.sub ((hasDerivAt_id' bs).const_mul p) |>.congr_deriv (by ring))

variable {W : World} {C : Contract W}

structure TwoTypesS (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (vL vH hL hH : ℝ → ℝ) (p E : ℝ)
    (alloc : C.Law → SAlloc) : Prop where
  wL_pos : 0 < wt C G ty false
  wH_pos : 0 < wt C G ty true
  inside : ∀ l s b, b ∈ G → C.welfare l s b = if ty b then SUH vH hH (alloc l) else SUL vL hL (alloc l)
  outside : ∀ l l' s b, b ∉ G → C.welfare l s b = C.welfare l' s b
  rich : ∀ A, SAdmissible vL vH hL hH (wt C G ty false) (wt C G ty true) p E A → ∃ l ∈ C.feasible, alloc l = A

theorem TwoTypesS.toHidden {G : Finset W.Being} {ty : W.Being → Bool} {vL vH hL hH : ℝ → ℝ} {p E : ℝ}
    {alloc : C.Law → SAlloc} (hT : TwoTypesS C G ty vL vH hL hH p E alloc) :
    HiddenAbility C G ty (fun i A => if i then SUH vH hH A else SUL vL hL A)
      {A | SAdmissible vL vH hL hH (wt C G ty false) (wt C G ty true) p E A} alloc :=
  ⟨hT.inside, hT.outside, fun A hA => hT.rich A hA⟩

theorem TwoTypesS.of_hidden {G : Finset W.Being} {ty : W.Being → Bool} {vL vH hL hH : ℝ → ℝ} {p E : ℝ}
    {alloc : C.Law → SAlloc} (P : HiddenAbility C G ty (fun i A => if i then SUH vH hH A else SUL vL hL A)
      {A | SAdmissible vL vH hL hH (wt C G ty false) (wt C G ty true) p E A} alloc)
    (hwL : 0 < wt C G ty false) (hwH : 0 < wt C G ty true) : TwoTypesS C G ty vL vH hL hH p E alloc :=
  ⟨hwL, hwH, P.inside, P.outside, fun A hA => P.rich A hA⟩

theorem Justified.saving_undistorted [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → Bool}
    {h : ℝ → ℝ} {p E bs : ℝ} {alloc : C.Law → SAlloc} (hT : TwoTypesS C G ty vL vH h h p E alloc) (hbs0 : 0 ≤ bs)
    (hbs : ∀ b, b ≠ bs → h b - p * b < h bs - p * bs) {l : C.Law} (hl : C.Justified l)
    (hA : SAdmissible vL vH h h (wt C G ty false) (wt C G ty true) p E (alloc l)) :
    (alloc l).bL = bs ∧ (alloc l).bH = bs := by
  by_contra hd
  rw [not_and_or] at hd
  obtain ⟨A', hA', -, -, -, -, h1, h2⟩ := atkinson_stiglitz hT.wL_pos hT.wH_pos hbs0 hbs hA hd
  obtain ⟨l', hl', rfl⟩ := hT.rich A' hA'
  obtain ⟨b0, hb0⟩ : ∃ b, b ∈ G.filter (fun b => ty b = false) := by
    have := hT.wL_pos
    unfold wt at this
    by_contra hne; push Not at hne
    rw [Finset.filter_eq_empty_iff.2 fun b hb hb' => hne b (Finset.mem_filter.2 ⟨hb, hb'⟩)] at this
    simp at this
  obtain ⟨hb0G, hb0t⟩ := Finset.mem_filter.1 hb0
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine hl.efficient ⟨l', hl', fun s b => ?_, s0, b0, ?_⟩
  · by_cases hbG : b ∈ G
    · rw [hT.inside l s b hbG, hT.inside l' s b hbG]
      split_ifs
      · exact h2.le
      · exact h1.le
    · exact (hT.outside l l' s b hbG).le
  · rw [hT.inside l s0 b0 hb0G, hT.inside l' s0 b0 hb0G, hb0t]
    simpa using h1

end Saving

section Inheritance

variable {W : World} {C : Contract W}

theorem inheritance_equalize_superior [Nonempty C.State] {G : Finset W.Being} {inh : ℝ → C.Law} {e : ℝ}
    {A : W.Being → ℝ} {τ : ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inh τ) s b =
      e + (1 - τ) * A b + τ * ((∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c))
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inh τ) s b = C.welfare (inh τ') s b) (hτ : τ ≠ 1)
    (hne : ∃ b ∈ G, A b ≠ (∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c) :
    C.Superior (inh 1) (inh τ) := by
  set Ab := (∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c with hAb
  obtain ⟨b1, hb1, hne1⟩ := hne
  have hP : 0 < ∑ c ∈ G, C.chance c := Finset.sum_pos (fun c _ => C.chance_pos c) ⟨b1, hb1⟩
  have hmean : ∀ s, MarketFailures.mean C G (inh τ) s = e + Ab := by
    intro s
    unfold MarketFailures.mean
    have e0 : ∑ b ∈ G, C.chance b * C.welfare (inh τ) s b =
        ∑ b ∈ G, ((e + τ * Ab) * C.chance b + (1 - τ) * (C.chance b * A b)) :=
      Finset.sum_congr rfl fun b hb => by rw [hin τ s b hb]; ring
    rw [e0, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hQ : ∑ c ∈ G, C.chance c * A c = Ab * ∑ c ∈ G, C.chance c := by rw [hAb]; field_simp
    rw [hQ]; field_simp; ring
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine MarketFailures.equalize_superior (G := G) (fun s b hb => ?_) (fun s b hb => hout 1 τ s b hb)
    ⟨s0, b1, hb1, ?_⟩
  · rw [hin 1 s b hb, hmean]; ring
  · rw [hin τ s0 b1 hb1, hmean]
    intro heq
    apply hne1
    have h0 : (1 - τ) * (A b1 - Ab) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd (by linarith : τ = 1) hτ
    · linarith

theorem Justified.inheritance_full [Nonempty C.State] {G : Finset W.Being} {inh : ℝ → C.Law} {e : ℝ}
    {A : W.Being → ℝ} {τ : ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inh τ) s b =
      e + (1 - τ) * A b + τ * ((∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c))
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inh τ) s b = C.welfare (inh τ') s b)
    (hne : ∃ b ∈ G, A b ≠ (∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c) (hfeas : inh 1 ∈ C.feasible)
    (h : C.Justified (inh τ)) : τ = 1 := by
  by_contra hτ
  exact h.2 _ hfeas (inheritance_equalize_superior hin hout hτ hne)

noncomputable def wmean (p q xL xH : ℝ) : ℝ := (p * xL + q * xH) / (p + q)

noncomputable def heir (X Ab x A t τ : ℝ) : ℝ := (1 - t) ^ 2 * x / 2 + t * (1 - t) * X + ((1 - τ) * A + τ * Ab)

theorem inheritance_contraction {p q xL xH AL AH t τ τ' : ℝ} (hp : 0 < p) (hq : 0 < q) (hx : xL ≤ xH)
    (hA : AL ≤ AH) (hττ' : τ ≤ τ') (hτ' : τ' ≤ 1) :
    (∀ φ, Chooser φ →
      p * φ (heir (wmean p q xL xH) (wmean p q AL AH) xL AL t τ) +
        q * φ (heir (wmean p q xL xH) (wmean p q AL AH) xH AH t τ) ≤
      p * φ (heir (wmean p q xL xH) (wmean p q AL AH) xL AL t τ') +
        q * φ (heir (wmean p q xL xH) (wmean p q AL AH) xH AH t τ')) ∧
    heir (wmean p q xL xH) (wmean p q AL AH) xL AL t τ' ≤ heir (wmean p q xL xH) (wmean p q AL AH) xH AH t τ' ∧
    (AL < AH → τ < τ' →
      heir (wmean p q xL xH) (wmean p q AL AH) xL AL t τ < heir (wmean p q xL xH) (wmean p q AL AH) xL AL t τ') := by
  have hpq : 0 < p + q := by linarith
  have hAbL : wmean p q AL AH - AL = q * (AH - AL) / (p + q) := by unfold wmean; field_simp; ring
  have hAbH : AH - wmean p q AL AH = p * (AH - AL) / (p + q) := by unfold wmean; field_simp; ring
  have h1 : 0 ≤ wmean p q AL AH - AL := by rw [hAbL]; exact div_nonneg (mul_nonneg hq.le (by linarith)) hpq.le
  have h2 : 0 ≤ AH - wmean p q AL AH := by rw [hAbH]; exact div_nonneg (mul_nonneg hp.le (by linarith)) hpq.le
  set X := wmean p q xL xH
  set Ab := wmean p q AL AH
  have hord : heir X Ab xL AL t τ' ≤ heir X Ab xH AH t τ' := by
    unfold heir
    nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg (1 - t)), mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ')
      (by linarith : (0 : ℝ) ≤ AH - AL)]
  refine ⟨fun φ hφ => two_contract hφ hp.le hq.le ?_ ?_ ?_ ?_ ?_, hord, fun hlt hτlt => ?_⟩
  · unfold heir; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ τ' - τ) h1]
  · exact hord.trans (by unfold heir; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ τ' - τ) h2])
  · exact (by unfold heir; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ τ' - τ) h1] :
      heir X Ab xL AL t τ ≤ heir X Ab xL AL t τ').trans hord
  · unfold heir; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ τ' - τ) h2]
  · have e : p * ((1 - τ) * AL + τ * Ab) + q * ((1 - τ) * AH + τ * Ab) = p * AL + q * AH := by
      simp only [Ab, wmean]; field_simp; ring
    have e' : p * ((1 - τ') * AL + τ' * Ab) + q * ((1 - τ') * AH + τ' * Ab) = p * AL + q * AH := by
      simp only [Ab, wmean]; field_simp; ring
    unfold heir; nlinarith [e, e']
  · have hpos : 0 < wmean p q AL AH - AL := by
      rw [hAbL]; exact div_pos (mul_pos hq (by linarith)) hpq
    unfold heir; nlinarith [mul_pos (by linarith : (0 : ℝ) < τ' - τ) hpos]

theorem comonotone_needed :
    min (heir (wmean 1 1 1 4) (wmean 1 1 2 0) 1 2 0 1) 2 + min (heir (wmean 1 1 1 4) (wmean 1 1 2 0) 4 0 0 1) 2 <
      min (heir (wmean 1 1 1 4) (wmean 1 1 2 0) 1 2 0 0) 2 + min (heir (wmean 1 1 1 4) (wmean 1 1 2 0) 4 0 0 0) 2 := by
  norm_num [heir, wmean, min_def]

theorem earned_laffer {X Ab x A t τ : ℝ} (hx : 0 ≤ x) (hX : 0 < X) (ht : 1 / 2 < t) (ht1 : t ≤ 1) :
    heir X Ab x A t τ < heir X Ab x A (1 / 2) τ := by
  unfold heir
  have h1 : (1 - t) ^ 2 ≤ (1 - 1 / 2) ^ 2 := by nlinarith
  have h2 : t * (1 - t) < 1 / 2 * (1 - 1 / 2) := by nlinarith [sq_pos_of_pos (sub_pos.2 ht)]
  nlinarith [mul_le_mul_of_nonneg_right h1 hx, mul_lt_mul_of_pos_right h2 hX]

structure Heirs (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (xL xH AL AH : ℝ)
    (law : ℝ → ℝ → C.Law) : Prop where
  wL_pos : 0 < wt C G ty false
  wH_pos : 0 < wt C G ty true
  inside : ∀ t τ s b, b ∈ G → C.welfare (law t τ) s b =
    heir (wmean (wt C G ty false) (wt C G ty true) xL xH) (wmean (wt C G ty false) (wt C G ty true) AL AH)
      (if ty b then xH else xL) (if ty b then AH else AL) t τ
  outside : ∀ t τ t' τ' s b, b ∉ G → C.welfare (law t τ) s b = C.welfare (law t' τ') s b
  feasible : ∀ t τ, 0 ≤ t → t ≤ 1 → 0 ≤ τ → τ ≤ 1 → law t τ ∈ C.feasible
  x_nonneg : 0 ≤ xL
  x_le : xL ≤ xH
  A_le : AL ≤ AH

theorem Justified.inheritance_over_income [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → Bool}
    {xL xH AL AH : ℝ} {law : ℝ → ℝ → C.Law} (hT : Heirs C G ty xL xH AL AH law) (hA : AL < AH)
    (hX : 0 < wmean (wt C G ty false) (wt C G ty true) xL xH) {t τ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (h : C.Justified (law t τ)) : τ = 1 ∧ t ≤ 1 / 2 := by
  have hwL := hT.wL_pos
  have hwH := hT.wH_pos
  set p := wt C G ty false
  set q := wt C G ty true
  set X := wmean p q xL xH
  set Ab := wmean p q AL AH
  have hgv : ∀ (φ : ℝ → ℝ) (t τ : ℝ) (s : C.State), ∑ b ∈ G, C.chance b * φ (C.welfare (law t τ) s b) =
      p * φ (heir X Ab xL AL t τ) + q * φ (heir X Ab xH AH t τ) := by
    intro φ t τ s
    have e : ∀ b ∈ G, C.chance b * φ (C.welfare (law t τ) s b) =
        C.chance b * (fun i => φ (heir X Ab (if i then xH else xL) (if i then AH else AL) t τ)) (ty b) := by
      intro b hb; rw [hT.inside t τ s b hb]
    rw [Finset.sum_congr rfl e,
      sum_by_type G ty (fun i => φ (heir X Ab (if i then xH else xL) (if i then AH else AL) t τ))]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rfl
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine ⟨?_, ?_⟩
  · by_contra hne
    have hlt : τ < 1 := lt_of_le_of_ne hτ1 hne
    obtain ⟨hc, hord, hstrict⟩ := inheritance_contraction (t := t) hwL hwH hT.x_le hT.A_le hlt.le le_rfl
    refine h.2 _ (hT.feasible t 1 ht0 ht1 zero_le_one le_rfl) (superior_of_groupState (G := G)
      (fun s b hb => hT.outside t 1 t τ s b hb) (fun φ hφ s => ?_) ?_)
    · rw [hgv, hgv]; exact hc φ hφ
    · refine ⟨fun z => min z (heir X Ab xL AL t 1), chooser_min _, s0, ?_⟩
      rw [hgv (fun z => min z (heir X Ab xL AL t 1)), hgv (fun z => min z (heir X Ab xL AL t 1))]
      have hs := hstrict hA hlt
      rw [min_self, min_eq_right hord, min_eq_left hs.le]
      nlinarith [mul_le_mul_of_nonneg_left (min_le_right (heir X Ab xH AH t τ) (heir X Ab xL AL t 1)) hwH.le]
  · by_contra hgt
    push Not at hgt
    obtain ⟨b0, hb0⟩ : ∃ b, b ∈ G.filter (fun b => ty b = false) := by
      have := hwL
      simp only [p, wt] at this
      by_contra hn; push Not at hn
      rw [Finset.filter_eq_empty_iff.2 fun b hb hb' => hn b (Finset.mem_filter.2 ⟨hb, hb'⟩)] at this
      simp at this
    obtain ⟨hb0G, -⟩ := Finset.mem_filter.1 hb0
    have hlt : ∀ s b, b ∈ G → C.welfare (law t τ) s b < C.welfare (law (1 / 2) τ) s b := by
      intro s b hb
      rw [hT.inside t τ s b hb, hT.inside (1 / 2) τ s b hb]
      exact earned_laffer (by split_ifs <;> linarith [hT.x_nonneg, hT.x_le]) hX hgt ht1
    refine h.efficient ⟨law (1 / 2) τ, hT.feasible _ _ (by norm_num) (by norm_num) hτ0 hτ1,
      fun s b => ?_, s0, b0, hlt s0 b0 hb0G⟩
    by_cases hb : b ∈ G
    · exact (hlt s b hb).le
    · exact (hT.outside t τ (1 / 2) τ s b hb).le

theorem giver_best {k τ b : ℝ} (hk : 0 < k) :
    (1 - τ) * b - b ^ 2 / (2 * k) ≤ (1 - τ) ^ 2 * k / 2 ∧
      (1 - τ) * ((1 - τ) * k) - ((1 - τ) * k) ^ 2 / (2 * k) = (1 - τ) ^ 2 * k / 2 := by
  constructor
  · rw [← sub_nonneg]
    have e : (1 - τ) ^ 2 * k / 2 - ((1 - τ) * b - b ^ 2 / (2 * k)) = (b - (1 - τ) * k) ^ 2 / (2 * k) := by
      field_simp; ring
    rw [e]; positivity
  · field_simp; ring

noncomputable def giverW (k τ : ℝ) : ℝ := (1 - τ) ^ 2 * k / 2

noncomputable def heirE (A k Ab kb τ : ℝ) : ℝ := (1 - τ) * (A + (1 - τ) * k) + τ * (Ab + (1 - τ) * kb)

noncomputable def tauMax (Ab kb : ℝ) : ℝ := (Ab + kb) / (2 * kb)

theorem tauMax_bounds {Ab kb : ℝ} (hA : 0 ≤ Ab) (hk : 0 < kb) :
    1 / 2 ≤ tauMax Ab kb ∧ (0 < Ab → 1 / 2 < tauMax Ab kb) ∧ (kb ≤ Ab ↔ 1 ≤ tauMax Ab kb) := by
  unfold tauMax
  refine ⟨?_, fun hA' => ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [le_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

theorem inheritance_laffer {A k Ab kb τ : ℝ} (hk : 0 < kb) (hA0 : 0 ≤ A) (hk0 : 0 ≤ k)
    (h1 : tauMax Ab kb < τ) (h2 : τ ≤ 1) :
    heirE A k Ab kb τ < heirE A k Ab kb (tauMax Ab kb) ∧ giverW k τ ≤ giverW k (tauMax Ab kb) := by
  set m := tauMax Ab kb with hm
  have hm2 : 2 * kb * m = Ab + kb := by rw [hm, tauMax]; field_simp
  have hrev : (m * (Ab + (1 - m) * kb)) - τ * (Ab + (1 - τ) * kb) = kb * (τ - m) ^ 2 := by
    linear_combination (τ - m) * hm2
  have hτm : 0 < τ - m := by linarith
  constructor
  · unfold heirE
    nlinarith [mul_pos hk (pow_pos hτm 2), mul_nonneg hA0 hτm.le,
      mul_nonneg hk0 (mul_nonneg hτm.le (by linarith : (0 : ℝ) ≤ 2 - m - τ))]
  · unfold giverW
    have : (1 - τ) ^ 2 ≤ (1 - m) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hk0]

theorem inheritance_above_bound_not_justified {ι : Type*} [Fintype ι] [Nonempty C.State] {G : Finset W.Being}
    {inhL : ℝ → C.Law} {pos : W.Being → Bool × ι} {base : W.Being → ℝ} {A k : ι → ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inhL τ) s b = base b +
      if (pos b).1 then heirE (A (pos b).2) (k (pos b).2) (MarketFailures.avg A) (MarketFailures.avg k) τ
      else giverW (k (pos b).2) τ)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (hA : ∀ i, 0 ≤ A i) (hk : ∀ i, 0 ≤ k i) (hkb : 0 < MarketFailures.avg k)
    (hheir : ∃ b ∈ G, (pos b).1 = true)
    (hfeas : inhL (tauMax (MarketFailures.avg A) (MarketFailures.avg k)) ∈ C.feasible) {τ : ℝ}
    (h1 : tauMax (MarketFailures.avg A) (MarketFailures.avg k) < τ) (h2 : τ ≤ 1) : ¬ C.Justified (inhL τ) := by
  intro h
  obtain ⟨b0, hb0, hr0⟩ := hheir
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  have key : ∀ i, heirE (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) τ <
      heirE (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k)
        (tauMax (MarketFailures.avg A) (MarketFailures.avg k)) ∧
      giverW (k i) τ ≤ giverW (k i) (tauMax (MarketFailures.avg A) (MarketFailures.avg k)) :=
    fun i => inheritance_laffer hkb (hA i) (hk i) h1 h2
  refine h.efficient ⟨_, hfeas, fun s b => ?_, s0, b0, ?_⟩
  · by_cases hb : b ∈ G
    · rw [hin _ s b hb, hin _ s b hb]
      split_ifs
      · linarith [(key (pos b).2).1]
      · linarith [(key (pos b).2).2]
    · exact (hout _ _ s b hb).le
  · rw [hin _ s0 b0 hb0, hin _ s0 b0 hb0]
    simp only [hr0, ↓reduceIte]
    linarith [(key (pos b0).2).1]

theorem responsive_rate_le_half {ι : Type*} [Fintype ι] [Nonempty C.State] {G : Finset W.Being}
    {inhL : ℝ → C.Law} {pos : W.Being → Bool × ι} {base : W.Being → ℝ} {k : ι → ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inhL τ) s b = base b +
      if (pos b).1 then heirE 0 (k (pos b).2) 0 (MarketFailures.avg k) τ else giverW (k (pos b).2) τ)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (hk : ∀ i, 0 ≤ k i) (hkb : 0 < MarketFailures.avg k) (hheir : ∃ b ∈ G, (pos b).1 = true)
    (hfeas : inhL (1 / 2) ∈ C.feasible) {τ : ℝ} (hτ : τ ≤ 1) (h : C.Justified (inhL τ)) : τ ≤ 1 / 2 := by
  have h0 : MarketFailures.avg (fun _ : ι => (0 : ℝ)) = 0 := by simp [MarketFailures.avg]
  have hk0 : MarketFailures.avg k ≠ 0 := hkb.ne'
  have hm : tauMax (MarketFailures.avg (fun _ : ι => (0 : ℝ))) (MarketFailures.avg k) = 1 / 2 := by
    rw [h0, tauMax, zero_add]
    field_simp
  by_contra hlt
  push Not at hlt
  exact inheritance_above_bound_not_justified (A := fun _ => 0) (k := k) (inhL := inhL) (pos := pos)
    (base := base) (fun τ s b hb => by rw [hin τ s b hb, h0]) hout (fun _ => le_rfl) hk hkb hheir
    (by rw [hm]; exact hfeas) (by rw [hm]; exact hlt) hτ h

end Inheritance

section Competition

variable {J : Type*} [Fintype J]

noncomputable def tbar (t : J → ℝ) : ℝ := (∑ j, t j) / Fintype.card J

noncomputable def kcap (κ β : ℝ) (t : J → ℝ) (i : J) : ℝ := κ + β * (tbar t - t i)

noncomputable def rho (a κ β : ℝ) (t : J → ℝ) : ℝ := a - tbar t - κ / β

noncomputable def Wj (a κ β ν : ℝ) (t : J → ℝ) (i : J) : ℝ :=
  kcap κ β t i ^ 2 / (2 * β) + rho a κ β t * κ + ν * (t i * kcap κ β t i)

theorem capital_market [Nonempty J] {a κ β : ℝ} (hβ : 0 < β) (t : J → ℝ) (i : J) :
    a - kcap κ β t i / β - t i = rho a κ β t ∧ ∑ j, kcap κ β t j = Fintype.card J * κ := by
  have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · unfold kcap rho; field_simp; ring
  · unfold kcap tbar
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring

theorem immobile_income {a β k : ℝ} (hβ : 0 < β) : a * k - k ^ 2 / (2 * β) - (a - k / β) * k = k ^ 2 / (2 * β) := by
  field_simp; ring

theorem sum_update_const [DecidableEq J] (c x : ℝ) (i : J) :
    ∑ j, Function.update (fun _ : J => c) i x j = x + ((Fintype.card J : ℝ) - 1) * c := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i⟩)]
  simp

theorem tbar_const [Nonempty J] (c : ℝ) : tbar (fun _ : J => c) = c := by
  unfold tbar; simp

theorem kcap_const [Nonempty J] (κ β c : ℝ) (i : J) : kcap κ β (fun _ : J => c) i = κ := by
  unfold kcap; rw [tbar_const]; ring

theorem Wj_const [Nonempty J] (a κ β ν c : ℝ) (i : J) :
    Wj a κ β ν (fun _ : J => c) i = κ ^ 2 / (2 * β) + (a - c - κ / β) * κ + ν * (c * κ) := by
  unfold Wj rho; rw [kcap_const, tbar_const]

noncomputable def mfrac (J : Type*) [Fintype J] : ℝ := ((Fintype.card J : ℝ) - 1) / Fintype.card J

theorem deviation [DecidableEq J] {a κ β ν : ℝ} (hβ : 0 < β) (c d : ℝ) (i : J) :
    Wj a κ β ν (Function.update (fun _ => c) i (c + d)) i - Wj a κ β ν (fun _ => c) i =
      d * (κ * (ν - 1) - ν * β * mfrac J * c) - β * mfrac J * (ν - mfrac J / 2) * d ^ 2 := by
  have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨i⟩).ne'
  have : Nonempty J := ⟨i⟩
  rw [Wj_const]
  unfold Wj kcap rho tbar mfrac
  rw [sum_update_const]
  simp only [Function.update_self]
  field_simp
  ring

theorem fiscal_spillover [DecidableEq J] {a κ β ν : ℝ} (hβ : 0 < β) (c d : ℝ) {i j : J} (hij : j ≠ i) :
    Wj a κ β ν (Function.update (fun _ => c) i (c + d)) j - Wj a κ β ν (fun _ => c) j =
      ν * β * c * d / Fintype.card J + β * d ^ 2 / (2 * (Fintype.card J : ℝ) ^ 2) := by
  have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨i⟩).ne'
  have : Nonempty J := ⟨i⟩
  rw [Wj_const]
  unfold Wj kcap rho tbar
  rw [sum_update_const]
  simp only [Function.update_of_ne hij]
  field_simp
  ring

noncomputable def tNash (J : Type*) [Fintype J] (κ β ν : ℝ) : ℝ := κ * (ν - 1) / (ν * β * mfrac J)

theorem mfrac_pos (hn : 2 ≤ Fintype.card J) : 0 < mfrac J ∧ mfrac J < 1 := by
  have h2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hn
  unfold mfrac
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

theorem symmetric_nash [DecidableEq J] {a κ β ν : ℝ} (hβ : 0 < β) (hν : 1 < ν) (hn : 2 ≤ Fintype.card J) :
    (∀ i x, Wj a κ β ν (Function.update (fun _ : J => tNash J κ β ν) i x) i ≤
      Wj a κ β ν (fun _ : J => tNash J κ β ν) i) ∧
    ∀ c, (∀ i x, Wj a κ β ν (Function.update (fun _ : J => c) i x) i ≤ Wj a κ β ν (fun _ : J => c) i) →
      c = tNash J κ β ν := by
  obtain ⟨hm0, hm1⟩ := mfrac_pos hn
  have hQ : 0 < β * mfrac J * (ν - mfrac J / 2) := mul_pos (mul_pos hβ hm0) (by linarith)
  have hL : κ * (ν - 1) - ν * β * mfrac J * tNash J κ β ν = 0 := by
    unfold tNash; field_simp; ring
  refine ⟨fun i x => ?_, fun c hc => ?_⟩
  · have e := deviation (a := a) (κ := κ) (ν := ν) hβ (tNash J κ β ν) (x - tNash J κ β ν) i
    rw [add_sub_cancel] at e
    rw [hL] at e
    nlinarith [mul_nonneg hQ.le (sq_nonneg (x - tNash J κ β ν))]
  · obtain ⟨i⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
    by_contra hne
    set L := κ * (ν - 1) - ν * β * mfrac J * c with hLdef
    have hL0 : L ≠ 0 := by
      intro h0
      apply hne
      unfold tNash
      rw [eq_div_iff (by positivity)]
      linarith
    have e := deviation (a := a) (κ := κ) (ν := ν) hβ c (L / (2 * (β * mfrac J * (ν - mfrac J / 2)))) i
    have hdev := hc i (c + L / (2 * (β * mfrac J * (ν - mfrac J / 2))))
    rw [← hLdef] at e
    have hval : L * (L / (2 * (β * mfrac J * (ν - mfrac J / 2)))) -
        β * mfrac J * (ν - mfrac J / 2) * (L / (2 * (β * mfrac J * (ν - mfrac J / 2)))) ^ 2 =
        L ^ 2 / (4 * (β * mfrac J * (ν - mfrac J / 2))) := by
      field_simp; ring
    have hpos : 0 < L ^ 2 / (4 * (β * mfrac J * (ν - mfrac J / 2))) := by
      have : 0 < L ^ 2 := by positivity
      positivity
    have : (L / (2 * (β * mfrac J * (ν - mfrac J / 2)))) * L = L * (L / (2 * (β * mfrac J * (ν - mfrac J / 2)))) :=
      mul_comm _ _
    nlinarith

theorem race_to_bottom {κ β ν ε : ℝ} (hκ : 0 ≤ κ) (hν : 1 < ν) (hn : 2 ≤ Fintype.card J) (hε : 0 < ε)
    (hβ : κ * (ν - 1) / (ν * mfrac J * ε) < β) : tNash J κ β ν < ε := by
  obtain ⟨hm0, -⟩ := mfrac_pos hn
  have hβ0 : 0 < β := lt_of_le_of_lt (div_nonneg (mul_nonneg hκ (by linarith)) (by positivity)) hβ
  unfold tNash
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at hβ
  nlinarith

theorem coordinated_beats_race [Nonempty J] {a κ β ν tC : ℝ} (hκ : 0 < κ) (hν : 1 < ν)
    (htC : tNash J κ β ν < tC) (i : J) :
    Wj a κ β ν (fun _ => tNash J κ β ν) i < Wj a κ β ν (fun _ => tC) i := by
  rw [Wj_const, Wj_const]
  nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < ν - 1) hκ) (sub_pos.2 htC)]

noncomputable def landW (ν L τ : ℝ) : ℝ := (1 - τ) * L + ν * τ * L

theorem land_local_beats_uniform {ν₁ ν₂ L₁ L₂ τ : ℝ} (h1 : 1 < ν₁) (h2 : ν₂ < 1) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    landW ν₁ L₁ τ ≤ landW ν₁ L₁ 1 ∧ landW ν₂ L₂ τ ≤ landW ν₂ L₂ 0 ∧
      (landW ν₁ L₁ τ < landW ν₁ L₁ 1 ∨ landW ν₂ L₂ τ < landW ν₂ L₂ 0) := by
  unfold landW
  refine ⟨by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ν₁ - 1) hL₁.le) (by linarith : (0 : ℝ) ≤ 1 - τ)],
    by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ν₂) hL₂.le) hτ0], ?_⟩
  rcases lt_or_eq_of_le hτ1 with h | h
  · left; nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < ν₁ - 1) hL₁) (by linarith : (0 : ℝ) < 1 - τ)]
  · right; subst h; nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - ν₂) hL₂]

variable {W : World} {C : Contract W}

theorem race_not_justified [Nonempty J] {home : W.Being → J} {a κ β ν tC : ℝ} {lrace lco : C.Law}
    (hrace : ∀ s b, C.welfare lrace s b = Wj a κ β ν (fun _ => tNash J κ β ν) (home b))
    (hco : ∀ s b, C.welfare lco s b = Wj a κ β ν (fun _ => tC) (home b)) (hfeas : lco ∈ C.feasible)
    (hκ : 0 < κ) (hν : 1 < ν) (htC : tNash J κ β ν < tC) (s₀ : C.State) (b₀ : W.Being) :
    ¬ C.Justified lrace := fun h =>
  h.efficient ⟨lco, hfeas, fun s b => by rw [hrace, hco]; exact (coordinated_beats_race hκ hν htC _).le,
    s₀, b₀, by rw [hrace, hco]; exact coordinated_beats_race hκ hν htC _⟩

theorem uniform_land_not_justified {home : W.Being → Bool} {ν₁ ν₂ L₁ L₂ τ : ℝ} {lloc luni : C.Law}
    (hloc : ∀ s b, C.welfare lloc s b = if home b then landW ν₁ L₁ 1 else landW ν₂ L₂ 0)
    (huni : ∀ s b, C.welfare luni s b = if home b then landW ν₁ L₁ τ else landW ν₂ L₂ τ)
    (hfeas : lloc ∈ C.feasible) (h1 : 1 < ν₁) (h2 : ν₂ < 1) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (s₀ : C.State) (b₁ b₂ : W.Being) (hb₁ : home b₁ = true) (hb₂ : home b₂ = false) :
    ¬ C.Justified luni := fun h => by
  obtain ⟨e1, e2, e3⟩ := land_local_beats_uniform (τ := τ) h1 h2 hL₁ hL₂ hτ0 hτ1
  refine h.efficient ⟨lloc, hfeas, fun s b => ?_, ?_⟩
  · rw [hloc, huni]; split_ifs <;> assumption
  · rcases e3 with e | e
    · exact ⟨s₀, b₁, by rw [hloc, huni, hb₁]; simpa using e⟩
    · exact ⟨s₀, b₂, by rw [hloc, huni, hb₂]; simpa using e⟩

end Competition

namespace Models

open MarketFailures.Models (badM)
open Worlds.Gen3 (world B3)

noncomputable abbrev econU (L : Type) (F : Set L) (w : L → Fin 2 → B3 → ℝ) : Contract world :=
  Assemble.assemble L F
    { State := Fin 2, states := Finset.univ, bad := badM
      some_bad := fun s => by
        fin_cases s
        · exact ⟨0, Or.inl ⟨rfl, by decide⟩⟩
        · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
      some_good := fun s => by
        fin_cases s
        · exact ⟨2, trivial, by unfold badM; decide⟩
        · exact ⟨0, trivial, by unfold badM; decide⟩
      bad_possible := fun b _ => by
        fin_cases b
        · exact ⟨⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩⟩
        · exact ⟨⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩⟩
        · exact ⟨⟨1, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩⟩
      standing_split := fun L => by simp, animal_lower := fun _ _ h _ => by apply le_of_lt; cases h }
    (.table w fun _ _ _ h => absurd trivial h)

theorem econU_value {L : Type} {F : Set L} {w : L → Fin 2 → B3 → ℝ} {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : L) :
    (econU L F w).value T φ l = ∑ s : Fin 2, ∑ b : B3, φ (w l s b) := by
  simp only [Contract.value, Worlds.Gen3.upto_univ hT]
  simp

theorem econU_not_badMinority {L : Type} {F : Set L} {w : L → Fin 2 → B3 → ℝ} : ¬ BadMinority (econU L F w) := by
  intro h
  have h2 := h.lt_half 2 trivial
  simp [Contract.pBad, badM] at h2

theorem econ_not_badMinority {L : Type} {F : Set L} {w : L → Fin 2 → B3 → ℝ}
    {hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200} {act : L → Fin 2 → B3 → ℝ} {pay : L → Fin 2 → B3 → ℝ → ℝ}
    {hpay : ∀ l s b, pay l s b (act l s b) = w l s b} {hbr : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)} :
    ¬ BadMinority (MarketFailures.Models.econ L F w hw act pay hpay hbr) := by
  intro h
  have h2 := h.lt_half 2 trivial
  simp [Contract.pBad, badM] at h2

noncomputable def vLq (y : ℝ) : ℝ := y ^ 2 / 2

noncomputable def vHq (y : ℝ) : ℝ := y ^ 2 / 4

theorem screening_q : Screening vLq vHq 1 2 where
  cross_mono := fun y y' hy hyy' => by
    unfold D vLq vHq; nlinarith [mul_le_mul hyy' hyy' hy (hy.trans hyy')]
  cross_nonneg := fun y _ => by unfold D vLq vHq; nlinarith [sq_nonneg y]
  top_nonneg := by norm_num
  top_unique := fun y _ hne => by
    unfold vHq
    have : 0 < (y - 2) ^ 2 := by have := sub_ne_zero.2 hne; positivity
    nlinarith
  low_nonneg := by norm_num
  low_le := by norm_num
  low_unique := fun y _ hne => by
    unfold vLq
    have : 0 < (y - 1) ^ 2 := by have := sub_ne_zero.2 hne; positivity
    nlinarith
  low_falls := fun y hy => by unfold vLq; nlinarith

noncomputable def wM (A : Alloc) (_ : Fin 2) (b : B3) : ℝ :=
  if b = 0 then UL vLq A else if b = 1 then UH vHq A else 0

def tyM (b : B3) : Bool := decide (b = 1)

noncomputable abbrev mirC : Contract world := econU Alloc {A | Admissible vLq vHq 1 1 0 A} wM

theorem wt_mir (i : Bool) : wt mirC {0, 1} tyM i = 1 := by
  cases i <;> simp [wt, tyM, Finset.filter_insert, Finset.filter_singleton]

theorem mir_twoTypes : TwoTypes mirC {0, 1} tyM vLq vHq 0 id where
  wL_pos := by rw [wt_mir]; norm_num
  wH_pos := by rw [wt_mir]; norm_num
  inside := fun A s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [wM, tyM]
  outside := fun A A' s b hb => by
    fin_cases b <;> simp_all [wM]
  rich := fun A hA => ⟨A, by rw [wt_mir, wt_mir] at hA; exact hA, rfl⟩

noncomputable def Astar : Alloc := ⟨8 / 9, 2 / 3, 16 / 9, 2⟩

theorem Astar_admissible : Admissible vLq vHq 1 1 0 Astar := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num [Astar, UL, UH, vLq, vHq, Budget]

theorem maximin_bound {A : Alloc} (hA : Admissible vLq vHq 1 1 0 A) :
    UL vLq A ≤ 2 / 3 ∧ (UL vLq A = 2 / 3 → A = Astar) := by
  obtain ⟨⟨h1, -⟩, hb, -, -⟩ := hA
  obtain ⟨cL, yL, cH, yH⟩ := A
  simp only [UL, UH, vLq, vHq, Budget] at h1 hb ⊢
  have key : 2 * (cL - yL ^ 2 / 2) ≤ 4 / 3 - 3 / 4 * (yL - 2 / 3) ^ 2 - (yH - 2) ^ 2 / 4 := by nlinarith
  refine ⟨by nlinarith [sq_nonneg (yL - 2 / 3), sq_nonneg (yH - 2)], fun heq => ?_⟩
  have hyL : (yL - 2 / 3) ^ 2 = 0 := by nlinarith [sq_nonneg (yL - 2 / 3), sq_nonneg (yH - 2)]
  have hyH : (yH - 2) ^ 2 = 0 := by nlinarith [sq_nonneg (yL - 2 / 3), sq_nonneg (yH - 2)]
  have e1 : yL = 2 / 3 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hyL; linarith
  have e2 : yH = 2 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hyH; linarith
  subst e1 e2
  have e3 : cL = 8 / 9 := by linarith
  have e4 : cH = 16 / 9 := by nlinarith
  subst e3 e4
  rfl

theorem mir_value {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (A : Alloc) :
    mirC.value T φ A = 2 * (φ (UL vLq A) + φ (UH vHq A) + φ 0) := by
  rw [econU_value hT]
  simp [Fin.sum_univ_three, wM]
  ring

theorem Astar_justified : mirC.Justified Astar := by
  refine ⟨Astar_admissible, fun A' hA' hsup => ?_⟩
  obtain ⟨hpref, φ, hφ, hlt⟩ := hsup
  obtain ⟨T, hT, hT1⟩ := ((hpref.apply (fun z => min z (2 / 3)) (chooser_min _)).and
    (Filter.eventually_ge_atTop 1)).exists
  rw [mir_value hT1, mir_value hT1] at hT
  have hUL : UL vLq Astar = 2 / 3 := by norm_num [UL, Astar, vLq]
  have hUH : UH vHq Astar = 7 / 9 := by norm_num [UH, Astar, vHq]
  rw [hUL, hUH] at hT
  have hb := (maximin_bound hA').1
  have hge : 2 / 3 ≤ UL vLq A' := by
    by_contra hc; push Not at hc
    have := min_le_right (UH vHq A') (2 / 3)
    rw [min_eq_left hc.le] at hT
    norm_num at hT
    linarith
  have hA'eq : A' = Astar := (maximin_bound hA').2 (le_antisymm hb hge)
  subst hA'eq
  obtain ⟨T', hT'⟩ := hlt.exists
  exact lt_irrefl _ hT'

theorem Astar_shape :
    Astar.yH = 2 ∧ Astar.yL < 1 ∧ Astar.cL - Astar.yL = 2 / 9 ∧ Astar.cH - Astar.yH = -(2 / 9) ∧
      UH vHq Astar - UL vLq Astar = D vLq vHq Astar.yL ∧ 1 - Astar.yH / 2 = 0 ∧ 1 - Astar.yL = 1 / 3 := by
  norm_num [Astar, UL, UH, D, vLq, vHq]

theorem mir_lf_not_justified : ¬ mirC.Justified (lf 1 1 0 1 2) := fun h => by
  have := Justified.not_laissezFaire mir_twoTypes screening_q (by norm_num) h
  rw [wt_mir, wt_mir] at this
  exact this rfl

theorem mir_band {A : Alloc} (h : mirC.Justified A) : 2 / 3 ≤ A.yL ∧ A.yL ≤ 1 ∧ A.yH = 2 := by
  have hA : Admissible vLq vHq (wt mirC {0, 1} tyM false) (wt mirC {0, 1} tyM true) 0 A := by
    rw [wt_mir, wt_mir]; exact h.1
  obtain ⟨hle, hband⟩ := Justified.bottom_band (alloc := id) mir_twoTypes screening_q h hA
  obtain ⟨htop, -⟩ := Justified.mirrlees (alloc := id) mir_twoTypes screening_q h hA
  refine ⟨?_, hle, htop⟩
  by_contra hlt; push Not at hlt
  have hy0 : 0 ≤ A.yL := h.1.2.2.1
  have := hband (2 / 3) (by norm_num) (by norm_num) (by
    simp only [id, D, vLq, vHq]; nlinarith)
  rw [wt_mir, wt_mir] at this
  simp only [id, D, vLq, vHq] at this
  nlinarith [sq_nonneg (A.yL - 2 / 3)]

noncomputable def R0q : Alloc := ⟨9 / 8, 1, 15 / 8, 2⟩

theorem R0q_justified : mirC.Justified R0q := by
  refine ⟨by refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num [R0q, UL, UH, vLq, vHq, Budget], fun A' hA' hsup => ?_⟩
  obtain ⟨hpref, φ, hφ, hlt⟩ := hsup
  obtain ⟨T, ⟨hT1, hT2⟩, hT3⟩ := (((hpref.apply id chooser_id).and (hpref.apply (fun z => min z (5 / 8)) (chooser_min _))).and
    (Filter.eventually_ge_atTop 1)).exists
  rw [mir_value hT3, mir_value hT3] at hT1 hT2
  have hUL : UL vLq R0q = 5 / 8 := by norm_num [UL, R0q, vLq]
  have hUH : UH vHq R0q = 7 / 8 := by norm_num [UH, R0q, vHq]
  rw [hUL, hUH] at hT1 hT2
  obtain ⟨⟨h1, -⟩, hb, hy0, hy1⟩ := hA'
  obtain ⟨cL, yL, cH, yH⟩ := A'
  simp only [UL, UH, vLq, vHq, Budget, id] at hT1 hT2 h1 hb hy0 hy1 ⊢

  have htot : (cL - yL ^ 2 / 2) + (cH - yH ^ 2 / 4) = 3 / 2 := by
    nlinarith [sq_nonneg (yL - 1), sq_nonneg (yH - 2)]
  have hyL : (yL - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (yL - 1), sq_nonneg (yH - 2)]
  have hyH : (yH - 2) ^ 2 = 0 := by nlinarith [sq_nonneg (yL - 1), sq_nonneg (yH - 2)]
  have e1 : yL = 1 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hyL; linarith
  have e2 : yH = 2 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hyH; linarith
  subst e1 e2

  have hcap : cL - 1 / 2 ≤ 5 / 8 := by nlinarith
  have hge : 5 / 8 ≤ cL - 1 / 2 := by
    by_contra hc; push Not at hc
    have hm2 := min_le_right (cH - 2 ^ 2 / 4) (5 / 8)
    rw [min_eq_left (show cL - 1 ^ 2 / 2 ≤ 5 / 8 by nlinarith)] at hT2
    norm_num at hT2
    nlinarith
  have ecL : cL = 9 / 8 := by norm_num at hcap hge ⊢; linarith
  have ecH : cH = 15 / 8 := by norm_num at htot; linarith
  subst ecL ecH
  obtain ⟨T', hT'⟩ := hlt.exists
  exact lt_irrefl _ hT'

theorem mir_rich_needed :
    (econU Alloc {lf 1 1 0 1 2} wM).Justified (lf 1 1 0 1 2) ∧ (lf 1 1 0 1 2).cL = (lf 1 1 0 1 2).yL :=
  ⟨Contract.justified_of_feasible_eq_singleton rfl, by norm_num [lf]⟩

theorem wt_econU {L : Type} {F : Set L} {w : L → Fin 2 → B3 → ℝ} (i : Bool) : wt (econU L F w) {0, 1} tyM i = 1 := by
  cases i <;> simp [wt, tyM, Finset.filter_insert, Finset.filter_singleton]

noncomputable def wTax (l : Bool) (_ : Fin 2) (b : B3) : ℝ :=
  if l then (if b = 0 then 2 else if b = 1 then 0 else 1) else (if b = 0 then 1 / 2 else if b = 1 then 1 else 1)

noncomputable abbrev taxC : Contract world := econU Bool Set.univ wTax

theorem tu_needed : taxC.Justified false ∧ true ∈ taxC.feasible ∧
    ∀ s, total taxC Finset.univ false s < total taxC Finset.univ true s := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, Set.mem_univ _, fun s => ?_⟩
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt (chooser_min (1 / 2))
        (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econU_value hT, econU_value hT]
      simp [Fin.sum_univ_three, wTax]
      norm_num
  · simp [total, Fin.sum_univ_three, wTax]
    norm_num

noncomputable def zeroA : MarketFailures.Models.Split := ⟨(0, 0), by norm_num⟩

theorem tu_instance : ¬ (MarketFailures.Models.extC MarketFailures.Models.FA 0 (-2)).Justified zeroA := by
  have : Nonempty (MarketFailures.Models.extC MarketFailures.Models.FA 0 (-2)).State := ⟨(0 : Fin 2)⟩
  refine distorting_mix_not_justified (G := {0, 1}) (l' := MarketFailures.Models.eqA) (β := 0) (h := 0) (R := 0)
    (x := 1) (tp := 0) (τ := 0) (t := 1) MarketFailures.Models.modelA_TU one_pos (Or.inr one_ne_zero)
    (show (1 / 4 : ℝ) + 1 / 4 ≤ 1 / 2 by norm_num) (fun s b hb => ?_) (fun s => ?_)
  · fin_cases b <;> simp_all [MarketFailures.Models.wA]
  · rw [MarketFailures.Models.extC_total, MarketFailures.Models.extC_total]
    simp [zeroA, MarketFailures.Models.eqA, surplus]
    norm_num

noncomputable def hq (b : ℝ) : ℝ := 2 * b - b ^ 2 / 2

noncomputable def hq' (b : ℝ) : ℝ := 4 * b - b ^ 2 / 2

theorem hq_unique : ∀ b, b ≠ 1 → hq b - 1 * b < hq 1 - 1 * 1 := fun b hb => by
  unfold hq
  have : 0 < (b - 1) ^ 2 := by have := sub_ne_zero.2 hb; positivity
  nlinarith

noncomputable def wS (hH : ℝ → ℝ) (A : SAlloc) (_ : Fin 2) (b : B3) : ℝ :=
  if b = 0 then SUL vLq hq A else if b = 1 then SUH vHq hH A else 0

noncomputable abbrev asC : Contract world := econU SAlloc {A | SAdmissible vLq vHq hq hq 1 1 1 0 A} (wS hq)

theorem as_twoTypes : TwoTypesS asC {0, 1} tyM vLq vHq hq hq 1 0 id where
  wL_pos := by rw [wt_econU]; norm_num
  wH_pos := by rw [wt_econU]; norm_num
  inside := fun A s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [wS, tyM]
  outside := fun A A' s b hb => by
    fin_cases b <;> simp_all [wS]
  rich := fun A hA => ⟨A, by rw [wt_econU, wt_econU] at hA; exact hA, rfl⟩

theorem as_result {A : SAlloc} (h : asC.Justified A) (hA : SAdmissible vLq vHq hq hq 1 1 1 0 A) :
    A.bL = 1 ∧ A.bH = 1 :=
  Justified.saving_undistorted as_twoTypes zero_le_one hq_unique h (by rw [wt_econU, wt_econU]; exact hA)

noncomputable abbrev nsC : Contract world := econU SAlloc {A | SAdmissible vLq vHq hq hq' 1 1 1 (-20) A} (wS hq')

theorem ns_twoTypes : TwoTypesS nsC {0, 1} tyM vLq vHq hq hq' 1 (-20) id where
  wL_pos := by rw [wt_econU]; norm_num
  wH_pos := by rw [wt_econU]; norm_num
  inside := fun A s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [wS, tyM]
  outside := fun A A' s b hb => by
    fin_cases b <;> simp_all [wS]
  rich := fun A hA => ⟨A, by rw [wt_econU, wt_econU] at hA; exact hA, rfl⟩

noncomputable def Ans : SAlloc := ⟨2 / 3, 473 / 36, 0, 2, 235 / 36, 3⟩

theorem Ans_admissible : SAdmissible vLq vHq hq hq' 1 1 1 (-20) Ans := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Ans, SUL, SUH, vLq, vHq, hq, hq', SBudget]

theorem ns_bound {A : SAlloc} (hA : SAdmissible vLq vHq hq hq' 1 1 1 (-20) A) :
    SUL vLq hq A ≤ 155 / 12 ∧ (SUL vLq hq A = 155 / 12 → A = Ans) := by
  obtain ⟨⟨h1, -⟩, hb, -, -, hbL, -⟩ := hA
  obtain ⟨yL, aL, bL, yH, aH, bH⟩ := A
  simp only [SUL, SUH, vLq, vHq, hq, hq', SBudget] at h1 hb hbL ⊢
  have key : 2 * (aL + (2 * bL - bL ^ 2 / 2) - yL ^ 2 / 2) ≤
      155 / 6 - 3 / 4 * (yL - 2 / 3) ^ 2 - (bL + bL ^ 2 / 2) - (bH - 3) ^ 2 / 2 - (yH - 2) ^ 2 / 4 := by
    nlinarith
  refine ⟨by nlinarith [sq_nonneg (yL - 2 / 3), sq_nonneg (bH - 3), sq_nonneg (yH - 2), mul_nonneg hbL hbL],
    fun heq => ?_⟩
  have hyL : (yL - 2 / 3) ^ 2 = 0 := by
    nlinarith [sq_nonneg (yL - 2 / 3), sq_nonneg (bH - 3), sq_nonneg (yH - 2), mul_nonneg hbL hbL]
  have hbH : (bH - 3) ^ 2 = 0 := by
    nlinarith [sq_nonneg (yL - 2 / 3), sq_nonneg (bH - 3), sq_nonneg (yH - 2), mul_nonneg hbL hbL]
  have hyH : (yH - 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (yL - 2 / 3), sq_nonneg (bH - 3), sq_nonneg (yH - 2), mul_nonneg hbL hbL]
  have hbL0 : bL = 0 := by
    nlinarith [sq_nonneg (yL - 2 / 3), sq_nonneg (bH - 3), sq_nonneg (yH - 2), mul_nonneg hbL hbL]
  have e1 : yL = 2 / 3 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hyL; linarith
  have e2 : bH = 3 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hbH; linarith
  have e3 : yH = 2 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hyH; linarith
  subst e1 e2 e3 hbL0
  have e4 : aL = 473 / 36 := by linarith
  have e5 : aH = 235 / 36 := by nlinarith
  subst e4 e5
  rfl

theorem ns_value {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (A : SAlloc) :
    nsC.value T φ A = 2 * (φ (SUL vLq hq A) + φ (SUH vHq hq' A) + φ 0) := by
  rw [econU_value hT]
  simp [Fin.sum_univ_three, wS]
  ring

theorem Ans_justified : nsC.Justified Ans := by
  refine ⟨Ans_admissible, fun A' hA' hsup => ?_⟩
  obtain ⟨hpref, φ, hφ, hlt⟩ := hsup
  obtain ⟨T, hT, hT1⟩ := ((hpref.apply (fun z => min z (155 / 12)) (chooser_min _)).and
    (Filter.eventually_ge_atTop 1)).exists
  rw [ns_value hT1, ns_value hT1] at hT
  have hUL : SUL vLq hq Ans = 155 / 12 := by norm_num [SUL, Ans, vLq, hq]
  have hUH : SUH vHq hq' Ans = 469 / 36 := by norm_num [SUH, Ans, vHq, hq']
  rw [hUL, hUH] at hT
  have hb := (ns_bound hA').1
  have hge : 155 / 12 ≤ SUL vLq hq A' := by
    by_contra hc; push Not at hc
    have := min_le_right (SUH vHq hq' A') (155 / 12)
    rw [min_eq_left hc.le] at hT
    norm_num at hT
    linarith
  have hA'eq : A' = Ans := (ns_bound hA').2 (le_antisymm hb hge)
  subst hA'eq
  obtain ⟨T', hT'⟩ := hlt.exists
  exact lt_irrefl _ hT'

theorem separability_needed :
    nsC.Justified Ans ∧ Ans.bL ≠ 1 ∧ (∀ b, b ≠ 1 → hq b - 1 * b < hq 1 - 1 * 1) ∧ hq 1 ≠ hq' 1 :=
  ⟨Ans_justified, by norm_num [Ans], hq_unique, by norm_num [hq, hq']⟩

noncomputable def wHe (p : ℝ × ℝ) (_ : Fin 2) (b : B3) : ℝ :=
  if b = 0 then heir (wmean 1 1 1 4) (wmean 1 1 0 2) 1 0 p.1 p.2
  else if b = 1 then heir (wmean 1 1 1 4) (wmean 1 1 0 2) 4 2 p.1 p.2 else 0

noncomputable abbrev heC : Contract world :=
  econU (ℝ × ℝ) {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} wHe

theorem he_heirs : Heirs heC {0, 1} tyM 1 4 0 2 (fun t τ => (t, τ)) where
  wL_pos := by rw [wt_econU]; norm_num
  wH_pos := by rw [wt_econU]; norm_num
  inside := fun t τ s b hb => by
    rw [wt_econU, wt_econU]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [wHe, tyM]
  outside := fun t τ t' τ' s b hb => by
    fin_cases b <;> simp_all [wHe]
  feasible := fun t τ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩
  x_nonneg := by norm_num
  x_le := by norm_num
  A_le := by norm_num

theorem he_value {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (p : ℝ × ℝ) :
    heC.value T φ p = 2 * (φ (wHe p 0 0) + φ (wHe p 0 1) + φ 0) := by
  rw [econU_value hT]
  simp [Fin.sum_univ_three, wHe]
  ring

theorem he_bound {p : ℝ × ℝ} (h : 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) :
    wHe p 0 0 ≤ 57 / 32 ∧ (wHe p 0 0 = 57 / 32 → p = (3 / 8, 1)) := by
  obtain ⟨t, τ⟩ := p
  obtain ⟨-, -, -, h4⟩ := h
  have e : wHe (t, τ) 0 0 = 25 / 32 - 2 * (t - 3 / 8) ^ 2 + τ := by
    simp [wHe, heir, wmean]; ring
  rw [e]
  refine ⟨by nlinarith [sq_nonneg (t - 3 / 8)], fun heq => ?_⟩
  have hτ : τ = 1 := by nlinarith [sq_nonneg (t - 3 / 8)]
  have ht : (t - 3 / 8) ^ 2 = 0 := by nlinarith [sq_nonneg (t - 3 / 8)]
  have ht' : t = 3 / 8 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ht; linarith
  rw [hτ, ht']

theorem he_justified : heC.Justified (3 / 8, 1) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, fun p' hp' hsup => ?_⟩
  obtain ⟨hpref, φ, hφ, hlt⟩ := hsup
  obtain ⟨T, hT, hT1⟩ := ((hpref.apply (fun z => min z (57 / 32)) (chooser_min _)).and
    (Filter.eventually_ge_atTop 1)).exists
  rw [he_value hT1, he_value hT1] at hT
  have hL : wHe (3 / 8, 1) 0 0 = 57 / 32 := by norm_num [wHe, heir, wmean]
  have hH : wHe (3 / 8, 1) 0 1 = 303 / 128 := by norm_num [wHe, heir, wmean]
  rw [hL, hH] at hT
  have hb := (he_bound hp').1
  have hge : 57 / 32 ≤ wHe p' 0 0 := by
    by_contra hc; push Not at hc
    have := min_le_right (wHe p' 0 1) (57 / 32)
    rw [min_eq_left hc.le] at hT
    norm_num at hT
    linarith
  have hp'eq : p' = (3 / 8, 1) := (he_bound hp').2 (le_antisymm hb hge)
  subst hp'eq
  obtain ⟨T', hT'⟩ := hlt.exists
  exact lt_irrefl _ hT'

theorem he_tstar : MarketFailures.tstar (wmean 1 1 1 4) 1 = 3 / 8 := by
  norm_num [MarketFailures.tstar, wmean]

def homeM : B3 → Fin 2 := ![0, 1, 0]

noncomputable def wRace (l : Bool) (_ : Fin 2) (b : B3) : ℝ :=
  if l then Wj 10 1 1 2 (fun _ : Fin 2 => 9) (homeM b) else Wj 10 1 1 2 (fun _ : Fin 2 => tNash (Fin 2) 1 1 2) (homeM b)

noncomputable abbrev raceC : Contract world := econU Bool Set.univ wRace

theorem tNash_model : tNash (Fin 2) 1 1 2 = 1 := by norm_num [tNash, mfrac]

theorem race_model :
    (∀ i x, Wj 10 1 1 2 (Function.update (fun _ : Fin 2 => tNash (Fin 2) 1 1 2) i x) i ≤
      Wj 10 1 1 2 (fun _ : Fin 2 => tNash (Fin 2) 1 1 2) i) ∧ ¬ raceC.Justified false :=
  ⟨(symmetric_nash (by norm_num) (by norm_num) (by simp)).1,
    race_not_justified (home := homeM) (tC := 9) (lco := true) (fun s b => rfl) (fun s b => rfl)
      (Set.mem_univ _) one_pos (by norm_num) (by rw [tNash_model]; norm_num) (0 : Fin 2) (0 : B3)⟩

noncomputable def wLand (l : Bool) (_ : Fin 2) (b : B3) : ℝ :=
  if l then (if decide (b = 1) then landW 2 1 1 else landW (1 / 2) 1 0)
  else (if decide (b = 1) then landW 2 1 (1 / 2) else landW (1 / 2) 1 (1 / 2))

theorem land_model : ¬ (econU Bool Set.univ wLand).Justified false :=
  uniform_land_not_justified (home := fun b => decide (b = 1)) (fun s b => rfl) (fun s b => rfl)
    (Set.mem_univ true) (by norm_num) (by norm_num) one_pos one_pos (by norm_num) (by norm_num) (0 : Fin 2)
    (1 : B3) (0 : B3) (by decide) (by decide)

end Models

end Lex.Tax
