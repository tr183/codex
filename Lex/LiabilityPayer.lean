import Lex.Step1Veiled
import Lex.StopLoss
import Lex.CareErrors

open Finset Filter

namespace Lex.LiabilityPayer

open Contract

section Severity

theorem mild_prefers {φ : ℝ → ℝ} (hφ : Chooser φ) {c x y q q' : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : 0 < x)
    (hq : 0 ≤ q) (hm : q * y ≤ q' * x) :
    (1 - q') * φ c + q' * φ (c - x) ≤ (1 - q) * φ c + q * φ (c - y) := by
  have h := Step1Veiled.two_point_le hφ (c := c) (α := q') hy hyx hx hq hm
  linarith

theorem mild_strict {c x y q q' : ℝ} (hy : 0 ≤ y) (hyx : y < x) (hq' : 0 < q') :
    (1 - q') * min c (c - y) + q' * min (c - x) (c - y) <
      (1 - q) * min c (c - y) + q * min (c - y) (c - y) := by
  rw [min_self, min_eq_left (by linarith : c - x ≤ c - y), min_eq_right (by linarith : c - y ≤ c)]
  nlinarith

theorem equal_deterrence_mass {h : ℝ → ℝ} {x y q q' : ℝ} (hq : 0 ≤ q) (hx : 0 < h x)
    (hstar : h x * y ≤ h y * x) (heq : q * h y = q' * h x) : q * y ≤ q' * x := by
  have h1 : q * (h x * y) ≤ q * (h y * x) := mul_le_mul_of_nonneg_left hstar hq
  have h2 : (q * y) * h x ≤ (q' * x) * h x := by
    calc (q * y) * h x = q * (h x * y) := by ring
      _ ≤ q * (h y * x) := h1
      _ = (q * h y) * x := by ring
      _ = (q' * x) * h x := by rw [heq]; ring
  exact le_of_mul_le_mul_right h2 hx

theorem star_of_concave {h : ℝ → ℝ} (hc : ConcaveOn ℝ Set.univ h) (h0 : h 0 = 0) {x y : ℝ} (hy : 0 ≤ y)
    (hyx : y ≤ x) (hx : 0 < x) : h x * y ≤ h y * x := by
  have hc' := hc.2 (Set.mem_univ 0) (Set.mem_univ x) (sub_nonneg.2 ((div_le_one hx).2 hyx)) (div_nonneg hy hx.le)
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, h0] at hc'
  have e : y / x * x = y := div_mul_cancel₀ y hx.ne'
  rw [e] at hc'
  have := mul_le_mul_of_nonneg_left hc' hx.le
  have e2 : x * (y / x * h x) = h x * y := by field_simp
  linarith

theorem mild_prefers_of_deterrence {φ : ℝ → ℝ} (hφ : Chooser φ) {h : ℝ → ℝ} {c x y q q' : ℝ} (hy : 0 ≤ y)
    (hyx : y ≤ x) (hx : 0 < x) (hq : 0 ≤ q) (hhx : 0 < h x) (hstar : h x * y ≤ h y * x)
    (heq : q * h y = q' * h x) :
    (1 - q') * φ c + q' * φ (c - x) ≤ (1 - q) * φ c + q * φ (c - y) :=
  mild_prefers hφ hy hyx hx hq (equal_deterrence_mass hq hhx hstar heq)

theorem fine_loss_convex {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) (w : ℝ) :
    ConvexOn ℝ Set.univ (fun F => u w - u (w - F)) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  have h := hu.2 (Set.mem_univ (w - a)) (Set.mem_univ (w - b)) hs ht hst
  simp only [smul_eq_mul] at h ⊢
  have e : s * (w - a) + t * (w - b) = w - (s * a + t * b) := by
    have : s * (w - a) + t * (w - b) = (s + t) * w - (s * a + t * b) := by ring
    rw [this, hst, one_mul]
  rw [e] at h
  have e2 : s * (u w - u (w - a)) + t * (u w - u (w - b)) = (s + t) * u w - (s * u (w - a) + t * u (w - b)) := by
    ring
  rw [e2, hst, one_mul]
  linarith

end Severity

namespace PS2

open Suffering

noncomputable abbrev spec : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods l _ x := if l = false ∧ x = 1 then 9 else 10
  suffering l s x := if x = 0 then (if l = true then (if s = 0 then 6 else 0) else 3) else 0
  animalChance := 1 / 2
  cap := 20
  goods_nonneg l s x := by split_ifs <;> norm_num
  suffering_nonneg l s x := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l s := by
    simp only [Fin.sum_univ_two]
    split_ifs <;> norm_num

theorem val_eq (φ : ℝ → ℝ) (l : Bool) :
    Suffering.val spec φ l = if l = true then φ 4 + φ 10 + 2 * φ 10 else 2 * φ 7 + 2 * φ 9 := by
  cases l <;> simp [Suffering.val, Fin.sum_univ_two] <;> norm_num <;> ring

theorem sval_eq (φ : ℝ → ℝ) (l : Bool) :
    Step1Veiled.sval spec φ l = if l = true then φ (-6) + φ 0 + 2 * φ 0 else 2 * φ (-3) + 2 * φ 0 := by
  cases l <;> simp [Step1Veiled.sval, Fin.sum_univ_two] <;> norm_num <;> ring

theorem justified_both : ∀ l, (contract spec).Justified l := by
  intro l
  refine ⟨Set.mem_univ _, fun l' _ hs => ?_⟩
  cases l <;> cases l'
  · exact (contract spec).superior_irrefl _ hs
  · exact Suffering.not_superior_of_val spec (φ := fun z => min z 7) (chooser_min 7)
      (by rw [val_eq, val_eq]; norm_num) hs
  · exact Suffering.not_superior_of_val spec (φ := id) chooser_id (by rw [val_eq, val_eq]; norm_num) hs
  · exact (contract spec).superior_irrefl _ hs

theorem vSuperior_mild : Step1Veiled.VSuperior (contract spec) false true := by
  rw [Step1Veiled.vSuperior_iff_sval]
  refine ⟨fun φ hφ => ?_, fun z => min z (-3), chooser_min _, ?_⟩
  · rw [sval_eq, sval_eq]
    have h := mild_prefers hφ (c := 0) (x := 6) (y := 3) (q := 1) (q' := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [ite_true, Bool.false_eq_true, ite_false]
    norm_num at h ⊢
    linarith
  · rw [sval_eq, sval_eq]
    norm_num

theorem cascade (I : Institutions (contract spec)) (t : ℝ) :
    Step1Veiled.stepVeiled (contract spec) {l | (contract spec).Justified l} = {false} ∧
      Step1Veiled.CascadeV (contract spec) I t = {false} := by
  have hP : Step1Veiled.VeiledProtects (contract spec) false :=
    General.Cascade.not_rel_of_pair Step1Veiled.vSuperior_irrefl Step1Veiled.vSuperior_asymm
      (fun k _ => General.Cascade.bool_cover false k) vSuperior_mild
  have hnP : ¬ Step1Veiled.VeiledProtects (contract spec) true := fun h => h false (Set.mem_univ _) vSuperior_mild
  have hS : Step1Veiled.stepVeiled (contract spec) {l | (contract spec).Justified l} = {false} :=
    General.Cascade.filterOr_eq_of_cover (P := Step1Veiled.VeiledProtects _) (justified_both false)
      (fun k _ => General.Cascade.bool_cover false k) hP hnP
  refine ⟨hS, ?_⟩
  unfold Step1Veiled.CascadeV
  rw [hS, Step1Veiled.stepsAfter_singleton]

end PS2

section Dropped

variable {W : World} {C : Contract W}

theorem dropped_of_more_suffering {S : Set C.Law} {l l' : C.Law} (hl' : l' ∈ C.feasible) (hS : l' ∈ S)
    (hP : Step1Veiled.VeiledProtects C l') {A : Finset W.Being}
    (hA : ∀ s b, b ∉ A → C.suffering l s b = C.suffering l' s b)
    (hle : ∀ s b, C.suffering l' s b ≤ C.suffering l s b) {s₀ : C.State} {x : W.Being}
    (hx : C.suffering l' s₀ x < C.suffering l s₀ x) : l ∉ Step1Veiled.stepVeiled C S := by
  intro hl
  exact Step1Veiled.bystander_fails hl' hA hle hx (filterOr_of_exists ⟨l', hS, hP⟩ hl)

end Dropped

section Cutoffs

variable {W : World} {C : Contract W}

theorem prefers_iff_cutoffs {l l' : C.Law} {A : Finset W.Being}
    (hA : ∀ s b, b ∉ A → C.welfare l s b = C.welfare l' s b) :
    C.Prefers l l' ↔
      ∀ t ∈ (C.states ×ˢ A).image (fun p => C.welfare l p.1 p.2) ∪
          (C.states ×ˢ A).image (fun p => C.welfare l' p.1 p.2),
        ∑ p ∈ C.states ×ˢ A, C.prob p.1 * C.chance p.2 * min (C.welfare l' p.1 p.2) t ≤
          ∑ p ∈ C.states ×ˢ A, C.prob p.1 * C.chance p.2 * min (C.welfare l p.1 p.2) t := by
  have hP : C.Prefers l l' ↔ PrefersP C (C.welfare l) (C.welfare l') := Iff.rfl
  rw [hP, Step1Veiled.prefersP_iff_aval hA, ← Chooser.chooser_le_iff_stopLoss_of_breakpoints]
  have e : ∀ (φ : ℝ → ℝ) (k : C.Law), Step1Veiled.aval C A φ (C.welfare k) =
      ∑ p ∈ C.states ×ˢ A, C.prob p.1 * C.chance p.2 * φ (C.welfare k p.1 p.2) := fun φ k => by
    unfold Step1Veiled.aval
    rw [Finset.sum_product]
  simp only [e]

end Cutoffs

section Activity

noncomputable def social (a b hI hV s t : ℝ) : ℝ := a * s - s ^ 2 / 2 + b * t - t ^ 2 / 2 - hI * s - hV * t

theorem sl_activity (a b hI hV : ℝ) :
    social a b hI hV (a - hI) b = (a - hI) ^ 2 / 2 + (b - hV) ^ 2 / 2 - hV ^ 2 / 2 := by
  unfold social; ring

theorem neg_activity (a b hI hV : ℝ) :
    social a b hI hV a (b - hV) = (a - hI) ^ 2 / 2 + (b - hV) ^ 2 / 2 - hI ^ 2 / 2 := by
  unfold social; ring

theorem social_le_best (a b hI hV s t : ℝ) :
    social a b hI hV s t ≤ (a - hI) ^ 2 / 2 + (b - hV) ^ 2 / 2 := by
  unfold social; nlinarith [sq_nonneg (s - (a - hI)), sq_nonneg (t - (b - hV))]

theorem sl_ge_iff (a b hI hV : ℝ) :
    social a b hI hV a (b - hV) ≤ social a b hI hV (a - hI) b ↔ hV ^ 2 ≤ hI ^ 2 := by
  rw [sl_activity, neg_activity]
  constructor <;> intro h <;> linarith

theorem pooled_prefers {ι : Type*} {t : Finset ι} {w x : ι → ℝ} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (h1 : ∑ i ∈ t, w i = 1) {base k W₁ W₂ : ℝ} (hk : 0 ≤ k)
    (hmean : ∑ i ∈ t, w i * x i ≤ base + k * W₁) (hW : W₁ ≤ W₂) :
    ∑ i ∈ t, w i * φ (x i) ≤ φ (base + k * W₂) := by
  have hj := hφ.2.le_map_sum hw h1 (fun i _ => Set.mem_univ (x i))
  simp only [smul_eq_mul] at hj
  exact hj.trans (hφ.1 (hmean.trans (by nlinarith)))

end Activity

section Share

theorem share_aligns_iff {β θ E : ℝ} (hβ : 0 < β) (hE : 0 < E) :
    (∀ V : ℝ, θ * E ≤ β * V ↔ E ≤ V) ↔ θ = β := by
  constructor
  · intro h
    have h1 := (h E).2 le_rfl
    have h2 := (h (θ * E / β)).1 (by rw [mul_div_cancel₀ _ hβ.ne'])
    have h1' : θ ≤ β := le_of_mul_le_mul_right h1 hE
    have h2' : β * E ≤ θ * E := by
      have := mul_le_mul_of_nonneg_left h2 hβ.le
      rwa [mul_div_cancel₀ _ hβ.ne'] at this
    exact le_antisymm h1' (le_of_mul_le_mul_right h2' hE)
  · rintro rfl V
    constructor
    · intro h; exact le_of_mul_le_mul_left h hβ
    · intro h; exact mul_le_mul_of_nonneg_left h hβ.le

theorem full_chills {β E : ℝ} (hβ : β < 1) (hE : 0 < E) : ¬ (1 * E ≤ β * E) := by
  intro h; nlinarith

theorem zero_overacts {β E : ℝ} (hβ : 0 ≤ β) (hE : 0 < E) : 0 * E ≤ β * (E / 2) ∧ E / 2 < E :=
  ⟨by nlinarith, by linarith⟩

theorem intent_no_chill {g E V : ℝ} (hV : V ≤ 0) (hE : 0 < E) (hg : g ≤ E) : g - E ≤ 0 ∧ ¬ E ≤ V :=
  ⟨by linarith, by linarith⟩

end Share

section Answerer

theorem recourse_same_burden (h mD : ℝ) : min (min h mD) mD = min h mD := by
  simp

theorem recourse_victim_ge (h mD : ℝ) : min h mD ≤ h := min_le_left _ _

theorem keeper_cost_eq_social {K : Type*} (c p : K → ℝ) (v L : ℝ) (k : K) :
    c k + p k * (v + L) = c k + p k * v + p k * L := by ring

theorem defender_pays_underdeters :
    (0 : ℝ) + 0 * (4 + 1) + 1 < 0 + 1 / 2 * (4 + 1) ∧ (0 : ℝ) + 1 / 2 * 1 < 1 + 0 * 1 := by
  norm_num

theorem missing_cover_no_gain {Ω : Type*} [Fintype Ω] (w κ : Ω → ℝ) {π : ℝ} (hπ : π = ∑ s, w s * κ s) :
    ∑ s, w s * κ s - π = 0 := by rw [hπ, sub_self]

end Answerer

section Payer

theorem victim_mean_ge {φ : ℝ → ℝ} (hφ : Chooser φ) {x k r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - r) * φ x + r * φ (x - k) ≤ φ (x - r * k) := by
  have := Chooser.jensen2 hφ (a := x - k) (b := x) hr0 hr1
  rw [show r * (x - k) + (1 - r) * x = x - r * k by ring] at this
  linarith

theorem fund_pd {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {xp xr pp pr d : ℝ} (hd : 0 ≤ d)
    (hord : xp - pp + d ≤ xr - pr - d) :
    φ (xp - pp) + φ (xr - pr) ≤ φ (xp - (pp - d)) + φ (xr - (pr + d)) := by
  have h := CareErrors.pd_le hφ hd (a := xp - pp) (b := xr - pr) (by linarith)
  have e1 : xp - pp + d = xp - (pp - d) := by ring
  have e2 : xr - pr - d = xr - (pr + d) := by ring
  rwa [e1, e2] at h

theorem levy_prefers {ι : Type*} {t : Finset ι} {w fee : ι → ℝ} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (h1 : ∑ i ∈ t, w i = 1) {x τ : ℝ} (hτ : τ ≤ ∑ i ∈ t, w i * fee i) :
    ∑ i ∈ t, w i * φ (x - fee i) ≤ φ (x - τ) := by
  have hj := hφ.2.le_map_sum hw h1 (fun i _ => Set.mem_univ (x - fee i))
  simp only [smul_eq_mul] at hj
  refine hj.trans (hφ.1 ?_)
  have : ∑ i ∈ t, w i * (x - fee i) = x - ∑ i ∈ t, w i * fee i := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
  linarith

theorem flat_levy_spread {φ : ℝ → ℝ} (hφ : Chooser φ) :
    φ 9 + φ 3 ≤ φ 8 + φ 4 ∧ min (9 : ℝ) 4 + min (3 : ℝ) 4 < min (8 : ℝ) 4 + min (4 : ℝ) 4 := by
  refine ⟨?_, by norm_num⟩
  have h := CareErrors.pd_le hφ.2 (a := 3) (b := 9) (t := 1) (by norm_num) (by norm_num)
  norm_num at h
  linarith

end Payer

section Tail

theorem cap_same_payment (h M : ℝ) : min (min h M) M = min h M := by simp

theorem cap_below_loses {h K M : ℝ} (hKM : K < M) (hK : K < h) : min h K < min h M := by
  rw [min_eq_right hK.le]
  exact lt_min hK hKM

theorem backstop_whole (h M : ℝ) : min h M + max (h - M) 0 = h := by
  rcases le_total h M with hh | hh
  · rw [min_eq_left hh, max_eq_right (by linarith)]; ring
  · rw [min_eq_right hh, max_eq_left (by linarith)]; ring

theorem charged_cost_eq {Ω : Type*} [Fintype Ω] (w H : Ω → ℝ) (M : ℝ) :
    ∑ s, w s * min (H s) M + ∑ s, w s * max (H s - M) 0 = ∑ s, w s * H s := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by rw [← mul_add, backstop_whole]

end Tail

end Lex.LiabilityPayer
