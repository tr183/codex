import Lex.BareStrikes
import Lex.BareAtLeast
import Lex.PairModels

namespace Lex.BareLeakBounds

open Finset Filter Contract BareHazard

variable {W : World} {C : Contract W} {l l' : C.Law} {E : C.State → W.Being → Prop} {g w z : ℝ}

theorem total_le (hz : ∀ s b, C.welfare l' s b ≤ z) (T : ℕ) : C.value T id l' ≤ weight C T * z := by
  unfold Contract.value weight
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hz s b) (C.weight_pos s b).le

theorem hazard_stands (hg : ∀ s b, ¬ E s b → g ≤ C.welfare l s b) (hw : ∀ s b, E s b → w ≤ C.welfare l s b) (hz : ∀ s b, C.welfare l' s b ≤ z)
    (h : ∃ᶠ T in atTop, (g - w) * struck C E T < (g - z) * weight C T) :
    ¬ C.Superior l' l ∧ (l ∈ C.feasible → (∀ m ∈ C.feasible, m = l ∨ m = l') → (∀ m ∈ C.feasible, m = l → ¬ C.Superior m l) → C.Justified l) := by
  have hn : ¬ C.Superior l' l := fun hs => by
    obtain ⟨T, h1, h2⟩ := (h.and_eventually hs.1).exists
    have h3 := h2 id chooser_id
    have h4 := BareStrikes.le_value_of_at_least hg hw T chooser_id
    have h5 := total_le hz T
    simp only [id] at h4
    nlinarith
  refine ⟨hn, fun hf only hself => ⟨hf, fun m hm hs => ?_⟩⟩
  rcases only m hm with e | e
  · exact hself m hm e hs
  · exact hn (e ▸ hs)

theorem hazard_justified (hg : ∀ s b, ¬ E s b → g ≤ C.welfare l s b) (hw : ∀ s b, E s b → w ≤ C.welfare l s b) (hz : ∀ s b, C.welfare l' s b ≤ z)
    (h : ∃ᶠ T in atTop, (g - w) * struck C E T < (g - z) * weight C T) (hf : l ∈ C.feasible) (only : ∀ m ∈ C.feasible, m = l ∨ m = l') : C.Justified l :=
  (hazard_stands hg hw hz h).2 hf only fun m _ e hs => by
    subst e
    obtain ⟨φ, -, hφ⟩ := hs.2
    exact lt_irrefl _ hφ.exists.choose_spec

theorem ban_fails_freedom {compt : C.State → W.Being → Prop} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l' b x) (hl : ExactLift C l' b x l) (hf : l ∈ C.feasible)
    (hg : ∀ s b, ¬ E s b → g ≤ C.welfare l s b) (hw : ∀ s b, E s b → w ≤ C.welfare l s b) (hz : ∀ s b, C.welfare l' s b ≤ z)
    (h : ∀ᶠ T in atTop, (g - w) * struck C E T ≤ (g - z) * weight C T) : ¬ FreedomTest C compt l' :=
  PairModels.freedom_fail hx hl hf (h.mono fun T h1 => by
    have h4 := BareStrikes.le_value_of_at_least hg hw T chooser_id
    have h5 := total_le hz T
    simp only [id] at h4
    nlinarith)

theorem ban_stands (hz : ∀ s b, z ≤ C.welfare l' s b) (hlow : ∃ s b, C.welfare l s b < z) : ¬ C.Superior l l' ∧
    (l' ∈ C.feasible → (∀ m ∈ C.feasible, m = l ∨ m = l') → C.Justified l') := by
  have hn := BareStrikes.never_superior hz hlow
  refine ⟨hn, fun hf only => ⟨hf, fun m hm hs => ?_⟩⟩
  rcases only m hm with e | e
  · exact hn (e ▸ hs)
  · subst e
    obtain ⟨φ, -, hφ⟩ := hs.2
    exact lt_irrefl _ hφ.exists.choose_spec

theorem both_permitted {z' : ℝ} (hg : ∀ s b, ¬ E s b → g ≤ C.welfare l s b) (hw : ∀ s b, E s b → w ≤ C.welfare l s b) (hz : ∀ s b, C.welfare l' s b ≤ z)
    (h : ∃ᶠ T in atTop, (g - w) * struck C E T < (g - z) * weight C T) (hz' : ∀ s b, z' ≤ C.welfare l' s b) (hlow : ∃ s b, C.welfare l s b < z')
    (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible) (only : ∀ m ∈ C.feasible, m = l ∨ m = l') : C.Justified l ∧ C.Justified l' :=
  ⟨hazard_justified hg hw hz h hf only, (ban_stands hz' hlow).2 hf' only⟩

theorem le_total (hz : ∀ s b, z ≤ C.welfare l' s b) (T : ℕ) {φ : ℝ → ℝ} (hφ : Chooser φ) : weight C T * φ z ≤ C.value T φ l' := by
  have := BareStrikes.le_value_of_at_least (E := fun _ _ => False) (g := z) (w := z) (l := l') (fun s b _ => hz s b) (fun s b _ => hz s b) T hφ
  simpa using this

theorem ban_at {T : ℕ} (hg : ∀ s b, C.welfare l s b ≤ g) (hw : ∀ s b, E s b → C.welfare l s b ≤ w) (hz : ∀ s b, z ≤ C.welfare l' s b)
    (h : (g - z) * weight C T ≤ (g - w) * struck C E T) {φ : ℝ → ℝ} (hφ : Chooser φ) : C.value T φ l ≤ C.value T φ l' := by
  refine (BareStrikes.value_le_of_at_most hg hw T hφ).trans (le_trans ?_ (le_total hz T hφ))
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ z
  have hS0 : 0 ≤ struck C E T := by
    classical
    unfold struck
    refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun b _ => mul_nonneg (C.weight_pos s b).le ?_
    split_ifs <;> norm_num
  have h1 := mul_le_mul_of_nonneg_left (hk g) (sub_nonneg.2 (BareLeaks.struck_le_weight (C := C) (E := E) T))
  have h2 := mul_le_mul_of_nonneg_left (hk w) hS0
  have h3 := mul_le_mul_of_nonneg_left h hk0
  linarith

theorem hazard_at {T : ℕ} (hg : ∀ s b, ¬ E s b → g ≤ C.welfare l s b) (hw : ∀ s b, E s b → w ≤ C.welfare l s b) (hz : ∀ s b, C.welfare l' s b ≤ z)
    (h : (g - w) * struck C E T < (g - z) * weight C T) : C.value T id l' < C.value T id l := by
  have h4 := BareStrikes.le_value_of_at_least hg hw T chooser_id
  have h5 := total_le hz T
  simp only [id] at h4
  nlinarith

theorem fewer_struck_enough {E' : C.State → W.Being → Prop} (hg : ∀ s b, C.welfare l s b ≤ g) (hw : ∀ s b, E s b → C.welfare l s b ≤ w)
    (hg' : ∀ s b, ¬ E' s b → g ≤ C.welfare l' s b) (hw' : ∀ s b, E' s b → w ≤ C.welfare l' s b) (hwg : w < g)
    (hle : ∀ b, chanceOf C E' b ≤ chanceOf C E b) (hlt : ∃ b, chanceOf C E' b < chanceOf C E b) : C.Superior l' l := by
  obtain ⟨b₀, hb₀⟩ := hlt
  have hS : ∀ᶠ T in atTop, struck C E' T < struck C E T := Filter.eventually_atTop.2 ⟨W.gen b₀, fun T hT => by
    rw [struck_eq, struck_eq]
    exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle b) (C.chance_pos b).le) ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hb₀ (C.chance_pos b₀)⟩⟩
  refine ⟨hS.mono fun T hT φ hφ => ?_, id, chooser_id, hS.mono fun T hT => ?_⟩
  · have h1 := BareStrikes.value_le_of_at_most hg hw T hφ
    have h2 := BareStrikes.le_value_of_at_least hg' hw' T hφ
    have h3 := mul_le_mul_of_nonneg_right hT.le (sub_nonneg.2 (hφ.1 hwg.le))
    linarith
  · have h1 := BareStrikes.value_le_of_at_most hg hw T chooser_id
    have h2 := BareStrikes.le_value_of_at_least hg' hw' T chooser_id
    have h3 := mul_lt_mul_of_pos_right hT (sub_pos.2 hwg)
    simp only [id] at h1 h2
    linarith

theorem hazard_superior_of_no_worse (hle : ∀ s b, C.welfare l' s b ≤ C.welfare l s b) (hlt : ∃ s b, C.welfare l' s b < C.welfare l s b) : C.Superior l l' :=
  superiorP_of_le hle hlt

theorem ban_fails_step {I : Institutions C} {b : W.Being} {x : W.Liberty} (hfree : ¬ C.free l' b x) (hlift : I.lift l' b x = l) (hf : l ∈ C.feasible)
    (hg : ∀ s b, ¬ E s b → g ≤ C.welfare l s b) (hw : ∀ s b, E s b → w ≤ C.welfare l s b) (hz : ∀ s b, C.welfare l' s b ≤ z)
    (h : ∀ᶠ T in atTop, (g - w) * struck C E T ≤ (g - z) * weight C T) : ¬ Contract.WeighedFreedomStrict C I.competent I.lift l' := by
  refine Bottlenecks.prohibition_fails_weighing_strict I hfree hlift hf ?_
  filter_upwards [h] with T hT
  have h4 := BareStrikes.le_value_of_at_least hg hw T chooser_id
  have h5 := total_le hz T
  simp only [id] at h4
  nlinarith

theorem ban_not_kept {I : Institutions C} (t : ℝ) {b : W.Being} {x : W.Liberty} (hfree : ¬ C.free l' b x) (hlift : I.lift l' b x = l) (hf : l ∈ C.feasible)
    (hg : ∀ s b, ¬ E s b → g ≤ C.welfare l s b) (hw : ∀ s b, E s b → w ≤ C.welfare l s b) (hz : ∀ s b, C.welfare l' s b ≤ z)
    (h : ∀ᶠ T in atTop, (g - w) * struck C E T ≤ (g - z) * weight C T)
    (hpass : ∃ m ∈ Contract.cascadeSuffering C, Contract.WeighedFreedomStrict C I.competent I.lift m) : l' ∉ Contract.Cascade C I t :=
  Bottlenecks.not_mem_cascade_strict I t (ban_fails_step hfree hlift hf hg hw hz h) hpass

end Lex.BareLeakBounds

#print axioms Lex.BareLeakBounds.hazard_stands
#print axioms Lex.BareLeakBounds.hazard_justified
#print axioms Lex.BareLeakBounds.ban_fails_freedom
#print axioms Lex.BareLeakBounds.ban_stands
#print axioms Lex.BareLeakBounds.both_permitted
#print axioms Lex.BareLeakBounds.ban_at
#print axioms Lex.BareLeakBounds.hazard_at
#print axioms Lex.BareLeakBounds.fewer_struck_enough
#print axioms Lex.BareLeakBounds.hazard_superior_of_no_worse
#print axioms Lex.BareLeakBounds.ban_fails_step
#print axioms Lex.BareLeakBounds.ban_not_kept
