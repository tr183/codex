import Lex.FiniteLots
import Lex.Concentration
import Lex.LineageCapConvex

namespace Lex.CapAtEqualMean

open Finset Contract Concentration FiniteLots

section One

variable {p g₁ h₁ g₂ h₂ : ℝ}

theorem lv_eq (φ : ℝ → ℝ) (p g v : ℝ) : lv φ p g v = ∑ i : Fin 2, ![1 - p, p] i * φ (![g, v] i) := by
  simp [lv, Fin.sum_univ_two]

theorem sup_lv {p g v g' v' : ℝ} : ((∀ φ, Chooser φ → lv φ p g' v' ≤ lv φ p g v) ∧
    ∃ φ, Chooser φ ∧ lv φ p g' v' < lv φ p g v) ↔ Sup Finset.univ ![1 - p, p] ![g, v] ![g', v'] := by
  simp only [Sup, Weak, lv_eq]

theorem one_holder_iff (hp : 0 < p) (hp1 : p < 1) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) :
    Sup Finset.univ ![1 - p, p] ![g₁, g₁ - h₁] ![g₂, g₂ - h₂] ↔
      g₂ - p * h₂ ≤ g₁ - p * h₁ ∧ g₂ - h₂ ≤ g₁ - h₁ ∧ ¬ (g₁ = g₂ ∧ h₁ = h₂) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have := h.1.mean
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linarith
    · by_contra hlt
      have hlt := not_le.1 hlt
      have := weak_iff_caps.1 h.1 (g₂ - h₂)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      rw [min_eq_right (by linarith : g₂ - h₂ ≤ g₂), min_self, min_eq_left hlt.le] at this
      have h1 := mul_le_mul_of_nonneg_left (min_le_right g₁ (g₂ - h₂)) (by linarith : 0 ≤ 1 - p)
      nlinarith
    · rintro ⟨rfl, rfl⟩; exact not_sup_self h
  · rintro ⟨hm, hw, hne⟩
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ (![1 - p, p] : Fin 2 → ℝ) i := by
      intro i _; fin_cases i <;> simp <;> linarith
    rcases le_total g₂ g₁ with hg | hg
    · have hle : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (![g₂, g₂ - h₂] : Fin 2 → ℝ) i ≤ ![g₁, g₁ - h₁] i := by
        intro i _; fin_cases i <;> simp <;> linarith
      rcases eq_or_lt_of_le hg with e | hlt
      · have hlt : g₂ - h₂ < g₁ - h₁ := lt_of_le_of_ne hw fun h => hne ⟨e.symm, by linarith⟩
        exact sup_of_le hw0 hle (Finset.mem_univ 1) (by simpa using hp) (by simpa using hlt)
      · exact sup_of_le hw0 hle (Finset.mem_univ 0) (by simpa using hp1) (by simpa using hlt)
    · refine (sup_or_same hw0 ?_ ?_).resolve_right fun h => hne ?_
      · intro i _ j _ hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
      · have e0 := h 0 (Finset.mem_univ _) (by simpa using hp1)
        have e1 := h 1 (Finset.mem_univ _) (by simpa using hp)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
        exact ⟨e0, by linarith⟩

theorem tie_iff (hp : 0 < p) (hp1 : p < 1) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (hm : g₁ - p * h₁ = g₂ - p * h₂) :
    Sup Finset.univ ![1 - p, p] ![g₁, g₁ - h₁] ![g₂, g₂ - h₂] ↔ g₁ < g₂ := by
  rw [one_holder_iff hp hp1 hh₁ hh₂]
  constructor
  · rintro ⟨-, hw, hne⟩
    by_contra hg
    have hg := not_lt.1 hg
    have h1 : h₁ ≤ h₂ := by
      by_contra hc
      nlinarith [mul_pos (sub_pos.2 hp1) (sub_pos.2 (not_le.1 hc))]
    have h2 : h₁ = h₂ := by
      refine le_antisymm h1 ?_
      by_contra hc
      nlinarith [mul_pos hp (sub_pos.2 (not_le.1 hc))]
    exact hne ⟨by rw [h2] at hm; linarith, h2⟩
  · intro hg
    have h1 : h₁ < h₂ := by
      by_contra hc
      nlinarith [mul_nonneg hp.le (sub_nonneg.2 (not_lt.1 hc))]
    exact ⟨hm.ge, by nlinarith [mul_pos (sub_pos.2 hp1) (sub_pos.2 h1)], fun h => hg.ne h.1⟩

end One

section Caps

variable {W : World} {C : Contract W} {E : Exposure C} (K : CapLaws E)

def GainOrHarm : Prop := ∀ x ∈ K.grid, ∀ y ∈ K.grid, x < y → K.gain x ≤ K.gain y ∨ K.harm x ≤ K.harm y

theorem gainOrHarm_of_gain (h : MonotoneOn K.gain (K.grid : Set ℝ)) : GainOrHarm K :=
  fun _ hx _ hy hxy => Or.inl (h (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) hxy.le)

theorem gainOrHarm_of_harm (h : MonotoneOn K.harm (K.grid : Set ℝ)) : GainOrHarm K :=
  fun _ hx _ hy hxy => Or.inr (h (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) hxy.le)

noncomputable def leastCap : ℝ := lowCap (capValue id E.p K.gain K.harm) K.grid K.grid_nonempty

theorem leastCap_mem : leastCap K ∈ K.grid := (mem_optSet.1 (lowCap_mem _ _ K.grid_nonempty)).1

theorem leastCap_max {y : ℝ} (hy : y ∈ K.grid) :
    K.gain y - E.p * K.harm y ≤ K.gain (leastCap K) - E.p * K.harm (leastCap K) := by
  have := (mem_optSet.1 (lowCap_mem (capValue id E.p K.gain K.harm) K.grid K.grid_nonempty)).2 y hy
  simp only [capValue, lv, id] at this
  unfold leastCap
  linarith

variable {K}

theorem superior_iff_exact (hp : 0 < E.p) (hp1 : E.p < 1) {x y : ℝ} (hx : x ∈ K.grid) (hy : y ∈ K.grid)
    (hhx : 0 ≤ K.harm x) (hh : 0 ≤ K.harm y) : C.Superior (K.law x) (K.law y) ↔
      K.gain y - E.p * K.harm y ≤ K.gain x - E.p * K.harm x ∧ K.gain y - K.harm y ≤ K.gain x - K.harm x ∧
        ¬ (K.gain x = K.gain y ∧ K.harm x = K.harm y) := by
  rw [E.superior_iff (K.gives x hx) (K.gives y hy), sup_lv, one_holder_iff hp hp1 hhx hh]

theorem tie_superior_iff (hp : 0 < E.p) (hp1 : E.p < 1) {x y : ℝ} (hx : x ∈ K.grid) (hy : y ∈ K.grid)
    (hhx : 0 ≤ K.harm x) (hh : 0 ≤ K.harm y) (hm : K.gain x - E.p * K.harm x = K.gain y - E.p * K.harm y) :
    C.Superior (K.law x) (K.law y) ↔ K.gain x < K.gain y := by
  rw [E.superior_iff (K.gives x hx) (K.gives y hy), sup_lv, tie_iff hp hp1 hhx hh hm]

theorem void_above (hh : ∀ x ∈ K.grid, 0 ≤ K.harm x) (hG : GainOrHarm K) (hp : 0 < E.p) (hp1 : E.p < 1) {y : ℝ}
    (hy : y ∈ K.grid) (hlt : leastCap K < y)
    (hne : ¬ (K.gain y = K.gain (leastCap K) ∧ K.harm y = K.harm (leastCap K))) :
    C.Superior (K.law (leastCap K)) (K.law y) := by
  have hm := leastCap_max K hy
  refine (superior_iff_exact hp hp1 (leastCap_mem K) hy (hh _ (leastCap_mem K)) (hh y hy)).2 ⟨hm, ?_, fun h => hne ⟨h.1.symm, h.2.symm⟩⟩
  have hharm : K.harm (leastCap K) ≤ K.harm y := by
    rcases hG _ (leastCap_mem K) y hy hlt with h | h
    · by_contra hc
      nlinarith [mul_pos hp (sub_pos.2 (not_le.1 hc))]
    · exact h
  nlinarith [mul_nonneg (sub_pos.2 hp1).le (sub_nonneg.2 hharm)]

theorem leastCap_justified (hh : ∀ x ∈ K.grid, 0 ≤ K.harm x) (hG : GainOrHarm K) (hp : 0 < E.p) (hp1 : E.p < 1)
    (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x) : C.Justified (K.law (leastCap K)) := by
  refine ⟨K.feasible _ (leastCap_mem K), fun l hl hs => ?_⟩
  obtain ⟨y, hy, rfl⟩ := only l hl
  obtain ⟨h1, h2, h3⟩ := (superior_iff_exact hp hp1 hy (leastCap_mem K) (hh y hy) (hh _ (leastCap_mem K))).1 hs
  have hopt : y ∈ optSet (capValue id E.p K.gain K.harm) K.grid := by
    refine mem_optSet.2 ⟨hy, fun z hz => ?_⟩
    have := leastCap_max K hz
    simp only [capValue, lv, id]; linarith
  rcases eq_or_lt_of_le (show leastCap K ≤ y from lowCap_le hopt) with e | hlt
  · rw [← e] at h3; exact h3 ⟨rfl, rfl⟩
  · exact Contract.superior_asymm (void_above hh hG hp hp1 hy hlt h3) hs

theorem justified_above_iff (hh : ∀ x ∈ K.grid, 0 ≤ K.harm x) (hG : GainOrHarm K) (hp : 0 < E.p) (hp1 : E.p < 1)
    (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x) {y : ℝ} (hy : y ∈ K.grid) (hlt : leastCap K < y) :
    C.Justified (K.law y) ↔ K.gain y = K.gain (leastCap K) ∧ K.harm y = K.harm (leastCap K) := by
  constructor
  · intro hJ
    by_contra hne
    exact hJ.2 _ (K.feasible _ (leastCap_mem K)) (void_above hh hG hp hp1 hy hlt hne)
  · intro he
    refine ⟨K.feasible y hy, fun l hl hs => ?_⟩
    refine (leastCap_justified hh hG hp hp1 only).2 l hl ?_
    obtain ⟨z, hz, rfl⟩ := only l hl
    rw [superior_iff_exact hp hp1 hz hy (hh z hz) (hh y hy), he.1, he.2] at hs
    exact (superior_iff_exact hp hp1 hz (leastCap_mem K) (hh z hz) (hh _ (leastCap_mem K))).2 hs

theorem isGreatest_leastCap (hh : ∀ x ∈ K.grid, 0 ≤ K.harm x) (hG : GainOrHarm K) (hp : 0 < E.p) (hp1 : E.p < 1)
    (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x)
    (hd : ∀ y ∈ K.grid, leastCap K < y → ¬ (K.gain y = K.gain (leastCap K) ∧ K.harm y = K.harm (leastCap K))) :
    IsGreatest {x | x ∈ K.grid ∧ C.Justified (K.law x)} (leastCap K) := by
  refine ⟨⟨leastCap_mem K, leastCap_justified hh hG hp hp1 only⟩, fun y hy => ?_⟩
  by_contra hlt
  have hlt := not_le.1 hlt
  exact hd y hy.1 hlt ((justified_above_iff hh hG hp hp1 only hy.1 hlt).1 hy.2)

end Caps

section Lineage

variable {ι : Type*} {P : Finset ι} {w n : ι → ℝ} {H : ℝ → ℝ} {G G₁ G₂ σ σ₁ σ₂ : ℝ}

theorem step_mono (hc : ConvexOn ℝ (Set.Ici 0) H) {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 ≤ d) :
    H (a + d) - H a ≤ H (b + d) - H b := by
  rcases eq_or_lt_of_le (show 0 ≤ b + d - a by linarith) with h0 | h0
  · have h1 : d = 0 := by linarith
    have h2 : b = a := by linarith
    rw [h1, h2]
  have ma : a ∈ Set.Ici (0 : ℝ) := ha
  have mb : b + d ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith
  have h0' := h0.ne'
  have c1 := hc.2 ma mb (div_nonneg (sub_nonneg.2 hab) h0.le) (div_nonneg hd h0.le)
    (by rw [← add_div, div_eq_one_iff_eq h0']; ring)
  have c2 := hc.2 ma mb (div_nonneg hd h0.le) (div_nonneg (sub_nonneg.2 hab) h0.le)
    (by rw [← add_div, div_eq_one_iff_eq h0']; ring)
  have e1 : ((b - a) / (b + d - a)) • a + (d / (b + d - a)) • (b + d) = a + d := by
    simp only [smul_eq_mul]; field_simp; ring
  have e2 : (d / (b + d - a)) • a + ((b - a) / (b + d - a)) • (b + d) = b := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e1] at c1; rw [e2] at c2
  simp only [smul_eq_mul] at c1 c2
  have e3 : (b - a) / (b + d - a) + d / (b + d - a) = 1 := by rw [← add_div, div_eq_one_iff_eq h0']; ring
  have : H (a + d) + H b ≤ ((b - a) / (b + d - a) + d / (b + d - a)) * (H a + H (b + d)) := by linarith
  rw [e3] at this
  linarith

theorem added_harm_mono (hm : MonotoneOn H (Set.Ici 0)) (hc : ConvexOn ℝ (Set.Ici 0) H) {s t : ℝ} (hσ₁ : 0 ≤ σ₁)
    (hσ : σ₁ ≤ σ₂) (hs : 0 ≤ s) (hst : s ≤ t) :
    H (s * σ₂) - H (s * σ₁) ≤ H (t * σ₂) - H (t * σ₁) := by
  have h1 := step_mono hc (mul_nonneg hs hσ₁) (mul_le_mul_of_nonneg_right hst hσ₁)
    (mul_nonneg hs (sub_nonneg.2 hσ))
  have h2 : H (t * σ₁ + s * (σ₂ - σ₁)) ≤ H (t * σ₂) :=
    hm (Set.mem_Ici.2 (add_nonneg (mul_nonneg (hs.trans hst) hσ₁) (mul_nonneg hs (sub_nonneg.2 hσ))))
      (Set.mem_Ici.2 (mul_nonneg (hs.trans hst) (hσ₁.trans hσ)))
      (by nlinarith [mul_le_mul_of_nonneg_right hst (sub_nonneg.2 hσ)])
  rw [show s * σ₁ + s * (σ₂ - σ₁) = s * σ₂ by ring] at h1
  linarith

def out (H : ℝ → ℝ) (n : ι → ℝ) (G σ : ℝ) (i : ι) : ℝ := G - H (n i * σ)

theorem smaller_voids_iff (hw : ∀ i ∈ P, 0 ≤ w i) (hn : ∀ i ∈ P, 0 ≤ n i) (hm : MonotoneOn H (Set.Ici 0))
    (hc : ConvexOn ℝ (Set.Ici 0) H) (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) :
    Sup P w (out H n G₁ σ₁) (out H n G₂ σ₂) ↔
      ∑ i ∈ P, w i * out H n G₂ σ₂ i ≤ ∑ i ∈ P, w i * out H n G₁ σ₁ i ∧
        ¬ ∀ i ∈ P, 0 < w i → out H n G₁ σ₁ i = out H n G₂ σ₂ i := by
  refine sup_iff_of_comonotone hw fun i hi j hj hij => ?_
  unfold out at hij ⊢
  have hji : n j ≤ n i := by
    by_contra hlt
    have := hm (Set.mem_Ici.2 (mul_nonneg (hn i hi) hσ₁)) (Set.mem_Ici.2 (mul_nonneg (hn j hj) hσ₁))
      (mul_le_mul_of_nonneg_right (not_le.1 hlt).le hσ₁)
    linarith
  linarith [added_harm_mono hm hc hσ₁ hσ (hn j hj) hji]

theorem larger_voids_iff (hw : ∀ i ∈ P, 0 ≤ w i) (hn : ∀ i ∈ P, 0 ≤ n i ∧ n i ≤ 1) (hm : MonotoneOn H (Set.Ici 0))
    (hc : ConvexOn ℝ (Set.Ici 0) H) (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) {i₁ : ι} (hi₁ : i₁ ∈ P) (hw₁ : 0 < w i₁)
    (hall : n i₁ = 1) :
    Sup P w (out H n G₂ σ₂) (out H n G₁ σ₁) ↔
      H σ₂ - H σ₁ ≤ G₂ - G₁ ∧ ¬ ∀ i ∈ P, 0 < w i → out H n G₁ σ₁ i = out H n G₂ σ₂ i := by
  constructor
  · intro h
    refine ⟨?_, fun he => not_sup_of_same (fun i hi h0 => (he i hi (lt_of_le_of_ne (hw i hi) h0.symm)).symm) h⟩
    have hcap := weak_iff_caps.1 h.1 (G₁ - H σ₁)
    have e1 : ∀ i ∈ P, min (out H n G₁ σ₁ i) (G₁ - H σ₁) = G₁ - H σ₁ := fun i hi => min_eq_right (by
      unfold out
      linarith [hm (Set.mem_Ici.2 (mul_nonneg (hn i hi).1 hσ₁)) (Set.mem_Ici.2 hσ₁)
        (by nlinarith [(hn i hi).2] : n i * σ₁ ≤ σ₁)])
    by_contra hlt
    have hlt := not_le.1 hlt
    refine absurd hcap (not_le.2 (Finset.sum_lt_sum (fun i hi => ?_) ⟨i₁, hi₁, ?_⟩))
    · rw [e1 i hi]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hw i hi)
    · rw [e1 i₁ hi₁]
      refine mul_lt_mul_of_pos_left (min_lt_iff.2 (Or.inl ?_)) hw₁
      unfold out; rw [hall, one_mul]; linarith
  · rintro ⟨hg, hne⟩
    have hle : ∀ i ∈ P, out H n G₁ σ₁ i ≤ out H n G₂ σ₂ i := fun i hi => by
      have := added_harm_mono hm hc hσ₁ hσ (hn i hi).1 (hn i hi).2
      rw [one_mul, one_mul] at this
      unfold out; linarith
    push Not at hne
    obtain ⟨j, hj, hwj, hj'⟩ := hne
    exact sup_of_le hw hle hj hwj (lt_of_le_of_ne (hle j hj) hj')

theorem void_iff (hw : ∀ i ∈ P, 0 ≤ w i) (hn : ∀ i ∈ P, 0 ≤ n i ∧ n i ≤ 1) (hm : MonotoneOn H (Set.Ici 0))
    (hc : ConvexOn ℝ (Set.Ici 0) H) {i₁ : ι} (hi₁ : i₁ ∈ P) (hw₁ : 0 < w i₁) (hall : n i₁ = 1) {M : Set ℝ}
    (hM : ∀ σ ∈ M, 0 ≤ σ) (gain : ℝ → ℝ) (hσ : σ ∈ M) :
    (∃ σ' ∈ M, Sup P w (out H n (gain σ') σ') (out H n (gain σ) σ)) ↔
      (∃ σ' ∈ M, σ' < σ ∧ ∑ i ∈ P, w i * out H n (gain σ) σ i ≤ ∑ i ∈ P, w i * out H n (gain σ') σ' i ∧
        ¬ ∀ i ∈ P, 0 < w i → out H n (gain σ') σ' i = out H n (gain σ) σ i) ∨
      (∃ σ' ∈ M, σ < σ' ∧ H σ' - H σ ≤ gain σ' - gain σ ∧
        ¬ ∀ i ∈ P, 0 < w i → out H n (gain σ) σ i = out H n (gain σ') σ' i) := by
  constructor
  · rintro ⟨σ', h', hs⟩
    rcases lt_trichotomy σ' σ with h | h | h
    · exact Or.inl ⟨σ', h', h, (smaller_voids_iff hw (fun i hi => (hn i hi).1) hm hc (hM _ h') h.le).1 hs⟩
    · rw [h] at hs; exact absurd hs not_sup_self
    · exact Or.inr ⟨σ', h', h, (larger_voids_iff hw hn hm hc (hM _ hσ) h.le hi₁ hw₁ hall).1 hs⟩
  · rintro (⟨σ', h', h, hs⟩ | ⟨σ', h', h, hs⟩)
    · exact ⟨σ', h', (smaller_voids_iff hw (fun i hi => (hn i hi).1) hm hc (hM _ h') h.le).2 hs⟩
    · exact ⟨σ', h', (larger_voids_iff hw hn hm hc (hM _ hσ) h.le hi₁ hw₁ hall).2 hs⟩

theorem superior_iff_out {W : World} {C : Contract W} {l l' : C.Law} {n : C.State → ℝ} (b₀ : W.Being)
    (h : ∀ s b, C.welfare l s b = G₁ - H (n s * σ₁)) (h' : ∀ s b, C.welfare l' s b = G₂ - H (n s * σ₂)) :
    C.Superior l l' ↔ Sup C.states C.prob (out H n G₁ σ₁) (out H n G₂ σ₂) :=
  superior_iff (OnLots.of_common b₀ h h')

def tw (p q : ℝ) : Fin 3 → ℝ := ![q, 2 * (p - q), 1 - 2 * p + q]

noncomputable def tn : Fin 3 → ℝ := ![1, 1 / 2, 0]

theorem two_mean (h0 : H 0 = 0) (p q G σ : ℝ) :
    ∑ i, tw p q i * out H tn G σ i = LineageCap.utilE p q G H σ := by
  simp only [Fin.sum_univ_three, tw, tn, out, LineageCap.utilE, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, h0,
    show (1 / 2 : ℝ) * σ = σ / 2 by ring]
  ring

theorem voids_at_greater_q {p q₁ q₂ : ℝ} (h0 : H 0 = 0) (hm : MonotoneOn H (Set.Ici 0))
    (hc : ConvexOn ℝ (Set.Ici 0) H) (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) (hq0 : 0 ≤ q₁) (hq : q₁ ≤ q₂) (hqp : q₂ ≤ p)
    (hr : 0 ≤ 1 - 2 * p + q₁) (h : Sup Finset.univ (tw p q₁) (out H tn G₁ σ₁) (out H tn G₂ σ₂)) :
    Sup Finset.univ (tw p q₂) (out H tn G₁ σ₁) (out H tn G₂ σ₂) := by
  rcases eq_or_lt_of_le hq with e | hlt
  · rwa [← e]
  have hw : ∀ q, 0 ≤ q → q ≤ p → 0 ≤ 1 - 2 * p + q → ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ tw p q i := by
    intro q a b c i _; fin_cases i <;> simp [tw] <;> linarith
  have hn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ tn i := by intro i _; fin_cases i <;> simp [tn]
  obtain ⟨h1, h2⟩ := (smaller_voids_iff (hw q₁ hq0 (hq.trans hqp) hr) hn hm hc hσ₁ hσ).1 h
  refine (smaller_voids_iff (hw q₂ (hq0.trans hq) hqp (by linarith)) hn hm hc hσ₁ hσ).2 ⟨?_, fun hs => h2 ?_⟩
  · rw [two_mean h0, two_mean h0] at h1 ⊢
    have := LineageCap.threshold_mono (p := p) (G₁ := G₁) (G₂ := G₂) hq (LineageCapConvex.gap_mono hc hσ₁ hσ)
    linarith
  · have a0 := hs 0 (Finset.mem_univ _) (by simp [tw]; linarith)
    have a2 := hs 2 (Finset.mem_univ _) (by simp [tw]; linarith)
    simp only [out, tn, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul,
      zero_mul] at a0 a2
    have hG : G₁ = G₂ := by linarith
    have hH : H σ₁ = H σ₂ := by linarith
    have k1 := added_harm_mono hm hc hσ₁ hσ (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    have k2 := hm (Set.mem_Ici.2 (by linarith : 0 ≤ 1 / 2 * σ₁)) (Set.mem_Ici.2 (by linarith : 0 ≤ 1 / 2 * σ₂))
      (by linarith)
    rw [one_mul, one_mul] at k1
    intro i _ _
    fin_cases i
    · show G₁ - H (1 * σ₁) = G₂ - H (1 * σ₂); rw [one_mul, one_mul, hG, hH]
    · show G₁ - H (1 / 2 * σ₁) = G₂ - H (1 / 2 * σ₂); linarith
    · show G₁ - H (0 * σ₁) = G₂ - H (0 * σ₂); rw [zero_mul, zero_mul, hG]

end Lineage

namespace Example

open Concentration.Models

noncomputable def gainT (x : ℝ) : ℝ := if x = 1 then 2 else 1
noncomputable def harmT (x : ℝ) : ℝ := if x = 1 then 2 else 0

noncomputable def gainF (x : ℝ) : ℝ := if x = 1 then 1 else 2
noncomputable def harmF (x : ℝ) : ℝ := if x = 1 then 0 else 2

noncomputable abbrev KT := capLaws gridB gridB_ne gridB_01 gainT harmT
noncomputable abbrev KF := capLaws gridB gridB_ne gridB_01 gainF harmF

theorem mem_half : (1 / 2 : ℝ) ∈ gridB := by simp [gridB]
theorem mem_one : (1 : ℝ) ∈ gridB := by simp [gridB]

theorem smaller_voids : Contract.Superior _ (KT.law (1 / 2)) (KT.law 1) := by
  refine (tie_superior_iff (K := KT) (by norm_num) (by norm_num) mem_half mem_one ?_ ?_ ?_).2 ?_ <;>
    · simp only [KT, capLaws, gainT, harmT]; norm_num

theorem larger_alone : Contract.Superior _ (KF.law 1) (KF.law (1 / 2)) ∧ ¬ GainOrHarm KF := by
  refine ⟨(tie_superior_iff (K := KF) (by norm_num) (by norm_num) mem_one mem_half ?_ ?_ ?_).2 ?_, fun h => ?_⟩
  on_goal 5 =>
    have := h (1 / 2) mem_half 1 mem_one (by norm_num)
    simp only [KF, capLaws, gainF, harmF] at this
    norm_num at this
  all_goals
    simp only [KF, capLaws, gainF, harmF]; norm_num

noncomputable def part (s : Fin 3) : ℝ := if s = 0 then 1 else if s = 1 then 1 / 2 else 0

noncomputable def agg : Option Bool → ℝ
  | none => 1
  | some false => 4
  | some true => 41 / 10
noncomputable def gn : Option Bool → ℝ
  | none => 1
  | some false => 8
  | some true => 881 / 100

noncomputable abbrev cL : Contract Checks.TwoOffices.world := SmallTable.mk fun l s _ => gn l - (part s * agg l) ^ 2

theorem sup_iff (l l' : Option Bool) : cL.Superior l l' ↔
    Sup Finset.univ (fun _ : Fin 3 => 1) (out (fun x => x ^ 2) part (gn l) (agg l))
      (out (fun x => x ^ 2) part (gn l') (agg l')) :=
  superior_iff_out (C := cL) (0 : Fin 5) (fun _ _ => rfl) (fun _ _ => rfl)

theorem sq_mono : MonotoneOn (fun x : ℝ => x ^ 2) (Set.Ici 0) := fun _ ha _ _ h => pow_le_pow_left₀ ha h 2

theorem sq_convex : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ 2) := convexOn_pow 2

theorem part_mem : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ part i ∧ part i ≤ 1 := by
  intro i _; fin_cases i <;> simp [part]; norm_num

theorem void_only_by_larger :
    (gn none - 1 / 2 * agg none ^ 2 = 1 / 2 ∧ gn (some false) - 1 / 2 * agg (some false) ^ 2 = 0 ∧
      gn (some true) - 1 / 2 * agg (some true) ^ 2 = 81 / 200) ∧
    ¬ cL.Superior none (some false) ∧ cL.Superior (some true) (some false) := by
  refine ⟨by simp only [gn, agg]; norm_num, fun h => ?_, ?_⟩
  · have := ((sup_iff _ _).1 h).1.mean
    simp only [Fin.sum_univ_three, out, part, gn, agg] at this
    norm_num at this
  · refine (sup_iff _ _).2 ((larger_voids_iff (fun _ _ => zero_le_one) part_mem sq_mono sq_convex
      (by simp [agg]) (by simp only [agg]; norm_num) (Finset.mem_univ 0) one_pos (by simp [part])).2 ⟨?_, fun h => ?_⟩)
    · simp only [gn, agg]; norm_num
    · have := h 2 (Finset.mem_univ _) one_pos
      simp only [out, part, gn, agg] at this
      norm_num at this

end Example

end Lex.CapAtEqualMean
