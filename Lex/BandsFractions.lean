import Lex.GeneralTheorems
import Lex.CorrelatedBenches

open Finset

namespace Lex.BandsFractions

open General (SinglePeaked)

noncomputable def tval {ι : Type*} (I : Finset ι) (w s : ι → ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ I, if t ≤ s i then w i * g (s i) else 0

def Crosses (g : ℝ → ℝ) (r : ℝ) : Prop := (∀ x, x < r → g x ≤ 0) ∧ ∀ x, r ≤ x → 0 ≤ g x

theorem tval_singlePeaked {ι : Type*} {I : Finset ι} {w s : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i) {g : ℝ → ℝ} {r : ℝ}
    (hg : Crosses g r) : SinglePeaked (tval I w s g) r := by
  constructor
  · intro x hx y hy hxy
    simp only [Set.mem_Iic] at hx hy
    unfold tval
    apply Finset.sum_le_sum
    intro i hi
    by_cases h1 : y ≤ s i
    · have h2 : x ≤ s i := hxy.trans h1
      simp only [h1, h2, ↓reduceIte, le_refl]
    · have h1' : s i < y := lt_of_not_ge h1
      simp only [h1, ↓reduceIte]
      split_ifs with h2
      · exact mul_nonpos_of_nonneg_of_nonpos (hw i hi) (hg.1 _ (lt_of_lt_of_le h1' hy))
      · exact le_rfl
  · intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    unfold tval
    apply Finset.sum_le_sum
    intro i hi
    by_cases h1 : y ≤ s i
    · have h2 : x ≤ s i := hxy.trans h1
      simp only [h1, h2, ↓reduceIte, le_refl]
    · simp only [h1, ↓reduceIte]
      split_ifs with h2
      · exact mul_nonneg (hw i hi) (hg.2 _ (hx.trans h2))
      · exact le_rfl

theorem tval_lt_right {ι : Type*} {I : Finset ι} {w s : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i) {g : ℝ → ℝ} {r : ℝ}
    (hg : Crosses g r) {D : ℝ} (hD : r ≤ D) {j : ι} (hj : j ∈ I) (hwj : 0 < w j) (hsj : r ≤ s j)
    (hsjD : s j < D) (hgj : 0 < g (s j)) : tval I w s g D < tval I w s g r := by
  unfold tval
  apply Finset.sum_lt_sum
  · intro i hi
    by_cases h1 : D ≤ s i
    · have h2 : r ≤ s i := hD.trans h1
      simp only [h1, h2, ↓reduceIte, le_refl]
    · simp only [h1, ↓reduceIte]
      split_ifs with h2
      · exact mul_nonneg (hw i hi) (hg.2 _ h2)
      · exact le_rfl
  · refine ⟨j, hj, ?_⟩
    have h1 : ¬ D ≤ s j := not_le.2 hsjD
    simp only [h1, hsj, ↓reduceIte]
    exact mul_pos hwj hgj

theorem tval_lt_left {ι : Type*} {I : Finset ι} {w s : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i) {g : ℝ → ℝ} {r : ℝ}
    (hg : Crosses g r) {D : ℝ} (hD : D ≤ r) {j : ι} (hj : j ∈ I) (hwj : 0 < w j) (hsj : D ≤ s j)
    (hsjr : s j < r) (hgj : g (s j) < 0) : tval I w s g D < tval I w s g r := by
  unfold tval
  apply Finset.sum_lt_sum
  · intro i hi
    by_cases h1 : r ≤ s i
    · have h2 : D ≤ s i := hD.trans h1
      simp only [h1, h2, ↓reduceIte, le_refl]
    · have h1' : s i < r := lt_of_not_ge h1
      simp only [h1, ↓reduceIte]
      split_ifs with h2
      · exact mul_nonpos_of_nonneg_of_nonpos (hw i hi) (hg.1 _ h1')
      · exact le_rfl
  · refine ⟨j, hj, ?_⟩
    have h1 : ¬ r ≤ s j := not_le.2 hsjr
    simp only [h1, hsj, ↓reduceIte]
    exact mul_neg_of_pos_of_neg hwj hgj

def affineGain (A B p : ℝ) : ℝ := p * B - (1 - p) * A

theorem affineGain_crosses {A B : ℝ} (hAB : 0 < A + B) : Crosses (affineGain A B) (A / (A + B)) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have := (Chooser.lt_ratio_iff hAB).2 hx
    unfold Lex.BandsFractions.affineGain
    linarith
  · have := (Chooser.two_error_le_iff hAB).2 hx
    unfold Lex.BandsFractions.affineGain
    linarith

theorem affineGain_pos {A B x : ℝ} (hAB : 0 < A + B) (hx : A / (A + B) < x) : 0 < affineGain A B x := by
  have := (Chooser.two_error_lt_iff hAB).2 hx
  unfold Lex.BandsFractions.affineGain
  linarith

theorem affineGain_neg {A B x : ℝ} (hAB : 0 < A + B) (hx : x < A / (A + B)) : affineGain A B x < 0 := by
  have := (Chooser.lt_ratio_iff hAB).2 hx
  unfold Lex.BandsFractions.affineGain
  linarith

theorem standard_singlePeaked {ι : Type*} {I : Finset ι} {w p : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i) {A B : ℝ}
    (hAB : 0 < A + B) : SinglePeaked (tval I w p (affineGain A B)) (A / (A + B)) :=
  tval_singlePeaked hw (affineGain_crosses hAB)

theorem root_ratio {k B : ℝ} (_hk : 0 ≤ k) (hB : 0 < B) : k * B / (k * B + B) = k / (k + 1) := by
  have h2 : k * B + B = (k + 1) * B := by ring
  rw [h2, mul_div_mul_right _ _ hB.ne']

theorem root_mono {k k' : ℝ} (hk : 0 ≤ k) (hkk : k ≤ k') : k / (k + 1) ≤ k' / (k' + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem root_mem_of_ratio {A B klo khi : ℝ} (hB : 0 < B) (hlo0 : 0 ≤ klo) (hlo : klo ≤ A / B) (hhi : A / B ≤ khi) :
    klo / (klo + 1) ≤ A / (A + B) ∧ A / (A + B) ≤ khi / (khi + 1) := by
  have hk : 0 ≤ A / B := hlo0.trans hlo
  have hA : A = A / B * B := by field_simp
  have e : A / (A + B) = A / B / (A / B + 1) := by
    conv_lhs => rw [hA]
    exact root_ratio hk hB
  rw [e]
  exact ⟨root_mono hlo0 hlo, root_mono hk hhi⟩

theorem ratio_of_root {t : ℝ} (ht1 : t < 1) : t / (1 - t) / (t / (1 - t) + 1) = t := by
  have h : (1 - t) ≠ 0 := by linarith
  field_simp
  ring

theorem root_three : (3 : ℝ) / (3 + 1) = 3 / 4 := by norm_num

theorem root_one : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
theorem root_third : (1 / 3 : ℝ) / (1 / 3 + 1) = 1 / 4 := by norm_num

theorem edge_low {Θ : Type*} (V : Θ → ℝ → ℝ) (r : Θ → ℝ) (A : Set Θ)
    (hV : ∀ θ ∈ A, SinglePeaked (V θ) (r θ)) {d : ℝ} (hd : ∀ θ ∈ A, d ≤ r θ) :
    ∀ θ ∈ A, ∀ D ≤ d, V θ D ≤ V θ d :=
  General.edge_low V r A (fun θ hθ => (hV θ hθ).1) hd

theorem edge_high {Θ : Type*} (V : Θ → ℝ → ℝ) (r : Θ → ℝ) (A : Set Θ)
    (hV : ∀ θ ∈ A, SinglePeaked (V θ) (r θ)) {d : ℝ} (hd : ∀ θ ∈ A, r θ ≤ d) :
    ∀ θ ∈ A, ∀ D, d ≤ D → V θ D ≤ V θ d :=
  General.edge_high V r A (fun θ hθ => (hV θ hθ).2) hd

theorem band_edges {Θ : Type*} (V : Θ → ℝ → ℝ) (r : Θ → ℝ) (A : Set Θ)
    (hV : ∀ θ ∈ A, SinglePeaked (V θ) (r θ)) {lo hi : ℝ} (hlo : ∀ θ ∈ A, lo ≤ r θ) (hhi : ∀ θ ∈ A, r θ ≤ hi) :
    (∀ θ ∈ A, ∀ D ≤ lo, V θ D ≤ V θ lo) ∧ ∀ θ ∈ A, ∀ D, hi ≤ D → V θ D ≤ V θ hi :=
  ⟨edge_low V r A hV hlo, edge_high V r A hV hhi⟩

theorem fixed_beats_discretion {Θ : Type*} (V : Θ → ℝ → ℝ) (r : Θ → ℝ) (A : Set Θ)
    (hV : ∀ θ ∈ A, SinglePeaked (V θ) (r θ)) {x₀ d : ℝ} (h0 : x₀ ≤ d) (hd : ∀ θ ∈ A, d ≤ r θ) :
    ∀ θ ∈ A, V θ x₀ ≤ V θ d :=
  fun θ hθ => edge_low V r A hV hd θ hθ x₀ h0

theorem standard_band {ι : Type*} {I : Finset ι} {w p : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i) {klo khi : ℝ}
    (hlo0 : 0 ≤ klo) (S : Set (ℝ × ℝ)) (hS : ∀ θ ∈ S, 0 < θ.2 ∧ klo ≤ θ.1 / θ.2 ∧ θ.1 / θ.2 ≤ khi) :
    (∀ θ ∈ S, ∀ D ≤ klo / (klo + 1),
        tval I w p (affineGain θ.1 θ.2) D ≤ tval I w p (affineGain θ.1 θ.2) (klo / (klo + 1))) ∧
      ∀ θ ∈ S, ∀ D, khi / (khi + 1) ≤ D →
        tval I w p (affineGain θ.1 θ.2) D ≤ tval I w p (affineGain θ.1 θ.2) (khi / (khi + 1)) := by
  have hAB : ∀ θ ∈ S, 0 < θ.1 + θ.2 := fun θ hθ => by
    obtain ⟨hB, hl, _⟩ := hS θ hθ
    have h0 : 0 ≤ θ.1 / θ.2 * θ.2 := mul_nonneg (hlo0.trans hl) hB.le
    rw [div_mul_cancel₀ _ hB.ne'] at h0
    linarith
  constructor
  · intro θ hθ D hD
    obtain ⟨hB, hl, hh⟩ := hS θ hθ
    have hm := (root_mem_of_ratio hB hlo0 hl hh).1
    exact (standard_singlePeaked hw (hAB θ hθ)).1 (Set.mem_Iic.2 (hD.trans hm)) (Set.mem_Iic.2 hm) hD
  · intro θ hθ D hD
    obtain ⟨hB, hl, hh⟩ := hS θ hθ
    have hm := (root_mem_of_ratio hB hlo0 hl hh).2
    exact (standard_singlePeaked hw (hAB θ hθ)).2 (Set.mem_Ici.2 hm) (Set.mem_Ici.2 (hm.trans hD)) hD

section Bench

open CorrelatedBenches Courts

theorem drop_zero (ρ q : ℝ) : drop (corrErr ρ q) 0 = (1 - ρ) * (q * (1 - q) * (2 * q - 1)) := by
  rw [drop_corrErr_eq]
  simp

theorem drop_one (ρ q : ℝ) : drop (corrErr ρ q) 1 = (1 - ρ) * (3 * q ^ 2 * (1 - q) ^ 2 * (2 * q - 1)) := by
  rw [drop_corrErr_eq]
  norm_num [Nat.choose_one_right]

theorem floorPairs_eq_one_iff {V B ρ q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hB : 0 < B) :
    floorPairs V B ρ q = 1 ↔
      V * ((1 - ρ) * (3 * q ^ 2 * (1 - q) ^ 2 * (2 * q - 1))) < B ∧
        B ≤ V * ((1 - ρ) * (q * (1 - q) * (2 * q - 1))) := by
  constructor
  · intro h
    refine ⟨?_, (one_le_floorPairs_iff hq hq1 hB).1 (by rw [h])⟩
    have := (floorPairs_spec (V := V) (ρ := ρ) hq hq1 hB).2
    rwa [h, drop_one] at this
  · rintro ⟨h1, h2⟩
    refine floorPairs_eq (fun j hj => ?_) (by rwa [drop_one])
    have : j = 0 := by omega
    subst this
    rwa [drop_zero]

theorem second_pair_le {ρ q : ℝ} (hρ : ρ ≤ 1) (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1) :
    drop (corrErr ρ q) 1 ≤ 3 / 4 * drop (corrErr ρ q) 0 := by
  rw [drop_one, drop_zero]
  have h0 : 0 ≤ 1 - ρ := by linarith
  have h1 : 0 ≤ q * (1 - q) * (2 * q - 1) := by
    apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h2 : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have e : 3 * q ^ 2 * (1 - q) ^ 2 * (2 * q - 1) = 3 * (q * (1 - q)) * (q * (1 - q) * (2 * q - 1)) := by ring
  rw [e]
  have h3 : 3 * (q * (1 - q)) * (q * (1 - q) * (2 * q - 1)) ≤ 3 / 4 * (q * (1 - q) * (2 * q - 1)) := by
    nlinarith
  nlinarith

end Bench

theorem q_le_of_agreement {ρ q α : ℝ} (hρ0 : 0 ≤ ρ) (_hρ1 : ρ ≤ 1) (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1)
    (hα : α = ρ + (1 - ρ) * (q ^ 2 + (1 - q) ^ 2)) : q ≤ (1 + Real.sqrt (2 * α - 1)) / 2 := by
  have hs : q ^ 2 + (1 - q) ^ 2 ≤ 1 := by nlinarith
  have hαge : q ^ 2 + (1 - q) ^ 2 ≤ α := by rw [hα]; nlinarith
  have hsq : (2 * q - 1) ^ 2 ≤ 2 * α - 1 := by nlinarith
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by linarith)] at h
  linarith

theorem q_of_agreement_indep {q α : ℝ} (hq : 1 / 2 ≤ q) (hα : α = q ^ 2 + (1 - q) ^ 2) :
    q = (1 + Real.sqrt (2 * α - 1)) / 2 := by
  have e : 2 * α - 1 = (2 * q - 1) ^ 2 := by rw [hα]; ring
  rw [e, Real.sqrt_sq (by linarith)]
  ring

theorem concave_min_le' {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    min (f x) (f z) ≤ f y := by
  rcases hxy.eq_or_lt with rfl | hxy'
  · exact min_le_left _ _
  rcases hyz.eq_or_lt with rfl | hyz'
  · exact min_le_right _ _
  have hxz : 0 < z - x := by linarith
  set a := (z - y) / (z - x) with ha_def
  set b := (y - x) / (z - x) with hb_def
  have ha : 0 ≤ a := div_nonneg (by linarith) hxz.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hxz.le
  have hab : a + b = 1 := by rw [ha_def, hb_def, ← add_div]; field_simp; ring
  have h := hf.2 (Set.mem_univ x) (Set.mem_univ z) ha hb hab
  have hy : a • x + b • z = y := by
    simp only [smul_eq_mul, ha_def, hb_def]; field_simp; ring
  rw [hy] at h
  simp only [smul_eq_mul] at h
  calc min (f x) (f z) = a * min (f x) (f z) + b * min (f x) (f z) := by
        rw [← add_mul, hab, one_mul]
    _ ≤ a * f x + b * f z :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha) (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
    _ ≤ f y := h

theorem singlePeaked_of_concave' {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f) {opt : ℝ}
    (hopt : ∀ D, f D ≤ f opt) : SinglePeaked f opt :=
  ⟨fun x _ _ hy hxy => (le_min le_rfl (hopt x)).trans (concave_min_le' hf hxy (Set.mem_Iic.1 hy)),
    fun _ hx y _ hxy => (le_min (hopt y) le_rfl).trans (concave_min_le' hf (Set.mem_Ici.1 hx) hxy)⟩

noncomputable def pairVal (φ : ℝ → ℝ) (x y t : ℝ) : ℝ := φ (x - t) + φ (y + t)

theorem pair_concave {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) (x y : ℝ) :
    ConcaveOn ℝ Set.univ (pairVal φ x y) := by
  refine ⟨convex_univ, fun t1 _ t2 _ a b ha hb hab => ?_⟩
  have h1 := hφ.2 (Set.mem_univ (x - t1)) (Set.mem_univ (x - t2)) ha hb hab
  have h2 := hφ.2 (Set.mem_univ (y + t1)) (Set.mem_univ (y + t2)) ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  have e1 : a * (x - t1) + b * (x - t2) = x - (a * t1 + b * t2) := by linear_combination x * hab
  have e2 : a * (y + t1) + b * (y + t2) = y + (a * t1 + b * t2) := by linear_combination y * hab
  rw [e1] at h1
  rw [e2] at h2
  unfold pairVal
  nlinarith [h1, h2]

theorem equal_split_best {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) (x y t : ℝ) :
    pairVal φ x y t ≤ pairVal φ x y ((x - y) / 2) := by
  have h := hφ.2 (Set.mem_univ (x - t)) (Set.mem_univ (y + t)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : 1 / 2 * (x - t) + 1 / 2 * (y + t) = (x + y) / 2 := by ring
  rw [e] at h
  have e1 : x - (x - y) / 2 = (x + y) / 2 := by ring
  have e2 : y + (x - y) / 2 = (x + y) / 2 := by ring
  unfold pairVal
  rw [e1, e2]
  linarith

theorem pair_singlePeaked {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) (x y : ℝ) :
    SinglePeaked (pairVal φ x y) ((x - y) / 2) :=
  singlePeaked_of_concave' (pair_concave hφ x y) (equal_split_best hφ x y)

theorem pair_id (x y t : ℝ) : pairVal id x y t = x + y := by
  unfold pairVal; simp only [id]; ring

theorem half_harm {φ : ℝ → ℝ} (hφ : Lex.Chooser φ) (w H t : ℝ) :
    pairVal φ w (w - H) t ≤ pairVal φ w (w - H) (H / 2) := by
  have h := equal_split_best hφ.2 w (w - H) t
  have e : (w - (w - H)) / 2 = H / 2 := by ring
  rwa [e] at h

theorem equalizing_transfer (wo wv H : ℝ) : (wo - (wv - H)) / 2 = (H + wo - wv) / 2 := by ring

end Lex.BandsFractions
