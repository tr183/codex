import Lex.ChooserFacts
import Mathlib.Analysis.Convex.Deriv

namespace Lex.NoGap

open Finset

variable {Φ : Type*} {S : Set ℝ} {F : Φ → ℝ → ℝ}

def Beats (F : Φ → ℝ → ℝ) (q' q : ℝ) : Prop := (∀ φ, F φ q ≤ F φ q') ∧ ∃ φ, F φ q < F φ q'

theorem beats_of_beats (hF : ∀ φ, ConcaveOn ℝ S (F φ)) {p q r a b : ℝ} (hp : p ∈ S) (hr : r ∈ S) (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) (hq : q = a * p + b * r) (h : Beats F r q) : Beats F q p := by
  have key : ∀ φ, a * F φ p + b * F φ r ≤ F φ q := fun φ => by
    have := (hF φ).2 hp hr ha.le hb.le hab
    simpa [smul_eq_mul, hq] using this
  have e : ∀ φ, a * F φ q = F φ q - b * F φ q := fun φ => by
    rw [show a = 1 - b by linarith]; ring
  refine ⟨fun φ => ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (h.1 φ) hb.le
    exact le_of_mul_le_mul_left (by linarith [key φ, e φ]) ha
  · obtain ⟨φ, hφ⟩ := h.2
    have h1 := mul_lt_mul_of_pos_left hφ hb
    exact ⟨φ, lt_of_mul_lt_mul_left (by linarith [key φ, e φ]) ha.le⟩

theorem no_gap (hF : ∀ φ, ConcaveOn ℝ S (F φ)) {p q r : ℝ} (hp : p ∈ S) (hr : r ∈ S) (hpq : p < q) (hqr : q < r)
    (up : ∀ s ∈ S, ¬ Beats F s p) (ur : ∀ s ∈ S, ¬ Beats F s r) : ∀ s ∈ S, ¬ Beats F s q := by
  intro s hs hb
  obtain ⟨φ, hφ⟩ := hb.2
  have hqS : q ∈ S := (hF φ).1.ordConnected.out hp hr ⟨hpq.le, hqr.le⟩
  rcases lt_trichotomy s q with h | h | h
  · have hd : 0 < r - s := by linarith
    refine ur q hqS (beats_of_beats hF (a := (q - s) / (r - s)) (b := (r - q) / (r - s)) hr hs
      (div_pos (by linarith) hd) (div_pos (by linarith) hd) ?_ ?_ hb) <;> field_simp <;> ring
  · rw [h] at hφ; exact lt_irrefl _ hφ
  · have hd : 0 < s - p := by linarith
    refine up q hqS (beats_of_beats hF (a := (s - q) / (s - p)) (b := (q - p) / (s - p)) hp hs
      (div_pos (by linarith) hd) (div_pos (by linarith) hd) ?_ ?_ hb) <;> field_simp <;> ring

def charged (φ : ℝ → ℝ) : List ℝ → ℝ → ℝ → ℝ
  | [], z, _ => φ z
  | c :: l, z, q => (1 - q) * charged φ l z q + q * charged φ l (z - c) q

def charged' (φ : ℝ → ℝ) : List ℝ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: l, z, q => -(charged φ l z q - charged φ l (z - c) q) + ((1 - q) * charged' φ l z q + q * charged' φ l (z - c) q)

def charged'' (φ : ℝ → ℝ) : List ℝ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: l, z, q => -(2 * (charged' φ l z q - charged' φ l (z - c) q)) +
      ((1 - q) * charged'' φ l z q + q * charged'' φ l (z - c) q)

theorem hasDerivAt_charged (φ : ℝ → ℝ) : ∀ (l : List ℝ) (z q : ℝ), HasDerivAt (charged φ l z) (charged' φ l z q) q
  | [], z, q => hasDerivAt_const q (φ z)
  | c :: l, z, q => by
    have h0 : HasDerivAt (fun q : ℝ => 1 - q) (-1) q := by simpa using (hasDerivAt_id q).const_sub 1
    have h := (h0.mul (hasDerivAt_charged φ l z q)).add ((hasDerivAt_id q).mul (hasDerivAt_charged φ l (z - c) q))
    refine h.congr_deriv ?_
    simp only [charged', id]; ring

theorem hasDerivAt_charged' (φ : ℝ → ℝ) : ∀ (l : List ℝ) (z q : ℝ), HasDerivAt (charged' φ l z) (charged'' φ l z q) q
  | [], z, q => hasDerivAt_const q 0
  | c :: l, z, q => by
    have h0 : HasDerivAt (fun q : ℝ => 1 - q) (-1) q := by simpa using (hasDerivAt_id q).const_sub 1
    have h1 := ((hasDerivAt_charged φ l z q).sub (hasDerivAt_charged φ l (z - c) q)).neg
    have h := h1.add ((h0.mul (hasDerivAt_charged' φ l z q)).add ((hasDerivAt_id q).mul (hasDerivAt_charged' φ l (z - c) q)))
    refine h.congr_deriv ?_
    simp only [charged'', id]; ring

theorem drop_mono {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ (l : List ℝ) {q : ℝ}, 0 ≤ q → q ≤ 1 → ∀ {z z' : ℝ}, z ≤ z' →
      charged φ l z' q - charged φ l (z' - c) q ≤ charged φ l z q - charged φ l (z - c) q
  | [], q, _, _, z, z', h => by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    simp only [charged]
    rcases hc.eq_or_lt with rfl | hc
    · simp
    have hd : 0 < z' - z + c := by linarith
    have p1 : 0 ≤ (z' - z) / (z' - z + c) := div_nonneg (by linarith) hd.le
    have p2 : 0 ≤ c / (z' - z + c) := div_nonneg hc.le hd.le
    have e3 : (z' - z) / (z' - z + c) + c / (z' - z + c) = 1 := by field_simp
    have h1 := hφ.2 (Set.mem_univ (z - c)) (Set.mem_univ z') p1 p2 e3
    have h2 := hφ.2 (Set.mem_univ (z - c)) (Set.mem_univ z') p2 p1 ((add_comm _ _).trans e3)
    have e1 : (z' - z) / (z' - z + c) * (z - c) + c / (z' - z + c) * z' = z := by field_simp; ring
    have e2 : c / (z' - z + c) * (z - c) + (z' - z) / (z' - z + c) * z' = z' - c := by field_simp; ring
    simp only [smul_eq_mul, e1, e2] at h1 h2
    nlinarith [congrArg (fun x => x * φ (z - c)) e3, congrArg (fun x => x * φ z') e3]
  | d :: l, q, h0, h1, z, z', h => by
    have a := drop_mono hφ hc l h0 h1 h
    have b := drop_mono hφ hc l h0 h1 (sub_le_sub_right h d)
    have e : ∀ x, x - c - d = x - d - c := fun x => by ring
    simp only [charged, e]
    nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left b h0]

theorem charged'_mono {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) : ∀ (l : List ℝ), (∀ c ∈ l, 0 ≤ c) →
    ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 → ∀ {z z' : ℝ}, z ≤ z' → charged' φ l z q ≤ charged' φ l z' q
  | [], _, _, _, _, _, _, _ => le_rfl
  | c :: l, hl, q, h0, h1, z, z', h => by
    have a := drop_mono hφ (hl c List.mem_cons_self) l h0 h1 h
    have ih := fun {x y : ℝ} (hxy : x ≤ y) => charged'_mono hφ l (fun d hd => hl d (List.mem_cons_of_mem c hd)) h0 h1 hxy
    simp only [charged']
    nlinarith [mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left (ih (sub_le_sub_right h c)) h0]

theorem charged''_nonpos {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) : ∀ (l : List ℝ), (∀ c ∈ l, 0 ≤ c) →
    ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 → ∀ z : ℝ, charged'' φ l z q ≤ 0
  | [], _, _, _, _, _ => le_rfl
  | c :: l, hl, q, h0, h1, z => by
    have hl' : ∀ d ∈ l, 0 ≤ d := fun d hd => hl d (List.mem_cons_of_mem c hd)
    have a := charged'_mono hφ l hl' h0 h1 (sub_le_self z (hl c List.mem_cons_self))
    have b := charged''_nonpos hφ l hl' h0 h1 z
    have d := charged''_nonpos hφ l hl' h0 h1 (z - c)
    simp only [charged'']
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 b), mul_nonneg h0 (neg_nonneg.2 d)]

theorem charged_concave {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {l : List ℝ} (hl : ∀ c ∈ l, 0 ≤ c) (z : ℝ) :
    ConcaveOn ℝ (Set.Icc 0 1) (charged φ l z) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := charged' φ l z) (f'' := charged'' φ l z) (convex_Icc 0 1)
    (fun q _ => (hasDerivAt_charged φ l z q).continuousAt.continuousWithinAt)
    (fun q _ => (hasDerivAt_charged φ l z q).hasDerivWithinAt)
    (fun q _ => (hasDerivAt_charged' φ l z q).hasDerivWithinAt) fun q hq => ?_
  rw [interior_Icc] at hq
  exact charged''_nonpos hφ l hl hq.1.le hq.2.le z

noncomputable def levy {ι κ μ : Type*} (I : Finset ι) (J : Finset κ) (K : Finset μ) (a z : ι → ℝ) (c : ι → List ℝ)
    (b hi lo : κ → ℝ) (d e s : μ → ℝ) (φ : ℝ → ℝ) (q : ℝ) : ℝ :=
  ∑ i ∈ I, a i * charged φ (c i) (z i) q + ∑ j ∈ J, b j * (q * φ (hi j) + (1 - q) * φ (lo j)) +
    ∑ k ∈ K, d k * φ (e k + q * s k)

section Levy

variable {ι κ μ : Type*} {I : Finset ι} {J : Finset κ} {K : Finset μ} {a z : ι → ℝ} {c : ι → List ℝ} {b hi lo : κ → ℝ}
  {d e s : μ → ℝ}

theorem levy_concave (ha : ∀ i ∈ I, 0 ≤ a i) (hc : ∀ i ∈ I, ∀ x ∈ c i, 0 ≤ x) (hd : ∀ k ∈ K, 0 ≤ d k)
    {φ : ℝ → ℝ} (hφ : Chooser φ) : ConcaveOn ℝ (Set.Icc 0 1) (levy I J K a z c b hi lo d e s φ) := by
  have h1 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) fun q => ∑ i ∈ I, a i * charged φ (c i) (z i) q := by
    refine ⟨convex_Icc 0 1, fun x hx y hy α β hα hβ h => ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have := mul_le_mul_of_nonneg_left ((charged_concave hφ.2 (hc i hi) (z i)).2 hx hy hα hβ h) (ha i hi)
    simp only [smul_eq_mul] at this
    linarith
  have h2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) fun q => ∑ j ∈ J, b j * (q * φ (hi j) + (1 - q) * φ (lo j)) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ α β _ _ h => le_of_eq ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : β = 1 - α := by linarith
    subst this; ring
  have h3 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) fun q => ∑ k ∈ K, d k * φ (e k + q * s k) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ α β hα hβ h => ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have := mul_le_mul_of_nonneg_left (hφ.2.2 (Set.mem_univ (e k + x * s k)) (Set.mem_univ (e k + y * s k)) hα hβ h) (hd k hk)
    simp only [smul_eq_mul] at this
    have e1 : α * (e k + x * s k) + β * (e k + y * s k) = e k + (α * x + β * y) * s k := by
      have : β = 1 - α := by linarith
      subst this; ring
    rw [e1] at this
    linarith
  exact (h1.add h2).add h3

theorem levy_no_gap (ha : ∀ i ∈ I, 0 ≤ a i) (hc : ∀ i ∈ I, ∀ x ∈ c i, 0 ≤ x) (hd : ∀ k ∈ K, 0 ≤ d k) {p q r : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hpq : p < q) (hqr : q < r)
    (up : ∀ s' ∈ Set.Icc (0 : ℝ) 1, ¬ Beats (fun (φ : {φ // Chooser φ}) => levy I J K a z c b hi lo d e s φ.1) s' p)
    (ur : ∀ s' ∈ Set.Icc (0 : ℝ) 1, ¬ Beats (fun (φ : {φ // Chooser φ}) => levy I J K a z c b hi lo d e s φ.1) s' r) :
    ∀ s' ∈ Set.Icc (0 : ℝ) 1, ¬ Beats (fun (φ : {φ // Chooser φ}) => levy I J K a z c b hi lo d e s φ.1) s' q :=
  no_gap (fun φ => levy_concave ha hc hd φ.2) hp hr hpq hqr up ur

end Levy

example (φ : ℝ → ℝ) : charged φ [1, 1] 0 (1 / 2) = 1 / 4 * φ 0 + 1 / 2 * φ (-1) + 1 / 4 * φ (-2) := by
  simp only [charged]; norm_num; ring

example {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : ∀ s' ∈ Set.Icc (0 : ℝ) 1, ¬ Beats (fun (φ : {φ // Chooser φ}) =>
    levy {()} {()} (∅ : Finset Unit) (fun _ => 1) (fun _ => 10) (fun _ => [2, 2]) (fun _ => 1) (fun _ => 1) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) φ.1) s' q := by
  refine levy_no_gap (by simp) (by simp) (by simp) (p := 0) (r := 1) (by simp) (by simp) h0 h1 ?_ ?_
  · rintro s ⟨hs0, hs1⟩ ⟨h, φ, hφ⟩
    have := h ⟨id, chooser_id⟩
    simp only [levy, charged, Finset.sum_singleton, Finset.sum_empty, id] at this
    have hs : s = 0 := by nlinarith
    rw [hs] at hφ; exact lt_irrefl _ hφ
  · rintro s ⟨hs0, hs1⟩ ⟨h, φ, hφ⟩
    have := h ⟨fun x => min x 1, chooser_min 1⟩
    simp only [levy, charged, Finset.sum_singleton, Finset.sum_empty] at this
    norm_num at this
    have hs : s = 1 := by linarith
    rw [hs] at hφ; exact lt_irrefl _ hφ

end Lex.NoGap
