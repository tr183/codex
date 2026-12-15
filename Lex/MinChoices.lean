import Mathlib

open Finset

namespace Lex
namespace MinChoices

def VerdictConst {α : Type*} (V : α → Prop) (S : Set α) : Prop := ∀ x ∈ S, ∀ y ∈ S, (V x ↔ V y)

theorem pick_harmless {α : Type*} {V : α → Prop} {S : Set α} (h : VerdictConst V S) {x y : α} (hx : x ∈ S)
    (hy : y ∈ S) : V x ↔ V y := h x hx y hy

theorem band_decides_iff {a b p : ℝ} (hab : a ≤ b) :
    VerdictConst (fun x : ℝ => x < p) (Set.Icc a b) ↔ (b < p ∨ p ≤ a) := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    obtain ⟨h1, h2⟩ := hc
    have := (h a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩).1 h2
    linarith
  · rintro (h | h) x hx y hy
    · exact ⟨fun _ => lt_of_le_of_lt hy.2 h, fun _ => lt_of_le_of_lt hx.2 h⟩
    · exact ⟨fun hx' => absurd hx' (not_lt.2 (le_trans h hx.1)),
        fun hy' => absurd hy' (not_lt.2 (le_trans h hy.1))⟩

theorem band_splits_of_mem {a b p : ℝ} (h1 : a < p) (h2 : p ≤ b) :
    (∃ x ∈ Set.Icc a b, x < p) ∧ ∃ x ∈ Set.Icc a b, ¬ x < p :=
  ⟨⟨a, ⟨le_rfl, (h1.trans_le h2).le⟩, h1⟩, ⟨b, ⟨(h1.trans_le h2).le, le_rfl⟩, not_lt.2 h2⟩⟩

section Grades

variable {L : Type*}

def argmaxOn (g : L → ℝ) (M : Finset L) : Set L := {x | x ∈ M ∧ ∀ y ∈ M, g y ≤ g x}

def VeilGrade (J : L → Prop) (g : L → ℝ) : Prop := ∀ x, (J x → g x = 0) ∧ (¬ J x → g x < 0)

theorem argmax_veilGrade {J : L → Prop} {g : L → ℝ} (hg : VeilGrade J g) {M : Finset L} (hM : ∃ x ∈ M, J x) :
    argmaxOn g M = {x | x ∈ M ∧ J x} := by
  obtain ⟨x0, hx0, hJ0⟩ := hM
  ext x
  simp only [argmaxOn, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, ?_⟩
    by_contra hn
    have h1 := (hg x).2 hn
    have h2 := hmax x0 hx0
    rw [(hg x0).1 hJ0] at h2
    linarith
  · rintro ⟨hx, hJ⟩
    refine ⟨hx, fun y _ => ?_⟩
    rw [(hg x).1 hJ]
    by_cases hy : J y
    · rw [(hg y).1 hy]
    · exact ((hg y).2 hy).le

theorem veilGrade_choice_indep {J : L → Prop} {g₁ g₂ : L → ℝ} (h₁ : VeilGrade J g₁) (h₂ : VeilGrade J g₂)
    {M : Finset L} (hM : ∃ x ∈ M, J x) : argmaxOn g₁ M = argmaxOn g₂ M := by
  rw [argmax_veilGrade h₁ hM, argmax_veilGrade h₂ hM]

theorem lex_indep {J : L → Prop} {g₁ g₂ : L → ℝ} (h₁ : VeilGrade J g₁) (h₂ : VeilGrade J g₂) {M : Finset L}
    (hM : ∃ x ∈ M, J x) (K : Set L → Set L) : K (argmaxOn g₁ M) = K (argmaxOn g₂ M) := by
  rw [veilGrade_choice_indep h₁ h₂ hM]

def countGrade (F : Finset L) (Sup : L → L → Prop) [DecidableRel Sup] (x : L) : ℝ :=
  -((F.filter (fun y => Sup y x)).card : ℝ)

theorem countGrade_veil (F : Finset L) (Sup : L → L → Prop) [DecidableRel Sup] :
    VeilGrade (fun x => ∀ y ∈ F, ¬ Sup y x) (countGrade F Sup) := by
  intro x
  constructor
  · intro hJ
    have : F.filter (fun y => Sup y x) = ∅ := Finset.filter_eq_empty_iff.2 hJ
    simp [countGrade, this]
  · intro hJ
    push_neg at hJ
    obtain ⟨y, hy, hs⟩ := hJ
    have hc : 0 < (F.filter (fun y => Sup y x)).card := Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hy, hs⟩⟩
    have : (0 : ℝ) < (F.filter (fun y => Sup y x)).card := by exact_mod_cast hc
    simp only [countGrade]
    linarith

noncomputable def indicatorGrade (J : L → Prop) (x : L) : ℝ := by
  classical exact if J x then 0 else -1

theorem indicatorGrade_veil (J : L → Prop) : VeilGrade J (indicatorGrade J) := by
  intro x
  classical
  constructor
  · intro h; simp [indicatorGrade, h]
  · intro h; simp [indicatorGrade, h]

theorem b469_harmless (F : Finset L) (Sup : L → L → Prop) [DecidableRel Sup] {M : Finset L}
    (hM : ∃ x ∈ M, ∀ y ∈ F, ¬ Sup y x) :
    argmaxOn (countGrade F Sup) M = argmaxOn (indicatorGrade (fun x => ∀ y ∈ F, ¬ Sup y x)) M :=
  veilGrade_choice_indep (countGrade_veil F Sup) (indicatorGrade_veil _) hM

theorem countGrade_strict (F : Finset L) (Sup : L → L → Prop) [DecidableRel Sup]
    (htr : ∀ a b c, Sup a b → Sup b c → Sup a c) (hirr : ∀ a, ¬ Sup a a) {x y : L} (hy : y ∈ F)
    (hxy : Sup y x) : countGrade F Sup x < countGrade F Sup y := by
  have hsub : F.filter (fun z => Sup z y) ⊂ F.filter (fun z => Sup z x) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨y, Finset.mem_filter.2 ⟨hy, hxy⟩, fun h => hirr y (Finset.mem_filter.1 h).2⟩
    · intro z hz
      have := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨this.1, htr z y x this.2 hxy⟩
  have h1 := Finset.card_lt_card hsub
  have : ((F.filter (fun z => Sup z y)).card : ℝ) < (F.filter (fun z => Sup z x)).card := by exact_mod_cast h1
  simp only [countGrade]
  linarith

theorem argmax_undominated {g : L → ℝ} {Sup : L → L → Prop} (hs : ∀ x y, Sup y x → g x < g y) {M : Finset L}
    {x : L} (hx : x ∈ argmaxOn g M) : ∀ y ∈ M, ¬ Sup y x := fun y hy hsup => by
  have h1 := hx.2 y hy
  have h2 := hs x y hsup
  linarith

end Grades

theorem rescale_le_iff {c x y : ℝ} (hc : 0 < c) : c * x ≤ c * y ↔ x ≤ y := by
  constructor
  · intro h
    by_contra h'
    push_neg at h'
    have := mul_lt_mul_of_pos_left h' hc
    linarith
  · intro h
    exact mul_le_mul_of_nonneg_left h hc.le

theorem threshold_unit_free {c G Lo lam : ℝ} (hc : 0 < c) : lam * (c * Lo) < c * G ↔ lam * Lo < G := by
  constructor
  · intro h
    by_contra h'
    push_neg at h'
    have := mul_le_mul_of_nonneg_left h' hc.le
    nlinarith
  · intro h
    have := mul_lt_mul_of_pos_left h hc
    nlinarith

def V (f : ℕ → ℝ) (N : ℕ) : ℝ := ∑ t ∈ range N, f t

def Crossing (f : ℕ → ℝ) (T : ℕ) : Prop := (∀ t < T, 0 ≤ f t) ∧ ∀ t, T ≤ t → f t ≤ 0

def StrictCrossing (f : ℕ → ℝ) (T : ℕ) : Prop := (∀ t < T, 0 < f t) ∧ ∀ t, T ≤ t → f t < 0

def coarse (f : ℕ → ℝ) (k : ℕ) (t : ℕ) : ℝ := ∑ j ∈ range k, f (k * t + j)

theorem V_coarse (f : ℕ → ℝ) (k N : ℕ) : V (coarse f k) N = V f (k * N) := by
  induction N with
  | zero => simp [V]
  | succ n ih =>
    unfold V at *
    rw [Finset.sum_range_succ, ih, mul_add_one, Finset.sum_range_add]
    rfl

theorem V_le_crossing {f : ℕ → ℝ} {T : ℕ} (h : Crossing f T) (N : ℕ) : V f N ≤ V f T := by
  unfold V
  rcases le_total N T with hNT | hTN
  · rw [← Finset.sum_range_add_sum_Ico f hNT]
    have : 0 ≤ ∑ t ∈ Ico N T, f t := Finset.sum_nonneg fun t ht => h.1 t (Finset.mem_Ico.1 ht).2
    linarith
  · rw [← Finset.sum_range_add_sum_Ico f hTN]
    have : ∑ t ∈ Ico T N, f t ≤ 0 := Finset.sum_nonpos fun t ht => h.2 t (Finset.mem_Ico.1 ht).1
    linarith

theorem V_lt_strictCrossing {f : ℕ → ℝ} {T : ℕ} (h : StrictCrossing f T) {M : ℕ} (hM : M ≠ T) :
    V f M < V f T := by
  unfold V
  rcases lt_or_gt_of_ne hM with hlt | hgt
  · rw [← Finset.sum_range_add_sum_Ico f hlt.le]
    have : 0 < ∑ t ∈ Ico M T, f t :=
      Finset.sum_pos (fun t ht => h.1 t (Finset.mem_Ico.1 ht).2) (Finset.nonempty_Ico.2 hlt)
    linarith
  · rw [← Finset.sum_range_add_sum_Ico f hgt.le]
    have : 0 < ∑ t ∈ Ico T M, (-f t) :=
      Finset.sum_pos (fun t ht => neg_pos.2 (h.2 t (Finset.mem_Ico.1 ht).1)) (Finset.nonempty_Ico.2 hgt)
    rw [Finset.sum_neg_distrib] at this
    linarith

theorem fine_beats_coarse {f : ℕ → ℝ} {T : ℕ} (h : Crossing f T) (k N : ℕ) : V (coarse f k) N ≤ V f T := by
  rw [V_coarse]
  exact V_le_crossing h _

theorem coarse_loses {f : ℕ → ℝ} {T : ℕ} (h : StrictCrossing f T) {k N : ℕ} (hne : k * N ≠ T) :
    V (coarse f k) N < V f T := by
  rw [V_coarse]
  exact V_lt_strictCrossing h hne

theorem coarse_loses_of_not_dvd {f : ℕ → ℝ} {T k : ℕ} (h : StrictCrossing f T) (hk : ¬ k ∣ T) (N : ℕ) :
    V (coarse f k) N < V f T :=
  coarse_loses h fun he => hk ⟨N, he.symm⟩

example {f : ℕ → ℝ} (h : StrictCrossing f 27) (N : ℕ) : V (coarse f 12) N < V f 27 :=
  coarse_loses_of_not_dvd h (by decide) N

theorem award_band_iff {lo hi m A : ℝ} (hm : 0 ≤ m) (hlh : lo ≤ hi) :
    (∀ κ ∈ Set.Icc lo hi, κ * m ≤ A) ↔ hi * m ≤ A := by
  constructor
  · intro h
    exact h hi ⟨hlh, le_rfl⟩
  · intro h κ hκ
    exact le_trans (mul_le_mul_of_nonneg_right hκ.2 hm) h

theorem award_band_least {lo hi m : ℝ} (hm : 0 ≤ m) (hlh : lo ≤ hi) :
    (∀ κ ∈ Set.Icc lo hi, κ * m ≤ hi * m) ∧ ∀ A, (∀ κ ∈ Set.Icc lo hi, κ * m ≤ A) → hi * m ≤ A :=
  ⟨(award_band_iff hm hlh).2 le_rfl, fun _ hA => (award_band_iff hm hlh).1 hA⟩

def omega (lam s : ℝ) : ℝ := lam - (1 - s) * 1

theorem omega_def (lam s : ℝ) : omega lam s = lam - 1 + s := by unfold omega; ring

theorem omega_band {lam s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : omega lam s ∈ Set.Icc (lam - 1) lam := by
  rw [omega_def]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

theorem omega_ends (lam : ℝ) : omega lam 0 = lam - 1 ∧ omega lam 1 = lam := by
  constructor <;> (rw [omega_def]; ring)

theorem const_position_rank {ι : Type*} (S : Finset ι) (w u u' : ι → ℝ) (w₀ c : ℝ) :
    (w₀ * c + ∑ i ∈ S, w i * u i ≤ w₀ * c + ∑ i ∈ S, w i * u' i) ↔
      (∑ i ∈ S, w i * u i ≤ ∑ i ∈ S, w i * u' i) := by
  constructor <;> intro h <;> linarith

theorem const_position_rank_scaled {ι : Type*} (S : Finset ι) (w u u' : ι → ℝ) (w₀ c α : ℝ) (hα : 0 < α) :
    (w₀ * c + ∑ i ∈ S, (α * w i) * u i ≤ w₀ * c + ∑ i ∈ S, (α * w i) * u' i) ↔
      (∑ i ∈ S, w i * u i ≤ ∑ i ∈ S, w i * u' i) := by
  rw [const_position_rank]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact rescale_le_iff hα

theorem screen_best {ι : Type*} (U S : Finset ι) (g : ι → ℝ) (hS : S ⊆ U) :
    ∑ i ∈ S, g i ≤ ∑ i ∈ U.filter (fun i => 0 < g i), g i := by
  classical
  have h1 : ∑ i ∈ S, g i ≤ ∑ i ∈ S.filter (fun i => 0 < g i), g i := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i => 0 < g i)]
    have : ∑ i ∈ S.filter (fun i => ¬ 0 < g i), g i ≤ 0 :=
      Finset.sum_nonpos fun i hi => not_lt.1 (Finset.mem_filter.1 hi).2
    linarith
  have h2 : ∑ i ∈ S.filter (fun i => 0 < g i), g i ≤ ∑ i ∈ U.filter (fun i => 0 < g i), g i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hS)
      (fun i hi _ => (Finset.mem_filter.1 hi).2.le)
  linarith

theorem screen_strict {ι : Type*} (U S : Finset ι) (g : ι → ℝ) (hS : S ⊆ U) {j : ι} (hj : j ∈ U)
    (hpos : 0 < g j) (hnj : j ∉ S) : ∑ i ∈ S, g i < ∑ i ∈ U.filter (fun i => 0 < g i), g i := by
  classical
  have h1 : ∑ i ∈ S, g i ≤ ∑ i ∈ S.filter (fun i => 0 < g i), g i := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i => 0 < g i)]
    have : ∑ i ∈ S.filter (fun i => ¬ 0 < g i), g i ≤ 0 :=
      Finset.sum_nonpos fun i hi => not_lt.1 (Finset.mem_filter.1 hi).2
    linarith
  have h2 : ∑ i ∈ S.filter (fun i => 0 < g i), g i < ∑ i ∈ U.filter (fun i => 0 < g i), g i :=
    Finset.sum_lt_sum_of_subset (Finset.filter_subset_filter _ hS) (Finset.mem_filter.2 ⟨hj, hpos⟩)
      (fun h => hnj (Finset.mem_filter.1 h).1) hpos (fun i hi _ => (Finset.mem_filter.1 hi).2.le)
  linarith

end MinChoices
end Lex
