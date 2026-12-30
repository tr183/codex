import Lex.UnequalPayers
import Lex.ChooserFacts

namespace Lex.SureAndChance

open Finset Contract FiniteLots

variable {ι κ : Type*} {P : Finset ι} {w x y : ι → ℝ} {lo hi A B : ℝ}

theorem ends_iff (hlh : lo < hi) (hw : ∀ i ∈ P, 0 ≤ w i) (hlo : ∀ i ∈ P, lo ≤ x i) (hhi : ∀ i ∈ P, x i ≤ hi) (mass : A + B = ∑ i ∈ P, w i) :
    (∀ φ, Chooser φ → A * φ lo + B * φ hi ≤ ∑ i ∈ P, w i * φ (x i)) ↔ A * lo + B * hi ≤ ∑ i ∈ P, w i * x i := by
  refine ⟨fun H => H id chooser_id, fun H φ hφ => ?_⟩
  have h1 : (∑ i ∈ P, w i * x i - (∑ i ∈ P, w i) * lo) * (φ hi - φ lo) ≤ (∑ i ∈ P, w i * φ (x i) - (∑ i ∈ P, w i) * φ lo) * (hi - lo) := by
    rw [sum_mul, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib, sum_mul, sum_mul]
    refine sum_le_sum fun i hi' => ?_
    have := mul_le_mul_of_nonneg_left (Chooser.secant_le' hφ (hlo i hi') hlh.le le_rfl (hhi i hi')) (hw i hi')
    linarith
  have h2 := mul_le_mul_of_nonneg_right H (sub_nonneg.2 (hφ.1 hlh.le))
  rw [← mass] at h1
  refine le_of_mul_le_mul_right ?_ (sub_pos.2 hlh)
  nlinarith

theorem ends_rule_iff [DecidableEq ι] (hlh : lo < hi) (hw : ∀ i ∈ P, 0 ≤ w i) (hlo : ∀ i ∈ P, lo ≤ x i) (hhi : ∀ i ∈ P, x i ≤ hi) (mass : A + B = ∑ i ∈ P, w i) :
    (∀ φ, Chooser φ → ∑ i ∈ P, w i * φ (x i) ≤ A * φ lo + B * φ hi) ↔ A ≤ ∑ i ∈ P with x i = lo, w i := by
  have split : ∑ i ∈ P with x i = lo, w i + ∑ i ∈ P with ¬ x i = lo, w i = ∑ i ∈ P, w i := sum_filter_add_sum_filter_not _ _ _
  constructor
  · intro H
    obtain ⟨c, hc, hch, hcx⟩ : ∃ c, lo < c ∧ c ≤ hi ∧ ∀ i ∈ P, ¬ x i = lo → c ≤ x i := by
      rcases (P.filter fun i => ¬ x i = lo).eq_empty_or_nonempty with h0 | h0
      · exact ⟨hi, hlh, le_rfl, fun i hi' h => absurd (mem_filter.2 ⟨hi', h⟩) (by rw [h0]; exact notMem_empty i)⟩
      · obtain ⟨m, hm, hmin⟩ := exists_min_image _ x h0
        exact ⟨x m, lt_of_le_of_ne (hlo m (mem_filter.1 hm).1) (Ne.symm (mem_filter.1 hm).2), hhi m (mem_filter.1 hm).1, fun i hi' h => hmin i (mem_filter.2 ⟨hi', h⟩)⟩
    have h := H _ (chooser_min c)
    rw [← sum_filter_add_sum_filter_not P fun i => x i = lo, sum_congr rfl (g := fun i => w i * lo) fun i hi' => by rw [(mem_filter.1 hi').2, min_eq_left hc.le],
      sum_congr (s₁ := P.filter fun i => ¬ x i = lo) rfl (g := fun i => w i * c) fun i hi' => by rw [min_eq_right (hcx i (mem_filter.1 hi').1 (mem_filter.1 hi').2)],
      ← sum_mul, ← sum_mul, min_eq_left hc.le, min_eq_right hch] at h
    refine le_of_mul_le_mul_right ?_ (sub_pos.2 hc)
    rw [← split] at mass
    obtain rfl : B = _ := eq_sub_of_add_eq' mass
    linarith
  · intro H φ hφ
    have h1 : ∑ i ∈ P, w i * φ (x i) ≤ (∑ i ∈ P with x i = lo, w i) * φ lo + (∑ i ∈ P with ¬ x i = lo, w i) * φ hi := by
      rw [← sum_filter_add_sum_filter_not P fun i => x i = lo, sum_mul, sum_mul]
      refine add_le_add (sum_le_sum fun i hi' => ?_) (sum_le_sum fun i hi' => ?_)
      · rw [(mem_filter.1 hi').2]
      · exact mul_le_mul_of_nonneg_left (hφ.1 (hhi i (mem_filter.1 hi').1)) (hw i (mem_filter.1 hi').1)
    have h2 := mul_nonneg (sub_nonneg.2 H) (sub_nonneg.2 (hφ.1 hlh.le))
    rw [← split] at mass
    obtain rfl : B = _ := eq_sub_of_add_eq' mass
    linarith

theorem producers_iff {S : Finset κ} {π N : κ → ℝ} {p D G d k : ℝ} (hπ : ∀ s ∈ S, 0 ≤ π s) (one : ∑ s ∈ S, π s = 1) (hN : ∀ s ∈ S, 0 ≤ N s ∧ N s ≤ k) (mean : ∑ s ∈ S, π s * N s = p * k)
    (hp : 0 < p) (hp1 : p ≤ 1) (hD : 0 < D) (hG : 0 ≤ G) (hd : 0 ≤ d) :
    (∀ φ, Chooser φ → p * φ (G - D) + (1 - p) * φ G ≤ ∑ s ∈ S, π s * φ (-(d * N s))) ↔ G ≤ p * (D - k * d) := by
  have m : ∑ s ∈ S, π s * -(d * N s) = -(d * (p * k)) := by
    rw [← mean, mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun s _ => by ring
  constructor
  · intro H
    have := H id chooser_id
    simp only [id] at this
    rw [m] at this
    linarith
  · intro H
    have h1 : 0 ≤ D - k * d := nonneg_of_mul_nonneg_right (hG.trans H) hp
    have h2 : k * d ≤ D - G := by nlinarith
    refine (ends_iff (by linarith) hπ (fun s hs => ?_) (fun s hs => ?_) (by rw [one]; ring)).2 (by rw [m]; linarith)
    · nlinarith [mul_le_mul_of_nonneg_left (hN s hs).2 hd]
    · linarith [mul_nonneg hd (hN s hs).1]

private theorem share_mono {φ : ℝ → ℝ} (hφ : Chooser φ) {S t u : ℝ} (h : t ≤ u) (hu : u ≤ S - u) : φ t + φ (S - t) ≤ φ u + φ (S - u) := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · have := Chooser.secant_le' hφ (x₁ := t) (y₁ := u) (x₂ := S - u) (y₂ := S - t) h.le (by linarith) (by linarith) (by linarith)
    have e : S - t - (S - u) = u - t := by ring
    rw [e] at this
    linarith [le_of_mul_le_mul_right this (sub_pos.2 h)]

theorem fixed_sum_iff {π X : ι → ℝ} {S a : ℝ} (hπ : ∀ i ∈ P, 0 ≤ π i) (one : ∑ i ∈ P, π i = 1) (ha : a ≤ S - a) :
    (∀ φ, Chooser φ → ∑ i ∈ P, π i * (φ (X i) + φ (S - X i)) ≤ φ a + φ (S - a)) ↔ ∑ i ∈ P, π i * min (X i) (S - X i) ≤ a := by
  have low : ∀ (φ : ℝ → ℝ) i, φ (X i) + φ (S - X i) = φ (min (X i) (S - X i)) + φ (S - min (X i) (S - X i)) := fun φ i => by
    rcases le_total (X i) (S - X i) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, sub_sub_cancel, add_comm]
  have half : ∀ i, min (X i) (S - X i) ≤ S / 2 := fun i => by
    rcases le_total (X i) (S / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  constructor
  · intro H
    have h := H _ (chooser_min (S / 2))
    rw [sum_congr rfl (g := fun i => π i * min (X i) (S - X i) + π i * (S / 2)) fun i _ => ?_, sum_add_distrib, ← sum_mul, one, min_eq_left (by linarith : a ≤ S / 2), min_eq_right (by linarith : S / 2 ≤ S - a)] at h
    · linarith
    · rw [low fun t => min t (S / 2)]
      rw [min_eq_left (half i), min_eq_right (by linarith [half i] : S / 2 ≤ S - min (X i) (S - X i)), mul_add]
  · intro H φ hφ
    have conc : ConcaveOn ℝ Set.univ fun t => φ t + φ (S - t) := by
      refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
      have h1 := hφ.2.2 (Set.mem_univ s) (Set.mem_univ t) ha hb hab
      have h2 := hφ.2.2 (Set.mem_univ (S - s)) (Set.mem_univ (S - t)) ha hb hab
      simp only [smul_eq_mul] at h1 h2 ⊢
      have e : a * (S - s) + b * (S - t) = S - (a * s + b * t) := by linear_combination S * hab
      rw [e] at h2
      linarith
    have h1 := conc.le_map_sum (t := P) (w := π) (p := fun i => min (X i) (S - X i)) hπ one fun i _ => Set.mem_univ _
    simp only [smul_eq_mul] at h1
    rw [sum_congr rfl fun i _ => by rw [low φ i]]
    exact h1.trans (share_mono hφ H ha)

theorem over_sure_iff {m : ℝ} (hw : ∀ i ∈ P, 0 < w i) : Weak P w y (fun _ => m) ↔ ∀ i ∈ P, m ≤ y i := by
  refine ⟨fun H i hi => ?_, fun H φ hφ => sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ.1 (H i hi)) (hw i hi).le⟩
  by_contra hlt
  have h1 := H _ (chooser_min m)
  have h2 : ∑ j ∈ P, w j * min (y j) m < ∑ j ∈ P, w j * min m m :=
    sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (by rw [min_self]; exact min_le_right _ _) (hw j hj).le) ⟨i, hi, mul_lt_mul_of_pos_left (by rw [min_self]; exact (min_le_left _ _).trans_lt (not_le.1 hlt)) (hw i hi)⟩
  linarith

theorem turn_iff [Fintype ι] [DecidableEq ι] {X Y k n : ℝ} (hn : (Fintype.card ι : ℝ) = n) (a b : ι) (hab : b ≠ a) (hXY : Y < X) :
    (Weak univ (fun _ : ι => (1 : ℝ)) (fun _ => Y + (X - Y) / n - k) (fun i => if i = a then X else Y) ↔ k ≤ 0) ∧
      (Weak univ (fun _ : ι => (1 : ℝ)) (fun i => if i = a then X else Y) (fun _ => Y + (X - Y) / n - k) ↔ (X - Y) / n ≤ k) := by
  have hn0 : 0 < n := by rw [← hn]; exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  have hs : ∑ i : ι, (1 : ℝ) * (if i = a then X else Y) = X - Y + n * Y := by
    rw [sum_congr rfl (g := fun i => (if i = a then X - Y else 0) + Y) fun i _ => by split_ifs <;> ring, sum_add_distrib, sum_ite_eq' univ a, sum_const, card_univ, nsmul_eq_mul, hn]
    simp
  constructor
  · rw [OneHarm.level_weak_iff fun _ _ => zero_le_one, hs]
    simp only [sum_const, card_univ, nsmul_eq_mul, hn, mul_one]
    have e : (Y + (X - Y) / n - k) * n = X - Y + n * Y - n * k := by field_simp; ring
    rw [e]
    exact ⟨fun h => by by_contra hk; nlinarith [mul_pos hn0 (not_le.1 hk)], fun h => by nlinarith⟩
  · rw [over_sure_iff fun _ _ => one_pos]
    constructor
    · intro H
      have := H b (mem_univ _)
      rw [ite_eq_right hab] at this
      linarith
    · intro H i _
      split_ifs <;> linarith

private theorem shift {φ : ℝ → ℝ} (hφ : Chooser φ) (c : ℝ) : Chooser fun t => φ (c + t) := by
  refine ⟨fun a b h => hφ.1 (by linarith), convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
  have h := hφ.2.2 (Set.mem_univ (c + s)) (Set.mem_univ (c + t)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have e : a * (c + s) + b * (c + t) = c + (a * s + b * t) := by linear_combination c * hab
  rwa [e] at h

theorem given_each_weak {O : Finset κ} {u z : κ → ℝ} {v X Y : κ → ι → ℝ} (hu : ∀ b ∈ O, 0 ≤ u b) (each : ∀ b ∈ O, Weak P (v b) (X b) (Y b)) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ b ∈ O, u b * ∑ i ∈ P, v b i * φ (z b + Y b i) ≤ ∑ b ∈ O, u b * ∑ i ∈ P, v b i * φ (z b + X b i) :=
  sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (each b hb _ (shift hφ (z b))) (hu b hb)

theorem independent_weak {O : Finset κ} {u z : κ → ℝ} (hu : ∀ b ∈ O, 0 ≤ u b) (H : Weak P w x y) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ b ∈ O, u b * ∑ i ∈ P, w i * φ (z b + y i) ≤ ∑ b ∈ O, u b * ∑ i ∈ P, w i * φ (z b + x i) :=
  given_each_weak (v := fun _ => w) (X := fun _ => x) (Y := fun _ => y) hu (fun _ _ => H) hφ

def draws (P : Finset ι) (w x : ι → ℝ) (φ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => φ t
  | n + 1, t => ∑ i ∈ P, w i * draws P w x φ n (t + x i)

theorem draws_chooser (hw : ∀ i ∈ P, 0 ≤ w i) {φ : ℝ → ℝ} (hφ : Chooser φ) : ∀ n, Chooser (draws P w x φ n)
  | 0 => hφ
  | n + 1 => by
    have ih : Chooser (draws P w x φ n) := draws_chooser hw hφ n
    refine ⟨fun s t h => sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ih.1 (by linarith)) (hw i hi), convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
    simp only [draws, smul_eq_mul, mul_sum]
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have h := ih.2.2 (Set.mem_univ (s + x i)) (Set.mem_univ (t + x i)) ha hb hab
    simp only [smul_eq_mul] at h
    have e : a * (s + x i) + b * (t + x i) = a * s + b * t + x i := by linear_combination x i * hab
    rw [e] at h
    calc _ = w i * (a * draws P w x φ n (s + x i) + b * draws P w x φ n (t + x i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (hw i hi)

theorem many_times_weak (hw : ∀ i ∈ P, 0 ≤ w i) (H : Weak P w x y) {φ : ℝ → ℝ} (hφ : Chooser φ) : ∀ n t, draws P w y φ n t ≤ draws P w x φ n t
  | 0, _ => le_rfl
  | n + 1, t => by
    calc draws P w y φ (n + 1) t ≤ ∑ i ∈ P, w i * draws P w x φ n (t + y i) := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (many_times_weak hw H hφ n _) (hw i hi)
      _ ≤ _ := H _ (shift (draws_chooser hw hφ n) t)

theorem lot_of_beaten {K : Finset κ} {t : κ → ℝ} {Y : κ → ι → ℝ} (ht : ∀ k ∈ K, 0 ≤ t k) (one : ∑ k ∈ K, t k = 1) (each : ∀ k ∈ K, Weak P w x (Y k)) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ k ∈ K, t k * ∑ i ∈ P, w i * φ (Y k i) ≤ ∑ i ∈ P, w i * φ (x i) := by
  calc _ ≤ ∑ k ∈ K, t k * ∑ i ∈ P, w i * φ (x i) := sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (each k hk φ hφ) (ht k hk)
    _ = _ := by rw [← sum_mul, one, one_mul]

theorem lots_split {s t : ℝ} (hst : s < t) (h1 : ¬ Weak P w x y) (h2 : ¬ Weak P w y x) :
    (¬ ∀ φ, Chooser φ → s * ∑ i ∈ P, w i * φ (x i) + (1 - s) * ∑ i ∈ P, w i * φ (y i) ≤ t * ∑ i ∈ P, w i * φ (x i) + (1 - t) * ∑ i ∈ P, w i * φ (y i)) ∧
      ¬ ∀ φ, Chooser φ → t * ∑ i ∈ P, w i * φ (x i) + (1 - t) * ∑ i ∈ P, w i * φ (y i) ≤ s * ∑ i ∈ P, w i * φ (x i) + (1 - s) * ∑ i ∈ P, w i * φ (y i) := by
  constructor
  · refine fun H => h1 fun φ hφ => ?_
    have := H φ hφ
    exact le_of_mul_le_mul_left (by linarith : (t - s) * _ ≤ (t - s) * _) (sub_pos.2 hst)
  · refine fun H => h2 fun φ hφ => ?_
    have := H φ hφ
    exact le_of_mul_le_mul_left (by linarith : (t - s) * _ ≤ (t - s) * _) (sub_pos.2 hst)

theorem lot_prefers_iff {t : ℝ} (ht : 0 < t) :
    (∀ φ, Chooser φ → ∑ i ∈ P, w i * φ (x i) ≤ (1 - t) * ∑ i ∈ P, w i * φ (x i) + t * ∑ i ∈ P, w i * φ (y i)) ↔ Weak P w y x :=
  forall₂_congr fun _ _ => ⟨fun h => le_of_mul_le_mul_left (by linarith) ht, fun h => by linarith [mul_le_mul_of_nonneg_left h ht.le]⟩

theorem exposure_refused {π L : ι → ℝ} {s r g m : ℝ} (hπ : ∀ i ∈ P, 0 ≤ π i) (one : ∑ i ∈ P, π i = 1) (mean : ∑ i ∈ P, π i * L i = m) (hg : 0 ≤ g) (hgm : g ≤ m) (hr : s - m ≤ r) :
    ∀ φ, Chooser φ → ∑ i ∈ P, π i * φ (s - L i) + φ (r + g) ≤ φ s + φ r := by
  intro φ hφ
  have h1 := hφ.2.le_map_sum (t := P) (w := π) (p := fun i => s - L i) hπ one fun i _ => Set.mem_univ _
  simp only [smul_eq_mul, mul_sub, sum_sub_distrib, ← sum_mul, one, one_mul, mean] at h1
  have h2 : φ (r + g) - φ r ≤ φ s - φ (s - m) := by
    rcases (hg.trans hgm).eq_or_lt with h | h
    · have : g = 0 := le_antisymm (h ▸ hgm) hg
      simp [this, ← h]
    · have := Chooser.secant_le' hφ (x₁ := s - m) (y₁ := s) (x₂ := r) (y₂ := r + m) (by linarith) (by linarith) hr (by linarith)
      have e1 : r + m - r = m := by ring
      have e2 : s - (s - m) = m := by ring
      rw [e1, e2] at this
      linarith [le_of_mul_le_mul_right this h, hφ.1 (show r + g ≤ r + m by linarith)]
  linarith

section Example

example : ∀ φ, Chooser φ → 1 / 2 * φ (-3) + 1 / 2 * φ 0 ≤ ∑ i : Fin 4, (![1 / 8, 3 / 8, 3 / 8, 1 / 8] : Fin 4 → ℝ) i * φ ((![0, -1, -2, -3] : Fin 4 → ℝ) i) :=
  (ends_iff (by norm_num) (fun i _ => by fin_cases i <;> norm_num) (fun i _ => by fin_cases i <;> norm_num) (fun i _ => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_four])).2 (by norm_num [Fin.sum_univ_four])

example : ∀ φ, Chooser φ → 1 / 4 * φ (1 / 2 - 10) + (1 - 1 / 4) * φ (1 / 2) ≤ ∑ s : Fin 3, (![9 / 16, 6 / 16, 1 / 16] : Fin 3 → ℝ) s * φ (-(4 * (![0, 1, 2] : Fin 3 → ℝ) s)) :=
  (producers_iff (k := 2) (fun i _ => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_three]) (fun i _ => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_three]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2 (by norm_num)

example : ∀ φ, Chooser φ → ∑ i : Fin 2, (1 / 2 : ℝ) * (φ (![1, 5] i) + φ (10 - ![1, 5] i)) ≤ φ 3 + φ (10 - 3) :=
  (fixed_sum_iff (fun _ _ => by norm_num) (by norm_num) (by norm_num)).2 (by norm_num [Fin.sum_univ_two, min_def])

example : ¬ Weak univ (fun _ : Fin 3 => (1 : ℝ)) (fun _ => 3 + (9 - 3) / 3 - 1) (fun i => if i = 0 then 9 else 3) ∧ ¬ Weak univ (fun _ : Fin 3 => (1 : ℝ)) (fun i => if i = 0 then 9 else 3) (fun _ => 3 + (9 - 3) / 3 - 1) := by
  have h := turn_iff (ι := Fin 3) (X := 9) (Y := 3) (k := 1) (n := 3) (by simp) 0 1 (by decide) (by norm_num)
  exact ⟨fun h' => absurd (h.1.1 h') (by norm_num), fun h' => absurd (h.2.1 h') (by norm_num)⟩

example {φ : ℝ → ℝ} (hφ : Chooser φ) : draws (univ : Finset (Fin 2)) (fun _ => 1 / 2) ![0, 4] φ 10 0 ≤ draws (univ : Finset (Fin 2)) (fun _ => 1 / 2) (fun _ => 2) φ 10 0 :=
  many_times_weak (fun _ _ => by norm_num) ((OneHarm.level_weak_iff fun _ _ => by norm_num).2 (by norm_num [Fin.sum_univ_two])) hφ 10 0

example : ∀ φ, Chooser φ → ∑ i : Fin 2, (1 / 2 : ℝ) * φ (10 - ![0, 6] i) + φ (8 + 2) ≤ φ 10 + φ 8 :=
  exposure_refused (m := 3) (fun _ _ => by norm_num) (by norm_num) (by norm_num [Fin.sum_univ_two]) (by norm_num) (by norm_num) (by norm_num)

end Example

end Lex.SureAndChance
