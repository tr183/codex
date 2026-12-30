import Lex.FiniteLots

namespace Lex.TiedMedians

open Finset FiniteLots

variable {ι : Type*} [Fintype ι] {w a b : ι → ℝ} {D x y : ℝ}

def wt (w : ι → ℝ) : ι ⊕ ι → ℝ := Sum.elim w w

def at' (a b : ι → ℝ) (x : ℝ) : ι ⊕ ι → ℝ := Sum.elim (fun i => a i - x) fun i => b i + x

noncomputable def alike (a b : ι → ℝ) (i : ι) : ℝ := (a i - b i) / 2

noncomputable def clip (D z : ℝ) : ℝ := max 0 (min D z)

private theorem caps_iff : (∀ k, ∑ i, wt w i * min (at' a b x i) k ≤ ∑ i, wt w i * min (at' a b y i) k) ↔
    ∀ k, 0 ≤ ∑ i, w i * (min (a i - y) k + min (b i + y) k - min (a i - x) k - min (b i + x) k) := by
  refine forall_congr' fun k => ?_
  simp only [Fintype.sum_sum_type, wt, at', Sum.elim_inl, Sum.elim_inr, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  constructor <;> intro h <;> linarith

private theorem right_better [Nonempty ι] (hw : ∀ i, 0 < w i) (h : x < y) (hy : ∀ i, y ≤ alike a b i) :
    Sup univ (wt w) (at' a b y) (at' a b x) := by
  have pair : ∀ i k, min (a i - x) k + min (b i + x) k ≤ min (a i - y) k + min (b i + y) k := fun i k => by
    have : y ≤ (a i - b i) / 2 := hy i
    rcases le_total k (b i + y) with h1 | h1
    · rw [min_eq_right h1, min_eq_right (show k ≤ a i - y by linarith)]
      linarith [min_le_right (a i - x) k, min_le_right (b i + x) k]
    · rw [min_eq_left h1, min_eq_left (show b i + x ≤ k by linarith)]
      rcases le_total k (a i - y) with h2 | h2
      · rw [min_eq_right h2]; linarith [min_le_right (a i - x) k]
      · rw [min_eq_left h2]; linarith [min_le_left (a i - x) k]
  rw [sup_iff_caps, caps_iff]
  refine ⟨fun k => sum_nonneg fun i _ => mul_nonneg (hw i).le (by linarith [pair i k]), ?_⟩
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine ⟨b j + y, ?_⟩
  have : 0 < ∑ i, w i * (min (a i - y) (b j + y) + min (b i + y) (b j + y) - min (a i - x) (b j + y) - min (b i + x) (b j + y)) := by
    refine sum_pos' (fun i _ => mul_nonneg (hw i).le (by linarith [pair i (b j + y)])) ⟨j, mem_univ j, mul_pos (hw j) ?_⟩
    have : y ≤ (a j - b j) / 2 := hy j
    rw [min_eq_right (show b j + y ≤ a j - y by linarith), min_self, min_eq_right (show b j + y ≤ a j - x by linarith),
      min_eq_left (show b j + x ≤ b j + y by linarith)]
    linarith
  simp only [Fintype.sum_sum_type, wt, at', Sum.elim_inl, Sum.elim_inr]
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at this
  linarith

private theorem sup_swap : Sup univ (wt w) (at' a b y) (at' a b x) ↔ Sup univ (wt w) (at' b a (-y)) (at' b a (-x)) := by
  have e : ∀ (f : ℝ → ℝ) z, ∑ i, wt w i * f (at' a b z i) = ∑ i, wt w i * f (at' b a (-z) i) := fun f z => by
    simp only [Fintype.sum_sum_type, wt, at', Sum.elim_inl, Sum.elim_inr, sub_eq_add_neg, neg_neg]; ring
  simp only [Sup, Weak, e]

private theorem right_not_weak (hw : ∀ i, 0 < w i) (hab : Monovary a b) {i : ι} (hi : alike a b i ≤ x) (h : x < y) :
    ¬ Weak univ (wt w) (at' a b y) (at' a b x) := by
  rw [weak_iff_caps, caps_iff]
  intro H
  have hi : (a i - b i) / 2 ≤ x := hi
  have key : ∑ j, w j * (min (a j - y) (a i - x) + min (b j + y) (a i - x) - min (a j - x) (a i - x) - min (b j + x) (a i - x)) < 0 := by
    have term : ∀ j, min (a j - y) (a i - x) + min (b j + y) (a i - x) - min (a j - x) (a i - x) - min (b j + x) (a i - x) ≤ 0 := fun j => by
      rcases le_or_gt (a j) (a i) with hj | hj
      · rw [min_eq_left (show a j - y ≤ a i - x by linarith), min_eq_left (show a j - x ≤ a i - x by linarith)]
        rcases le_total (b j + x) (a i - x) with h1 | h1
        · rw [min_eq_left h1]; linarith [min_le_left (b j + y) (a i - x)]
        · rw [min_eq_right h1]; linarith [min_le_right (b j + y) (a i - x)]
      · have hb : b i ≤ b j := by
          by_contra hn
          exact absurd (hab (not_le.1 hn)) (not_le.2 hj)
        rw [min_eq_right (show a i - x ≤ b j + y by linarith), min_eq_right (show a i - x ≤ b j + x by linarith),
          min_eq_right (show a i - x ≤ a j - x by linarith)]
        linarith [min_le_right (a j - y) (a i - x)]
    refine sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j).le (term j)) ⟨i, mem_univ i, mul_neg_of_pos_of_neg (hw i) ?_⟩
    rw [min_self, min_eq_left (show a i - y ≤ a i - x by linarith), min_eq_right (show a i - x ≤ b i + y by linarith),
      min_eq_right (show a i - x ≤ b i + x by linarith)]
    linarith
  exact absurd (H (a i - x)) (not_le.2 key)

omit [Fintype ι] in
private theorem alike_swap (i : ι) : alike b a i = -alike a b i := by simp only [alike]; ring

theorem left_iff [Nonempty ι] (hw : ∀ i, 0 < w i) (hab : Monovary a b) (hx : x ∈ Set.Icc 0 D) :
    (¬ ∃ y ∈ Set.Icc 0 D, Sup univ (wt w) (at' a b y) (at' a b x)) ↔
      (∃ i, clip D (alike a b i) ≤ x) ∧ ∃ i, x ≤ clip D (alike a b i) := by
  obtain ⟨h0, hD⟩ := hx
  constructor
  · intro h
    constructor
    · by_contra hn
      simp only [not_exists, not_le, clip, lt_max_iff, lt_min_iff] at hn
      have hn : ∀ i, x < D ∧ x < alike a b i := fun i => (hn i).resolve_left (not_lt.2 h0)
      obtain ⟨j, -, hj⟩ := exists_min_image univ (alike a b) univ_nonempty
      exact h ⟨min D (alike a b j), ⟨le_min (h0.trans hD) (h0.trans (hn j).2.le), min_le_left _ _⟩,
        right_better hw (lt_min (hn j).1 (hn j).2) fun i => (min_le_right _ _).trans (hj i (mem_univ i))⟩
    · by_contra hn
      simp only [not_exists, not_le, clip, max_lt_iff, min_lt_iff] at hn
      have hn : ∀ i, 0 < x ∧ alike a b i < x := fun i => ⟨(hn i).1, (hn i).2.resolve_left (not_lt.2 hD)⟩
      obtain ⟨j, -, hj⟩ := exists_max_image univ (alike a b) univ_nonempty
      refine h ⟨max 0 (alike a b j), ⟨le_max_left _ _, max_le (h0.trans hD) ((hn j).2.le.trans hD)⟩, sup_swap.2 ?_⟩
      refine right_better hw (neg_lt_neg (max_lt (hn j).1 (hn j).2)) fun i => ?_
      rw [alike_swap (a := a) (b := b) i]
      exact neg_le_neg ((hj i (mem_univ i)).trans (le_max_right _ _))
  · rintro ⟨⟨i, hi⟩, j, hj⟩ ⟨y, ⟨hy0, hyD⟩, hs⟩
    rcases lt_trichotomy x y with h | rfl | h
    · refine right_not_weak hw hab (i := i) ?_ h hs.1
      rcases min_le_iff.1 ((le_max_right 0 (min D (alike a b i))).trans hi) with e | e
      · exact absurd e (not_le.2 (h.trans_le hyD))
      · exact e
    · exact not_sup_self hs
    · refine right_not_weak (a := b) (b := a) hw hab.symm (i := j) ?_ (neg_lt_neg h) (sup_swap.1 hs).1
      rw [alike_swap (a := a) (b := b) j]
      refine neg_le_neg ?_
      rcases le_max_iff.1 hj with h1 | h1
      · exact absurd h1 (not_le.2 (hy0.trans_lt h))
      · exact h1.trans (min_le_right _ _)

theorem justified_iff {W : World} {C : Contract W} [Nonempty ι] (hw : ∀ i, 0 < w i) (hab : Monovary a b) (pt : C.Law → ℝ)
    (into : ∀ l ∈ C.feasible, pt l ∈ Set.Icc 0 D) (onto : ∀ y ∈ Set.Icc 0 D, ∃ l ∈ C.feasible, pt l = y)
    (lots : ∀ l l', OnLots C (C.welfare l) (C.welfare l') univ (wt w) (at' a b (pt l)) (at' a b (pt l'))) {l : C.Law} (hl : l ∈ C.feasible) :
    C.Justified l ↔ (∃ i, clip D (alike a b i) ≤ pt l) ∧ ∃ i, pt l ≤ clip D (alike a b i) := by
  rw [← left_iff hw hab (into l hl), Contract.Justified]
  constructor
  · rintro ⟨-, h⟩ ⟨y, hy, hs⟩
    obtain ⟨l', hl', rfl⟩ := onto y hy
    exact h l' hl' ((superior_iff (lots l' l)).2 hs)
  · exact fun h => ⟨hl, fun l' hl' hs => h ⟨_, into l' hl', (superior_iff (lots l' l)).1 hs⟩⟩

omit [Fintype ι] in

theorem alike_of_peaks {u m : ℝ} {p r : ι → ℝ} (i : ι) :
    m + alike (fun i => u - (m - p i)) (fun i => u - (r i - m)) i = (p i + r i) / 2 := by simp only [alike]; ring

theorem midpoint_left [Nonempty ι] (hw : ∀ i, 0 < w i) {u m : ℝ} {p r : ι → ℝ} (hpr : Antivary p r) (hD : 0 ≤ D) {i : ι}
    (hp : p i = m) (hr : r i = m + D) :
    ¬ ∃ y ∈ Set.Icc 0 D, Sup univ (wt w) (at' (fun i => u - (m - p i)) (fun i => u - (r i - m)) y)
      (at' (fun i => u - (m - p i)) (fun i => u - (r i - m)) (D / 2)) := by
  have e : clip D (alike (fun i => u - (m - p i)) (fun i => u - (r i - m)) i) = D / 2 := by
    have : alike (fun i => u - (m - p i)) (fun i => u - (r i - m)) i = D / 2 := by simp only [alike, hp, hr]; ring
    rw [clip, this, min_eq_right (by linarith), max_eq_right (by linarith)]
  exact (left_iff hw (fun i j h => by have := hpr (show r j < r i by linarith); show u - (m - p i) ≤ u - (m - p j); linarith)
    ⟨by linarith, by linarith⟩).2 ⟨⟨i, e.le⟩, i, e.ge⟩

theorem draw_best {L : ℝ → ℝ} (hL : ConcaveOn ℝ (Set.Ici 0) L) {p m₁ m₂ s : ℝ} (h1 : 0 ≤ s) (h2 : s ≤ 1)
    (hp : p ≤ m₁ ∧ p ≤ m₂ ∨ m₁ ≤ p ∧ m₂ ≤ p) :
    (1 - s) * L |m₁ - p| + s * L |m₂ - p| ≤ L |(1 - s) * m₁ + s * m₂ - p| := by
  have := hL.2 (abs_nonneg (m₁ - p)) (abs_nonneg (m₂ - p)) (sub_nonneg.2 h2) h1 (sub_add_cancel 1 s)
  simp only [smul_eq_mul] at this
  refine this.trans_eq (congrArg L ?_)
  rcases hp with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 h'), abs_of_nonneg (by nlinarith)]; ring
  · rw [abs_of_nonpos (sub_nonpos.2 h), abs_of_nonpos (sub_nonpos.2 h'), abs_of_nonpos (by nlinarith)]; ring

theorem point_best {L : ℝ → ℝ} (hL : ConvexOn ℝ (Set.Ici 0) L) {p m₁ m₂ s : ℝ} (h1 : 0 ≤ s) (h2 : s ≤ 1)
    (hp : p ≤ m₁ ∧ p ≤ m₂ ∨ m₁ ≤ p ∧ m₂ ≤ p) :
    L |(1 - s) * m₁ + s * m₂ - p| ≤ (1 - s) * L |m₁ - p| + s * L |m₂ - p| := by
  have : (1 - s) * -L |m₁ - p| + s * -L |m₂ - p| ≤ -L |(1 - s) * m₁ + s * m₂ - p| := draw_best (L := fun z => -L z) hL.neg h1 h2 hp
  linarith

section TwoVoters

variable {u c₁ c₂ : ℝ}

theorem middle_superior_iff (h : 0 < c₁) : Sup univ (fun _ : Fin 2 => 1) ![u - c₁, u - c₁] ![u, u - c₂] ↔ 2 * c₁ ≤ c₂ := by
  constructor
  · intro hs
    have := hs.1.mean
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    linarith
  · intro hc
    rw [sup_iff_caps]
    refine ⟨fun k => ?_, u - c₁, ?_⟩ <;>
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    · rcases le_total (u - c₁) k with h1 | h1
      · rw [min_eq_left h1]; linarith [min_le_left u k, min_le_left (u - c₂) k]
      · rw [min_eq_right h1]; linarith [min_le_right u k, min_le_right (u - c₂) k]
    · rw [min_self, min_eq_right (show u - c₁ ≤ u by linarith), min_eq_left (show u - c₂ ≤ u - c₁ by linarith)]; linarith

theorem end_not_superior (h : c₁ < c₂) : ¬ Sup univ (fun _ : Fin 2 => 1) ![u, u - c₂] ![u - c₁, u - c₁] := fun hs => by
  have := weak_iff_caps.1 hs.1 (u - c₁)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, min_self] at this
  linarith [min_le_right u (u - c₁), min_le_left (u - c₂) (u - c₁)]

end TwoVoters

example (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 4) :
    (¬ ∃ y ∈ Set.Icc (0 : ℝ) 4, Sup univ (wt fun _ : Fin 3 => 1) (at' ![-5, 0, 0] ![-5, -9 / 2, -4] y) (at' ![-5, 0, 0] ![-5, -9 / 2, -4] x)) ↔
      x ≤ 9 / 4 := by
  rw [left_iff (fun _ => one_pos) (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) hx]
  simp only [Fin.exists_fin_succ, clip, alike]
  norm_num
  refine ⟨fun h => ?_, fun h => ⟨Or.inl hx.1, Or.inr (Or.inl h)⟩⟩
  rcases h.2 with h | h | h <;> linarith

example (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 4) :
    (¬ ∃ y ∈ Set.Icc (0 : ℝ) 4, Sup univ (wt fun _ : Fin 1 => 1) (at' ![10] ![1] y) (at' ![10] ![1] x)) ↔ x = 4 := by
  rw [left_iff (fun _ => one_pos) (by intro i j; fin_cases i; fin_cases j; norm_num) hx]
  simp only [Fin.exists_fin_one, clip, alike]
  norm_num
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

end Lex.TiedMedians
