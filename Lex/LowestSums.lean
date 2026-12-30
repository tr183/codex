import Lex.FiniteLots

namespace Lex.LowestSums

open Finset FiniteLots Contract

variable {ι : Type*} [Fintype ι]

theorem worst_off (y : ι → ℝ) (A : Finset ι) :
    ∃ B : Finset ι, #B = #A ∧ ∃ c, (∀ i ∈ B, y i ≤ c) ∧ ∀ i ∉ B, c ≤ y i := by
  classical
  obtain ⟨B, hB, hmin⟩ := (powersetCard #A (univ : Finset ι)).exists_min_image (fun B => ∑ i ∈ B, y i)
    ⟨A, mem_powersetCard.2 ⟨subset_univ _, rfl⟩⟩
  have hc := (mem_powersetCard.1 hB).2
  have key : ∀ i ∈ B, ∀ j ∉ B, y i ≤ y j := fun i hi j hj => by
    have hj' : j ∉ B.erase i := fun h => hj (mem_of_mem_erase h)
    have := hmin (insert j (B.erase i)) (mem_powersetCard.2 ⟨subset_univ _, by
      rw [card_insert_of_notMem hj', card_erase_of_mem hi, ← hc]; exact Nat.succ_pred_eq_of_pos (card_pos.2 ⟨i, hi⟩)⟩)
    rw [sum_insert hj', ← add_sum_erase _ _ hi] at this
    linarith
  refine ⟨B, hc, ?_⟩
  rcases B.eq_empty_or_nonempty with rfl | hne
  · rcases (univ : Finset ι).eq_empty_or_nonempty with h | h
    · exact ⟨0, by simp, fun i => absurd (mem_univ i) (h ▸ notMem_empty i)⟩
    · obtain ⟨i, -, hi⟩ := exists_min_image univ y h
      exact ⟨y i, by simp, fun j _ => hi j (mem_univ j)⟩
  · obtain ⟨i, hi, hmax⟩ := exists_max_image B y hne
    exact ⟨y i, hmax, fun j hj => key i hi j hj⟩

private theorem split_caps [DecidableEq ι] (x : ι → ℝ) (A : Finset ι) (c : ℝ) :
    ∑ i, min (x i) c = ∑ i ∈ A, min (x i) c + ∑ i ∈ Aᶜ, min (x i) c := (sum_add_sum_compl A _).symm

private theorem caps_le [DecidableEq ι] (x : ι → ℝ) (A : Finset ι) (c : ℝ) :
    ∑ i, min (x i) c ≤ ∑ i ∈ A, x i + #Aᶜ * c := by
  rw [split_caps x A]
  refine add_le_add (sum_le_sum fun i _ => min_le_left _ _) ?_
  rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun i _ => min_le_right _ _

private theorem caps_eq [DecidableEq ι] {x : ι → ℝ} {A : Finset ι} {c : ℝ} (h : ∀ i ∈ A, x i ≤ c) (h' : ∀ i ∉ A, c ≤ x i) :
    ∑ i, min (x i) c = ∑ i ∈ A, x i + #Aᶜ * c := by
  rw [split_caps x A, sum_congr rfl fun i hi => min_eq_left (h i hi),
    sum_congr rfl fun i hi => min_eq_right (h' i (mem_compl.1 hi)), sum_const, nsmul_eq_mul]

theorem weak_iff_sets {x y : ι → ℝ} :
    Weak univ (fun _ => 1) x y ↔ ∀ A : Finset ι, ∃ B : Finset ι, #B = #A ∧ ∑ i ∈ B, y i ≤ ∑ i ∈ A, x i := by
  classical
  rw [weak_iff_caps]
  simp only [one_mul]
  constructor
  · intro h A
    obtain ⟨B, hB, c, h1, h2⟩ := worst_off y A
    have e := h c
    have := caps_le x A c
    have hcard : #Aᶜ = #Bᶜ := by rw [card_compl, card_compl, hB]
    rw [caps_eq h1 h2, ← hcard] at e
    exact ⟨B, hB, by linarith⟩
  · intro h c
    obtain ⟨B, hB, hs⟩ := h {i | x i ≤ c}
    have hcard : #({i | x i ≤ c} : Finset ι)ᶜ = #Bᶜ := by rw [card_compl, card_compl, hB]
    have e := caps_eq (x := x) (A := {i | x i ≤ c}) (c := c) (fun i hi => (mem_filter.1 hi).2)
      fun i hi => by simp only [mem_filter, mem_univ, true_and, not_le] at hi; exact hi.le
    have := caps_le y B c
    rw [e, hcard]
    linarith

theorem sup_iff_sets {x y : ι → ℝ} :
    Sup univ (fun _ => 1) x y ↔ (∀ A : Finset ι, ∃ B : Finset ι, #B = #A ∧ ∑ i ∈ B, y i ≤ ∑ i ∈ A, x i) ∧
      ∃ B : Finset ι, ∀ A : Finset ι, #A = #B → ∑ i ∈ B, y i < ∑ i ∈ A, x i := by
  have key : (∃ φ, Chooser φ ∧ ∑ i, (1 : ℝ) * φ (y i) < ∑ i, (1 : ℝ) * φ (x i)) ↔ ¬ Weak univ (fun _ => 1) y x := by
    simp only [Weak, not_forall, not_le, exists_prop]
  rw [Sup, key, weak_iff_sets, weak_iff_sets]
  simp only [not_forall, not_exists, not_and, not_le]

theorem harms_iff {u : ℝ} {h h' : ι → ℝ} :
    (∀ c, ∑ i, max (c - (u - h i)) 0 ≤ ∑ i, max (c - (u - h' i)) 0) ↔
      ∀ A : Finset ι, ∃ B : Finset ι, #B = #A ∧ ∑ i ∈ A, h i ≤ ∑ i ∈ B, h' i := by
  have e : ∀ a c : ℝ, max (c - a) 0 = c - min a c := fun a c => by
    rcases le_total a c with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have k1 : (∀ c, ∑ i, max (c - (u - h i)) 0 ≤ ∑ i, max (c - (u - h' i)) 0) ↔ Weak univ (fun _ => 1) (fun i => u - h i) fun i => u - h' i := by
    rw [weak_iff_caps]
    refine forall_congr' fun c => ?_
    simp only [e, one_mul, sum_sub_distrib]
    constructor <;> intro H <;> linarith
  rw [k1, weak_iff_sets]
  refine forall_congr' fun A => exists_congr fun B => and_congr_right fun hB => ?_
  simp only [sum_sub_distrib, sum_const, hB]
  constructor <;> intro H <;> linarith

section Line

variable [Nonempty ι] {W : ι → ℝ → ℝ} {lo hi z : ℝ}

omit [Nonempty ι] in
private theorem sets_nonempty (k : Fin (Fintype.card ι)) : (powersetCard (k + 1) (univ : Finset ι)).Nonempty :=
  powersetCard_nonempty.2 (by rw [card_univ]; exact k.2)

noncomputable def lowSum (W : ι → ℝ → ℝ) (k : Fin (Fintype.card ι)) (z : ℝ) : ℝ :=
  (powersetCard (k + 1) (univ : Finset ι)).inf' (sets_nonempty k) fun A => ∑ i ∈ A, W i z

omit [Nonempty ι] in
theorem lowSum_le (k : Fin (Fintype.card ι)) {A : Finset ι} (hA : #A = k + 1) (z : ℝ) : lowSum W k z ≤ ∑ i ∈ A, W i z :=
  inf'_le _ (mem_powersetCard.2 ⟨subset_univ _, hA⟩)

omit [Nonempty ι] in
theorem lowSum_attained (k : Fin (Fintype.card ι)) (z : ℝ) : ∃ A : Finset ι, #A = k + 1 ∧ lowSum W k z = ∑ i ∈ A, W i z := by
  obtain ⟨A, hA, e⟩ := exists_mem_eq_inf' (sets_nonempty k) fun A => ∑ i ∈ A, W i z
  exact ⟨A, (mem_powersetCard.1 hA).2, e⟩

omit [Nonempty ι] in

theorem weak_iff_lowSum {z z' : ℝ} : Weak univ (fun _ => 1) (fun i => W i z) (fun i => W i z') ↔ ∀ k, lowSum W k z' ≤ lowSum W k z := by
  rw [weak_iff_sets]
  constructor
  · intro h k
    obtain ⟨A, hA, e⟩ := lowSum_attained (W := W) k z
    obtain ⟨B, hB, hs⟩ := h A
    rw [e]; exact (lowSum_le k (hB.trans hA) z').trans hs
  · intro h A
    rcases Nat.eq_zero_or_pos #A with h0 | h0
    · exact ⟨A, rfl, by simp [card_eq_zero.1 h0]⟩
    have hk : #A - 1 < Fintype.card ι := lt_of_lt_of_le (Nat.sub_lt h0 one_pos) (card_le_univ A)
    obtain ⟨B, hB, e⟩ := lowSum_attained (W := W) ⟨#A - 1, hk⟩ z'
    refine ⟨B, hB.trans (Nat.sub_add_cancel h0), e ▸ (h ⟨#A - 1, hk⟩).trans (lowSum_le _ (Nat.sub_add_cancel h0).symm z)⟩

variable (hc : ∀ i, StrictConcaveOn ℝ (Set.Icc lo hi) (W i))
include hc

omit [Nonempty ι] in

theorem lowSum_strictConcave (k : Fin (Fintype.card ι)) : StrictConcaveOn ℝ (Set.Icc lo hi) (lowSum W k) := by
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  obtain ⟨A, hA, e⟩ := lowSum_attained (W := W) k (a • x + b • y)
  have hne : A.Nonempty := card_pos.1 (by omega)
  rw [e]
  have h1 := lowSum_le (W := W) k hA x
  have h2 := lowSum_le (W := W) k hA y
  have h3 : ∑ i ∈ A, (a • W i x + b • W i y) < ∑ i ∈ A, W i (a • x + b • y) :=
    sum_lt_sum_of_nonempty hne fun i _ => (hc i).2 hx hy hxy ha hb hab
  simp only [smul_eq_mul, sum_add_distrib, ← mul_sum] at h3 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h2 hb.le]

omit [Fintype ι] [Nonempty ι] hc in

private theorem falls {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Set.Icc lo hi) f) {m x y : ℝ} (hm : m ∈ Set.Icc lo hi)
    (hy : y ∈ Set.Icc lo hi) (hmax : IsMaxOn f (Set.Icc lo hi) m) (hxy : x ≠ y) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1)
    (e : a * m + b * y = x) : f y < f x := by
  have hmy : m ≠ y := fun h => hxy (by rw [← e, h, ← add_mul, hab, one_mul])
  have h0 : f y ≤ f m := hmax hy
  have hlt : f y < f m := lt_of_le_of_ne h0 fun h => hmy (hf.eq_of_isMaxOn hmax (fun w hw => (hmax hw).trans h.ge) hm hy)
  rcases hb.eq_or_lt with rfl | hb
  · have : a = 1 := by linarith
    rw [← e, this]; simpa using hlt
  · have := hf.2 hm hy hmy ha hb hab
    simp only [smul_eq_mul] at this
    rw [e] at this
    have e2 : f y = a * f y + b * f y := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_lt_mul_of_pos_left hlt ha]

omit [Fintype ι] [Nonempty ι] hc in
private theorem falls_right {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Set.Icc lo hi) f) {m x y : ℝ} (hm : m ∈ Set.Icc lo hi)
    (hy : y ∈ Set.Icc lo hi) (hmax : IsMaxOn f (Set.Icc lo hi) m) (h1 : m ≤ x) (h2 : x < y) : f y < f x := by
  have h : 0 < y - m := by linarith
  refine falls hf hm hy hmax h2.ne (div_pos (sub_pos.2 h2) h) (div_nonneg (sub_nonneg.2 h1) h.le) ?_ ?_ <;> field_simp <;> ring

omit [Fintype ι] [Nonempty ι] hc in
private theorem falls_left {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Set.Icc lo hi) f) {m x y : ℝ} (hm : m ∈ Set.Icc lo hi)
    (hy : y ∈ Set.Icc lo hi) (hmax : IsMaxOn f (Set.Icc lo hi) m) (h1 : x ≤ m) (h2 : y < x) : f y < f x := by
  have h : 0 < m - y := by linarith
  refine falls hf hm hy hmax h2.ne' (div_pos (sub_pos.2 h2) h) (div_nonneg (sub_nonneg.2 h1) h.le) ?_ ?_ <;> field_simp <;> ring

theorem left_iff (hW : ∀ i, ContinuousOn (W i) (Set.Icc lo hi)) (hz : z ∈ Set.Icc lo hi) :
    (¬ ∃ z' ∈ Set.Icc lo hi, Sup univ (fun _ => 1) (fun i => W i z') fun i => W i z) ↔
      (∃ k, ∃ m ∈ Set.Icc lo hi, IsMaxOn (lowSum W k) (Set.Icc lo hi) m ∧ m ≤ z) ∧
        ∃ k, ∃ m ∈ Set.Icc lo hi, IsMaxOn (lowSum W k) (Set.Icc lo hi) m ∧ z ≤ m := by
  have : Nonempty (Fin (Fintype.card ι)) := ⟨⟨0, Fintype.card_pos⟩⟩
  have hcont : ∀ k, ContinuousOn (lowSum W k) (Set.Icc lo hi) := fun k =>
    ContinuousOn.finset_inf'_apply (sets_nonempty k) fun A _ => continuousOn_finsetSum _ fun i _ => hW i
  have hex : ∀ k, ∃ m ∈ Set.Icc lo hi, IsMaxOn (lowSum W k) (Set.Icc lo hi) m := fun k => isCompact_Icc.exists_isMaxOn ⟨z, hz⟩ (hcont k)
  choose m hm hmax using hex
  have sup_of : ∀ z', (∀ k, lowSum W k z < lowSum W k z') → Sup univ (fun _ => 1) (fun i => W i z') fun i => W i z := fun z' h => by
    refine ⟨weak_iff_lowSum.2 fun k => (h k).le, ?_⟩
    by_contra hn
    simp only [not_exists, not_and, not_lt] at hn
    exact absurd (weak_iff_lowSum.1 (show Weak univ (fun _ => 1) (fun i => W i z) fun i => W i z' from hn) ⟨0, Fintype.card_pos⟩) (not_le.2 (h _))
  constructor
  · intro h
    constructor
    · by_contra hn
      simp only [not_exists, not_and, not_le] at hn
      obtain ⟨j, -, hj⟩ := exists_min_image univ m univ_nonempty
      exact h ⟨m j, hm j, sup_of _ fun k => falls_left (lowSum_strictConcave hc k) (hm k) hz (hmax k) (hj k (mem_univ k)) (hn j _ (hm j) (hmax j))⟩
    · by_contra hn
      simp only [not_exists, not_and, not_le] at hn
      obtain ⟨j, -, hj⟩ := exists_max_image univ m univ_nonempty
      exact h ⟨m j, hm j, sup_of _ fun k => falls_right (lowSum_strictConcave hc k) (hm k) hz (hmax k) (hj k (mem_univ k)) (hn j _ (hm j) (hmax j))⟩
  · rintro ⟨⟨k, a, ha, hka, haz⟩, l, b, hb, hlb, hzb⟩ ⟨z', hz', hs⟩
    have hw := weak_iff_lowSum.1 hs.1
    rcases lt_trichotomy z z' with h | rfl | h
    · exact absurd (hw k) (not_le.2 (falls_right (lowSum_strictConcave hc k) ha hz' hka haz h))
    · exact not_sup_self hs
    · exact absurd (hw l) (not_le.2 (falls_left (lowSum_strictConcave hc l) hb hz' hlb hzb h))

end Line

example : (∀ c : ℝ, ∑ i, max (c - (10 - (![3, 3] : Fin 2 → ℝ) i)) 0 ≤ ∑ i, max (c - (10 - (![5, 1] : Fin 2 → ℝ) i)) 0) := by
  rw [harms_iff]
  intro A
  fin_cases A
  · exact ⟨∅, rfl, by simp⟩
  · exact ⟨{0}, rfl, by simp; norm_num⟩
  · exact ⟨{0}, rfl, by simp; norm_num⟩
  · exact ⟨univ, rfl, by simp [Fin.sum_univ_two]; norm_num⟩

end Lex.LowestSums
