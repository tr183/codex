import Lex.UnequalPayers

namespace Lex.MatchedTransfers

open Finset Contract FiniteLots

variable {ι : Type*} {P : Finset ι} {w x y : ι → ℝ} {m n : ι → ι → ℝ}

private noncomputable def slope (k t : ℝ) : ℝ := if t < k then 1 else 0

private theorem slope_cases (k t : ℝ) : (t < k ∧ slope k t = 1) ∨ (k ≤ t ∧ slope k t = 0) := by
  unfold slope
  rcases lt_or_ge t k with h | h
  · exact Or.inl ⟨h, if_pos h⟩
  · exact Or.inr ⟨h, if_neg (not_lt.2 h)⟩

private theorem by_pairs (hw : ∀ i ∈ P, 0 ≤ w i) (net : ∀ i ∈ P, x i = y i - ∑ j ∈ P, m i j + ∑ j ∈ P, n j i) (k : ℝ) :
    ∑ i ∈ P, ∑ j ∈ P, (w j * slope k (x j) * n i j - w i * slope k (x i) * m i j) ≤ ∑ i ∈ P, w i * min (x i) k - ∑ i ∈ P, w i * min (y i) k := by
  have h1 : ∑ i ∈ P, ∑ j ∈ P, (w j * slope k (x j) * n i j - w i * slope k (x i) * m i j) = ∑ i ∈ P, w i * (slope k (x i) * (x i - y i)) := by
    simp only [sum_sub_distrib]
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have e := net i hi
    rw [← mul_sum, ← mul_sum, show x i - y i = ∑ j ∈ P, n j i - ∑ j ∈ P, m i j by linarith]
    ring
  rw [h1, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
  rcases slope_cases k (x i) with ⟨h, e⟩ | ⟨h, e⟩
  · rw [e, min_eq_left h.le]; linarith [min_le_left (y i) k]
  · rw [e, min_eq_right h]; linarith [min_le_right (y i) k]

private theorem pair_nonneg (hw : ∀ i ∈ P, 0 ≤ w i) (hn : ∀ i ∈ P, ∀ j ∈ P, 0 ≤ n i j) (worth : ∀ i ∈ P, ∀ j ∈ P, w i * m i j ≤ w j * n i j)
    (order : ∀ i ∈ P, ∀ j ∈ P, 0 < m i j → x j ≤ x i) (k : ℝ) {i j : ι} (hi : i ∈ P) (hj : j ∈ P) :
    0 ≤ w j * slope k (x j) * n i j - w i * slope k (x i) * m i j := by
  have a := worth i hi j hj
  have b := mul_nonneg (hw j hj) (hn i hi j hj)
  rcases slope_cases k (x i) with ⟨h, e⟩ | ⟨h, e⟩ <;> rcases slope_cases k (x j) with ⟨h', e'⟩ | ⟨h', e'⟩ <;> rw [e, e']
  · linarith
  · rcases lt_or_ge 0 (m i j) with c | c
    · linarith [order i hi j hj c]
    · linarith [mul_nonneg (hw i hi) (neg_nonneg.2 c)]
  · linarith
  · linarith

theorem flow_weak (hw : ∀ i ∈ P, 0 ≤ w i) (hn : ∀ i ∈ P, ∀ j ∈ P, 0 ≤ n i j) (net : ∀ i ∈ P, x i = y i - ∑ j ∈ P, m i j + ∑ j ∈ P, n j i)
    (worth : ∀ i ∈ P, ∀ j ∈ P, w i * m i j ≤ w j * n i j) (order : ∀ i ∈ P, ∀ j ∈ P, 0 < m i j → x j ≤ x i) : Weak P w x y :=
  weak_iff_caps.2 fun k => sub_nonneg.1 ((sum_nonneg fun _ hi => sum_nonneg fun _ hj => pair_nonneg hw hn worth order k hi hj).trans (by_pairs hw net k))

theorem flow_sup (hw : ∀ i ∈ P, 0 ≤ w i) (hn : ∀ i ∈ P, ∀ j ∈ P, 0 ≤ n i j) (net : ∀ i ∈ P, x i = y i - ∑ j ∈ P, m i j + ∑ j ∈ P, n j i)
    (worth : ∀ i ∈ P, ∀ j ∈ P, w i * m i j ≤ w j * n i j) (order : ∀ i ∈ P, ∀ j ∈ P, 0 < m i j → x j ≤ x i)
    (some : ∃ i ∈ P, ∃ j ∈ P, 0 < w i * m i j ∧ x j < x i) : Sup P w x y := by
  refine ⟨flow_weak hw hn net worth order, ?_⟩
  obtain ⟨i, hi, j, hj, hp, hlt⟩ := some
  refine ⟨_, chooser_min (x i), sub_pos.1 (lt_of_lt_of_le ?_ (by_pairs hw net (x i)))⟩
  refine sum_pos' (fun a ha => sum_nonneg fun b hb => pair_nonneg hw hn worth order (x i) ha hb) ⟨i, hi, sum_pos' (fun b hb => pair_nonneg hw hn worth order (x i) hi hb) ⟨j, hj, ?_⟩⟩
  have e1 : slope (x i) (x j) = 1 := if_pos hlt
  have e2 : slope (x i) (x i) = 0 := if_neg (lt_irrefl _)
  rw [e1, e2]
  linarith [worth i hi j hj]

theorem strict_of_low_gain (h : Weak P w x y) (hw : ∀ i ∈ P, 0 ≤ w i) {j : ι} (hj : j ∈ P) (hwj : 0 < w j) (up : y j < x j)
    (low : ∀ i ∈ P, x i < y i → x j ≤ x i) : Sup P w x y := by
  refine ⟨h, _, chooser_min (x j), sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)) ⟨j, hj, mul_lt_mul_of_pos_left ?_ hwj⟩⟩
  · rcases lt_or_ge (x i) (y i) with c | c
    · exact le_min ((min_le_right _ _).trans (low i hi c)) (min_le_right _ _)
    · exact min_le_min_right _ c
  · rw [min_self]; exact lt_of_le_of_lt (min_le_left _ _) up

section InContract

variable {W : World} {C : Contract W} {a b : C.Law} {G : Finset W.Being} {t : C.State → W.Being → W.Being → ℝ}

private theorem net_pairs [DecidableEq C.State] (net : ∀ s, ∀ i ∈ G, C.welfare a s i = C.welfare b s i - ∑ j ∈ G, t s i j + ∑ j ∈ G, t s j i) :
    ∀ q ∈ C.states ×ˢ G, C.welfare a q.1 q.2 = C.welfare b q.1 q.2 - ∑ r ∈ C.states ×ˢ G, (if q.1 = r.1 then t q.1 q.2 r.2 else 0) +
      ∑ r ∈ C.states ×ˢ G, (if r.1 = q.1 then t r.1 r.2 q.2 else 0) := by
  rintro ⟨s, i⟩ hq
  obtain ⟨hs, hi⟩ := mem_product.1 hq
  have e1 : ∑ r ∈ C.states ×ˢ G, (if s = r.1 then t s i r.2 else 0) = ∑ j ∈ G, t s i j := by
    rw [sum_product, sum_eq_single s (fun s' _ h => sum_eq_zero fun j _ => if_neg (Ne.symm h)) fun h => absurd hs h]
    exact sum_congr rfl fun j _ => if_pos rfl
  have e2 : ∑ r ∈ C.states ×ˢ G, (if r.1 = s then t r.1 r.2 i else 0) = ∑ j ∈ G, t s j i := by
    rw [sum_product, sum_eq_single s (fun s' _ h => sum_eq_zero fun j _ => if_neg h) fun h => absurd hs h]
    exact sum_congr rfl fun j _ => if_pos rfl
  simp only [e1, e2]
  exact net s i hi

theorem transfers_prefers (out : ∀ s i, i ∉ G → C.welfare a s i = C.welfare b s i) (ht : ∀ s, ∀ i ∈ G, ∀ j ∈ G, 0 ≤ t s i j)
    (net : ∀ s, ∀ i ∈ G, C.welfare a s i = C.welfare b s i - ∑ j ∈ G, t s i j + ∑ j ∈ G, t s j i)
    (standing : ∀ s, ∀ i ∈ G, ∀ j ∈ G, 0 < t s i j → C.chance i ≤ C.chance j) (order : ∀ s, ∀ i ∈ G, ∀ j ∈ G, 0 < t s i j → C.welfare a s j ≤ C.welfare a s i) :
    C.Prefers a b := by
  classical
  refine (prefersP_iff (OneHarm.onLots_of_group out)).2 (flow_weak (m := fun q r => if q.1 = r.1 then t q.1 q.2 r.2 else 0) (n := fun q r => if q.1 = r.1 then t q.1 q.2 r.2 else 0)
    (fun q _ => (mul_pos (C.prob_pos _) (C.chance_pos _)).le) ?_ (net_pairs net) ?_ ?_)
  · rintro ⟨s, i⟩ hq ⟨s', j⟩ hr
    dsimp only
    split_ifs
    · exact ht s i (mem_product.1 hq).2 j (mem_product.1 hr).2
    · exact le_rfl
  · rintro ⟨s, i⟩ hq ⟨s', j⟩ hr
    dsimp only
    split_ifs with h
    · subst h
      rcases (ht s i (mem_product.1 hq).2 j (mem_product.1 hr).2).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (standing s i (mem_product.1 hq).2 j (mem_product.1 hr).2 h0) (C.prob_pos s).le) h0.le
    · rw [mul_zero, mul_zero]
  · rintro ⟨s, i⟩ hq ⟨s', j⟩ hr h0
    dsimp only at h0 ⊢
    split_ifs at h0 with h
    · subst h; exact order s i (mem_product.1 hq).2 j (mem_product.1 hr).2 h0
    · exact absurd h0 (lt_irrefl _)

theorem transfers_superior (out : ∀ s i, i ∉ G → C.welfare a s i = C.welfare b s i) (ht : ∀ s, ∀ i ∈ G, ∀ j ∈ G, 0 ≤ t s i j)
    (net : ∀ s, ∀ i ∈ G, C.welfare a s i = C.welfare b s i - ∑ j ∈ G, t s i j + ∑ j ∈ G, t s j i)
    (standing : ∀ s, ∀ i ∈ G, ∀ j ∈ G, 0 < t s i j → C.chance i ≤ C.chance j) (order : ∀ s, ∀ i ∈ G, ∀ j ∈ G, 0 < t s i j → C.welfare a s j ≤ C.welfare a s i)
    {s₀ : C.State} {i₀ j₀ : W.Being} (hi₀ : i₀ ∈ G) (hj₀ : j₀ ∈ G) (h0 : 0 < t s₀ i₀ j₀) (below : C.welfare a s₀ j₀ < C.welfare a s₀ i₀) :
    C.Superior a b := by
  classical
  refine (superior_iff (OneHarm.onLots_of_group out)).2 (flow_sup (m := fun q r => if q.1 = r.1 then t q.1 q.2 r.2 else 0) (n := fun q r => if q.1 = r.1 then t q.1 q.2 r.2 else 0)
    (fun q _ => (mul_pos (C.prob_pos _) (C.chance_pos _)).le) ?_ (net_pairs net) ?_ ?_ ⟨(s₀, i₀), mem_product.2 ⟨C.mem_states _, hi₀⟩, (s₀, j₀), mem_product.2 ⟨C.mem_states _, hj₀⟩, ?_, below⟩)
  · rintro ⟨s, i⟩ hq ⟨s', j⟩ hr
    dsimp only
    split_ifs
    · exact ht s i (mem_product.1 hq).2 j (mem_product.1 hr).2
    · exact le_rfl
  · rintro ⟨s, i⟩ hq ⟨s', j⟩ hr
    dsimp only
    split_ifs with h
    · subst h
      rcases (ht s i (mem_product.1 hq).2 j (mem_product.1 hr).2).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (standing s i (mem_product.1 hq).2 j (mem_product.1 hr).2 h0) (C.prob_pos s).le) h0.le
    · rw [mul_zero, mul_zero]
  · rintro ⟨s, i⟩ hq ⟨s', j⟩ hr h0
    dsimp only at h0 ⊢
    split_ifs at h0 with h
    · subst h; exact order s i (mem_product.1 hq).2 j (mem_product.1 hr).2 h0
    · exact absurd h0 (lt_irrefl _)
  · simp only [↓reduceIte]
    exact mul_pos (mul_pos (C.prob_pos _) (C.chance_pos _)) h0

theorem superior_of_low_gain (out : ∀ s i, i ∉ G → C.welfare a s i = C.welfare b s i) (h : C.Prefers a b) {s₀ : C.State} {j₀ : W.Being} (hj₀ : j₀ ∈ G)
    (up : C.welfare b s₀ j₀ < C.welfare a s₀ j₀) (low : ∀ s, ∀ i ∈ G, C.welfare a s i < C.welfare b s i → C.welfare a s₀ j₀ ≤ C.welfare a s i) :
    C.Superior a b ∧ (a ∈ C.feasible → ¬ C.Justified b) := by
  have hS : C.Superior a b := (superior_iff (OneHarm.onLots_of_group out)).2 (strict_of_low_gain ((prefersP_iff (OneHarm.onLots_of_group out)).1 h)
    (fun q _ => (mul_pos (C.prob_pos _) (C.chance_pos _)).le) (j := (s₀, j₀)) (mem_product.2 ⟨C.mem_states _, hj₀⟩) (mul_pos (C.prob_pos _) (C.chance_pos _)) up
    fun q hq => low q.1 q.2 (mem_product.1 hq).2)
  exact ⟨hS, fun hf hJ => hJ.2 a hf hS⟩

end InContract

section Example

example : Sup (univ : Finset (Fin 4)) (fun _ => 1) ![7, 6, 5, 4] ![10, 8, 3, 1] := by
  refine flow_sup (m := ![![0, 0, 2, 1], ![0, 0, 0, 2], ![0, 0, 0, 0], ![0, 0, 0, 0]]) (n := ![![0, 0, 2, 1], ![0, 0, 0, 2], ![0, 0, 0, 0], ![0, 0, 0, 0]])
    (fun _ _ => zero_le_one) (fun i _ j _ => ?_) (fun i _ => ?_) (fun _ _ _ _ => le_rfl) (fun i _ j _ => ?_) ⟨0, mem_univ _, 3, mem_univ _, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_four]
  · fin_cases i <;> fin_cases j <;> norm_num
  · norm_num
  · norm_num

example : Weak (univ : Finset (Fin 3)) (fun _ => 1) ![15, 13, 1] ![20, 9, 0] := by
  refine flow_weak (m := ![![0, 4, 1], ![0, 0, 0], ![0, 0, 0]]) (n := ![![0, 4, 1], ![0, 0, 0], ![0, 0, 0]])
    (fun _ _ => zero_le_one) (fun i _ j _ => ?_) (fun i _ => ?_) (fun _ _ _ _ => le_rfl) (fun i _ j _ => ?_)
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_three]
  · fin_cases i <;> fin_cases j <;> norm_num

theorem order_needed : ¬ Weak (univ : Finset (Fin 3)) (fun _ => 1) ![4, 7, 0] ![6, 5, 0] := fun h => by
  have := h _ (chooser_min 5)
  norm_num [Fin.sum_univ_three, min_def] at this

def tabT (l : Bool) (_ : Fin 3) (i : Fin 5) : ℝ := (if l then ![6, 5, 5, 8, 8] else ![10, 2, 4, 8, 8]) i

def giveT : Fin 5 → Fin 5 → ℝ := ![![0, 3, 1, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]

private theorem giveT_net (s : Fin 3) (i : Fin 5) : tabT true s i = tabT false s i - ∑ j : Fin 5, giveT i j + ∑ j : Fin 5, giveT j i := by
  fin_cases i <;> norm_num [tabT, giveT, Fin.sum_univ_five]

private theorem giveT_nonneg (i j : Fin 5) : 0 ≤ giveT i j := by fin_cases i <;> fin_cases j <;> norm_num [giveT]

private theorem giveT_order (s : Fin 3) (i j : Fin 5) : 0 < giveT i j → tabT true s j ≤ tabT true s i := by
  fin_cases i <;> fin_cases j <;> norm_num [tabT, giveT]

example : (SmallTable.mk tabT).Superior true false :=
  transfers_superior (C := SmallTable.mk tabT) (G := (univ : Finset (Fin 5))) (t := fun _ => giveT) (s₀ := (0 : Fin 3)) (i₀ := (0 : Fin 5)) (j₀ := (1 : Fin 5))
    (fun _ i h => absurd (mem_univ i) h) (fun _ i _ j _ => giveT_nonneg i j) (fun s i _ => giveT_net s i) (fun _ _ _ _ _ _ => le_rfl) (fun s i _ j _ h => giveT_order s i j h)
    (mem_univ _) (mem_univ _) (by norm_num [giveT]) (by show tabT true 0 1 < tabT true 0 0; norm_num [tabT])

end Example

end Lex.MatchedTransfers
