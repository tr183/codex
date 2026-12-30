import Lex.OneQuantity
import Lex.NewLow

namespace Lex.RepeatedChecks

open Finset Contract FiniteLots OneQuantity DrawRanges

variable {ι : Type*} {I : Finset ι}

section Repeat

variable {K : (ℝ → ℝ) → ℝ} {a b n m D H t : ℝ}

noncomputable def bound (n m D H : ℝ) : ℝ := m * H / (n * D + m * H)

theorem bound_mem (hn : 0 ≤ n) (hD : 0 ≤ D) (hM : 0 < m * H) : bound n m D H ∈ Set.Icc (0 : ℝ) 1 := by
  have := mul_nonneg hn hD
  exact ⟨div_nonneg hM.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem clamp_cross (hn : 0 ≤ n) (hD : 0 ≤ D) (hM : 0 < m * H) :
    clamp01 (cross (-(m * H)) (m * H) 0 (n * D)) = bound n m D H := by
  have e : cross (-(m * H)) (m * H) 0 (n * D) = bound n m D H := by
    unfold cross bound; rw [zero_sub, neg_neg, add_comm]
  have := bound_mem hn hD hM
  rw [e, clamp01_of_mem this.1 this.2]

theorem repeat_below (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hD : 0 < D) (hM : 0 < m * H)
    (below : b * (m * H) < a * (n * D)) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (twoVal K b (-(m * H)) (m * H) a 0 (n * D)) t ↔ t ≤ bound n m D H := by
  rw [twoGroup_permitted_iff_of_lt hb ha hM (mul_pos hn hD) below ht, clamp_cross hn.le hD.le hM]

theorem repeat_at (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hD : 0 < D) (hM : 0 < m * H)
    (at_ : b * (m * H) = a * (n * D)) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (twoVal K b (-(m * H)) (m * H) a 0 (n * D)) t ↔ t = bound n m D H := by
  rw [twoGroup_permitted_iff_of_eq hb ha hM (mul_pos hn hD) at_ ht, clamp_cross hn.le hD.le hM]

theorem repeat_above (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hD : 0 < D) (hM : 0 < m * H)
    (above : a * (n * D) < b * (m * H)) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (twoVal K b (-(m * H)) (m * H) a 0 (n * D)) t ↔ bound n m D H ≤ t := by
  rw [twoGroup_permitted_iff hb ha hM (mul_pos hn hD) above ht, clamp_cross hn.le hD.le hM]

end Repeat

section One

variable {a A c : ι → ℝ} {b V S t : ℝ}

def checkVal (I : Finset ι) (a A c : ι → ℝ) (b V S : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  b * φ (V + t * S) + ∑ i ∈ I, a i * φ (A i - t * c i)

theorem checkVal_eq : checkVal I a A c b V S = lineVal (insertNone I) (fun o => o.elim b a) (fun o => o.elim V A)
    fun o => o.elim S fun i => -c i := by
  funext φ t
  simp only [checkVal, lineVal, Finset.sum_insertNone, Option.elim]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [mul_neg, ← sub_eq_add_neg]

theorem one_chance_left_iff (ha : ∀ i ∈ I, 0 ≤ a i) (hc : ∀ i ∈ I, 0 ≤ c i) (hb : 0 < b) (hS : 0 < S)
    (below : b * S < ∑ i ∈ I, a i * c i) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (checkVal I a A c b V S) t ↔
      t = 0 ∨ ∑ i ∈ I, (if A i - t * c i < V + t * S then a i * c i else 0) < b * S := by
  have hw : ∀ o ∈ insertNone I, 0 ≤ o.elim b a := fun o ho => by
    cases o with
    | none => exact hb.le
    | some i => exact ha i (Finset.some_mem_insertNone.1 ho)
  rw [checkVal_eq, left_iff hw ⟨none, by simp, hb, hS.ne'⟩ ht]
  have hup : ¬ Rise (insertNone I) (fun o => o.elim b a) (fun o => o.elim V A + t * o.elim S fun i => -c i)
      fun o => o.elim S fun i => -c i := by
    intro hR
    have := hR.total
    simp only [Finset.sum_insertNone, Option.elim, mul_neg, Finset.sum_neg_distrib] at this
    linarith
  have hdown : Rise (insertNone I) (fun o => o.elim b a) (fun o => o.elim V A + t * o.elim S fun i => -c i)
      (fun o => -o.elim S fun i => -c i) ↔ b * S ≤ ∑ i ∈ I, if A i - t * c i < V + t * S then a i * c i else 0 := by
    have hL : ∀ d, ∑ o ∈ insertNone I, (if (-o.elim S fun i => -c i) < 0 ∧ (o.elim V A + t * o.elim S fun i => -c i) ≤ d
        then o.elim b a * -(-o.elim S fun i => -c i) else 0) = if V + t * S ≤ d then b * S else 0 := fun d => by
      rw [Finset.sum_insertNone, Finset.sum_eq_zero fun i hi => ?_, add_zero]
      · simp [hS]
      · simp [not_lt.2 (hc i hi)]
    have hRr : ∀ d, ∑ o ∈ insertNone I, (if 0 < (-o.elim S fun i => -c i) ∧ (o.elim V A + t * o.elim S fun i => -c i) < d
        then o.elim b a * (-o.elim S fun i => -c i) else 0) = ∑ i ∈ I, if A i - t * c i < d then a i * c i else 0 :=
      fun d => by
      rw [Finset.sum_insertNone]
      have h0 : ¬ 0 < -S := by linarith
      simp only [Option.elim, h0, false_and, ite_false, zero_add, neg_neg, mul_neg, ← sub_eq_add_neg]
      refine Finset.sum_congr rfl fun i hi => ?_
      rcases (hc i hi).eq_or_lt with h | h
      · simp [← h]
      · simp [h]
    unfold Rise
    simp only [hL, hRr]
    constructor
    · intro h
      simpa using h (V + t * S)
    · intro h d
      split_ifs with hd
      · refine h.trans (Finset.sum_le_sum fun i hi => ?_)
        have := mul_nonneg (ha i hi) (hc i hi)
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (h1.trans_le hd) h2
        · exact this
        · exact le_rfl
      · exact Finset.sum_nonneg fun i hi => by
          split_ifs
          · exact mul_nonneg (ha i hi) (hc i hi)
          · exact le_rfl
  rw [hdown, not_le]
  exact ⟨fun h => h.2, fun h => ⟨Or.inr hup, h⟩⟩

variable {n : ι → ℝ} {m D H : ℝ}

theorem bound_lt_iff {k : ℝ} (hk : 0 ≤ k) (hD : 0 ≤ D) (hM : 0 < m * H) :
    bound k m D H < t ↔ 0 - t * (k * D) < -(m * H) + t * (m * H) := by
  unfold bound
  rw [div_lt_iff₀ (by linarith [mul_nonneg hk hD])]
  constructor <;> intro h <;> linarith

theorem unequal_checks_iff (ha : ∀ i ∈ I, 0 ≤ a i) (hn : ∀ i ∈ I, 0 ≤ n i) (hD : 0 ≤ D) (hb : 0 < b) (hM : 0 < m * H)
    (below : b * (m * H) < ∑ i ∈ I, a i * (n i * D)) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (checkVal I a (fun _ => 0) (fun i => n i * D) b (-(m * H)) (m * H)) t ↔
      ∑ i ∈ I, (if bound (n i) m D H < t then a i * (n i * D) else 0) < b * (m * H) := by
  rw [one_chance_left_iff ha (fun i hi => mul_nonneg (hn i hi) hD) hb hM below ht]
  have e : ∑ i ∈ I, (if (0 : ℝ) - t * (n i * D) < -(m * H) + t * (m * H) then a i * (n i * D) else 0) =
      ∑ i ∈ I, if bound (n i) m D H < t then a i * (n i * D) else 0 :=
    Finset.sum_congr rfl fun i hi => by simp only [bound_lt_iff (hn i hi) hD hM]
  rw [e]
  refine ⟨fun h => h.elim (fun h0 => ?_) id, Or.inr⟩
  rw [h0, Finset.sum_eq_zero fun i hi => ite_eq_right (not_lt.2 (bound_mem (hn i hi) hD hM).1)]
  exact mul_pos hb hM

theorem left_of_most (ha : ∀ i ∈ I, 0 ≤ a i) (hn : ∀ i ∈ I, 0 ≤ n i) (hD : 0 ≤ D) (hb : 0 < b) (hM : 0 < m * H)
    (below : b * (m * H) < ∑ i ∈ I, a i * (n i * D)) (ht : t ∈ Set.Icc (0 : ℝ) 1) (h : ∀ i ∈ I, t ≤ bound (n i) m D H) :
    Permitted (checkVal I a (fun _ => 0) (fun i => n i * D) b (-(m * H)) (m * H)) t := by
  rw [unequal_checks_iff ha hn hD hb hM below ht, Finset.sum_eq_zero fun i hi => ite_eq_right (not_lt.2 (h i hi))]
  exact mul_pos hb hM

theorem not_left_of_all (ha : ∀ i ∈ I, 0 ≤ a i) (hn : ∀ i ∈ I, 0 ≤ n i) (hD : 0 ≤ D) (hb : 0 < b) (hM : 0 < m * H)
    (below : b * (m * H) < ∑ i ∈ I, a i * (n i * D)) (ht : t ∈ Set.Icc (0 : ℝ) 1) (h : ∀ i ∈ I, bound (n i) m D H < t) :
    ¬ Permitted (checkVal I a (fun _ => 0) (fun i => n i * D) b (-(m * H)) (m * H)) t := by
  rw [unequal_checks_iff ha hn hD hb hM below ht, Finset.sum_congr rfl fun i hi => ite_eq_left (h i hi)]
  exact not_lt.2 below.le

theorem group_search_iff {d : ℝ} (ha : ∀ i ∈ I, 0 ≤ a i) (hc : ∀ i ∈ I, 0 ≤ c i) (hb : 0 < b) (hd : 0 < d) (hH : 0 < H)
    (below : b * (d * H) < ∑ i ∈ I, a i * c i) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (checkVal I a (fun _ => 0) c b (-H) (d * H)) t ↔
      ∑ i ∈ I, (if H / (c i + d * H) < t then a i * c i else 0) < b * (d * H) := by
  have hdH := mul_pos hd hH
  rw [one_chance_left_iff ha hc hb hdH below ht]
  have e : ∑ i ∈ I, (if (0 : ℝ) - t * c i < -H + t * (d * H) then a i * c i else 0) =
      ∑ i ∈ I, if H / (c i + d * H) < t then a i * c i else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have : (0 : ℝ) - t * c i < -H + t * (d * H) ↔ H / (c i + d * H) < t := by
      rw [div_lt_iff₀ (by linarith [hc i hi])]; constructor <;> intro h <;> linarith
    simp only [this]
  rw [e]
  refine ⟨fun h => h.elim (fun h0 => ?_) id, Or.inr⟩
  rw [h0, Finset.sum_eq_zero fun i hi => ite_eq_right (not_lt.2 (div_nonneg hH.le (by linarith [hc i hi])))]
  exact mul_pos hb hdH

theorem search_of_all_iff {d : ℝ} (ha : ∀ i ∈ I, 0 ≤ a i) (hc : ∀ i ∈ I, 0 ≤ c i) (hb : 0 < b) (hd : 0 < d) (hH : 0 < H)
    (below : b * (d * H) < ∑ i ∈ I, a i * c i) :
    Permitted (checkVal I a (fun _ => 0) c b (-H) (d * H)) 1 ↔
      ∑ i ∈ I, (if (1 - d) * H < c i then a i * c i else 0) < b * (d * H) := by
  rw [group_search_iff ha hc hb hd hH below ⟨zero_le_one, le_rfl⟩]
  have e : ∑ i ∈ I, (if H / (c i + d * H) < 1 then a i * c i else 0) =
      ∑ i ∈ I, if (1 - d) * H < c i then a i * c i else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have : H / (c i + d * H) < 1 ↔ (1 - d) * H < c i := by
      rw [div_lt_one (by linarith [hc i hi, mul_pos hd hH])]; constructor <;> intro h <;> linarith
    simp only [this]
  rw [e]

theorem search_of_all_equal {d k : ℝ} (ha : ∀ i ∈ I, 0 ≤ a i) (hk : 0 ≤ k) (hb : 0 < b) (hd : 0 < d) (hH : 0 < H)
    (below : b * (d * H) < ∑ i ∈ I, a i * k) :
    Permitted (checkVal I a (fun _ => 0) (fun _ => k) b (-H) (d * H)) 1 ↔ k ≤ (1 - d) * H := by
  rw [search_of_all_iff ha (fun _ _ => hk) hb hd hH below]
  by_cases h : (1 - d) * H < k
  · simp only [h, ite_true, not_le.2 h, iff_false, not_lt]; exact below.le
  · simp only [h, ite_false, Finset.sum_const_zero, not_lt.1 h, iff_true]; exact mul_pos hb (mul_pos hd hH)

end One

section Own

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {a b c h t : κ → ℝ} {k : κ} {u : ℝ}

def lvl (c h t : κ → ℝ) : κ ⊕ κ → ℝ := Sum.elim (fun k => -(t k * c k)) fun k => -((1 - t k) * h k)

theorem own_chance_beaten (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hak : 0 < a k) (hc : 0 < c k) (hh : 0 < h k)
    (below : b k * h k ≤ a k * c k) (ht : h k / (c k + h k) < t k) :
    Sup univ (Sum.elim a b) (lvl c h (Function.update t k (h k / (c k + h k)))) (lvl c h t) := by
  set u := h k / (c k + h k) with hu
  have hcross : u * c k = (1 - u) * h k := by rw [hu]; field_simp; ring
  have h1 : u * c k < t k * c k := mul_lt_mul_of_pos_right ht hc
  have h2 : (1 - t k) * h k < (1 - u) * h k := mul_lt_mul_of_pos_right (by linarith) hh
  have hsame : ∀ j, j ≠ k → Function.update t k u j = t j := fun j hj => Function.update_of_ne hj _ _

  have hg' : ∀ i, lvl c h t i < lvl c h (Function.update t k u) i → i = Sum.inl k := by
    rintro (j | j) hj <;> simp only [lvl, Sum.elim_inl, Sum.elim_inr] at hj <;> by_cases e : j = k
    · rw [e]
    · rw [hsame j e] at hj; exact absurd hj (lt_irrefl _)
    · rw [e, Function.update_self] at hj; linarith
    · rw [hsame j e] at hj; exact absurd hj (lt_irrefl _)
  have hl' : ∀ i, lvl c h (Function.update t k u) i < lvl c h t i → i = Sum.inr k := by
    rintro (j | j) hj <;> simp only [lvl, Sum.elim_inl, Sum.elim_inr] at hj <;> by_cases e : j = k
    · rw [e, Function.update_self] at hj; linarith
    · rw [hsame j e] at hj; exact absurd hj (lt_irrefl _)
    · rw [e]
    · rw [hsame j e] at hj; exact absurd hj (lt_irrefl _)
  refine ExchangeMoves.exchange_sup (fun i _ => ?_) ?_ ?_ (Or.inr ⟨Sum.inl k, mem_univ _, hak, ?_, ?_⟩)
  · rcases i with j | j
    · exact ha j
    · exact hb j
  · intro i _ j _ hg hl
    rw [hg' i hg, hl' j hl]
    simp only [lvl, Sum.elim_inl, Sum.elim_inr, Function.update_self]
    constructor <;> linarith
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [lvl, Sum.elim_inl, Sum.elim_inr]
    rw [← sub_nonneg, add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Fintype.sum_eq_single k fun j hj => by rw [hsame j hj, sub_self],
      Fintype.sum_eq_single k fun j hj => by rw [hsame j hj, sub_self]]
    simp only [Function.update_self]
    nlinarith [mul_nonneg (sub_nonneg.2 ht.le) (sub_nonneg.2 below)]
  · simp only [lvl, Sum.elim_inl, Function.update_self]; linarith
  · intro j _ hl
    rw [hl' j hl]
    simp only [lvl, Sum.elim_inl, Sum.elim_inr, Function.update_self]
    linarith

theorem own_chance_left (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hbk : 0 < b k) (hc : 0 < c k) (hh : 0 < h k)
    (below : b k * h k < a k * c k) (ht : t k ≤ h k / (c k + h k)) :
    ¬ Sup univ (Sum.elim a b) (lvl c h (Function.update t k u)) (lvl c h t) := by
  have hsame : ∀ j, j ≠ k → Function.update t k u j = t j := fun j hj => Function.update_of_ne hj _ _
  have hcross : t k * c k ≤ (1 - t k) * h k := by
    rw [le_div_iff₀ (by linarith)] at ht; linarith
  intro hs
  rcases lt_trichotomy u (t k) with hlt | heq | hgt
  · refine NewLow.not_sup_of_new_low (c := -((1 - t k) * h k)) (j := Sum.inr k) (fun i _ => ?_) (fun i _ => ?_)
      (mem_univ _) hbk le_rfl ?_ hs
    · rcases i with j | j
      · exact ha j
      · exact hb j
    · rcases i with j | j <;> simp only [lvl, Sum.elim_inl, Sum.elim_inr] <;> rcases eq_or_ne j k with rfl | hj
      · exact Or.inr (by linarith)
      · exact Or.inl (by rw [hsame j hj])
      · exact Or.inr le_rfl
      · exact Or.inl (by rw [hsame j hj])
    · simp only [lvl, Sum.elim_inr, Function.update_self]
      have := mul_lt_mul_of_pos_right hlt hh
      linarith
  · rw [heq, Function.update_eq_self] at hs; exact not_sup_self hs
  · have := hs.1.mean
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simp only [lvl, Sum.elim_inl, Sum.elim_inr] at this
    rw [← sub_nonneg, add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Fintype.sum_eq_single k fun j hj => by rw [hsame j hj, sub_self],
      Fintype.sum_eq_single k fun j hj => by rw [hsame j hj, sub_self]] at this
    simp only [Function.update_self] at this
    nlinarith [mul_pos (sub_pos.2 hgt) (sub_pos.2 below)]

end Own

theorem within_bounds_beaten : Sup univ (Sum.elim (fun _ : Fin 2 => 2) fun _ => 1)
    (lvl (fun _ => 1) (fun _ => 1) ![1 / 4, 1 / 4]) (lvl (fun _ => 1) (fun _ => 1) ![0, 1 / 2]) := by
  have key : ∀ (t : Fin 2 → ℝ) (d : ℝ), ∑ i, Sum.elim (fun _ : Fin 2 => (2 : ℝ)) (fun _ => 1) i *
      min (lvl (fun _ => 1) (fun _ => 1) t i) d = 2 * min (-(t 0 * 1)) d + 2 * min (-(t 1 * 1)) d +
        (1 * min (-((1 - t 0) * 1)) d + 1 * min (-((1 - t 1) * 1)) d) := fun t d => by
    rw [Fintype.sum_sum_type]; simp only [lvl, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two]
  rw [sup_iff_caps]
  simp only [key, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun d => ?_, -1 / 4, ?_⟩
  · norm_num
    rcases min_cases (0 : ℝ) d with h1 | h1 <;> rcases min_cases (-(1 / 2) : ℝ) d with h2 | h2 <;>
      rcases min_cases (-1 : ℝ) d with h3 | h3 <;> rcases min_cases (-(1 / 4) : ℝ) d with h4 | h4 <;>
      rcases min_cases (-(3 / 4) : ℝ) d with h5 | h5 <;> linarith
  · norm_num [min_def]

section Numbers

example {K : (ℝ → ℝ) → ℝ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Permitted (twoVal K 1 (-(1 * 1)) (1 * 1) 3 0 (4 * 1)) t ↔ t ≤ 1 / 5) ∧
      (Permitted (twoVal K 1 (-(1 * 1)) (1 * 1) 3 0 (1 * 1)) t ↔ t ≤ 1 / 2) := by
  constructor
  · rw [repeat_below (by norm_num) one_pos (by norm_num) one_pos (by norm_num) (by norm_num) ht]
    norm_num [bound]
  · rw [repeat_below (by norm_num) one_pos one_pos one_pos (by norm_num) (by norm_num) ht]
    norm_num [bound]

example {K : (ℝ → ℝ) → ℝ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Permitted (twoVal K 2 (-(1 * 1)) (1 * 1) 1 0 (2 * 1)) t ↔ t = 1 / 3) ∧
      (Permitted (twoVal K 3 (-(1 * 1)) (1 * 1) 1 0 (2 * 1)) t ↔ 1 / 3 ≤ t) := by
  constructor
  · rw [repeat_at one_pos (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num) ht]; norm_num [bound]
  · rw [repeat_above one_pos (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num) ht]; norm_num [bound]

example : Permitted (checkVal univ ![4, 1 / 8, 1 / 12] (fun _ => 0) (fun i => ![1, 2, 6] i * 1) 1 (-(1 * 1)) (1 * 1)) (2 / 5) ∧
    ¬ Permitted (checkVal univ ![4, 1 / 8, 1 / 12] (fun _ => 0) (fun i => ![1, 2, 6] i * 1) 1 (-(1 * 1)) (1 * 1)) (3 / 5) := by
  have ha : ∀ i ∈ (univ : Finset (Fin 3)), (0 : ℝ) ≤ ![4, 1 / 8, 1 / 12] i := fun i _ => by fin_cases i <;> norm_num
  have hn : ∀ i ∈ (univ : Finset (Fin 3)), (0 : ℝ) ≤ ![1, 2, 6] i := fun i _ => by fin_cases i <;> norm_num
  have below : (1 : ℝ) * (1 * 1) < ∑ i, ![4, 1 / 8, 1 / 12] i * (![1, 2, 6] i * 1) := by
    simp [Fin.sum_univ_three]; norm_num
  rw [unequal_checks_iff ha hn zero_le_one one_pos (by norm_num) below (by norm_num),
    unequal_checks_iff ha hn zero_le_one one_pos (by norm_num) below (by norm_num)]
  simp only [Fin.sum_univ_three, bound]
  constructor <;> norm_num [Matrix.cons_val_two]

example : Permitted (checkVal univ (fun _ : Fin 2 => 1) (fun _ => 0) (fun _ => 2) 1 (-2) 1) (2 / 3) := by
  rw [one_chance_left_iff (fun _ _ => zero_le_one) (fun _ _ => zero_le_two) one_pos one_pos (by norm_num) (by norm_num)]
  right; norm_num

example : Permitted (checkVal univ (fun _ : Fin 10 => 1) (fun _ => 0) (fun _ => 1 / 2) 1 (-2) (1 / 2 * 2)) 1 ∧
    ¬ Permitted (checkVal univ (fun _ : Fin 10 => 1) (fun _ => 0) (fun _ => 2) 1 (-2) (1 / 2 * 2)) 1 := by
  rw [search_of_all_equal (fun _ _ => zero_le_one) (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num),
    search_of_all_equal (fun _ _ => zero_le_one) (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : Sup univ (Sum.elim (fun _ => 2) fun _ => 1)
      (lvl ![4, 1] (fun _ => 1) (Function.update (fun _ : Fin 2 => 1 / 2) 0 (1 / (4 + 1)))) (lvl ![4, 1] (fun _ => 1) fun _ => 1 / 2) ∧
    ∀ u, ¬ Sup univ (Sum.elim (fun _ => 2) fun _ => 1)
      (lvl ![4, 1] (fun _ => 1) (Function.update (fun _ : Fin 2 => 1 / 2) 1 u)) (lvl ![4, 1] (fun _ => 1) fun _ => 1 / 2) := by
  constructor
  · have := own_chance_beaten (a := fun _ : Fin 2 => 2) (b := fun _ => 1) (c := ![4, 1]) (h := fun _ => 1) (t := fun _ => 1 / 2)
      (k := 0) (fun _ => zero_le_two) (fun _ => zero_le_one) two_pos (by norm_num) one_pos (by norm_num) (by norm_num)
    simpa using this
  · exact fun u => own_chance_left (fun _ => zero_le_two) (fun _ => zero_le_one) one_pos (by norm_num) one_pos (by norm_num)
      (by norm_num)

theorem table_left_iff (cap : Lex.Checks.TwoOffices.world.Being → Prop) (e s : Fin 5 → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ¬ (SureTable.con fun (t : ℝ) (i : Fin 5) => e i + t * s i).SuperiorAPG cap u t) ↔
      Permitted (lineVal univ (fun _ => 1) e s) t :=
  contract_left_iff (C := SureTable.con fun (t : ℝ) (i : Fin 5) => e i + t * s i) (law := fun t => t)
    (fun u t => SureTable.onLots cap u t) ht

example (cap : Lex.Checks.TwoOffices.world.Being → Prop) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ¬ (SureTable.con fun (t : ℝ) (i : Fin 5) => (![-1, 0, 0, 0, 0] : Fin 5 → ℝ) i +
      t * (![1, -4, -4, -4, -4] : Fin 5 → ℝ) i).SuperiorAPG cap u t) ↔ t ≤ 1 / 5 := by
  rw [table_left_iff cap _ _ ht]
  have e : lineVal univ (fun _ : Fin 5 => 1) ![-1, 0, 0, 0, 0] ![1, -4, -4, -4, -4] =
      twoVal (fun _ => 0) 1 (-(1 * 1)) (1 * 1) 4 0 (4 * 1) := by
    funext φ t
    simp [lineVal, twoVal, Fin.sum_univ_five]; ring_nf
  rw [e, repeat_below (by norm_num) one_pos (by norm_num) one_pos (by norm_num) (by norm_num) ht]
  norm_num [bound]

end Numbers

end Lex.RepeatedChecks
