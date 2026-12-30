import Lex.ExchangeMoves
import Lex.Family
import Lex.VeilAnimals

namespace Lex.LossesCompared

open Finset Contract FiniteLots

variable {W : World} {C : Contract W}

section Rule

variable {ι : Type*} {P : Finset ι} {w x y : ι → ℝ} {a b : C.Law}

theorem exchange_iff (hw : ∀ i ∈ P, 0 ≤ w i)
    (hx : ∀ i ∈ P, ∀ j ∈ P, y i < x i → x j < y j → y i ≤ x j ∧ x i ≤ y j) :
    Weak P w x y ↔ ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * x i :=
  ⟨Weak.mean, ExchangeMoves.exchange_weak hw hx⟩

theorem exchange_prefers_iff (h : OnLots C (C.welfare a) (C.welfare b) P w x y) (hw : ∀ i ∈ P, 0 ≤ w i)
    (hx : ∀ i ∈ P, ∀ j ∈ P, y i < x i → x j < y j → y i ≤ x j ∧ x i ≤ y j) :
    C.Prefers a b ↔ ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * x i := (prefersP_iff h).trans (exchange_iff hw hx)

end Rule

section Sanctions

theorem transfer_can_win : Sup univ ![1 / 100, 99 / 100, 1] ![10 - 8, 10, 1] ![10, 10, 1 - 1] := by
  refine ExchangeMoves.exchange_sup (fun i _ => ?_) (fun i _ j _ => ?_) ?_ (Or.inl ?_)
  · fin_cases i <;> norm_num
  · fin_cases i <;> fin_cases j <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · simp [Fin.sum_univ_three]; norm_num

variable {ι : Type*} {P : Finset ι} {w a b : ι → ℝ} {u : ℝ}

theorem errors_iff : Weak P w (fun i => u - a i) (fun i => u - b i) ↔
    ∀ k, ∑ i ∈ P, w i * max (a i - k) 0 ≤ ∑ i ∈ P, w i * max (b i - k) 0 := by
  have e : ∀ (c : ι → ℝ) (k : ℝ), ∑ i ∈ P, w i * min (u - c i) (u - k) =
      ∑ i ∈ P, w i * (u - k) - ∑ i ∈ P, w i * max (c i - k) 0 := fun c k => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (c i) k with h | h
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
  rw [weak_iff_caps]
  constructor
  · intro h k
    have := h (u - k)
    rw [e, e] at this; linarith
  · intro h k
    have := h (u - k)
    have e' := fun c => e c (u - k)
    simp only [sub_sub_cancel] at e'
    rw [e', e']; linarith

theorem errors_unlike_levels :
    Sup univ (fun _ => 1) ![3, 7 - 3] ![3 - 3, 7] ∧
      (∀ k : ℝ, ∑ i, max (![(2 : ℝ), 0] i - k) 0 ≤ ∑ i, max (![(0 : ℝ), 3] i - k) 0) ∧
      ¬ Weak univ (fun _ => 1) ![3 - 2, 7] ![3, 7 - 3] ∧ ¬ Weak univ (fun _ => 1) ![3, 7 - 3] ![3 - 2, 7] := by
  refine ⟨ExchangeMoves.exchange_sup (fun _ _ => zero_le_one) (fun i _ j _ => ?_) ?_ (Or.inr ⟨0, mem_univ _, one_pos, ?_, fun j _ => ?_⟩),
    fun k => ?_, fun h => ?_, fun h => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · simp [Fin.sum_univ_two]
  · norm_num
  · fin_cases j <;> norm_num
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : max ((2 : ℝ) - k) 0 ≤ max (3 - k) 0 := max_le_max_right 0 (by linarith)
    linarith
  · have := weak_iff_caps.1 h 3
    simp [Fin.sum_univ_two] at this
    norm_num at this
  · have := weak_iff_caps.1 h 7
    simp [Fin.sum_univ_two] at this
    norm_num at this

theorem lighter_iff {n a b u S m H : ℝ} (hab : a ≤ b) (hbn : b ≤ n) (hm0 : 0 ≤ m) (hH0 : 0 ≤ H) (hH : H ≤ S) :
    Weak univ ![n - b, b - a, n - b, b - a] ![u - m, u - m, u - H, u - H] ![u - S, u, u - H, u] ↔
      (b - a) * H ≤ (n - b) * S - (n - a) * m := by
  rw [exchange_iff (fun i _ => by fin_cases i <;> simp <;> linarith) (fun i _ j _ => by
    fin_cases i <;> fin_cases j <;> simp <;> intros <;> constructor <;> linarith)]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  constructor <;> intro h <;> nlinarith

theorem lighter_numbers :
    Weak univ ![10 - 2, 2 - 1, 10 - 2, 2 - 1] ![0 - 1, 0 - 1, 0 - 5, 0 - 5] ![0 - 6, 0, 0 - 5, 0] ∧
      ¬ Weak univ ![10 - 8, 8 - 1, 10 - 8, 8 - 1] ![0 - 1, 0 - 1, 0 - 5, 0 - 5] ![0 - 6, 0, 0 - 5, 0] ∧
      ¬ Weak univ ![10 - 8, 8 - 1, 10 - 8, 8 - 1] ![0 - 6, 0, 0 - 5, 0] ![0 - 1, 0 - 1, 0 - 5, 0 - 5] ∧
      Weak univ ![10 - 10, 10 - 1, 10 - 10, 10 - 1] ![0 - 6, 0, 0 - 5, 0] ![0 - 1, 0 - 1, 0 - 5, 0 - 5] := by
  refine ⟨(lighter_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    fun h => ?_, fun h => ?_, fun φ hφ => ?_⟩
  · have := (lighter_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h
    norm_num at this
  · have := weak_iff_caps.1 h (-5)
    simp [Fin.sum_univ_four] at this
    norm_num at this
  · have h1 : φ (-1) ≤ φ 0 := hφ.1 (by norm_num)
    have h2 : φ (-5) ≤ φ 0 := hφ.1 (by norm_num)
    simp [Fin.sum_univ_four]
    linarith

end Sanctions

section Moved

variable {ι : Type*} {P : Finset ι} {w x y : ι → ℝ} {a b : C.Law}

theorem moved_never_superior (h : OnLots C (C.welfare a) (C.welfare b) P w x y)
    (ht : ∑ i ∈ P, w i * x i < ∑ i ∈ P, w i * y i) : ¬ C.Superior a b := fun hs =>
  absurd ((superior_iff h).1 hs).1.mean (not_le.2 ht)

theorem moved_choosers_split : ¬ Sup univ (fun _ => 1) ![2, 6, 3] ![0, 8, 5] ∧ ¬ Sup univ (fun _ => 1) ![0, 8, 5] ![2, 6, 3] := by
  constructor
  · intro h
    have := h.1.mean
    simp [Fin.sum_univ_three] at this
    norm_num at this
  · intro h
    have := weak_iff_caps.1 h.1 2
    simp [Fin.sum_univ_three] at this
    norm_num at this

end Moved

section Voidable

variable {lV lN : C.Law} {p q : W.Being} {keep : C.State → Prop} {g h : C.State → ℝ}

theorem withdrawal_beats_void (hin : ∀ s, keep s → C.welfare lV s p = C.welfare lN s p + g s ∧
      C.welfare lV s q = C.welfare lN s q + h s ∧ 0 ≤ g s ∧ 0 ≤ h s)
    (hout : ∀ s, ¬ keep s → C.welfare lV s p = C.welfare lN s p ∧ C.welfare lV s q = C.welfare lN s q)
    (hrest : ∀ s b, b ≠ p → b ≠ q → C.welfare lV s b = C.welfare lN s b) (hsome : ∃ s, keep s ∧ (0 < g s ∨ 0 < h s)) :
    C.ParetoBetter lV lN ∧ C.Superior lV lN ∧ (lV ∈ C.feasible → ¬ C.Justified lN) := by
  have hP : C.ParetoBetter lV lN := by
    refine ⟨fun s b => ?_, ?_⟩
    · by_cases hb : b = p
      · rw [hb]
        by_cases hk : keep s
        · linarith [(hin s hk).1, (hin s hk).2.2.1]
        · exact (hout s hk).1.ge
      · by_cases hb' : b = q
        · rw [hb']
          by_cases hk : keep s
          · linarith [(hin s hk).2.1, (hin s hk).2.2.2]
          · exact (hout s hk).2.ge
        · exact (hrest s b hb hb').ge
    · obtain ⟨s, hk, h' | h'⟩ := hsome
      · exact ⟨s, p, by linarith [(hin s hk).1]⟩
      · exact ⟨s, q, by linarith [(hin s hk).2.1]⟩
  exact ⟨hP, superior_of_paretoBetter hP, fun hf => not_justified_of_superior hf (superior_of_paretoBetter hP)⟩

theorem printed_rule_can_lose : Sup univ (fun _ => 1) ![6, 3] ![7, 1] ∧ ¬ Weak univ (fun _ => 1) ![7, 1] ![6, 3] := by
  have h : Sup univ (fun _ => 1) ![6, 3] ![7, 1] := by
    refine ExchangeMoves.exchange_sup (fun _ _ => zero_le_one) (fun i _ j _ => ?_) ?_ (Or.inl ?_)
    · fin_cases i <;> fin_cases j <;> norm_num
    · simp [Fin.sum_univ_two]; norm_num
    · simp [Fin.sum_univ_two]; norm_num
  refine ⟨h, fun h' => ?_⟩
  obtain ⟨φ, hφ, hlt⟩ := h.2
  exact absurd (h' φ hφ) (not_le.2 hlt)

end Voidable

section Pairs

theorem adds_prefers_iff {l m : C.Law} {r d b L g : ℝ} (hr : 0 < r)
    (h : OnLots C (C.welfare l) (C.welfare m) univ (fun _ : Fin 2 => r) ![d + L, b - g] ![d, b]) :
    C.Prefers l m ↔ min d b ≤ min (d + L) (b - g) ∧ g ≤ L := by
  refine (prefersP_iff h).trans ?_
  have h1 := VeilAnimals.two_point_iff ![d + L, b - g] ![d, b]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  have h2 : Weak univ (fun _ : Fin 2 => r) ![d + L, b - g] ![d, b] ↔
      ∀ φ : ℝ → ℝ, Chooser φ → φ d + φ b ≤ φ (d + L) + φ (b - g) := by
    refine forall₂_congr fun φ _ => ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← mul_add]
    exact mul_le_mul_iff_right₀ hr
  rw [h2, h1]
  exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩

theorem adds_prefers {l m : C.Law} {r d b L g : ℝ} (hr : 0 < r) (hg : 0 ≤ g) (hgL : g ≤ L) (hb : d ≤ b - g)
    (h : OnLots C (C.welfare l) (C.welfare m) univ (fun _ : Fin 2 => r) ![d + L, b - g] ![d, b]) : C.Prefers l m :=
  (adds_prefers_iff hr h).2 ⟨by rw [min_eq_left (by linarith)]; exact le_min (by linarith) hb, hgL⟩

theorem dear_bargain_fails : (3 : ℝ) ≤ 10 - 5 ∧ ¬ Weak univ (fun _ => 1) ![3 + 1, 10 - 5] ![3, 10] := by
  refine ⟨by norm_num, fun h => ?_⟩
  have := h.mean
  norm_num [Fin.sum_univ_two] at this

theorem two_states_iff {q x y H g : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hg : 0 ≤ g) (hb : x ≤ y - g) (ha : x + H ≤ y) :
    Weak univ ![q, 1 - q] ![x + H, y - g] ![x, y] ↔ (1 - q) * g ≤ q * H := by
  rw [exchange_iff (fun i _ => by fin_cases i <;> simp <;> linarith) (fun i _ j _ => by
    fin_cases i <;> fin_cases j <;> simp <;> intros <;> constructor <;> linarith)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> nlinarith

theorem wider_circle {ι : Type*} [DecidableEq ι] {P S : Finset ι} {w u : ι → ℝ} {z z' : ℝ} (hw : ∀ i ∈ P, 0 ≤ w i)
    (hsum : ∑ i ∈ P, w i * min (u i) z' = ∑ i ∈ P, w i * (if i ∈ S then min (u i) z else u i)) :
    Weak P w (fun i => min (u i) z') (fun i => if i ∈ S then min (u i) z else u i) := by
  rcases le_total z z' with hz | hz
  · refine ExchangeMoves.exchange_weak hw (fun i _ j _ h1 h2 => ?_) hsum.ge
    have hi : i ∈ S := by
      by_contra hn
      simp only [hn, ite_false] at h1
      exact absurd h1 (not_lt.2 (min_le_left _ _))
    simp only [hi, ite_true] at h1 ⊢
    have hyi : min (u i) z ≤ z := min_le_right _ _
    have huj : u j ≤ u j := le_rfl
    have hj : z' < u j := by
      by_contra hn
      have e : min (u j) z' = u j := min_eq_left (not_lt.1 hn)
      rw [e] at h2
      split_ifs at h2
      · exact absurd h2 (not_lt.2 (min_le_left _ _))
      · exact lt_irrefl _ h2
    have hjS : j ∉ S := fun hs => by
      simp only [hs, ite_true, min_eq_right hj.le] at h2
      exact absurd h2 (not_lt.2 ((min_le_right _ _).trans hz))
    simp only [hjS, ite_false, min_eq_right hj.le]
    exact ⟨hyi.trans hz, (min_le_right _ _).trans hj.le⟩
  · have hle : ∀ i ∈ P, w i * min (u i) z' ≤ w i * (if i ∈ S then min (u i) z else u i) := fun i hi => by
      refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
      split_ifs
      · exact min_le_min_left _ hz
      · exact min_le_left _ _
    have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hsum
    intro φ _
    refine Finset.sum_le_sum fun i hi => ?_
    rcases (hw i hi).eq_or_lt with h | h
    · rw [← h]; simp
    · refine le_of_eq ?_
      show w i * φ (if i ∈ S then min (u i) z else u i) = w i * φ (min (u i) z')
      rw [← mul_left_cancel₀ h.ne' (heq i hi)]

theorem moved_down_rejected {r x y g : ℝ} (hr : 0 < r) (hg : 0 < g) (hxy : x ≤ y) :
    Sup univ (fun _ : Fin 2 => r) ![x, y] ![x - g, y + g] := by
  refine ExchangeMoves.exchange_sup (fun _ _ => hr.le) (fun i _ j _ => ?_) ?_ (Or.inr ⟨0, mem_univ _, hr, ?_, fun j _ => ?_⟩)
  · fin_cases i <;> fin_cases j <;> simp <;> intros <;> linarith
  · simp [Fin.sum_univ_two]; linarith
  · simp; linarith
  · fin_cases j <;> simp <;> intros <;> linarith

theorem detour_weak {a n d : C.Law} (hle : ∀ s b, C.welfare d s b ≤ C.welfare n s b) :
    (C.Prefers a n → C.Prefers a d) ∧ (C.Superior a n → C.Superior a d) := by
  have h1 : C.Prefers n d := Filter.Eventually.of_forall fun T φ hφ => valueP_le_of_le hle hφ T
  refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
  · filter_upwards [h, h1] with T h2 h3 φ hφ using (h3 φ hφ).trans (h2 φ hφ)
  · filter_upwards [h.1, h1] with T h2 h3 φ hφ using (h3 φ hφ).trans (h2 φ hφ)
  · obtain ⟨φ, hφ, hlt⟩ := h.2
    refine ⟨φ, hφ, ?_⟩
    filter_upwards [hlt, h1] with T h2 h3 using (h3 φ hφ).trans_lt h2

end Pairs

namespace Example

noncomputable def tabP (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then 4 + 3 else 4) else if b = 1 then (if l then 7 - 3 else 7) else 5

example : (SmallTable.mk tabP).Prefers true false := by
  refine (exchange_prefers_iff (ExchangeMoves.table_onLots tabP true false) (fun _ _ => zero_le_one) fun i _ j _ => ?_).2 ?_
  · obtain ⟨s, b⟩ := i; obtain ⟨s', b'⟩ := j
    fin_cases b <;> fin_cases b' <;> norm_num [tabP]
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_five]; norm_num [tabP, Fin.ext_iff]

example : Weak univ ![1 / 4, 1 - 1 / 4] ![1 + 9, 12 - 2] ![1, 12] :=
  (two_states_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example : ¬ Weak univ ![1 / 4, 1 - 1 / 4] ![1 + 9, 14 - 4] ![1, 14] := fun h => by
  have := (two_states_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h
  norm_num at this

example : Weak univ (fun _ : Fin 3 => (1 : ℝ)) (fun i => min (![60, 100, 120] i) 80)
    (fun i => if i ∈ ({0, 1} : Finset (Fin 3)) then min (![60, 100, 120] i) 50 else ![60, 100, 120] i) :=
  wider_circle (fun _ _ => zero_le_one) (by simp [Fin.sum_univ_three]; norm_num)

noncomputable def tabV (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ := if l = true ∧ s = 0 ∧ (b = 0 ∨ b = 1) then 6 else 5

example : ¬ (SmallTable.mk tabV).Justified false := by
  refine (withdrawal_beats_void (C := SmallTable.mk tabV) (lV := true) (lN := false) (p := (0 : Fin 5)) (q := (1 : Fin 5))
    (keep := fun s : Fin 3 => s = 0) (g := fun _ => 1) (h := fun _ => 1) (fun s hs => ?_) (fun s hs => ?_) (fun s b h0 h1 => ?_)
    ⟨(0 : Fin 3), rfl, Or.inl one_pos⟩).2.2 (Set.mem_univ _)
  · show tabV true s 0 = tabV false s 0 + 1 ∧ tabV true s 1 = tabV false s 1 + 1 ∧ _
    simp [tabV, show s = (0 : Fin 3) from hs]; norm_num
  · show tabV true s 0 = tabV false s 0 ∧ tabV true s 1 = tabV false s 1
    simp [tabV, show ¬ s = (0 : Fin 3) from hs]
  · show tabV true s b = tabV false s b
    simp [tabV, show ¬ b = (0 : Fin 5) from h0, show ¬ b = (1 : Fin 5) from h1]

end Example

end Lex.LossesCompared
