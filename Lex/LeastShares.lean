import Lex.IPII
import Lex.SmallTable
import Lex.FiniteLots

namespace Lex.LeastShares

open Finset FiniteLots

variable {ι : Type*} [Fintype ι] {k : ι → ℝ} {J : ℝ}

theorem some_division_iff [Nonempty ι] : (∃ s : ι → ℝ, ∑ i, s i = J ∧ ∀ i, k i ≤ s i) ↔ ∑ i, k i ≤ J := by
  constructor
  · rintro ⟨s, rfl, h⟩; exact sum_le_sum fun i _ => h i
  · intro h
    have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    refine ⟨fun i => k i + (J - ∑ j, k j) / Fintype.card ι, ?_, fun i => ?_⟩
    · rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']; ring
    · have := div_nonneg (sub_nonneg.2 h) hn.le; linarith

theorem equal_parts_iff : (∀ i, k i ≤ J / Fintype.card ι) ↔ ∀ i, k i * Fintype.card ι ≤ J := by
  refine forall_congr' fun i => ?_
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  exact le_div_iff₀ hn

section Law

open Classical in

structure Lost {W : World} (C : Contract W) (equal least : C.Law) (holder : ι → W.Being) (k s : ι → ℝ) (J : ℝ) (use : W.Being → ℝ) (base : C.State → W.Being → ℝ) : Prop where
  inj : Function.Injective holder
  fits : ∀ i, k i ≤ s i
  sum : ∑ i, s i = J
  short : ∃ i, J / Fintype.card ι < k i
  users : ∀ b, 0 ≤ use b
  someUser : ∃ b, 0 < use b
  under_equal : ∀ t b, C.welfare equal t b = base t b
  under_least : ∀ t b, C.welfare least t b = base t b + (∑ i, if holder i = b then s i - k i else 0) + use b
  feasible : least ∈ C.feasible

variable {W : World} {C : Contract W} {equal least : C.Law} {holder : ι → W.Being} {s : ι → ℝ} {use : W.Being → ℝ} {base : C.State → W.Being → ℝ}

theorem Lost.not_justified [Nonempty C.State] (h : Lost C equal least holder k s J use base) : ¬ C.Justified equal := by
  classical
  obtain ⟨t⟩ := ‹Nonempty C.State›
  obtain ⟨b, hb⟩ := h.someUser
  have pos : ∀ b, 0 ≤ ∑ i, if holder i = b then s i - k i else 0 := fun b => sum_nonneg fun i _ => by split_ifs; exacts [sub_nonneg.2 (h.fits i), le_rfl]
  refine Contract.not_justified_of_better h.feasible (fun t b => ?_) ⟨t, b, ?_⟩
  · rw [h.under_equal, h.under_least]; linarith [pos b, h.users b]
  · rw [h.under_equal, h.under_least]; linarith [pos b]

open Classical in

theorem lost_model : ¬ (SmallTable.mk (fun (l : Bool) (_ : Fin 3) (b : Fin 5) => (10 : ℝ) + if l ∧ b = 2 then 1 else 0)).Justified false := by
  have h : Lost (SmallTable.mk (fun (l : Bool) (_ : Fin 3) (b : Fin 5) => (10 : ℝ) + if l ∧ b = 2 then 1 else 0)) false true (fun i : Fin 2 => (![0, 1] i : Fin 5)) ![8, 2] ![8, 2] 10
      (fun b : Fin 5 => if b = 2 then 1 else 0) fun _ _ => 10 :=
    { inj := fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | (exact absurd h (by decide))
      fits := fun _ => le_rfl
      sum := by simp [Fin.sum_univ_two]; norm_num
      short := ⟨0, by norm_num⟩
      users := fun b => by split_ifs <;> norm_num
      someUser := ⟨(2 : Fin 5), by norm_num⟩
      under_equal := fun _ b => by show (10 : ℝ) + _ = 10; simp
      under_least := fun _ b => by show (10 : ℝ) + _ = _; simp
      feasible := Set.mem_univ _ }
  have : Nonempty (SmallTable.mk (fun (l : Bool) (_ : Fin 3) (b : Fin 5) => (10 : ℝ) + if l ∧ b = 2 then 1 else 0)).State := ⟨(0 : Fin 3)⟩
  exact h.not_justified

end Law

noncomputable def even (k : ι → ℝ) (J : ℝ) (i : ι) : ℝ := k i + (J - ∑ j, k j) / Fintype.card ι

theorem even_sum [Nonempty ι] : ∑ i, even k J i = J := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold even
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn]; ring

theorem even_surplus_best {w : ℝ} {s : ι → ℝ} (hs : ∑ i, s i = J) :
    Weak univ (fun _ : ι => (1 : ℝ)) (fun i => w - k i + even k J i) fun i => w - k i + s i := by
  intro φ hφ
  rcases isEmpty_or_nonempty ι with hE | hE
  · simp
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hj := hφ.2.le_map_sum (t := univ) (w := fun _ : ι => (1 : ℝ) / Fintype.card ι) (p := fun i => w - k i + s i) (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp) fun _ _ => Set.mem_univ _
  simp only [smul_eq_mul] at hj
  rw [← mul_sum, ← mul_sum] at hj
  have e1 : 1 / (Fintype.card ι : ℝ) * ∑ i, (w - k i + s i) = w + (J - ∑ j, k j) / Fintype.card ι := by
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hs]; field_simp; ring
  rw [e1] at hj
  have e2 : ∀ i, w - k i + even k J i = w + (J - ∑ j, k j) / Fintype.card ι := fun i => by unfold even; ring
  simp only [e2, one_mul]
  rw [sum_const, card_univ, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left hj hn.le
  rwa [← mul_assoc, mul_one_div_cancel hn.ne', one_mul] at this

theorem even_surplus_sup {w : ℝ} {s : ι → ℝ} (hs : ∑ i, s i = J) (hne : s ≠ even k J) :
    Sup univ (fun _ : ι => (1 : ℝ)) (fun i => w - k i + even k J i) fun i => w - k i + s i := by
  refine ⟨even_surplus_best hs, ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  have : Nonempty ι := ⟨j⟩

  obtain ⟨i, hi⟩ : ∃ i, s i < even k J i := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have h2 : ∑ i, even k J i < ∑ i, s i := sum_lt_sum (fun i _ => h i) ⟨j, mem_univ j, lt_of_le_of_ne (h j) hj.symm⟩
    rw [even_sum, hs] at h2; exact lt_irrefl _ h2
  have e2 : ∀ i, w - k i + even k J i = w + (J - ∑ j, k j) / Fintype.card ι := fun i => by unfold even; ring
  refine ⟨_, chooser_min (w + (J - ∑ j, k j) / Fintype.card ι), sum_lt_sum (fun x _ => ?_) ⟨i, mem_univ i, ?_⟩⟩
  · simp only [e2, one_mul, min_self]; exact min_le_right _ _
  · simp only [e2, one_mul, min_self]
    exact (min_le_left _ _).trans_lt (by rw [← e2 i]; linarith)

theorem equal_parts_even_iff [Nonempty ι] : (∀ i, even k J i = J / Fintype.card ι) ↔ ∀ i j, k i = k j := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro h i j
    have h1 := h i; have h2 := h j
    unfold even at h1 h2; linarith
  · intro h i
    have : ∑ j, k j = Fintype.card ι * k i := by rw [sum_congr rfl fun j _ => h j i, sum_const, card_univ, nsmul_eq_mul]
    unfold even; rw [this]; field_simp; ring

theorem needs_8_and_2 : (∃ s : Fin 2 → ℝ, ∑ i, s i = 10 ∧ ∀ i, ![(8 : ℝ), 2] i ≤ s i) ∧ (¬ ∀ i, ![(8 : ℝ), 2] i ≤ 10 / Fintype.card (Fin 2)) ∧
    even ![(8 : ℝ), 2] 10 = ![8, 2] ∧ even ![(6 : ℝ), 2] 10 = ![7, 3] := by
  refine ⟨some_division_iff.2 (by simp [Fin.sum_univ_two]; norm_num), fun h => ?_, ?_, ?_⟩
  · have := h 0; norm_num at this
  · funext i; fin_cases i <;> norm_num [even, Fin.sum_univ_two]
  · funext i; fin_cases i <;> norm_num [even, Fin.sum_univ_two]

end Lex.LeastShares
