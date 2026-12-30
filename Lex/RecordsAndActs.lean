import Mathlib

namespace Lex.RecordsAndActs

open Finset

variable {ι κ δ : Type*}

section Record

variable [Fintype ι] [Fintype κ] [DecidableEq κ] {D : Finset δ} (hD : D.Nonempty) (loss : δ → ι → ℝ) (tells : ι → κ)

theorem fuller_record : ∑ k, D.inf' hD (fun d => ∑ e with tells e = k, loss d e) ≤ D.inf' hD fun d => ∑ e, loss d e := by
  refine le_inf' _ _ fun d hd => ?_
  rw [← sum_fiberwise univ tells (loss d)]
  exact sum_le_sum fun k _ => inf'_le _ hd

theorem fuller_record_strict {d₀ d₁ : δ} {k₀ : κ} (h₀ : d₀ ∈ D) (h₁ : d₁ ∈ D) (best : D.inf' hD (fun d => ∑ e, loss d e) = ∑ e, loss d₀ e) (worse : ∑ e with tells e = k₀, loss d₁ e < ∑ e with tells e = k₀, loss d₀ e) :
    ∑ k, D.inf' hD (fun d => ∑ e with tells e = k, loss d e) < D.inf' hD fun d => ∑ e, loss d e := by
  rw [best, ← sum_fiberwise univ tells (loss d₀)]
  exact sum_lt_sum (fun k _ => inf'_le _ h₀) ⟨k₀, mem_univ _, (inf'_le _ h₁).trans_lt worse⟩

end Record

section Acts

variable {H : ℕ → ℝ} {g : ℝ}

theorem one_bad_all_bad (h0 : H 0 = 0) (rise : ∀ k, H (k + 1) - H k ≤ H (k + 2) - H (k + 1)) (one : g ≤ H 1) (k : ℕ) : k * g ≤ H k := by
  have inc : ∀ k, g ≤ H (k + 1) - H k := fun k => by
    induction k with
    | zero => simpa [h0] using one
    | succ n ih => exact ih.trans (rise n)
  induction k with
  | zero => simp [h0]
  | succ n ih => push_cast; linarith [inc n]

theorem many_acts_iff {n : ℕ} (hn : 1 ≤ n) (h0 : H 0 = 0) (rise : ∀ k, H (k + 1) - H k ≤ H (k + 2) - H (k + 1)) :
    (∀ q : ℕ → ℝ, (∀ k, 0 ≤ q k) → ∑ k ∈ range (n + 1), q k * (k * g - H k) ≤ 0) ↔ g ≤ H 1 := by
  constructor
  · intro h
    have h1 : 1 ∈ range (n + 1) := mem_range.2 (by omega)
    have := h (fun k => if k = 1 then 1 else 0) fun k => by show (0 : ℝ) ≤ if k = 1 then 1 else 0; split_ifs <;> norm_num
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', if_pos h1, Nat.cast_one] at this
    linarith
  · exact fun h q hq => sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hq k) (sub_nonpos.2 (one_bad_all_bad h0 rise h k))

theorem add_up_less : ((2 : ℝ) ≤ (fun k : ℕ => if k = 0 then (0 : ℝ) else 3) 1 ∧ (fun k : ℕ => if k = 0 then (0 : ℝ) else 3) 2 < 2 * 2) ∧ ((1 : ℝ) < 1 * 2 ∧ (2 : ℝ) * 2 < 5) := by norm_num

end Acts

section Care

variable {I : Finset ι} {c h : ι → ℝ} {i : ι}

def Liable (I : Finset ι) (c h : ι → ℝ) (i : ι) : Prop := ∃ j ∈ I, h j < h i ∧ c j + h j < c i + h i

open Classical in

noncomputable def own (I : Finset ι) (c h : ι → ℝ) (i : ι) : ℝ := c i + if Liable I c h i then h i else 0

theorem efficient_not_liable (best : ∀ j ∈ I, c i + h i ≤ c j + h j) : ¬ Liable I c h i := fun ⟨j, hj, _, hlt⟩ => absurd (best j hj) (not_le.2 hlt)

theorem cheapest_is_efficient (hh : ∀ j ∈ I, 0 ≤ h j) (hi : i ∈ I) (cheap : ∀ j ∈ I, own I c h i ≤ own I c h j) : ∀ j ∈ I, c i + h i ≤ c j + h j := by
  obtain ⟨m, hm, hmin⟩ := exists_min_image I (fun j => c j + h j) ⟨i, hi⟩
  suffices c i + h i ≤ c m + h m from fun j hj => this.trans (hmin j hj)
  have hown : own I c h m = c m := by rw [own, if_neg (efficient_not_liable hmin), add_zero]
  have hc := cheap m hm
  rw [hown, own] at hc
  split_ifs at hc with hl
  · linarith [hh m hm]
  · by_contra hn
    rw [not_le] at hn
    refine hl ⟨m, hm, ?_, hn⟩
    linarith

end Care

section Money

variable [Fintype ι] {v : ι → ℝ → ℝ} {m need spare : ι → ℝ} {l lam : ℝ}

theorem needs_met (up : ∀ b, StrictMono (v b)) (hneed : ∀ b, 0 ≤ need b) (hspare : ∀ b, 0 ≤ spare b)
    (line : ∀ b, v b (m b + need b - spare b) = l) (hlam : 0 ≤ lam) (less : lam * ∑ b, need b < ∑ b, spare b) :
    ∃ take : ι → ℝ, (∀ b, 0 ≤ take b) ∧ (∑ b, take b = lam * ∑ b, need b) ∧ (∀ b, l ≤ v b (m b + need b - take b)) ∧ (∀ b, 0 < spare b → l < v b (m b + need b - take b)) ∧ ∃ b, l < v b (m b + need b - take b) := by
  have hN : 0 ≤ lam * ∑ b, need b := mul_nonneg hlam (sum_nonneg fun b _ => hneed b)
  have hS : 0 < ∑ b, spare b := hN.trans_lt less
  obtain ⟨θ, hθ'⟩ : ∃ θ, θ = lam * (∑ b, need b) / ∑ b, spare b := ⟨_, rfl⟩
  have h0 : 0 ≤ θ := hθ' ▸ div_nonneg hN hS.le
  have h1 : θ < 1 := by rw [hθ', div_lt_one hS]; exact less
  have above : ∀ b, 0 < spare b → l < v b (m b + need b - θ * spare b) := fun b hb => by
    rw [← line b]; exact up b (by nlinarith [mul_pos (sub_pos.2 h1) hb])
  obtain ⟨b, -, hb⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : ι => (0 : ℝ)) (g := spare) (by simpa using hS)
  refine ⟨fun b => θ * spare b, fun b => mul_nonneg h0 (hspare b), ?_, fun b => ?_, above, b, above b hb⟩
  · show ∑ b, θ * spare b = _
    rw [← mul_sum, hθ', div_mul_cancel₀ _ hS.ne']
  · show l ≤ v b (m b + need b - θ * spare b)
    rcases (hspare b).eq_or_lt with h | h
    · rw [← h, mul_zero, ← line b, ← h]
    · exact (above b h).le

end Money

section Allowance

variable {s : Finset ι} {x : ι → ℝ} {B r P T : ℝ}

theorem allowance_eq_tax (hs : s.Nonempty) (hP : ∑ i ∈ s, (P - r * x i) = B) (hT : ∑ _i ∈ s, T = B + ∑ i ∈ s, r * x i) : ∀ i ∈ s, x i + (P - r * x i) = x i + T - r * x i := by
  have e : ∑ _i ∈ s, P = ∑ _i ∈ s, T := by rw [hT, ← hP, sum_sub_distrib]; ring
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at e
  have : P = T := mul_left_cancel₀ (Nat.cast_ne_zero.2 hs.card_ne_zero) e
  intro i _
  rw [this]; ring

theorem allowance_capped (hs : s.Nonempty) (hP : ∑ i ∈ s, max (P - r * x i) 0 = B) (hT : ∑ _i ∈ s, T = B + ∑ i ∈ s, r * x i) : P ≤ T := by
  have e : ∑ _i ∈ s, P ≤ ∑ _i ∈ s, T := by
    rw [hT, ← hP, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by linarith [le_max_left (P - r * x i) 0]
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at e
  exact le_of_mul_le_mul_left e (Nat.cast_pos.2 hs.card_pos)

end Allowance

theorem least_le_average {s : Finset ι} {w u : ι → ℝ} {c : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (one : ∑ i ∈ s, w i = 1) (avg : ∑ i ∈ s, w i * u i ≤ c) : ∃ i ∈ s, u i ≤ c := by
  by_contra hn
  push Not at hn
  have h1 : ∑ i ∈ s, w i * (u i - c) ≤ 0 := by simp only [mul_sub, sum_sub_distrib, ← sum_mul, one, one_mul]; linarith
  have h2 : ∀ i ∈ s, 0 ≤ w i * (u i - c) := fun i hi => mul_nonneg (hw i hi) (sub_pos.2 (hn i hi)).le
  have h3 := (sum_eq_zero_iff_of_nonneg h2).1 (le_antisymm h1 (sum_nonneg h2))
  have h4 : ∑ i ∈ s, w i = 0 := sum_eq_zero fun i hi => (mul_eq_zero.1 (h3 i hi)).resolve_right (sub_pos.2 (hn i hi)).ne'
  rw [one] at h4; exact one_ne_zero h4

theorem floor_split_iff {Z : Set ℝ} (hZ : BddBelow Z) (ne : Z.Nonempty) {c e : ℝ} (hce : c < e) : sInf (insert c Z) < sInf (insert e Z) ↔ c < sInf Z := by
  rw [csInf_insert hZ ne, csInf_insert hZ ne]
  constructor
  · intro h
    by_contra hn
    rw [not_lt] at hn
    rw [inf_eq_right.2 hn, inf_eq_right.2 (hn.trans hce.le)] at h
    exact lt_irrefl _ h
  · intro h
    rw [inf_eq_left.2 h.le]
    exact lt_inf_iff.2 ⟨hce, h⟩

section Example

example : ∑ k : Fin 2, ({0, 1} : Finset (Fin 2)).inf' (by simp) (fun d => ∑ e : Fin 4 with (![0, 0, 1, 1] : Fin 4 → Fin 2) e = k, (![![0, 64, 0, 64], ![152, 0, 8, 0]] : Fin 2 → Fin 4 → ℝ) d e) <
    ({0, 1} : Finset (Fin 2)).inf' (by simp) fun d => ∑ e, (![![0, 64, 0, 64], ![152, 0, 8, 0]] : Fin 2 → Fin 4 → ℝ) d e := by
  refine fuller_record_strict (d₀ := 0) (d₁ := 1) (k₀ := 1) _ _ _ (by simp) (by simp) ?_ ?_
  · refine le_antisymm (inf'_le _ (by simp)) (le_inf' _ _ fun d hd => ?_)
    fin_cases d <;> simp [Fin.sum_univ_four] <;> norm_num
  · norm_num [sum_filter, Fin.sum_univ_four]

example : ∀ j ∈ (univ : Finset (Fin 3)), (![0, 1, 3] : Fin 3 → ℝ) 1 + ![5, 2, 1] 1 ≤ ![0, 1, 3] j + ![5, 2, 1] j := by
  intro j _; fin_cases j <;> norm_num

example : ¬ Liable (univ : Finset (Fin 3)) ![0, 1, 3] ![5, 2, 1] 1 := efficient_not_liable fun j _ => by fin_cases j <;> norm_num

example : ∃ take : Fin 2 → ℝ, (∀ b, 0 ≤ take b) ∧ (∑ b, take b = 3 * ∑ b, (![2, 0] : Fin 2 → ℝ) b) ∧ (∀ b, 10 ≤ ![8, 19] b + (![2, 0] : Fin 2 → ℝ) b - take b) ∧
    (∀ b, 0 < (![0, 9] : Fin 2 → ℝ) b → 10 < ![8, 19] b + (![2, 0] : Fin 2 → ℝ) b - take b) ∧ ∃ b, 10 < ![8, 19] b + (![2, 0] : Fin 2 → ℝ) b - take b :=
  needs_met (v := fun _ x => x) (m := ![8, 19]) (need := ![2, 0]) (spare := ![0, 9]) (l := 10) (lam := 3) (fun _ => strictMono_id) (fun b => by fin_cases b <;> norm_num) (fun b => by fin_cases b <;> norm_num) (fun b => by fin_cases b <;> norm_num) (by norm_num) (by norm_num [Fin.sum_univ_two])

example : ∀ i ∈ (univ : Finset (Fin 2)), (![0, 10] : Fin 2 → ℝ) i + (7 - 1 / 2 * ![0, 10] i) = ![0, 10] i + 7 - 1 / 2 * ![0, 10] i :=
  allowance_eq_tax (B := 9) (P := 7) (T := 7) (r := 1 / 2) (x := ![0, 10]) univ_nonempty (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two])

example : (7 : ℝ) ≤ 17 / 2 :=
  allowance_capped (s := (univ : Finset (Fin 2))) (x := ![0, 20]) (r := 1 / 2) (B := 7) univ_nonempty (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two])

example (k : ℕ) : (k : ℝ) * (1 / 2) ≤ (k : ℝ) ^ 2 :=
  one_bad_all_bad (H := fun k => (k : ℝ) ^ 2) (by norm_num) (fun k => by push_cast; nlinarith) (by norm_num) k

example : ∃ i ∈ (univ : Finset (Fin 2)), (![1, 3] : Fin 2 → ℝ) i ≤ 2 :=
  least_le_average (w := fun _ => 1 / 2) (fun _ _ => by norm_num) (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two])

example : sInf (insert (3 : ℝ) (Set.Ioi 5)) < sInf (insert (7 : ℝ) (Set.Ioi 5)) :=
  (floor_split_iff bddBelow_Ioi ⟨6, by norm_num⟩ (by norm_num)).2 (by rw [csInf_Ioi]; norm_num)

end Example

end Lex.RecordsAndActs
