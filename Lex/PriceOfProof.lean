import Mathlib

namespace Lex.PriceOfProof

def Admissible (gb gf gs gn : ℤ) : Prop :=
  0 ≤ gb ∧ gb ≤ 20 ∧ 0 ≤ gf ∧ gf ≤ 8 ∧ 0 ≤ gs ∧ gs ≤ 8 ∧ 0 ≤ gn ∧ gn ≤ 44 ∧
    gb + gf = 12 ∧ gb + gs = 12 ∧ gb + gf + gs + gn = 16

theorem admissible_iff (gb gf gs gn : ℤ) :
    Admissible gb gf gs gn ↔ 8 ≤ gb ∧ gb ≤ 12 ∧ gf = 12 - gb ∧ gs = 12 - gb ∧ gn = gb - 8 := by
  unfold Admissible; omega

def post (J : ℚ) : ℚ := J / 20

theorem range_ends : post 8 = 2 / 5 ∧ post 12 = 3 / 5 := by norm_num [post]

theorem range_straddles : post 8 < 1 / 2 ∧ 1 / 2 < post 12 ∧ post 10 = 1 / 2 := by norm_num [post]

theorem naive_posterior :
    let odds : ℚ := (16 / 64) * ((3 / 4) / (1 / 4)) ^ 2
    odds = 9 / 4 ∧ odds / (1 + odds) = 9 / 13 := by norm_num

theorem independence_implies_13 : (16 : ℚ) * (3 / 4) ^ 2 + 64 * (1 / 4) ^ 2 = 13 := by norm_num

theorem posterior_mean (w : Fin 5 → ℚ) :
    (∑ k, w k * ((8 + (k : ℚ)) / 20)) = (∑ k, w k * (8 + (k : ℚ))) / 20 ∧
      ((∑ k, w k * ((8 + (k : ℚ)) / 20)) = 1 / 2 ↔ (∑ k, w k * (8 + (k : ℚ))) = 10) := by
  have h : (∑ k, w k * ((8 + (k : ℚ)) / 20)) = (∑ k, w k * (8 + (k : ℚ))) / 20 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
  refine ⟨h, ?_⟩
  rw [h]; constructor <;> intro h' <;> linarith

theorem symmetric_tie (w : Fin 5 → ℚ) (hw : ∑ k, w k = 1) (h0 : w 0 = w 4) (h1 : w 1 = w 3) :
    (∑ k, w k * ((8 + (k : ℚ)) / 20)) = 1 / 2 := by
  rw [Fin.sum_univ_five] at hw ⊢
  norm_num
  linarith

def gen (J : ℤ) : ℤ × ℤ × ℤ × ℤ := (J, 12 - J, 12 - J, J - 8)

theorem adjacent_differ :
    gen 10 = (10, 2, 2, 2) ∧ gen 11 = (11, 1, 1, 3) := by norm_num [gen]

theorem adversary_step (s a g n : ℕ) (hg : g ≤ a) (hn : n + (a + 1) ≤ s) (hk : g + n + 1 ≤ s - 1) :
    (g + 1 ≤ a ∧ n + (a + 1) ≤ s) ∨ (g ≤ a ∧ (n + 1) + (a + 1) ≤ s) := by
  omega

theorem adversary_answers (s a k : ℕ) (h : a + 1 ≤ s) (hk : k ≤ s - 1) :
    ∃ g n, g + n = k ∧ g ≤ a ∧ n + (a + 1) ≤ s := by
  refine ⟨min k a, k - min k a, by omega, by omega, by omega⟩

theorem group_determines (J J' : ℤ) :
    ((gen J).1 = (gen J').1 → J = J') ∧ ((gen J).2.1 = (gen J').2.1 → J = J') ∧
      ((gen J).2.2.1 = (gen J').2.2.1 → J = J') ∧ ((gen J).2.2.2 = (gen J').2.2.2 → J = J') := by
  simp only [gen]; omega

theorem common_rule_bound {ι κ Z : Type*} [Fintype ι] [Fintype κ] [Fintype Z]
    (g : ι → Z → ℚ) (f : κ → Z → ℚ) (l : ι → ℚ) (m : κ → ℚ)
    (hl : ∀ i, 0 ≤ l i) (hl1 : ∑ i, l i = 1) (hm : ∀ j, 0 ≤ m j) (hm1 : ∑ j, m j = 1)
    (hmix : ∀ z, ∑ i, l i * g i z = ∑ j, m j * f j z) (x : Z → ℚ) (α : ℚ)
    (hF : ∀ j, ∑ z, f j z * x z ≤ α) : ∃ i, ∑ z, g i z * x z ≤ α := by
  by_contra hcon
  push Not at hcon
  have hG : ∑ i, l i * ∑ z, g i z * x z = ∑ j, m j * ∑ z, f j z * x z := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have := hmix z
    calc ∑ i, l i * (g i z * x z) = (∑ i, l i * g i z) * x z := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ j, m j * f j z) * x z := by rw [this]
      _ = ∑ j, m j * (f j z * x z) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  have hFle : ∑ j, m j * ∑ z, f j z * x z ≤ α := by
    calc ∑ j, m j * ∑ z, f j z * x z ≤ ∑ j, m j * α :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hF j) (hm j)
      _ = α := by rw [← Finset.sum_mul, hm1, one_mul]
  have hpos : ∃ i ∈ (Finset.univ : Finset ι), 0 < l i := by
    by_contra h
    push Not at h
    have : ∑ i, l i ≤ 0 := Finset.sum_nonpos fun i hi => h i hi
    linarith
  have hGgt : α < ∑ i, l i * ∑ z, g i z * x z := by
    have h1 : 0 < ∑ i, l i * (∑ z, g i z * x z - α) := by
      apply Finset.sum_pos'
      · intro i _; exact mul_nonneg (hl i) (by linarith [hcon i])
      · obtain ⟨i, hi, hli⟩ := hpos
        exact ⟨i, hi, mul_pos hli (by linarith [hcon i])⟩
    have h2 : ∑ i, l i * (∑ z, g i z * x z - α) = ∑ i, l i * ∑ z, g i z * x z - α := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hl1, one_mul]
    linarith
  linarith

def gR (i : Fin 20) (z : Fin 20 × Fin 20) : ℚ := if z.1 = i then 1 / 20 else 0
def fR (j : Fin 20) (z : Fin 20 × Fin 20) : ℚ := if z.2 = j then 1 / 20 else 0

theorem routes_mixtures (z : Fin 20 × Fin 20) :
    ∑ i, (1 / 20 : ℚ) * gR i z = 1 / 400 ∧ ∑ j, (1 / 20 : ℚ) * fR j z = 1 / 400 := by
  constructor
  · simp only [gR, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; norm_num
  · simp only [fR, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; norm_num

theorem routes_pair (i j : Fin 20) :
    ∑ z, gR i z * (if z.1 = i then 1 else 0) = 1 ∧ ∑ z, fR j z * (if z.1 = i then 1 else 0) = 1 / 20 := by
  constructor
  · rw [Fintype.sum_prod_type]
    simp only [gR, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq']
  · rw [Fintype.sum_prod_type]
    simp only [fR, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq']

theorem routes_common (x : Fin 20 × Fin 20 → ℚ) (hF : ∀ j, ∑ z, fR j z * x z ≤ 1 / 20) :
    ∃ i, ∑ z, gR i z * x z ≤ 1 / 20 := by
  refine common_rule_bound gR fR (fun _ => 1 / 20) (fun _ => 1 / 20) (fun _ => by norm_num) (by simp)
    (fun _ => by norm_num) (by simp) (fun z => ?_) x (1 / 20) hF
  rw [(routes_mixtures z).1, (routes_mixtures z).2]

theorem timing_fixed (a c : ℚ) (ha : a = 0 ∨ a = 1) (hc : c = 0 ∨ c = 1) (hF : (a + c) / 2 ≤ 1 / 4) :
    a = 0 := by
  rcases ha with h | h
  · exact h
  · rcases hc with h' | h' <;> subst h <;> subst h' <;> norm_num at hF

def bval (x : Bool) : ℚ := if x then 1 else 0

def guar (s : Bool × Bool × Bool) : ℚ := min (bval s.1) ((bval s.2.1 + bval s.2.2) / 2)
def falseMass (s : Bool × Bool × Bool) : ℚ := (bval s.1 + bval s.2.2) / 2

theorem guar_le_false (s : Bool × Bool × Bool) : guar s ≤ falseMass s := by
  obtain ⟨a, b, c⟩ := s
  cases a <;> cases b <;> cases c <;> norm_num [guar, falseMass, bval]

theorem timing_announced (p : Bool × Bool × Bool → ℚ) (hp : ∀ s, 0 ≤ p s)
    (hF : ∑ s, p s * falseMass s ≤ 1 / 4) : ∑ s, p s * guar s ≤ 1 / 4 :=
  le_trans (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (guar_le_false s) (hp s)) hF

theorem timing_announced_attained :
    guar (true, true, false) = 1 / 2 ∧ falseMass (true, true, false) = 1 / 2 ∧
      (1 / 2 : ℚ) * (1 / 2) + (1 / 2) * 0 = 1 / 4 := by
  norm_num [guar, falseMass, bval]

theorem timing_late (a b c : ℚ) (hb : b ≤ 1) (hc : 0 ≤ c) (hF : (a + c) / 2 ≤ 1 / 4) :
    min a ((b + c) / 2) ≤ 1 / 2 := by
  rcases le_total a ((b + c) / 2) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

theorem timing_late_attained :
    min (1 / 2 : ℚ) ((1 + 0) / 2) = 1 / 2 ∧ ((1 / 2 : ℚ) + 0) / 2 = 1 / 4 := by norm_num

theorem coalition_guess {S R : Type*} [Fintype S] [Fintype R] [Nonempty R] (U : R → ℝ) (p : S → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1) (plan : S → R) {c : ℝ} (hc : 0 < c) :
    ∃ r, ∑ s, p s * U (plan s) - c < U r := by
  obtain ⟨r, -, hr⟩ := Finset.exists_max_image Finset.univ U Finset.univ_nonempty
  refine ⟨r, ?_⟩
  have : ∑ s, p s * U (plan s) ≤ ∑ s, p s * U r :=
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hr _ (Finset.mem_univ _)) (hp s)
  rw [← Finset.sum_mul, hp1, one_mul] at this
  linarith

def learn (pr q z b c : ℝ) : ℝ := pr * (q * z + (1 - q) * b) + (1 - pr) * (q * z) - c
def guessPref (pr q z b : ℝ) : ℝ := pr * (q * z + (1 - q) * b) + (1 - pr) * ((1 - q) * b)
def guessOther (pr q z : ℝ) : ℝ := (1 - pr) * (q * z)

theorem contract_sufficient {pr q z b c ε μ : ℝ} (hq : q ≤ 1) (hb : 0 ≤ b) (hpr0 : 0 ≤ pr) (hpr : μ ≤ pr)
    (hpr' : μ ≤ 1 - pr) (htruth : (1 - q) * b ≤ q * z) (h : c + ε ≤ μ * (q * z - (1 - q) * b)) :
    ε ≤ learn pr q z b c - guessPref pr q z b ∧ ε ≤ learn pr q z b c - guessOther pr q z := by
  unfold learn guessPref guessOther
  have hd : 0 ≤ q * z - (1 - q) * b := by linarith
  have hb' : 0 ≤ (1 - q) * b := mul_nonneg (by linarith) hb
  have e1 := mul_le_mul_of_nonneg_right hpr' hd
  have e2 := mul_le_mul_of_nonneg_right hpr hd
  have e3 := mul_nonneg hpr0 hb'
  constructor
  · nlinarith
  · nlinarith

theorem contract_necessary (μ q z b c : ℝ) :
    learn (1 - μ) q z b c - guessPref (1 - μ) q z b = μ * (q * z - (1 - q) * b) - c := by
  unfold learn guessPref; ring

def cond (q z : ℝ) : Prop := (1 / 64 : ℝ) + 1 / 128 ≤ 1 / 4 * (q * z - (1 - q) * (1 / 8))

theorem contract_rate_iff (q : ℝ) (hq : 0 ≤ q) : (∃ z, z ≤ 1 ∧ cond q z) ↔ 7 / 36 ≤ q := by
  unfold cond
  constructor
  · rintro ⟨z, hz, h⟩
    nlinarith [mul_le_mul_of_nonneg_left hz hq]
  · intro h; exact ⟨1, le_rfl, by nlinarith⟩

theorem nine_fail (z : ℝ) (hz : z ≤ 1) : ¬ cond (9 / 50) z := by
  unfold cond; intro h; nlinarith

theorem ten_exact : (1 / 64 : ℝ) + 1 / 128 = 1 / 4 * ((10 / 50) * (31 / 32) - (1 - 10 / 50) * (1 / 8)) ∧
    (10 : ℝ) * (31 / 32) = 155 / 16 := by norm_num

theorem ten_least (z : ℝ) (hz : z < 31 / 32) : ¬ cond (10 / 50) z := by
  unfold cond; intro h; nlinarith

theorem asymmetric_bound {q b γ L V00 V01 V10 V11 U0 U1 : ℝ} (hq : 0 ≤ q)
    (h01 : 0 ≤ V01) (h10 : 0 ≤ V10) (h00 : V00 ≤ L) (h11 : V11 ≤ L)
    (d0 : (1 - q) * b + γ ≤ q * (V00 - V01) + (1 - q) * (U0 - U1))
    (d1 : (1 - q) * b + γ ≤ q * (V11 - V10) + (1 - q) * (U1 - U0)) :
    (1 - q) * b + γ ≤ q * L := by
  nlinarith [mul_le_mul_of_nonneg_left h00 hq, mul_le_mul_of_nonneg_left h11 hq, mul_nonneg hq h01,
    mul_nonneg hq h10]

noncomputable def success (t r : ℝ) : ℝ := r * t + (1 - r) * (if 1 / 2 < t then 1 else 0)

theorem success_example : success (9 / 20) (3 / 5) = 27 / 100 ∧ 27 / 100 * 4 > (1 - 27 / 100 : ℝ) * 1 := by
  unfold success; norm_num

theorem aid_reading_reverses :
    ((1 : ℝ) + 1 / 2) / (4 + 1) = 3 / 10 ∧ success (9 / 20) (3 / 5) < 3 / 10 ∧ (3 / 10 : ℝ) ≤ 9 / 20 ∧
      success (9 / 20) (2 / 3) = 3 / 10 := by
  unfold success; norm_num

theorem success_falls {t r r' : ℝ} (ht : 1 / 2 < t) (ht1 : t < 1) (hr : r < r') :
    success t r' < success t r := by
  simp only [success, ht, ↓reduceIte]; nlinarith

theorem success_table :
    success (3 / 5) (1 / 2) = 4 / 5 ∧ success (3 / 5) (3 / 4) = 7 / 10 ∧ success (3 / 5) 1 = 3 / 5 := by
  unfold success; norm_num

theorem lambda_iff (l : ℝ) (h1 : l ≤ 1) :
    (∃ X Y : ℝ, 29 / 216 ≤ X + Y ∧ Y ≤ 1 / 18 ∧ X + l * Y ≤ 23 / 216) ↔ l ≤ 1 / 2 := by
  constructor
  · rintro ⟨X, Y, hA, hB, hC⟩
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - l) (by linarith : (0:ℝ) ≤ 1 / 18 - Y)]
  · intro h; exact ⟨17 / 216, 1 / 18, by norm_num, le_rfl, by nlinarith⟩

theorem fresh_count : (97 / 103 : ℚ) + 6 / 103 * ((85 / 6) / 100) = 19 / 20 ∧
    (5 / 6 : ℚ) * 14 + 1 / 6 * 15 = 85 / 6 := by norm_num

end Lex.PriceOfProof
