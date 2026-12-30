import Lex.EvidencePurchase
import Lex.FiniteLots

namespace Lex.InvestmentRivals

open FiniteLots Finset

structure File where
  d : ℝ
  e : ℝ
  cH : ℝ
  cL : ℝ
  τ : ℝ
  σ : ℝ

open Classical in

noncomputable def File.holder (f : File) (t : ℝ) : ℝ := (if 3 / 4 ≤ t * (f.d - f.e) then 13 / 4 + t * (f.d - 6) else 4 + t * (f.e - 6)) + t * f.τ

open Classical in

noncomputable def File.payer (f : File) (t : ℝ) : ℝ :=
  (if 3 / 4 ≤ t * (f.d - f.e) then 29 / 4 - t * (3 * f.d / 2 - 2 + f.cH) else 6 - t * (3 * f.e / 2 - 2 + f.cL)) + t * f.σ

noncomputable def File.loss (f : File) (p : ℝ) : ℝ :=
  14 + 13 / (8 * (1 - p)) - (f.holder p + f.payer p + f.holder (1 - p) + f.payer (1 - p) + f.holder (1 - p) / (2 * (1 - p)))

variable {f g : File} {p : ℝ}

theorem expands_up {x : ℝ} (hp : 0 < p) (hq : p ≤ 1 / 2) (h : 3 / 4 ≤ p * x) : 3 / 4 ≤ (1 - p) * x := by
  have hx : 0 < x := by
    by_contra hc
    nlinarith [mul_nonneg hp.le (neg_nonneg.2 (not_lt.1 hc))]
  nlinarith

theorem loss_expanded (hp : 0 < p) (hq : p ≤ 1 / 2) (h : 3 / 4 ≤ p * (f.d - f.e)) : f.loss p = f.cH - (3 / 2 * f.τ + f.σ) := by
  have h' := expands_up hp hq h
  have hne : 1 - p ≠ 0 := by linarith
  simp only [File.loss, File.holder, File.payer, h, h', ↓reduceIte]
  field_simp; ring

theorem loss_mixed (hq : p ≤ 1 / 2) (h : ¬ 3 / 4 ≤ p * (f.d - f.e)) (h' : 3 / 4 ≤ (1 - p) * (f.d - f.e)) :
    f.loss p = 1 / 2 - p * (f.d - f.e) / 2 + p * f.cL + (1 - p) * f.cH - (3 / 2 * f.τ + f.σ) := by
  have hne : 1 - p ≠ 0 := by linarith
  simp only [File.loss, File.holder, File.payer, h, h', ↓reduceIte]
  field_simp; ring

theorem loss_basic (hq : p ≤ 1 / 2) (h : ¬ 3 / 4 ≤ p * (f.d - f.e)) (h' : ¬ 3 / 4 ≤ (1 - p) * (f.d - f.e)) :
    f.loss p = 1 - 3 / (8 * (1 - p)) + f.cL - (3 / 2 * f.τ + f.σ) := by
  have hne : 1 - p ≠ 0 := by linarith
  simp only [File.loss, File.holder, File.payer, h, h', ↓reduceIte]
  field_simp; ring

theorem file_loss (hp : 0 < p) (hq : p ≤ 1 / 2) (h1 : 0 ≤ f.cL) :
    (3 / 4 ≤ p * (f.d - f.e) ∧ f.loss p + (3 / 2 * f.τ + f.σ) = f.cH) ∨
    (p * (f.d - f.e) < 3 / 4 ∧ 1 / 8 + (3 / 4 - p * (f.d - f.e)) / 2 + (1 - p) * f.cH ≤ f.loss p + (3 / 2 * f.τ + f.σ)) ∨
    (p * (f.d - f.e) < 3 / 4 ∧ 1 / 4 ≤ f.loss p + (3 / 2 * f.τ + f.σ)) := by
  by_cases h : 3 / 4 ≤ p * (f.d - f.e)
  · exact Or.inl ⟨h, by rw [loss_expanded hp hq h]; ring⟩
  · by_cases h' : 3 / 4 ≤ (1 - p) * (f.d - f.e)
    · refine Or.inr (Or.inl ⟨not_le.1 h, ?_⟩)
      rw [loss_mixed hq h h']
      have := mul_nonneg hp.le h1
      linarith
    · refine Or.inr (Or.inr ⟨not_le.1 h, ?_⟩)
      rw [loss_basic hq h h']
      have : 3 / (8 * (1 - p)) ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith

noncomputable def least (p : ℝ) : ℝ := max ((3 / (2 * p) - 17 / 6) * (5 / 49)) ((3 / (2 * p) - 9001 / 2940) * (210 / 1387))

theorem least_le (hp : 840 / 2441 ≤ p) : least p ≤ 11 / 56 := by
  have h : 3 / (2 * p) ≤ 2441 / 560 := by rw [div_le_iff₀ (by linarith)]; linarith
  exact max_le (by linarith) (by linarith)

theorem p_mul_least (hp : 840 / 2441 ≤ p) : p * least p < 1 / 8 := by
  have hp0 : 0 < p := by linarith
  have e : p * (3 / (2 * p)) = 3 / 2 := by field_simp
  unfold least
  rcases max_cases ((3 / (2 * p) - 17 / 6) * (5 / 49)) ((3 / (2 * p) - 9001 / 2940) * (210 / 1387)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

theorem p_mul_least_le {G C z : ℝ} (hp : 0 < p) (hz : 0 ≤ z) (h1 : G ≤ 17 / 6 + 49 / 5 * C) (h2 : G ≤ 9001 / 2940 + 1387 / 210 * C) (h : 3 / 2 - z ≤ p * G) :
    p * least p ≤ p * C + z * (210 / 1387) := by
  have e : p * (3 / (2 * p)) = 3 / 2 := by field_simp
  have k1 : p * G ≤ 17 / 6 * p + 49 / 5 * (p * C) := (mul_le_mul_of_nonneg_left h1 hp.le).trans (le_of_eq (by ring))
  have k2 : p * G ≤ 9001 / 2940 * p + 1387 / 210 * (p * C) := (mul_le_mul_of_nonneg_left h2 hp.le).trans (le_of_eq (by ring))
  unfold least
  rcases max_cases ((3 / (2 * p) - 17 / 6) * (5 / 49)) ((3 / (2 * p) - 9001 / 2940) * (210 / 1387)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · have : p * ((3 / (2 * p) - 17 / 6) * (5 / 49)) = (3 / 2 - 17 / 6 * p) * (5 / 49) := by linear_combination (5 / 49) * e
    linarith
  · have : p * ((3 / (2 * p) - 9001 / 2940) * (210 / 1387)) = (3 / 2 - 9001 / 2940 * p) * (210 / 1387) := by linear_combination (210 / 1387) * e
    linarith

theorem one_basic {G a b z : ℝ} (hp : 840 / 2441 ≤ p) (hq : p ≤ 1 / 2) (ha : 0 ≤ a) (hz : 0 < z) (h1 : G ≤ 17 / 6 + 49 / 5 * (a + b)) (h2 : G ≤ 9001 / 2940 + 1387 / 210 * (a + b))
    (h : 3 / 2 - z ≤ p * G) : least p < a + (1 / 8 + z / 2 + (1 - p) * b) := by
  have hp0 : 0 < p := by linarith
  have hpC := p_mul_least hp
  have hc := mul_le_mul_of_nonneg_left (p_mul_least_le hp0 hz.le h1 h2 h) (by linarith : 0 ≤ 1 - p)
  have h5 : p * (p * least p) < p * (1 / 8) := mul_lt_mul_of_pos_left hpC hp0
  have h6 : (1 - p) * (z * (210 / 1387)) ≤ p * (z / 2) := by nlinarith
  have h7 := mul_nonneg hp0.le (mul_nonneg hp0.le ha)
  have : p * least p < p * (a + (1 / 8 + z / 2 + (1 - p) * b)) := by
    have e1 : p * (a + (1 / 8 + z / 2 + (1 - p) * b)) = p * (1 / 8) + p * (z / 2) + (1 - p) * (p * (a + b)) + p * (p * a) := by ring
    have e2 : (1 - p) * (p * least p) = p * least p - p * (p * least p) := by ring
    have e3 : (1 - p) * (p * (a + b) + z * (210 / 1387)) = (1 - p) * (p * (a + b)) + (1 - p) * (z * (210 / 1387)) := by ring
    rw [e1]; rw [e2, e3] at hc; linarith
  exact lt_of_mul_lt_mul_left this hp0.le

theorem pair_loss (hp : 840 / 2441 ≤ p) (hq : p ≤ 1 / 2) (hf : 0 ≤ f.cH ∧ 0 ≤ f.cL) (hg : 0 ≤ g.cH ∧ 0 ≤ g.cL)
    (l1 : (f.d - f.e) + (g.d - g.e) ≤ 17 / 6 + 49 / 5 * (f.cH + g.cH)) (l2 : (f.d - f.e) + (g.d - g.e) ≤ 9001 / 2940 + 1387 / 210 * (f.cH + g.cH))
    (hτ : f.τ + g.τ = 0) (hσ : f.σ + g.σ = 0) :
    (3 / 4 ≤ p * (f.d - f.e) ∧ 3 / 4 ≤ p * (g.d - g.e) ∧ f.loss p + g.loss p = f.cH + g.cH ∧ least p ≤ f.cH + g.cH) ∨ least p < f.loss p + g.loss p := by
  have hp0 : 0 < p := by linarith
  have hC := least_le hp
  have hs : f.loss p + g.loss p = (f.loss p + (3 / 2 * f.τ + f.σ)) + (g.loss p + (3 / 2 * g.τ + g.σ)) := by linarith
  rcases file_loss hp0 hq hf.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases file_loss hp0 hq hg.2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
  · refine Or.inl ⟨a1, b1, by linarith, ?_⟩
    have := p_mul_least_le hp0 le_rfl l1 l2 (by linarith)
    exact le_of_mul_le_mul_left (by linarith) hp0
  · exact Or.inr (by linarith [one_basic hp hq hf.1 (by linarith : 0 < 3 / 4 - p * (g.d - g.e)) l1 l2 (by linarith)])
  · exact Or.inr (by linarith [hf.1])
  · exact Or.inr (by linarith [one_basic hp hq hg.1 (by linarith : 0 < 3 / 4 - p * (f.d - f.e)) (by linarith) (by linarith : (f.d - f.e) + (g.d - g.e) ≤ 9001 / 2940 + 1387 / 210 * (g.cH + f.cH)) (by linarith)])
  · have := mul_nonneg (by linarith : 0 ≤ 1 - p) hf.1
    have := mul_nonneg (by linarith : 0 ≤ 1 - p) hg.1
    exact Or.inr (by linarith)
  · have := mul_nonneg (by linarith : 0 ≤ 1 - p) hf.1
    exact Or.inr (by linarith)
  · exact Or.inr (by linarith [hg.1])
  · have := mul_nonneg (by linarith : 0 ≤ 1 - p) hg.1
    exact Or.inr (by linarith)
  · exact Or.inr (by linarith)

noncomputable def table (f g : File) (p : ℝ) : Fin 8 → ℝ :=
  ![f.holder p, f.payer p, g.holder p, g.payer p, f.holder (1 - p), f.payer (1 - p), g.holder (1 - p), g.payer (1 - p)]

noncomputable def settled (p : ℝ) : File := ⟨29 / 6 - least p / 3, 29 / 6 - least p / 3 - 3 / (4 * p), least p / 2, 0, 0, 0⟩

theorem settled_expands (hp : 0 < p) : 3 / 4 ≤ p * ((settled p).d - (settled p).e) := by
  unfold settled
  have : p * (3 / (4 * p)) = 3 / 4 := by field_simp
  simp only []; linarith

theorem table_sum (x : Fin 8 → ℝ) (φ : ℝ → ℝ) : ∑ i ∈ univ, (fun _ => (1 : ℝ)) i * φ (x i) = φ (x 0) + φ (x 1) + φ (x 2) + φ (x 3) + φ (x 4) + φ (x 5) + φ (x 6) + φ (x 7) := by
  rw [Fin.sum_univ_eight]; simp only [one_mul]

theorem two_mid {φ : ℝ → ℝ} (hφ : Chooser φ) {a b m : ℝ} (h : a + b = 2 * m) : φ a + φ b ≤ 2 * φ m := by
  have := hφ.2.2 (Set.mem_univ a) (Set.mem_univ b) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show (1 / 2 : ℝ) * a + 1 / 2 * b = m by linarith] at this
  linarith

theorem expanded_levels (h : 3 / 4 ≤ p * (f.d - f.e)) (h' : 3 / 4 ≤ (1 - p) * (f.d - f.e)) :
    f.holder p = 13 / 4 + p * (f.d - 6) + p * f.τ ∧ f.payer p = 29 / 4 - p * (3 * f.d / 2 - 2 + f.cH) + p * f.σ ∧
      f.holder (1 - p) = 13 / 4 + (1 - p) * (f.d - 6) + (1 - p) * f.τ ∧ f.payer (1 - p) = 29 / 4 - (1 - p) * (3 * f.d / 2 - 2 + f.cH) + (1 - p) * f.σ ∧
      f.holder p + f.payer p + f.holder (1 - p) + f.payer (1 - p) = 17 - f.d / 2 - f.cH + f.τ + f.σ := by
  simp only [File.holder, File.payer, h, h', ↓reduceIte]
  exact ⟨trivial, trivial, trivial, trivial, by ring⟩

theorem expanded_no_better {S : File} (hp0 : 0 < p) (hq : p ≤ 1 / 2) (hS : 3 / 4 ≤ p * (S.d - S.e)) (tS : S.τ = 0) (sS : S.σ = 0) (a1 : 3 / 4 ≤ p * (f.d - f.e)) (b1 : 3 / 4 ≤ p * (g.d - g.e))
    (hcost : f.cH + g.cH = 2 * S.cH) (hτ : f.τ + g.τ = 0) (hσ : f.σ + g.σ = 0) (hf4 : S.holder (1 - p) ≤ f.holder (1 - p)) (hg4 : S.holder (1 - p) ≤ g.holder (1 - p))
    (hid : 2 * (S.holder p + S.payer p + S.holder (1 - p) + S.payer (1 - p)) ≤
      (f.holder p + f.payer p + f.holder (1 - p) + f.payer (1 - p)) + (g.holder p + g.payer p + g.holder (1 - p) + g.payer (1 - p))) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    φ (f.holder p) + φ (f.payer p) + φ (g.holder p) + φ (g.payer p) + φ (f.holder (1 - p)) + φ (f.payer (1 - p)) + φ (g.holder (1 - p)) + φ (g.payer (1 - p)) ≤
      2 * (φ (S.holder p) + φ (S.payer p) + φ (S.holder (1 - p)) + φ (S.payer (1 - p))) := by
  obtain ⟨f0, f1, f4, f5, ft⟩ := expanded_levels a1 (expands_up hp0 hq a1)
  obtain ⟨g0, g1, g4, g5, gt⟩ := expanded_levels b1 (expands_up hp0 hq b1)
  obtain ⟨s0, s1, s4, s5, st⟩ := expanded_levels hS (expands_up hp0 hq hS)
  have hq1 : 0 < 1 - p := by linarith
  have u1 : S.d ≤ f.d + f.τ := by
    have : (1 - p) * S.d ≤ (1 - p) * (f.d + f.τ) := by rw [f4, s4, tS] at hf4; linarith
    exact le_of_mul_le_mul_left this hq1
  have u2 : S.d ≤ g.d + g.τ := by
    have : (1 - p) * S.d ≤ (1 - p) * (g.d + g.τ) := by rw [g4, s4, tS] at hg4; linarith
    exact le_of_mul_le_mul_left this hq1
  have u3 : f.d + g.d ≤ 2 * S.d := by rw [ft, gt, st] at hid; linarith
  have v1 : f.d + f.τ = S.d := by linarith
  have v2 : g.d + g.τ = S.d := by linarith
  have v3 : f.d + g.d = 2 * S.d := by linarith
  have p1 := two_mid hφ (a := f.payer p) (b := g.payer p) (m := S.payer p) (by
    rw [f1, g1, s1, sS]; linear_combination -(3 / 2 * p) * v3 - p * hcost + p * hσ)
  have p2 := two_mid hφ (a := f.payer (1 - p)) (b := g.payer (1 - p)) (m := S.payer (1 - p)) (by
    rw [f5, g5, s5, sS]; linear_combination -(3 / 2 * (1 - p)) * v3 - (1 - p) * hcost + (1 - p) * hσ)
  have w1 : f.holder p = S.holder p := by rw [f0, s0, tS]; linear_combination p * v1
  have w2 : g.holder p = S.holder p := by rw [g0, s0, tS]; linear_combination p * v2
  have w3 : f.holder (1 - p) = S.holder (1 - p) := by rw [f4, s4, tS]; linear_combination (1 - p) * v1
  have w4 : g.holder (1 - p) = S.holder (1 - p) := by rw [g4, s4, tS]; linear_combination (1 - p) * v2
  rw [w1, w2, w3, w4]
  linarith

theorem settlement_unbeaten (hp : 840 / 2441 ≤ p) (hq : p ≤ 1 / 2) (hf : 0 ≤ f.cH ∧ 0 ≤ f.cL) (hg : 0 ≤ g.cH ∧ 0 ≤ g.cL)
    (l1 : (f.d - f.e) + (g.d - g.e) ≤ 17 / 6 + 49 / 5 * (f.cH + g.cH)) (l2 : (f.d - f.e) + (g.d - g.e) ≤ 9001 / 2940 + 1387 / 210 * (f.cH + g.cH))
    (hτ : f.τ + g.τ = 0) (hσ : f.σ + g.σ = 0) : ¬ Sup univ (fun _ => 1) (table f g p) (table (settled p) (settled p) p) := by
  have hp0 : 0 < p := by linarith
  have hC := least_le hp
  have hC0 : 0 ≤ least p := by
    have h3 : 3 ≤ 3 / (2 * p) := by rw [le_div_iff₀ (by linarith)]; linarith
    exact le_trans (by linarith) (le_max_left _ _)
  have hse := settled_expands hp0
  have hse' := expands_up hp0 hq hse
  set S := settled p with hS
  have dS : S.d = 29 / 6 - least p / 3 := rfl
  have cS : S.cH = least p / 2 := rfl
  have tS : S.τ = 0 := rfl
  have sS : S.σ = 0 := rfl
  have s0 : S.holder p = 13 / 4 + p * (S.d - 6) := by simp only [File.holder, hse, ↓reduceIte, tS]; ring
  have s1 : S.payer p = 29 / 4 - p * (3 * S.d / 2 - 2 + S.cH) := by simp only [File.payer, hse, ↓reduceIte, sS]; ring
  have s4 : S.holder (1 - p) = 13 / 4 + (1 - p) * (S.d - 6) := by simp only [File.holder, hse', ↓reduceIte, tS]; ring
  have s5 : S.payer (1 - p) = 29 / 4 - (1 - p) * (3 * S.d / 2 - 2 + S.cH) := by simp only [File.payer, hse', ↓reduceIte, sS]; ring
  have s1' : S.payer p = 29 / 4 - p * (21 / 4) := by rw [s1, dS, cS]; ring
  have s5' : S.payer (1 - p) = 29 / 4 - (1 - p) * (21 / 4) := by rw [s5, dS, cS]; ring
  set m := S.holder (1 - p) with hm
  have hd6 : S.d < 6 := by rw [dS]; linarith
  have m0 : m ≤ S.holder p := by rw [s4, s0]; nlinarith
  have m5 : m ≤ S.payer (1 - p) := by rw [s4, s5', dS]; nlinarith
  have m1 : m ≤ S.payer p := m5.trans (by rw [s1', s5']; nlinarith)
  rintro ⟨hw, φ, hφ, hs⟩
  have w8 : ∀ ψ : ℝ → ℝ, Chooser ψ → _ := fun ψ hψ => (table_sum (table S S p) ψ).symm.trans_le ((hw ψ hψ).trans_eq (table_sum (table f g p) ψ))
  have hid := w8 id chooser_id
  have hcap := w8 _ (chooser_min m)
  rw [table_sum, table_sum] at hs
  simp only [table, id, Matrix.cons_val] at hid hcap hs
  rw [min_eq_right m0, min_eq_right m1, min_eq_right m5, min_self] at hcap
  have r1 := min_le_right (f.holder p) m; have r2 := min_le_right (f.payer p) m; have r3 := min_le_right (g.holder p) m; have r4 := min_le_right (g.payer p) m
  have r5 := min_le_right (f.holder (1 - p)) m; have r6 := min_le_right (f.payer (1 - p)) m; have r7 := min_le_right (g.holder (1 - p)) m; have r8 := min_le_right (g.payer (1 - p)) m
  have hf4 : m ≤ f.holder (1 - p) := le_trans (by linarith) (min_le_left _ m)
  have hg4 : m ≤ g.holder (1 - p) := le_trans (by linarith) (min_le_left _ m)
  have hq0 : 0 < 2 * (1 - p) := by linarith
  have hLS : S.loss p = least p / 2 := by rw [loss_expanded hp0 hq hse, cS, tS, sS]; ring
  have d1 := div_le_div_of_nonneg_right hf4 hq0.le
  have d2 := div_le_div_of_nonneg_right hg4 hq0.le
  have hle : f.loss p + g.loss p ≤ least p := by
    have : least p = S.loss p + S.loss p := by rw [hLS]; ring
    rw [this]; unfold File.loss
    linarith
  rcases pair_loss hp hq hf hg l1 l2 hτ hσ with ⟨a1, b1, hsum, hge⟩ | h
  ·
    have hcost : f.cH + g.cH = 2 * S.cH := by rw [cS]; linarith
    have := expanded_no_better hp0 hq hse tS sS a1 b1 hcost hτ hσ hf4 hg4 (by linarith) hφ
    linarith
  · linarith

theorem lines {ι : Type*} (s : Finset ι) (w a b va vb : ι → ℚ) (row : ι → ℚ × ℚ × ℚ) (hr : ∀ i ∈ s, row i ∈ EvidencePurchase.rows) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hlo : ∀ i ∈ s, 0 ≤ (row i).1 ∧ (row i).1 ≤ (row i).2.1) (ha : ∀ i ∈ s, 4 ≤ a i) (hb : ∀ i ∈ s, a i + b i ≤ EvidencePurchase.budget (row i).2.2)
    (hva : ∀ i ∈ s, 2 ≤ va i) (hvb : ∀ i ∈ s, 2 ≤ vb i) :
    let G := ∑ i ∈ s, w i * ((row i).1 * (a i - va i) + (row i).2.1 * (b i - vb i))
    let C := ∑ i ∈ s, w i * (row i).2.2
    G ≤ 17 / 6 + 49 / 5 * C ∧ G ≤ 9001 / 2940 + 1387 / 210 * C := by
  have h : ∀ i ∈ s, (row i).1 * (a i - va i) + (row i).2.1 * (b i - vb i) ≤ EvidencePurchase.maxGap (row i).1 (row i).2.1 (row i).2.2 := fun i hi =>
    EvidencePurchase.maxGap_bound _ _ _ _ _ _ _ (hlo i hi).1 (hlo i hi).2 (ha i hi) (hb i hi) (hva i hi) (hvb i hi)
  exact ⟨EvidencePurchase.mixture_below s w _ _ _ _ hw hs fun i hi => (h i hi).trans (EvidencePurchase.rows_below_line1 _ (hr i hi)),
    EvidencePurchase.mixture_below s w _ _ _ _ hw hs fun i hi => (h i hi).trans (EvidencePurchase.rows_below_line2 _ (hr i hi))⟩

theorem least_two_fifths : least (2 / 5) = 1012 / 9709 := by unfold least; norm_num

end Lex.InvestmentRivals
