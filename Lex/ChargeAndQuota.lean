import Lex.CostBenefit

namespace Lex.ChargeAndQuota

open Set MeasureTheory intervalIntegral

variable {B C : ℝ → ℝ} {b c p q q₀ Q x y : ℝ}

noncomputable def net (B C : ℝ → ℝ) (q₀ q : ℝ) : ℝ := ∫ t in q₀..q, (B t - C t)

structure Answers (C : ℝ → ℝ) (Q p q : ℝ) : Prop where
  mem : q ∈ Icc 0 Q
  last : 0 < q → C q ≤ p
  next : q < Q → p ≤ C q

private theorem line_int (α β x y : ℝ) : ∫ t in x..y, (α + β * t) = α * (y - x) + β * ((y ^ 2 - x ^ 2) / 2) := by
  rw [intervalIntegral.integral_add intervalIntegrable_const ((by fun_prop : Continuous fun t : ℝ => β * t).intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

private theorem integrable_mono {f : ℝ → ℝ} {k : ℝ} (hxy : x ≤ y) (h : MonotoneOn (fun t => f t + k * t) (Icc x y)) : IntervalIntegrable f volume x y := by
  have h1 : IntervalIntegrable (fun t => f t + k * t) volume x y := by
    refine MonotoneOn.intervalIntegrable ?_
    rwa [uIcc_of_le hxy]
  have h2 := h1.sub ((by fun_prop : Continuous fun t : ℝ => k * t).intervalIntegrable x y)
  have e : (fun t => f t + k * t - k * t) = f := by funext t; ring
  rw [← e]
  exact h2

private theorem integrable_anti {f : ℝ → ℝ} {k : ℝ} (hxy : x ≤ y) (h : AntitoneOn (fun t => f t + k * t) (Icc x y)) : IntervalIntegrable f volume x y := by
  have h1 : IntervalIntegrable (fun t => f t + k * t) volume x y := by
    refine AntitoneOn.intervalIntegrable ?_
    rwa [uIcc_of_le hxy]
  have h2 := h1.sub ((by fun_prop : Continuous fun t : ℝ => k * t).intervalIntegrable x y)
  have e : (fun t => f t + k * t - k * t) = f := by funext t; ring
  rw [← e]
  exact h2

private theorem above_line {f : ℝ → ℝ} {α β : ℝ} (hxy : x ≤ y) (hf : IntervalIntegrable f volume x y) (h : ∀ t ∈ Icc x y, α + β * t ≤ f t) :
    α * (y - x) + β * ((y ^ 2 - x ^ 2) / 2) ≤ ∫ t in x..y, f t := by
  rw [← line_int]
  exact integral_mono_on hxy ((by fun_prop : Continuous fun t : ℝ => α + β * t).intervalIntegrable _ _) hf h

private theorem below_line {f : ℝ → ℝ} {α β : ℝ} (hxy : x ≤ y) (hf : IntervalIntegrable f volume x y) (h : ∀ t ∈ Icc x y, f t ≤ α + β * t) :
    ∫ t in x..y, f t ≤ α * (y - x) + β * ((y ^ 2 - x ^ 2) / 2) := by
  rw [← line_int]
  exact integral_mono_on hxy hf ((by fun_prop : Continuous fun t : ℝ => α + β * t).intervalIntegrable _ _) h

theorem answers_best (hC : MonotoneOn C (Icc 0 Q)) (h : Answers C Q p q) {r : ℝ} (hr : r ∈ Icc 0 Q) : 0 ≤ ∫ t in q..r, (C t - p) := by
  rcases le_total q r with hqr | hqr
  · rcases h.mem.2.eq_or_lt with e | e
    · have : r = q := le_antisymm (hr.2.trans e.ge) hqr
      rw [this, integral_same]
    · refine integral_nonneg hqr fun t ht => ?_
      linarith [h.next e, hC h.mem ⟨h.mem.1.trans ht.1, ht.2.trans hr.2⟩ ht.1]
  · rcases h.mem.1.eq_or_lt with e | e
    · have : r = q := le_antisymm hqr (e ▸ hr.1)
      rw [this, integral_same]
    · have hi : IntervalIntegrable C volume r q := by
        refine MonotoneOn.intervalIntegrable ?_
        rw [uIcc_of_le hqr]
        exact hC.mono (Icc_subset_Icc hr.1 h.mem.2)
      have h1 := integral_mono_on hqr (hi.sub intervalIntegrable_const) (intervalIntegrable_const (c := (0 : ℝ))) fun t ht => by
        show C t - p ≤ 0
        linarith [h.last e, hC ⟨hr.1.trans ht.1, ht.2.trans h.mem.2⟩ h.mem ht.2]
      rw [integral_symm]
      simp only [intervalIntegral.integral_zero] at h1
      linarith

theorem charge_by (hB : MonotoneOn (fun t => B t + b * t) (Icc 0 Q)) (hC : MonotoneOn (fun t => C t + -c * t) (Icc 0 Q)) (h₀ : q₀ ∈ Icc 0 Q)
    (h : Answers C Q (B q₀) q) : (c - b) / 2 * (q - q₀) ^ 2 ≤ net B C q₀ q := by
  rcases lt_trichotomy q₀ q with hlt | rfl | hlt
  · have sub : Icc q₀ q ⊆ Icc 0 Q := Icc_subset_Icc h₀.1 h.mem.2
    have hi := (integrable_mono hlt.le (hB.mono sub)).sub (integrable_mono hlt.le (hC.mono sub))
    have h1 := above_line (α := b * q₀ + c * q) (β := -(b + c)) hlt.le hi fun t ht => by
      have k1 := hB h₀ (sub ht) ht.1
      have k2 := hC (sub ht) h.mem ht.2
      have k3 := h.last (h₀.1.trans_lt hlt)
      simp only at k1 k2 ⊢
      linarith
    exact le_trans (le_of_eq (by ring)) h1
  · simp [net]
  · have sub : Icc q q₀ ⊆ Icc 0 Q := Icc_subset_Icc h.mem.1 h₀.2
    have hi := (integrable_mono hlt.le (hB.mono sub)).sub (integrable_mono hlt.le (hC.mono sub))
    have h1 := below_line (α := b * q₀ + c * q) (β := -(b + c)) hlt.le hi fun t ht => by
      have k1 := hB (sub ht) h₀ ht.2
      have k2 := hC h.mem (sub ht) ht.1
      have k3 := h.next (hlt.trans_le h₀.2)
      simp only at k1 k2 ⊢
      linarith
    have e : net B C q₀ q = -∫ t in q..q₀, (B t - C t) := integral_symm _ _
    rw [e]
    refine le_trans (le_of_eq ?_) (neg_le_neg h1)
    ring

theorem charge_ge (hbc : b ≤ c) (hB : MonotoneOn (fun t => B t + b * t) (Icc 0 Q)) (hC : MonotoneOn (fun t => C t + -c * t) (Icc 0 Q)) (h₀ : q₀ ∈ Icc 0 Q)
    (h : Answers C Q (B q₀) q) : 0 ≤ net B C q₀ q :=
  (mul_nonneg (by linarith) (sq_nonneg _)).trans (charge_by hB hC h₀ h)

theorem quota_ge (hbc : c ≤ b) (hB : AntitoneOn (fun t => B t + b * t) (Icc 0 Q)) (hC : AntitoneOn (fun t => C t + -c * t) (Icc 0 Q)) (h₀ : q₀ ∈ Icc 0 Q)
    (h : Answers C Q (B q₀) q) (nothing : net B C q₀ 0 ≤ 0) (all : net B C q₀ Q ≤ 0) : net B C q₀ q ≤ 0 := by
  rcases h.mem.1.eq_or_lt with e0 | hq0
  · rw [← e0]; exact nothing
  rcases h.mem.2.eq_or_lt with eQ | hqQ
  · rw [eQ]; exact all
  have eq : C q = B q₀ := le_antisymm (h.last hq0) (h.next hqQ)
  have hs : 0 ≤ (b - c) / 2 * (q - q₀) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  rcases lt_trichotomy q₀ q with hlt | rfl | hlt
  · have sub : Icc q₀ q ⊆ Icc 0 Q := Icc_subset_Icc h₀.1 h.mem.2
    have hi := (integrable_anti hlt.le (hB.mono sub)).sub (integrable_anti hlt.le (hC.mono sub))
    have h1 := below_line (α := b * q₀ + c * q) (β := -(b + c)) hlt.le hi fun t ht => by
      have k1 := hB h₀ (sub ht) ht.1
      have k2 := hC (sub ht) h.mem ht.2
      simp only at k1 k2 ⊢
      linarith
    exact h1.trans (by linarith [show (b * q₀ + c * q) * (q - q₀) + -(b + c) * ((q ^ 2 - q₀ ^ 2) / 2) = -((b - c) / 2 * (q - q₀) ^ 2) by ring])
  · simp [net]
  · have sub : Icc q q₀ ⊆ Icc 0 Q := Icc_subset_Icc h.mem.1 h₀.2
    have hi := (integrable_anti hlt.le (hB.mono sub)).sub (integrable_anti hlt.le (hC.mono sub))
    have h1 := above_line (α := b * q₀ + c * q) (β := -(b + c)) hlt.le hi fun t ht => by
      have k1 := hB (sub ht) h₀ ht.2
      have k2 := hC h.mem (sub ht) ht.1
      simp only at k1 k2 ⊢
      linarith
    have e : net B C q₀ q = -∫ t in q..q₀, (B t - C t) := integral_symm _ _
    rw [e]
    linarith [show (b * q₀ + c * q) * (q₀ - q) + -(b + c) * ((q₀ ^ 2 - q ^ 2) / 2) = (b - c) / 2 * (q - q₀) ^ 2 by ring]

theorem corner_needed : Answers (fun t => 20 + t) 2 ((fun t : ℝ => 8 - 4 * t) 1) 0 ∧ net (fun t => 8 - 4 * t) (fun t => 20 + t) 1 0 = 29 / 2 := by
  refine ⟨⟨⟨le_rfl, by norm_num⟩, fun h => absurd h (lt_irrefl _), fun _ => by norm_num⟩, ?_⟩
  have e : net (fun t => 8 - 4 * t) (fun t => 20 + t) 1 0 = ∫ t in (1 : ℝ)..0, (-12 + -5 * t) := by
    unfold net
    congr 1
    funext t
    ring
  rw [e, line_int]
  norm_num

example : 0 ≤ net (fun t => 11 - t) (fun t => 2 * t + t ^ 2) 3 2 := by
  refine charge_ge (b := 1) (c := 2) (Q := 4) (by norm_num) (fun s _ t _ _ => ?_) (fun s hs t _ hst => ?_) ⟨by norm_num, by norm_num⟩
    ⟨⟨by norm_num, by norm_num⟩, fun _ => by norm_num, fun _ => by norm_num⟩
  · simp only; linarith
  · simp only
    have := mul_self_le_mul_self hs.1 hst
    nlinarith

example : net (fun t => 11 - 3 * t) (fun t => 2 + t) 1 4 ≤ 0 := by
  have e : ∀ r : ℝ, net (fun t => 11 - 3 * t) (fun t => 2 + t) 1 r = 9 * (r - 1) + -4 * ((r ^ 2 - 1 ^ 2) / 2) := fun r => by
    rw [← line_int]
    unfold net
    congr 1
    funext t
    ring
  refine quota_ge (b := 3) (c := 1) (Q := 4) (by norm_num) (fun s _ t _ _ => ?_) (fun s _ t _ _ => ?_) ⟨by norm_num, by norm_num⟩
    ⟨⟨by norm_num, le_rfl⟩, fun _ => by norm_num, fun h => absurd h (lt_irrefl _)⟩ (by rw [e]; norm_num) (by rw [e]; norm_num)
  · simp only; linarith
  · simp only; linarith

end Lex.ChargeAndQuota
