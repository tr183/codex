import Lex.International
import Lex.TradeII
import Lex.IntlGaps
import Lex.BenchmarkGapsII
import Lex.LambdaRatios
import Lex.ChooserFacts

namespace Lex.NydMxiIntl

open Finset

section Unilateral

open Lex.International

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Economy ι)

noncomputable def uni (p : ι) : ι → ℝ := Function.update E.aN p (E.aE p)

theorem sum_uni (p : ι) : ∑ j, uni E p j = ∑ j, E.aN j + (E.aE p - E.aN p) := by
  unfold uni
  rw [Finset.sum_update_of_mem (Finset.mem_univ p), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ E.aN (Finset.mem_univ p)]
  ring

theorem unilateral_insider (p : ι) :
    E.U (uni E p) p = E.U E.aN p - E.κ p * (E.aE p - E.aN p) ^ 2 / 2 := by
  unfold Economy.U
  rw [sum_uni]
  have hu : uni E p p = E.aE p := by unfold uni; simp
  rw [hu]
  have hk := (E.κ_pos p).ne'
  have hb : E.β p = E.κ p * E.aN p := by unfold Economy.aN; field_simp
  rw [hb]
  ring

theorem unilateral_outsider (p : ι) {j : ι} (hj : j ≠ p) :
    E.U (uni E p) j = E.U E.aN j + E.β j * (E.aE p - E.aN p) := by
  unfold Economy.U
  rw [sum_uni]
  have hu : uni E p j = E.aN j := by unfold uni; simp [hj]
  rw [hu]
  ring

theorem unilateral_surplus (p : ι) :
    E.S (uni E p) = E.S E.aN + E.n p * E.κ p * (E.aE p - E.aN p) ^ 2 / 2 := by
  rw [E.S_eq, E.S_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ (fun i => E.B * E.aN i -
    E.n i * E.κ i * E.aN i ^ 2 / 2) (Finset.mem_univ p)]
  have hrest : ∑ i ∈ Finset.univ.erase p, (E.B * uni E p i - E.n i * E.κ i * uni E p i ^ 2 / 2) =
      ∑ i ∈ Finset.univ.erase p, (E.B * E.aN i - E.n i * E.κ i * E.aN i ^ 2 / 2) :=
    Finset.sum_congr rfl fun i hi => by
      have : uni E p i = E.aN i := by unfold uni; simp [Finset.ne_of_mem_erase hi]
      rw [this]
  rw [hrest]
  have hu : uni E p p = E.aE p := by unfold uni; simp
  rw [hu]
  have hd := E.aE_sub_aN p
  have hn := (E.n_pos p).ne'
  have hk := (E.κ_pos p).ne'
  have hB : E.B = E.n p * E.β p + E.n p * E.κ p * (E.aE p - E.aN p) := by
    rw [hd]; field_simp; ring
  have hb : E.β p = E.κ p * E.aN p := by unfold Economy.aN; field_simp
  rw [hB, hb]
  ring

theorem unilateral_every (p : ι)
    (hsep : ∀ j, j ≠ p → 0 < E.β j → E.U (uni E p) j ≤ E.U (uni E p) p)
    {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ i, E.n i * φ (E.U E.aN i) ≤ ∑ i, E.n i * φ (E.U (uni E p) i) := by
  have hd : 0 ≤ E.aE p - E.aN p := by linarith [E.aN_le_aE p]
  refine Chooser.sum_chooser_le_of_noCross (S := Finset.univ) (w := E.n) (x := fun i => E.U (uni E p) i)
    (y := fun i => E.U E.aN i) (fun i _ => (E.n_pos i).le) ?_ ?_ hφ
  · intro i _ j _ hi hj

    have hip : i = p := by
      by_contra hne
      have := unilateral_outsider E p hne
      have : 0 ≤ E.β i * (E.aE p - E.aN p) := mul_nonneg (E.β_nonneg i) hd
      linarith
    subst hip
    by_cases hjp : j = i
    · subst hjp; exact le_rfl
    · have h1 := unilateral_outsider E i hjp
      have hβ : 0 < E.β j := by
        by_contra hb
        have : E.β j = 0 := le_antisymm (not_lt.1 hb) (E.β_nonneg j)
        rw [this] at h1
        linarith
      exact hsep j hjp hβ
  · have h := unilateral_surplus E p
    have h0 : 0 ≤ E.n p * E.κ p * (E.aE p - E.aN p) ^ 2 / 2 := by
      have := E.n_pos p; have := E.κ_pos p; positivity
    unfold Economy.S at h
    linarith

end Unilateral

section Tariff

open Lex.TradeII

theorem tariff_removal_iff {a t lam : ℝ} (ht : 0 < t) (hlt : 3 * t < 2 * a) :
    LambdaRatios.Passes lam (foreignSurplus a 0 - foreignSurplus a t) (homeSurplus a t - homeSurplus a 0) ↔
      lam < (2 * a - t) / (2 * a - 3 * t) := by
  rw [foreign_loss, home_gain, LambdaRatios.passes_iff_lt_ratio (by positivity)]
  have h1 : 0 < 2 * a - 3 * t := by linarith
  have e : t * (2 * a - t) / 8 / (t * (2 * a - 3 * t) / 8) = (2 * a - t) / (2 * a - 3 * t) := by
    field_simp
  rw [e]

theorem tariff_removal_optimal {a : ℝ} (ha : 0 < a) :
    (2 * a - a / 3) / (2 * a - 3 * (a / 3)) = 5 / 3 := by
  field_simp; ring

end Tariff

section BulowRogoff

noncomputable def deposit (r : ℝ) (p : ℕ → ℝ) (T : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 + r) * deposit r p T k + p (T + k)

theorem deposit_eq {r : ℝ} {p D : ℕ → ℝ} (hD : ∀ t, D (t + 1) = (1 + r) * D t - p t) (T k : ℕ) :
    deposit r p T k = (1 + r) ^ k * D T - D (T + k) := by
  induction k with
  | zero => simp [deposit]
  | succ k ih =>
    simp only [deposit]
    rw [ih, show T + (k + 1) = (T + k) + 1 by ring, hD (T + k)]
    ring

theorem bulow_rogoff {r s : ℝ} {p D : ℕ → ℝ} (hD : ∀ t, D (t + 1) = (1 + r) * D t - p t) (hr : 0 < r)
    (hs : 0 < s) (hle : ∀ t, D t ≤ s) (hsup : ∀ ε > 0, ∃ t, s - ε < D t) :
    ∃ T, ∀ k, 0 ≤ deposit r p T k ∧ (0 < k → 0 < deposit r p T k) := by
  have hr1 : 0 < 1 + r := by linarith
  obtain ⟨T, hT⟩ := hsup (s - s / (1 + r)) (by
    have : s / (1 + r) < s := (div_lt_iff₀ hr1).2 (by nlinarith)
    linarith)
  have hDT : s < (1 + r) * D T := by
    have h : s / (1 + r) < D T := by linarith
    rwa [div_lt_iff₀ hr1, mul_comm] at h
  refine ⟨T, fun k => ?_⟩
  rw [deposit_eq hD T k]
  have hDT0 : 0 < D T := by nlinarith
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · subst h0; simp
  · have hpow : (1 + r) ≤ (1 + r) ^ k := by
      calc (1 + r) = (1 + r) ^ 1 := (pow_one _).symm
        _ ≤ (1 + r) ^ k := pow_le_pow_right₀ (by linarith) hk
    have h1 : (1 + r) * D T ≤ (1 + r) ^ k * D T := mul_le_mul_of_nonneg_right hpow hDT0.le
    have h2 := hle (T + k)
    exact ⟨by linarith, fun _ => by linarith⟩

end BulowRogoff

section Weighted

theorem state_le_weighted {ι : Type*} {φ : ℝ → ℝ} (hφ : Chooser φ) {P : Finset ι} {w y : ι → ℝ} {wv x L : ℝ}
    (hn : 0 < P.card) (hL : 0 ≤ L) (hw : ∀ b ∈ P, 0 ≤ w b) (hy : ∀ b ∈ P, x + L ≤ y b)
    (hmean : ∑ b ∈ P, w b ≤ P.card * wv) :
    wv * φ x + ∑ b ∈ P, w b * φ (y b) ≤ wv * φ (x + L) + ∑ b ∈ P, w b * φ (y b - L / P.card) := by
  have hnpos : (0 : ℝ) < P.card := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ P.card := Nat.one_le_cast.2 hn
  have hLn : L / P.card ≤ L := div_le_self hL hn1
  rcases hL.eq_or_lt with h0 | hLpos
  · subst h0; simp
  have hg : 0 ≤ φ (x + L) - φ x := sub_nonneg.2 (hφ.1 (by linarith))

  have key : ∀ b ∈ P, φ (y b) - φ (y b - L / P.card) ≤ (φ (x + L) - φ x) / P.card := by
    intro b hb
    have h := Chooser.secant_le' hφ (x₁ := x) (y₁ := x + L) (x₂ := y b - L / P.card) (y₂ := y b) (by linarith)
      (by linarith [div_nonneg hL hnpos.le]) (by linarith [hy b hb]) (by linarith [hy b hb])
    have e1 : x + L - x = L := by ring
    have e2 : y b - (y b - L / P.card) = L / P.card := by ring
    rw [e1, e2] at h
    rw [le_div_iff₀ hnpos]
    have h' : (φ (y b) - φ (y b - L / P.card)) * L ≤ (φ (x + L) - φ x) * L / P.card := by
      rw [mul_div_assoc]; exact h
    rw [le_div_iff₀ hnpos] at h'
    nlinarith
  have hs : ∑ b ∈ P, w b * (φ (y b) - φ (y b - L / P.card)) ≤
      (∑ b ∈ P, w b) * ((φ (x + L) - φ x) / P.card) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (key b hb) (hw b hb)
  have hm : (∑ b ∈ P, w b) * ((φ (x + L) - φ x) / P.card) ≤ wv * (φ (x + L) - φ x) := by
    rw [← mul_div_assoc, div_le_iff₀ hnpos]
    nlinarith [mul_le_mul_of_nonneg_left hmean hg]
  have e : ∑ b ∈ P, w b * (φ (y b) - φ (y b - L / P.card)) =
      ∑ b ∈ P, w b * φ (y b) - ∑ b ∈ P, w b * φ (y b - L / P.card) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
  linarith

theorem util_rejects_weighted {ι : Type*} {P : Finset ι} {w y : ι → ℝ} {wv x L : ℝ} (hn : 0 < P.card) (hL : 0 < L)
    (hmean : (P.card : ℝ) * wv < ∑ b ∈ P, w b) :
    wv * (x + L) + ∑ b ∈ P, w b * (y b - L / P.card) < wv * x + ∑ b ∈ P, w b * y b := by
  have hnpos : (0 : ℝ) < P.card := Nat.cast_pos.2 hn
  have e : ∑ b ∈ P, w b * (y b - L / P.card) = ∑ b ∈ P, w b * y b - (∑ b ∈ P, w b) * (L / P.card) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [e]
  have : wv * L < (∑ b ∈ P, w b) * (L / P.card) := by
    rw [← mul_div_assoc, lt_div_iff₀ hnpos]; nlinarith
  linarith

end Weighted

section I67

open Lex.BenchmarkGapsII

variable {J : Type*} [Fintype J]

noncomputable def gainOf (x : ℝ) : ℝ := max x 0
noncomputable def lossOf (x : ℝ) : ℝ := max (-x) 0

theorem gain_sub_loss (x : ℝ) : gainOf x - lossOf x = x := by
  unfold gainOf lossOf
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem changes_sum {a p : ℝ} {m e θ x xs : J → ℝ} (hm : ∑ j, m j = 1) (hθ : ∑ j, θ j = 1) (h : Opt a m e xs) :
    ∑ j, (polW a p m e θ xs j - polW a p m e θ x j) =
      (worldTerm m x - worldTerm m xs) ^ 2 / 2 + (∑ j, m j * e j * (x j - xs j) ^ 2) / 2 := by
  rw [Finset.sum_sub_distrib, polW_sum hm hθ, polW_sum hm hθ, wW_gap h]

theorem gains_eq {a p : ℝ} {m e θ x xs : J → ℝ} (hm : ∑ j, m j = 1) (hθ : ∑ j, θ j = 1) (h : Opt a m e xs) :
    ∑ j, gainOf (polW a p m e θ xs j - polW a p m e θ x j) =
      ∑ j, lossOf (polW a p m e θ xs j - polW a p m e θ x j) + (wW a m e xs - wW a m e x) := by
  rw [← polW_sum hm hθ, ← polW_sum hm hθ, ← Finset.sum_sub_distrib]
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => gain_sub_loss _

theorem i67_any_iff {a p lam : ℝ} {m e θ x xs : J → ℝ} (hm : ∑ j, m j = 1) (hθ : ∑ j, θ j = 1) (h : Opt a m e xs)
    (hL : 0 < ∑ j, lossOf (polW a p m e θ xs j - polW a p m e θ x j)) :
    LambdaRatios.Passes lam (∑ j, gainOf (polW a p m e θ xs j - polW a p m e θ x j))
        (∑ j, lossOf (polW a p m e θ xs j - polW a p m e θ x j)) ↔
      lam < 1 + (wW a m e xs - wW a m e x) / ∑ j, lossOf (polW a p m e θ xs j - polW a p m e θ x j) := by
  rw [LambdaRatios.passes_iff_lt_ratio hL, gains_eq hm hθ h, add_div, div_self hL.ne']

theorem i67_no_loser {a p lam : ℝ} {m e θ x xs : J → ℝ} (hm : ∑ j, m j = 1) (hθ : ∑ j, θ j = 1) (h : Opt a m e xs)
    (hL : ∑ j, lossOf (polW a p m e θ xs j - polW a p m e θ x j) = 0) (hgap : wW a m e x < wW a m e xs) :
    LambdaRatios.Passes lam (∑ j, gainOf (polW a p m e θ xs j - polW a p m e θ x j))
        (∑ j, lossOf (polW a p m e θ xs j - polW a p m e θ x j)) := by
  unfold LambdaRatios.Passes
  rw [gains_eq hm hθ h, hL]
  linarith

end I67

end Lex.NydMxiIntl
