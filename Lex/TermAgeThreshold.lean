import Lex.BandsPeriods

open Finset

namespace Lex
namespace TermAgeThreshold

section Term

noncomputable def termAvg (a c : ℝ) (n : ℕ) : ℝ := 1 - a * (((n : ℝ) - 1) / 2) - c * (1 / (n : ℝ))

theorem sum_range_cast (n : ℕ) : ∑ t ∈ range n, (t : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem termAvg_eq_avg (a c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    termAvg a c n = ((∑ t ∈ range n, (1 - a * (t : ℝ))) - c) / n := by
  have hn' : (n : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith
  rw [sum_sub_distrib, ← mul_sum, sum_range_cast]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  unfold termAvg
  field_simp

theorem termAvg_succ_sub (a c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    termAvg a c (n + 1) - termAvg a c n = c / ((n : ℝ) * ((n : ℝ) + 1)) - a / 2 := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold termAvg
  push_cast
  field_simp
  ring

theorem termAvg_succ_le_iff (a c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    termAvg a c (n + 1) ≤ termAvg a c n ↔ 2 * c ≤ a * ((n : ℝ) * ((n : ℝ) + 1)) := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) := by positivity
  rw [← sub_nonpos, termAvg_succ_sub a c hn, sub_nonpos, div_le_iff₀ hp]
  constructor <;> intro h <;> linarith

theorem termAvg_anti_from {a c : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n)
    (h : 2 * c ≤ a * ((n : ℝ) * ((n : ℝ) + 1))) : ∀ k, termAvg a c (n + k) ≤ termAvg a c n := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 1 ≤ n + k := le_trans hn (Nat.le_add_right n k)
    have hmono : (n : ℝ) * ((n : ℝ) + 1) ≤ ((n + k : ℕ) : ℝ) * (((n + k : ℕ) : ℝ) + 1) := by
      push_cast
      have : (0 : ℝ) ≤ k := by positivity
      nlinarith
    have h2 : 2 * c ≤ a * (((n + k : ℕ) : ℝ) * (((n + k : ℕ) : ℝ) + 1)) :=
      le_trans h (mul_le_mul_of_nonneg_left hmono ha)
    have := (termAvg_succ_le_iff a c hk).2 h2
    rw [← add_assoc]
    linarith

theorem termAvg_mono_to {a c : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 1 ≤ m) :
    ∀ n, m ≤ n → a * (((n : ℝ) - 1) * (n : ℝ)) ≤ 2 * c → termAvg a c m ≤ termAvg a c n := by
  intro n hmn
  induction n, hmn using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ n hmn ih =>
    intro h
    have hn : 1 ≤ n := le_trans hm hmn
    have hcast : (((n + 1 : ℕ) : ℝ) - 1) * ((n + 1 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by push_cast; ring
    rw [hcast] at h
    have hprev : a * (((n : ℝ) - 1) * (n : ℝ)) ≤ 2 * c := by
      have : ((n : ℝ) - 1) * (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
      exact le_trans (mul_le_mul_of_nonneg_left this ha) h
    have hstep : termAvg a c n ≤ termAvg a c (n + 1) := by
      have := termAvg_succ_sub a c hn
      have h1 : (0 : ℝ) < n := by exact_mod_cast hn
      have hp : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) := by positivity
      have : a / 2 ≤ c / ((n : ℝ) * ((n : ℝ) + 1)) := by
        rw [le_div_iff₀ hp]; linarith
      linarith
    exact le_trans (ih hprev) hstep

theorem term_best {a c : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n)
    (hlo : a * (((n : ℝ) - 1) * (n : ℝ)) ≤ 2 * c) (hhi : 2 * c ≤ a * ((n : ℝ) * ((n : ℝ) + 1))) :
    ∀ m, 1 ≤ m → termAvg a c m ≤ termAvg a c n := by
  intro m hm
  rcases le_total m n with h | h
  · exact termAvg_mono_to ha hm n h hlo
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact termAvg_anti_from ha hn hhi k

theorem term_best_zero_cost {a : ℝ} (ha : 0 ≤ a) : ∀ m, 1 ≤ m → termAvg a 0 m ≤ termAvg a 0 1 :=
  term_best ha le_rfl (by norm_num) (by push_cast; nlinarith)

theorem twelve_best_iff {a c : ℝ} (ha : 0 ≤ a) (h : 66 * a ≤ c ∧ c ≤ 78 * a) :
    ∀ m, 1 ≤ m → termAvg a c m ≤ termAvg a c 12 := by
  refine term_best ha (by norm_num) ?_ ?_ <;> push_cast <;> linarith [h.1, h.2]

theorem twelve_band_of_best {a c : ℝ} (h11 : termAvg a c 11 ≤ termAvg a c 12)
    (h13 : termAvg a c 13 ≤ termAvg a c 12) : 66 * a ≤ c ∧ c ≤ 78 * a := by
  have e1 := (termAvg_succ_le_iff a c (n := 12) (by norm_num)).1 h13
  have e2 := termAvg_succ_sub a c (n := 11) (by norm_num)
  push_cast at e1 e2
  constructor
  · have : 0 ≤ c / ((11 : ℝ) * (11 + 1)) - a / 2 := by linarith
    have hh : (0 : ℝ) < 11 * (11 + 1) := by norm_num
    rw [sub_nonneg, le_div_iff₀ hh] at this
    linarith
  · linarith

theorem termAvg_mean {ι : Type*} (s : Finset ι) (w a c : ι → ℝ) (hw1 : ∑ i ∈ s, w i = 1) (n : ℕ) :
    ∑ i ∈ s, w i * termAvg (a i) (c i) n = termAvg (∑ i ∈ s, w i * a i) (∑ i ∈ s, w i * c i) n := by
  unfold termAvg
  have e : ∀ i ∈ s, w i * (1 - a i * (((n : ℝ) - 1) / 2) - c i * (1 / (n : ℝ))) =
      w i - (w i * a i) * (((n : ℝ) - 1) / 2) - (w i * c i) * (1 / (n : ℝ)) := fun i _ => by ring
  rw [sum_congr rfl e, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hw1]

theorem nonrenewable_best {a c d : ℝ} {n : ℕ} (hbest : ∀ m, 1 ≤ m → termAvg a c m ≤ termAvg a c n) (hd : 0 ≤ d)
    (s : Finset ℕ) (hs : ∀ m ∈ s, 1 ≤ m) (p : ℕ → ℝ) (hp : ∀ m ∈ s, 0 ≤ p m) :
    ∑ m ∈ s, p m * m * (termAvg a c m - d) ≤ (∑ m ∈ s, p m * m) * termAvg a c n := by
  rw [sum_mul]
  refine sum_le_sum fun m hm => ?_
  have h0 : 0 ≤ p m * m := mul_nonneg (hp m hm) (Nat.cast_nonneg m)
  exact mul_le_mul_of_nonneg_left (by linarith [hbest m (hs m hm)]) h0

theorem nonrenewable_strict {a c d : ℝ} {n : ℕ} (hbest : ∀ m, 1 ≤ m → termAvg a c m ≤ termAvg a c n) (hd : 0 < d)
    (s : Finset ℕ) (hs : ∀ m ∈ s, 1 ≤ m) (p : ℕ → ℝ) (hp : ∀ m ∈ s, 0 ≤ p m)
    (hpos : ∃ m ∈ s, 0 < p m) :
    ∑ m ∈ s, p m * m * (termAvg a c m - d) < (∑ m ∈ s, p m * m) * termAvg a c n := by
  rw [sum_mul]
  obtain ⟨m₀, hm₀, hp₀⟩ := hpos
  refine sum_lt_sum (fun m hm => ?_) ⟨m₀, hm₀, ?_⟩
  · have h0 : 0 ≤ p m * m := mul_nonneg (hp m hm) (Nat.cast_nonneg m)
    exact mul_le_mul_of_nonneg_left (by linarith [hbest m (hs m hm)]) h0
  · have h1 : (1 : ℝ) ≤ m₀ := by exact_mod_cast hs m₀ hm₀
    have h0 : 0 < p m₀ * m₀ := mul_pos hp₀ (by linarith)
    exact mul_lt_mul_of_pos_left (by linarith [hbest m₀ (hs m₀ hm₀)]) h0

end Term

section Vote

open BandsPeriods

theorem agePres_of_plateau {q : ℕ → ℝ} {Lin Lout : ℝ} (hin : 0 ≤ Lin) (hout : 0 ≤ Lout) {x₀ xA : ℕ}
    (hplat : q xA ≤ q x₀) (hA : agePres q Lin Lout xA = true) : agePres q Lin Lout x₀ = true := by
  unfold agePres at hA ⊢
  simp only [decide_eq_true_eq] at hA ⊢
  nlinarith

theorem voting_age_le_plateau {q : ℕ → ℝ} {Lin Lout : ℝ} (hin : 0 ≤ Lin) (hout : 0 ≤ Lout) {x₀ xA : ℕ}
    (hplat : q xA ≤ q x₀) (hA : agePres q Lin Lout xA = true) (hex : ∃ x, agePres q Lin Lout x = true) :
    (by classical exact Nat.find hex) ≤ x₀ := by
  classical
  exact Nat.find_min' hex (agePres_of_plateau hin hout hplat hA)

end Vote

section Record

theorem record_gain_crosses {v k x : ℝ} (hv : 0 < v) : 0 ≤ v * x - k ↔ k / v ≤ x := by
  rw [div_le_iff₀ hv]; constructor <;> intro h <;> linarith

def twoErr (A B p : ℝ) : ℝ := p * B - (1 - p) * A

theorem twoErr_record (v k Δ p : ℝ) : twoErr k (v * Δ - k) p = v * (p * Δ) - k := by
  unfold twoErr; ring

theorem threshold_excess_eq_delta {v k Δ : ℝ} (hv : 0 < v) (hΔ : 0 < Δ) :
    k / (k + (v * Δ - k)) * Δ = k / v := by
  have : k + (v * Δ - k) = v * Δ := by ring
  rw [this]
  field_simp

theorem delta_le_of {klo k s H shi Hhi : ℝ} (hklo : 0 ≤ klo) (hk : klo ≤ k) (hs : 0 < s) (hH : 0 < H)
    (hsH : s * H ≤ shi * Hhi) : klo / (shi * Hhi) ≤ k / (s * H) := by
  have h1 : 0 < s * H := mul_pos hs hH
  have h2 : 0 < shi * Hhi := lt_of_lt_of_le h1 hsH
  calc klo / (shi * Hhi) ≤ klo / (s * H) := div_le_div_of_nonneg_left hklo h1 hsH
    _ ≤ k / (s * H) := div_le_div_of_nonneg_right hk h1.le

theorem redemption_anti {x : ℕ → ℝ} {δ δ' : ℝ} (hδ : δ ≤ δ') (hx : ∃ t, x t ≤ δ) (hx' : ∃ t, x t ≤ δ') :
    BandsPeriods.firstCross x (fun _ => δ') hx' ≤ BandsPeriods.firstCross x (fun _ => δ) hx := by
  classical
  unfold BandsPeriods.firstCross
  exact Nat.find_min' hx' (le_trans (Nat.find_spec hx) hδ)

theorem delta_values : (4 : ℝ) / 100 < 4570 / 95000 ∧ (4570 : ℝ) / 95000 < 5 / 100 ∧
    (2 : ℝ) / 100 < 2285 / 95000 ∧ (2285 : ℝ) / 95000 < 3 / 100 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end Record

section Review

open BandsPeriods

theorem review_crossing {inc : ℕ → ℝ} (hinc : Antitone inc) {D₀ ρ C : ℝ} (hD : 0 ≤ D₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hx : ∃ t, inc t + D₀ * ρ ^ t ≤ C) :
    Crossing (fun t => (inc t + D₀ * ρ ^ t) - C) (firstCross (fun t => inc t + D₀ * ρ ^ t) (fun _ => C) hx) :=
  crossing_firstCross (fun _ _ h => add_le_add (hinc h) (geometric_antitone hD hρ0 hρ1 h)) (fun _ _ _ => le_rfl) hx

theorem review_later_with_deterrence {inc : ℕ → ℝ} {D₀ D₀' ρ C : ℝ} (hρ0 : 0 ≤ ρ) (hDD : D₀ ≤ D₀')
    (hx : ∃ t, inc t + D₀ * ρ ^ t ≤ C) (hx' : ∃ t, inc t + D₀' * ρ ^ t ≤ C) :
    firstCross (fun t => inc t + D₀ * ρ ^ t) (fun _ => C) hx ≤
      firstCross (fun t => inc t + D₀' * ρ ^ t) (fun _ => C) hx' := by
  classical
  unfold firstCross
  refine Nat.find_min' hx ?_
  have h := Nat.find_spec hx'
  have : D₀ * ρ ^ (Nat.find hx') ≤ D₀' * ρ ^ (Nat.find hx') :=
    mul_le_mul_of_nonneg_right hDD (pow_nonneg hρ0 _)
  simp only at h ⊢
  linarith

theorem review_at_once {inc : ℕ → ℝ} {D₀ ρ C : ℝ} (h0 : inc 0 + D₀ * ρ ^ 0 ≤ C)
    (hx : ∃ t, inc t + D₀ * ρ ^ t ≤ C) : firstCross (fun t => inc t + D₀ * ρ ^ t) (fun _ => C) hx = 0 := by
  classical
  unfold firstCross
  exact Nat.le_zero.1 (Nat.find_min' hx h0)

theorem review_breakeven {i D₀ ρ C : ℝ} (hD : 0 < D₀) (hiC : i < C) (hρ : 0 < ρ) (R : ℕ) :
    i + D₀ * ρ ^ R ≤ C ↔ Real.log (D₀ / (C - i)) ≤ R * Real.log (1 / ρ) := by
  rw [← geometric_cross_iff hD (by linarith) hρ R]
  constructor <;> intro h <;> linarith

end Review

section Identification

open BandsPeriods

theorem procedure_no_later {b c : ℕ → ℝ} {τ : ℕ} (hb : ∀ u, τ ≤ u → b u = 0) (hc : ∀ u, 0 < c u) :
    ∀ N, τ < N → V (fun u => b u - c u) N < V (fun u => b u - c u) τ := by
  intro N hN
  rw [V_add hN.le]
  have hne : (Ico τ N).Nonempty := ⟨τ, by simp [hN]⟩
  have : ∑ u ∈ Ico τ N, (b u - c u) < 0 := by
    apply sum_neg (fun u hu => ?_) hne
    have := (mem_Ico.1 hu).1
    rw [hb u this]; linarith [hc u]
  linarith

end Identification

end TermAgeThreshold
end Lex
