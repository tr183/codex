import Lex.CourtsChain
import Lex.CorrelatedBenches

open Finset

namespace Lex.BenchSeats

open Courts CourtsChain Contract

noncomputable def seats (q : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | r + 1, s + 1 => 1 + q * seats q r (s + 1) + (1 - q) * seats q (r + 1) s

noncomputable def pass (q : ℝ) (i j : ℕ) : ℝ := ((i + j).choose i : ℝ) * q ^ i * (1 - q) ^ j

private theorem pass_zero (q : ℝ) : pass q 0 0 = 1 := by simp [pass]

private theorem pass_left (q : ℝ) (i : ℕ) : pass q (i + 1) 0 = q * pass q i 0 := by
  simp only [pass, add_zero, Nat.choose_self, pow_zero]
  ring

private theorem pass_right (q : ℝ) (j : ℕ) : pass q 0 (j + 1) = (1 - q) * pass q 0 j := by
  simp only [pass, zero_add, Nat.choose_zero_right, pow_zero]
  ring

private theorem pass_step (q : ℝ) (i j : ℕ) :
    pass q (i + 1) (j + 1) = q * pass q i (j + 1) + (1 - q) * pass q (i + 1) j := by
  have h : ((i + 1 + (j + 1)).choose (i + 1) : ℝ) = ((i + (j + 1)).choose i : ℝ) + ((i + 1 + j).choose (i + 1) : ℝ) := by
    rw [show i + 1 + (j + 1) = (i + (j + 1)) + 1 by omega, Nat.choose_succ_succ, show i + 1 + j = i + (j + 1) by omega]
    push_cast
    ring
  unfold pass
  rw [h]
  ring

private theorem pass_symm (q : ℝ) (i j : ℕ) : pass q i j = pass (1 - q) j i := by
  have h : (i + j).choose i = (j + i).choose j := by
    rw [add_comm j i]
    exact Nat.choose_symm_add
  unfold pass
  rw [h, sub_sub_cancel]
  ring

private theorem grid_step (q : ℝ) (r s : ℕ) :
    ∑ i ∈ range (r + 1), ∑ j ∈ range (s + 1), pass q i j =
      1 + q * ∑ i ∈ range r, ∑ j ∈ range (s + 1), pass q i j + (1 - q) * ∑ i ∈ range (r + 1), ∑ j ∈ range s, pass q i j := by
  rw [sum_range_succ' _ r, sum_range_succ' _ r]
  have h1 : ∀ i ∈ range r, ∑ j ∈ range (s + 1), pass q (i + 1) j =
      q * ∑ j ∈ range (s + 1), pass q i j + (1 - q) * ∑ j ∈ range s, pass q (i + 1) j := fun i _ => by
    rw [sum_range_succ' _ s, sum_range_succ' _ s, pass_left, sum_congr rfl fun j _ => pass_step q i j, sum_add_distrib,
      ← mul_sum, ← mul_sum]
    ring
  have h2 : ∑ j ∈ range (s + 1), pass q 0 j = 1 + (1 - q) * ∑ j ∈ range s, pass q 0 j := by
    rw [sum_range_succ' _ s, pass_zero, sum_congr rfl fun j _ => pass_right q j, ← mul_sum]
    ring
  rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum, ← mul_sum, h2]
  ring

theorem seats_eq (q : ℝ) : ∀ r s : ℕ, seats q r s = ∑ i ∈ range r, ∑ j ∈ range s, pass q i j
  | 0, _ => by simp [seats]
  | _ + 1, 0 => by simp [seats]
  | r + 1, s + 1 => by rw [seats, seats_eq q r (s + 1), seats_eq q (r + 1) s, grid_step]

noncomputable def added (q : ℝ) (n : ℕ) : ℝ := seats q (n + 2) (n + 2) - seats q (n + 1) (n + 1)

theorem seats_one (q : ℝ) : seats q 1 1 = 1 := by
  rw [seats_eq]
  simp [pass_zero]

theorem first_pair (q : ℝ) : added q 0 = 1 + 2 * q * (1 - q) := by
  unfold added
  rw [seats_eq, seats_eq]
  simp [sum_range_succ, pass]
  ring

private noncomputable def side (q : ℝ) (m k : ℕ) : ℝ := ∑ j ∈ range k, pass q m j

private theorem side_step (q : ℝ) (m k : ℕ) :
    side q (m + 1) (k + 1) = side q m (k + 1) - ((m + 1 + k).choose k : ℝ) * q ^ m * (1 - q) ^ (k + 1) := by
  induction k with
  | zero => simp only [side, zero_add, sum_range_one, pass, add_zero, Nat.choose_self, Nat.choose_zero_right, pow_zero]; ring
  | succ k ih =>
    have e1 : side q (m + 1) (k + 1 + 1) = side q (m + 1) (k + 1) + pass q (m + 1) (k + 1) := sum_range_succ _ _
    have e2 : side q m (k + 1 + 1) = side q m (k + 1) + pass q m (k + 1) := sum_range_succ _ _
    have c1 : ((m + 1 + (k + 1)).choose (m + 1) : ℝ) = ((m + 1 + (k + 1)).choose (k + 1) : ℝ) := by
      exact_mod_cast (Nat.choose_symm_add : (m + 1 + (k + 1)).choose (m + 1) = _)
    have c2 : ((m + (k + 1)).choose m : ℝ) = ((m + (k + 1)).choose (k + 1) : ℝ) := by
      exact_mod_cast (Nat.choose_symm_add : (m + (k + 1)).choose m = _)
    have c3 : ((m + 1 + (k + 1)).choose (k + 1) : ℝ) = ((m + 1 + k).choose k : ℝ) + ((m + (k + 1)).choose (k + 1) : ℝ) := by
      rw [show m + 1 + (k + 1) = (m + 1 + k) + 1 by omega, Nat.choose_succ_succ, show m + 1 + k = m + (k + 1) by omega]
      push_cast
      ring
    rw [e1, e2, ih]
    unfold pass
    rw [c1, c2, c3]
    ring

private noncomputable def base (q : ℝ) (n : ℕ) : ℝ := side q (n + 1) (n + 1) + side (1 - q) (n + 1) (n + 1)

private theorem pass_diag (q : ℝ) (n : ℕ) : pass q n n = (n.centralBinom : ℝ) * (q * (1 - q)) ^ n := by
  unfold pass
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, mul_pow]
  ring

private theorem added_eq (q : ℝ) (n : ℕ) :
    added q n = base q n + ((n + 1).centralBinom : ℝ) * (q * (1 - q)) ^ (n + 1) := by
  unfold added base side
  rw [seats_eq, seats_eq, sum_range_succ _ (n + 1), sum_congr rfl fun i _ => sum_range_succ (pass q i) (n + 1),
    sum_add_distrib, sum_range_succ (pass q (n + 1)) (n + 1), sum_congr rfl fun i _ => pass_symm q i (n + 1), pass_diag]
  ring

private theorem base_zero (q : ℝ) : base q 0 = 1 := by simp [base, side, pass]

private theorem base_mono {q : ℝ} (hx : 0 ≤ q * (1 - q)) (n : ℕ) : base q n ≤ base q (n + 1) := by
  have h1 : side q (n + 2) (n + 2) = side q (n + 1) (n + 1) + pass q (n + 1) (n + 1) -
      ((n + 1 + 1 + (n + 1)).choose (n + 1) : ℝ) * q ^ (n + 1) * (1 - q) ^ (n + 1 + 1) := by
    rw [side_step q (n + 1) (n + 1)]
    congr 1
    exact sum_range_succ _ _
  have h2 : side (1 - q) (n + 2) (n + 2) = side (1 - q) (n + 1) (n + 1) + pass (1 - q) (n + 1) (n + 1) -
      ((n + 1 + 1 + (n + 1)).choose (n + 1) : ℝ) * (1 - q) ^ (n + 1) * q ^ (n + 1 + 1) := by
    rw [side_step (1 - q) (n + 1) (n + 1), sub_sub_cancel]
    congr 1
    exact sum_range_succ _ _
  have h3 : ((n + 1 + 1 + (n + 1)).choose (n + 1) : ℝ) ≤ 2 * ((n + 1).centralBinom : ℝ) := by
    have h := Nat.choose_le_centralBinom n (n + 1)
    have e : (n + 1 + 1 + (n + 1)).choose (n + 1) = (2 * (n + 1)).choose n + (n + 1).centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose, show n + 1 + 1 + (n + 1) = 2 * (n + 1) + 1 by omega, Nat.choose_succ_succ]
    have : (n + 1 + 1 + (n + 1)).choose (n + 1) ≤ 2 * (n + 1).centralBinom := by omega
    exact_mod_cast this
  have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hx (n + 1))
  have e1 := pass_diag q (n + 1)
  have e2 : pass (1 - q) (n + 1) (n + 1) = ((n + 1).centralBinom : ℝ) * (q * (1 - q)) ^ (n + 1) := by
    rw [← pass_symm, e1]
  have e3 : ((n + 1 + 1 + (n + 1)).choose (n + 1) : ℝ) * q ^ (n + 1) * (1 - q) ^ (n + 1 + 1) +
      ((n + 1 + 1 + (n + 1)).choose (n + 1) : ℝ) * (1 - q) ^ (n + 1) * q ^ (n + 1 + 1) =
        ((n + 1 + 1 + (n + 1)).choose (n + 1) : ℝ) * (q * (1 - q)) ^ (n + 1) := by
    rw [mul_pow]
    ring
  unfold base
  rw [h1, h2, e1, e2]
  linarith

private theorem one_le_base {q : ℝ} (hx : 0 ≤ q * (1 - q)) (n : ℕ) : 1 ≤ base q n := by
  induction n with
  | zero => rw [base_zero]
  | succ n ih => exact ih.trans (base_mono hx n)

theorem one_le_added {q : ℝ} (hx : 0 ≤ q * (1 - q)) (n : ℕ) : 1 ≤ added q n := by
  rw [added_eq]
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1).centralBinom) (pow_nonneg hx (n + 1))
  linarith [one_le_base hx n]

variable {R : ℕ → ℝ} {q ρ : ℝ}

theorem fall_per_seat (hR : JuryLaw R q) (hq : 1 / 2 < q) (hq1 : q < 1) (n : ℕ) :
    (R (n + 2) - R (n + 1)) * added q n < (R (n + 1) - R n) * added q (n + 1) := by
  have hx0 : 0 ≤ q * (1 - q) := mul_nonneg (by linarith) (by linarith)
  have hx1 : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hΔ := jury_inc_pos hR hq hq1 n
  have hs := jury_inc_step hR n
  have hb : ((n : ℝ) + 2) * (((n + 2).centralBinom : ℝ) * (q * (1 - q)) ^ (n + 2)) =
      2 * (2 * n + 3) * (q * (1 - q)) * (((n + 1).centralBinom : ℝ) * (q * (1 - q)) ^ (n + 1)) := by
    have h := Nat.succ_mul_centralBinom_succ (n + 1)
    have h' : ((n : ℝ) + 2) * ((n + 2).centralBinom : ℝ) = 2 * (2 * n + 3) * ((n + 1).centralBinom : ℝ) := by
      have : (((n + 1 + 1) * (n + 1 + 1).centralBinom : ℕ) : ℝ) = ((2 * (2 * (n + 1) + 1) * (n + 1).centralBinom : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at this
      linarith
    calc ((n : ℝ) + 2) * (((n + 2).centralBinom : ℝ) * (q * (1 - q)) ^ (n + 2))
        = (((n : ℝ) + 2) * ((n + 2).centralBinom : ℝ)) * (q * (1 - q)) ^ (n + 2) := by ring
      _ = _ := by rw [h']; ring
  have hg := one_le_base hx0 n
  have hm := base_mono hx0 n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  rw [added_eq, added_eq]
  set b₁ := ((n + 1).centralBinom : ℝ) * (q * (1 - q)) ^ (n + 1)
  set b₂ := ((n + 1 + 1).centralBinom : ℝ) * (q * (1 - q)) ^ (n + 1 + 1)
  have hb' : ((n : ℝ) + 2) * b₂ = 2 * (2 * n + 3) * (q * (1 - q)) * b₁ := hb
  have key : 2 * (2 * (n : ℝ) + 3) * (q * (1 - q)) * base q n < ((n : ℝ) + 2) * base q (n + 1) := by
    have k1 : 2 * (2 * (n : ℝ) + 3) * (q * (1 - q)) ≤ 2 * (2 * n + 3) * (1 / 4) :=
      mul_le_mul_of_nonneg_left hx1 (by positivity)
    have k2 := mul_le_mul_of_nonneg_right k1 (by linarith : (0 : ℝ) ≤ base q n)
    have k3 := mul_le_mul_of_nonneg_left hm hn2.le
    nlinarith
  refine lt_of_mul_lt_mul_left ?_ hn2.le
  calc ((n : ℝ) + 2) * ((R (n + 2) - R (n + 1)) * (base q n + b₁))
      = (((n : ℝ) + 2) * (R (n + 2) - R (n + 1))) * (base q n + b₁) := by ring
    _ = (R (n + 1) - R n) * (2 * (2 * n + 3) * (q * (1 - q)) * base q n + 2 * (2 * n + 3) * (q * (1 - q)) * b₁) := by
        rw [hs]; ring
    _ < (R (n + 1) - R n) * (((n : ℝ) + 2) * base q (n + 1) + ((n : ℝ) + 2) * b₂) := by
        rw [hb']; exact mul_lt_mul_of_pos_left (by linarith) hΔ
    _ = ((n : ℝ) + 2) * ((R (n + 1) - R n) * (base q (n + 1) + b₂)) := by ring

noncomputable def sharedSeats (ρ q : ℝ) (n : ℕ) : ℝ := ρ * (n + 1) + (1 - ρ) * seats q (n + 1) (n + 1)

private theorem shared_added (ρ q : ℝ) (n : ℕ) :
    sharedSeats ρ q (n + 1) - sharedSeats ρ q n = ρ + (1 - ρ) * added q n := by
  unfold sharedSeats added
  push_cast
  ring

theorem fall_per_seat_shock (hq : 1 / 2 < q) (hq1 : q < 1) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (n : ℕ) :
    drop (CorrelatedBenches.corrErr ρ q) (n + 1) * (sharedSeats ρ q (n + 1) - sharedSeats ρ q n) <
      drop (CorrelatedBenches.corrErr ρ q) n * (sharedSeats ρ q (n + 2) - sharedSeats ρ q (n + 1)) := by
  have h := fall_per_seat (juryLaw_jury q) hq hq1 n
  have h2 := jury_inc_lt_jury hq hq1 n
  rw [CorrelatedBenches.drop_corrErr, CorrelatedBenches.drop_corrErr, shared_added, shared_added ρ q (n + 1)]
  have k1 := mul_le_mul_of_nonneg_left h2.le h0
  have k2 := mul_lt_mul_of_pos_left h (sub_pos.2 h1)
  have k3 := mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt k1 k2) (sub_pos.2 h1)
  calc _ = (1 - ρ) * (ρ * (Majority.jury q (n + 2) - Majority.jury q (n + 1)) +
        (1 - ρ) * ((Majority.jury q (n + 2) - Majority.jury q (n + 1)) * added q n)) := by ring
    _ < _ := k3
    _ = _ := by ring

variable {W : World} {C : Contract W} {K : ℕ}

private theorem climb {f : ℕ → ℝ} {K a : ℕ} (h : ∀ j, a ≤ j → j < K → f j < f (j + 1)) {m n : ℕ} (ham : a ≤ m)
    (hmn : m < n) (hn : n ≤ K) : f m < f n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  clear hmn
  induction d with
  | zero => exact h m ham (by omega)
  | succ d ih => exact (ih (by omega)).trans (h (m + d + 1) (by omega) (by omega))

variable {Pl : PolicyLadder C {n : ℕ // n ≤ K}} {e c : ℕ → ℝ}

theorem range_from (he : ∀ n, Pl.E n = e n.1) (hcost : ∀ n, Pl.cost n = c n.1) (hE : ∀ j < K, e (j + 1) < e j)
    (hc : ∀ j < K, c j < c (j + 1)) (hp : Pl.Progressive) (hV : 0 < Pl.stake) (hB : 0 < Pl.perUnit) {k : ℕ}
    (below : ∀ j < k, j < K → (c (j + 1) - c j) * Pl.perUnit ≤ (e j - e (j + 1)) * Pl.stake)
    (above : ∀ j, k ≤ j → j < K → (e j - e (j + 1)) * Pl.stake < (c (j + 1) - c j) * Pl.perUnit)
    (n : {n : ℕ // n ≤ K}) : C.Justified (Pl.lay n) ↔ min k K ≤ n.1 := by
  have errs : ∀ {a b : ℕ}, a < b → b ≤ K → e b < e a := fun hab hb => by
    have := climb (f := fun j => -e j) (K := K) (a := 0) (fun j _ hj => neg_lt_neg (hE j hj)) (Nat.zero_le _) hab hb
    linarith
  have costs : ∀ {a b : ℕ}, a < b → b ≤ K → c a < c b := fun hab hb =>
    climb (f := c) (K := K) (a := 0) (fun j _ hj => hc j hj) (Nat.zero_le _) hab hb
  rw [PolicyLadder.justified_iff hp hV hB n]
  constructor
  · rintro ⟨-, h2⟩
    by_contra hlt
    push Not at hlt
    have hk : n.1 < k := lt_of_lt_of_le hlt (min_le_left _ _)
    have hK : n.1 < K := lt_of_lt_of_le hlt (min_le_right _ _)
    have h := h2 ⟨n.1 + 1, hK⟩ (by rw [hcost, hcost]; exact (hc _ hK).le) (by rw [he, he]; exact hE _ hK)
    rw [he, he, hcost, hcost] at h
    exact absurd h (not_lt.2 (below _ hk hK))
  · intro hn
    refine ⟨fun m hm => ?_, fun m hm hem => ?_⟩
    · rw [hcost, hcost] at hm
      rw [he, he]
      rcases lt_trichotomy m.1 n.1 with h | h | h
      · exact errs h n.2
      · rw [h] at hm; exact absurd hm (lt_irrefl _)
      · exact absurd hm (not_lt.2 (costs h m.2).le)
    · rw [he, he] at hem ⊢
      rw [hcost, hcost]
      have hnm : n.1 < m.1 := by
        rcases lt_trichotomy m.1 n.1 with h | h | h
        · exact absurd hem (not_lt.2 (errs h n.2).le)
        · rw [h] at hem; exact absurd hem (lt_irrefl _)
        · exact h
      have hkn : k ≤ n.1 := by
        rcases le_total k K with h | h
        · rwa [min_eq_left h] at hn
        · rw [min_eq_right h] at hn; omega
      have := climb (f := fun j => c j * Pl.perUnit + e j * Pl.stake) (K := K) (a := k)
        (fun j hj hjK => by have := above j hj hjK; show c j * _ + _ < c (j + 1) * _ + _; linarith) hkn hnm m.2
      have h' : c n.1 * Pl.perUnit + e n.1 * Pl.stake < c m.1 * Pl.perUnit + e m.1 * Pl.stake := this
      linarith

theorem range_iff (he : ∀ n, Pl.E n = e n.1) (hcost : ∀ n, Pl.cost n = c n.1) (hE : ∀ j < K, e (j + 1) < e j)
    (hc : ∀ j < K, c j < c (j + 1)) (hp : Pl.Progressive) (hV : 0 < Pl.stake) (hB : 0 < Pl.perUnit) {k : ℕ} (hk : k ≤ K)
    (below : ∀ j < k, j < K → (c (j + 1) - c j) * Pl.perUnit ≤ (e j - e (j + 1)) * Pl.stake) :
    (∀ n : {n : ℕ // n ≤ K}, C.Justified (Pl.lay n) ↔ k ≤ n.1) ↔
      ∀ j, k ≤ j → j < K → (e j - e (j + 1)) * Pl.stake < (c (j + 1) - c j) * Pl.perUnit := by
  constructor
  · intro h j hj hjK
    have h2 := ((PolicyLadder.justified_iff hp hV hB ⟨j, hjK.le⟩).1 ((h ⟨j, hjK.le⟩).2 hj)).2 ⟨j + 1, hjK⟩
      (by rw [hcost, hcost]; exact (hc _ hjK).le) (by rw [he, he]; exact hE _ hjK)
    rwa [he, he, hcost, hcost] at h2
  · intro above n
    rw [range_from he hcost hE hc hp hV hB below above n, min_eq_left hk]

theorem range_seated (hq : 1 / 2 < q) (hq1 : q < 1) (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (he : ∀ n, Pl.E n = CorrelatedBenches.corrErr ρ q n.1) (hcost : ∀ n, Pl.cost n = sharedSeats ρ q n.1)
    (hp : Pl.Progressive) (hV : 0 < Pl.stake) (hB : 0 < Pl.perUnit) :
    ∃ k, (∀ j < k, (sharedSeats ρ q (j + 1) - sharedSeats ρ q j) * Pl.perUnit ≤
          drop (CorrelatedBenches.corrErr ρ q) j * Pl.stake) ∧
      drop (CorrelatedBenches.corrErr ρ q) k * Pl.stake < (sharedSeats ρ q (k + 1) - sharedSeats ρ q k) * Pl.perUnit ∧
      ∀ n : {n : ℕ // n ≤ K}, C.Justified (Pl.lay n) ↔ min k K ≤ n.1 := by
  classical
  have hx : 0 ≤ q * (1 - q) := mul_nonneg (by linarith) (by linarith)
  have one : ∀ j, 1 ≤ sharedSeats ρ q (j + 1) - sharedSeats ρ q j := fun j => by
    rw [shared_added]
    nlinarith [one_le_added hx j]
  have pos : ∀ j, 0 < drop (CorrelatedBenches.corrErr ρ q) j := fun j => by
    rw [CorrelatedBenches.drop_corrErr]
    exact mul_pos (sub_pos.2 h1) (jury_inc_pos (juryLaw_jury q) hq hq1 j)
  have ex : ∃ k, drop (CorrelatedBenches.corrErr ρ q) k * Pl.stake <
      (sharedSeats ρ q (k + 1) - sharedSeats ρ q k) * Pl.perUnit := by
    obtain ⟨k, -, hk⟩ := exists_bench_not_worth_jury hq hq1 (V := Pl.stake) hB
    refine ⟨k, ?_⟩
    have a1 : drop (CorrelatedBenches.corrErr ρ q) k ≤ drop (fun m => 1 - Majority.jury q m) k := by
      rw [CorrelatedBenches.drop_corrErr]
      have := jury_inc_pos (juryLaw_jury q) hq hq1 k
      show _ ≤ (1 - Majority.jury q k) - (1 - Majority.jury q (k + 1))
      nlinarith
    have a2 := mul_le_mul_of_nonneg_right a1 hV.le
    have a3 := mul_le_mul_of_nonneg_right (one k) hB.le
    linarith
  have later : ∀ j, Nat.find ex ≤ j → drop (CorrelatedBenches.corrErr ρ q) j * Pl.stake <
      (sharedSeats ρ q (j + 1) - sharedSeats ρ q j) * Pl.perUnit := fun j hj => by
    induction j, hj using Nat.le_induction with
    | base => exact Nat.find_spec ex
    | succ j _ ih =>
      have s := fall_per_seat_shock hq hq1 h0 h1 j
      have d0 : 0 < sharedSeats ρ q (j + 1) - sharedSeats ρ q j := by linarith [one j]
      have d1 : 0 < sharedSeats ρ q (j + 1 + 1) - sharedSeats ρ q (j + 1) := by linarith [one (j + 1)]
      have s1 := mul_lt_mul_of_pos_right s hV
      have s2 := mul_lt_mul_of_pos_right ih d1
      refine lt_of_mul_lt_mul_right ?_ d0.le
      calc _ = drop (CorrelatedBenches.corrErr ρ q) (j + 1) * (sharedSeats ρ q (j + 1) - sharedSeats ρ q j) * Pl.stake := by ring
        _ < _ := s1
        _ = drop (CorrelatedBenches.corrErr ρ q) j * Pl.stake * (sharedSeats ρ q (j + 1 + 1) - sharedSeats ρ q (j + 1)) := by ring
        _ < _ := s2
        _ = _ := by ring
  refine ⟨Nat.find ex, fun j hj => not_lt.1 (Nat.find_min ex hj), Nat.find_spec ex, ?_⟩
  exact range_from he hcost (fun j _ => by have := pos j; unfold drop at this; linarith) (fun j _ => by linarith [one j])
    hp hV hB (fun j hj _ => not_lt.1 (Nat.find_min ex hj)) fun j hj _ => later j hj

example : added (3 / 4) 0 = 11 / 8 ∧ (Majority.jury (3 / 4) 1 - Majority.jury (3 / 4) 0) / added (3 / 4) 0 = 3 / 44 := by
  have h : Majority.jury (3 / 4) 1 - Majority.jury (3 / 4) 0 = 3 / 32 := by
    rw [(juryLaw_jury (3 / 4)).2 0]; norm_num
  rw [h, first_pair]
  norm_num

section Model

abbrev Two := {n : ℕ // n ≤ 1}

noncomputable def luckB : Fin 3 → ℝ := ![5 / 32, 3 / 32, 3 / 4]

theorem luckB_pos (z : Fin 3) : 0 < luckB z := by fin_cases z <;> norm_num [luckB]

abbrev wrongB (π : Two) (z : Fin 3) : Prop := (z : ℕ) + π.1 ≤ 1

private theorem shared_values : sharedSeats 0 (3 / 4) 0 = 1 ∧ sharedSeats 0 (3 / 4) 1 = 19 / 8 := by
  have h := first_pair (3 / 4)
  unfold added at h
  have h1 := seats_one (3 / 4)
  unfold sharedSeats
  constructor
  · linarith
  · linarith

private theorem err_values : CorrelatedBenches.corrErr 0 (3 / 4) 0 = 1 / 4 ∧ CorrelatedBenches.corrErr 0 (3 / 4) 1 = 5 / 32 := by
  have h0 := (juryLaw_jury (3 / 4)).1
  have h1 := (juryLaw_jury (3 / 4)).2 0
  norm_num at h0 h1
  unfold CorrelatedBenches.corrErr Adjudication.corrRight
  constructor <;> linarith

noncomputable def σB (π : Two) (s : Fin 2 × Fin 3) (b : Fin 2) : ℝ :=
  if b = 0 then 1 + (if wrongB π s.2 then 1 else 0) else sharedSeats 0 (3 / 4) π.1 / 20

private theorem seats_range (π : Two) : 0 ≤ sharedSeats 0 (3 / 4) π.1 / 20 ∧ sharedSeats 0 (3 / 4) π.1 / 20 ≤ 1 := by
  obtain ⟨h0, h1⟩ := shared_values
  obtain ⟨n, hn⟩ := π
  interval_cases n
  · rw [h0]; norm_num
  · rw [h1]; norm_num

theorem σB_nonneg (π : Two) (s : Fin 2 × Fin 3) (b : Fin 2) : 0 ≤ σB π s b := by
  unfold σB
  split_ifs
  · norm_num
  · norm_num
  · exact (seats_range π).1

noncomputable abbrev CB : Contract two := court 2 luckB luckB_pos Two Set.univ σB σB_nonneg

private theorem mass_B (π : Two) (b : Fin 2) : mass CB (fun s _ => wrongB π s.2) b = CorrelatedBenches.corrErr 0 (3 / 4) π.1 := by
  obtain ⟨h0, h1⟩ := err_values
  obtain ⟨n, hn⟩ := π
  interval_cases n
  · rw [h0]
    simp [Courts.mass, Fintype.sum_prod_type, Fin.sum_univ_three, luckB, wrongB]
    norm_num
  · rw [h1]
    simp [Courts.mass, Fintype.sum_prod_type, Fin.sum_univ_three, luckB, wrongB]
    norm_num

noncomputable def PB : PolicyLadder CB Two where
  lay π := π
  feasible_lay _ := Set.mem_univ _
  only_lay l _ := ⟨l, rfl⟩
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  case _ := 1
  case_nonneg _ _ := zero_le_one
  E π := CorrelatedBenches.corrErr 0 (3 / 4) π.1
  wrong π s _ := wrongB π s.2
  wrong_mass π b _ := (mass_B π b).trans (mul_one _).symm
  party π s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σB π s 0 = _
    simp only [σB]
    split_ifs <;> norm_num at *
  cost π := sharedSeats 0 (3 / 4) π.1
  base _ _ := 0
  tax _ _ := 1 / 20
  tax_nonneg _ _ := by norm_num
  payer π s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σB π s 1 = 0 - sharedSeats 0 (3 / 4) π.1 * (1 / 20)
    simp [σB]
    ring
  other _ _ _ _ hb hj := (not_mem01 hb hj).elim

theorem three_judges (n : Two) : CB.Justified n ↔ n.1 = 1 := by
  have hstake : PB.stake = 1 := by simp [PolicyLadder.stake, PB]
  have hunit : PB.perUnit = 1 / 20 := by
    unfold PolicyLadder.perUnit
    rw [show PB.payers = {1} from rfl, Finset.sum_singleton]
    show (1 : ℝ) * ∑ s ∈ CB.states, CB.prob s * (1 / 20) = 1 / 20
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, luckB]
    norm_num
  have hprog : PB.Progressive := by
    intro π s j hj
    rw [Finset.mem_singleton.1 hj]
    show (-1 : ℝ) ≤ -σB π s 1
    have := (seats_range π).2
    simp only [σB]
    norm_num
    linarith
  obtain ⟨k, -, hk, h⟩ := range_seated (Pl := PB) (q := 3 / 4) (ρ := 0) (by norm_num) (by norm_num) le_rfl one_pos
    (fun _ => rfl) (fun _ => rfl) hprog (by rw [hstake]; exact one_pos) (by rw [hunit]; norm_num)
  have hk1 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    subst this
    obtain ⟨a0, a1⟩ := shared_values
    obtain ⟨b0, b1⟩ := err_values
    rw [hstake, hunit] at hk
    unfold drop at hk
    rw [zero_add, a0, a1, b0, b1] at hk
    norm_num at hk
  have := h n
  rw [min_eq_right hk1] at this
  exact this.trans ⟨fun h1 => le_antisymm n.2 h1, fun h1 => h1.ge⟩

end Model

end Lex.BenchSeats
