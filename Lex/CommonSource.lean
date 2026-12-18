import Mathlib

namespace Lex.CommonSource

theorem disc_ge_rules (m ρ : ℚ) (hm : 0 ≤ m) (h : m ≤ ρ) : -ρ ≤ -m ∧ -ρ ≤ 0 := by
  constructor <;> linarith

theorem disc_mean_lt_iff (m p ρ : ℚ) (hm : 0 < m) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : m ≤ ρ) :
    -ρ < -(p * m) ↔ ¬ (p = 1 ∧ ρ = m) := by
  constructor
  · rintro hlt ⟨rfl, rfl⟩
    linarith
  · intro hn
    by_cases hp : p = 1
    · subst hp
      have : ρ ≠ m := fun e => hn ⟨rfl, e⟩
      have : m < ρ := lt_of_le_of_ne h (Ne.symm this)
      linarith
    · have hp' : p < 1 := lt_of_le_of_ne hp1 hp
      have : p * m < m := by nlinarith
      linarith

theorem corner_same (m : ℚ) (f : ℚ → ℚ) : (1 - 1) * f 0 + 1 * f (-m) = f (-m) := by ring

theorem rules_low (m p ρ : ℚ) (hρ : ρ ≤ m * p) (hlt : ρ < m) :
    -m < -ρ ∧ -(p * m) ≤ -ρ := by
  constructor <;> nlinarith

theorem band_split (m p ρ : ℚ) (h1 : m * p < ρ) (h2 : ρ < m) :
    -ρ < -(p * m) ∧ -m < -ρ := by
  constructor <;> nlinarith

def flips {n : ℕ} (t : Bool) (r : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => r i ≠ t)).card

def Fits {n : ℕ} (k : ℕ) (t : Bool) (r : Fin n → Bool) : Prop := flips t r ≤ k

theorem flips_add {n : ℕ} (r : Fin n → Bool) : flips true r + flips false r = n := by
  unfold flips
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i => r i ≠ true)
  have e : (Finset.univ.filter (fun i => ¬ (r i ≠ true))) = Finset.univ.filter (fun i => r i ≠ false) := by
    ext i; cases r i <;> simp
  rw [e] at h
  simpa using h

theorem undecided_iff (n k : ℕ) :
    (∃ r : Fin n → Bool, Fits k true r ∧ Fits k false r) ↔ n ≤ 2 * k := by
  constructor
  · rintro ⟨r, h1, h2⟩
    have := flips_add r
    unfold Fits at h1 h2
    omega
  · intro hn
    refine ⟨fun i => decide (i.val < k), ?_, ?_⟩
    · unfold Fits flips
      have : (Finset.univ.filter (fun i : Fin n => decide (i.val < k) ≠ true)).card ≤
          (Finset.range (n - k)).card := by
        apply Finset.card_le_card_of_injOn (fun i => i.val - k)
        · intro i hi
          simp at hi ⊢
          have := i.isLt
          omega
        · intro i hi j hj hij
          simp at hi hj hij
          exact Fin.ext (by omega)
      exact le_trans (by simpa using this) (show n - k ≤ k by omega)
    · unfold Fits flips
      have : (Finset.univ.filter (fun i : Fin n => decide (i.val < k) ≠ false)).card ≤
          (Finset.range k).card := by
        apply Finset.card_le_card_of_injOn (fun i => i.val)
        · intro i hi
          simp at hi ⊢
          exact hi
        · intro i _ j _ hij
          exact Fin.ext hij
      simpa using this

theorem counts_iff (n k : ℕ) : (∃ a b, a + b = n ∧ a ≤ k ∧ b ≤ k) ↔ n ≤ 2 * k := by
  constructor
  · rintro ⟨a, b, h, ha, hb⟩; omega
  · intro h; exact ⟨min n k, n - min n k, by omega, by omega, by omega⟩

theorem one_move : (3 ≤ 2 * 2) ∧ ¬ (5 ≤ 2 * 2) := by decide

def Wblind (y s : ℚ) : ℚ := y * ((1 - s) * (1 / 16) + s * (1 / 4))

def Wtarget (b : ℚ) : ℚ := 38 * (min b (1 / 4) + (1 / 4 - min b (1 / 4)) * (1 / 4))

theorem Wblind_eq (y s : ℚ) : Wblind y s = (1 + 3 * s) * y / 16 := by unfold Wblind; ring

theorem blind_safe_iff (s : ℚ) : Wblind 38 s ≤ 5 ↔ s ≤ 7 / 19 := by
  rw [Wblind_eq]; constructor <;> intro h <;> linarith

theorem blind_third : Wblind 38 (1 / 3) = 19 / 4 := by unfold Wblind; norm_num

theorem targeted_quarter : Wtarget (1 / 4) = 19 / 2 := by unfold Wtarget; norm_num

theorem blind_quarter : Wblind 38 (1 / 4) = 133 / 32 := by unfold Wblind; norm_num

theorem targeted_safe_iff (b : ℚ) : Wtarget b ≤ 5 ↔ b ≤ 7 / 76 := by
  unfold Wtarget
  rcases le_total b (1 / 4) with h | h
  · rw [min_eq_left h]; constructor <;> intro h' <;> linarith
  · rw [min_eq_right h]
    constructor
    · intro h'; norm_num at h'
    · intro h'; linarith

theorem fresh_two (w : Fin 7 → ℚ) (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1)
    (hob : 0 ≤ ∑ k : Fin 7, w k * ((k : ℚ) * (48 / 125 - 2 / 15 * ((k : ℚ) - 1)))) :
    ∑ k : Fin 7, w k * ((k : ℚ) * ((k : ℚ) - 1) / 30) ≤ 24 / 65 := by
  simp only [Fin.sum_univ_seven] at hs hob ⊢
  norm_num at hs hob ⊢
  have := hw 0; have := hw 1; have := hw 2; have := hw 3; have := hw 4; have := hw 5; have := hw 6
  linarith

theorem fresh_two_witness :
    let w : Fin 7 → ℚ := ![0, 0, 0, 2 / 13, 11 / 13, 0, 0]
    0 ≤ ∑ k : Fin 7, w k * ((k : ℚ) * (48 / 125 - 2 / 15 * ((k : ℚ) - 1))) ∧
    0 ≤ ∑ k : Fin 7, w k * ((6 - (k : ℚ)) * (2 / 15 * (k : ℚ) - 48 / 125)) ∧
    ∑ k : Fin 7, w k * ((k : ℚ) * ((k : ℚ) - 1) / 30) = 24 / 65 := by
  simp only [Fin.sum_univ_seven]
  norm_num

theorem reroute_two_zero (w : Fin 7 → ℚ) (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1)
    (hob : 0 ≤ ∑ k : Fin 7, w k * ((k : ℚ) * (48 / 125 - 2 / 15 * ((k : ℚ) - 1)))) :
    w 6 ≤ 47 / 206 := by
  simp only [Fin.sum_univ_seven] at hs hob
  norm_num at hs hob
  have := hw 0; have := hw 1; have := hw 2; have := hw 3; have := hw 4; have := hw 5; have := hw 6
  linarith

theorem lower_bounds :
    (2 * (48 / 125 - 2 / 15 : ℚ)) / (2 * (48 / 125 - 2 / 15) + (4 - 6 * (48 / 125))) = 47 / 206 ∧
    (48 / 125 : ℚ) / (48 / 125 + (6 - 6 * (48 / 125))) = 8 / 85 := by
  norm_num

def q1 : Fin 7 → ℚ := ![0, 0, 1 / 15, 3 / 15, 6 / 15, 10 / 15, 1]
def q2 : Fin 7 → ℚ := ![0, 0, 0, 0, 1 / 15, 5 / 15, 1]
def q3 : Fin 7 → ℚ := ![0, 0, 0, 0, 0, 0, 1]

theorem q_choose (k : Fin 7) :
    q1 k = (Nat.choose k 2 : ℚ) / Nat.choose 6 2 ∧ q2 k = (Nat.choose k 4 : ℚ) / Nat.choose 6 4 ∧
    q3 k = (Nat.choose k 6 : ℚ) / Nat.choose 6 6 := by
  fin_cases k <;> simp [q1, q2, q3, Nat.choose]

def wb : Fin 4 → ℚ := ![17 / 4, 1151 / 244, 1517 / 244, 31 / 4]

def Wk (k : Fin 7) : ℚ :=
  (1 - q1 k) * wb 0 + (q1 k - q2 k) * wb 1 + (q2 k - q3 k) * wb 2 + q3 k * wb 3

def Ak (k : Fin 7) : ℚ := (k : ℚ) * (48 / 125) - 2 * (q1 k + q2 k + q3 k)

theorem stop_ineq (k : Fin 7) : Wk k + 375 / 488 * Ak k ≤ 5 := by
  fin_cases k <;> simp [Wk, Ak, q1, q2, q3, wb] <;> norm_num

theorem stop_service (w : Fin 7 → ℚ) (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1)
    (hob : 0 ≤ ∑ k, w k * Ak k) : ∑ k, w k * Wk k ≤ 5 := by
  have h : ∀ k, w k * Wk k ≤ w k * 5 - 375 / 488 * (w k * Ak k) := by
    intro k
    have := stop_ineq k
    nlinarith [hw k]
  calc ∑ k, w k * Wk k ≤ ∑ k, (w k * 5 - 375 / 488 * (w k * Ak k)) := Finset.sum_le_sum (fun k _ => h k)
    _ = 5 * ∑ k, w k - 375 / 488 * ∑ k, w k * Ak k := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ 5 := by rw [hs]; nlinarith

theorem stop_witness :
    (15 / 128 : ℚ) * Ak 4 + 113 / 128 * Ak 5 = 0 ∧
    (15 / 128 : ℚ) * Wk 4 + 113 / 128 * Wk 5 = 5 ∧
    (15 / 128 : ℚ) * (1 - q1 4) + 113 / 128 * (1 - q1 5) = 35 / 96 ∧
    (15 / 128 : ℚ) * (q1 4 - q2 4) + 113 / 128 * (q1 5 - q2 5) = 1 / 3 ∧
    (15 / 128 : ℚ) * (q2 4 - q3 4) + 113 / 128 * (q2 5 - q3 5) = 29 / 96 := by
  simp [Ak, Wk, q1, q2, q3, wb]; norm_num

theorem branch_over : 5 < wb 2 ∧ 5 < wb 3 ∧ wb 0 ≤ 5 ∧ wb 1 ≤ 5 := by
  simp [wb]; norm_num

theorem all_shared_obedient : 0 < Ak 1 ∧ Ak 6 < 0 := by
  simp [Ak, q1, q2, q3]; norm_num

theorem all_shared (g : ℚ) (h : g / 4 ≤ 5) : 3 * g / 4 ≤ 15 ∧ 3 * g / 4 < 20 := by
  constructor <;> linarith

theorem two_equal_bound (hh ho oh oo : ℚ) (_h0 : 0 ≤ hh) (_h1 : 0 ≤ ho) (_h2 : 0 ≤ oh) (h3 : 0 ≤ oo)
    (hs : hh + ho + oh + oo = 1)
    (lead : 0 ≤ hh * (48 / 125 - 1 / 2) + ho * (48 / 125))
    (back : 0 ≤ hh * (48 / 125 - 1 / 2) + oh * (48 / 125)) : hh ≤ 48 / 77 := by
  linarith

theorem two_equal_witness :
    let hh : ℚ := 48 / 77; let ho : ℚ := 29 / 154; let oh : ℚ := 29 / 154
    hh + ho + oh = 1 ∧ hh * (48 / 125 - 1 / 2) + ho * (48 / 125) = 0 ∧
    oh * (48 / 125 - 1 / 2) ≤ 0 := by
  norm_num

theorem quarter_lead (sv d : ℚ) (hs : 3 / 10 ≤ sv) (hd : d ≤ 1) : d * (1 / 4) < sv := by
  nlinarith

theorem quarter_backup (sv d : ℚ) (hs : sv ≤ 48 / 125) (hd : 3 / 4 ≤ d) : sv < d * (3 / 4) := by
  nlinarith

theorem ordered_margin : (3 / 4 : ℚ) * (3 / 4) - 48 / 125 = 1785 / 10000 ∧
    (4027 / 61 : ℚ) - (515 / 8 + 3 / 4) = 435 / 488 := by
  norm_num

def quiet (a : ℚ) : ℚ := (1 - a) * (64 / 125) / ((1 - 64 / 125) * (1 - a) + 64 / 125)

theorem warning_iff (a : ℚ) (h1 : a ≤ 1) : quiet a ≤ 7 / 19 ↔ 341 / 789 ≤ a := by
  unfold quiet
  have hd : 0 < (1 - 64 / 125 : ℚ) * (1 - a) + 64 / 125 := by nlinarith
  rw [div_le_iff₀ hd]
  constructor <;> intro h <;> nlinarith

def surplus (σ θ x : ℚ) : ℚ := (σ - θ) * x - x ^ 2 / 2

theorem charged_gap (σ θ l q : ℚ) :
    surplus σ θ (σ - q * θ) - surplus σ θ (l * σ) = (((1 - l) * σ - θ) ^ 2 - (1 - q) ^ 2 * θ ^ 2) / 2 := by
  unfold surplus; ring

def mixedGain (β y : ℚ) : ℚ := y * (1 / 2 - 2 * (1 - β + β * y) ^ 2)

theorem mixedGain_eq (β y : ℚ) :
    mixedGain β y = y * (surplus 4 2 (4 - β * (1 - y) * 2) - surplus 4 2 (1 / 4 * 4)) := by
  unfold mixedGain surplus; ring

theorem mixed_none (β y : ℚ) (hb0 : 0 ≤ β) (hb : β ≤ 1 / 2) (hy0 : 0 ≤ y) : mixedGain β y ≤ 0 := by
  unfold mixedGain
  have h1 : 1 / 2 ≤ 1 - β + β * y := by nlinarith
  have h2 : 1 / 2 ≤ 2 * (1 - β + β * y) ^ 2 := by nlinarith
  nlinarith

theorem mixed_29 : 0 < mixedGain 1 (29 / 100) := by unfold mixedGain; norm_num

end Lex.CommonSource
