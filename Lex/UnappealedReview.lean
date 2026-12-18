import Mathlib

namespace Lex.UnappealedReview

open Finset

def total (s e u : ℚ) : ℚ := s * e + (1 - s) * u

theorem total_mem {s e u : ℚ} (hs1 : s ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    s * e ≤ total s e u ∧ total s e u ≤ s * e + (1 - s) := by
  unfold total
  have h : 0 ≤ 1 - s := by linarith
  constructor
  · have := mul_nonneg h hu0; linarith
  · have := mul_le_mul_of_nonneg_left hu1 h; linarith

theorem total_lower_attained (s e : ℚ) : total s e 0 = s * e := by unfold total; ring

theorem total_upper_attained (s e : ℚ) : total s e 1 = s * e + (1 - s) := by unfold total; ring

theorem not_identified {s e : ℚ} (hs : s < 1) : total s e 0 ≠ total s e 1 := by
  unfold total; intro h; linarith

theorem example_interval : total (1/2) (1/5) 0 = 1/10 ∧ total (1/2) (1/5) 1 = 3/5 := by
  unfold total; norm_num

section Lottery

variable {α : Type*} [Fintype α] [DecidableEq α]

def missed (m : ℕ) (S : Finset α) : Finset (Finset α) :=
  (univ.powersetCard m).filter (fun T => Disjoint S T)

theorem missed_eq (m : ℕ) (S : Finset α) : missed m S = Sᶜ.powersetCard m := by
  ext T
  simp only [missed, mem_filter, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨hc, hd⟩
    exact ⟨fun x hx => mem_compl.2 (fun hxS => disjoint_left.1 hd hxS hx), hc⟩
  · rintro ⟨hsub, hc⟩
    exact ⟨hc, disjoint_left.2 (fun x hxS hxT => (mem_compl.1 (hsub hxT)) hxS)⟩

theorem card_missed (m : ℕ) (S : Finset α) :
    (missed m S).card = (Fintype.card α - S.card).choose m := by
  rw [missed_eq, card_powersetCard, card_compl]

theorem lottery_misses (m n : ℕ) (hm : m ≤ Fintype.card α) (D : Finset (Finset α)) (w : Finset α → ℚ)
    (hw : ∀ S ∈ D, 0 ≤ w S) (hsum : ∑ S ∈ D, w S = 1) (hcard : ∀ S ∈ D, S.card ≤ n) :
    ∃ T ∈ (univ : Finset α).powersetCard m,
      ((Fintype.card α - n).choose m : ℚ) / (Fintype.card α).choose m ≤
        ∑ S ∈ D.filter (fun S => Disjoint S T), w S := by
  have hPcard : ((univ : Finset α).powersetCard m).card = (Fintype.card α).choose m := by
    rw [card_powersetCard, card_univ]
  have hposN : 0 < (Fintype.card α).choose m := Nat.choose_pos hm
  have hpos : (0 : ℚ) < (Fintype.card α).choose m := by exact_mod_cast hposN
  have hne : ((univ : Finset α).powersetCard m).Nonempty := by
    rw [← card_pos, hPcard]; exact hposN
  have key : ∑ T ∈ (univ : Finset α).powersetCard m, ∑ S ∈ D.filter (fun S => Disjoint S T), w S
      = ∑ S ∈ D, ((missed m S).card : ℚ) * w S := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun S _ => ?_)
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    rfl
  have lower : ((Fintype.card α - n).choose m : ℚ) ≤ ∑ S ∈ D, ((missed m S).card : ℚ) * w S := by
    calc ((Fintype.card α - n).choose m : ℚ)
        = ∑ S ∈ D, ((Fintype.card α - n).choose m : ℚ) * w S := by rw [← mul_sum, hsum, mul_one]
      _ ≤ ∑ S ∈ D, ((missed m S).card : ℚ) * w S := by
          refine sum_le_sum (fun S hS => mul_le_mul_of_nonneg_right ?_ (hw S hS))
          rw [card_missed]
          have := hcard S hS
          exact_mod_cast Nat.choose_le_choose m (by omega)
  obtain ⟨T, hT, hle⟩ := exists_le_of_sum_le hne
    (f := fun _ => ((Fintype.card α - n).choose m : ℚ) / (Fintype.card α).choose m)
    (g := fun T => ∑ S ∈ D.filter (fun S => Disjoint S T), w S) (by
      simp only [sum_const, nsmul_eq_mul, hPcard]
      rw [key, mul_div_assoc', mul_div_cancel_left₀ _ hpos.ne']
      exact lower)
  exact ⟨T, hT, hle⟩

theorem list_misses (m : ℕ) (S : Finset α) (h : S.card + m ≤ Fintype.card α) :
    ∃ T : Finset α, T.card = m ∧ Disjoint S T := by
  have hne : (missed m S).Nonempty := by
    rw [← card_pos, card_missed]; exact Nat.choose_pos (by omega)
  obtain ⟨T, hT⟩ := hne
  simp only [missed, mem_filter, mem_powersetCard, subset_univ, true_and] at hT
  exact ⟨T, hT.1, hT.2⟩

theorem list_finds (m : ℕ) (S T : Finset α) (h : Fintype.card α < S.card + m) (hT : T.card = m) :
    ¬ Disjoint S T := by
  intro hd
  have := card_union_of_disjoint hd
  have := card_le_univ (S ∪ T)
  omega

end Lottery

theorem choose_29_5 : Nat.choose 29 5 = 118755 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
theorem choose_28_5 : Nat.choose 28 5 = 98280 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
theorem choose_50_5 : Nat.choose 50 5 = 2118760 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; rfl

theorem fifty_twentyone (D : Finset (Finset (Fin 50))) (w : Finset (Fin 50) → ℚ)
    (hw : ∀ S ∈ D, 0 ≤ w S) (hsum : ∑ S ∈ D, w S = 1) (hcard : ∀ S ∈ D, S.card ≤ 21) :
    ∃ T : Finset (Fin 50), T.card = 5 ∧ 1/20 < ∑ S ∈ D.filter (fun S => Disjoint S T), w S := by
  obtain ⟨T, hT, hle⟩ := lottery_misses 5 21 (by simp) D w hw hsum hcard
  refine ⟨T, (mem_powersetCard.1 hT).2, lt_of_lt_of_le ?_ hle⟩
  simp only [Fintype.card_fin]
  rw [show (50 - 21 : ℕ) = 29 from rfl, choose_29_5, choose_50_5]
  norm_num

theorem fifty_twentytwo : ((Nat.choose 28 5 : ℚ) / Nat.choose 50 5) ≤ 1/20 := by
  rw [choose_28_5, choose_50_5]; norm_num

theorem uniform_miss_eq (T : Finset (Fin 50)) (hT : T.card = 5) :
    (missed 22 T).card = Nat.choose 45 22 := by
  rw [card_missed, hT, Fintype.card_fin]

theorem uniform_miss_identity :
    Nat.choose 45 22 * Nat.choose 50 5 = Nat.choose 28 5 * Nat.choose 50 22 := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]; rfl

theorem list_fortyfive_misses (S : Finset (Fin 50)) (h : S.card ≤ 45) :
    ∃ T : Finset (Fin 50), T.card = 5 ∧ Disjoint S T :=
  list_misses 5 S (by simp only [Fintype.card_fin]; omega)

theorem list_fortysix_finds (S T : Finset (Fin 50)) (h : 46 ≤ S.card) (hT : T.card = 5) :
    ¬ Disjoint S T :=
  list_finds 5 S T (by simp only [Fintype.card_fin]; omega) hT

section Timing

variable {ι : Type*} (s : Finset ι) (w P : ι → ℚ) (r t : ℚ)

def autoShare : ℚ := ∑ i ∈ s, w i * P i

def discovery : ℚ := autoShare s w P + r * ∑ i ∈ s, (if P i < t then w i * (1 - P i) else 0)

theorem discovery_le (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hP : ∀ i ∈ s, P i ≤ 1) (hr : 0 ≤ r) :
    discovery s w P r t ≤ autoShare s w P + r * (1 - autoShare s w P) := by
  unfold discovery
  have h1 : ∑ i ∈ s, (if P i < t then w i * (1 - P i) else 0) ≤ ∑ i ∈ s, w i * (1 - P i) := by
    refine sum_le_sum (fun i hi => ?_)
    have : 0 ≤ w i * (1 - P i) := mul_nonneg (hw i hi) (by linarith [hP i hi])
    split_ifs <;> linarith
  have h2 : ∑ i ∈ s, w i * (1 - P i) = 1 - autoShare s w P := by
    unfold autoShare
    simp only [mul_sub, mul_one, sum_sub_distrib, hsum]
  rw [h2] at h1
  have := mul_le_mul_of_nonneg_left h1 hr
  linarith

theorem discovery_eq_of_revealed (hsum : ∑ i ∈ s, w i = 1) (ht : 0 < t)
    (hP : ∀ i ∈ s, P i = 0 ∨ P i = 1) :
    discovery s w P r t = autoShare s w P + r * (1 - autoShare s w P) := by
  unfold discovery
  have h2 : ∑ i ∈ s, w i * (1 - P i) = 1 - autoShare s w P := by
    unfold autoShare
    simp only [mul_sub, mul_one, sum_sub_distrib, hsum]
  have h3 : ∑ i ∈ s, (if P i < t then w i * (1 - P i) else 0) = ∑ i ∈ s, w i * (1 - P i) := by
    refine sum_congr rfl (fun i hi => ?_)
    rcases hP i hi with h | h
    · simp [h, ht]
    · rw [h]; split_ifs <;> ring
  rw [h3, h2]

end Timing

def errorOf (d : ℚ) : ℚ := if 5/8 < d then 1/8 else 1/2

def lateLeft (K : ℕ) : ℚ :=
  let q : ℚ := K / 100
  let d : ℚ := if q < 1/2 then (1 + q) / 2 else q
  errorOf d * (1 - d)

def middleLeft (q : ℚ) : ℚ := errorOf ((1 + q) / 2) * (1 - (1 + q) / 2)

def earlyLeft (q : ℚ) : ℚ := (1 - q) * errorOf (1/2) * (1 - 1/2)

theorem three_dates : earlyLeft (3/5) = 1/10 ∧ middleLeft (3/5) = 1/40 ∧ lateLeft 60 = 1/5 ∧
    lateLeft 60 = 8 * middleLeft (3/5) := by
  unfold earlyLeft middleLeft lateLeft errorOf; norm_num

theorem more_reviews_worse : lateLeft 40 = 3/80 ∧ lateLeft 60 = 1/5 := by
  unfold lateLeft errorOf; norm_num

theorem late_feasible_iff (K : ℕ) (hK : K ≤ 100) :
    lateLeft K ≤ 1/16 ↔ (26 ≤ K ∧ K ≤ 49) ∨ 63 ≤ K := by
  interval_cases K <;> norm_num [lateLeft, errorOf]

def groupLeft (q : ℚ) : ℚ := errorOf (q + (1 - q) / 2) * (1 - (q + (1 - q) / 2))

theorem grouping_example :
    groupLeft (1/5) = 1/5 ∧ (3/4) * groupLeft (4/15) + (1/4) * groupLeft 0 = 31/320 ∧
    (3/4 : ℚ) * (4/15) = 1/5 := by
  unfold groupLeft errorOf; norm_num

theorem established_share_underdeters {b d : ℚ} (hb : 0 < b) (hd : d < 1) :
    ∃ V H : ℚ, 0 < H ∧ V < H ∧ 0 < b * V - b * (d * H) := by
  refine ⟨(1 + d) / 2, 1, one_pos, by linarith, ?_⟩
  have : 0 < (1 + d) / 2 - d * 1 := by linarith
  have h2 : b * ((1 + d) / 2) - b * (d * 1) = b * ((1 + d) / 2 - d * 1) := by ring
  rw [h2]; exact mul_pos hb this

theorem established_share_example (b : ℚ) (hb : 0 < b) :
    (9/10 : ℚ) < 1 ∧ 0 < b * (9/10) - b * ((4/5) * 1) := by
  constructor
  · norm_num
  · have : b * (9/10) - b * ((4/5) * 1) = b / 10 := by ring
    rw [this]; positivity

theorem sampled_charge_efficient_iff {b q V H : ℚ} (hb : 0 < b) (hq : 0 < q) :
    0 < b * V - q * (b / q) * H ↔ 0 < V - H := by
  have e : q * (b / q) = b := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ b hq.ne'
  rw [e, show b * V - b * H = b * (V - H) by ring]
  constructor
  · intro h; exact pos_of_mul_pos_right h hb.le
  · intro h; exact mul_pos hb h

theorem finding_score_impossible {d₁ d₂ τ : ℚ} (hd : d₁ ≠ d₂) (hτ : τ ≠ 0) :
    ¬ ∃ sf : ℚ, sf * d₁ = τ ∧ sf * d₂ = τ := by
  rintro ⟨sf, h1, h2⟩
  have : sf * (d₁ - d₂) = 0 := by rw [mul_sub]; linarith
  rcases mul_eq_zero.1 this with h | h
  · rw [h, zero_mul] at h1; exact hτ h1.symm
  · exact hd (by linarith)

theorem sampled_score_example :
    (3/5 : ℚ) * (5/6) + (2/5) * 0 = 1/2 ∧ (3/5 : ℚ) * (5/6) = 1/2 ∧
    ¬ ∃ sS sU : ℚ, 1/2 ≤ sS ∧ 1/2 ≤ sU ∧ (3/5) * sS + (2/5) * sU = 1/2 ∧ (3/5) * sS = 1/2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro ⟨sS, sU, h1, h2, h3, h4⟩
  linarith

def dKM (K M r : ℚ) : ℚ := K / 100 + (1 - K / 100) * r + M / 400

def lamKM (K M r : ℚ) : ℚ := K / 100 + (dKM K M r - K / 100) / 8

theorem remedy_iff (K M : ℚ) : 3/4 ≤ dKM K M (1/2) ↔ 100 ≤ 2 * K + M := by
  unfold dKM; constructor <;> intro h <;> linarith

theorem grant_iff (K M : ℚ) : lamKM K M (1/2) ≤ 1/2 ↔ 30 * K + M ≤ 1400 := by
  unfold lamKM dKM; constructor <;> intro h <;> linarith

theorem choose_56_5 : Nat.choose 56 5 = 3819816 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
theorem choose_55_5 : Nat.choose 55 5 = 3478761 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
theorem choose_100_5 : Nat.choose 100 5 = 75287520 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; rfl

theorem hundred_fortyfour (D : Finset (Finset (Fin 100))) (w : Finset (Fin 100) → ℚ)
    (hw : ∀ S ∈ D, 0 ≤ w S) (hsum : ∑ S ∈ D, w S = 1) (hcard : ∀ S ∈ D, S.card ≤ 44) :
    ∃ T : Finset (Fin 100), T.card = 5 ∧ 1/20 < ∑ S ∈ D.filter (fun S => Disjoint S T), w S := by
  obtain ⟨T, hT, hle⟩ := lottery_misses 5 44 (by simp) D w hw hsum hcard
  refine ⟨T, (mem_powersetCard.1 hT).2, lt_of_lt_of_le ?_ hle⟩
  simp only [Fintype.card_fin]
  rw [show (100 - 44 : ℕ) = 56 from rfl, choose_56_5, choose_100_5]
  norm_num

theorem hundred_fortyfive : ((Nat.choose 55 5 : ℚ) / Nat.choose 100 5) ≤ 1/20 := by
  rw [choose_55_5, choose_100_5]; norm_num

theorem least_cost_ordinary (K M : ℕ) (hr : 100 ≤ 2 * K + M) (hg : 30 * K + M ≤ 1400) :
    208 ≤ 4 * K + 3 * M := by omega

theorem least_cost_ordinary_attained : 45 ≤ 46 ∧ 100 ≤ 2 * 46 + 8 ∧ 30 * 46 + 8 ≤ 1400 ∧ 4 * 46 + 3 * 8 = 208 := by
  norm_num

theorem least_cost_without_grant (K M : ℕ) (hr : 100 ≤ 2 * K + M) (hn : K + M ≤ 100) :
    200 ≤ 4 * K + 3 * M := by omega

theorem no_common_pair (K M : ℚ) (hK : 45 ≤ K) :
    ¬ (3/4 ≤ dKM K M (1/2) ∧ lamKM K M (7/10) ≤ 1/2) := by
  unfold lamKM dKM
  rintro ⟨h1, h2⟩
  linarith

theorem pair_45_10_iff (r : ℚ) (hr : 1/2 ≤ r) :
    (3/4 ≤ dKM 45 10 r ∧ lamKM 45 10 r ≤ 1/2) ↔ r ≤ 15/22 := by
  unfold lamKM dKM; constructor
  · rintro ⟨_, h⟩; linarith
  · intro h; constructor <;> linarith

theorem pair_45_6_iff (r : ℚ) (hr : r ≤ 7/10) :
    (3/4 ≤ dKM 45 6 r ∧ lamKM 45 6 r ≤ 1/2) ↔ 57/110 ≤ r := by
  unfold lamKM dKM; constructor
  · rintro ⟨h, _⟩; linarith
  · intro h; constructor <;> linarith

theorem overlap_width : (15/22 : ℚ) - 57/110 = 2 * (9/110) := by norm_num

end Lex.UnappealedReview
