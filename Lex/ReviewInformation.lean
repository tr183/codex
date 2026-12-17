import Lex.ReviewChain

namespace Lex.ReviewInformation

def pr (v : Bool) : ℚ := if v then 3 / 4 else 1 / 4

def wrong3 (v1 v2 v3 : Bool) : Bool := (!v1 && !v2) || (!v1 && !v3) || (!v2 && !v3)

def divided (v1 v2 v3 : Bool) : Bool := !((v1 == v2) && (v2 == v3))

def endErr (x : ℚ) (w : Bool) : ℚ := (1 - x) * (if w then 1 else 0) + x * (1 / 8)

def cellErr (t a b : ℚ) (v1 v2 v3 : Bool) : ℚ :=
  pr v1 * pr v2 * pr v3 *
    (if v1 == v2 then
      (1 - t) * (if v1 then 0 else 1) +
        t * endErr (if divided v1 v2 v3 then a else b) (wrong3 v1 v2 v3)
    else endErr a (wrong3 v1 v2 v3))

def cellInit (t : ℚ) (v1 v2 v3 : Bool) : ℚ :=
  pr v1 * pr v2 * pr v3 *
    (if v1 == v2 then (1 - t) * (if v1 then 0 else 1) + t * (if wrong3 v1 v2 v3 then 1 else 0)
    else (if wrong3 v1 v2 v3 then 1 else 0))

def cellSeats (t : ℚ) (v1 v2 v3 : Bool) : ℚ :=
  pr v1 * pr v2 * pr v3 * (if v1 == v2 then 2 + t else 3)

def cellChecks (t a b : ℚ) (v1 v2 v3 : Bool) : ℚ :=
  pr v1 * pr v2 * pr v3 *
    (if v1 == v2 then t * (if divided v1 v2 v3 then a else b) else a)

def sum8 (f : Bool → Bool → Bool → ℚ) : ℚ :=
  ∑ v1 : Bool, ∑ v2 : Bool, ∑ v3 : Bool, f v1 v2 v3

def finalErr (t a b : ℚ) : ℚ := sum8 (cellErr t a b)
def initErr (t : ℚ) : ℚ := sum8 (cellInit t)
def seats (t : ℚ) : ℚ := sum8 (cellSeats t)
def checks (t a b : ℚ) : ℚ := sum8 (cellChecks t a b)

def total (t a b : ℚ) : ℚ := finalErr t a b + seats t / 100 + checks t a b / 25

theorem initErr_eq (t : ℚ) : initErr t = 5 / 32 := by
  simp [initErr, sum8, cellInit, pr, wrong3]; ring

theorem finalErr_eq (t a b : ℚ) : finalErr t a b = 5 / 32 - ((6 + 3 * t) * a - 5 * t * b) / 128 := by
  simp [finalErr, sum8, cellErr, endErr, pr, wrong3, divided]; ring

theorem seats_eq (t : ℚ) : seats t = 19 / 8 + 5 * t / 8 := by
  simp [seats, sum8, cellSeats, pr]; ring

theorem checks_eq (t a b : ℚ) : checks t a b = ((6 + 3 * t) * a + 7 * t * b) / 16 := by
  simp [checks, sum8, cellChecks, pr, divided]; ring

theorem total_eq (t a b : ℚ) :
    total t a b = 5 / 32 - ((6 + 3 * t) * a - 5 * t * b) / 128 + (19 / 8 + 5 * t / 8) / 100 +
      ((6 + 3 * t) * a + 7 * t * b) / 16 / 25 := by
  rw [total, finalErr_eq, seats_eq, checks_eq]

theorem sequential_err : finalErr 0 1 0 = 7 / 64 := by rw [finalErr_eq]; norm_num
theorem complete_err : finalErr 1 1 0 = 11 / 128 := by rw [finalErr_eq]; norm_num
theorem sequential_total : total 0 1 0 = 237 / 1600 := by rw [total_eq]; norm_num
theorem complete_total : total 1 1 0 = 443 / 3200 := by rw [total_eq]; norm_num
theorem gain_err : finalErr 0 1 0 - finalErr 1 1 0 = 3 / 128 := by
  rw [sequential_err, complete_err]; norm_num
theorem gain_total : total 0 1 0 - total 1 1 0 = 31 / 3200 := by
  rw [sequential_total, complete_total]; norm_num

theorem gain_at_price (c : ℚ) :
    (finalErr 0 1 0 + seats 0 / 100 + c * checks 0 1 0) - (finalErr 1 1 0 + seats 1 / 100 + c * checks 1 1 0) =
      3 / 16 * (1 / 8 - c) - 1 / 160 := by
  rw [finalErr_eq, finalErr_eq, seats_eq, seats_eq, checks_eq, checks_eq]; ring

theorem gain_at_price_zero : (3 / 16 : ℚ) * (1 / 8 - 11 / 120) - 1 / 160 = 0 := by norm_num

theorem complete_beats_sequential (a b : ℚ) (ha1 : a ≤ 1) :
    finalErr 1 1 0 < finalErr 0 a b ∧ total 1 1 0 < total 0 a b := by
  rw [finalErr_eq, finalErr_eq, total_eq, total_eq]
  constructor <;> nlinarith

theorem complete_unique_best (t a b : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (hne : (t, a, b) ≠ (1, 1, 0)) :
    finalErr 1 1 0 < finalErr t a b ∧ total 1 1 0 < total t a b := by
  rw [finalErr_eq, finalErr_eq, total_eq, total_eq]
  have key : 0 < (1 - t) + (1 - a) + b := by
    by_contra h
    have h := not_lt.mp h
    have : t = 1 ∧ a = 1 ∧ b = 0 := ⟨by linarith, by linarith, by linarith⟩
    exact hne (by rw [this.1, this.2.1, this.2.2])
  constructor
  · by_cases hta : t = 1 ∧ a = 1
    · obtain ⟨rfl, rfl⟩ := hta
      have hb : 0 < b := by
        rcases lt_or_eq_of_le hb0 with h | h
        · exact h
        · exact absurd (by rw [← h]) hne
      nlinarith
    · have hlt : (6 + 3 * t) * a < 9 := by
        rcases lt_or_eq_of_le ha1 with ha | ha
        · rcases le_or_gt 0 a with ha0 | ha0
          · nlinarith [mul_le_mul_of_nonneg_right ht1 ha0]
          · nlinarith
        · have ht : t < 1 := lt_of_le_of_ne ht1 fun h => hta ⟨h, ha⟩
          subst ha; linarith
      nlinarith [mul_nonneg ht0 hb0]
  · nlinarith [mul_nonneg ht0 hb0, mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ha1), mul_nonneg ht0 (sub_nonneg.2 ha1),
      mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hb1), mul_nonneg (sub_nonneg.2 ht1) hb0]

theorem third_vote_no_entering_change (t : ℚ) : initErr t - initErr 0 = 0 := by
  rw [initErr_eq, initErr_eq]; ring

theorem same_entry_same_end (L : List (ℚ × ℚ)) (e : ℚ) : ReviewChain.chain L e - ReviewChain.chain L e = 0 := by
  rw [ReviewChain.chain_sub]; ring

theorem arm_seq : ReviewChain.stage (21 / 40) (1 / 24) (initErr 0) = finalErr 0 1 0 := by
  rw [initErr_eq, sequential_err]; norm_num [ReviewChain.stage]

theorem arm_complete : ReviewChain.stage (63 / 80) (1 / 16) (initErr 1) = finalErr 1 1 0 := by
  rw [initErr_eq, complete_err]; norm_num [ReviewChain.stage]

def Feasible (a b : ℚ) : Prop := 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ (b < 1 → a < 1) ∧ (0 < b → 0 < a)

theorem best_infeasible : ¬ Feasible 1 0 := by
  rintro ⟨-, -, -, -, h, -⟩; exact absurd (h (by norm_num)) (by norm_num)

theorem improve (a b : ℚ) (h : Feasible a b) :
    Feasible (1 - min 1 (1 - a + 5 * b / 9) / 2) 0 ∧
      finalErr 1 (1 - min 1 (1 - a + 5 * b / 9) / 2) 0 < finalErr 1 a b ∧
      total 1 (1 - min 1 (1 - a + 5 * b / 9) / 2) 0 < total 1 a b := by
  obtain ⟨ha0, ha1, hb0, hb1, h1, h2⟩ := h
  have hpos : 0 < 1 - a + 5 * b / 9 := by
    rcases lt_or_eq_of_le hb0 with hb | hb
    · linarith
    · subst hb; have := h1 (by norm_num); linarith
  set d := min 1 (1 - a + 5 * b / 9) / 2 with hd
  have hd0 : 0 < d := by rw [hd]; exact div_pos (lt_min one_pos hpos) two_pos
  have hd1 : d ≤ 1 / 2 := by rw [hd]; have := min_le_left (1 : ℚ) (1 - a + 5 * b / 9); linarith
  have hd2 : d < 1 - a + 5 * b / 9 := by
    rw [hd]; have := min_le_right (1 : ℚ) (1 - a + 5 * b / 9); linarith
  refine ⟨⟨by linarith, by linarith, le_refl _, by norm_num, fun _ => by linarith, fun h => absurd h (lt_irrefl _)⟩,
    ?_, ?_⟩
  · rw [finalErr_eq, finalErr_eq]; nlinarith
  · rw [total_eq, total_eq]; nlinarith

theorem no_best (a b : ℚ) (h : Feasible a b) :
    ∃ a' b', Feasible a' b' ∧ finalErr 1 a' b' < finalErr 1 a b ∧ total 1 a' b' < total 1 a b :=
  ⟨_, _, improve a b h⟩

def fin2 (eA eB α : ℚ) : ℚ := eA * α / 2 + eB * (1 / 2 - α) / 2

theorem P_final (α : ℚ) : fin2 (1 / 4) (1 / 4) α = 1 / 16 := by unfold fin2; ring
theorem Q_final (α : ℚ) : fin2 (3 / 8) 0 α = 3 * α / 16 := by unfold fin2; ring
theorem Q_starts_lower : (3 / 8 + 0) / 2 < ((1 : ℚ) / 4 + 1 / 4) / 2 := by norm_num
theorem Q_worse : fin2 (1 / 4) (1 / 4) (3 / 8) < fin2 (3 / 8) 0 (3 / 8) := by unfold fin2; norm_num
theorem pooled_prediction : (1 / 16 : ℚ) / (1 / 4) * (3 / 16) = 3 / 64 := by norm_num

theorem no_reversal {n : ℕ} (w c m eP eQ : Fin n → ℚ) (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, 0 ≤ m i)
    (hle : ∀ i, eQ i ≤ eP i) :
    ∑ i, w i * (c i + m i * eQ i) ≤ ∑ i, w i * (c i + m i * eP i) := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (by nlinarith [hm i, hle i]) (hw i)

theorem transfer_bound {n : ℕ} (a b z : Fin n → ℚ) (lam : ℚ) (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) :
    ∑ i, b i * z i ≤ lam * ∑ i, a i * z i + ∑ i, max 0 (b i - lam * a i) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h1 : (b i - lam * a i) * z i ≤ max 0 (b i - lam * a i) := by
    rcases le_total 0 (b i - lam * a i) with h | h
    · rw [max_eq_right h]; nlinarith [hz0 i, hz1 i]
    · rw [max_eq_left h]; nlinarith [hz0 i]
  nlinarith

def lossA (x y z : ℚ) : ℚ := 4 * x + 5 * y + 5 * z
def lossT (x y z : ℚ) : ℚ := 7 * x + 25 / 4 * y + 49 / 8 * z

def BeatsS (p q : ℚ × ℚ × ℚ) : Prop :=
  lossA p.1 p.2.1 p.2.2 ≤ lossA q.1 q.2.1 q.2.2 ∧ lossT p.1 p.2.1 p.2.2 ≤ lossT q.1 q.2.1 q.2.2 ∧
    (lossA p.1 p.2.1 p.2.2 < lossA q.1 q.2.1 q.2.2 ∨ lossT p.1 p.2.1 p.2.2 < lossT q.1 q.2.1 q.2.2)

def Lot (p : ℚ × ℚ × ℚ) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 = 1

theorem suffY_two (x y : ℚ) (h : Lot (x, y, 0)) : ¬ BeatsS (x, y, 0) (0, 1, 0) := by
  obtain ⟨hx, hy, -, hs⟩ := h
  rintro ⟨h1, h2, h3⟩
  simp only [lossA, lossT] at h1 h2 h3
  rcases h3 with h3 | h3 <;> nlinarith

theorem suffX_three (p : ℚ × ℚ × ℚ) (h : Lot p) : ¬ BeatsS p (1, 0, 0) := by
  obtain ⟨hx, hy, hz, hs⟩ := h
  rintro ⟨h1, h2, h3⟩
  simp only [lossA, lossT] at h1 h2 h3
  rcases h3 with h3 | h3 <;> nlinarith

theorem Y_fails_three : BeatsS (0, 0, 1) (0, 1, 0) := by
  simp only [BeatsS, lossA, lossT]; norm_num

theorem floor_only_Y (x y z : ℚ) (h : Lot (x, y, z)) (hx : x = 0) (hz : z = 0) : y = 1 := by
  obtain ⟨-, -, -, hs⟩ := h
  simp only at hs
  linarith

def MeetsFloor1 (t : ℚ) (p : ℚ × ℚ × ℚ) : Prop := (0 < p.1 → t ≤ 2) ∧ (0 < p.2.1 → t ≤ 4) ∧ (0 < p.2.2 → t ≤ 2)

theorem floor_only_Y_iff {t : ℚ} (ht2 : 2 < t) (ht4 : t ≤ 4) (p : ℚ × ℚ × ℚ) (h : Lot p) :
    MeetsFloor1 t p ↔ p = (0, 1, 0) := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨hx, hy, hz, hs⟩ := h
  simp only at hx hy hz hs
  constructor
  · rintro ⟨h1, -, h3⟩
    have hx0 : x = 0 := by
      rcases lt_or_eq_of_le hx with h | h
      · exact absurd (h1 h) (not_le.2 ht2)
      · exact h.symm
    have hz0 : z = 0 := by
      rcases lt_or_eq_of_le hz with h | h
      · exact absurd (h3 h) (not_le.2 ht2)
      · exact h.symm
    subst hx0; subst hz0
    have : y = 1 := by linarith
    rw [this]
  · rintro ⟨⟩
    refine ⟨fun h => absurd h (lt_irrefl 0), fun _ => ht4, fun h => absurd h (lt_irrefl 0)⟩

def seqDecision (v1 v2 v3 : Bool) : Bool := if v1 = v2 then v1 else v3

def seqSeats (v1 v2 : Bool) : ℕ := if v1 = v2 then 2 else 3

def maj (v1 v2 v3 : Bool) : Bool := (v1 && v2) || (v1 && v3) || (v2 && v3)

theorem seqDecision_eq_maj (v1 v2 v3 : Bool) : seqDecision v1 v2 v3 = maj v1 v2 v3 := by
  cases v1 <;> cases v2 <;> cases v3 <;> rfl

theorem pair_votes_known (v1 v2 v3 : Bool) (h : seqSeats v1 v2 = 2) :
    v1 = seqDecision v1 v2 v3 ∧ v2 = seqDecision v1 v2 v3 := by
  cases v1 <;> cases v2 <;> cases v3 <;> simp_all [seqSeats, seqDecision]

theorem third_vote_known (v1 v2 v3 : Bool) (h : seqSeats v1 v2 = 3) : v3 = seqDecision v1 v2 v3 := by
  cases v1 <;> cases v2 <;> cases v3 <;> simp_all [seqSeats, seqDecision]

theorem joint_calls (z : ℚ) :
    (0 ≤ z ∧ 0 ≤ 3 / 8 - z ∧ 0 ≤ 1 / 4 + z ↔ 0 ≤ z ∧ z ≤ 3 / 8) ∧ z + (3 / 8 - z) + (3 / 8 - z) + (1 / 4 + z) = 1 ∧
      2 * z + (3 / 8 - z) + (3 / 8 - z) = 3 / 4 := by
  refine ⟨⟨fun h => ⟨h.1, by linarith [h.2.1]⟩, fun h => ⟨h.1, by linarith [h.2], by linarith [h.1]⟩⟩, by ring, by ring⟩

theorem independent_in_range : (0 : ℚ) ≤ 3 / 8 * (3 / 8) ∧ 3 / 8 * (3 / 8) ≤ (3 / 8 : ℚ) ∧ (3 / 8 : ℚ) * (3 / 8) = 9 / 64 := by
  norm_num

end Lex.ReviewInformation
