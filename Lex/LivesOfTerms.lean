import Lex.CoreOD

namespace Lex.LivesOfTerms

open Finset Contract

def Lost (n m : ℕ) (bad : ℕ → Bool) (t : ℕ) : Prop := t % n + 1 = n ∨ (bad (t / n) = true ∧ m ≤ t % n)

instance (n m : ℕ) (bad : ℕ → Bool) : DecidablePred (Lost n m bad) := fun _ => by unfold Lost; infer_instance

def lost (n m : ℕ) (bad : ℕ → Bool) (s L : ℕ) : ℕ := ((range L).filter fun i => Lost n m bad (s + i)).card

variable {n m s L : ℕ} {bad : ℕ → Bool}

theorem lost_succ : lost n m bad s (L + 1) = lost n m bad s L + if Lost n m bad (s + L) then 1 else 0 := by
  unfold lost
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

theorem shorter : (s + L) / (m + 1) = s / (m + 1) + lost (m + 1) m bad s L := by
  induction L with
  | zero => simp [lost]
  | succ L ih =>
    rw [lost_succ, ← add_assoc, Nat.succ_div, ih, add_assoc]
    have h1 : (s + L) % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
    have : m + 1 ∣ s + L + 1 ↔ Lost (m + 1) m bad (s + L) := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
      unfold Lost
      constructor
      · intro h
        left
        by_contra hc
        have h2 : (s + L) % (m + 1) + 1 < m + 1 := by omega
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · omega
        · rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1), Nat.mod_eq_of_lt h2] at h; omega
      · intro h
        have h2 : (s + L) % (m + 1) = m := by omega
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · omega
        · rw [h2, Nat.mod_eq_of_lt (by omega : 1 < m + 1), Nat.mod_self]
    simp only [this]

theorem shorter_le : lost (m + 1) m bad s L ≤ (L + m) / (m + 1) := by
  have h := shorter (m := m) (bad := bad) (s := s) (L := L)
  have h1 := Nat.div_add_mod s (m + 1)
  have h2 : s % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
  have h3 : (s + L) / (m + 1) ≤ s / (m + 1) + (L + m) / (m + 1) := by
    rw [← Nat.mul_add_div (show 0 < m + 1 by omega)]
    exact Nat.div_le_div_right (by omega)
  omega

theorem longer (hm : 1 ≤ m) (hn : m < n) (hb : ∀ i < L, bad ((m + i) / n) = true) :
    lost n m bad m L = L / n * (n - m) + min (L % n) (n - m) := by
  have hn0 : 0 < n := by omega
  induction L with
  | zero => simp [lost]
  | succ L ih =>
    rw [lost_succ, ih fun i hi => hb i (by omega)]
    have h1 := Nat.mod_lt L hn0
    have h2 := Nat.div_add_mod L n
    have hmod : (m + L) % n = if L % n < n - m then m + L % n else m + L % n - n := by
      split_ifs with h
      · rw [Nat.add_mod, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.add_mod, Nat.mod_eq_of_lt hn, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hL : Lost n m bad (m + L) ↔ L % n < n - m := by
      unfold Lost
      rw [hb L (by omega), hmod]
      split_ifs with h
      · simp only [true_and]; omega
      · simp only [true_and]; omega
    simp only [hL]
    by_cases h3 : L % n + 1 = n
    · have e1 : (L + 1) / n = L / n + 1 := by
        rw [Nat.div_eq_iff_eq_mul_left hn0 ⟨L / n + 1, by rw [mul_add]; omega⟩, add_mul, mul_comm (L / n)]; omega
      have e2 : (L + 1) % n = 0 := by
        rw [← Nat.dvd_iff_mod_eq_zero]; exact ⟨L / n + 1, by rw [mul_add]; omega⟩
      rw [e1, e2, ite_eq_right (by omega), add_mul, min_eq_right (by omega)]
      simp
    · have e1 : (L + 1) / n = L / n := by
        rw [Nat.div_eq_iff hn0]; constructor <;> [skip; skip] <;> rw [mul_comm] <;> omega
      have e2 : (L + 1) % n = L % n + 1 := by
        have := Nat.div_add_mod (L + 1) n
        rw [e1] at this; omega
      rw [e1, e2]
      split_ifs with h
      · rw [min_eq_left (by omega), min_eq_left (by omega)]; ring
      · rw [min_eq_right (by omega), min_eq_right (by omega), add_zero]

theorem loses_more (hm : 1 ≤ m) (hn : m + 2 ≤ n) (hL : 2 ≤ L) (hne : ¬ (n = m + 2 ∧ L = m + 2))
    (hb : ∀ i < L, bad ((m + i) / n) = true) : (L + m) / (m + 1) < lost n m bad m L := by
  rw [longer hm (by omega) hb, Nat.div_lt_iff_lt_mul (Nat.succ_pos m)]
  have h1 := Nat.mod_lt L (show 0 < n by omega)
  have h2 := Nat.div_add_mod L n
  obtain ⟨d, rfl⟩ : ∃ d, n = m + (d + 2) := ⟨n - m - 2, by omega⟩
  rw [Nat.add_sub_cancel_left]
  generalize L / (m + (d + 2)) = q at *
  generalize L % (m + (d + 2)) = r at *
  subst h2
  rcases le_total r (d + 2) with h | h
  · rw [min_eq_left h]
    have key : 2 ≤ q * (d + 1) + r := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simpa using hL
      · by_contra hc
        have h3 : q * (d + 1) ≤ 1 := by omega
        have h4 : q = 1 := by nlinarith
        subst h4
        have h5 : d = 0 := by omega
        have h6 : r = 0 := by omega
        subst h5; subst h6
        exact hne ⟨rfl, by ring⟩
    nlinarith [Nat.mul_le_mul_left m key]
  · rw [min_eq_right h]
    nlinarith [Nat.zero_le (q * m * (d + 1)), Nat.zero_le (m * d)]

def types {N : ℕ} (t : Fin N → Bool) (j : ℕ) : Bool := if h : j < N then t ⟨j, h⟩ else false

noncomputable def chance (p : ℝ) {N : ℕ} (t : Fin N → Bool) : ℝ := ∏ j, if t j then p else 1 - p

noncomputable def value (p B c : ℝ) (m L n : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∑ s ∈ range n, 1 / (n : ℝ) * ∑ t : Fin (L + 1) → Bool, chance p t * φ (B - c * lost n m (types t) s L)

variable {p B c : ℝ} {φ : ℝ → ℝ}

theorem chance_one_holder {N : ℕ} (j₀ : Fin N) (f : Bool → ℝ) : ∑ t : Fin N → Bool, chance p t * f (t j₀) = p * f true + (1 - p) * f false := by
  have e : ∀ t : Fin N → Bool, chance p t * f (t j₀) = ∏ j, (if t j then p else 1 - p) * (if j = j₀ then f (t j) else 1) := fun t => by
    rw [prod_mul_distrib, Finset.prod_ite_eq' univ j₀ fun j => f (t j)]
    simp [chance]
  simp only [e]
  rw [← Fintype.prod_sum fun (j : Fin N) (b : Bool) => (if b then p else 1 - p) * (if j = j₀ then f b else 1)]
  rw [Finset.prod_eq_single j₀]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem chance_sum {N : ℕ} [NeZero N] : ∑ t : Fin N → Bool, chance p t = 1 := by
  have := chance_one_holder (p := p) (0 : Fin N) fun _ => 1
  simp only [mul_one] at this
  rw [this]; ring

theorem lost_shorter_exact (hs : s < m + 1) : lost (m + 1) m bad s (m + 2) = if s = m then 2 else 1 := by
  have h := shorter (m := m) (bad := bad) (s := s) (L := m + 2)
  rw [Nat.div_eq_of_lt hs, zero_add] at h
  rw [← h]
  split_ifs with h1
  · rw [h1, show m + (m + 2) = (m + 1) * 2 by ring, Nat.mul_div_cancel_left _ (Nat.succ_pos m)]
  · rw [show s + (m + 2) = (s + 1) + (m + 1) by ring, Nat.add_div_right _ (Nat.succ_pos m), Nat.div_eq_of_lt (by omega)]

theorem lost_longer_exact (hm : 1 ≤ m) (hs : s < m + 2) :
    lost (m + 2) m bad s (m + 2) = 1 + if bad (if s = m + 1 then 1 else 0) then 1 else 0 := by
  have lo : ∀ t, t < m + 2 → (t % (m + 2) = t ∧ t / (m + 2) = 0) := fun t ht => ⟨Nat.mod_eq_of_lt ht, Nat.div_eq_of_lt ht⟩
  have hi : ∀ t, m + 2 ≤ t → t < 2 * (m + 2) → (t % (m + 2) = t - (m + 2) ∧ t / (m + 2) = 1) := fun t h1 h2 =>
    ⟨by rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)], Nat.div_eq_of_lt_le (by omega) (by omega)⟩
  have mem : ∀ i, i ∈ ((range (m + 2)).filter fun i => Lost (m + 2) m bad (s + i)) ↔
      i < m + 2 ∧ ((s + i) % (m + 2) + 1 = m + 2 ∨ (bad ((s + i) / (m + 2)) = true ∧ m ≤ (s + i) % (m + 2))) := fun i => by
    rw [mem_filter, mem_range]; rfl
  unfold lost
  by_cases h : s = m + 1
  · subst h
    rw [ite_eq_left rfl]
    have e : ((range (m + 2)).filter fun i => Lost (m + 2) m bad (m + 1 + i)) = if bad 1 then {0, m + 1} else {0} := by
      ext i
      rw [mem]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [(lo (m + 1 + 0) (by omega)).1]; split_ifs <;> simp
      · by_cases hi1 : i < m + 2
        · rw [(hi (m + 1 + i) (by omega) (by omega)).1, (hi (m + 1 + i) (by omega) (by omega)).2]
          split_ifs with hb <;> simp [hb] <;> omega
        · split_ifs <;> simp <;> omega
    rw [e]; split_ifs <;> simp
  · rw [ite_eq_right h]
    have e : ((range (m + 2)).filter fun i => Lost (m + 2) m bad (s + i)) = if bad 0 then {m - s, m + 1 - s} else {m + 1 - s} := by
      ext i
      rw [mem]
      by_cases hi1 : s + i < m + 2
      · rw [(lo _ hi1).1, (lo _ hi1).2]
        split_ifs with hb <;> simp [hb] <;> omega
      · by_cases hi2 : i < m + 2
        · rw [(hi (s + i) (by omega) (by omega)).1, (hi (s + i) (by omega) (by omega)).2]
          split_ifs with hb <;> simp <;> omega
        · split_ifs <;> simp <;> omega
    rw [e]; split_ifs
    · rw [card_pair (by omega)]
    · simp

theorem exactly (hm : 1 ≤ m) :
    value p B c m (m + 2) (m + 1) φ = 1 / (m + 1 : ℝ) * φ (B - c * 2) + (1 - 1 / (m + 1 : ℝ)) * φ (B - c * 1) ∧
      value p B c m (m + 2) (m + 2) φ = p * φ (B - c * 2) + (1 - p) * φ (B - c * 1) := by
  constructor
  · unfold value
    have e : ∀ s ∈ range (m + 1), 1 / ((m + 1 : ℕ) : ℝ) * ∑ t : Fin (m + 2 + 1) → Bool, chance p t * φ (B - c * lost (m + 1) m (types t) s (m + 2))
        = 1 / (m + 1 : ℝ) * (φ (B - c * 1) + if s = m then φ (B - c * 2) - φ (B - c * 1) else 0) := fun s hs => by
      simp only [lost_shorter_exact (mem_range.1 hs)]
      rw [← sum_mul, chance_sum]
      split_ifs <;> push_cast <;> ring
    rw [sum_congr rfl e, ← mul_sum, sum_add_distrib, sum_ite_eq' (range (m + 1)) m, ite_eq_left (mem_range.2 (Nat.lt_succ_self m)), sum_const, card_range, nsmul_eq_mul]
    have : (m + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · unfold value
    have e : ∀ s ∈ range (m + 2), 1 / ((m + 2 : ℕ) : ℝ) * ∑ t : Fin (m + 2 + 1) → Bool, chance p t * φ (B - c * lost (m + 2) m (types t) s (m + 2))
        = 1 / ((m + 2 : ℕ) : ℝ) * (p * φ (B - c * 2) + (1 - p) * φ (B - c * 1)) := fun s hs => by
      congr 1
      simp only [lost_longer_exact hm (mem_range.1 hs)]
      have hj : (if s = m + 1 then 1 else 0) < m + 2 + 1 := by split_ifs <;> omega
      have := chance_one_holder (p := p) (⟨if s = m + 1 then 1 else 0, hj⟩ : Fin (m + 2 + 1)) fun b => φ (B - c * ((1 + if b then 1 else 0 : ℕ) : ℝ))
      simp only [types, dite_eq_left hj]
      rw [this]
      norm_num
    rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]

theorem exactly_better_iff (hm : 1 ≤ m) (hc : 0 < c) :
    (∀ φ, Chooser φ → value p B c m (m + 2) (m + 1) φ ≤ value p B c m (m + 2) (m + 2) φ) ↔ p ≤ 1 / (m + 1 : ℝ) := by
  constructor
  · intro h
    have := h id chooser_id
    rw [(exactly hm).1, (exactly hm).2] at this
    simp only [id] at this
    nlinarith
  · intro h φ hφ
    rw [(exactly hm).1, (exactly hm).2]
    have := hφ.1 (show B - c * 2 ≤ B - c * 1 by linarith)
    nlinarith

theorem exactly_superior (hm : 1 ≤ m) (hc : 0 < c) (hp : p < 1 / (m + 1 : ℝ)) :
    (∀ φ, Chooser φ → value p B c m (m + 2) (m + 1) φ ≤ value p B c m (m + 2) (m + 2) φ) ∧
      ∃ φ, Chooser φ ∧ value p B c m (m + 2) (m + 1) φ < value p B c m (m + 2) (m + 2) φ := by
  refine ⟨(exactly_better_iff hm hc).2 hp.le, id, chooser_id, ?_⟩
  rw [(exactly hm).1, (exactly hm).2]
  simp only [id]
  nlinarith

theorem longer_not_weakly (hm : 1 ≤ m) (hn : m + 2 ≤ n) (hL : 2 ≤ L) (hne : ¬ (n = m + 2 ∧ L = m + 2)) (hc : 0 < c) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ φ, Chooser φ ∧ value p B c m L n φ < value p B c m L (m + 1) φ := by
  set W := (L + m) / (m + 1)
  have hq : ∀ {N : ℕ} (t : Fin N → Bool), 0 ≤ chance p t := fun t => prod_nonneg fun j _ => by split_ifs <;> linarith
  have base : ∀ K : ℝ, ∑ t : Fin (L + 1) → Bool, chance p t * K = K := fun K => by rw [← sum_mul, chance_sum, one_mul]
  refine ⟨_, chooser_min (B - c * W), ?_⟩
  have e1 : value p B c m L (m + 1) (fun x => min x (B - c * W)) = B - c * W := by
    unfold value
    have e : ∀ s ∈ range (m + 1), 1 / ((m + 1 : ℕ) : ℝ) * ∑ t : Fin (L + 1) → Bool, chance p t * min (B - c * lost (m + 1) m (types t) s L) (B - c * W)
        = 1 / ((m + 1 : ℕ) : ℝ) * (B - c * W) := fun s _ => by
      congr 1
      refine Eq.trans (sum_congr rfl fun t _ => ?_) (base (B - c * W))
      rw [min_eq_right]
      have : (lost (m + 1) m (types t) s L : ℝ) ≤ W := by exact_mod_cast shorter_le
      nlinarith
    rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  rw [e1]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e2 : B - c * W = ∑ s ∈ range n, 1 / (n : ℝ) * ∑ t : Fin (L + 1) → Bool, chance p t * (B - c * W) := by
    simp only [base]
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hn0.ne', one_mul]
  unfold value
  conv_rhs => rw [e2]
  have le : ∀ s, ∀ t : Fin (L + 1) → Bool, chance p t * min (B - c * lost n m (types t) s L) (B - c * W) ≤ chance p t * (B - c * W) := fun s t =>
    mul_le_mul_of_nonneg_left (min_le_right _ _) (hq t)
  refine sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => le s t) (by positivity))
    ⟨m, mem_range.2 (by omega), mul_lt_mul_of_pos_left (sum_lt_sum (fun t _ => le m t) ⟨fun _ => true, mem_univ _, ?_⟩) (by positivity)⟩
  have hb : ∀ i < L, types (fun _ : Fin (L + 1) => true) ((m + i) / n) = true := fun i hi => by
    have : (m + i) / n < L + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      nlinarith
    simp [types, this]
  have h1 := loses_more hm hn hL hne hb
  have h2 : (W : ℝ) < lost n m (types fun _ : Fin (L + 1) => true) m L := by exact_mod_cast h1
  have h3 : 0 < chance p (fun _ : Fin (L + 1) => true) := prod_pos fun _ _ => by simpa using hp
  refine mul_lt_mul_of_pos_left ((min_le_left _ _).trans_lt ?_) h3
  nlinarith

end Lex.LivesOfTerms
