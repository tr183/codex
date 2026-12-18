import Mathlib
import Lex.PublicDebt

open Finset

namespace Lex.SupplyLimits

section Procurement

open Classical

variable {W : World} {C : Contract W}

theorem pBad_pos {o : W.Being} (ho : W.actor o) : 0 < Contract.pBad C o := by
  obtain ⟨s, hs⟩ := (C.bad_possible o ho).1
  unfold Contract.pBad
  exact lt_of_lt_of_le (C.prob_pos s)
    (Finset.single_le_sum (f := C.prob) (fun t _ => (C.prob_pos t).le)
      (Finset.mem_filter.2 ⟨C.mem_states s, hs⟩))

theorem pBad_lt_mass {o : W.Being} (ho : W.actor o) : Contract.pBad C o < Contract.mass C := by
  obtain ⟨s, hs⟩ := (C.bad_possible o ho).2
  have hsplit := Finset.sum_filter_add_sum_filter_not C.states (fun t => C.bad t o) C.prob
  have hle : C.prob s ≤ ∑ t ∈ C.states with ¬ C.bad t o, C.prob t :=
    Finset.single_le_sum (f := C.prob) (fun t _ => (C.prob_pos t).le)
      (Finset.mem_filter.2 ⟨C.mem_states s, hs⟩)
  have hp := C.prob_pos s
  unfold Contract.pBad Contract.mass
  linarith

theorem pBad_nonactor {o : W.Being} (ho : ¬ W.actor o) : Contract.pBad C o = 0 := by
  unfold Contract.pBad
  rw [Finset.filter_false_of_mem fun s _ h => ho (C.bad_actor s o h)]
  simp

theorem chance_mem {o : W.Being} (ho : W.actor o) :
    0 < Contract.pBad C o / Contract.mass C ∧ Contract.pBad C o / Contract.mass C < 1 := by
  have h1 := pBad_pos (C := C) ho
  have h2 := pBad_lt_mass (C := C) ho
  have hm : 0 < Contract.mass C := h1.trans h2
  exact ⟨div_pos h1 hm, (div_lt_one hm).2 h2⟩

theorem certain_bad_impossible [Nonempty C.State] (o : W.Being) : Contract.pBad C o ≠ Contract.mass C := by
  by_cases ho : W.actor o
  · exact (pBad_lt_mass ho).ne
  · rw [pBad_nonactor ho]
    obtain ⟨s⟩ := ‹Nonempty C.State›
    exact (Finset.sum_pos (fun t _ => C.prob_pos t) ⟨s, C.mem_states s⟩).ne

theorem discretion_superior {G : Finset W.Being} {lD lR : C.Law} {w0 Δ ρ : ℝ} {o : W.Being}
    (h : PublicDebt.Audit C G lD lR w0 Δ ρ (C.bad · o)) (ho : W.actor o) (hΔ : Δ ≤ ρ) (hρ : 0 < ρ)
    (hG : G.Nonempty) : C.Superior lD lR := by
  have hst : ∀ s, ∀ b ∈ G, C.welfare lR s b ≤ C.welfare lD s b := by
    intro s b hb
    rw [h.audited s b hb, h.none s b hb]
    split_ifs <;> linarith
  refine Contract.superior_of_group (G := G) (fun s b hb => (h.outside s b hb).symm) ?_ ?_
  · intro φ hφ b hb
    unfold Contract.expect
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hst s b hb)) (C.prob_pos s).le
  · obtain ⟨b, hb⟩ := hG
    obtain ⟨s0, hs0⟩ := (C.bad_possible o ho).2
    refine ⟨b, hb, ?_⟩
    unfold Contract.expect
    refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hst s b hb) (C.prob_pos s).le)
      ⟨s0, C.mem_states s0, ?_⟩
    have e1 : C.welfare lR s0 b = w0 - ρ := h.audited s0 b hb
    have e2 : C.welfare lD s0 b = w0 := by rw [h.none s0 b hb]; simp [hs0]
    simp only [id, e1, e2]
    exact mul_lt_mul_of_pos_left (by linarith) (C.prob_pos s0)

theorem rules_not_justified {G : Finset W.Being} {lD lR : C.Law} {w0 Δ ρ : ℝ} {o : W.Being}
    (h : PublicDebt.Audit C G lD lR w0 Δ ρ (C.bad · o)) (ho : W.actor o) (hΔ : Δ ≤ ρ) (hρ : 0 < ρ)
    (hG : G.Nonempty) (hlD : lD ∈ C.feasible) : ¬ C.Justified lR :=
  Contract.not_justified_of_superior hlD (discretion_superior h ho hΔ hρ hG)

end Procurement

theorem leniency_partial :
    -((1 / 2 : ℚ) * 10) < -4 ∧ -(10 : ℚ) < -9 ∧ (0 : ℚ) < 4 := by norm_num

theorem exemption_not_needed {p S : ℚ} (h : 0 < p * S) : ∃ rL, 0 < rL ∧ -(p * S) < -rL :=
  ⟨p * S / 2, by linarith, by linarith⟩

theorem refund_partial : (0 : ℚ) < 1 / 2 * 6 - 2 ∧ (6 : ℚ) < 10 := by norm_num

theorem refund_not_needed {q c B : ℚ} (hq : 0 < q) (hc : c < q * B) : ∃ R, R < B ∧ c < q * R := by
  refine ⟨(c / q + B) / 2, ?_, ?_⟩
  · have : c / q < B := by rw [div_lt_iff₀ hq]; linarith
    linarith
  · have e : q * ((c / q + B) / 2) = (c + q * B) / 2 := by field_simp
    rw [e]; linarith

theorem equality_tie {q c R : ℚ} (h : c = q * R) : q * R - c = 0 := by rw [h]; ring

theorem race_cost_lt_iff {rL rL' S : ℚ} : (rL + S) / 2 < (rL' + S) / 2 ↔ rL < rL' := by
  constructor <;> intro h <;> linarith

def ev (n : ℕ) (q : ℕ → ℚ) (g : ℕ → ℚ) : ℚ := ∑ i ∈ range (n + 1), q i * g i

structure IsLaw (n : ℕ) (m : ℚ) (q : ℕ → ℚ) : Prop where
  nonneg : ∀ i, 0 ≤ q i
  total : ∑ i ∈ range (n + 1), q i = 1
  mean : ∑ i ∈ range (n + 1), q i * (i : ℚ) = m

def full (U : ℚ) (J : ℕ → ℚ) (i : ℕ) : ℚ := min U (J i)

def bitRule (U : ℚ) (J : ℕ → ℚ) (a0 a1 : Bool) (i : ℕ) : ℚ :=
  if i = 0 then (if a0 then J 0 else U) else (if a1 then J i else U)

def cheapRule (U : ℚ) (J : ℕ → ℚ) (i : ℕ) : ℚ := if i = 0 then min U (J 0) else J i

theorem cheap_is_bit (U : ℚ) (J : ℕ → ℚ) : cheapRule U J = bitRule U J (decide (J 0 ≤ U)) true := by
  funext i
  unfold cheapRule bitRule
  by_cases hi : i = 0
  · subst hi
    by_cases h : J 0 ≤ U
    · simp [h]
    · simp [h, le_of_lt (not_le.1 h)]
  · simp [hi]

theorem full_le_bit (U : ℚ) (J : ℕ → ℚ) (a0 a1 : Bool) (i : ℕ) : full U J i ≤ bitRule U J a0 a1 i := by
  unfold full bitRule
  split_ifs with h0 <;> first | (subst h0; exact min_le_right _ _) | exact min_le_right _ _ | exact min_le_left _ _

theorem ev_mono {n : ℕ} {q g h : ℕ → ℚ} (hq : ∀ i, 0 ≤ q i) (hgh : ∀ i, g i ≤ h i) : ev n q g ≤ ev n q h :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hgh i) (hq i)

section Transport

variable (n : ℕ) (U : ℚ) (J : ℕ → ℚ) (q : ℕ → ℚ)

def moved (i : ℕ) : Prop := 0 < i ∧ U < J i

instance (i : ℕ) : Decidable (moved U J i) := by unfold moved; infer_instance

def shifted (j : ℕ) : ℚ :=
  (if moved U J j then 0 else q j)
    + (if j = 0 then ∑ i ∈ range (n + 1), (if moved U J i then q i * (1 - (i : ℚ) / n) else 0) else 0)
    + (if j = n then ∑ i ∈ range (n + 1), (if moved U J i then q i * ((i : ℚ) / n) else 0) else 0)

theorem ev_shifted (g : ℕ → ℚ) :
    ev n (shifted n U J q) g = ∑ i ∈ range (n + 1),
      (if moved U J i then q i * ((1 - (i : ℚ) / n) * g 0 + ((i : ℚ) / n) * g n) else q i * g i) := by
  unfold ev shifted
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' (range (n + 1)) 0, Finset.sum_ite_eq' (range (n + 1)) n]
  simp only [Finset.mem_range, Nat.lt_succ_self, Nat.succ_pos, ite_true]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

end Transport

theorem bit_attains {n : ℕ} (hn : 0 < n) {U m : ℚ} {J : ℕ → ℚ} (hJ : J n ≤ U) {q : ℕ → ℚ} (hq : IsLaw n m q) :
    ∃ q', IsLaw n m q' ∧ ev n q' (cheapRule U J) ≤ ev n q (full U J) := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hfrac : ∀ i ∈ range (n + 1), 0 ≤ (i : ℚ) / n ∧ (i : ℚ) / n ≤ 1 := by
    intro i hi
    have : (i : ℚ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact ⟨div_nonneg (by positivity) hnq.le, (div_le_one hnq).2 this⟩
  refine ⟨shifted n U J q, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    unfold shifted
    have h1 : 0 ≤ ∑ i ∈ range (n + 1), (if moved U J i then q i * (1 - (i : ℚ) / n) else 0) :=
      Finset.sum_nonneg fun i hi => by
        split_ifs
        · exact mul_nonneg (hq.nonneg i) (by linarith [(hfrac i hi).2])
        · exact le_rfl
    have h2 : 0 ≤ ∑ i ∈ range (n + 1), (if moved U J i then q i * ((i : ℚ) / n) else 0) :=
      Finset.sum_nonneg fun i hi => by
        split_ifs
        · exact mul_nonneg (hq.nonneg i) (hfrac i hi).1
        · exact le_rfl
    have h0 : 0 ≤ (if moved U J j then 0 else q j) := by split_ifs; exacts [le_rfl, hq.nonneg j]
    have h3 : 0 ≤ (if j = 0 then ∑ i ∈ range (n + 1), (if moved U J i then q i * (1 - (i : ℚ) / n) else 0)
      else 0) := by split_ifs; exacts [h1, le_rfl]
    have h4 : 0 ≤ (if j = n then ∑ i ∈ range (n + 1), (if moved U J i then q i * ((i : ℚ) / n) else 0)
      else 0) := by split_ifs; exacts [h2, le_rfl]
    linarith
  · have e := ev_shifted n U J q (fun _ => 1)
    unfold ev at e
    simp only [mul_one] at e
    rw [e]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hq.total
    split_ifs <;> ring
  · have e := ev_shifted n U J q (fun i => (i : ℚ))
    unfold ev at e
    rw [e]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hq.mean
    split_ifs
    · simp only [Nat.cast_zero, mul_zero, zero_add]
      field_simp
    · rfl
  · rw [ev_shifted]
    unfold ev
    refine Finset.sum_le_sum fun i hi => ?_
    have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.1 hn
    have c0 : cheapRule U J 0 ≤ U := by simp [cheapRule]
    have cn : cheapRule U J n ≤ U := by simp [cheapRule, hn0, hJ]
    split_ifs with hm
    · have hf : full U J i = U := min_eq_left hm.2.le
      rw [hf]
      refine mul_le_mul_of_nonneg_left ?_ (hq.nonneg i)
      obtain ⟨a, b⟩ := hfrac i hi
      nlinarith
    · refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (hq.nonneg i)
      unfold cheapRule full
      by_cases hi0 : i = 0
      · simp [hi0]
      · have : J i ≤ U := by
          by_contra hc
          exact hm ⟨Nat.pos_of_ne_zero hi0, not_le.1 hc⟩
        simp [hi0, min_eq_right this]

theorem bit_equals_count {n : ℕ} (hn : 0 < n) {U m : ℚ} {J : ℕ → ℚ} (hJ : J n ≤ U) (v : ℚ) :
    (∀ q, IsLaw n m q → v ≤ ev n q (full U J)) ↔
      (∀ a0 a1 q, IsLaw n m q → v ≤ ev n q (bitRule U J a0 a1)) := by
  constructor
  · intro h a0 a1 q hq
    exact (h q hq).trans (ev_mono hq.nonneg (full_le_bit U J a0 a1))
  · intro h q hq
    obtain ⟨q', hq', hle⟩ := bit_attains hn hJ hq
    have := h (decide (J 0 ≤ U)) true q' hq'
    rw [← cheap_is_bit] at this
    exact this.trans hle

theorem bit_equals_count_two {n₁ n₂ : ℕ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) {U m₁ m₂ w₁ w₂ : ℚ} {J : ℕ → ℚ}
    (hJ₁ : J n₁ ≤ U) (hJ₂ : J n₂ ≤ U) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (v : ℚ) :
    (∀ q₁ q₂, IsLaw n₁ m₁ q₁ → IsLaw n₂ m₂ q₂ → v ≤ w₁ * ev n₁ q₁ (full U J) + w₂ * ev n₂ q₂ (full U J)) ↔
      (∀ a0 a1 q₁ q₂, IsLaw n₁ m₁ q₁ → IsLaw n₂ m₂ q₂ →
        v ≤ w₁ * ev n₁ q₁ (bitRule U J a0 a1) + w₂ * ev n₂ q₂ (bitRule U J a0 a1)) := by
  constructor
  · intro h a0 a1 q₁ q₂ hq₁ hq₂
    refine (h q₁ q₂ hq₁ hq₂).trans ?_
    have e1 := ev_mono (n := n₁) hq₁.nonneg (full_le_bit U J a0 a1)
    have e2 := ev_mono (n := n₂) hq₂.nonneg (full_le_bit U J a0 a1)
    nlinarith [mul_le_mul_of_nonneg_left e1 hw₁, mul_le_mul_of_nonneg_left e2 hw₂]
  · intro h q₁ q₂ hq₁ hq₂
    obtain ⟨r₁, hr₁, hle₁⟩ := bit_attains h₁ hJ₁ hq₁
    obtain ⟨r₂, hr₂, hle₂⟩ := bit_attains h₂ hJ₂ hq₂
    have := h (decide (J 0 ≤ U)) true r₁ r₂ hr₁ hr₂
    rw [← cheap_is_bit] at this
    nlinarith [mul_le_mul_of_nonneg_left hle₁ hw₁, mul_le_mul_of_nonneg_left hle₂ hw₂]

def contU (S γ : ℚ) : ℚ := 4 / 15 + γ * S

def award (S : ℚ) (i : ℕ) : ℚ := min (6 / 5) (max 0 (47 / 20 - S - (i : ℚ) / 4))

theorem worked_award_le {S γ : ℚ} (hS : 0 ≤ S) (hγ : 0 ≤ γ) :
    award S 22 ≤ contU S γ ∧ award S 23 ≤ contU S γ := by
  have hU : 0 ≤ contU S γ := by unfold contU; nlinarith
  have a22 : award S 22 = 0 := by
    unfold award; rw [max_eq_left (by push_cast; linarith)]; norm_num
  have a23 : award S 23 = 0 := by
    unfold award; rw [max_eq_left (by push_cast; linarith)]; norm_num
  exact ⟨a22 ▸ hU, a23 ▸ hU⟩

theorem worked_bit_equals_count {S γ : ℚ} (hS : 0 ≤ S) (hγ : 0 ≤ γ) (v : ℚ) :
    (∀ q₁ q₂, IsLaw 22 (22 / 4) q₁ → IsLaw 23 (23 / 4) q₂ →
        v ≤ 1 / 3 * ev 22 q₁ (full (contU S γ) (award S)) + 2 / 3 * ev 23 q₂ (full (contU S γ) (award S))) ↔
      (∀ a0 a1 q₁ q₂, IsLaw 22 (22 / 4) q₁ → IsLaw 23 (23 / 4) q₂ →
        v ≤ 1 / 3 * ev 22 q₁ (bitRule (contU S γ) (award S) a0 a1)
          + 2 / 3 * ev 23 q₂ (bitRule (contU S γ) (award S) a0 a1)) :=
  bit_equals_count_two (by norm_num) (by norm_num) (worked_award_le hS hγ).1 (worked_award_le hS hγ).2
    (by norm_num) (by norm_num) v

def halfLaw (i : ℕ) : ℚ := if i = 1 ∨ i = 10 then 1 / 2 else 0

theorem halfLaw_isLaw : IsLaw 22 (11 / 2) halfLaw := by
  refine ⟨fun i => by unfold halfLaw; split_ifs <;> norm_num, ?_, ?_⟩ <;>
    simp [halfLaw, Finset.sum_range_succ] <;> norm_num

theorem fixed_law_count : ev 22 halfLaw (full (contU (37 / 40) 0) (award (37 / 40))) = 2 / 15 := by
  simp [ev, halfLaw, full, contU, award, Finset.sum_range_succ]
  norm_num

theorem fixed_law_bit (a0 a1 : Bool) :
    4 / 15 ≤ ev 22 halfLaw (bitRule (contU (37 / 40) 0) (award (37 / 40)) a0 a1) := by
  cases a0 <;> cases a1 <;> simp [ev, halfLaw, bitRule, contU, award, Finset.sum_range_succ] <;> norm_num

theorem allowance_unique {α : Type*} {k : ℕ} (A : α → Fin k → ℤ) (r : α → ℕ) (R : Fin k → ℤ)
    (hsep : ∀ x y, x ≠ y → r x + r y < hammingDist (A x) (A y)) {x y : α}
    (hx : hammingDist (A x) R ≤ r x) (hy : hammingDist (A y) R ≤ r y) : x = y := by
  by_contra hne
  have h1 := hsep x y hne
  have h2 := hammingDist_triangle (A x) R (A y)
  rw [hammingDist_comm R (A y)] at h2
  omega

theorem correct_price : (3929 / 60 + 3 * (1 / 25) + 15 * (1 / 50) : ℚ) = 19771 / 300 ∧
    (19771 / 300 : ℚ) - 263 / 4 = 23 / 150 ∧
    (19771 / 300 : ℚ) - (3929 / 60 + 3 * (1 / 25) + 13 * (1 / 50)) = 1 / 25 := by norm_num

end Lex.SupplyLimits
