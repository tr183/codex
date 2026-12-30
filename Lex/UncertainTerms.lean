import Lex.TermsEmergencies
import Mathlib.Algebra.Ring.GeomSum

namespace Lex.UncertainTerms

open Finset Contract TermsEmergencies

def served (σ : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, σ ^ i

variable {σ : ℝ}

theorem served_mul (σ : ℝ) (n : ℕ) : (1 - σ) * served σ n = 1 - σ ^ n := mul_neg_geom_sum σ n

theorem served_nonneg (h0 : 0 < σ) (n : ℕ) : 0 ≤ served σ n := sum_nonneg fun i _ => (pow_pos h0 i).le

theorem served_pos (h0 : 0 < σ) {n : ℕ} (hn : 1 ≤ n) : 0 < served σ n := sum_pos (fun i _ => pow_pos h0 i) (nonempty_range_iff.2 (by omega))

theorem served_strict (h0 : 0 < σ) {n k : ℕ} (h : n < k) : served σ n < served σ k :=
  sum_lt_sum_of_subset (range_subset_range.2 h.le) (mem_range.2 h) (by simp) (pow_pos h0 n) fun i _ _ => (pow_pos h0 i).le

theorem served_add (h1 : σ < 1) (a b : ℕ) : served σ (a + b) = served σ a + σ ^ a * served σ b := by
  have h : 1 - σ ≠ 0 := by linarith
  refine mul_left_cancel₀ h ?_
  rw [mul_add, served_mul, served_mul, mul_left_comm, served_mul, pow_add]; ring

noncomputable def lossG (σ : ℝ) (m : ℕ) (T : ℝ) : ℝ := σ ^ m * (1 - (1 - σ) * T) / (served σ (m + 1) + σ ^ (m + 1) * T)

noncomputable def lossB (σ : ℝ) (m : ℕ) (T : ℝ) : ℝ := σ ^ m * (1 + σ * T) / (served σ (m + 1) + σ ^ (m + 1) * T)

variable {m : ℕ} {T T' : ℝ}

theorem den_pos (h0 : 0 < σ) (hT : 0 ≤ T) : 0 < served σ (m + 1) + σ ^ (m + 1) * T :=
  add_pos_of_pos_of_nonneg (served_pos h0 (by omega)) (mul_nonneg (pow_pos h0 _).le hT)

theorem lossG_limit (h1 : σ < 1) (d : ℕ) : lossG σ m (served σ d) = σ ^ (m + d) / served σ (m + 1 + d) := by
  unfold lossG; rw [served_mul, served_add h1 (m + 1) d, sub_sub_cancel, ← pow_add]

theorem lossB_limit (h1 : σ < 1) (d : ℕ) : lossB σ m (served σ d) = σ ^ m * served σ (d + 1) / served σ (m + 1 + d) := by
  unfold lossB
  rw [served_add h1 (m + 1) d, add_comm d 1, served_add h1 1 d]
  simp [served]

theorem lossG_none (h1 : σ < 1) : lossG σ m (1 / (1 - σ)) = 0 := by
  have h : 1 - σ ≠ 0 := by linarith
  unfold lossG; rw [mul_one_div_cancel h]; simp

theorem lossB_none (h1 : σ < 1) : lossB σ m (1 / (1 - σ)) = σ ^ m := by
  have h : 1 - σ ≠ 0 := by linarith
  have hS := served_mul σ (m + 1)
  have e : served σ (m + 1) + σ ^ (m + 1) * (1 / (1 - σ)) = 1 / (1 - σ) := by field_simp; linarith
  have e2 : 1 + σ * (1 / (1 - σ)) = 1 / (1 - σ) := by field_simp; ring
  unfold lossB; rw [e, e2, mul_div_assoc, div_self (one_div_ne_zero h), mul_one]

theorem lossB_strict (h0 : 0 < σ) (h1 : σ < 1) (hm : 1 ≤ m) (hT : 0 ≤ T) (h : T < T') : lossB σ m T < lossB σ m T' := by
  unfold lossB
  rw [div_lt_div_iff₀ (den_pos h0 hT) (den_pos h0 (hT.trans h.le))]
  have h2 : σ ^ m < served σ (m + 1) := by
    have := served_add h1 m 1
    rw [this]; simp [served]
    exact sum_pos (fun i _ => pow_pos h0 i) (nonempty_range_iff.2 (by omega))
  have h3 := pow_pos h0 m
  have e : σ ^ m * (1 + σ * T') * (served σ (m + 1) + σ ^ (m + 1) * T) - σ ^ m * (1 + σ * T) * (served σ (m + 1) + σ ^ (m + 1) * T') = σ ^ m * (σ * (served σ (m + 1) - σ ^ m)) * (T' - T) := by
    rw [pow_succ]; ring
  have : 0 < σ ^ m * (σ * (served σ (m + 1) - σ ^ m)) * (T' - T) := mul_pos (mul_pos h3 (mul_pos h0 (sub_pos.2 h2))) (sub_pos.2 h)
  linarith

theorem lossG_le (h0 : 0 < σ) (hT : 0 ≤ T) : lossG σ m T ≤ lossB σ m T := by
  unfold lossG lossB
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (pow_pos h0 m).le) (den_pos h0 hT).le
  nlinarith

theorem mean_sub (h0 : 0 < σ) (hT : 0 ≤ T) (hT' : 0 ≤ T') (b g : ℝ) :
    (b * lossB σ m T' + g * lossG σ m T') - (b * lossB σ m T + g * lossG σ m T) =
      σ ^ m * (T' - T) * (b * served σ (m + 1) - (b + g)) / ((served σ (m + 1) + σ ^ (m + 1) * T') * (served σ (m + 1) + σ ^ (m + 1) * T)) := by
  have h1 := (den_pos (m := m) h0 hT).ne'
  have h2 := (den_pos (m := m) h0 hT').ne'
  have hS := served_mul σ (m + 1)
  unfold lossB lossG
  obtain ⟨D, hD⟩ : ∃ D, D = served σ (m + 1) + σ ^ (m + 1) * T := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = served σ (m + 1) + σ ^ (m + 1) * T' := ⟨_, rfl⟩
  rw [← hD] at h1 ⊢
  rw [← hD'] at h2 ⊢
  field_simp
  rw [hD, hD']
  linear_combination (-(T' - T) * (b + g)) * hS

variable {W : World} {C : Contract W}

structure Tenure (C : Contract W) extends TwoState C (Option ℕ) where
  m : ℕ
  one_le_m : 1 ≤ m
  σ : ℝ
  σ_pos : 0 < σ
  σ_lt : σ < 1
  good_limit : ∀ n, vG (some n) = -(σ ^ (n - 1) / served σ n)
  bad_limit : ∀ n, vB (some n) = -(if n ≤ m + 1 then σ ^ (n - 1) / served σ n else σ ^ m * served σ (n - m) / served σ n)
  good_none : vG none = 0
  bad_none : vB none = -σ ^ m

namespace Tenure

variable (M : Tenure C)

noncomputable def ext (m : ℕ) (σ : ℝ) : Option ℕ → ℝ
  | none => 1 / (1 - σ)
  | some n => served σ (n - (m + 1))

theorem ext_nonneg (i : Option ℕ) : 0 ≤ ext M.m M.σ i := by
  cases i
  · exact one_div_nonneg.2 (by linarith [M.σ_lt])
  · exact served_nonneg M.σ_pos _

def Long (i : Option ℕ) : Prop := ∀ n, i = some n → M.m + 1 ≤ n

theorem ext_pos {i : Option ℕ} (hi : M.Long i) (hne : i ≠ some (M.m + 1)) : 0 < ext M.m M.σ i := by
  cases i with
  | none => exact one_div_pos.2 (by linarith [M.σ_lt])
  | some n =>
    have h1 := hi n rfl
    have h2 : n ≠ M.m + 1 := fun h => hne (by rw [h])
    exact served_pos M.σ_pos (by omega)

theorem ext_base : ext M.m M.σ (some (M.m + 1)) = 0 := by simp [ext, served]

theorem vG_eq {i : Option ℕ} (hi : M.Long i) : M.vG i = -lossG M.σ M.m (ext M.m M.σ i) := by
  cases i with
  | none => rw [M.good_none]; simp only [ext]; rw [lossG_none M.σ_lt, neg_zero]
  | some n =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (hi n rfl)
    rw [M.good_limit]; simp only [ext]
    rw [Nat.add_sub_cancel_left, lossG_limit M.σ_lt, show M.m + 1 + d - 1 = M.m + d by omega]

theorem vB_eq {i : Option ℕ} (hi : M.Long i) : M.vB i = -lossB M.σ M.m (ext M.m M.σ i) := by
  cases i with
  | none => rw [M.bad_none]; simp only [ext]; rw [lossB_none M.σ_lt]
  | some n =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (hi n rfl)
    rw [M.bad_limit]; simp only [ext]
    rw [Nat.add_sub_cancel_left, lossB_limit M.σ_lt]
    split_ifs with h
    · obtain rfl : d = 0 := by omega
      simp [served]
    · rw [show M.m + 1 + d - M.m = d + 1 by omega]

theorem long_base : M.Long (some (M.m + 1)) := fun n h => by rw [Option.some_inj.1 h]

theorem ext_inj {i j : Option ℕ} (hi : M.Long i) (hj : M.Long j) (h : ext M.m M.σ i = ext M.m M.σ j) : i = j := by
  have lt : ∀ d, served M.σ d < 1 / (1 - M.σ) := fun d => by
    have h1 := served_mul M.σ d
    have h2 : 0 < 1 - M.σ := by linarith [M.σ_lt]
    rw [lt_div_iff₀ h2]; linarith [pow_pos M.σ_pos d]
  cases i with
  | none => cases j with
    | none => rfl
    | some k => exact absurd h (lt _).ne'
  | some n => cases j with
    | none => exact absurd h (lt _).ne
    | some k =>
      have h1 := hi n rfl
      have h2 := hj k rfl
      simp only [ext] at h
      rcases lt_trichotomy (n - (M.m + 1)) (k - (M.m + 1)) with h3 | h3 | h3
      · exact absurd h (served_strict M.σ_pos h3).ne
      · rw [show n = k by omega]
      · exact absurd h (served_strict M.σ_pos h3).ne'

theorem mean_le_iff {i j : Option ℕ} (hi : M.Long i) (hj : M.Long j) (h : ext M.m M.σ i < ext M.m M.σ j) :
    M.pB * M.vB j + M.pG * M.vG j ≤ M.pB * M.vB i + M.pG * M.vG i ↔ M.pB + M.pG ≤ M.pB * served M.σ (M.m + 1) := by
  rw [M.vG_eq hi, M.vG_eq hj, M.vB_eq hi, M.vB_eq hj]
  have e := mean_sub (m := M.m) M.σ_pos (M.ext_nonneg i) (M.ext_nonneg j) M.pB M.pG
  have hd : 0 < (served M.σ (M.m + 1) + M.σ ^ (M.m + 1) * ext M.m M.σ j) * (served M.σ (M.m + 1) + M.σ ^ (M.m + 1) * ext M.m M.σ i) :=
    mul_pos (den_pos M.σ_pos (M.ext_nonneg j)) (den_pos M.σ_pos (M.ext_nonneg i))
  have hc : 0 < M.σ ^ M.m * (ext M.m M.σ j - ext M.m M.σ i) := mul_pos (pow_pos M.σ_pos _) (sub_pos.2 h)
  constructor
  · intro h1
    have h2 : 0 ≤ M.σ ^ M.m * (ext M.m M.σ j - ext M.m M.σ i) * (M.pB * served M.σ (M.m + 1) - (M.pB + M.pG)) / ((served M.σ (M.m + 1) + M.σ ^ (M.m + 1) * ext M.m M.σ j) * (served M.σ (M.m + 1) + M.σ ^ (M.m + 1) * ext M.m M.σ i)) := by
      rw [← e]; linarith
    have h3 := (div_nonneg_iff.1 h2).resolve_right (fun h => absurd h.2 (not_le.2 hd))
    linarith [(mul_nonneg_iff_of_pos_left hc).1 h3.1]
  · intro h1
    have h2 : 0 ≤ M.σ ^ M.m * (ext M.m M.σ j - ext M.m M.σ i) * (M.pB * served M.σ (M.m + 1) - (M.pB + M.pG)) / ((served M.σ (M.m + 1) + M.σ ^ (M.m + 1) * ext M.m M.σ j) * (served M.σ (M.m + 1) + M.σ ^ (M.m + 1) * ext M.m M.σ i)) :=
      div_nonneg (mul_nonneg hc.le (by linarith)) hd.le
    rw [← e] at h2; linarith

theorem longer_not_superior {i j : Option ℕ} (hi : M.Long i) (hj : M.Long j) (h : ext M.m M.σ i < ext M.m M.σ j) : ¬ C.Superior (M.law j) (M.law i) := by
  refine M.not_superior_low ?_ ?_
  · rw [M.vB_eq hi, M.vB_eq hj]; exact neg_lt_neg (lossB_strict M.σ_pos M.σ_lt M.one_le_m (M.ext_nonneg i) h)
  · rw [M.vB_eq hi, M.vG_eq hi]; exact neg_le_neg (lossG_le M.σ_pos (M.ext_nonneg i))

theorem shorter_superior_iff {i j : Option ℕ} (hi : M.Long i) (hj : M.Long j) (h : ext M.m M.σ i < ext M.m M.σ j) :
    C.Superior (M.law i) (M.law j) ↔ M.pB + M.pG ≤ M.pB * served M.σ (M.m + 1) := by
  rw [← M.mean_le_iff hi hj h]
  constructor
  · intro hs
    by_contra hc
    exact M.not_superior_mean (not_le.1 hc) hs
  · intro hm
    refine M.superior ?_ ?_ hm
    · rw [M.vB_eq hi, M.vB_eq hj]; exact neg_lt_neg (lossB_strict M.σ_pos M.σ_lt M.one_le_m (M.ext_nonneg i) h)
    · rw [M.vB_eq hi, M.vG_eq hi]; exact neg_le_neg (lossG_le M.σ_pos (M.ext_nonneg i))

theorem limit_superior_iff {i : Option ℕ} (hi : M.Long i) (hne : i ≠ some (M.m + 1)) :
    C.Superior (M.law (some (M.m + 1))) (M.law i) ↔ 1 / served M.σ (M.m + 1) ≤ M.pB / (M.pB + M.pG) := by
  rw [M.shorter_superior_iff M.long_base hi (by rw [M.ext_base]; exact M.ext_pos hi hne),
    div_le_div_iff₀ (served_pos M.σ_pos (by omega)) (add_pos M.pB_pos M.pG_pos), one_mul]

theorem short_rejected {n : ℕ} (hn : 1 ≤ n) (hnm : n < M.m + 1) : C.Superior (M.law (some (M.m + 1))) (M.law (some n)) := by
  have hlt : M.σ ^ M.m / served M.σ (M.m + 1) < M.σ ^ (n - 1) / served M.σ n := by
    have h1 : M.σ ^ M.m ≤ M.σ ^ (n - 1) := pow_le_pow_of_le_one M.σ_pos.le M.σ_lt.le (by omega)
    exact (div_le_div_of_nonneg_right h1 (served_pos M.σ_pos (by omega)).le).trans_lt (div_lt_div_of_pos_left (pow_pos M.σ_pos _) (served_pos M.σ_pos hn) (served_strict M.σ_pos hnm))
  have g1 : M.vG (some (M.m + 1)) = -(M.σ ^ M.m / served M.σ (M.m + 1)) := by rw [M.good_limit, Nat.add_sub_cancel]
  have b1 : M.vB (some (M.m + 1)) = -(M.σ ^ M.m / served M.σ (M.m + 1)) := by rw [M.bad_limit, ite_eq_left le_rfl, Nat.add_sub_cancel]
  have g2 := M.good_limit n
  have b2 : M.vB (some n) = -(M.σ ^ (n - 1) / served M.σ n) := by rw [M.bad_limit, ite_eq_left hnm.le]
  refine M.superior (by rw [b1, b2]; exact neg_lt_neg hlt) (by rw [b1, g1]) ?_
  rw [b1, b2, g1, g2]
  nlinarith [M.pB_pos, M.pG_pos]

theorem justified_iff (hfeas : C.feasible = M.law '' {i | ∀ n, i = some n → 1 ≤ n}) {i : Option ℕ} (hi : ∀ n, i = some n → 1 ≤ n) :
    C.Justified (M.law i) ↔ M.Long i ∧ (1 / served M.σ (M.m + 1) ≤ M.pB / (M.pB + M.pG) → i = some (M.m + 1)) := by
  have base : M.law (some (M.m + 1)) ∈ C.feasible := by rw [hfeas]; exact ⟨_, fun n h => by rw [← Option.some_inj.1 h]; omega, rfl⟩
  constructor
  · intro h
    have hl : M.Long i := fun n hn => by
      by_contra hc
      subst hn
      exact h.2 _ base (M.short_rejected (hi n rfl) (not_le.1 hc))
    refine ⟨hl, fun hp => ?_⟩
    by_contra hne
    exact h.2 _ base ((M.limit_superior_iff hl hne).2 hp)
  · rintro ⟨hl, hp⟩
    refine ⟨by rw [hfeas]; exact ⟨i, hi, rfl⟩, fun l' hl' hs => ?_⟩
    rw [hfeas] at hl'
    obtain ⟨j, hj, rfl⟩ := hl'
    by_cases hjl : M.Long j
    · rcases lt_trichotomy (ext M.m M.σ j) (ext M.m M.σ i) with h | h | h
      · have h1 := (M.shorter_superior_iff hjl hl h).1 hs
        have h2 := hp (by rw [div_le_div_iff₀ (served_pos M.σ_pos (by omega)) (add_pos M.pB_pos M.pG_pos), one_mul]; exact h1)
        rw [h2, M.ext_base] at h
        exact absurd h (not_lt.2 (M.ext_nonneg j))
      · rw [M.ext_inj hjl hl h] at hs; exact superior_irrefl _ hs
      · exact M.longer_not_superior hl hjl h hs
    ·
      obtain ⟨n, rfl, hn⟩ : ∃ n, j = some n ∧ n < M.m + 1 := by
        by_contra hc
        push Not at hc
        exact hjl hc
      have h1 := superior_trans (M.short_rejected (hj n rfl) hn) hs
      by_cases hne : i = some (M.m + 1)
      · rw [hne] at h1; exact superior_irrefl _ h1
      · exact hne (hp ((M.limit_superior_iff hl hne).1 h1))

end Tenure

namespace Models

open Worlds
open scoped Classical

noncomputable def loss (m : ℕ) (σ : ℝ) (i : Option ℕ) (s b : Fin 3) : ℝ :=
  if b = 1 then i.elim (if oneBad 3 s 0 then σ ^ m else 0) fun n =>
    if oneBad 3 s 0 ∧ ¬ n ≤ m + 1 then σ ^ m * served σ (n - m) / served σ n else σ ^ (n - 1) / served σ n
  else 0

theorem loss_nonneg (m : ℕ) (h0 : 0 < σ) (i : Option ℕ) (s b : Fin 3) : 0 ≤ loss m σ i s b := by
  have hS := served_nonneg h0
  have hp := fun k => (pow_pos h0 k).le
  unfold loss
  by_cases hb : b = 1
  · rw [ite_eq_left hb]
    cases i with
    | none =>
      change 0 ≤ if oneBad 3 s 0 then σ ^ m else 0
      split_ifs
      exacts [hp m, le_rfl]
    | some n =>
      change 0 ≤ if oneBad 3 s 0 ∧ ¬ n ≤ m + 1 then σ ^ m * served σ (n - m) / served σ n else σ ^ (n - 1) / served σ n
      split_ifs
      exacts [div_nonneg (mul_nonneg (hp m) (hS _)) (hS n), div_nonneg (hp _) (hS n)]
  · rw [ite_eq_right hb]

noncomputable def tenure (m : ℕ) (hm : 1 ≤ m) (h0 : 0 < σ) (h1 : σ < 1) : Tenure (OneBad.mk 3 (by norm_num) (Option ℕ) (loss m σ) (loss_nonneg m h0)) where
  holder := 0
  actor := trivial
  S := {1}
  nonempty := Finset.singleton_nonempty _
  law i := i
  base _ := 0
  scale _ := 1
  scale_pos _ _ := one_pos
  vG i := i.elim 0 fun n => -(σ ^ (n - 1) / served σ n)
  vB i := i.elim (-σ ^ m) fun n => -(if n ≤ m + 1 then σ ^ (n - 1) / served σ n else σ ^ m * served σ (n - m) / served σ n)
  welfare_in i s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    change -loss m σ i s 1 = _
    unfold loss
    rw [ite_eq_left rfl, zero_add, one_mul]
    change _ = if oneBad 3 s 0 then _ else _
    cases i with
    | none => by_cases hs : oneBad 3 s 0 <;> simp [hs]
    | some n => by_cases hs : oneBad 3 s 0 <;> by_cases hn : n ≤ m + 1 <;> simp [hs, hn]
  welfare_out i j s b hb := by
    rw [Finset.mem_singleton] at hb
    change -loss m σ i s b = -loss m σ j s b
    simp [loss, hb]
  m := m
  one_le_m := hm
  σ := σ
  σ_pos := h0
  σ_lt := h1
  good_limit _ := rfl
  bad_limit _ := rfl
  good_none := rfl
  bad_none := rfl

end Models

end Lex.UncertainTerms
