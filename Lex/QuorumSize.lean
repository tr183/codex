import Lex.CorrelatedBenches

open Finset

namespace Lex.QuorumSize

open Majority (tail point)

theorem point_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {N k : ℕ} (hk : k ≤ N) : 0 < point p N k := by
  have : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have : 0 < 1 - p := by linarith
  unfold point; positivity

theorem point_nonneg {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (N k : ℕ) : 0 ≤ point p N k := by
  have : 0 < 1 - p := by linarith
  unfold point; positivity

theorem tail_anti {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (N : ℕ) : Antitone (tail p N) :=
  antitone_nat_of_succ_le fun j => by linarith [Majority.tail_sub_succ p N j, point_nonneg h0 h1 N j]

theorem tail_lt {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {N j j' : ℕ} (hj : j ≤ N) (h : j < j') : tail p N j' < tail p N j := by
  have h2 := tail_anti h0 h1 N (Nat.succ_le_of_lt h)
  linarith [Majority.tail_sub_succ p N j, point_pos h0 h1 hj]

theorem tail_compl (p : ℝ) : ∀ N j k : ℕ, j + k = N + 1 → tail p N j + tail (1 - p) N k = 1
  | 0, 0, k, h => by obtain rfl : k = 1 := by omega
                     simp [tail]
  | 0, j + 1, k, h => by obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := by omega
                         simp [tail]
  | N + 1, 0, k, h => by
    rw [Majority.tail_eq_zero (1 - p) (N + 1) k (by omega)]; simp [tail]
  | N + 1, j + 1, 0, h => by
    rw [Majority.tail_eq_zero p (N + 1) (j + 1) (by omega)]; simp [tail]
  | N + 1, j + 1, k + 1, h => by
    have e1 := tail_compl p N j (k + 1) (by omega)
    have e2 := tail_compl p N (j + 1) k (by omega)
    simp only [tail]
    linear_combination p * e1 + (1 - p) * e2

theorem tail_mul_pow_le {p t : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (ht : 1 ≤ t) :
    ∀ N j : ℕ, tail p N j * t ^ j ≤ (1 - p + p * t) ^ N
  | N, 0 => by
    have : 1 ≤ 1 - p + p * t := by nlinarith
    simpa [tail] using one_le_pow₀ this
  | 0, j + 1 => by simp [tail]
  | N + 1, j + 1 => by
    have e1 := tail_mul_pow_le h0 h1 ht N j
    have e2 := tail_mul_pow_le h0 h1 ht N (j + 1)
    have h3 : 0 ≤ p * t := mul_nonneg h0 (by linarith)
    calc tail p (N + 1) (j + 1) * t ^ (j + 1)
        = p * t * (tail p N j * t ^ j) + (1 - p) * (tail p N (j + 1) * t ^ (j + 1)) := by simp only [tail]; ring
      _ ≤ p * t * (1 - p + p * t) ^ N + (1 - p) * (1 - p + p * t) ^ N :=
          add_le_add (mul_le_mul_of_nonneg_left e1 h3) (mul_le_mul_of_nonneg_left e2 (by linarith))
      _ = (1 - p + p * t) ^ (N + 1) := by ring

structure Assembly where
  n : ℕ
  ρ : ℝ
  a : ℝ
  u : ℝ
  v : ℝ
  H : ℝ
  D : ℝ
  ρ_pos : 0 < ρ
  ρ_lt : ρ < 1
  a_pos : 0 < a
  a_lt : a < 1
  u_pos : 0 < u
  v_pos : 0 < v
  D_pos : 0 < D
  D_lt : D < H

namespace Assembly

variable (A : Assembly)

noncomputable def cap (Q : ℕ) : ℝ := tail A.ρ A.n (Q / 2 + 1)

noncomputable def fail (Q : ℕ) : ℝ := 1 - tail A.a A.n Q

noncomputable def loss (Q : ℕ) : ℝ := A.u * A.H * A.cap Q + A.v * A.D * A.fail Q

noncomputable def worth (φ : ℝ → ℝ) (Q : ℕ) : ℝ :=
  A.u * (A.cap Q * φ (-A.H) + (1 - A.cap Q) * φ 0) + A.v * (A.fail Q * φ (-A.D) + (1 - A.fail Q) * φ 0)

def Superior (Q Q' : ℕ) : Prop :=
  (∀ φ, Chooser φ → A.worth φ Q' ≤ A.worth φ Q) ∧ ∃ φ, Chooser φ ∧ A.worth φ Q' < A.worth φ Q

def Meeting (Q : ℕ) : Prop := A.n < 2 * Q ∧ Q ≤ A.n

def Undominated (Q : ℕ) : Prop := ∀ Q', A.Meeting Q' → ¬ A.Superior Q' Q

variable {A}

theorem bloc_size (Q : ℕ) : Q < 2 * (Q / 2 + 1) ∧ ¬ Q < 2 * (Q / 2) := by omega

theorem fail_lt {Q Q' : ℕ} (hQ : Q ≤ A.n) (h : Q < Q') : A.fail Q < A.fail Q' := by
  have := tail_lt A.a_pos A.a_lt hQ h
  unfold fail; linarith

theorem cap_eq {Q Q' : ℕ} (h : Q / 2 = Q' / 2) : A.cap Q = A.cap Q' := by unfold cap; rw [h]

theorem cap_lt {Q Q' : ℕ} (hQ : Q' ≤ A.n) (h : Q / 2 < Q' / 2) : A.cap Q' < A.cap Q :=
  tail_lt A.ρ_pos A.ρ_lt (by omega) (by omega)

theorem worth_id (Q : ℕ) : A.worth id Q = -A.loss Q := by unfold worth loss; simp only [id]; ring

theorem worth_min (Q : ℕ) : A.worth (fun y => min y (-A.D)) Q = -(A.u + A.v) * A.D - A.u * A.cap Q * (A.H - A.D) := by
  have h1 := A.D_lt
  have h2 := A.D_pos
  unfold worth
  simp only [min_eq_left (by linarith : -A.H ≤ -A.D), min_eq_right (by linarith : -A.D ≤ 0), min_self]
  ring

theorem harm_ge {φ : ℝ → ℝ} (hφ : Chooser φ) : A.H * (φ 0 - φ (-A.D)) ≤ A.D * (φ 0 - φ (-A.H)) := by
  simpa only [zero_sub] using Chooser.drop_ratio hφ 0 A.D_pos.le A.D_lt.le

theorem worth_sub (φ : ℝ → ℝ) (Q Q' : ℕ) : A.worth φ Q' - A.worth φ Q =
    A.u * (A.cap Q - A.cap Q') * (φ 0 - φ (-A.H)) - A.v * (A.fail Q' - A.fail Q) * (φ 0 - φ (-A.D)) := by
  unfold worth; ring

theorem higher_iff {Q Q' : ℕ} (hQ' : Q' ≤ A.n) (h : Q < Q') : A.Superior Q' Q ↔ A.loss Q' ≤ A.loss Q := by
  have hD := A.D_pos
  have hu := A.u_pos
  have hv := A.v_pos
  have hf := fail_lt (A := A) (h.le.trans hQ') h
  constructor
  · intro hs
    have := hs.1 id chooser_id
    rw [worth_id, worth_id] at this
    linarith
  · intro hl
    have hc : A.cap Q' < A.cap Q := by
      rcases (Nat.div_le_div_right h.le : Q / 2 ≤ Q' / 2).lt_or_eq with h1 | h1
      · exact cap_lt hQ' h1
      · exfalso
        unfold loss at hl
        rw [cap_eq h1] at hl
        nlinarith [mul_pos (mul_pos hv hD) (sub_pos.2 hf)]
    refine ⟨fun φ hφ => ?_, _, chooser_min (-A.D), ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left (harm_ge (A := A) hφ) (mul_nonneg hu.le (sub_pos.2 hc).le)
      have h2 : 0 ≤ φ 0 - φ (-A.D) := sub_nonneg.2 (hφ.1 (by linarith))
      have h3 : 0 ≤ (A.loss Q - A.loss Q') * (φ 0 - φ (-A.D)) := mul_nonneg (by linarith) h2
      have h4 := worth_sub (A := A) φ Q Q'
      have h5 : 0 ≤ A.D * (A.worth φ Q' - A.worth φ Q) := by
        rw [h4]; unfold loss at h3; nlinarith
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h5 hD)
    · rw [worth_min, worth_min]
      nlinarith [mul_pos (mul_pos hu (sub_pos.2 hc)) (sub_pos.2 A.D_lt)]

theorem lower_iff {Q Q' : ℕ} (hQ' : Q' ≤ A.n) (h : Q < Q') : A.Superior Q Q' ↔ Q / 2 = Q' / 2 := by
  have hf := fail_lt (A := A) (h.le.trans hQ') h
  constructor
  · intro hs
    by_contra hne
    have hc := cap_lt (A := A) hQ' (lt_of_le_of_ne (Nat.div_le_div_right h.le) hne)
    have h1 := hs.1 _ (chooser_min (-A.D))
    rw [worth_min, worth_min] at h1
    nlinarith [mul_pos (mul_pos A.u_pos (sub_pos.2 hc)) (sub_pos.2 A.D_lt)]
  · intro he
    have e : ∀ φ, A.worth φ Q - A.worth φ Q' = A.v * (A.fail Q' - A.fail Q) * (φ 0 - φ (-A.D)) := fun φ => by
      have := worth_sub (A := A) φ Q Q'
      rw [cap_eq he] at this
      linarith
    have hw := mul_pos A.v_pos (sub_pos.2 hf)
    refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · have := mul_nonneg hw.le (sub_nonneg.2 (hφ.1 (by linarith [A.D_pos] : -A.D ≤ 0)))
      linarith [e φ]
    · have := mul_pos hw A.D_pos
      have h2 := e id
      simp only [id] at h2 ⊢
      linarith

theorem undominated_iff {Q : ℕ} (hQ : A.Meeting Q) :
    A.Undominated Q ↔ (∀ Q', A.Meeting Q' → Q < Q' → A.loss Q < A.loss Q') ∧
      ∀ Q', A.Meeting Q' → Q' < Q → Q' / 2 < Q / 2 := by
  constructor
  · refine fun h => ⟨fun Q' hm hlt => ?_, fun Q' hm hlt => ?_⟩
    · exact not_le.1 fun hl => h Q' hm ((higher_iff hm.2 hlt).2 hl)
    · exact lt_of_le_of_ne (Nat.div_le_div_right hlt.le) fun he => h Q' hm ((lower_iff hQ.2 hlt).2 he)
  · rintro ⟨h1, h2⟩ Q' hm hs
    rcases lt_trichotomy Q Q' with hlt | rfl | hlt
    · exact absurd ((higher_iff hm.2 hlt).1 hs) (not_le.2 (h1 Q' hm hlt))
    · obtain ⟨φ, -, hφ⟩ := hs.2; exact lt_irrefl _ hφ
    · exact (h2 Q' hm hlt).ne ((lower_iff hQ.2 hlt).1 hs)

theorem odd_dominated {j : ℕ} (hn : 2 * j + 1 ≤ A.n) (hl : A.n < 2 * (2 * j)) : ¬ A.Undominated (2 * j + 1) :=
  fun h => h (2 * j) ⟨hl, by omega⟩ ((lower_iff hn (by omega)).2 (by omega))

end Assembly

theorem five_members {A : Assembly} (hn : A.n = 5) (hρ : A.ρ = 1 / 10) (ha : A.a = 9 / 10) :
    A.Undominated 4 ∧ ¬ A.Undominated 5 ∧ (A.Undominated 3 ↔ A.u * A.H < A.v * A.D) := by
  have m : ∀ Q, A.Meeting Q ↔ Q = 3 ∨ Q = 4 ∨ Q = 5 := fun Q => by unfold Assembly.Meeting; rw [hn]; omega
  have l34 : A.loss 4 - A.loss 3 = 729 / 10000 * (A.v * A.D - A.u * A.H) := by
    unfold Assembly.loss Assembly.cap Assembly.fail
    rw [hn, hρ, ha]
    norm_num [tail]
    ring
  have l45 : A.loss 4 < A.loss 5 := by
    have h1 := Assembly.fail_lt (A := A) (Q := 4) (Q' := 5) (by omega) (by omega)
    have h2 := Assembly.cap_eq (A := A) (Q := 4) (Q' := 5) (by norm_num)
    have := mul_pos (mul_pos A.v_pos A.D_pos) (sub_pos.2 h1)
    unfold Assembly.loss
    rw [h2]
    linarith
  refine ⟨(Assembly.undominated_iff ((m 4).2 (by omega))).2 ⟨fun Q' hm hlt => ?_, fun Q' hm hlt => ?_⟩,
    Assembly.odd_dominated (j := 2) (by omega) (by omega), ?_⟩
  · obtain rfl : Q' = 5 := by have := (m Q').1 hm; omega
    exact l45
  · have := (m Q').1 hm; omega
  · rw [Assembly.undominated_iff ((m 3).2 (by omega))]
    constructor
    · intro h
      have := h.1 4 ((m 4).2 (by omega)) (by omega)
      linarith
    · refine fun h => ⟨fun Q' hm hlt => ?_, fun Q' hm hlt => by have := (m Q').1 hm; omega⟩
      rcases (m Q').1 hm with rfl | rfl | rfl
      · omega
      · linarith
      · linarith

open CorrelatedBenches (corrErr floorPairs)
open Adjudication (corrRight)

noncomputable def rate (q : ℝ) : ℝ := 4 * q * (1 - q)

theorem rate_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < rate q := by
  have : 0 < 1 - q := by linarith
  unfold rate; positivity

theorem rate_lt_one {q : ℝ} (h : 1 / 2 < q) : rate q < 1 := by
  unfold rate; nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h)]

theorem bench_err_le {q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (m : ℕ) :
    1 - Majority.jury q m ≤ 2 * (1 - q) * rate q ^ m := by
  have hc := tail_compl q (2 * m + 1) (m + 1) (m + 1) (by omega)
  have hp : 0 < 1 - q := by linarith
  have hq0 : 0 < q := by linarith
  have hb := tail_mul_pow_le (p := 1 - q) (t := q / (1 - q)) hp.le (by linarith)
    (by rw [le_div_iff₀ hp]; linarith) (2 * m + 1) (m + 1)
  have e : 1 - (1 - q) + (1 - q) * (q / (1 - q)) = 2 * q := by field_simp; ring
  rw [e] at hb
  have e2 : 1 - Majority.jury q m = tail (1 - q) (2 * m + 1) (m + 1) := by unfold Majority.jury; linarith
  rw [e2]
  have ht : 0 < (q / (1 - q)) ^ (m + 1) := by positivity
  refine le_of_mul_le_mul_right (hb.trans (le_of_eq ?_)) ht
  unfold rate
  rw [div_pow, mul_pow (4 * q), mul_pow 4 q, mul_pow 2 q, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  field_simp
  ring

theorem floorPairs_le {V B ρ q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hV : 0 ≤ V) (hρ : ρ ≤ 1) {k : ℕ}
    (hk : V * (1 - ρ) * (2 * (1 - q)) * rate q ^ k < B) : floorPairs V B ρ q ≤ k := by
  refine Nat.sInf_le ?_
  show V * Courts.drop (corrErr ρ q) k < B
  rw [CorrelatedBenches.drop_corrErr]
  have h1 := bench_err_le hq hq1 k
  have h2 : Majority.jury q (k + 1) ≤ 1 := by
    have hc := tail_compl q (2 * (k + 1) + 1) (k + 1 + 1) (k + 1 + 1) (by omega)
    have : 0 ≤ tail (1 - q) (2 * (k + 1) + 1) (k + 1 + 1) := by
      have h3 := tail_anti (p := 1 - q) (by linarith) (by linarith) (2 * (k + 1) + 1)
        (show k + 1 + 1 ≤ 2 * (k + 1) + 1 + 1 by omega)
      rwa [Majority.tail_eq_zero (1 - q) _ _ (by omega)] at h3
    unfold Majority.jury
    linarith
  have h3 : Majority.jury q (k + 1) - Majority.jury q k ≤ 2 * (1 - q) * rate q ^ k := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hV (by linarith : 0 ≤ 1 - ρ))
  calc V * ((1 - ρ) * (Majority.jury q (k + 1) - Majority.jury q k))
      = V * (1 - ρ) * (Majority.jury q (k + 1) - Majority.jury q k) := by ring
    _ ≤ V * (1 - ρ) * (2 * (1 - q) * rate q ^ k) := h4
    _ = V * (1 - ρ) * (2 * (1 - q)) * rate q ^ k := by ring
    _ < B := hk

theorem floorPairs_log {V B ρ q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hV : 0 < V) (hB : 0 < B) (hρ : ρ < 1) :
    floorPairs V B ρ q ≤
      ⌊Real.log (V * (1 - ρ) * (2 * (1 - q)) / B) / Real.log (1 / rate q)⌋₊ + 1 := by
  refine floorPairs_le hq hq1 hV.le hρ.le ?_
  have hr := rate_pos (by linarith : 0 < q) hq1
  have hr1 := rate_lt_one hq
  have hX : 0 < V * (1 - ρ) * (2 * (1 - q)) := by
    have : 0 < 1 - ρ := by linarith
    have : 0 < 1 - q := by linarith
    positivity
  set X := V * (1 - ρ) * (2 * (1 - q)) with hXdef
  set k := ⌊Real.log (X / B) / Real.log (1 / rate q)⌋₊ + 1 with hkdef
  have hl : 0 < Real.log (1 / rate q) := Real.log_pos (by rw [lt_div_iff₀ hr]; linarith)
  have h1 : Real.log (X / B) / Real.log (1 / rate q) < k := by rw [hkdef]; push_cast; exact Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hl, one_div, Real.log_inv, Real.log_div hX.ne' hB.ne'] at h1
  have h2 : Real.log (X * rate q ^ k) < Real.log B := by
    rw [Real.log_mul hX.ne' (pow_pos hr k).ne', Real.log_pow]
    linarith
  exact (Real.log_lt_log_iff (by positivity) hB).1 h2

end Lex.QuorumSize
