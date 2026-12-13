/-
Lex.QuorumSize: what a higher quorum costs, and how fast a bench grows with the stake.

**The quorum** (Constitution Article 76). `Lex.Organs` shows what a quorum protects against: the smallest bloc that can
carry a measure while the others stay away has `⌊Q/2⌋ + 1` members. A higher quorum also fails more sittings. Here both
are counted. An assembly has `n` members; each belongs to a bad bloc with chance `ρ` and attends an ordinary sitting
with chance `a`, independently. On occasions of weight `u` the bloc tries to act alone and, if large enough, does harm
`H`; on occasions of weight `v` an ordinary sitting is called and, if it lacks the quorum, `D < H` is lost.

1. A higher quorum always fails more sittings (`fail_lt`); it stops more blocs only when it raises `⌊Q/2⌋` (`cap_eq`,
   `cap_lt`).
2. A higher quorum is superior to a lower one exactly when it is at least as good on average (`higher_iff`). A lower one
   is superior to a higher one exactly when the two stop the same blocs (`lower_iff`).
3. So the contract keeps every quorum that no higher quorum matches on average and that stops more blocs than every
   lower one (`undominated_iff`): usually several, among which the number is a default. An odd quorum above the least is
   never kept, since the even one below it stops the same blocs and fails fewer sittings (`odd_dominated`).
4. With five members, `ρ = 1/10` and `a = 9/10`, a quorum of four is always kept, five never, and three exactly when
   `u H < v D` (`five_members`). So a bare majority of the members is not the right number for every assembly.

**The bench** (Courts Article K11). `Lex.CorrelatedBenches` gives the number of pairs of judges worth their cost. The
chance that a bench of `2m + 1` independent judges, each wrong with chance `1 − q < 1/2`, decides wrongly is at most
`2(1 − q)·(4q(1 − q))^m` (`bench_err_le`). Hence the number of pairs worth their cost is at most one more than the
logarithm of the stake over the cost, to the base `1/(4q(1 − q))` (`floorPairs_le`, `floorPairs_log`): multiplying the
stake by a constant factor adds at most a constant to that bound.

Independence of the members and of the judges is a premise; a common cause lowers what numbers can do.
-/
import Lex.CorrelatedBenches

open Finset

namespace Lex.QuorumSize

open Majority (tail point)

/-! ## 1. Binomial tails -/

theorem point_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {N k : ℕ} (hk : k ≤ N) : 0 < point p N k := by
  have : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have : 0 < 1 - p := by linarith
  unfold point; positivity

theorem point_nonneg {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (N k : ℕ) : 0 ≤ point p N k := by
  have : 0 < 1 - p := by linarith
  unfold point; positivity

theorem tail_anti {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (N : ℕ) : Antitone (tail p N) :=
  antitone_nat_of_succ_le fun j => by linarith [Majority.tail_sub_succ p N j, point_nonneg h0 h1 N j]

/-- Asking for more successes is strictly less likely to be met. -/
theorem tail_lt {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {N j j' : ℕ} (hj : j ≤ N) (h : j < j') : tail p N j' < tail p N j := by
  have h2 := tail_anti h0 h1 N (Nat.succ_le_of_lt h)
  linarith [Majority.tail_sub_succ p N j, point_pos h0 h1 hj]

/-- At least `j` successes, or at least `N + 1 − j` failures. -/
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

/-- **The exponential bound**: for `t ≥ 1`, `P(X ≥ j)·t^j ≤ (1 − p + p t)^N`. -/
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

/-! ## 2. The quorum -/

/-- An assembly of `n` members, and what is at stake in its quorum (module header). -/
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

/-- The chance that the bad bloc is large enough to act alone under the quorum `Q`. -/
noncomputable def cap (Q : ℕ) : ℝ := tail A.ρ A.n (Q / 2 + 1)
/-- The chance that an ordinary sitting lacks the quorum `Q`. -/
noncomputable def fail (Q : ℕ) : ℝ := 1 - tail A.a A.n Q
/-- The expected loss under the quorum `Q`. -/
noncomputable def loss (Q : ℕ) : ℝ := A.u * A.H * A.cap Q + A.v * A.D * A.fail Q
/-- The worth of the quorum `Q` to a chooser, welfare counted from the position in which nothing goes wrong. -/
noncomputable def worth (φ : ℝ → ℝ) (Q : ℕ) : ℝ :=
  A.u * (A.cap Q * φ (-A.H) + (1 - A.cap Q) * φ 0) + A.v * (A.fail Q * φ (-A.D) + (1 - A.fail Q) * φ 0)

/-- The quorum `Q` is superior to `Q'`: every chooser weakly prefers it, some chooser strictly. -/
def Superior (Q Q' : ℕ) : Prop :=
  (∀ φ, Chooser φ → A.worth φ Q' ≤ A.worth φ Q) ∧ ∃ φ, Chooser φ ∧ A.worth φ Q' < A.worth φ Q

/-- The quorums whose sittings must meet (`Organs.quorums_meet`) and that can be reached. -/
def Meeting (Q : ℕ) : Prop := A.n < 2 * Q ∧ Q ≤ A.n

/-- No admissible quorum is superior to `Q`. -/
def Undominated (Q : ℕ) : Prop := ∀ Q', A.Meeting Q' → ¬ A.Superior Q' Q

variable {A}

/-- The smallest bloc that can act under `Q` is the one counted in `cap` (`Organs.smallest_bloc`). -/
theorem bloc_size (Q : ℕ) : Q < 2 * (Q / 2 + 1) ∧ ¬ Q < 2 * (Q / 2) := by omega

theorem fail_lt {Q Q' : ℕ} (hQ : Q ≤ A.n) (h : Q < Q') : A.fail Q < A.fail Q' := by
  have := tail_lt A.a_pos A.a_lt hQ h
  unfold fail; linarith

theorem cap_eq {Q Q' : ℕ} (h : Q / 2 = Q' / 2) : A.cap Q = A.cap Q' := by unfold cap; rw [h]

theorem cap_lt {Q Q' : ℕ} (hQ : Q' ≤ A.n) (h : Q / 2 < Q' / 2) : A.cap Q' < A.cap Q :=
  tail_lt A.ρ_pos A.ρ_lt (by omega) (by omega)

theorem worth_id (Q : ℕ) : A.worth id Q = -A.loss Q := by unfold worth loss; simp only [id]; ring

/-- The chooser `min(x, −D)`, who counts only the bloc's harm. -/
theorem worth_min (Q : ℕ) : A.worth (fun y => min y (-A.D)) Q = -(A.u + A.v) * A.D - A.u * A.cap Q * (A.H - A.D) := by
  have h1 := A.D_lt
  have h2 := A.D_pos
  unfold worth
  simp only [min_eq_left (by linarith : -A.H ≤ -A.D), min_eq_right (by linarith : -A.D ≤ 0), min_self]
  ring

/-- For every chooser the bloc's harm weighs at least `H/D` times a failed sitting. -/
theorem harm_ge {φ : ℝ → ℝ} (hφ : Chooser φ) : A.H * (φ 0 - φ (-A.D)) ≤ A.D * (φ 0 - φ (-A.H)) := by
  have h1 := A.D_lt
  have h2 := A.D_pos
  have hH : 0 < A.H := by linarith
  have h3 := hφ.2.2 (Set.mem_univ (-A.H)) (Set.mem_univ 0) (div_nonneg h2.le hH.le)
    (by rw [sub_nonneg, div_le_one hH]; exact h1.le : 0 ≤ 1 - A.D / A.H) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at h3
  rw [show A.D / A.H * -A.H = -A.D by field_simp] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hH.le
  have e : A.H * (A.D / A.H * φ (-A.H) + (1 - A.D / A.H) * φ 0) = A.D * φ (-A.H) + (A.H - A.D) * φ 0 := by
    field_simp
  rw [e] at h4
  linarith

theorem worth_sub (φ : ℝ → ℝ) (Q Q' : ℕ) : A.worth φ Q' - A.worth φ Q =
    A.u * (A.cap Q - A.cap Q') * (φ 0 - φ (-A.H)) - A.v * (A.fail Q' - A.fail Q) * (φ 0 - φ (-A.D)) := by
  unfold worth; ring

/-- **A higher quorum is superior exactly when it is at least as good on average**: what it prevents is the worst that
can happen, so every chooser values it at least as the average does. -/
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

/-- **A lower quorum is superior exactly when it stops the same blocs**: then it only fails fewer sittings; otherwise
the chooser who counts only the worst prefers the higher. -/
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

/-- **The quorums the contract keeps**: those that no higher quorum matches on average and that stop more blocs than
every lower one. -/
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

/-- **An odd quorum above the least is beaten** by the even one below it. -/
theorem odd_dominated {j : ℕ} (hn : 2 * j + 1 ≤ A.n) (hl : A.n < 2 * (2 * j)) : ¬ A.Undominated (2 * j + 1) :=
  fun h => h (2 * j) ⟨hl, by omega⟩ ((lower_iff hn (by omega)).2 (by omega))

end Assembly

/-- **Five members**, each bad with chance 1/10 and present with chance 9/10: a quorum of four is always kept, five
never, and three, the bare majority, exactly when `u H < v D`. -/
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

/-! ## 3. The bench -/

open CorrelatedBenches (corrErr floorPairs)
open Adjudication (corrRight)

/-- How fast a bench's chance of error falls with each further pair of judges. -/
noncomputable def rate (q : ℝ) : ℝ := 4 * q * (1 - q)

theorem rate_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < rate q := by
  have : 0 < 1 - q := by linarith
  unfold rate; positivity

theorem rate_lt_one {q : ℝ} (h : 1 / 2 < q) : rate q < 1 := by
  unfold rate; nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h)]

/-- **The error of a bench falls at least exponentially** in the number of pairs of independent judges. -/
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

/-- **The stake and the size of the bench**: once the residual chance of error times the stake is below the cost of a
pair of judges, no further pair is worth its cost. -/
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

/-- **The bench grows at most with the logarithm of the stake**: the pairs of judges worth their cost number at most one
more than `log(V (1 − ρ) 2(1 − q) / B) / log(1 / (4q(1 − q)))`, rounded down. -/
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
