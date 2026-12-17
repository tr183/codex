import Mathlib

namespace Lex.Repair

open Finset

def cdiv (u m : ℕ) : ℕ := (u + m - 1) / m

def step (m u : ℕ) : ℕ := u - cdiv u m

theorem le_mul_cdiv {u m : ℕ} (hm : 0 < m) : u ≤ m * cdiv u m := by
  unfold cdiv
  have h := Nat.lt_div_mul_add (a := u + m - 1) hm
  rw [Nat.mul_comm]; omega

theorem mul_cdiv_le {u m : ℕ} : m * cdiv u m ≤ u + m - 1 := by
  unfold cdiv; rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _

theorem cdiv_le_of {u m s : ℕ} (hm : 0 < m) (h : u ≤ m * s) : cdiv u m ≤ s := by
  unfold cdiv
  rw [Nat.div_le_iff_le_mul_add_pred hm]; have : m * s = s * m := Nat.mul_comm _ _; omega

theorem cdiv_le_self {u m : ℕ} (hm : 0 < m) : cdiv u m ≤ u := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · unfold cdiv; simp; omega
  · exact cdiv_le_of hm (by nlinarith)

theorem cdiv_succ_le {x m : ℕ} (hm : 0 < m) : cdiv (x + 1) m ≤ cdiv x m + 1 :=
  cdiv_le_of hm (by have := le_mul_cdiv (u := x) hm; nlinarith)

theorem cdiv_mono {u v m : ℕ} (h : u ≤ v) : cdiv u m ≤ cdiv v m := by
  unfold cdiv; exact Nat.div_le_div_right (by omega)

theorem step_eq {m : ℕ} (hm : 0 < m) (u : ℕ) : (m - 1) * u / m = step m u := by
  unfold step
  have h1 := le_mul_cdiv (u := u) hm
  have h2 := mul_cdiv_le (u := u) (m := m)
  have hc := cdiv_le_self (u := u) hm
  generalize hcd : cdiv u m = c at h1 h2 hc ⊢
  clear hcd
  obtain ⟨w, rfl⟩ : ∃ w, u = c + w := ⟨u - c, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  have h2' : (m' + 1) * c ≤ c + w + m' := by omega
  have e1 : (m' + 1) * c = m' * c + c := by ring
  have e2 : (w + 1) * (m' + 1) = m' * w + w + m' + 1 := by ring
  have e3 : m' * (c + w) = m' * c + m' * w := by ring
  have e4 : w * (m' + 1) = m' * w + w := by ring
  apply Nat.div_eq_of_lt_le
  · rw [e4, e3]; omega
  · rw [e2, e3]; omega

theorem step_le {m u : ℕ} : step m u ≤ u := Nat.sub_le _ _

theorem step_mono {m : ℕ} (hm : 0 < m) : Monotone (step m) := by
  intro u v h
  rw [← step_eq hm, ← step_eq hm]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h)

theorem iter_le {m : ℕ} (k u : ℕ) : (step m)^[k] u ≤ u := by
  induction k generalizing u with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply]; exact (ih _).trans step_le

theorem widest_reply {m u : ℕ} (hm : 0 < m) (g : Fin m → ℕ) (hg : u ≤ ∑ j, g j) :
    ∃ j, cdiv u m ≤ g j := by
  by_contra h
  push Not at h
  have : ∀ j, m * g j < u := fun j => by
    have := h j
    by_contra h'; push Not at h'
    exact absurd (cdiv_le_of hm h') (by omega)
  have hsum : ∑ j : Fin m, m * g j < ∑ _j : Fin m, u :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j _ => this j)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  nlinarith

theorem balanced_reply {m u : ℕ} (hm : 0 < m) :
    u ≤ ∑ _j : Fin m, cdiv u m ∧ ∀ _j : Fin m, cdiv u m ≤ u := by
  refine ⟨?_, fun _ => cdiv_le_self hm⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact le_mul_cdiv hm

def Win (m : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | k + 1, u, c => ∃ g s : Fin m → ℕ, u ≤ ∑ j, g j ∧
      ∀ j, g j ≤ s j ∧ s j ≤ u ∧ (0 < g j → s j ≤ c ∧ Win m k (u - s j) (c - s j))

theorem win_iff {m : ℕ} (hm : 0 < m) (k : ℕ) : ∀ u c, Win m k u c ↔ u - (step m)^[k] u ≤ c := by
  induction k with
  | zero => intro u c; simp [Win]
  | succ k ih =>
    intro u c
    rw [Function.iterate_succ_apply]
    constructor
    · rintro ⟨g, s, hg, hs⟩
      rcases Nat.eq_zero_or_pos u with rfl | hu
      · simp
      obtain ⟨j, hj⟩ := widest_reply hm g hg
      have hcu := le_mul_cdiv (u := u) hm
      have hpos : 0 < g j := by
        rcases Nat.eq_zero_or_pos (cdiv u m) with h0 | h0
        · rw [h0] at hcu; omega
        · omega
      obtain ⟨hgs, hsu, hrest⟩ := hs j
      obtain ⟨hsc, hw⟩ := hrest hpos
      rw [ih] at hw
      have hmono : (step m)^[k] (u - s j) ≤ (step m)^[k] (step m u) :=
        (step_mono hm).iterate k (by unfold step; omega)
      have hle := iter_le (m := m) k (u - s j)
      omega
    · intro h
      have hc := cdiv_le_self (u := u) hm
      have hst : step m u = u - cdiv u m := rfl
      have hle := iter_le (m := m) k (step m u)
      refine ⟨fun _ => cdiv u m, fun _ => cdiv u m, (balanced_reply hm).1, fun j => ⟨le_rfl, hc, fun _ => ⟨?_, ?_⟩⟩⟩
      · show cdiv u m ≤ c
        omega
      · show Win m k (u - cdiv u m) (c - cdiv u m)
        rw [ih, ← hst]; omega

theorem min_stock {m : ℕ} (hm : 0 < m) (k n p : ℕ) : Win m k n p ↔ n - (step m)^[k] n ≤ p := win_iff hm k n p

theorem seq_27 : (step 3)^[1] 27 = 18 ∧ (step 3)^[2] 27 = 12 ∧ (step 3)^[3] 27 = 8 := by decide

theorem steps_27 : 27 - 18 = 9 ∧ 18 - 12 = 6 ∧ 12 - 8 = 4 ∧ 9 + 6 + 4 = 19 := by decide

theorem stock_27 (p : ℕ) : Win 3 3 27 p ↔ 19 ≤ p := by
  rw [min_stock (by norm_num)]; have := seq_27.2.2; omega

theorem stock_27_located (p : ℕ) : Win 28 3 27 p ↔ 3 ≤ p := by
  rw [min_stock (by norm_num)]; have : (step 28)^[3] 27 = 24 := by decide
  omega

theorem stock_27_silent (p : ℕ) : Win 1 3 27 p ↔ 27 ≤ p := by
  rw [min_stock (by norm_num)]; have : (step 1)^[3] 27 = 0 := by decide
  omega

theorem labels_27 : 27 / 3 * min 3 3 + min 3 (27 % 3) = 27 := by decide

def qOf (n m r d : ℕ) : ℕ := if r = 0 then cdiv (n - d) m else max 1 (cdiv (n - d - r) (m - r))

def req (n m r f : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, d, acc =>
    if n ≤ d then req n m r f k d (max acc n)
    else req n m r f k (d + 1 + (qOf n m r d - max 1 f)) (max acc (d + qOf n m r d))

def pmin (n m k f r : ℕ) : ℕ := req n m r f k 0 0 - f

theorem q_succ_ge {n m d : ℕ} (hm : 0 < m) : qOf n m 0 d ≤ qOf n m 0 (d + 1) + 1 := by
  unfold qOf; simp only [ite_true]
  rcases Nat.lt_or_ge d n with h | h
  · have : n - d = (n - (d + 1)) + 1 := by omega
    rw [this]; exact cdiv_succ_le hm
  · have h1 : n - d = 0 := by omega
    rw [h1]; exact (cdiv_mono (Nat.zero_le _)).trans (Nat.le_succ _)

theorem qs_succ_ge {n m r d : ℕ} (hr : r < m) : qOf n m (r + 1) d ≤ qOf n m (r + 1) (d + 1) + 1 := by
  unfold qOf; simp only [Nat.add_one_ne_zero, ite_false]
  have hm : 0 < m - (r + 1) ∨ m - (r + 1) = 0 := by omega
  rcases Nat.lt_or_ge (d + (r + 1)) n with h | h
  · have : n - d - (r + 1) = (n - (d + 1) - (r + 1)) + 1 := by omega
    rw [this]
    rcases hm with hm | hm
    · have := cdiv_succ_le (x := n - (d + 1) - (r + 1)) hm; omega
    · rw [hm]; simp [cdiv]
  · have h1 : n - d - (r + 1) = 0 := by omega
    have h2 : n - (d + 1) - (r + 1) = 0 := by omega
    rw [h1, h2]; omega

theorem dq_mono {n m : ℕ} (hm : 0 < m) : Monotone (fun d => d + qOf n m 0 d) :=
  monotone_nat_of_le_succ fun d => by have := q_succ_ge (n := n) (d := d) hm; omega

theorem next_mono {n m f : ℕ} (hm : 0 < m) :
    Monotone (fun d => d + 1 + (qOf n m 0 d - max 1 f)) :=
  monotone_nat_of_le_succ fun d => by have := q_succ_ge (n := n) (d := d) hm; omega

theorem dq_mono_sens {n m r : ℕ} (hr : r < m) : Monotone (fun d => d + qOf n m (r + 1) d) :=
  monotone_nat_of_le_succ fun d => by have := qs_succ_ge (n := n) (d := d) hr; omega

theorem next_mono_sens {n m r f : ℕ} (hr : r < m) :
    Monotone (fun d => d + 1 + (qOf n m (r + 1) d - max 1 f)) :=
  monotone_nat_of_le_succ fun d => by have := qs_succ_ge (n := n) (d := d) hr; omega

theorem mixed_table : (List.range 12).map (fun f => pmin 27 3 3 f 0) = [19, 18, 17, 14, 12, 10, 8, 6, 4, 2, 1, 0] := by
  decide

theorem totals_table :
    (List.range 12).map (fun f => pmin 27 3 3 f 0 + f) = [19, 19, 19, 17, 16, 15, 14, 13, 12, 11, 11, 11] := by
  decide

theorem mobile_27 : pmin 27 3 3 11 0 = 0 ∧ pmin 27 3 3 10 0 = 1 := by decide

theorem small_cost : ∀ f < 11, 91 ≤ 5 * pmin 27 3 3 f 0 + 9 * f ∧ (5 * pmin 27 3 3 f 0 + 9 * f = 91 ↔ f = 9) := by
  decide

theorem mixed_cost_min (f : ℕ) : (91 / 5 : ℚ) ≤ pmin 27 3 3 f 0 + 9 / 5 * f := by
  rcases Nat.lt_or_ge f 11 with h | h
  · have := (small_cost f h).1
    have : (91 : ℚ) ≤ 5 * (pmin 27 3 3 f 0 : ℚ) + 9 * f := by exact_mod_cast this
    linarith
  · have : (11 : ℚ) ≤ f := by exact_mod_cast h
    have : (0 : ℚ) ≤ pmin 27 3 3 f 0 := by positivity
    linarith

theorem mixed_cost_unique (f : ℕ) : (pmin 27 3 3 f 0 : ℚ) + 9 / 5 * f = 91 / 5 ↔ f = 9 := by
  constructor
  · intro h
    rcases Nat.lt_or_ge f 11 with hf | hf
    · have h5 : ((5 * pmin 27 3 3 f 0 + 9 * f : ℕ) : ℚ) = 91 := by push_cast; linarith
      exact (small_cost f hf).2.1 (by exact_mod_cast h5)
    · have : (11 : ℚ) ≤ f := by exact_mod_cast hf
      have : (0 : ℚ) ≤ pmin 27 3 3 f 0 := by positivity
      linarith
  · rintro rfl
    have : pmin 27 3 3 9 0 = 2 := by decide
    rw [this]; norm_num

theorem extremes_cost : (pmin 27 3 3 0 0 : ℚ) = 19 ∧ (11 : ℚ) * (9 / 5) = 99 / 5 := by
  have : pmin 27 3 3 0 0 = 19 := by decide
  rw [this]; norm_num

theorem mixed_unique_interval {c : ℚ} (h1 : 1 < c) (h2 : c < 17 / 9) (f : ℕ) (hf : f ≠ 9) :
    (2 : ℚ) + c * 9 < pmin 27 3 3 f 0 + c * f := by
  rcases Nat.lt_or_ge f 11 with h | h
  · have tab := mixed_table
    interval_cases f <;> simp_all [List.range_succ] <;> nlinarith
  · have : (11 : ℚ) ≤ f := by exact_mod_cast h
    have : (0 : ℚ) ≤ pmin 27 3 3 f 0 := by positivity
    nlinarith

theorem q_sens_bound {x m e r : ℕ} (her : e ≤ r) (hrm : r < m) (hmx : m ≤ x) :
    cdiv (x - e) (m - e) ≤ cdiv (x - r) (m - r) := by
  have hpos : 0 < m - r := by omega
  have hK := le_mul_cdiv (u := x - r) hpos
  generalize hKd : cdiv (x - r) (m - r) = K at hK ⊢
  clear hKd
  have hK1 : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · subst h0; simp at hK; omega
    · exact h0
  apply cdiv_le_of (by omega)
  obtain ⟨a, rfl⟩ : ∃ a, x = m + a := ⟨x - m, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, m = r + 1 + b := ⟨m - r - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, r = e + c := ⟨r - e, by omega⟩
  have e1 : e + c + 1 + b + a - (e + c) = 1 + b + a := by omega
  have e2 : e + c + 1 + b - (e + c) = 1 + b := by omega
  have e3 : e + c + 1 + b + a - e = c + 1 + b + a := by omega
  have e4 : e + c + 1 + b - e = c + 1 + b := by omega
  rw [e1, e2] at hK; rw [e3, e4]
  nlinarith

theorem q_sens_le_one {x m e : ℕ} (hem : e < m) (hx : x < m) : cdiv (x - e) (m - e) ≤ 1 :=
  cdiv_le_of (by omega) (by omega)

def evSet {α : Type*} : Option α → Finset α
  | none => ∅
  | some y => {y}

def Safe {α : Type*} [DecidableEq α] (sens dep C : Finset α) : Prop := C ⊆ dep ∧ ∀ y ∈ sens, y ∉ C → y ∉ dep

theorem sensitive_needs_replies {α : Type*} [DecidableEq α] {m : ℕ} (sens C0 : Finset α) (hC : Disjoint sens C0)
    (reply : Option α → Fin m) (dep : Fin m → Finset α)
    (hsafe : ∀ e : Option α, (e = none ∨ ∃ y ∈ sens, e = some y) →
      Safe sens (dep (reply e)) (C0 ∪ evSet e)) :
    sens.card + 1 ≤ m := by
  classical
  let E : Finset (Option α) := insert none (sens.map ⟨some, Option.some_injective _⟩)
  have hE : E.card = sens.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
  have key : ∀ y ∈ sens, ∀ e : Option α, (e = none ∨ ∃ y ∈ sens, e = some y) → e ≠ some y →
      reply e ≠ reply (some y) := by
    intro y hy e he hne heq
    have h1 := (hsafe (some y) (Or.inr ⟨y, hy, rfl⟩)).1
    have hyin : y ∈ dep (reply (some y)) := h1 (by simp [evSet])
    have h2 := (hsafe e he).2 y hy
    have hyC : y ∉ C0 ∪ evSet e := by
      have : y ∉ C0 := Finset.disjoint_left.mp hC hy
      cases e with
      | none => simpa [evSet] using this
      | some z =>
        simp only [evSet, Finset.mem_union, Finset.mem_singleton, not_or]
        exact ⟨this, fun h => hne (by rw [h])⟩
    exact h2 hyC (heq ▸ hyin)
  have hinj : Set.InjOn reply E := by
    intro e1 he1 e2 he2 heq
    simp only [E, Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe,
      Function.Embedding.coeFn_mk] at he1 he2
    by_contra hne
    rcases he1 with rfl | ⟨y1, hy1, rfl⟩ <;> rcases he2 with rfl | ⟨y2, hy2, rfl⟩
    · exact hne rfl
    · exact key y2 hy2 none (Or.inl rfl) (by simp) heq
    · exact key y1 hy1 none (Or.inl rfl) (by simp) heq.symm
    · exact key y2 hy2 (some y1) (Or.inr ⟨y1, hy1, rfl⟩) hne heq
  have := Finset.card_le_card_of_injOn reply (fun e _ => Finset.mem_univ (reply e)) hinj
  rw [hE, Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem sens_table :
    pmin 27 3 3 0 1 = 23 ∧ pmin 27 3 3 0 2 = 27 ∧
    pmin 27 3 3 14 1 = 0 ∧ pmin 27 3 3 13 1 ≠ 0 ∧ pmin 27 3 3 25 2 = 0 ∧ pmin 27 3 3 24 2 ≠ 0 := by
  decide

theorem sens_cost_small : ∀ f < 28, 115 ≤ 5 * pmin 27 3 3 f 1 + 9 * f ∧ 135 ≤ 5 * pmin 27 3 3 f 2 + 9 * f := by
  decide

theorem sens_cost_min (f : ℕ) :
    (23 : ℚ) ≤ pmin 27 3 3 f 1 + 9 / 5 * f ∧ (27 : ℚ) ≤ pmin 27 3 3 f 2 + 9 / 5 * f := by
  rcases Nat.lt_or_ge f 28 with h | h
  · obtain ⟨h1, h2⟩ := sens_cost_small f h
    have h1' : (115 : ℚ) ≤ 5 * (pmin 27 3 3 f 1 : ℚ) + 9 * f := by exact_mod_cast h1
    have h2' : (135 : ℚ) ≤ 5 * (pmin 27 3 3 f 2 : ℚ) + 9 * f := by exact_mod_cast h2
    constructor <;> linarith
  · have : (28 : ℚ) ≤ f := by exact_mod_cast h
    have p1 : (0 : ℚ) ≤ pmin 27 3 3 f 1 := by positivity
    have p2 : (0 : ℚ) ≤ pmin 27 3 3 f 2 := by positivity
    constructor <;> linarith

theorem joint_costs : (23 : ℚ) + 21 / 5 = 136 / 5 ∧ (91 : ℚ) / 5 + 2 * (21 / 5) = 133 / 5 ∧
    (133 : ℚ) / 5 < 27 ∧ (27 : ℚ) < 136 / 5 := by norm_num

theorem joint_reversal (c : ℚ) : ((23 : ℚ) + c > 27 ∧ 91 / 5 + 2 * c < 27) ↔ (4 < c ∧ c < 22 / 5) := by
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

end Lex.Repair
