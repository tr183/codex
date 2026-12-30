import Lex.ExchangeMoves

namespace Lex.Accounts

open Finset FiniteLots

section Late

variable (h : ℝ) (o : ℕ → ℝ)

def upTo (j : ℕ) : ℝ := ∑ i ∈ range j, o i

def pays (t : ℝ) (j : ℕ) : ℝ := min h (t + upTo o (j + 1)) - min h (t + upTo o j)

variable {h o}

theorem upTo_succ (j : ℕ) : upTo o (j + 1) = upTo o j + o j := sum_range_succ o j

theorem upTo_mono (ho : ∀ i, 0 ≤ o i) {i j : ℕ} (hij : i ≤ j) : upTo o i ≤ upTo o j :=
  sum_le_sum_of_subset_of_nonneg (range_mono hij) fun k _ _ => ho k

theorem pays_eq (ho : ∀ i, 0 ≤ o i) (t : ℝ) (j : ℕ) : pays h o t j = min (o j) (max (h - (t + upTo o j)) 0) := by
  unfold pays
  rw [upTo_succ]
  have := ho j
  rcases le_total h (t + upTo o j) with h1 | h1
  · rw [min_eq_left h1, min_eq_left (by linarith), max_eq_right (by linarith), min_eq_right this, sub_self]
  · rw [min_eq_right h1, max_eq_left (by linarith)]
    rcases le_total (o j) (h - (t + upTo o j)) with h2 | h2
    · rw [min_eq_left h2, min_eq_right (by linarith)]; ring
    · rw [min_eq_right h2, min_eq_left (by linarith)]

theorem victim_total (t : ℝ) (n : ℕ) : min h t + ∑ j ∈ range n, pays h o t j = min h (t + upTo o n) := by
  unfold pays
  rw [sum_range_sub (fun j => min h (t + upTo o j))]
  simp [upTo]

theorem victim_le_harm (t : ℝ) (n : ℕ) : min h t + ∑ j ∈ range n, pays h o t j ≤ h := by
  rw [victim_total]; exact min_le_left _ _

theorem placed_once (t s : ℝ) (n : ℕ) :
    s = (min h (t + s + upTo o n) - min h (t + upTo o n)) + ∑ j ∈ range n, (pays h o t j - pays h o (t + s) j) +
      (max (t + s - h) 0 - max (t - h) 0) := by
  have h1 := victim_total (h := h) (o := o) t n
  have h2 := victim_total (h := h) (o := o) (t + s) n
  have e : ∀ u : ℝ, min h u + max (u - h) 0 = u := fun u => by
    rcases le_total h u with h' | h'
    · rw [min_eq_left h', max_eq_left (by linarith)]; ring
    · rw [min_eq_right h', max_eq_right (by linarith)]; ring
  rw [sum_sub_distrib]
  linarith [e t, e (t + s)]

theorem repaid_nonneg (ho : ∀ i, 0 ≤ o i) {t s : ℝ} (hs : 0 ≤ s) (j : ℕ) : 0 ≤ pays h o t j - pays h o (t + s) j := by
  rw [pays_eq ho, pays_eq ho]
  exact sub_nonneg.2 (min_le_min le_rfl (max_le_max (by linarith) le_rfl))

theorem victim_before_payers (ho : ∀ i, 0 ≤ o i) {t s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hl : t + s + upTo o n ≤ h) {j : ℕ}
    (hj : j < n) : pays h o t j - pays h o (t + s) j = 0 := by
  have h1 := upTo_mono ho (Nat.succ_le_of_lt hj)
  rw [Nat.succ_eq_add_one, upTo_succ] at h1
  rw [pays_eq ho, pays_eq ho, max_eq_left (by linarith [ho j]), max_eq_left (by linarith [ho j]),
    min_eq_left (by linarith), min_eq_left (by linarith), sub_self]

theorem repaid_last_first (ho : ∀ i, 0 ≤ o i) {t s : ℝ} (hs : 0 ≤ s) {i j : ℕ} (hij : i < j)
    (hi : 0 < pays h o t i - pays h o (t + s) i) : pays h o (t + s) j = 0 := by
  have h1 := upTo_mono ho (Nat.succ_le_of_lt hij)
  rw [Nat.succ_eq_add_one, upTo_succ] at h1
  rw [pays_eq ho]
  rcases le_total h (t + s + upTo o j) with h2 | h2
  · rw [max_eq_right (by linarith), min_eq_right (ho j)]
  ·
    exfalso
    rw [pays_eq ho, pays_eq ho, max_eq_left (by linarith [ho i]), max_eq_left (by linarith [ho i]),
      min_eq_left (by linarith), min_eq_left (by linarith), sub_self] at hi
    exact lt_irrefl _ hi

end Late

section Several

variable {α : Type*} {A : Finset α} {w v : α → ℝ} {h : ℝ}

open Classical in

noncomputable def surplus (A : Finset α) (w v : α → ℝ) (h T : ℝ) : ℝ := ∑ a ∈ A, if T < v a then w a * (v a - h) else 0

theorem same_sum {ι κ : Type*} {P : Finset ι} {Q : Finset κ} {c : ι → ℝ} {d : κ → ℝ} (e : ∑ i ∈ P, c i = ∑ k ∈ Q, d k) :
    surplus A w v h (∑ i ∈ P, c i) = surplus A w v h (∑ k ∈ Q, d k) := by rw [e]

theorem surplus_le (hw : ∀ a ∈ A, 0 ≤ w a) (T : ℝ) : surplus A w v h T ≤ surplus A w v h h := by
  unfold surplus
  refine sum_le_sum fun a ha => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact mul_nonpos_of_nonneg_of_nonpos (hw a ha) (by linarith)
  · exact mul_nonneg (hw a ha) (by linarith)
  · exact le_rfl

theorem surplus_lt_iff (hw : ∀ a ∈ A, 0 < w a) {T : ℝ} :
    surplus A w v h T < surplus A w v h h ↔ ∃ a ∈ A, (T < v a ∧ v a < h) ∨ (h < v a ∧ v a ≤ T) := by
  constructor
  · intro hlt
    by_contra hn
    push Not at hn
    refine absurd hlt (not_lt.2 (le_of_eq ?_))
    unfold surplus
    refine sum_congr rfl fun a ha => ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hn a ha).2 h1) h2
    · rw [le_antisymm (not_lt.1 h1) ((hn a ha).1 h2), sub_self, mul_zero]
    · rfl
  · rintro ⟨a, ha, hab⟩
    unfold surplus
    refine sum_lt_sum (fun b hb => ?_) ⟨a, ha, ?_⟩
    · have := hw b hb
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact mul_nonpos_of_nonneg_of_nonpos this.le (by linarith)
      · exact mul_nonneg this.le (by linarith)
      · exact le_rfl
    · rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_eq_left h1, ite_eq_right (not_lt.2 h2.le)]
        exact mul_neg_of_pos_of_neg (hw a ha) (by linarith)
      · rw [ite_eq_right (not_lt.2 h2), ite_eq_left h1]
        exact mul_pos (hw a ha) (by linarith)

end Several

section Sanction

variable {ι : Type*} {H : Finset ι} {q p k : ι → ℝ} {F : ℝ}

noncomputable def expected (H : Finset ι) (q p k cr : ι → ℝ) (F : ℝ) : ℝ := F + ∑ i ∈ H, q i * (p i * ((k i - cr i) /
    p i))

theorem expected_payment_eq (hp : ∀ i ∈ H, 0 < p i) (hE : ∑ i ∈ H, q i * k i ≠ 0) :
    expected H q p k (fun i => F * k i / ∑ j ∈ H, q j * k j) F = ∑ i ∈ H, q i * k i := by
  unfold expected
  have e : ∀ i ∈ H, q i * (p i * ((k i - F * k i / ∑ j ∈ H, q j * k j) / p i)) =
      q i * k i - F / (∑ j ∈ H, q j * k j) * (q i * k i) := fun i hi => by
    rw [mul_div_cancel₀ _ (hp i hi).ne']; ring
  rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, div_mul_cancel₀ _ hE]
  ring

theorem part_le (hk : ∀ i ∈ H, 0 ≤ k i) (hE : 0 < ∑ i ∈ H, q i * k i) (hF : F ≤ ∑ i ∈ H, q i * k i) {i : ι} (hi : i ∈
    H) :
    F * k i / ∑ j ∈ H, q j * k j ≤ k i := by
  rw [div_le_iff₀ hE, mul_comm]
  exact mul_le_mul_of_nonneg_left hF (hk i hi)

theorem expected_payment_ge (hp : ∀ i ∈ H, 0 < p i) (hq : ∀ i ∈ H, 0 ≤ q i) (hE : ∑ i ∈ H, q i * k i ≠ 0) :
    ∑ i ∈ H, q i * k i ≤ expected H q p k (fun i => min F (F * k i / ∑ j ∈ H, q j * k j)) F := by
  refine (expected_payment_eq (F := F) hp hE).ge.trans ?_
  unfold expected
  refine add_le_add le_rfl (sum_le_sum fun i hi => ?_)
  rw [mul_div_cancel₀ _ (hp i hi).ne', mul_div_cancel₀ _ (hp i hi).ne']
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (min_le_right _ _) _) (hq i hi)

end Sanction

section Bands

variable {ι κ : Type*} {P : Finset ι} {K : Finset κ} {y : ι → ℝ} {ρ c B : κ → ℝ}

def bandTax (K : Finset κ) (ρ c : κ → ℝ) (y : ℝ) : ℝ := ∑ k ∈ K, ρ k * max (y - c k) 0

theorem bands_add_up (hB : ∀ k ∈ K, ∑ i ∈ P, min (y i) (c k) = min (∑ i ∈ P, y i) (B k)) :
    ∑ i ∈ P, bandTax K ρ c (y i) = bandTax K ρ B (∑ i ∈ P, y i) := by
  unfold bandTax
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have e : ∀ u v : ℝ, max (u - v) 0 = u - min u v := fun u v => by
    rcases le_total u v with h | h
    · rw [max_eq_right (by linarith), min_eq_left h, sub_self]
    · rw [max_eq_left (by linarith), min_eq_right h]
  rw [← mul_sum, sum_congr rfl fun i _ => e (y i) (c k), sum_sub_distrib, hB k hk, e]

theorem left_mono (hρ : ∀ k ∈ K, 0 ≤ ρ k) (h1 : ∑ k ∈ K, ρ k ≤ 1) {u v : ℝ} (huv : u ≤ v) :
    u - bandTax K ρ c u ≤ v - bandTax K ρ c v := by
  have : bandTax K ρ c v - bandTax K ρ c u ≤ ∑ k ∈ K, ρ k * (v - u) := by
    unfold bandTax
    rw [← sum_sub_distrib]
    refine sum_le_sum fun k hk => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (hρ k hk)
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (u - c k) 0]) (by linarith [le_max_right (u - c k) 0])
  rw [← sum_mul] at this
  linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 huv)]

theorem tax_share (hρ : ∀ k ∈ K, 0 ≤ ρ k) (hc : ∀ k ∈ K, 0 ≤ c k) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    v * bandTax K ρ c u ≤ u * bandTax K ρ c v := by
  unfold bandTax
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun k hk => ?_
  have : v * max (u - c k) 0 ≤ u * max (v - c k) 0 := by
    rcases le_total u (c k) with h | h
    · rw [max_eq_right (by linarith), mul_zero]; exact mul_nonneg hu (le_max_right _ _)
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      nlinarith [hc k hk]
  calc v * (ρ k * max (u - c k) 0) = ρ k * (v * max (u - c k) 0) := by ring
    _ ≤ ρ k * (u * max (v - c k) 0) := mul_le_mul_of_nonneg_left this (hρ k hk)
    _ = _ := by ring

theorem bands_weak {w : ι → ℝ} {s : ℝ} (hw : ∀ i ∈ P, 0 ≤ w i) (hy : ∀ i ∈ P, 0 ≤ y i) (hρ : ∀ k ∈ K, 0 ≤ ρ k)
    (h1 : ∑ k ∈ K, ρ k ≤ 1) (hc : ∀ k ∈ K, 0 ≤ c k)
    (hm : ∑ i ∈ P, w i * (s * y i) = ∑ i ∈ P, w i * (y i - bandTax K ρ c (y i))) :
    Weak P w (fun i => y i - bandTax K ρ c (y i)) (fun i => s * y i) := by
  refine ExchangeMoves.exchange_weak hw (fun i hi j hj hgain hloss => ?_) hm.le

  have hij : y i ≤ y j := by
    by_contra hlt
    have h2 := tax_share (K := K) hρ hc (hy j hj) (not_le.1 hlt).le
    have hyi : 0 < y i := (hy j hj).trans_lt (not_le.1 hlt)
    have h3 := mul_lt_mul_of_pos_left hloss hyi
    have h4 := mul_le_mul_of_nonneg_left hgain.le (hy j hj)
    have : y i * (y j - bandTax K ρ c (y j)) < y i * (s * y j) := h3
    have : y j * (s * y i) ≤ y j * (y i - bandTax K ρ c (y i)) := h4
    linarith
  have h5 := left_mono (K := K) (c := c) hρ h1 hij
  exact ⟨hgain.le.trans h5, h5.trans hloss.le⟩

end Bands

theorem quoted_same_tax {T : Finset ℕ} {e a d : ℕ → ℝ} {τ b g : ℝ} :
    ∑ t ∈ T, a t + ∑ t ∈ T, (τ * e t - a t) +
      τ * ((b + ∑ t ∈ T, (e t - a t - d t) + g) - (b + ∑ t ∈ T, (e t - a t - d t))) = τ * (∑ t ∈ T, e t + g) := by
  rw [sum_sub_distrib, ← mul_sum]
  ring

theorem basis_before_tax {T : Finset ℕ} {e a d : ℕ → ℝ} {b g : ℝ} :
    (b + ∑ t ∈ T, (e t - a t - d t) + g) - (b + ∑ t ∈ T, (e t - d t)) = g - ∑ t ∈ T, a t := by
  simp only [sum_sub_distrib]
  ring

end Lex.Accounts
