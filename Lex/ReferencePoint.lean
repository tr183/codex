import Lex.Basic

open Finset

namespace Lex.ReferencePoint

noncomputable def felt (κ r x : ℝ) : ℝ := x - (κ - 1) * max 0 (r - x)

theorem felt_of_le {κ r x : ℝ} (h : r ≤ x) : felt κ r x = x := by
  unfold felt; rw [max_eq_left (by linarith)]; ring

theorem felt_of_ge {κ r x : ℝ} (h : x ≤ r) : felt κ r x = x - (κ - 1) * (r - x) := by
  unfold felt; rw [max_eq_right (by linarith)]

theorem felt_self (κ x : ℝ) : felt κ x x = x := felt_of_le le_rfl

theorem felt_one (r x : ℝ) : felt 1 r x = x := by unfold felt; ring

theorem felt_le {κ r x : ℝ} (hκ : 1 ≤ κ) : felt κ r x ≤ x := by
  unfold felt
  have h1 : 0 ≤ max 0 (r - x) := le_max_left _ _
  nlinarith

theorem felt_mono {κ : ℝ} (hκ : 1 ≤ κ) (r : ℝ) : Monotone (felt κ r) := by
  intro x y hxy
  unfold felt
  have : max 0 (r - y) ≤ max 0 (r - x) := max_le_max le_rfl (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ κ - 1)]

theorem felt_comp_mono {κ : ℝ} (hκ : 1 ≤ κ) (r : ℝ) {g : ℝ → ℝ} (hg : Monotone g) :
    Monotone fun x => felt κ r (g x) := (felt_mono hκ r).comp hg

theorem felt_near_one {κ ε r x : ℝ} (hκ : 1 ≤ κ) (hε : κ ≤ 1 + ε) :
    |felt κ r x - x| ≤ ε * max 0 (r - x) := by
  unfold felt
  have h0 : 0 ≤ max 0 (r - x) := le_max_left _ _
  rw [show x - (κ - 1) * max 0 (r - x) - x = -((κ - 1) * max 0 (r - x)) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg (by linarith) h0)]
  nlinarith

theorem chooser_kink : Chooser fun x : ℝ => x + min x 0 := by
  refine ⟨fun a b h => add_le_add h (min_le_min_right 0 h), ?_⟩
  exact (concaveOn_id convex_univ).add (chooser_min 0).2

variable {ι : Type*} [Fintype ι]

noncomputable def total (φ : ℝ → ℝ) (κ : ℝ) (r a : ι → ℝ) : ℝ := ∑ i, φ (felt κ (r i) (a i))

def swapA : Fin 2 → ℝ := ![0, 1]
def swapB : Fin 2 → ℝ := ![1, 0]

theorem total_swap_self {φ : ℝ → ℝ} (κ : ℝ) : total φ κ swapA swapA = φ 0 + φ 1 := by
  simp [total, swapA, Fin.sum_univ_two, felt_self]

theorem total_swap_other {φ : ℝ → ℝ} (κ : ℝ) : total φ κ swapA swapB = φ 1 + φ (1 - κ) := by
  simp only [total, swapA, swapB, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [felt_of_le (by norm_num : (0 : ℝ) ≤ 1), felt_of_ge (by norm_num : (0 : ℝ) ≤ 1)]
  ring_nf

theorem total_swap_self' {φ : ℝ → ℝ} (κ : ℝ) : total φ κ swapB swapB = φ 1 + φ 0 := by
  simp [total, swapB, Fin.sum_univ_two, felt_self]

theorem total_swap_other' {φ : ℝ → ℝ} (κ : ℝ) : total φ κ swapB swapA = φ (1 - κ) + φ 1 := by
  simp only [total, swapA, swapB, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [felt_of_ge (by norm_num : (0 : ℝ) ≤ 1), felt_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  ring_nf

theorem swap_reverses {φ : ℝ → ℝ} (hφ : StrictMono φ) {κ : ℝ} (hκ : 1 < κ) :
    total φ κ swapA swapB < total φ κ swapA swapA ∧ total φ κ swapB swapA < total φ κ swapB swapB := by
  have h : φ (1 - κ) < φ 0 := hφ (by linarith)
  rw [total_swap_other, total_swap_self, total_swap_other', total_swap_self']
  constructor <;> linarith

theorem swap_tied_at_one (φ : ℝ → ℝ) (r : Fin 2 → ℝ) : total φ 1 r swapA = total φ 1 r swapB := by
  simp [total, felt_one, swapA, swapB, Fin.sum_univ_two, add_comm]

theorem frame_dependent {φ : ℝ → ℝ} (hφ : StrictMono φ) {κ : ℝ} (hκ : 1 < κ) :
    ∃ f f' : Fin 2 → ℝ, total φ κ f swapB < total φ κ f swapA ∧ total φ κ f' swapA < total φ κ f' swapB :=
  ⟨swapA, swapB, swap_reverses hφ hκ⟩

theorem statusQuo_path_dependent {φ : ℝ → ℝ} (hφ : StrictMono φ) {κ : ℝ} (hκ : 1 < κ) :
    (total φ κ swapA swapB < total φ κ swapA swapA) ∧ (total φ κ swapB swapA < total φ κ swapB swapB) :=
  swap_reverses hφ hκ

theorem pe_total (φ : ℝ → ℝ) (κ : ℝ) (a : ι → ℝ) : total φ κ a a = ∑ i, φ (a i) := by
  simp [total, felt_self]

theorem pe_verdict_iff (φ : ℝ → ℝ) (κ : ℝ) (a b r r' : ι → ℝ) :
    total φ κ b b < total φ κ a a ↔ total φ 1 r' b < total φ 1 r a := by
  simp [total, felt_one, felt_self]

theorem pe_frame_free (φ : ℝ → ℝ) (κ : ℝ) (a b : ι → ℝ) (_f _f' : ι → ℝ) :
    (total φ κ b b < total φ κ a a) ↔ (∑ i, φ (b i) < ∑ i, φ (a i)) := by
  rw [pe_total, pe_total]

noncomputable def cfTotal (φ : ℝ → ℝ) (κ : ℝ) (a b : ι → ℝ) : ℝ := total φ κ b a

theorem cf_pair (κ x y : ℝ) : felt κ y x - felt κ x y = κ * (x - y) := by
  rcases le_total y x with h | h
  · rw [felt_of_le h, felt_of_ge h]; ring
  · rw [felt_of_ge h, felt_of_le h]; ring

theorem cf_util_iff {κ : ℝ} (hκ : 0 < κ) (a b : ι → ℝ) :
    cfTotal id κ b a < cfTotal id κ a b ↔ ∑ i, b i < ∑ i, a i := by
  unfold cfTotal total
  simp only [id]
  have h : ∑ i, felt κ (b i) (a i) - ∑ i, felt κ (a i) (b i) = κ * (∑ i, a i - ∑ i, b i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => cf_pair κ (a i) (b i)
  constructor
  · intro hlt
    have : 0 < κ * (∑ i, a i - ∑ i, b i) := by linarith
    have := (pos_iff_pos_of_mul_pos this).mp hκ
    linarith
  · intro hlt
    have : 0 < κ * (∑ i, a i - ∑ i, b i) := mul_pos hκ (by linarith)
    linarith

theorem cf_not_own_condition {κ : ℝ} (hκ : 1 < κ) : felt κ 1 0 ≠ felt κ 0 0 := by
  rw [felt_of_ge (by norm_num), felt_self]
  intro h; nlinarith

def cycA : Fin 3 → ℝ := ![0, 1, 2]
def cycB : Fin 3 → ℝ := ![1, 2, 0]
def cycC : Fin 3 → ℝ := ![2, 0, 1]

noncomputable def kink (x : ℝ) : ℝ := x + min x 0

theorem kink_of_nonneg {x : ℝ} (h : 0 ≤ x) : kink x = x := by unfold kink; rw [min_eq_right h]; ring
theorem kink_of_nonpos {x : ℝ} (h : x ≤ 0) : kink x = 2 * x := by unfold kink; rw [min_eq_left h]; ring

theorem cfTotal_three (a b : Fin 3 → ℝ) :
    cfTotal kink (3 / 2) a b = kink (felt (3/2) (b 0) (a 0)) + kink (felt (3/2) (b 1) (a 1)) +
      kink (felt (3/2) (b 2) (a 2)) := by
  simp [cfTotal, total, Fin.sum_univ_three]

theorem cf_cycle :
    cfTotal kink (3 / 2) cycB cycA < cfTotal kink (3 / 2) cycA cycB ∧
    cfTotal kink (3 / 2) cycC cycB < cfTotal kink (3 / 2) cycB cycC ∧
    cfTotal kink (3 / 2) cycA cycC < cfTotal kink (3 / 2) cycC cycA := by
  simp only [cfTotal_three, cycA, cycB, cycC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  norm_num [felt, kink, max_def, min_def]

theorem cf_cycle_tied_at_one (φ : ℝ → ℝ) (r r' : Fin 3 → ℝ) :
    total φ 1 r cycA = total φ 1 r' cycB ∧ total φ 1 r' cycB = total φ 1 r cycC := by
  simp only [total, felt_one, Fin.sum_univ_three, cycA, cycB, cycC, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  constructor <;> ring

noncomputable def cpe (κ p x y : ℝ) : ℝ :=
  p * (p * felt κ x x + (1 - p) * felt κ y x) + (1 - p) * (p * felt κ x y + (1 - p) * felt κ y y)

theorem cpe_eq (κ p x y : ℝ) : cpe κ p x y = p * x + (1 - p) * y - (κ - 1) * (p * (1 - p)) * |x - y| := by
  unfold cpe
  rw [felt_self, felt_self]
  rcases le_total y x with h | h
  · rw [felt_of_le h, felt_of_ge h, abs_of_nonneg (by linarith)]; ring
  · rw [felt_of_ge h, felt_of_le h, abs_of_nonpos (by linarith)]; ring

theorem cpe_sure (κ x y : ℝ) : cpe κ 1 x y = x := by rw [cpe_eq]; ring

theorem cpe_unit (κ p : ℝ) : cpe κ p 1 0 = p * (1 - (κ - 1) * (1 - p)) := by
  rw [cpe_eq]; norm_num; ring

theorem cpe_dominance_iff {κ p : ℝ} (hp : 0 ≤ p) : cpe κ p 1 0 < 0 ↔ 0 < p ∧ 1 < (κ - 1) * (1 - p) := by
  rw [cpe_unit, mul_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
    · exact ⟨h1, by linarith⟩
    · linarith
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨h1, by linarith⟩

theorem cpe_dominance_fails : cpe (5 / 2) (1 / 4) 1 0 < cpe (5 / 2) 1 0 0 := by
  rw [cpe_unit, cpe_sure]; norm_num

theorem cpe_mono_p {κ p q x y : ℝ} (hκ1 : 1 ≤ κ) (hκ : κ ≤ 2) (hp : 0 ≤ p) (hpq : p ≤ q) (_hq : q ≤ 1)
    (hxy : y ≤ x) : cpe κ p x y ≤ cpe κ q x y := by
  rw [cpe_eq, cpe_eq, abs_of_nonneg (by linarith : 0 ≤ x - y)]
  have e : (q * x + (1 - q) * y - (κ - 1) * (q * (1 - q)) * (x - y)) -
      (p * x + (1 - p) * y - (κ - 1) * (p * (1 - p)) * (x - y)) =
      (q - p) * (x - y) * (1 - (κ - 1) * (1 - p - q)) := by ring
  have h1 : 0 ≤ 1 - (κ - 1) * (1 - p - q) := by nlinarith
  have h2 : 0 ≤ (q - p) * (x - y) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg h2 h1]

theorem cpe_monotone_of_le_two {κ p x y : ℝ} (hκ1 : 1 ≤ κ) (hκ : κ ≤ 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hxy : y ≤ x) : y ≤ cpe κ p x y := by
  have := cpe_mono_p hκ1 hκ le_rfl hp0 hp1 hxy
  rw [cpe_eq] at this; simpa using this

noncomputable def short (α s0 : ℝ) (δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => s0
  | n + 1 => (1 - α) * short α s0 δ n + δ n

theorem adapt_sum (α s0 : ℝ) (δ : ℕ → ℝ) (N : ℕ) :
    α * ∑ t ∈ range N, short α s0 δ t + short α s0 δ N = s0 + ∑ t ∈ range N, δ t := by
  induction N with
  | zero => simp [short]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    show α * (∑ t ∈ range n, short α s0 δ t + short α s0 δ n) + ((1 - α) * short α s0 δ n + δ n) = _
    linear_combination ih

theorem short_nonneg {α s0 : ℝ} {δ : ℕ → ℝ} (hα : α ≤ 1) (hs : 0 ≤ s0) (hδ : ∀ t, 0 ≤ δ t) :
    ∀ n, 0 ≤ short α s0 δ n
  | 0 => hs
  | n + 1 => add_nonneg (mul_nonneg (by linarith) (short_nonneg hα hs hδ n)) (hδ n)

theorem short_after {α s0 : ℝ} {δ : ℕ → ℝ} {K : ℕ} (hK : ∀ t, K ≤ t → δ t = 0) (m : ℕ) :
    short α s0 δ (K + m) = (1 - α) ^ m * short α s0 δ K := by
  induction m with
  | zero => simp
  | succ m ih =>
    show (1 - α) * short α s0 δ (K + m) + δ (K + m) = _
    rw [ih, hK (K + m) (by omega)]; ring

theorem premium_hasSum {α s0 : ℝ} {δ : ℕ → ℝ} {K : ℕ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hs : 0 ≤ s0)
    (hδ : ∀ t, 0 ≤ δ t) (hK : ∀ t, K ≤ t → δ t = 0) :
    HasSum (short α s0 δ) ((s0 + ∑ t ∈ range K, δ t) / α) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (short_nonneg hα1 hs hδ)]
  have hshort : Filter.Tendsto (short α s0 δ) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N => (1 - α) ^ (N - K) * short α s0 δ K) Filter.atTop (nhds 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0:ℝ) ≤ 1 - α)
        (by linarith : 1 - α < 1)).comp (Filter.tendsto_sub_atTop_nat K)).mul_const (short α s0 δ K)
      simpa using this
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop K] with N hN
    have := short_after (α := α) (s0 := s0) hK (N - K)
    rw [Nat.add_sub_cancel' hN] at this
    exact this.symm
  have hsum : ∀ N, K ≤ N → ∑ t ∈ range N, δ t = ∑ t ∈ range K, δ t := by
    intro N hN
    rw [← Finset.sum_range_add_sum_Ico _ hN,
      Finset.sum_eq_zero (fun t ht => hK t (Finset.mem_Ico.mp ht).1), add_zero]
  have h2 : Filter.Tendsto (fun N => (s0 + ∑ t ∈ range K, δ t - short α s0 δ N) / α) Filter.atTop
      (nhds ((s0 + ∑ t ∈ range K, δ t) / α)) := by
    have := ((tendsto_const_nhds (x := s0 + ∑ t ∈ range K, δ t)).sub hshort).div_const α
    simpa using this
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop K] with N hN
  have := adapt_sum α s0 δ N
  rw [hsum N hN] at this
  rw [div_eq_iff hα0.ne']
  linarith

theorem premium_path_free {α s0 s0' : ℝ} {δ δ' : ℕ → ℝ} {K K' : ℕ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hs : 0 ≤ s0) (hs' : 0 ≤ s0') (hδ : ∀ t, 0 ≤ δ t) (hδ' : ∀ t, 0 ≤ δ' t)
    (hK : ∀ t, K ≤ t → δ t = 0) (hK' : ∀ t, K' ≤ t → δ' t = 0)
    (htot : s0 + ∑ t ∈ range K, δ t = s0' + ∑ t ∈ range K', δ' t) :
    ∑' t, short α s0 δ t = ∑' t, short α s0' δ' t := by
  rw [(premium_hasSum hα0 hα1 hs hδ hK).tsum_eq, (premium_hasSum hα0 hα1 hs' hδ' hK').tsum_eq, htot]

noncomputable def val (κ μ H r x : ℝ) : ℝ := H * x - (κ - 1) * μ * max 0 (r - x)

theorem val_self (κ μ H x : ℝ) : val κ μ H x x = H * x := by simp [val]

theorem val_of_le {κ μ H r x : ℝ} (h : r ≤ x) : val κ μ H r x = H * x := by
  unfold val; rw [max_eq_left (by linarith)]; ring

theorem revert_le {κ μ H : ℝ} (hκ : 1 ≤ κ) (hμ : 0 ≤ μ) (r s : ℝ) : val κ μ H r s ≤ val κ μ H s s := by
  rw [val_self]; unfold val
  have : 0 ≤ (κ - 1) * μ * max 0 (r - s) := mul_nonneg (mul_nonneg (by linarith) hμ) (le_max_left _ _)
  linarith

theorem stay_ge {κ μ H : ℝ} (hκ : 1 ≤ κ) (hμ : 0 ≤ μ) {s a r : ℝ} (_hr : min a s ≤ r) (hr' : r ≤ max a s) :
    val κ μ H s a ≤ val κ μ H r a := by
  unfold val
  have hk : 0 ≤ (κ - 1) * μ := mul_nonneg (by linarith) hμ
  suffices h : max 0 (r - a) ≤ max 0 (s - a) by nlinarith [mul_le_mul_of_nonneg_left h hk]
  rcases le_total a s with has | has
  · rw [max_eq_right has] at hr'
    exact max_le_max le_rfl (by linarith)
  · rw [max_eq_left has] at hr'
    rw [max_eq_left (by linarith : r - a ≤ 0)]
    exact le_max_left _ _

theorem gain_from_adapting {κ μ H : ℝ} (hκ : 1 ≤ κ) (hμ : 0 ≤ μ) {s a r : ℝ} (b : ℝ)
    (hr : min a s ≤ r) (hr' : r ≤ max a s) :
    val κ μ H r b - val κ μ H s b ≤ val κ μ H r a - val κ μ H s a := by
  unfold val
  have hk : 0 ≤ (κ - 1) * μ := mul_nonneg (by linarith) hμ
  suffices h : max 0 (s - b) - max 0 (r - b) ≤ max 0 (s - a) - max 0 (r - a) by
    nlinarith [mul_le_mul_of_nonneg_left h hk]
  rcases le_total a s with has | has
  · rw [min_eq_left has] at hr; rw [max_eq_right has] at hr'
    rw [max_eq_right (by linarith : 0 ≤ s - a), max_eq_right (by linarith : 0 ≤ r - a)]
    rcases le_total b r with hb | hb
    · rw [max_eq_right (by linarith : 0 ≤ s - b), max_eq_right (by linarith : 0 ≤ r - b)]; linarith
    · rw [max_eq_left (by linarith : r - b ≤ 0)]
      rcases le_total b s with hb' | hb'
      · rw [max_eq_right (by linarith : 0 ≤ s - b)]; linarith
      · rw [max_eq_left (by linarith : s - b ≤ 0)]; linarith
  · rw [min_eq_right has] at hr; rw [max_eq_left has] at hr'
    rw [max_eq_left (by linarith : s - a ≤ 0), max_eq_left (by linarith : r - a ≤ 0)]
    have := max_le_max (le_refl (0:ℝ)) (by linarith : s - b ≤ r - b)
    linarith

theorem no_reversal {φ : ℝ → ℝ} (hφ : Monotone φ) {κ μ H : ℝ} (hκ : 1 ≤ κ) (hμ : 0 ≤ μ) {s a r : ι → ℝ}
    (hr : ∀ i, min (a i) (s i) ≤ r i) (hr' : ∀ i, r i ≤ max (a i) (s i))
    (hadopt : ∑ i, φ (val κ μ H (s i) (s i)) < ∑ i, φ (val κ μ H (s i) (a i))) :
    ∑ i, φ (val κ μ H (r i) (s i)) < ∑ i, φ (val κ μ H (r i) (a i)) :=
  calc ∑ i, φ (val κ μ H (r i) (s i)) ≤ ∑ i, φ (val κ μ H (s i) (s i)) :=
        Finset.sum_le_sum fun i _ => hφ (revert_le hκ hμ (r i) (s i))
    _ < ∑ i, φ (val κ μ H (s i) (a i)) := hadopt
    _ ≤ ∑ i, φ (val κ μ H (r i) (a i)) := Finset.sum_le_sum fun i _ => hφ (stay_ge hκ hμ (hr i) (hr' i))

theorem no_reversal_third_util {κ μ H : ℝ} (hκ : 1 ≤ κ) (hμ : 0 ≤ μ) {s a b r : ι → ℝ}
    (hr : ∀ i, min (a i) (s i) ≤ r i) (hr' : ∀ i, r i ≤ max (a i) (s i))
    (h : ∑ i, val κ μ H (s i) (b i) < ∑ i, val κ μ H (s i) (a i)) :
    ∑ i, val κ μ H (r i) (b i) < ∑ i, val κ μ H (r i) (a i) := by
  have := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) =>
    gain_from_adapting (H := H) hκ hμ (b i) (hr i) (hr' i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at this
  linarith

theorem no_reversal_third_pareto {κ μ H : ℝ} (hκ : 1 ≤ κ) (hμ : 0 ≤ μ) {s a b r : ℝ}
    (hr : min a s ≤ r) (hr' : r ≤ max a s) (h : val κ μ H s b ≤ val κ μ H s a) :
    val κ μ H r b ≤ val κ μ H r a := by
  have := gain_from_adapting (H := H) hκ hμ b hr hr'
  linarith

theorem val_sub_sum (κ μ H : ℝ) (s a : ι → ℝ) :
    ∑ i, val κ μ H (s i) (a i) - ∑ i, val κ μ H (s i) (s i) =
      H * ∑ i, (a i - s i) - (κ - 1) * μ * ∑ i, max 0 (s i - a i) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [val_self]; unfold val; ring

theorem adopt_iff (κ μ H : ℝ) (s a : ι → ℝ) :
    ∑ i, val κ μ H (s i) (s i) < ∑ i, val κ μ H (s i) (a i) ↔
      (κ - 1) * μ * ∑ i, max 0 (s i - a i) < H * ∑ i, (a i - s i) := by
  have := val_sub_sum κ μ H s a
  constructor <;> intro h <;> linarith

theorem adopt_of_long {κ μ H : ℝ} {s a : ι → ℝ} (hG : 0 < ∑ i, (a i - s i))
    (hH : (κ - 1) * μ * (∑ i, max 0 (s i - a i)) / (∑ i, (a i - s i)) < H) :
    ∑ i, val κ μ H (s i) (s i) < ∑ i, val κ μ H (s i) (a i) := by
  rw [adopt_iff]
  have := (div_lt_iff₀ hG).mp hH
  linarith

noncomputable def kappaEff (κ μ H : ℝ) : ℝ := 1 + (κ - 1) * μ / H

theorem val_loss_eq {κ μ H : ℝ} (hH : 0 < H) (s : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    val κ μ H s (s - ℓ) = H * s - kappaEff κ μ H * (H * ℓ) := by
  unfold val kappaEff
  rw [max_eq_right (by linarith : 0 ≤ s - (s - ℓ))]
  field_simp
  ring

theorem val_gain_eq (κ μ H s : ℝ) {g : ℝ} (hg : 0 ≤ g) : val κ μ H s (s + g) = H * s + H * g := by
  rw [val_of_le (by linarith)]; ring

theorem one_le_kappaEff {κ μ H : ℝ} (hκ : 1 ≤ κ) (hμ : 0 ≤ μ) (hH : 0 < H) : 1 ≤ kappaEff κ μ H := by
  unfold kappaEff
  have : 0 ≤ (κ - 1) * μ / H := div_nonneg (mul_nonneg (by linarith) hμ) hH.le
  linarith

theorem kappaEff_le {κ μ H : ℝ} (hκ : 1 ≤ κ) (hμH : μ ≤ H) (hH : 0 < H) : kappaEff κ μ H ≤ κ := by
  unfold kappaEff
  have : (κ - 1) * μ / H ≤ κ - 1 := by
    rw [div_le_iff₀ hH]; nlinarith
  linarith

theorem kappaEff_le_of_long {κ μ H ε : ℝ} (hε : 0 < ε) (hH : 0 < H) (hlong : (κ - 1) * μ / ε ≤ H) :
    kappaEff κ μ H ≤ 1 + ε := by
  unfold kappaEff
  rw [div_le_iff₀ hε] at hlong
  have : (κ - 1) * μ / H ≤ ε := by rw [div_le_iff₀ hH]; linarith
  linarith

theorem kappaEff_example : kappaEff (5 / 2) 2 20 = 23 / 20 := by unfold kappaEff; norm_num

noncomputable def gfLA (N : ℕ) (h μ : ℝ) (c : ℕ → ℝ) (T : ℕ) : ℝ :=
  (T : ℝ) * h + ∑ t ∈ Ico T N, c t + if T < N then μ * c T else 0

theorem gfLA_step {N T : ℕ} (hT : T + 1 < N) (h μ : ℝ) (c : ℕ → ℝ) :
    gfLA N h μ c (T + 1) - gfLA N h μ c T = (h - c T) + μ * (c (T + 1) - c T) := by
  unfold gfLA
  have hT' : T < N := by omega
  simp only [hT, hT', ↓reduceIte]
  rw [Finset.sum_eq_sum_Ico_succ_bot hT']
  push_cast; ring

theorem gfLA_later_iff {N T : ℕ} (hT : T + 1 < N) (h μ : ℝ) (c : ℕ → ℝ) :
    gfLA N h μ c (T + 1) < gfLA N h μ c T ↔ h - c T < μ * (c T - c (T + 1)) := by
  have e := gfLA_step hT h μ c
  have e2 : μ * (c T - c (T + 1)) = -(μ * (c (T + 1) - c T)) := by ring
  constructor <;> intro hh <;> linarith

theorem gfLA_last (N : ℕ) (h μ : ℝ) (c : ℕ → ℝ) : gfLA N h μ c N = N * h := by
  simp [gfLA]

theorem gfLA_const {N T : ℕ} (hT : T < N) (h μ c0 : ℝ) :
    gfLA N h μ (fun _ => c0) T = T * h + ((N : ℝ) - T) * c0 + μ * c0 := by
  unfold gfLA
  simp only [hT, ↓reduceIte]
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hT.le]

theorem gfLA_const_first_le {N T : ℕ} (hT : T < N) {h c0 : ℝ} (μ : ℝ) (hc : c0 ≤ h) :
    gfLA N h μ (fun _ => c0) 0 ≤ gfLA N h μ (fun _ => c0) T := by
  rw [gfLA_const (by omega), gfLA_const hT]
  have : (0:ℝ) ≤ T := Nat.cast_nonneg T
  push_cast
  nlinarith

theorem gfLA_permanent_iff {N : ℕ} (hN : 0 < N) (h μ c0 : ℝ) :
    gfLA N h μ (fun _ => c0) N < gfLA N h μ (fun _ => c0) 0 ↔ (N : ℝ) * (h - c0) < μ * c0 := by
  rw [gfLA_last, gfLA_const hN]
  push_cast
  constructor <;> intro hh <;> nlinarith

end Lex.ReferencePoint
