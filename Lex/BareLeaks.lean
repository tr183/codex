import Lex.BareHazard

open Finset Filter Topology

namespace Lex.BareLeaks

open Contract Catastrophe LongRun BareHazard

variable {W : World} {C : Contract W} {E : C.State → W.Being → Prop} {ε : ℕ → ℝ}

def Fresh (C : Contract W) (E : C.State → W.Being → Prop) (ε : ℕ → ℝ) : Prop :=
  ∀ b, Contract.mass C - chanceOf C E b ≤ survival ε (W.gen b) * Contract.mass C

theorem late_chance (h0 : ∀ k, 0 ≤ ε k) (h1 : ∀ k, ε k ≤ 1) (hns : ¬ Summable ε) (hb : Fresh C E ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, ∀ b, N ≤ W.gen b → (1 - δ) * Contract.mass C ≤ chanceOf C E b := by
  have hM : 0 ≤ Contract.mass C := Finset.sum_nonneg fun s _ => (C.prob_pos s).le
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((survival_tendsto_zero h0 h1 hns).eventually (gt_mem_nhds hδ))
  refine ⟨N, fun b hN' => ?_⟩
  have := mul_le_mul_of_nonneg_right (hN _ hN').le hM
  linarith [hb b]

theorem average_of_late (hF : C.Continues) {q r : ℝ} (hr : r < q) {N : ℕ}
    (hN : ∀ b, N ≤ W.gen b → q * Contract.mass C ≤ chanceOf C E b) (hMpos : 0 < Contract.mass C) :
    ∀ᶠ T in atTop, r * weight C T < struck C E T := by
  classical
  have hW : Tendsto (fun T => (q - r) * ∑ b ∈ W.upto T, C.chance b) atTop atTop :=
    Tendsto.const_mul_atTop (sub_pos.2 hr) hF
  have hch : ∀ b, 0 ≤ chanceOf C E b := fun b => by
    unfold BareHazard.chanceOf
    refine Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le ?_
    split_ifs <;> norm_num
  filter_upwards [hW.eventually_gt_atTop (|q| * ∑ b ∈ W.upto N, C.chance b), eventually_ge_atTop N] with T hT hNT
  have hsub : W.upto N ⊆ W.upto T := fun b hb => W.mem_upto.2 ((W.mem_upto.1 hb).trans hNT)
  have hq : -(|q| * ∑ b ∈ W.upto N, C.chance b) * Contract.mass C ≤ ∑ b ∈ W.upto T,
      C.chance b * (chanceOf C E b - q * Contract.mass C) := by
    rw [← Finset.sum_sdiff hsub]
    have h1 : 0 ≤ ∑ b ∈ W.upto T \ W.upto N, C.chance b * (chanceOf C E b - q * Contract.mass C) := by
      refine Finset.sum_nonneg fun b hb => mul_nonneg (C.chance_pos b).le ?_
      rw [Finset.mem_sdiff, W.mem_upto, W.mem_upto] at hb
      linarith [hN b (by omega)]
    have h2 : ∑ b ∈ W.upto N, C.chance b * (-(|q| * Contract.mass C)) ≤
        ∑ b ∈ W.upto N, C.chance b * (chanceOf C E b - q * Contract.mass C) := by
      refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
      nlinarith [hch b, mul_le_mul_of_nonneg_right (le_abs_self q) hMpos.le]
    rw [← Finset.sum_mul] at h2
    nlinarith
  have e : ∑ b ∈ W.upto T, C.chance b * (chanceOf C E b - q * Contract.mass C) =
      struck C E T - q * weight C T := by
    rw [struck_eq, weight_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have ew : weight C T = (∑ b ∈ W.upto T, C.chance b) * Contract.mass C := by rw [weight_eq, Finset.sum_mul]
  rw [e] at hq
  have := mul_lt_mul_of_pos_right hT hMpos
  rw [ew] at hq ⊢
  nlinarith

theorem condition_of_fresh (h0 : ∀ k, 0 ≤ ε k) (h1 : ∀ k, ε k ≤ 1) (hns : ¬ Summable ε) (hb : Fresh C E ε)
    (hF : C.Continues) (hM : 0 < Contract.mass C) {a c : ℝ} (ha : 0 ≤ a) (hac : a < c) :
    ∀ᶠ T in atTop, a * weight C T < c * struck C E T := by
  have hc : 0 < c := ha.trans_lt hac
  have hδ : 0 < (1 - a / c) / 2 := by
    have : a / c < 1 := (div_lt_one hc).2 hac
    linarith
  obtain ⟨N, hN⟩ := late_chance h0 h1 hns hb hδ
  filter_upwards [average_of_late (r := a / c) hF (by linarith) hN hM] with T hT
  have := mul_lt_mul_of_pos_left hT hc
  have e : c * (a / c * weight C T) = a * weight C T := by field_simp
  linarith

theorem condition_of_floor (h0 : ∀ k, 0 ≤ ε k) (h1 : ∀ k, ε k ≤ 1) {σ : ℝ} (hσ : 0 < σ) {n₀ : ℕ} (h : ∀ k, n₀ ≤ k → σ ≤ ε k)
    (hb : Fresh C E ε) (hF : C.Continues) (hM : 0 < Contract.mass C) {a c : ℝ} (ha : 0 ≤ a) (hac : a < c) :
    ∀ᶠ T in atTop, a * weight C T < c * struck C E T :=
  condition_of_fresh h0 h1 (not_summable_of_eventually_ge hσ h) hb hF hM ha hac

theorem fresh_of_hazard (Z : Hazard C) (hL : FreshLeaks Z ε) : Fresh C (fun s b => Z.after s b = true) ε := fun b => by
  have hM : 0 ≤ Contract.mass C := Finset.sum_nonneg fun s _ => (C.prob_pos s).le
  have h1 : chanceOf C (fun s b => Z.after s b = true) b = Z.q (W.gen b) * Contract.mass C := by
    unfold BareHazard.chanceOf Contract.mass
    rw [← Z.uniform b, Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_right (hL.bound (W.gen b)) hM]

theorem struck_le_weight (T : ℕ) : struck C E T ≤ weight C T := by
  unfold struck weight
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => ?_
  have h0 := (C.weight_pos s b).le
  split_ifs
  · simp
  · simpa using h0

theorem share_iff : (∀ δ : ℝ, 0 < δ → ∀ᶠ T in atTop, (1 - δ) * weight C T ≤ struck C E T) ↔
    ∀ V H : ℝ, 0 < V → V < H → ∀ᶠ T in atTop, V * weight C T ≤ H * struck C E T := by
  constructor
  · intro h V H hV hVH
    have hH : 0 < H := hV.trans hVH
    filter_upwards [h (1 - V / H) (by have := (div_lt_one hH).2 hVH; linarith)] with T hT
    have := mul_le_mul_of_nonneg_left hT hH.le
    have e : H * ((1 - (1 - V / H)) * weight C T) = V * weight C T := by field_simp; ring
    linarith
  · intro h δ hδ
    rcases lt_or_ge δ 1 with h1 | h1
    · filter_upwards [h (1 - δ) 1 (by linarith) (by linarith)] with T hT
      linarith
    · have hs : ∀ T, 0 ≤ struck C E T := fun T => by
        unfold struck
        refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun b _ => mul_nonneg (C.weight_pos s b).le ?_
        split_ifs <;> norm_num
      refine Eventually.of_forall fun T => ?_
      have hw : 0 ≤ weight C T := (hs T).trans (struck_le_weight T)
      nlinarith [hs T]

theorem leaks_iff (h0 : ∀ k, 0 ≤ ε k) (h1 : ∀ k, ε k < 1) (hb : Fresh C E ε) {κ : ℝ} (hκ : 0 < κ)
    (hlow : ∀ b, κ * survival ε (W.gen b) * Contract.mass C ≤ Contract.mass C - chanceOf C E b) (hF : C.Continues)
    (hM : 0 < Contract.mass C) :
    ¬ Summable ε ↔ ∀ V H : ℝ, 0 < V → V < H → ∀ᶠ T in atTop, V * weight C T ≤ H * struck C E T := by
  constructor
  · intro hns V H hV hVH
    exact (condition_of_fresh h0 (fun k => (h1 k).le) hns hb hF hM hV.le hVH).mono fun _ h => h.le
  · intro h hs
    obtain ⟨δ, hδ, hbd⟩ := survival_bounded_below h0 h1 hs
    have hη : 0 < min (κ * δ) 1 := lt_min (mul_pos hκ hδ) one_pos
    have hη1 : min (κ * δ) 1 ≤ 1 := min_le_right _ _
    have hQ : ∀ b, chanceOf C E b ≤ (1 - min (κ * δ) 1) * Contract.mass C := fun b => by
      have h2 := mul_le_mul_of_nonneg_left (hbd (W.gen b)) hκ.le
      have h3 := mul_le_mul_of_nonneg_right ((min_le_left (κ * δ) 1).trans h2) hM.le
      linarith [hlow b]
    have hW : ∀ᶠ T in atTop, 0 < weight C T := by
      filter_upwards [(show Tendsto (fun T => ∑ b ∈ W.upto T, C.chance b) atTop atTop from hF).eventually_gt_atTop 0]
        with T hT
      rw [weight_eq, ← Finset.sum_mul]
      exact mul_pos hT hM
    obtain ⟨T, hT, hwT⟩ := ((h (1 - min (κ * δ) 1 / 2) 1 (by linarith) (by linarith)).and hW).exists
    have := struck_le_of_chance hQ T
    nlinarith

theorem chance_le_sum (h0 : ∀ k, 0 ≤ ε k) (hs : Summable ε)
    (hb : ∀ b, chanceOf C E b ≤ (∑ k ∈ range (W.gen b + 1), ε k) * Contract.mass C) (b : W.Being) :
    chanceOf C E b ≤ (∑' k, ε k) * Contract.mass C := by
  have hM : 0 ≤ Contract.mass C := Finset.sum_nonneg fun s _ => (C.prob_pos s).le
  exact (hb b).trans (mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ fun k _ => h0 k) hM)

theorem struck_le_sum (h0 : ∀ k, 0 ≤ ε k) (hs : Summable ε)
    (hb : ∀ b, chanceOf C E b ≤ (∑ k ∈ range (W.gen b + 1), ε k) * Contract.mass C) (T : ℕ) :
    struck C E T ≤ (∑' k, ε k) * weight C T := struck_le_of_chance (chance_le_sum h0 hs hb) T

theorem cap_rank_same {x y : C.Law} {gx wx gy wy : ℝ} (hx : TwoLevels C x E gx wx) (hy : TwoLevels C y E gy wy) {T T' : ℕ}
    (hT : 0 < weight C T) (hT' : 0 < weight C T') (hsame : struck C E T * weight C T' = struck C E T' * weight C T)
    (φ : ℝ → ℝ) : C.value T φ x ≤ C.value T φ y ↔ C.value T' φ x ≤ C.value T' φ y := by
  rw [value_two hx T φ, value_two hy T φ, value_two hx T' φ, value_two hy T' φ]
  have key : (weight C T * φ gy - struck C E T * (φ gy - φ wy) - (weight C T * φ gx - struck C E T * (φ gx - φ wx))) *
      weight C T' = (weight C T' * φ gy - struck C E T' * (φ gy - φ wy) -
        (weight C T' * φ gx - struck C E T' * (φ gx - φ wx))) * weight C T := by
    linear_combination (φ gx - φ wx - (φ gy - φ wy)) * hsame
  constructor
  · intro h
    have h1 := mul_nonneg (sub_nonneg.2 h) hT'.le
    rw [key] at h1
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h1 hT)
  · intro h
    have h1 := mul_nonneg (sub_nonneg.2 h) hT.le
    rw [← key] at h1
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h1 hT')

theorem same_of_equal {p : ℝ} (h : ∀ b, chanceOf C E b = p * Contract.mass C) (T T' : ℕ) :
    struck C E T * weight C T' = struck C E T' * weight C T := by
  have e : ∀ T, struck C E T = p * weight C T := fun T => by
    rw [struck_eq, weight_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [h b]; ring
  rw [e T, e T']
  ring

theorem cap_at_iff {l l' : C.Law} {gx wx gy wy : ℝ} (hx : TwoLevels C l E gx wx) (hy : TwoLevels C l' E gy wy) (hw : wx ≤ wy)
    (hyh : wy ≤ gy) (hg : gy ≤ gx) (T : ℕ) : (∀ φ, Chooser φ → C.value T φ l ≤ C.value T φ l') ↔
      (gx - gy) * weight C T ≤ ((gx - wx) - (gy - wy)) * struck C E T := by
  rw [prefers_at_iff_of_inside hx (fun s b => ?_), value_two hx, value_two hy]
  · simp only [id]
    constructor <;> intro hh <;> linarith
  · by_cases hE : E s b
    · rw [(hy s b).1 hE]; exact ⟨hw, hyh.trans hg⟩
    · rw [(hy s b).2 hE]; exact ⟨hw.trans hyh, hg⟩

theorem least_cap_at {grid : Finset ℝ} {law : ℝ → C.Law} {gain harm : ℝ → ℝ} {m : ℝ} (hm : m ∈ grid)
    (hgives : ∀ x ∈ grid, TwoLevels C (law x) E (gain x) (gain x - harm x)) (hharm : 0 ≤ harm m) (T : ℕ)
    (hworse : ∀ x ∈ grid, x ≠ m → gain x - harm x ≤ gain m - harm m) (hgain : ∀ x ∈ grid, gain m ≤ gain x)
    (hshare : ∀ x ∈ grid, x ≠ m → (gain x - gain m) * weight C T < (harm x - harm m) * struck C E T) {x : ℝ}
    (hx : x ∈ grid) (hne : x ≠ m) :
    (∀ φ, Chooser φ → C.value T φ (law x) ≤ C.value T φ (law m)) ∧ C.value T id (law x) < C.value T id (law m) := by
  have h := hshare x hx hne
  refine ⟨(cap_at_iff (hgives x hx) (hgives m hm) (hworse x hx hne) (by linarith) (hgain x hx) T).2 (by linarith), ?_⟩
  rw [value_two (hgives x hx) T id, value_two (hgives m hm) T id]
  simp only [id]
  linarith

namespace Models

open LongRun.Models

def unevenE (s : Fin 2 × Fin 2) (b : ℕ × Fin 2) : Prop := 1 ≤ b.1 ∨ (s.2 = 1 ∧ b.2 = 0)

def W0 (b : ℕ × Fin 2) : ℕ := b.1

noncomputable def εU (k : ℕ) : ℝ := if k = 0 then 0 else 1 / 2

theorem mass_CR : Contract.mass CR = 1 := sum_quarter

theorem uneven_chance (b : ℕ × Fin 2) :
    BareHazard.chanceOf CR unevenE b = if 1 ≤ b.1 then 1 else if b.2 = 0 then 1 / 2 else 0 := by
  obtain ⟨n, i⟩ := b
  have e : ∀ s : Fin 2 × Fin 2, CR.prob s = 1 / 4 := fun _ => rfl
  have hs : CR.states = Finset.univ := rfl
  unfold BareHazard.chanceOf unevenE
  rw [hs]
  by_cases h : 1 ≤ n
  · simp only [h, true_or, ite_true, mul_one]
    exact sum_quarter
  · simp only [h, false_or, ite_false, e]
    change ∑ s : Fin 2 × Fin 2, _ = _
    fin_cases i <;> norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]

example : BareHazard.chanceOf CR unevenE (0, 0) = 1 / 2 ∧ BareHazard.chanceOf CR unevenE (0, 1) = 0 := by
  rw [uneven_chance, uneven_chance]; norm_num

theorem εU_mem (k : ℕ) : 0 ≤ εU k ∧ εU k ≤ 1 := by unfold εU; split_ifs <;> norm_num

theorem uneven_fresh : Fresh CR unevenE εU := fun b => by
  rw [mass_CR, uneven_chance]
  by_cases h : 1 ≤ b.1
  · simp only [h, ite_true, sub_self, mul_one]
    exact survival_nonneg (fun k => (εU_mem k).2) _
  · have h0 : W0 b = 0 := by unfold W0; omega
    show (1 : ℝ) - _ ≤ survival εU (W0 b) * 1
    rw [h0]
    have : survival εU 0 = 1 := by simp [survival, εU]
    rw [this, ite_eq_right h]
    split_ifs <;> norm_num

example : ∀ᶠ T in atTop, (3 : ℝ) * weight CR T < 4 * struck CR unevenE T :=
  condition_of_floor (fun k => (εU_mem k).1) (fun k => (εU_mem k).2) (σ := 1 / 2) (by norm_num) (n₀ := 1)
    (fun k hk => by unfold εU; rw [ite_eq_right (by omega)]) uneven_fresh (continues_endless _ _ _) (by rw [mass_CR]; norm_num)
    (by norm_num) (by norm_num)

open BareHazard.Models in

example (φ : ℝ → ℝ) (hφ : Chooser φ) (T : ℕ) : capM.value T φ false ≤ capM.value T φ true :=
  (cap_at_iff (E := hit) (gx := 10) (wx := 0) (gy := 9) (wy := 5)
    (fun _ _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩)
    (fun _ _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩) (by norm_num) (by norm_num) (by norm_num) T).2
    (by rw [(cap_weights T).1, (cap_weights T).2]; norm_num) φ hφ

end Models

end Lex.BareLeaks
