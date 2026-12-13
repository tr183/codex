/-
Lex.Review5: two defects found by an outside review, and the corrected results.

1. **Penal orders carry the conviction's stigma** (Courts Article K40(7); `CourtsGaps.penalInnocent`,
   `CourtsGaps.penal_safe_iff`). A penal order that stands unanswered is a conviction, so it carries the conviction's
   stigma `σ ≥ 0` as well as the sanction `P`; at trial an innocent is convicted with chance `e` and then bears
   `S + σ`. The corrected test is the old one with sanction `P + σ` and sentence `S + σ`:
   - `penal_stigma_safe_iff`: the order never leaves a risk-neutral innocent worse off than trial, whatever the
     chance `ν` of not answering, exactly when `P + σ ≤ e (S + σ)`; `penal_stigma_safe_iff_at` for one `ν ∈ (0, 1]`
     with a cost of objecting `c ≥ 0`, and `penal_stigma_hurts` above the cap;
   - `penal_stigma_none`: where `(1 − e) σ > e S`, no sanction `P ≥ 0` is safe: the stigma alone exceeds the expected
     burden of trial, so an order that can go unanswered is never safe for the innocent;
   - `penal_counter`: the reviewer's instance `e = 1/20`, `S = 100`, `σ = 40`, `c = 2`, `ν = 1/5`, `P = 5`: the
     innocent's expected loss under the order is `81/5`, above `9`, the expected loss at trial with its cost
     (and above `7`, without it).
   - `plea_bound_nonpos`: where the cost of trial is at least `(1 − e) S`, the bound of
     `CounterCourts.plea_cap_with_cost_iff` is at most `0`, so no discount `δ ∈ (0, 1]` keeps a risk-neutral innocent
     from pleading.

2. **Child support with several parents** (Civil Article V162; `Family.child_support`). The single-parent premise
   "the parent ends no lower than the unsupported child" is too weak once several parents pay.
   - `child_support_many`: `m` paying parents `p i` give one child `c` the transfers `t i ≥ 0`, every paying parent
     ends no lower than the child ends with ALL the support (`W_{p i} − t i ≥ W_c + ∑ t`), no one else is worse off,
     and the parents have the child's chance. Then every chooser weakly prefers support to none, and where some
     `t i` is positive in some state the cautious chooser `min(·, θ)` strictly. The proof factors the support into
     `m` successive transfers (`stage`), each from one parent to the child and none reversing their ranks
     (`shift_valueP_le`, the profile form of the weak `transfer_superior`; `shift_valueP_lt` for the strict step).
   - `pre_support_floor_fails`: the reviewer's counterexample to the old premise: two parents at 60, the child at
     0, each paying 50 (each ends at 10 ≥ 0, the child's level without support). The chooser `min(·, 60)` prefers no
     support (120 against 80), so support is not weakly preferred by every chooser.
   - `single_overshoot`: one parent at 60, the child at 0: support 30 is weakly preferred by every chooser to
     support 50 (and strictly by `min(·, 30)`), though support 50 meets the old premise.
-/
import Lex.CourtsGaps
import Lex.CounterCourts
import Lex.Freedom
import Lex.Application

open Finset Filter

namespace Review5

open Lex

/-! ## 1. Penal orders with stigma -/

section Penal

open Lex.CourtsGaps

/-- **The corrected cap, whatever the chance of not answering.** With the stigma `σ` added to the order's sanction
`P` and to the trial sentence `S`, the order leaves a risk-neutral innocent no worse off than trial for every chance
`ν ∈ [0, 1]` that it goes unanswered exactly when `P + σ ≤ e (S + σ)`. -/
theorem penal_stigma_safe_iff {P σ e S c : ℝ} :
    (∀ ν : ℝ, 0 ≤ ν → ν ≤ 1 → penalInnocent ν (P + σ) e (S + σ) c ≤ e * (S + σ)) ↔ P + σ ≤ e * (S + σ) := by
  constructor
  · intro h
    have h1 := h 1 zero_le_one le_rfl
    unfold penalInnocent at h1
    linarith
  · intro h ν _ hν1
    exact penal_capped_safe hν1 h

/-- **The corrected cap at one chance of not answering** (an instance of `CourtsGaps.penal_safe_iff` with sanction
`P + σ` and sentence `S + σ`): where some orders go unanswered (`0 < ν ≤ 1`) and objecting costs `c ≥ 0`. -/
theorem penal_stigma_safe_iff_at {ν P σ e S c : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hc : 0 ≤ c) :
    penalInnocent ν (P + σ) e (S + σ) c ≤ e * (S + σ) ↔ P + σ ≤ e * (S + σ) :=
  penal_safe_iff hν0 hν1 hc

/-- **Above the corrected cap the order hurts the innocent** (an instance of `CourtsGaps.penal_uncapped_hurts`). -/
theorem penal_stigma_hurts {ν P σ e S c : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hc : 0 ≤ c)
    (hP : e * (S + σ) < P + σ) : e * (S + σ) < penalInnocent ν (P + σ) e (S + σ) c :=
  penal_uncapped_hurts hν0 hν1 hc hP

/-- **Where the stigma outweighs trial, no penal order is safe.** If `(1 − e) σ > e S`, then for every sanction
`P ≥ 0`, every chance `ν ∈ (0, 1]` of not answering and every cost `c ≥ 0` of objecting, the order leaves the
innocent worse off than trial. -/
theorem penal_stigma_none {ν σ e S c : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hc : 0 ≤ c)
    (hσ : e * S < (1 - e) * σ) : ∀ P : ℝ, 0 ≤ P → e * (S + σ) < penalInnocent ν (P + σ) e (S + σ) c := by
  intro P hP
  exact penal_stigma_hurts hν0 hν1 hc (by nlinarith)

/-- And so no `P ≥ 0` meets the corrected cap. -/
theorem penal_stigma_none_cap {σ e S : ℝ} (hσ : e * S < (1 - e) * σ) :
    ∀ P : ℝ, 0 ≤ P → ¬ P + σ ≤ e * (S + σ) := by
  intro P hP h
  nlinarith

/-- **The reviewer's instance.** `e = 1/20`, `S = 100`, `σ = 40`, `c = 2`, `ν = 1/5`, `P = 5`: the innocent's
expected loss under the order is `81/5`; at trial it is `e (S + σ) = 7`, or `9` with the cost of attending. -/
theorem penal_counter :
    penalInnocent (1 / 5) (5 + 40) (1 / 20) (100 + 40) 2 = 81 / 5 ∧
      (1 / 20 : ℝ) * (100 + 40) = 7 ∧ (1 / 20 : ℝ) * (100 + 40) + 2 = 9 ∧ (9 : ℝ) < 81 / 5 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  unfold penalInnocent
  rw [min_eq_right (by norm_num)]
  norm_num

/-- The instance violates the corrected cap (`45 > 7`) and meets the old one (`5 ≤ 5`, with `e S = 5`), and
`(1 − e) σ = 38 > 5 = e S`: no sanction would be safe. -/
theorem penal_counter_caps :
    ¬ ((5 : ℝ) + 40 ≤ 1 / 20 * (100 + 40)) ∧ (5 : ℝ) ≤ 1 / 20 * 100 ∧ (1 / 20 : ℝ) * 100 < (1 - 1 / 20) * 40 := by
  norm_num

end Penal

section Plea

open Lex.CounterCourts

/-- **Where trial costs the innocent at least `(1 − e) S`, no plea discount keeps it out** (from
`CounterCourts.plea_cap_with_cost_iff`: the bound `1 − e − c / S` is then at most `0`). -/
theorem plea_bound_nonpos {e S c : ℝ} (hS : 0 < S) (hc : (1 - e) * S ≤ c) :
    1 - e - c / S ≤ 0 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → PleadsC ((1 - δ) * S) e S c := by
  have hb : 1 - e - c / S ≤ 0 := by
    have : 1 - e ≤ c / S := by rw [le_div_iff₀ hS]; exact hc
    linarith
  refine ⟨hb, fun δ hδ _ => ?_⟩
  by_contra h
  have := (plea_cap_with_cost_iff hS).1 h
  linarith

end Plea

/-! ## 2. Child support with several parents -/

section Support

open Contract (valueP)

variable {W : World} {C : Contract W}

open Classical in
/-- The profile `w` with the amount `τ` moved from `x` to `y` in every state. -/
noncomputable def shift (w : C.State → W.Being → ℝ) (x y : W.Being) (τ : C.State → ℝ) : C.State → W.Being → ℝ :=
  fun s b => if b = x then w s b - τ s else if b = y then w s b + τ s else w s b

theorem shift_x {w : C.State → W.Being → ℝ} {x y : W.Being} {τ : C.State → ℝ} (s : C.State) :
    shift w x y τ s x = w s x - τ s := by simp [shift]

theorem shift_y {w : C.State → W.Being → ℝ} {x y : W.Being} {τ : C.State → ℝ} (hxy : x ≠ y) (s : C.State) :
    shift w x y τ s y = w s y + τ s := by simp [shift, hxy.symm]

theorem shift_other {w : C.State → W.Being → ℝ} {x y : W.Being} {τ : C.State → ℝ} {b : W.Being} (hbx : b ≠ x)
    (hby : b ≠ y) (s : C.State) : shift w x y τ s b = w s b := by simp [shift, hbx, hby]

/-- **A transfer that does not reverse ranks, on profiles (every chooser, weakly).** The profile form of the weak
`transfer_superior`: `x` and `y` of equal chance, `x` gives `y` the amount `τ ≥ 0` and ends no lower than `y` was. -/
theorem shift_valueP_le {w : C.State → W.Being → ℝ} {x y : W.Being} {τ : C.State → ℝ} (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) (hτ : ∀ s, 0 ≤ τ s) (hm : ∀ s, w s y ≤ w s x - τ s)
    {φ : ℝ → ℝ} (hφ : Chooser φ) {T : ℕ} (hx : x ∈ W.upto T) (hy : y ∈ W.upto T) :
    valueP C T φ w ≤ valueP C T φ (shift w x y τ) := by
  classical
  unfold Contract.valueP
  refine Finset.sum_le_sum fun s _ => ?_
  refine Contract.sum_pair_le hx hy hxy (fun b => C.prob s * C.chance b) (fun b => φ (w s b))
    (fun b => φ (shift w x y τ s b)) (fun b => (Contract.weight_pos s b).le) (by simp only [hch]) ?_
    (fun b _ hbx hby => le_of_eq (by rw [shift_other hbx hby]))
  show φ (w s x) + φ (w s y) ≤ φ (shift w x y τ s x) + φ (shift w x y τ s y)
  rw [shift_x, shift_y hxy]
  have := Contract.spread_le hφ (a := w s x - τ s) (b := w s y + τ s) (a' := w s y) (b' := w s x) (hm s)
    (by linarith [hτ s]) (by linarith)
  linarith

/-- **The strict step.** If in the state `s₀` the transfer is positive and `x` ends at least at `y`'s new level
`θ`, the cautious chooser `min(·, θ)` strictly prefers the transfer. -/
theorem shift_valueP_lt {w : C.State → W.Being → ℝ} {x y : W.Being} {τ : C.State → ℝ} (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) (hτ : ∀ s, 0 ≤ τ s) (hm : ∀ s, w s y ≤ w s x - τ s) {s₀ : C.State}
    (hpos : 0 < τ s₀) (hle : w s₀ y + τ s₀ ≤ w s₀ x - τ s₀) {T : ℕ} (hx : x ∈ W.upto T) (hy : y ∈ W.upto T) :
    valueP C T (fun z => min z (w s₀ y + τ s₀)) w < valueP C T (fun z => min z (w s₀ y + τ s₀)) (shift w x y τ) := by
  classical
  set θ := w s₀ y + τ s₀ with hθ
  have hφ := chooser_min θ
  unfold Contract.valueP
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · refine Contract.sum_pair_le hx hy hxy (fun b => C.prob s * C.chance b) (fun b => min (w s b) θ)
      (fun b => min (shift w x y τ s b) θ) (fun b => (Contract.weight_pos s b).le) (by simp only [hch]) ?_
      (fun b _ hbx hby => le_of_eq (by rw [shift_other hbx hby]))
    show min (w s x) θ + min (w s y) θ ≤ min (shift w x y τ s x) θ + min (shift w x y τ s y) θ
    rw [shift_x, shift_y hxy]
    have := Contract.spread_le hφ (a := w s x - τ s) (b := w s y + τ s) (a' := w s y) (b' := w s x) (hm s)
      (by linarith [hτ s]) (by linarith)
    linarith
  · refine Contract.sum_pair_lt hx hy hxy (fun b => C.prob s₀ * C.chance b) (fun b => min (w s₀ b) θ)
      (fun b => min (shift w x y τ s₀ b) θ) (fun b => (Contract.weight_pos s₀ b).le) (by simp only [hch])
      (Contract.weight_pos s₀ y) ?_ (fun b _ hbx hby => le_of_eq (by rw [shift_other hbx hby]))
    show min (w s₀ x) θ + min (w s₀ y) θ < min (shift w x y τ s₀ x) θ + min (shift w x y τ s₀ y) θ
    rw [shift_x, shift_y hxy, ← hθ, min_eq_right hle, min_self, min_eq_left (by linarith : w s₀ y ≤ θ)]
    linarith [min_le_right (w s₀ x) θ]

variable {m : ℕ}

/-- The transfers extended by `0` past the `m` parents. -/
noncomputable def tt (t : Fin m → C.State → ℝ) (n : ℕ) (s : C.State) : ℝ := if h : n < m then t ⟨n, h⟩ s else 0

/-- The support paid by the first `k` parents only: `m` successive transfers, each from one parent to the child. -/
noncomputable def stage (w : C.State → W.Being → ℝ) (p : Fin m → W.Being) (c : W.Being) (t : Fin m → C.State → ℝ) :
    ℕ → C.State → W.Being → ℝ
  | 0 => w
  | k + 1 => if h : k < m then shift (stage w p c t k) (p ⟨k, h⟩) c (t ⟨k, h⟩) else stage w p c t k

section Stage

variable {w : C.State → W.Being → ℝ} {p : Fin m → W.Being} {c : W.Being} {t : Fin m → C.State → ℝ}

theorem stage_c (hpc : ∀ i, p i ≠ c) (s : C.State) :
    ∀ k, stage w p c t k s c = w s c + ∑ n ∈ range k, tt t n s
  | 0 => by simp [stage]
  | k + 1 => by
    rw [Finset.sum_range_succ]
    by_cases h : k < m
    · simp only [stage, h, ↓reduceDIte]
      rw [shift_y (hpc _), stage_c hpc s k]
      simp [tt, h]; ring
    · simp only [stage, h, ↓reduceDIte]
      rw [stage_c hpc s k]
      simp [tt, h]

theorem stage_p (hinj : Function.Injective p) (hpc : ∀ i, p i ≠ c) (s : C.State) (i : Fin m) :
    ∀ k, stage w p c t k s (p i) = w s (p i) - (if i.val < k then t i s else 0)
  | 0 => by simp [stage]
  | k + 1 => by
    by_cases h : k < m
    · simp only [stage, h, ↓reduceDIte]
      by_cases hik : i = ⟨k, h⟩
      · subst hik
        rw [shift_x, stage_p hinj hpc s _ k]
        simp
      · have hne : p i ≠ p ⟨k, h⟩ := fun e => hik (hinj e)
        rw [shift_other hne (hpc i), stage_p hinj hpc s i k]
        have : i.val ≠ k := fun e => hik (Fin.ext e)
        by_cases hlt : i.val < k
        · simp [hlt, show i.val < k + 1 by omega]
        · simp [hlt, show ¬ i.val < k + 1 by omega]
    · simp only [stage, h, ↓reduceDIte]
      rw [stage_p hinj hpc s i k]
      have := i.isLt
      simp [show i.val < k by omega, show i.val < k + 1 by omega]

theorem stage_other {b : W.Being} (hbc : b ≠ c) (hbp : ∀ i, b ≠ p i) (s : C.State) :
    ∀ k, stage w p c t k s b = w s b
  | 0 => rfl
  | k + 1 => by
    by_cases h : k < m
    · simp only [stage, h, ↓reduceDIte]
      rw [shift_other (hbp _) hbc, stage_other hbc hbp s k]
    · simp only [stage, h, ↓reduceDIte]
      exact stage_other hbc hbp s k

theorem sum_tt (s : C.State) : ∑ n ∈ range m, tt t n s = ∑ i, t i s := by
  rw [← Fin.sum_univ_eq_sum_range (fun n => tt t n s) m]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [tt, i.isLt]

theorem sum_tt_le (ht : ∀ i s, 0 ≤ t i s) (s : C.State) {k : ℕ} (hk : k ≤ m) :
    ∑ n ∈ range k, tt t n s ≤ ∑ i, t i s := by
  rw [← sum_tt]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hk) fun n _ _ => ?_
  unfold tt; split_ifs
  · exact ht _ s
  · exact le_rfl

end Stage

/-- **Child support from several parents** (Civil V162, corrected). `m` paying parents `p i` (distinct, of the
child's chance) pay the child `c` the support `t i s ≥ 0`; each ends no lower than the child ends with all the
support (`hmeans`); no one else is worse off. Then every chooser weakly prefers support to none, and where some
`t i s₀` is positive the cautious chooser strictly: support is superior. -/
theorem child_support_many {lN lS : C.Law} {p : Fin m → W.Being} {c : W.Being} {t : Fin m → C.State → ℝ}
    (hinj : Function.Injective p) (hpc : ∀ i, p i ≠ c) (hch : ∀ i, C.chance (p i) = C.chance c)
    (hp : ∀ s i, C.welfare lS s (p i) = C.welfare lN s (p i) - t i s)
    (hc : ∀ s, C.welfare lS s c = C.welfare lN s c + ∑ i, t i s) (ht : ∀ i s, 0 ≤ t i s)
    (hmeans : ∀ s i, C.welfare lN s c + ∑ j, t j s ≤ C.welfare lN s (p i) - t i s)
    (hrest : ∀ s b, b ≠ c → (∀ i, b ≠ p i) → C.welfare lN s b ≤ C.welfare lS s b) :
    C.Prefers lS lN ∧ ((∃ i s, 0 < t i s) → C.Superior lS lN) := by
  set w := C.welfare lN
  -- every long horizon covers the child and every parent
  have hev : ∀ᶠ T in atTop, c ∈ W.upto T ∧ ∀ i, p i ∈ W.upto T :=
    (eventually_ge_atTop (W.gen c)).and (eventually_all.2 fun i => eventually_ge_atTop (W.gen (p i))) |>.mono
      fun T ⟨h1, h2⟩ => ⟨W.mem_upto.2 h1, fun i => W.mem_upto.2 (h2 i)⟩
  -- the means condition at each stage
  have hm : ∀ k (h : k < m) s, stage w p c t k s c ≤ stage w p c t k s (p ⟨k, h⟩) - t ⟨k, h⟩ s := by
    intro k h s
    rw [stage_c hpc, stage_p hinj hpc]
    simp only [lt_irrefl, ↓reduceIte, sub_zero]
    linarith [hmeans s ⟨k, h⟩, sum_tt_le (t := t) ht s h.le]
  -- each stage is weakly preferred to the one before
  have hstep : ∀ φ, Chooser φ → ∀ T, c ∈ W.upto T → (∀ i, p i ∈ W.upto T) → ∀ k,
      valueP C T φ (stage w p c t k) ≤ valueP C T φ (stage w p c t (k + 1)) := by
    intro φ hφ T hcT hpT k
    by_cases h : k < m
    · simp only [stage, h, ↓reduceDIte]
      exact shift_valueP_le (hpc _) (hch _) (fun s => ht _ s) (hm k h) hφ (hpT _) hcT
    · simp only [stage, h, ↓reduceDIte, le_refl]
  -- the last stage is the support law, or below it
  have hlast : ∀ s b, stage w p c t m s b ≤ C.welfare lS s b := by
    intro s b
    by_cases hbc : b = c
    · subst hbc; rw [stage_c hpc, sum_tt, hc]
    · by_cases hbp : ∃ i, b = p i
      · obtain ⟨i, rfl⟩ := hbp
        rw [stage_p hinj hpc, hp]; simp [i.isLt]
      · simp only [not_exists] at hbp
        rw [stage_other hbc hbp]; exact hrest s b hbc hbp
  have hchain : ∀ φ, Chooser φ → ∀ T, c ∈ W.upto T → (∀ i, p i ∈ W.upto T) → ∀ k k', k ≤ k' →
      valueP C T φ (stage w p c t k) ≤ valueP C T φ (stage w p c t k') :=
    fun φ hφ T hcT hpT => monotone_nat_of_le_succ (hstep φ hφ T hcT hpT)
  refine ⟨fun φ hφ => hev.mono fun T ⟨hcT, hpT⟩ => ?_, fun ⟨i, s₀, hpos⟩ => ⟨?_, ?_⟩⟩
  · exact (hchain φ hφ T hcT hpT 0 m (Nat.zero_le m)).trans (Freedom.valueP_mono hlast hφ T)
  · exact fun φ hφ => hev.mono fun T ⟨hcT, hpT⟩ =>
      (hchain φ hφ T hcT hpT 0 m (Nat.zero_le m)).trans (Freedom.valueP_mono hlast hφ T)
  · set k := i.val with hk
    have hkm : k < m := i.isLt
    have hi : i = ⟨k, hkm⟩ := rfl
    set θ := stage w p c t k s₀ c + t i s₀
    refine ⟨fun z => min z θ, chooser_min θ, hev.mono fun T ⟨hcT, hpT⟩ => ?_⟩
    have hle : stage w p c t k s₀ c + t ⟨k, hkm⟩ s₀ ≤ stage w p c t k s₀ (p ⟨k, hkm⟩) - t ⟨k, hkm⟩ s₀ := by
      rw [stage_c hpc, stage_p hinj hpc]
      simp only [lt_irrefl, ↓reduceIte, sub_zero]
      have h1 := sum_tt_le (t := t) ht s₀ (Nat.succ_le_of_lt hkm)
      rw [Finset.sum_range_succ] at h1
      have h2 : tt t k s₀ = t ⟨k, hkm⟩ s₀ := by simp [tt, hkm]
      linarith [hmeans s₀ ⟨k, hkm⟩]
    have hlt := shift_valueP_lt (hpc ⟨k, hkm⟩) (hch _) (fun s => ht _ s) (hm k hkm) hpos hle (hpT _) hcT
    have e : stage w p c t (k + 1) = shift (stage w p c t k) (p ⟨k, hkm⟩) c (t ⟨k, hkm⟩) := by
      simp only [stage, hkm, ↓reduceDIte]
    rw [← e] at hlt
    have h0 := hchain _ (chooser_min θ) T hcT hpT 0 k (Nat.zero_le k)
    have h1 := hchain _ (chooser_min θ) T hcT hpT (k + 1) m hkm
    have h2 := Freedom.valueP_mono hlast (chooser_min θ) T
    exact h0.trans_lt (hlt.trans_le (h1.trans h2))

end Support

/-! ## 3. The reviewer's counterexamples on equal weights -/

section Examples

/-- Equal weights on three positions (two parents, then the child). -/
def ones3 : Fin 3 → ℝ := fun _ => 1

/-- No support: the parents at 60, the child at 0. -/
def none3 : Fin 3 → ℝ := ![60, 60, 0]

/-- Each parent pays 50: the parents at 10 (no lower than the child's 0 without support), the child at 100. -/
def paid3 : Fin 3 → ℝ := ![10, 10, 100]

/-- **The old floor fails with two parents.** Each parent ends at 10, no lower than the unsupported child's 0, yet
the chooser `min(·, 60)` values no support at 120 and the support at 80: support is not weakly preferred by every
chooser. (Equivalently, by `Application.threshold_criterion`, the expected shortfall below 60 is 60 without support
and 100 with it.) -/
theorem pre_support_floor_fails :
    (∀ i : Fin 2, (paid3 (Fin.castSucc i) : ℝ) ≥ none3 2) ∧
      Application.EV (fun z => min z 60) ones3 paid3 < Application.EV (fun z => min z 60) ones3 none3 ∧
      ¬ ∀ φ : ℝ → ℝ, Chooser φ → Application.EV φ ones3 none3 ≤ Application.EV φ ones3 paid3 := by
  have h : Application.EV (fun z => min z 60) ones3 paid3 < Application.EV (fun z => min z 60) ones3 none3 := by
    simp only [Application.EV, Fin.sum_univ_three, ones3, paid3, none3]
    norm_num
  refine ⟨fun i => by fin_cases i <;> norm_num [paid3, none3], h, fun hall => ?_⟩
  have := hall _ (chooser_min 60)
  linarith

/-- **One parent, overshooting support.** One parent at 60, the child at 0: support 30 (both at 30) is weakly
preferred by every chooser to support 50 (parent at 10, child at 50), and strictly by `min(·, 30)`, though support
50 leaves the parent above the unsupported child. -/
theorem single_overshoot :
    (∀ φ : ℝ → ℝ, Chooser φ → φ (60 - 50) + φ (0 + 50) ≤ φ (60 - 30) + φ (0 + 30)) ∧
      min (60 - 50 : ℝ) 30 + min (0 + 50) 30 < min (60 - 30 : ℝ) 30 + min (0 + 30) 30 := by
  refine ⟨fun φ hφ => ?_, by norm_num⟩
  have := Contract.spread_le hφ (a := 60 - 30) (b := 0 + 30) (a' := 60 - 50) (b' := 0 + 50) (by norm_num)
    (by norm_num) (by norm_num)
  exact this

end Examples

end Review5
