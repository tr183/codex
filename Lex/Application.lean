/-
Lex.Application: questions that arise when the veil's test is applied to real reforms.

The test throughout is the one of `Lex.Basic`: a chooser is a nondecreasing concave valuation (`Chooser`), and a
change is justified when every chooser weakly prefers it and some chooser strictly. The questions were put by an
outside review of 13 December 2026. Each result is stated on small explicit numbers or on finite weighted lists of
positions; none needs the world or contract structures of `Lex.Axioms`.

1. **Composition** (`combined_dominated`). Two equally weighted people start at `(0, 4)`. Reform X gives `(2, 2)`;
   reform Y gives `(100, 4)`; both together give `(102, 2)`. X is justified (an equalising transfer), Y is a Pareto
   improvement, yet every chooser weakly prefers Y alone to both together, and `min(x, 4)` strictly. So reforms that
   are each justified against the same baseline need not be justified together: each has to be judged against the
   state it will actually be applied to. The result does not say that combined reforms are usually worse; it is one
   example, and it suffices to refute the general claim.

2. **Robustness to unknown backgrounds** (`survives_all_shifts_iff_pareto`). A change from `w` to `w'` over finitely
   many positions with positive weights is weakly preferred by every chooser after every position-specific shift of
   the background (`w + s` against `w' + s`) exactly when `w'` is pointwise at least `w`. If one position loses, the
   shift that sets the old outcome to zero everywhere and the chooser `min(x, 0)` reject it
   (`shift_counterchooser`). So a verdict that must hold whatever else people have is a Pareto verdict; any verdict
   that relies on concavity relies on knowing where people stand.

3. **Compensation** (`compensation_iff`, `compensation_strict_iff`). Two people at `(4, 4)`; a reform yields
   `10 − k` for the first and `2` for the second, and compensation `t` (at most `T`) moves the second up by `t` at a
   cost `(1 + λ) t` to the first (`λ ≥ 0` the deadweight loss of the transfer, `k` a fixed cost). Some admissible
   `t` leaves no one below `(4, 4)` exactly when `T ≥ 2` and `k + 2λ ≤ 4`; some admissible `t` does that and is
   strictly preferred by some chooser exactly when `T ≥ 2` and `k + 2λ < 4`. So a gain that could compensate on paper
   justifies the reform only when the compensation is actually possible: enough of it is allowed, and the fixed and
   deadweight costs do not consume the gain. The model is one shape of cost; it shows how the conditions arise, not
   their values in any real case.

4. **Model uncertainty** (`exists_per_model_not_common`). Three policies `A = (0, 0)`, `B = (1, −1)`,
   `C = (−1, 1)`, where the two coordinates are one position's welfare in two models of the world. In each model
   some policy improves on `A` (for every chooser weakly, for some strictly), but no policy improves on `A` in both.
   So "justified in every model one might hold" is not the same as "for each model, something is justified": when
   the models disagree, the status quo can be the only policy that no model rejects. Weighing the models by
   probability is a different, further step, not taken here.

5. **The threshold criterion** (`threshold_criterion`, `threshold_counterchooser`). For two finite weighted
   distributions of the same total weight, every chooser weakly prefers `a` to `b` exactly when, for every
   threshold `t`, the expected shortfall below `t`, `E[(t − W)₊]`, is no larger under `a` than under `b` (second-order
   stochastic dominance). Where the comparison fails at `t`, the chooser `min(x, t)` strictly prefers `b`. So the veil's
   unanimous verdict can be checked with one family of numbers, the shortfalls, and a failure names its own
   objector. The proof represents every chooser on the finitely many outcomes as a constant minus a nonnegative sum
   of shortfall functions (`chooser_hinge`); it does not use that the weights are nonnegative. The criterion
   assumes equal total weight (the same population); comparing populations of different sizes is not covered.

6. **Common causes** (`common_cause_floor`, `common_cause_antitone`, `common_cause_limit`). If a failure gets past
   every check with chance `ρ` (a common cause the checks share) and otherwise each of two checks misses with chance
   `q₁`, `q₂` independently, the failure gets through with chance `ρ + (1 − ρ) q₁ q₂ ≥ ρ`; with `n` checks of the
   same kind, `ρ + (1 − ρ) qⁿ`, which falls with `n` toward `ρ` and never below it. So adding checks of the same
   kind cannot remove a shared cause of failure; only a check that does not share it can. The model assumes the
   independent parts really are independent; it does not measure `ρ` for any institution.
-/
import Lex.Basic

open Finset Filter Topology

namespace Application

open Lex

/-! ## 1. Composition -/

/-- Two equally weighted people: the value of the outcome `w` to the chooser `φ`. -/
def val (φ : ℝ → ℝ) (w : Fin 2 → ℝ) : ℝ := φ (w 0) + φ (w 1)

/-- A change from `w` to `w'` is justified: every chooser weakly prefers `w'`, some chooser strictly. -/
def Justified (w w' : Fin 2 → ℝ) : Prop :=
  (∀ φ : ℝ → ℝ, Chooser φ → val φ w ≤ val φ w') ∧ ∃ φ : ℝ → ℝ, Chooser φ ∧ val φ w < val φ w'

/-- `w'` Pareto-improves `w`: no one is worse off and someone is better off. -/
def Pareto (w w' : Fin 2 → ℝ) : Prop := (∀ i, w i ≤ w' i) ∧ ∃ i, w i < w' i

/-- The baseline `(0, 4)`. -/
def base : Fin 2 → ℝ := ![0, 4]

/-- Reform X: `(2, 2)`. -/
def X : Fin 2 → ℝ := ![2, 2]

/-- Reform Y: `(100, 4)`. -/
def Y : Fin 2 → ℝ := ![100, 4]

/-- Both reforms together: `(102, 2)`. -/
def XY : Fin 2 → ℝ := ![102, 2]

/-- **Individually justified reforms need not combine.** X is justified against the baseline; Y Pareto-improves the
baseline (and so is justified); both together are the sum of the two changes; and Y alone is justified against both
together (every chooser weakly prefers it, `min(x, 4)` strictly). -/
theorem combined_dominated :
    Justified base X ∧ Pareto base Y ∧ Justified base Y ∧ (∀ i, XY i = base i + (X i - base i) + (Y i - base i)) ∧
      Justified XY Y := by
  refine ⟨⟨fun φ hφ => ?_, fun x => min x 2, chooser_min 2, ?_⟩, ⟨fun i => ?_, 0, ?_⟩,
    ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩, fun i => ?_, ⟨fun φ hφ => ?_, fun x => min x 4, chooser_min 4, ?_⟩⟩
  · have h := hφ.2.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (4 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    have e : (1 / 2 : ℝ) * 0 + 1 / 2 * 4 = 2 := by norm_num
    rw [e] at h
    simp only [val, base, X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  · simp only [val, base, X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · fin_cases i <;> simp [base, Y]
  · simp [base, Y]
  · have h := hφ.1 (by norm_num : (0 : ℝ) ≤ 100)
    simp only [val, base, Y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  · simp only [val, base, Y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, id]
    norm_num
  · fin_cases i <;> norm_num [XY, base, X, Y]
  · have h1 := hφ.2.2 (Set.mem_univ (2 : ℝ)) (Set.mem_univ (102 : ℝ)) (by norm_num : (0 : ℝ) ≤ 49 / 50)
      (by norm_num : (0 : ℝ) ≤ 1 / 50) (by norm_num)
    have h2 := hφ.2.2 (Set.mem_univ (2 : ℝ)) (Set.mem_univ (102 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 50)
      (by norm_num : (0 : ℝ) ≤ 49 / 50) (by norm_num)
    simp only [smul_eq_mul] at h1 h2
    have e1 : (49 / 50 : ℝ) * 2 + 1 / 50 * 102 = 4 := by norm_num
    have e2 : (1 / 50 : ℝ) * 2 + 49 / 50 * 102 = 100 := by norm_num
    rw [e1] at h1
    rw [e2] at h2
    simp only [val, XY, Y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  · simp only [val, XY, Y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

/-! ## 2. Robustness to unknown backgrounds -/

/-- **The counterchooser after a shift.** If position `j` loses (`w' j < w j`), then after the shift `s = −w` the
chooser `min(x, 0)` strictly prefers the old outcome. -/
theorem shift_counterchooser {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 < p i) (w w' : ι → ℝ) (j : ι)
    (hj : w' j < w j) :
    ∑ i, p i * min (w' i + -w i) 0 < ∑ i, p i * min (w i + -w i) 0 := by
  have h0 : ∑ i, p i * min (w i + -w i) 0 = 0 := by simp
  rw [h0]
  have hle : ∀ i ∈ (univ : Finset ι), p i * min (w' i + -w i) 0 ≤ (fun _ => (0 : ℝ)) i := fun i _ =>
    mul_nonpos_iff.2 (Or.inl ⟨(hp i).le, min_le_right _ _⟩)
  have hlt : ∃ i ∈ (univ : Finset ι), p i * min (w' i + -w i) 0 < (fun _ => (0 : ℝ)) i := by
    refine ⟨j, mem_univ j, ?_⟩
    have : min (w' j + -w j) 0 = w' j + -w j := min_eq_left (by linarith)
    rw [this]
    exact mul_neg_of_pos_of_neg (hp j) (by linarith)
  have := Finset.sum_lt_sum hle hlt
  simpa using this

/-- **Surviving every background shift is the Pareto order.** For finitely many positions with positive weights,
every chooser weakly prefers `w' + s` to `w + s` for every position-specific shift `s` exactly when `w' ≥ w`
pointwise. -/
theorem survives_all_shifts_iff_pareto {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 < p i) (w w' : ι → ℝ) :
    (∀ φ : ℝ → ℝ, Chooser φ → ∀ s : ι → ℝ, ∑ i, p i * φ (w i + s i) ≤ ∑ i, p i * φ (w' i + s i)) ↔
      ∀ i, w i ≤ w' i := by
  constructor
  · intro h j
    by_contra hj
    rw [not_le] at hj
    have h1 := h (fun x => min x 0) (chooser_min 0) (fun i => -w i)
    have h2 := shift_counterchooser p hp w w' j hj
    linarith
  · intro h φ hφ s
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (by linarith [h i])) (hp i).le

/-! ## 3. Compensation -/

/-- The outcome with compensation `t`: `(10 − k − (1 + λ) t, 2 + t)`. -/
def W (k lam t : ℝ) : Fin 2 → ℝ := ![10 - k - (1 + lam) * t, 2 + t]

/-- **When compensation is possible.** With deadweight `λ ≥ 0`, some compensation `0 ≤ t ≤ T` leaves no one below the
baseline `(4, 4)` exactly when `T ≥ 2` and `k + 2λ ≤ 4`. (The fixed cost `k` may have either sign here.) -/
theorem compensation_iff (k lam T : ℝ) (hl : 0 ≤ lam) :
    (∃ t, 0 ≤ t ∧ t ≤ T ∧ ∀ i, (4 : ℝ) ≤ W k lam t i) ↔ 2 ≤ T ∧ k + 2 * lam ≤ 4 := by
  constructor
  · rintro ⟨t, _, htT, hW⟩
    have h0 := hW 0
    have h1 := hW 1
    simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have ht2 : 2 ≤ t := by linarith
    have hm : (1 + lam) * 2 ≤ (1 + lam) * t := mul_le_mul_of_nonneg_left ht2 (by linarith)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hT, hk⟩
    refine ⟨2, by norm_num, hT, fun i => ?_⟩
    fin_cases i <;> simp [W] <;> linarith

/-- **When compensation makes the reform justified.** Some compensation `0 ≤ t ≤ T` leaves no one below `(4, 4)` and
is strictly preferred by some chooser exactly when `T ≥ 2` and `k + 2λ < 4`. -/
theorem compensation_strict_iff (k lam T : ℝ) (hl : 0 ≤ lam) :
    (∃ t, 0 ≤ t ∧ t ≤ T ∧ (∀ i, (4 : ℝ) ≤ W k lam t i) ∧
        ∃ φ : ℝ → ℝ, Chooser φ ∧ φ 4 + φ 4 < φ (W k lam t 0) + φ (W k lam t 1)) ↔
      2 ≤ T ∧ k + 2 * lam < 4 := by
  constructor
  · rintro ⟨t, _, htT, hW, φ, _, hlt⟩
    have h0 := hW 0
    have h1 := hW 1
    simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1 hlt
    have ht2 : 2 ≤ t := by linarith
    refine ⟨by linarith, ?_⟩
    by_contra hk
    rw [not_lt] at hk
    have hm : (1 + lam) * 2 ≤ (1 + lam) * t := mul_le_mul_of_nonneg_left ht2 (by linarith)
    have e0 : 10 - k - (1 + lam) * t = 4 := by linarith
    have ht : t = 2 := by
      by_contra hne
      have hlt2 : 2 < t := lt_of_le_of_ne ht2 (Ne.symm hne)
      have : (1 + lam) * 2 < (1 + lam) * t := mul_lt_mul_of_pos_left hlt2 (by linarith)
      linarith
    have e1 : 2 + t = 4 := by rw [ht]; norm_num
    rw [e0, e1] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨hT, hk⟩
    refine ⟨2, by norm_num, hT, fun i => ?_, id, chooser_id, ?_⟩
    · fin_cases i <;> simp [W] <;> linarith
    · simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, id]
      linarith

/-! ## 4. Model uncertainty -/

/-- The three policies. -/
inductive Policy
  | A
  | B
  | C
  deriving DecidableEq

/-- One position's welfare under each policy in each of two models: `A = (0, 0)`, `B = (1, −1)`, `C = (−1, 1)`. -/
def payoff : Policy → Fin 2 → ℝ
  | .A => ![0, 0]
  | .B => ![1, -1]
  | .C => ![-1, 1]

/-- Policy `P` improves on `A` in model `m`: every chooser weakly prefers it there, some chooser strictly. -/
def Improves (P : Policy) (m : Fin 2) : Prop :=
  (∀ φ : ℝ → ℝ, Chooser φ → φ (payoff .A m) ≤ φ (payoff P m)) ∧
    ∃ φ : ℝ → ℝ, Chooser φ ∧ φ (payoff .A m) < φ (payoff P m)

/-- For one position, improving means more welfare. -/
theorem improves_iff (P : Policy) (m : Fin 2) : Improves P m ↔ payoff .A m < payoff P m := by
  constructor
  · rintro ⟨_, φ, hφ, hlt⟩
    by_contra h
    rw [not_lt] at h
    exact absurd (hφ.1 h) (not_le.2 hlt)
  · intro h
    exact ⟨fun φ hφ => hφ.1 h.le, id, chooser_id, h⟩

/-- **Justified in each model, but not in all.** In each model some policy improves on `A`; no policy improves on `A`
in both models. -/
theorem exists_per_model_not_common :
    (∀ m : Fin 2, ∃ P : Policy, Improves P m) ∧ ¬ ∃ P : Policy, ∀ m : Fin 2, Improves P m := by
  simp only [improves_iff]
  refine ⟨fun m => ?_, ?_⟩
  · fin_cases m
    · exact ⟨.B, by simp [payoff]⟩
    · exact ⟨.C, by simp [payoff]⟩
  · rintro ⟨P, hP⟩
    have h0 := hP 0
    have h1 := hP 1
    cases P <;> simp [payoff] at h0 h1 <;> linarith

/-! ## 5. The threshold criterion -/

/-- The value of a finite weighted distribution (weights `p`, outcomes `x`) to the chooser `φ`. -/
def EV {ι : Type*} [Fintype ι] (φ : ℝ → ℝ) (p x : ι → ℝ) : ℝ := ∑ i, p i * φ (x i)

/-- The expected shortfall below the threshold `t`: `E[(t − x)₊]`. -/
def shortfall {ι : Type*} [Fintype ι] (t : ℝ) (p x : ι → ℝ) : ℝ := ∑ i, p i * max (t - x i) 0

/-- A nonnegative combination of shortfall functions: `∑ d (τ − x)₊` over the pairs `(τ, d)` of the list. -/
def hinge (L : List (ℝ × ℝ)) (x : ℝ) : ℝ := (L.map fun q => q.2 * max (q.1 - x) 0).sum

theorem hinge_cons (q : ℝ × ℝ) (L : List (ℝ × ℝ)) (x : ℝ) :
    hinge (q :: L) x = q.2 * max (q.1 - x) 0 + hinge L x := by
  simp [hinge]

/-- Left of every kink, a hinge combination is affine. -/
theorem hinge_left (L : List (ℝ × ℝ)) (y : ℝ) (h : ∀ q ∈ L, y ≤ q.1) :
    hinge L y = (L.map fun q => q.2 * q.1).sum - y * (L.map Prod.snd).sum := by
  induction L with
  | nil => simp [hinge]
  | cons q L ih =>
    rw [hinge_cons, ih fun r hr => h r (List.mem_cons_of_mem q hr),
      max_eq_left (by linarith [h q List.mem_cons_self])]
    simp only [List.map_cons, List.sum_cons]
    ring

/-- **Every chooser is a constant minus shortfalls, on finitely many outcomes.** For a finite set `s` of outcomes with
least element `m`, a chooser agrees on `s` with `c − ∑ d (τ − x)₊` for some list of kinks `τ ≥ m` with weights
`d ≥ 0`; left of `m` the chooser lies below that combination. -/
theorem chooser_hinge {φ : ℝ → ℝ} (hφ : Chooser φ) (s : Finset ℝ) :
    ∀ m ∈ s, (∀ x ∈ s, m ≤ x) → ∃ c : ℝ, ∃ L : List (ℝ × ℝ), (∀ q ∈ L, 0 ≤ q.2 ∧ m ≤ q.1) ∧
      (∀ x ∈ s, φ x = c - hinge L x) ∧ ∀ y ≤ m, φ y ≤ c - hinge L y := by
  induction s using Finset.induction_on_min with
  | empty => intro m hm; simp at hm
  | insert a s has ih =>
    intro a' ha' hmin
    have haa : a' = a := by
      rcases Finset.mem_insert.1 ha' with h | h
      · exact h
      · exact absurd (hmin a (mem_insert_self a s)) (not_le.2 (has a' h))
    subst haa
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨φ a', [], by simp, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · simp [hinge]
        · simp at hx
      · intro y hy
        simpa [hinge] using hφ.1 hy
    · set m := s.min' hne with hm_def
      have hmem : m ∈ s := s.min'_mem hne
      obtain ⟨c, L, hL, hrep, hinv⟩ := ih m hmem (fun x hx => s.min'_le x hx)
      have ham : a' < m := has m hmem
      have hgap : 0 < m - a' := sub_pos.2 ham
      set dn := (c - hinge L a' - φ a') / (m - a') with hdn_def
      have hdn : 0 ≤ dn := div_nonneg (by linarith [hinv a' ham.le]) hgap.le
      have key : dn * (m - a') = c - hinge L a' - φ a' := by
        rw [hdn_def]; field_simp
      refine ⟨c, (m, dn) :: L, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨hdn, ham.le⟩
        · exact ⟨(hL q hq).1, ham.le.trans (hL q hq).2⟩
      · intro x hx
        rw [hinge_cons]
        rcases Finset.mem_insert.1 hx with rfl | hx
        · rw [max_eq_left hgap.le]
          linarith
        · rw [max_eq_right (by linarith [s.min'_le x hx]), hrep x hx]
          ring
      · intro y hy
        rw [hinge_cons, max_eq_left (by linarith : (0 : ℝ) ≤ m - y)]
        have hLy := hinge_left L y (fun q hq => by linarith [(hL q hq).2])
        have hLa := hinge_left L a' (fun q hq => by linarith [(hL q hq).2])
        have hLm := hinge_left L m (fun q hq => (hL q hq).2)
        set S := (L.map Prod.snd).sum
        set P := (L.map fun q => q.2 * q.1).sum
        have e1 : φ m = c - (P - m * S) := by rw [hrep m hmem, hLm]
        rw [hLa] at key
        rcases eq_or_lt_of_le hy with rfl | hylt
        · rw [hLy]
          nlinarith
        · have hs := hφ.2.slope_anti_adjacent (Set.mem_univ y) (Set.mem_univ m) hylt ham
          have hslope : (φ m - φ a') / (m - a') = S + dn := by
            rw [div_eq_iff hgap.ne']
            nlinarith
          rw [hslope, le_div_iff₀ (sub_pos.2 hylt)] at hs
          rw [hLy]
          nlinarith

/-- `min(x, t) = t − (t − x)₊`. -/
theorem min_eq_sub_max (x t : ℝ) : min x t = t - max (t - x) 0 := by
  rcases le_total x t with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

/-- The value to the chooser `min(x, t)` is the total weight times `t`, less the expected shortfall below `t`. -/
theorem EV_min {ι : Type*} [Fintype ι] (t : ℝ) (p x : ι → ℝ) :
    EV (fun y => min y t) p x = t * ∑ i, p i - shortfall t p x := by
  simp only [EV, shortfall, min_eq_sub_max, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The value of a hinge combination is the same combination of expected shortfalls. -/
theorem sum_hinge {ι : Type*} [Fintype ι] (L : List (ℝ × ℝ)) (p x : ι → ℝ) :
    ∑ i, p i * hinge L (x i) = (L.map fun q => q.2 * shortfall q.1 p x).sum := by
  induction L with
  | nil => simp [hinge]
  | cons q L ih =>
    simp only [hinge_cons, mul_add, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons, shortfall,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- On outcomes where the chooser is a hinge combination, its value is the same combination of shortfalls. -/
theorem EV_of_hinge {φ : ℝ → ℝ} {s : Finset ℝ} {c : ℝ} {L : List (ℝ × ℝ)} (hrep : ∀ x ∈ s, φ x = c - hinge L x)
    {ι : Type*} [Fintype ι] (p x : ι → ℝ) (hx : ∀ i, x i ∈ s) :
    EV φ p x = c * ∑ i, p i - (L.map fun q => q.2 * shortfall q.1 p x).sum := by
  rw [EV, ← sum_hinge, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hrep (x i) (hx i)]; ring

theorem list_weighted_le (L : List (ℝ × ℝ)) (hL : ∀ q ∈ L, 0 ≤ q.2) (f g : ℝ → ℝ) (h : ∀ t, f t ≤ g t) :
    (L.map fun q => q.2 * f q.1).sum ≤ (L.map fun q => q.2 * g q.1).sum := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : q.2 * f q.1 ≤ q.2 * g q.1 := mul_le_mul_of_nonneg_left (h q.1) (hL q List.mem_cons_self)
    have h2 := ih fun r hr => hL r (List.mem_cons_of_mem q hr)
    linarith

/-- **The counterchooser at a threshold.** If `a`'s expected shortfall below `t` exceeds `b`'s (same total weight),
the chooser `min(x, t)` strictly prefers `b`. -/
theorem threshold_counterchooser {ι κ : Type*} [Fintype ι] [Fintype κ] (pa a : ι → ℝ) (pb b : κ → ℝ)
    (hW : ∑ i, pa i = ∑ j, pb j) (t : ℝ) (h : shortfall t pb b < shortfall t pa a) :
    EV (fun y => min y t) pa a < EV (fun y => min y t) pb b := by
  rw [EV_min, EV_min, hW]
  linarith

/-- **The threshold criterion.** For two finite weighted distributions with the same total weight (the proof does not
use that the weights are nonnegative), every chooser weakly prefers `a` to `b` exactly when, at every threshold `t`,
`a`'s expected shortfall below `t` is at most `b`'s. -/
theorem threshold_criterion {ι κ : Type*} [Fintype ι] [Fintype κ] (pa a : ι → ℝ) (pb b : κ → ℝ)
    (hW : ∑ i, pa i = ∑ j, pb j) :
    (∀ φ : ℝ → ℝ, Chooser φ → EV φ pb b ≤ EV φ pa a) ↔ ∀ t, shortfall t pa a ≤ shortfall t pb b := by
  constructor
  · intro h t
    by_contra hlt
    rw [not_le] at hlt
    have h1 := h _ (chooser_min t)
    have h2 := threshold_counterchooser pa a pb b hW t hlt
    linarith
  · intro h φ hφ
    classical
    let s : Finset ℝ := univ.image a ∪ univ.image b
    have has : ∀ i, a i ∈ s := fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem a (mem_univ i))
    have hbs : ∀ j, b j ∈ s := fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem b (mem_univ j))
    rcases s.eq_empty_or_nonempty with he | hne
    · have hi : ∀ i, False := fun i => by have := has i; rw [he] at this; simp at this
      have hj : ∀ j, False := fun j => by have := hbs j; rw [he] at this; simp at this
      have ea : EV φ pa a = 0 := Finset.sum_eq_zero fun i _ => (hi i).elim
      have eb : EV φ pb b = 0 := Finset.sum_eq_zero fun j _ => (hj j).elim
      rw [ea, eb]
    · obtain ⟨c, L, hL, hrep, _⟩ :=
        chooser_hinge hφ s (s.min' hne) (s.min'_mem hne) (fun x hx => s.min'_le x hx)
      rw [EV_of_hinge hrep pa a has, EV_of_hinge hrep pb b hbs, hW]
      have := list_weighted_le L (fun q hq => (hL q hq).1) (fun t => shortfall t pa a) (fun t => shortfall t pb b) h
      linarith

/-! ## 6. Common causes -/

/-- **A shared cause sets a floor.** With a common-cause chance `ρ ≤ 1` of getting past every check, and independent
misses `q₁, q₂ ≥ 0` otherwise, the chance of getting through is at least `ρ`; with `n` checks of the same kind, each
missing with chance `q ≥ 0`, it is at least `ρ` for every `n`. -/
theorem common_cause_floor (ρ q₁ q₂ : ℝ) (hρ : ρ ≤ 1) (h₁ : 0 ≤ q₁) (h₂ : 0 ≤ q₂) :
    ρ ≤ ρ + (1 - ρ) * q₁ * q₂ ∧ ∀ q : ℝ, 0 ≤ q → ∀ n : ℕ, ρ ≤ ρ + (1 - ρ) * q ^ n := by
  refine ⟨?_, fun q hq n => ?_⟩
  · have : 0 ≤ (1 - ρ) * q₁ * q₂ := mul_nonneg (mul_nonneg (by linarith) h₁) h₂
    linarith
  · have : 0 ≤ (1 - ρ) * q ^ n := mul_nonneg (by linarith) (pow_nonneg hq n)
    linarith

/-- More checks of the same kind lower the chance of getting through (weakly, for `0 ≤ q ≤ 1`). -/
theorem common_cause_antitone (ρ q : ℝ) (hρ : ρ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Antitone fun n : ℕ => ρ + (1 - ρ) * q ^ n := by
  intro m n hmn
  have := pow_le_pow_of_le_one hq0 hq1 hmn
  have h1 : (1 - ρ) * q ^ n ≤ (1 - ρ) * q ^ m := mul_le_mul_of_nonneg_left this (by linarith)
  simp only
  linarith

/-- With many checks of the same kind (`0 ≤ q < 1`), the chance of getting through falls to the floor `ρ`, and no
further. -/
theorem common_cause_limit (ρ q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => ρ + (1 - ρ) * q ^ n) atTop (𝓝 ρ) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (1 - ρ)
  have h2 := h.const_add ρ
  simpa using h2

end Application
