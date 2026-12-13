/-
Lex.VeilAnimals: the veil's own verdict on animal-use bans, the burden on a balanced record, and confiscated
proceeds, through the threshold criterion.

The test is the one of `Lex.Basic` (a chooser is a nondecreasing concave valuation) and its finite form
`Application.threshold_criterion`: every chooser weakly prefers one finite weighted distribution to another of the same
total weight exactly when its expected shortfall below every threshold `t` is no larger.

1. **A regressive spread** (`spread_shortfall`, `spread_prefers`, `spread_strict`, `regressive_spread`). Outcomes
   `x + d` against `x`, with nonnegative weights: if the weighted sum of `d` is at most zero and every position that
   gains (`d > 0`) is, at `x`, at least as well off as every position that loses (`d < 0`), then at every threshold
   the shortfall under `x + d` is at least that under `x`, so every chooser weakly prefers `x`; and for a loser `j`
   with positive weight the chooser `min(·, x j)` prefers `x` strictly. No condition on the order after the change is
   needed. `regressive_spread` is the case of `n` equally weighted positions.

2. **A total ban rejected under premise AWL** (`AWL`, `total_ban_rejected`). In the setting of premise AW
   (`HumansOnly.AnimalConcern`: welfare under the ban is welfare under permission, less the cost, plus the concern
   relieved), premise AWL ("animal-use losses fall at the bottom") is: the weighted net relief, `concern − cost`,
   summed over every state and every being up to a horizon, is at most zero over all long horizons; every being in
   every state that gains from the ban is, under permission, at least as well off as every being in every state that
   loses; and some being in some state loses. Then permission is superior to the ban (every chooser weakly, the
   chooser `min(·, t)` at a loser's level under permission strictly), with the verdict of `RankedRules.Verdict`.

3. **Domain limit (b) is idle under AWL** (`limit_b_idle`). Where every feasible total-ban law has a feasible
   counterpart that is not a total ban and meets AWL against it, the laws justified within the limit (no total ban)
   are exactly the justified laws that are not total bans (`RankedRules.rule_idle`).

4. **A compensated, top-funded ban is chosen** (`compensated_ban_chosen`); **without compensation the choosers split**
   (`uncompensated_split`). `n` equally weighted positions; under the ban each pays its cost, gains its relief, gets
   compensation `comp` and pays `(1 + λ) pay` into the fund that pays it (`λ ≥ 0` the deadweight; the fund balances:
   total compensation is total payment). If every non-payer loses nothing (producers compensated in full), every
   payer stays, after paying, at or above the level under the ban of every position that gains from it (top-funded),
   and the aggregate relief net of cost is at least the deadweight `λ · Σ pay`, every chooser weakly prefers the ban.
   Without compensation, three positions `(1, 3, 3)` under permission and `(0, 5, 5)` under the ban (the producer
   loses 1, two concerned positions gain 2): the utilitarian prefers the ban, `min(·, 1)` permission.

5. **The burden on a balanced record** (`Idle`, `Binds`, `Split`, `burden_trichotomy`, `burden_partition`,
   `idle_of_severe`, `binds_of_victimSevere`). On evidence as likely under guilt as under innocence
   (`DueProcess.Trial`, `pG e = pI e > 0`), a chooser's net gain from convicting has the sign of the difference between
   two two-point distributions: convicting leaves the victim at `wV` (weight `chance victim`) and the accused at
   `wA − pen` (weight `2 · chance accused`: once guilty, once innocent); acquitting leaves them at `wV − harm` and `wA`.
   Three regions, exhaustive and disjoint: the limit is **idle** (no chooser gains from convicting: every chooser
   weakly acquits), it **binds** (no chooser gains from acquitting and some chooser gains from convicting), or the
   choosers **split** (one gains from convicting, another from acquitting). Exactly: idle iff the acquittal
   distribution's shortfall is at most the conviction distribution's at every threshold; binds iff the reverse holds
   everywhere and strictly somewhere; split iff each is strictly smaller somewhere. The existing sufficient conditions
   sit inside: a wrongful conviction the more severe loss and costlier to the utilitarian gives idle (the region of
   `StandardsBurdens.balanced_acquits`); the opposite gives binds (the region of `balanced_convicts`).

6. **Confiscated proceeds** (`two_point_iff`, `proceeds_choice`, `proceeds_pigou_dalton`, `proceeds_leak`). Two
   equally weighted victims. Under the rule of Criminal R16(2) the victim of the proceeds gets the part `x ≥ 0` of the
   proceeds beyond half its harm: `(v + x, u)`. Under the alternative (half the harm, the rest to a budget-limited
   victims' fund) the fund passes `z` of it to an under-compensated victim: `(v, u + z)`. For two equally weighted
   positions every chooser weakly prefers `a` to `b` exactly when `a`'s lower outcome and `a`'s total are each at
   least `b`'s. So: where the fund passes the whole of it on (`z = x > 0`, a pure transfer) every chooser prefers the
   alternative exactly when the under-compensated victim is no better off than the capped victim (`u ≤ v`, a
   Pigou–Dalton transfer), every chooser prefers R16(2) exactly when `v ≤ u`, and they never split. Where less reaches
   the other victim (`z < x`: the fund's costs, or fewer reports for lack of the incentive), no chooser-unanimity for
   the alternative is possible; every chooser prefers R16(2) exactly when `min(v, u + z) ≤ min(v + x, u)`; otherwise
   they split (the utilitarian for R16(2), `min(·, min(v, u + z))` for the alternative).
-/
import Lex.Application
import Lex.HumansOnly
import Lex.RankedRules
import Lex.StandardsBurdens

open Finset Filter

namespace VeilAnimals

open Lex

/-! ## 1. A regressive spread -/

/-- A gain never lowers a shortfall by more than itself. -/
theorem term_gain (t x d : ℝ) (hd : 0 ≤ d) : -d ≤ max (t - (x + d)) 0 - max (t - x) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

/-- Below the threshold, a change of `d` raises the shortfall by at least `−d`. -/
theorem term_below (t x d : ℝ) (hx : x ≤ t) : -d ≤ max (t - (x + d)) 0 - max (t - x) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

/-- A loss never lowers a shortfall. -/
theorem term_loss (t x d : ℝ) (hd : d ≤ 0) : 0 ≤ max (t - (x + d)) 0 - max (t - x) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

/-- At or above the threshold, a gain leaves the shortfall at zero. -/
theorem term_above (t x d : ℝ) (hd : 0 ≤ d) (hx : t ≤ x) : 0 ≤ max (t - (x + d)) 0 - max (t - x) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

theorem shortfall_sub {ι : Type*} [Fintype ι] (t : ℝ) (p x d : ι → ℝ) :
    Application.shortfall t p (fun i => x i + d i) - Application.shortfall t p x =
      ∑ i, p i * (max (t - (x i + d i)) 0 - max (t - x i) 0) := by
  simp only [Application.shortfall, ← Finset.sum_sub_distrib, mul_sub]

/-- **A regressive spread raises every shortfall.** With nonnegative weights, a change `d` of weighted sum at most
zero, under which every gainer is at `x` at least as well off as every loser, raises the expected shortfall below every
threshold (weakly). -/
theorem spread_shortfall {ι : Type*} [Fintype ι] (p x d : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i * d i ≤ 0) (hcom : ∀ i j, 0 < d i → d j < 0 → x j ≤ x i) (t : ℝ) :
    Application.shortfall t p x ≤ Application.shortfall t p (fun i => x i + d i) := by
  have key := shortfall_sub t p x d
  by_cases hc : ∀ i, 0 < d i → t ≤ x i
  · have : 0 ≤ ∑ i, p i * (max (t - (x i + d i)) 0 - max (t - x i) 0) := by
      refine Finset.sum_nonneg fun i _ => mul_nonneg (hp i) ?_
      rcases lt_or_ge 0 (d i) with h | h
      · exact term_above t (x i) (d i) h.le (hc i h)
      · exact term_loss t (x i) (d i) h
    linarith
  · push Not at hc
    obtain ⟨i₀, hi₀, hx₀⟩ := hc
    have hge : ∑ i, p i * (-d i) ≤ ∑ i, p i * (max (t - (x i + d i)) 0 - max (t - x i) 0) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
      rcases lt_trichotomy (d i) 0 with h | h | h
      · exact term_below t (x i) (d i) ((hcom i₀ i hi₀ h).trans hx₀.le)
      · rw [h, neg_zero]; exact term_loss t (x i) 0 le_rfl
      · exact term_gain t (x i) (d i) h.le
    have e : ∑ i, p i * (-d i) = -∑ i, p i * d i := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    linarith

/-- **Every chooser weakly prefers the outcome before a regressive spread** (`Application.threshold_criterion`). -/
theorem spread_prefers {ι : Type*} [Fintype ι] (p x d : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i * d i ≤ 0) (hcom : ∀ i j, 0 < d i → d j < 0 → x j ≤ x i) :
    ∀ φ : ℝ → ℝ, Chooser φ → Application.EV φ p (fun i => x i + d i) ≤ Application.EV φ p x :=
  (Application.threshold_criterion p x p (fun i => x i + d i) rfl).2 (spread_shortfall p x d hp hsum hcom)

/-- **... and `min(·, x j)` strictly, for a loser `j` of positive weight** (`Application.threshold_counterchooser`). -/
theorem spread_strict {ι : Type*} [Fintype ι] (p x d : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hcom : ∀ i j, 0 < d i → d j < 0 → x j ≤ x i) (j : ι) (hj : d j < 0) (hpj : 0 < p j) :
    Application.EV (fun y => min y (x j)) p (fun i => x i + d i) < Application.EV (fun y => min y (x j)) p x := by
  refine Application.threshold_counterchooser p (fun i => x i + d i) p x rfl (x j) ?_
  have key := shortfall_sub (x j) p x d
  have hlt : ∑ i, p i * (0 : ℝ) < ∑ i, p i * (max (x j - (x i + d i)) 0 - max (x j - x i) 0) := by
    refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)) ⟨j, mem_univ j, ?_⟩
    · rcases lt_or_ge 0 (d i) with h | h
      · exact term_above (x j) (x i) (d i) h.le (hcom i j h hj)
      · exact term_loss (x j) (x i) (d i) h
    · refine mul_lt_mul_of_pos_left ?_ hpj
      rw [max_eq_left (by linarith)]
      simp only [sub_self, max_self]
      linarith
  simp only [mul_zero, Finset.sum_const_zero] at hlt
  linarith

/-- **A regressive spread among `n` equally weighted positions** (the two conditions below suffice).
If the ban changes each position by `d` (`wBan = wPerm + d`), the changes sum to at most zero, and every position
that gains is, under permission, at least as well off as every position that loses, then every chooser weakly prefers
permission, and for every loser `j` the chooser `min(·, wPerm j)` strictly. -/
theorem regressive_spread {n : ℕ} (wPerm wBan d : Fin n → ℝ) (hban : ∀ i, wBan i = wPerm i + d i)
    (hsum : ∑ i, d i ≤ 0) (hcom : ∀ i j, 0 < d i → d j < 0 → wPerm j ≤ wPerm i) :
    (∀ φ : ℝ → ℝ, Chooser φ → ∑ i, φ (wBan i) ≤ ∑ i, φ (wPerm i)) ∧
      ∀ j, d j < 0 → ∑ i, min (wBan i) (wPerm j) < ∑ i, min (wPerm i) (wPerm j) := by
  have e : wBan = fun i => wPerm i + d i := funext hban
  subst e
  have hs : ∑ i, (fun _ => (1 : ℝ)) i * d i ≤ 0 := by simpa using hsum
  refine ⟨fun φ hφ => ?_, fun j hj => ?_⟩
  · have := spread_prefers (fun _ => (1 : ℝ)) wPerm d (fun _ => zero_le_one) hs hcom φ hφ
    simpa [Application.EV] using this
  · have := spread_strict (fun _ => (1 : ℝ)) wPerm d (fun _ => zero_le_one) hcom j hj one_pos
    simpa [Application.EV] using this

/-! ## 2. A total ban rejected under premise AWL -/

section Contract

variable {W : World} {C : Contract W}

/-- A double sum over states and beings up to a horizon is a sum over the finite type of their pairs. -/
theorem sum_pairs (T : ℕ) (f : C.State → W.Being → ℝ) :
    ∑ z : ↥(C.states ×ˢ W.upto T), f z.1.1 z.1.2 = ∑ s ∈ C.states, ∑ b ∈ W.upto T, f s b := by
  rw [Finset.sum_coe_sort (C.states ×ˢ W.upto T) (fun z : C.State × W.Being => f z.1 z.2), Finset.sum_product]

/-- The veil's value over a horizon is a finite weighted distribution: weights `prob s · chance b`. -/
theorem value_eq_EV (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = Application.EV φ (fun z : ↥(C.states ×ˢ W.upto T) => C.prob z.1.1 * C.chance z.1.2)
      (fun z => C.welfare l z.1.1 z.1.2) := by
  rw [Contract.value, Application.EV]
  exact (sum_pairs T fun s b => C.prob s * C.chance b * φ (C.welfare l s b)).symm

/-- **Premise AWL: animal-use losses fall at the bottom** (for the ban `lBan` against the permission `lPerm`). Premise
AW holds (welfare under the ban is welfare under permission, less the cost, plus the concern relieved); over all long
horizons the weighted net relief is at most zero (the utilitarian, too, prefers permission); every being in every
state that gains from the ban is, under permission, at least as well off as every being in every state that loses;
and some being in some state loses. -/
structure AWL (C : Contract W) (lBan lPerm : C.Law) (cost concern : C.State → W.Being → ℝ) : Prop where
  aw : HumansOnly.AnimalConcern C lBan lPerm cost concern
  aggregate : ∀ᶠ T in atTop,
    ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (concern s b - cost s b) ≤ 0
  bottom : ∀ s b s' b', cost s b < concern s b → concern s' b' < cost s' b' →
    C.welfare lPerm s' b' ≤ C.welfare lPerm s b
  loser : ∃ s ∈ C.states, ∃ b, concern s b < cost s b

/-- **A total ban is rejected under AWL** (every chooser): permission is superior to the ban, with the verdict of
`RankedRules.Verdict` (the ban not justified where permission is feasible). The strict chooser is `min(·, t)` at a
loser's welfare under permission. -/
theorem total_ban_rejected {lBan lPerm : C.Law} {cost concern : C.State → W.Being → ℝ}
    (h : AWL C lBan lPerm cost concern) : RankedRules.Verdict C lPerm lBan := by
  refine RankedRules.verdict_of_superior ⟨fun φ hφ => ?_, ?_⟩
  · filter_upwards [h.aggregate] with T hT
    rw [value_eq_EV, value_eq_EV]
    have hs : ∑ z : ↥(C.states ×ˢ W.upto T), C.prob z.1.1 * C.chance z.1.2 *
        (concern z.1.1 z.1.2 - cost z.1.1 z.1.2) ≤ 0 := by
      rw [sum_pairs T fun s b => C.prob s * C.chance b * (concern s b - cost s b)]; exact hT
    have := spread_prefers (fun z : ↥(C.states ×ˢ W.upto T) => C.prob z.1.1 * C.chance z.1.2)
      (fun z => C.welfare lPerm z.1.1 z.1.2) (fun z => concern z.1.1 z.1.2 - cost z.1.1 z.1.2)
      (fun z => (mul_pos (C.prob_pos _) (C.chance_pos _)).le) hs
      (fun i j hi hj => h.bottom _ _ _ _ (by linarith) (by linarith)) φ hφ
    convert this using 3 with z
    rw [h.aw.welfare_eq]; ring
  · obtain ⟨s₀, hs₀, b₀, hlt⟩ := h.loser
    refine ⟨fun y => min y (C.welfare lPerm s₀ b₀), chooser_min _, ?_⟩
    filter_upwards [eventually_ge_atTop (W.gen b₀)] with T hT
    rw [value_eq_EV, value_eq_EV]
    let j : ↥(C.states ×ˢ W.upto T) := ⟨(s₀, b₀), Finset.mem_product.2 ⟨hs₀, W.mem_upto.2 hT⟩⟩
    have := spread_strict (fun z : ↥(C.states ×ˢ W.upto T) => C.prob z.1.1 * C.chance z.1.2)
      (fun z => C.welfare lPerm z.1.1 z.1.2) (fun z => concern z.1.1 z.1.2 - cost z.1.1 z.1.2)
      (fun z => (mul_pos (C.prob_pos _) (C.chance_pos _)).le)
      (fun i j hi hj => h.bottom _ _ _ _ (by linarith) (by linarith)) j (by simp only [j]; linarith)
      (mul_pos (C.prob_pos _) (C.chance_pos _))
    convert this using 3 with z
    rw [h.aw.welfare_eq]; ring

/-! ## 3. Domain limit (b) is idle under AWL -/

/-- **Domain limit (b) changes nothing where AWL holds** (`RankedRules.rule_idle`). If every feasible total-ban law has
a feasible counterpart that is not a total ban and meets AWL against it, being justified within the limit (no total
ban) is being justified and not a total ban. -/
theorem limit_b_idle {totalBan : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, totalBan l → ∃ l' ∈ C.feasible, ¬ totalBan l' ∧
      ∃ cost concern : C.State → W.Being → ℝ, AWL C l l' cost concern) {l : C.Law} :
    C.JustifiedWithin {l | ¬ totalBan l} l ↔ C.Justified l ∧ ¬ totalBan l :=
  RankedRules.rule_idle fun l hl hS => by
    obtain ⟨l', hl', hn, cost, concern, hA⟩ := h l hl (not_not.1 hS)
    exact ⟨l', hl', hn, total_ban_rejected hA⟩

end Contract

/-! ## 4. Species and purpose bans: compensated and top-funded, or split -/

/-- **A compensated, top-funded ban is chosen** (every chooser). `n` equally weighted positions; under the ban each
pays its cost, gains its relief, receives `comp` and pays `(1 + λ) pay`, `λ ≥ 0`, `pay ≥ 0`, total compensation equal
to total payment. If (i) every non-payer loses nothing, (ii) every payer stays, after paying, at or above the level
under the ban of every position that gains from it, and (iii) the aggregate relief net of cost is at least the
deadweight `λ · Σ pay`, then every chooser weakly prefers the ban. -/
theorem compensated_ban_chosen {n : ℕ} (wPerm wBan cost concern comp pay : Fin n → ℝ) (lam : ℝ)
    (hban : ∀ i, wBan i = wPerm i - cost i + concern i + comp i - (1 + lam) * pay i)
    (hpay : ∀ i, 0 ≤ pay i) (hbal : ∑ i, comp i = ∑ i, pay i)
    (hfull : ∀ i, pay i = 0 → cost i ≤ concern i + comp i)
    (htop : ∀ i j, 0 < pay i → wPerm j < wBan j → wBan j ≤ wBan i)
    (hagg : lam * ∑ i, pay i ≤ ∑ i, (concern i - cost i)) :
    ∀ φ : ℝ → ℝ, Chooser φ → ∑ i, φ (wPerm i) ≤ ∑ i, φ (wBan i) := by
  intro φ hφ
  set d : Fin n → ℝ := fun i => wPerm i - wBan i with hd
  have hsum : ∑ i, (fun _ => (1 : ℝ)) i * d i ≤ 0 := by
    simp only [one_mul, hd, hban]
    have e : ∑ i, (wPerm i - (wPerm i - cost i + concern i + comp i - (1 + lam) * pay i)) =
        lam * ∑ i, pay i - ∑ i, (concern i - cost i) + (∑ i, pay i - ∑ i, comp i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hbal]
    linarith
  have hcom : ∀ i j, 0 < d i → d j < 0 → wBan j ≤ wBan i := by
    intro i j hi hj
    have hpi : 0 < pay i := by
      rcases (hpay i).lt_or_eq with h | h
      · exact h
      · have := hfull i h.symm
        have hb := hban i
        rw [← h] at hb
        simp only [hd] at hi
        linarith
    exact htop i j hpi (by simp only [hd] at hj; linarith)
  have := spread_prefers (fun _ => (1 : ℝ)) wBan d (fun _ => zero_le_one) hsum hcom φ hφ
  simp only [Application.EV, one_mul, hd] at this
  simpa using this

/-- Permission in the uncompensated example: the producer at 1, two concerned positions at 3. -/
def permU : Fin 3 → ℝ := ![1, 3, 3]

/-- The ban in the uncompensated example: the producer loses 1, the concerned gain 2 each. -/
def banU : Fin 3 → ℝ := ![0, 5, 5]

/-- **Without compensation the choosers split**: the ban is permission less the cost `(1, 0, 0)` plus the relief
`(0, 2, 2)`; the utilitarian prefers the ban, `min(·, 1)` (the producer's level under permission) prefers permission. -/
theorem uncompensated_split :
    (∀ i, banU i = permU i - (![1, 0, 0] : Fin 3 → ℝ) i + (![0, 2, 2] : Fin 3 → ℝ) i) ∧
      ∑ i, id (permU i) < ∑ i, id (banU i) ∧ ∑ i, min (banU i) 1 < ∑ i, min (permU i) 1 := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [banU, permU]
  · norm_num [Fin.sum_univ_three, permU, banU]
  · norm_num [Fin.sum_univ_three, permU, banU]

/-! ## 5. The burden on a balanced record -/

section Burden

variable {W : World} {C : Contract W} {E : Type} [DecidableEq E] (T : DueProcess.Trial C E)

/-- The weights of the two positions at stake: the victim, and the accused counted twice (guilty and innocent are
equally likely on balanced evidence). -/
noncomputable def wts : Fin 2 → ℝ := ![C.chance T.victim, 2 * C.chance T.accused]

/-- Acquitting: the victim harmed, the accused unpunished. -/
def acqW : Fin 2 → ℝ := ![T.wV - T.harm, T.wA]

/-- Convicting: the victim spared, the accused sanctioned. -/
def convW : Fin 2 → ℝ := ![T.wV, T.wA - T.pen]

/-- On balanced evidence a chooser's net gain from convicting is the chance of guilt times its value of the conviction
distribution less its value of the acquittal distribution. -/
theorem net_eq {e : E} (hbal : T.pG e = T.pI e) (φ : ℝ → ℝ) :
    T.net φ e = T.pG e * (Application.EV φ (wts T) (convW T) - Application.EV φ (wts T) (acqW T)) := by
  simp only [DueProcess.Trial.net, DueProcess.Trial.cost₂, DueProcess.Trial.cost₁, Application.EV,
    Fin.sum_univ_two, wts, convW, acqW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← hbal]
  ring

/-- The limit is idle: no chooser gains from convicting on `e` (every chooser weakly acquits). -/
def Idle (e : E) : Prop := ∀ φ : ℝ → ℝ, Chooser φ → T.net φ e ≤ 0

/-- The limit binds: no chooser gains from acquitting on `e`, and some chooser gains from convicting. -/
def Binds (e : E) : Prop := (∀ φ : ℝ → ℝ, Chooser φ → 0 ≤ T.net φ e) ∧ ∃ φ : ℝ → ℝ, Chooser φ ∧ 0 < T.net φ e

/-- The choosers split: one gains from convicting on `e`, another from acquitting. -/
def Split (e : E) : Prop := (∃ φ : ℝ → ℝ, Chooser φ ∧ T.net φ e < 0) ∧ ∃ φ : ℝ → ℝ, Chooser φ ∧ 0 < T.net φ e

/-- **Exactly one of the three regions holds.** -/
theorem burden_trichotomy (e : E) :
    (Idle T e ∨ Binds T e ∨ Split T e) ∧ ¬ (Idle T e ∧ Binds T e) ∧ ¬ (Idle T e ∧ Split T e) ∧
      ¬ (Binds T e ∧ Split T e) := by
  refine ⟨?_, fun ⟨hI, _, φ, hφ, hp⟩ => absurd (hI φ hφ) (not_le.2 hp),
    fun ⟨hI, _, φ, hφ, hp⟩ => absurd (hI φ hφ) (not_le.2 hp),
    fun ⟨⟨hB, _⟩, ⟨φ, hφ, hn⟩, _⟩ => absurd (hB φ hφ) (not_le.2 hn)⟩
  by_cases hI : Idle T e
  · exact Or.inl hI
  · simp only [Idle, not_forall, not_le, exists_prop] at hI
    by_cases hN : ∃ φ : ℝ → ℝ, Chooser φ ∧ T.net φ e < 0
    · exact Or.inr (Or.inr ⟨hN, hI⟩)
    · push Not at hN
      exact Or.inr (Or.inl ⟨hN, hI⟩)

/-- Some chooser gains from convicting exactly when, at some threshold, the conviction distribution's shortfall is
below the acquittal distribution's. -/
theorem convicts_iff {e : E} (hbal : T.pG e = T.pI e) (hpos : 0 < T.pG e) :
    (∃ φ : ℝ → ℝ, Chooser φ ∧ 0 < T.net φ e) ↔
      ∃ t, Application.shortfall t (wts T) (convW T) < Application.shortfall t (wts T) (acqW T) := by
  have h := Application.threshold_criterion (wts T) (acqW T) (wts T) (convW T) rfl
  constructor
  · rintro ⟨φ, hφ, hn⟩
    by_contra hc
    push Not at hc
    have := h.2 hc φ hφ
    rw [net_eq T hbal] at hn
    nlinarith
  · rintro ⟨t, ht⟩
    by_contra hc
    push Not at hc
    have : ∀ φ : ℝ → ℝ, Chooser φ → Application.EV φ (wts T) (convW T) ≤ Application.EV φ (wts T) (acqW T) :=
      fun φ hφ => by
        have := hc φ hφ
        rw [net_eq T hbal] at this
        by_contra hlt
        push Not at hlt
        nlinarith
    exact absurd (h.1 this t) (not_le.2 ht)

/-- Some chooser gains from acquitting exactly when, at some threshold, the acquittal distribution's shortfall is
below the conviction distribution's. -/
theorem acquits_iff {e : E} (hbal : T.pG e = T.pI e) (hpos : 0 < T.pG e) :
    (∃ φ : ℝ → ℝ, Chooser φ ∧ T.net φ e < 0) ↔
      ∃ t, Application.shortfall t (wts T) (acqW T) < Application.shortfall t (wts T) (convW T) := by
  have h := Application.threshold_criterion (wts T) (convW T) (wts T) (acqW T) rfl
  constructor
  · rintro ⟨φ, hφ, hn⟩
    by_contra hc
    push Not at hc
    have := h.2 hc φ hφ
    rw [net_eq T hbal] at hn
    nlinarith
  · rintro ⟨t, ht⟩
    by_contra hc
    push Not at hc
    have : ∀ φ : ℝ → ℝ, Chooser φ → Application.EV φ (wts T) (acqW T) ≤ Application.EV φ (wts T) (convW T) :=
      fun φ hφ => by
        have := hc φ hφ
        rw [net_eq T hbal] at this
        by_contra hlt
        push Not at hlt
        nlinarith
    exact absurd (h.1 this t) (not_le.2 ht)

/-- **The partition of the balanced record**. On evidence as likely under guilt as under innocence, exactly one of
idle, binds and split holds, and each is a condition on the two distributions' shortfalls: idle iff the acquittal
distribution's shortfall is at most the conviction distribution's at every threshold; binds iff the reverse holds at
every threshold and strictly at some; split iff each is strictly below the other at some threshold. -/
theorem burden_partition {e : E} (hbal : T.pG e = T.pI e) (hpos : 0 < T.pG e) :
    ((Idle T e ∨ Binds T e ∨ Split T e) ∧ ¬ (Idle T e ∧ Binds T e) ∧ ¬ (Idle T e ∧ Split T e) ∧
      ¬ (Binds T e ∧ Split T e)) ∧
    (Idle T e ↔ ∀ t, Application.shortfall t (wts T) (acqW T) ≤ Application.shortfall t (wts T) (convW T)) ∧
    (Binds T e ↔ (∀ t, Application.shortfall t (wts T) (convW T) ≤ Application.shortfall t (wts T) (acqW T)) ∧
      ∃ t, Application.shortfall t (wts T) (convW T) < Application.shortfall t (wts T) (acqW T)) ∧
    (Split T e ↔ (∃ t, Application.shortfall t (wts T) (acqW T) < Application.shortfall t (wts T) (convW T)) ∧
      ∃ t, Application.shortfall t (wts T) (convW T) < Application.shortfall t (wts T) (acqW T)) := by
  have hc := convicts_iff T hbal hpos
  have ha := acquits_iff T hbal hpos
  have hI : Idle T e ↔ ¬ ∃ φ : ℝ → ℝ, Chooser φ ∧ 0 < T.net φ e := by
    simp only [Idle, not_exists, not_and, not_lt]
  have hB : (∀ φ : ℝ → ℝ, Chooser φ → 0 ≤ T.net φ e) ↔ ¬ ∃ φ : ℝ → ℝ, Chooser φ ∧ T.net φ e < 0 := by
    simp only [not_exists, not_and, not_lt]
  refine ⟨burden_trichotomy T e, ?_, ?_, ?_⟩
  · rw [hI, hc]; push Not; exact Iff.rfl
  · rw [Binds, hB, ha, hc]; push Not; exact Iff.rfl
  · rw [Split, ha, hc]

/-- **Idle where a wrongful conviction is the more severe loss and costs the utilitarian more** (the region of
`StandardsBurdens.balanced_acquits`). -/
theorem idle_of_severe {e : E} (hbal : T.pG e = T.pI e) (hpos : 0 < T.pG e) (hS : T.Severe)
    (hc : T.cost₂ id < T.cost₁ id) : Idle T e := by
  intro φ hφ
  have h1 := T.severe_net hφ hS e
  have h2 := T.lossA_nonneg hφ
  have hid : T.net id e < 0 := by
    simp only [DueProcess.Trial.net, ← hbal]
    nlinarith
  have h3 := mul_nonpos_of_nonneg_of_nonpos h2 hid.le
  have hp := T.pen_pos
  by_contra hn
  push Not at hn
  nlinarith

/-- **Binds where the unpunished offence is the more severe loss and a wrongful acquittal costs the utilitarian
more** (the region of `StandardsBurdens.balanced_convicts`). -/
theorem binds_of_victimSevere {e : E} (hbal : T.pG e = T.pI e) (hpos : 0 < T.pG e) (hS : T.VictimSevere)
    (hc : T.cost₁ id < T.cost₂ id) : Binds T e := by
  have hid : 0 < T.net id e := by
    simp only [DueProcess.Trial.net, ← hbal]
    nlinarith
  refine ⟨fun φ hφ => ?_, id, chooser_id, hid⟩
  have h1 := T.victimSevere_net hφ hS e
  have h2 := T.lossA_nonneg hφ
  have h3 := mul_nonneg h2 hid.le
  have hp := T.pen_pos
  by_contra hn
  push Not at hn
  nlinarith

end Burden

/-! ## 6. Confiscated proceeds -/

/-- `(t − u)₊ + (t − v)₊ = max(0, t − min(u, v), 2t − u − v)`. -/
theorem two_shortfall (t u v : ℝ) :
    max (t - u) 0 + max (t - v) 0 = max (max 0 (t - min u v)) (2 * t - u - v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h]
    simp only [max_def]
    split_ifs <;> linarith
  · rw [min_eq_right h]
    simp only [max_def]
    split_ifs <;> linarith

/-- **Two equally weighted positions.** Every chooser weakly prefers `a` to `b` exactly when `a`'s lower outcome and
`a`'s total are each at least `b`'s. -/
theorem two_point_iff (a b : Fin 2 → ℝ) :
    (∀ φ : ℝ → ℝ, Chooser φ → φ (b 0) + φ (b 1) ≤ φ (a 0) + φ (a 1)) ↔
      min (b 0) (b 1) ≤ min (a 0) (a 1) ∧ b 0 + b 1 ≤ a 0 + a 1 := by
  constructor
  · intro h
    refine ⟨?_, by simpa using h id chooser_id⟩
    set c := min (b 0) (b 1)
    have hm : min (b 0) c + min (b 1) c ≤ min (a 0) c + min (a 1) c := h (fun y => min y c) (chooser_min c)
    rw [min_eq_right (min_le_left (b 0) (b 1)), min_eq_right (min_le_right (b 0) (b 1))] at hm
    have h0 := min_le_right (a 0) c
    have h1 := min_le_right (a 1) c
    refine le_min ?_ ?_
    · by_contra hlt
      push Not at hlt
      rw [min_eq_left hlt.le] at hm
      linarith
    · by_contra hlt
      push Not at hlt
      rw [min_eq_left hlt.le] at h1 hm
      linarith
  · rintro ⟨hmin, hsum⟩
    have hc := (Application.threshold_criterion (fun _ => (1 : ℝ)) a (fun _ => (1 : ℝ)) b rfl).2 fun t => by
      simp only [Application.shortfall, Fin.sum_univ_two, one_mul]
      rw [two_shortfall, two_shortfall]
      exact max_le_max (max_le_max le_rfl (by linarith)) (by linarith)
    intro φ hφ
    simpa [Application.EV, Fin.sum_univ_two] using hc φ hφ

/-- Criminal R16(2): the victim of the proceeds gets the part `x` beyond half its harm. -/
def whole (v u x : ℝ) : Fin 2 → ℝ := ![v + x, u]

/-- The alternative: half the harm, the rest to the fund, which passes `z` of it to an under-compensated victim. -/
def capped (v u z : ℝ) : Fin 2 → ℝ := ![v, u + z]

/-- **When every chooser prefers one rule**. Every chooser weakly prefers the alternative exactly when its lower
outcome is at least R16(2)'s and no less reaches the other victim than R16(2) gives the first (`x ≤ z`); and the other
way round. -/
theorem proceeds_choice (v u x z : ℝ) :
    ((∀ φ : ℝ → ℝ, Chooser φ → φ (whole v u x 0) + φ (whole v u x 1) ≤ φ (capped v u z 0) + φ (capped v u z 1)) ↔
      min (v + x) u ≤ min v (u + z) ∧ x ≤ z) ∧
    ((∀ φ : ℝ → ℝ, Chooser φ → φ (capped v u z 0) + φ (capped v u z 1) ≤ φ (whole v u x 0) + φ (whole v u x 1)) ↔
      min v (u + z) ≤ min (v + x) u ∧ z ≤ x) := by
  refine ⟨(two_point_iff _ _).trans ?_, (two_point_iff _ _).trans ?_⟩ <;>
    simp only [whole, capped, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    exact and_congr Iff.rfl ⟨fun h => by linarith, fun h => by linarith⟩

/-- **A pure transfer is a Pigou–Dalton transfer** (`z = x > 0`): every chooser prefers the alternative exactly when the
under-compensated victim is no better off than the capped victim (`u ≤ v`), every chooser prefers R16(2) exactly when
`v ≤ u`; so the choosers never split. -/
theorem proceeds_pigou_dalton (v u x : ℝ) (hx : 0 < x) :
    ((∀ φ : ℝ → ℝ, Chooser φ → φ (whole v u x 0) + φ (whole v u x 1) ≤ φ (capped v u x 0) + φ (capped v u x 1)) ↔
      u ≤ v) ∧
    ((∀ φ : ℝ → ℝ, Chooser φ → φ (capped v u x 0) + φ (capped v u x 1) ≤ φ (whole v u x 0) + φ (whole v u x 1)) ↔
      v ≤ u) := by
  obtain ⟨h1, h2⟩ := proceeds_choice v u x x
  rw [h1, h2]
  refine ⟨⟨fun ⟨h, _⟩ => ?_, fun h => ⟨(min_le_right _ _).trans (le_min h (by linarith)), le_rfl⟩⟩,
    ⟨fun ⟨h, _⟩ => ?_, fun h => ⟨(min_le_left _ _).trans (le_min (by linarith) h), le_rfl⟩⟩⟩
  · by_contra hlt
    push Not at hlt
    rw [min_eq_left (by linarith : v ≤ u + x)] at h
    have := lt_min (by linarith : v < v + x) hlt
    linarith
  · by_contra hlt
    push Not at hlt
    rw [min_eq_right (by linarith : u ≤ v + x)] at h
    have := lt_min hlt (by linarith : u < u + x)
    linarith

/-- **Where less reaches the other victim** (`z < x`): no chooser-unanimity for the alternative; every chooser prefers
R16(2) exactly when `min(v, u + z) ≤ min(v + x, u)`; otherwise the choosers split: the utilitarian strictly prefers
R16(2), `min(·, min(v, u + z))` strictly the alternative. -/
theorem proceeds_leak (v u x z : ℝ) (hz : z < x) :
    ¬ (∀ φ : ℝ → ℝ, Chooser φ → φ (whole v u x 0) + φ (whole v u x 1) ≤ φ (capped v u z 0) + φ (capped v u z 1)) ∧
    ((∀ φ : ℝ → ℝ, Chooser φ → φ (capped v u z 0) + φ (capped v u z 1) ≤ φ (whole v u x 0) + φ (whole v u x 1)) ↔
      min v (u + z) ≤ min (v + x) u) ∧
    (min (v + x) u < min v (u + z) →
      id (capped v u z 0) + id (capped v u z 1) < id (whole v u x 0) + id (whole v u x 1) ∧
      min (whole v u x 0) (min v (u + z)) + min (whole v u x 1) (min v (u + z)) <
        min (capped v u z 0) (min v (u + z)) + min (capped v u z 1) (min v (u + z))) := by
  obtain ⟨h1, h2⟩ := proceeds_choice v u x z
  refine ⟨fun h => by linarith [(h1.1 h).2], h2.trans ⟨fun h => h.1, fun h => ⟨h, hz.le⟩⟩, fun hs => ⟨?_, ?_⟩⟩
  · simp only [whole, capped, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, id]
    linarith
  · simp only [whole, capped, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    set m := min v (u + z)
    rw [min_eq_right (min_le_left v (u + z)), min_eq_right (min_le_right v (u + z))]
    have ha := min_le_right (v + x) m
    have hb := min_le_right u m
    rcases min_lt_iff.1 hs with h | h
    · have : min (v + x) m = v + x := min_eq_left (by linarith)
      linarith
    · have : min u m = u := min_eq_left (by linarith)
      linarith

end VeilAnimals
