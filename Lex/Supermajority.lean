/-
Lex.Supermajority: which voting threshold a constitution should require.

Groundwork for the constitutional chapter (amendment and entrenchment): the threshold for
ordinary laws, for amendments, and for entrenched rights. `Lex.Majority` proves May's theorem and Rae–Taylor for
symmetric costs; this module does the asymmetric case (the symmetric case appears only as a one-line corollary). It
imports only `Lex.Axioms`.

**The model.** `n` voters decide a measure by a quota rule: it passes iff at least `q` vote for it (`q = 0`: it always
passes; `q = n + 1`: it never does). A state says how many favour it, with an arbitrary chance (independent voters each
in favour with chance π, any prior over π, or anything else). Wrongful passage (passing against a voter's vote) costs
that voter `a`; wrongful rejection costs `b`; passage costs those without a vote `e` net. Behind the veil a voter does
not know which side they will be on; `cost` is the expected cost of a quota (section 1). Section 5 proves that this is
exactly how the contract under the veil (`Contract.value`, `Contract.Superior`) ranks quota laws, for every chooser
(`QuotaVote.value_eq`): a chooser `φ` acts as a utilitarian whose costs are its felt losses `felt φ a = φ 0 - φ (-a)`
and `felt φ b`.

**Premises introduced.**
* Q, `QuotaVote` (a structure over a `Contract`): the quota laws `law q`; voters of equal standing (the same chance
  `w`); a voter loses `a` when the measure passes against their vote and `b` when it fails against their vote, nothing
  otherwise; the affected non-voters (`others`: later generations, animals) lose `F₁` if it passes and `F₂` if not,
  whatever the vote; no other being is affected by the quota.
* S, `QuotaVote.AllSplits`: every split of the vote (0 to `n` in favour) has positive chance.
* Cost premises, as hypotheses where used: the sign of `a - b`, `F₁ = F₂` (non-voters unaffected by the outcome) for
  (a), and the size of the non-voters' harm for (b) and (c).

**Derived.**
(a) Generalized Rae–Taylor, exact and finite (`optimal_iff`): the expected cost is least exactly at the quotas with
`(a + b)(q - 1) ≤ a n + e ≤ (a + b) q`; with `e = 0`, `a / (a + b) ≤ q / n ≤ a / (a + b) + 1 / n` (`quota_fraction`);
the smallest such quota is `⌈(a n + e) / (a + b)⌉` (`quotaStar`). It does not depend on π or the prior
(`optimal_indep_prior`). Symmetric costs give simple majority (`atThreshold_symm_iff`, `simple_majority_optimal`);
costlier wrongful passage gives more than half (`atThreshold_costlier_passage`). In the axioms, for every chooser:
with `b ≤ a` the veil rejects every quota below the threshold (`QuotaVote.justified_ge`); with `b > 0` it rejects
"never pass" (`justified_le_n`); with `b < a` and only quota laws feasible it justifies every quota from just above
the threshold up to unanimity (`justified_of_gt`), and the utilitarian's strict optimum always
(`justified_of_util_strict`); with `a = b`, simple majority (`justified_symmetric`).
Every chooser and the utilitarian: every chooser's optimal quota is at least the utilitarian's (`chooser_quota_ge`,
`share_ge`), a more risk-averse chooser weighs the larger loss more (`share_averse`, Pratt's ordering), and the maximin
chooser picks unanimity (`maximin_optimal_iff`). So the veil fixes a band, from the utilitarian quota to unanimity.

(b) Entrenchment. Unanimity is the one optimal quota iff `(n - 1) b < a` (`unanimity_unique_iff`); a lexical priority
on avoiding wrongful passage gives unanimity (`lexical_unanimity`). In the axioms: if `(n - 1) b < a`, every justified
quota law is unanimity (`entrenchment`, `unanimity_justified`); short of that it need not be
(`unanimity_not_needed`). Unamendable provisions: if repealing a provision harms the non-voters (`F₁ ≥ b`) more than the
most it could give the voters, `w b n < m F₁`, every justified quota law never passes the repeal (`unamendable`,
`unamendable_justified`); if instead `m F₁ < w b n` with `F₁ ≤ b`, the veil rejects "never" (`never_rejected`).

(c) The status quo. The label carries no weight: read from the other side, the rule with quota `q` is the rule with
quota `n + 1 - q` for the negation, the costs swapped (`cost_relabel`, `atThreshold_relabel`). When wrongful rejection
is the larger loss the optimal quota is at most a bare majority, and below a half with margin
(`atThreshold_costlier_rejection`, `atThreshold_minority`); in the axioms the veil then rejects every quota above the
threshold (`justified_le`) and justifies those from 1 to just below it (`justified_of_lt`). When keeping the status quo
harms the non-voters more than the measure could cost the voters (`w a n < m F₂`, `F₂ ≥ a`), the veil takes the
measure out of the vote, quota 0 (`duty_to_act`, `duty_justified`). Thresholds follow the side that bears the
irreversible harm, not the side that is the status quo.

(d) Buchanan–Tullock (utilitarian only). Strictly rising decision costs lower the optimal quota
(`decision_costs_lower`). With every split equally likely (weight `c` each, as a uniform prior over π gives) and a
decision cost `κ` per vote required, the optimum is the threshold with `e` lowered by `κ / c` (`bt_optimal_iff`,
`bt_exists`). With a costless status quo and no decision costs, unanimity (`wicksell`); with `a c < κ < a n c`, every
optimum is interior (`bt_interior`).

**Needed and consistent** (section 6: a world where every axiom of `Lex.Axioms` and premises Q and S hold, with five
voters and one non-voter of the next generation): a binding supermajority (`supermajority_model`: 4 and 5 of 5
justified, 3 not); the asymmetry is needed (`symmetric_model`: with `a = b`, 3 justified, 4 not); entrenchment
(`entrenchment_model`) and its premise needed (`below_entrenchment_model`); unamendability (`unamendable_model`) and
its premise needed (`amendable_model`); the duty to act (`duty_model`); a quota below a majority (`minority_model`).

**Not derivable.** (1) The costs `a`, `b` of a class of decisions and the non-voters' harm: valuations and facts, to be
fixed once per class. (2) The point within the band: when `b < a`, every quota from just above the utilitarian
threshold to unanimity is justified (`justified_of_gt`): the cautious chooser blocks the lower ones, the utilitarian
the higher. **Suggested priority rule, below the veil (a tie-break): the quota is `⌊n a / (a + b)⌋ + 1`, the smallest
quota strictly above the utilitarian threshold, the bottom of the band, with `a` and `b` fixed once per class of
decision; irreversibility enters through `a`, not by moving up the band.** It differs from `⌈n a / (a + b)⌉` only when
`n a / (a + b)` is a whole number: a quota at the threshold itself passes the measure at an exact tie, where (with
`b < a`) every chooser weakly prefers failing and the cautious chooser strictly, so the veil rejects it where a tie can
occur (`Lex.WeightedSupermajority.threshold_rejected`; the band of `justified_of_gt` starts strictly above the
threshold). Reason: the top of the band is the choice of a chooser who counts wrongful rejection as no loss at all
(`maximin_optimal_iff`), and taking it everywhere would entrench every status quo whose change is only slightly
riskier than keeping it.
-/
import Lex.Axioms

open Finset

namespace Lex.Supermajority

open Contract (chain_up chain_down le_of_steps chord felt felt_id felt_nonneg felt_ratio_of_concave felt_min
  superior_irrefl)

/-! ## 1. Quota rules and their expected cost -/

/-- **The threshold condition.** The quota `q` (the measure passes iff at least `q` of the `n` voters are for it)
sits at the threshold `a n + e`: one vote fewer does not reach it and `q` votes do,
`(a + b) (q - 1) ≤ a n + e ≤ (a + b) q`. The end quotas need one side only: `q = 0` (always pass) the upper one,
`q = n + 1` (never pass) the lower one. -/
def AtThreshold (n : ℕ) (a b e : ℝ) (q : ℕ) : Prop :=
  (q = 0 ∨ (a + b) * ((q : ℝ) - 1) ≤ a * n + e) ∧ (q = n + 1 ∨ a * n + e ≤ (a + b) * q)

section Quota

variable {σ : Type*} (S : Finset σ) (pr : σ → ℝ) (cnt : σ → ℕ) (n : ℕ)

/-- **The expected cost of the quota `q`.** The states `s ∈ S` have weights `pr s`; in the state `s`, `cnt s` of the
`n` voters favour the measure. Under the quota `q` the measure passes iff `q ≤ cnt s`. Passing costs `a` to each voter
against it (`n - cnt s` of them) and `e` net to those without a vote; failing costs `b` to each voter in favour.
Behind the veil a voter is any of the `n` with equal chance, so this sum, divided by `n`, is the expected cost to a
voter who does not know whether they will favour the measure (the utilitarian chooser's cost). The weights are
arbitrary: independent voters each in favour with chance `π`, any prior over `π`, or any other distribution. -/
noncomputable def cost (a b e : ℝ) (q : ℕ) : ℝ :=
  ∑ s ∈ S, pr s * (if q ≤ cnt s then a * ((n : ℝ) - cnt s) + e else b * cnt s)

/-- The weight of the states in which exactly `k` voters favour the measure. -/
noncomputable def mass (k : ℕ) : ℝ := ∑ s ∈ S with cnt s = k, pr s

/-- The quota `q` is optimal: no quota has a lower expected cost. -/
def Optimal (a b e : ℝ) (q : ℕ) : Prop := ∀ m, cost S pr cnt n a b e q ≤ cost S pr cnt n a b e m

variable {S pr cnt n}

/-- **One more vote needed.** Raising the quota from `q` to `q + 1` changes the outcome only where exactly `q` voters
favour the measure: it then fails instead of passing, which saves `a (n - q) + e` and costs `b q`. So the cost
changes by the weight of that split times `(a + b) q - (a n + e)`. -/
theorem cost_succ {a b e : ℝ} {q : ℕ} :
    cost S pr cnt n a b e (q + 1) =
      cost S pr cnt n a b e q + mass S pr cnt q * ((a + b) * q - (a * n + e)) := by
  unfold cost mass
  rw [Finset.sum_filter, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases lt_trichotomy (cnt s) q with h | h | h
  · have h1 : ¬ (q + 1 ≤ cnt s) := by omega
    have h2 : ¬ (q ≤ cnt s) := by omega
    have h3 : ¬ (cnt s = q) := by omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    ring
  · have h1 : ¬ (q + 1 ≤ cnt s) := by omega
    have h2 : q ≤ cnt s := by omega
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h, h]
    ring
  · have h1 : q + 1 ≤ cnt s := by omega
    have h2 : q ≤ cnt s := by omega
    have h3 : ¬ (cnt s = q) := by omega
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3]
    ring

/-- The weight of a split is never negative. -/
theorem mass_nonneg (hpr : ∀ s ∈ S, 0 ≤ pr s) (k : ℕ) : 0 ≤ mass S pr cnt k :=
  Finset.sum_nonneg fun s hs => hpr s (Finset.mem_filter.1 hs).1

/-- No state has more than `n` voters in favour, so the splits beyond `n` have no weight. -/
theorem mass_eq_zero (hcnt : ∀ s ∈ S, cnt s ≤ n) {k : ℕ} (hk : n < k) : mass S pr cnt k = 0 :=
  Finset.sum_eq_zero fun s hs => by
    have h1 := hcnt s (Finset.mem_filter.1 hs).1
    exact absurd (Finset.mem_filter.1 hs).2 (by omega)

/-- **Every quota above `n` is the same rule** (never pass): its cost is that of `n + 1`. -/
theorem cost_eq_of_gt (hcnt : ∀ s ∈ S, cnt s ≤ n) {a b e : ℝ} {q : ℕ} (hq : n < q) :
    cost S pr cnt n a b e q = cost S pr cnt n a b e (n + 1) := by
  unfold cost
  refine Finset.sum_congr rfl fun s hs => ?_
  have h := hcnt s hs
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- A step up in the quota does not raise the cost while `(a + b) j ≤ a n + e`. -/
theorem step_nonpos (hpr : ∀ s ∈ S, 0 ≤ pr s) {a b e : ℝ} {j : ℕ} (hj : (a + b) * j ≤ a * n + e) :
    cost S pr cnt n a b e (j + 1) ≤ cost S pr cnt n a b e j := by
  rw [cost_succ]
  have := mul_nonneg (mass_nonneg (cnt := cnt) hpr j) (sub_nonneg.2 hj)
  linarith

/-- A step up in the quota does not lower the cost once `a n + e ≤ (a + b) j`. -/
theorem step_nonneg (hpr : ∀ s ∈ S, 0 ≤ pr s) {a b e : ℝ} {j : ℕ} (hj : a * n + e ≤ (a + b) * j) :
    cost S pr cnt n a b e j ≤ cost S pr cnt n a b e (j + 1) := by
  rw [cost_succ]
  have := mul_nonneg (mass_nonneg (cnt := cnt) hpr j) (sub_nonneg.2 hj)
  linarith

/-- **(a) The optimal quota, for any weights.** A quota at the threshold (`AtThreshold`) has the least expected cost
of all quotas, whatever the chance `π` that a voter favours the measure and whatever the prior over `π`. -/
theorem optimal_of_atThreshold (hpr : ∀ s ∈ S, 0 ≤ pr s) (hcnt : ∀ s ∈ S, cnt s ≤ n) {a b e : ℝ}
    (hab : 0 ≤ a + b) {q : ℕ} (h : AtThreshold n a b e q) : Optimal S pr cnt n a b e q := by
  intro m
  refine le_of_steps (f := cost S pr cnt n a b e) (fun j hj => ?_) (fun j hj => ?_) m
  · rcases h.1 with h0 | h1
    · exact absurd hj (by omega)
    · refine step_nonpos hpr ?_
      have hjq : (j : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hj
      have := mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ q - 1 by linarith) hab
      linarith
  · rcases le_or_gt j n with hjn | hjn
    · rcases h.2 with h0 | h2
      · exact absurd hjn (by omega)
      · refine step_nonneg hpr ?_
        have hqj : (q : ℝ) ≤ j := by exact_mod_cast hj
        have := mul_le_mul_of_nonneg_left hqj hab
        linarith
    · rw [cost_succ, mass_eq_zero hcnt hjn, zero_mul, add_zero]

/-- **(a) Generalized Rae–Taylor, exact and finite.** If every split of the vote has positive chance, a quota
`q ≤ n + 1` is optimal **iff** it sits at the threshold: `(a + b)(q - 1) ≤ a n + e ≤ (a + b) q`. With `e = 0`:
`a / (a + b) ≤ q / n ≤ a / (a + b) + 1 / n`. The optimal quota depends on the costs alone, never on `π` or the prior
over it. -/
theorem optimal_iff (hpr : ∀ s ∈ S, 0 ≤ pr s) (hcnt : ∀ s ∈ S, cnt s ≤ n) {a b e : ℝ} (hab : 0 ≤ a + b)
    (hpos : ∀ k ≤ n, 0 < mass S pr cnt k) {q : ℕ} (hq : q ≤ n + 1) :
    Optimal S pr cnt n a b e q ↔ AtThreshold n a b e q := by
  refine ⟨fun hopt => ⟨?_, ?_⟩, optimal_of_atThreshold hpr hcnt hab⟩
  · rcases Nat.eq_zero_or_pos q with h0 | hq0
    · exact Or.inl h0
    · right
      obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
      by_contra hc
      push Not at hc
      push_cast at hc
      have h1 := hopt j
      rw [cost_succ] at h1
      have hm := hpos j (by omega)
      have : 0 < mass S pr cnt j * ((a + b) * j - (a * n + e)) := mul_pos hm (by linarith)
      linarith
  · rcases eq_or_ne q (n + 1) with h0 | hne
    · exact Or.inl h0
    · right
      by_contra hc
      push Not at hc
      have h1 := hopt (q + 1)
      rw [cost_succ] at h1
      have hm := hpos q (by omega)
      have : mass S pr cnt q * ((a + b) * q - (a * n + e)) < 0 := mul_neg_of_pos_of_neg hm (by linarith)
      linarith

/-- **The optimum does not depend on the prior.** Two weightings that give every split positive chance have the same
optimal quotas. -/
theorem optimal_indep_prior {pr' : σ → ℝ} (hpr : ∀ s ∈ S, 0 ≤ pr s) (hpr' : ∀ s ∈ S, 0 ≤ pr' s)
    (hcnt : ∀ s ∈ S, cnt s ≤ n) {a b e : ℝ} (hab : 0 ≤ a + b) (hpos : ∀ k ≤ n, 0 < mass S pr cnt k)
    (hpos' : ∀ k ≤ n, 0 < mass S pr' cnt k) {q : ℕ} (hq : q ≤ n + 1) :
    Optimal S pr cnt n a b e q ↔ Optimal S pr' cnt n a b e q := by
  rw [optimal_iff hpr hcnt hab hpos hq, optimal_iff hpr' hcnt hab hpos' hq]

/-- **A quota strictly inside the threshold is the unique optimum.** If every split has positive chance,
`q ≤ n`, one vote fewer falls strictly short of `a n + e` and `q` votes strictly clear it, then every other quota
costs strictly more. -/
theorem cost_lt_of_strict (hpr : ∀ s ∈ S, 0 ≤ pr s) (hcnt : ∀ s ∈ S, cnt s ≤ n)
    (hpos : ∀ k ≤ n, 0 < mass S pr cnt k) {a b e : ℝ} (hab : 0 ≤ a + b) {q : ℕ} (hqn : q ≤ n)
    (h1 : q = 0 ∨ (a + b) * ((q : ℝ) - 1) < a * n + e) (h2 : a * n + e < (a + b) * q) {q' : ℕ}
    (hne : q' ≠ q) : cost S pr cnt n a b e q < cost S pr cnt n a b e q' := by
  have below : ∀ j < q, cost S pr cnt n a b e (j + 1) < cost S pr cnt n a b e j := by
    intro j hj
    rw [cost_succ]
    rcases h1 with h0 | h1
    · omega
    · have hjq : (j : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hj
      have := mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ q - 1 by linarith) hab
      have hm := hpos j (by omega)
      have : mass S pr cnt j * ((a + b) * j - (a * n + e)) < 0 := mul_neg_of_pos_of_neg hm (by linarith)
      linarith
  have above : ∀ j, q ≤ j → cost S pr cnt n a b e j ≤ cost S pr cnt n a b e (j + 1) := by
    intro j hj
    rcases le_or_gt j n with hjn | hjn
    · refine step_nonneg hpr ?_
      have hqj : (q : ℝ) ≤ j := by exact_mod_cast hj
      have := mul_le_mul_of_nonneg_left hqj hab
      linarith
    · rw [cost_succ, mass_eq_zero hcnt hjn, zero_mul, add_zero]
  rcases lt_or_gt_of_ne hne with h | h
  · exact (chain_down (f := cost S pr cnt n a b e) h fun j _ hj => (below j hj).le).trans_lt (below q' h)
  · have hq : cost S pr cnt n a b e q < cost S pr cnt n a b e (q + 1) := by
      rw [cost_succ]
      have := mul_pos (hpos q hqn) (sub_pos.2 h2)
      linarith
    exact hq.trans_le (chain_up (f := cost S pr cnt n a b e) h fun j hj _ => above j (by omega))

end Quota

/-- **The smallest optimal quota in closed form**: `⌈(a n + e) / (a + b)⌉`, at most `n + 1`. With `e = 0` it is the
smallest quota `q` with `q / n ≥ a / (a + b)`. (It minimizes the expected cost; where `(a n + e) / (a + b)` is a whole
number at most `n`, the next quota is optimal too, and the suggested default is that next one,
`⌊(a n + e) / (a + b)⌋ + 1`: see the header.) -/
noncomputable def quotaStar (n : ℕ) (a b e : ℝ) : ℕ := min ⌈(a * n + e) / (a + b)⌉₊ (n + 1)

/-- The closed form sits at the threshold, so it is optimal (`optimal_of_atThreshold`). -/
theorem atThreshold_quotaStar {n : ℕ} {a b e : ℝ} (hab : 0 < a + b) : AtThreshold n a b e (quotaStar n a b e) := by
  have hxe : (a + b) * ((a * n + e) / (a + b)) = a * n + e := mul_div_cancel₀ _ hab.ne'
  have hle : quotaStar n a b e ≤ ⌈(a * n + e) / (a + b)⌉₊ := min_le_left _ _
  constructor
  · rcases Nat.eq_zero_or_pos (quotaStar n a b e) with h0 | hpos
    · exact Or.inl h0
    · right
      have hlt : quotaStar n a b e - 1 < ⌈(a * n + e) / (a + b)⌉₊ := by omega
      have h2 : ((quotaStar n a b e - 1 : ℕ) : ℝ) < (a * n + e) / (a + b) := Nat.lt_ceil.1 hlt
      rw [Nat.cast_sub (by omega), Nat.cast_one] at h2
      calc (a + b) * ((quotaStar n a b e : ℝ) - 1) ≤ (a + b) * ((a * n + e) / (a + b)) :=
            mul_le_mul_of_nonneg_left h2.le hab.le
        _ = a * n + e := hxe
  · by_cases hc : ⌈(a * n + e) / (a + b)⌉₊ ≤ n + 1
    · right
      have : quotaStar n a b e = ⌈(a * n + e) / (a + b)⌉₊ := min_eq_left hc
      rw [this]
      calc a * n + e = (a + b) * ((a * n + e) / (a + b)) := hxe.symm
        _ ≤ (a + b) * ⌈(a * n + e) / (a + b)⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hab.le
    · left
      exact min_eq_right (by omega)

/-- The closed-form quota is a quota of the rule: at most `n + 1`. -/
theorem quotaStar_le (n : ℕ) (a b e : ℝ) : quotaStar n a b e ≤ n + 1 := min_le_right _ _

/-! ## 2. What the threshold says -/

/-- **(a) Symmetric costs give simple majority** (Rae–Taylor; `Lex.Majority` treats this case in full). With
`a = b`, the quotas at the threshold are exactly those with `n ≤ 2 q ≤ n + 2`: for odd `n` the simple majority
`(n + 1) / 2` alone, for even `n` either `n / 2` or `n / 2 + 1`. -/
theorem atThreshold_symm_iff {n : ℕ} {a : ℝ} (ha : 0 < a) {q : ℕ} :
    AtThreshold n a a 0 q ↔ n ≤ 2 * q ∧ 2 * q ≤ n + 2 := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rcases h2 with h2 | h2
      · omega
      · have : (n : ℝ) ≤ 2 * q := by nlinarith
        exact_mod_cast this
    · rcases h1 with h1 | h1
      · omega
      · have : 2 * (q : ℝ) ≤ n + 2 := by nlinarith
        exact_mod_cast this
  · rintro ⟨h1, h2⟩
    have h1' : (n : ℝ) ≤ 2 * q := by exact_mod_cast h1
    have h2' : 2 * (q : ℝ) ≤ n + 2 := by exact_mod_cast h2
    exact ⟨Or.inr (by nlinarith), Or.inr (by nlinarith)⟩

/-- **(a) Simple majority is optimal under symmetric costs**, for every weighting of the splits. -/
theorem simple_majority_optimal {σ : Type*} {S : Finset σ} {pr : σ → ℝ} {cnt : σ → ℕ} {n : ℕ}
    (hpr : ∀ s ∈ S, 0 ≤ pr s) (hcnt : ∀ s ∈ S, cnt s ≤ n) {a : ℝ} (ha : 0 < a) :
    Optimal S pr cnt n a a 0 (n / 2 + 1) :=
  optimal_of_atThreshold hpr hcnt (by linarith) (atThreshold_symm_iff ha |>.2 ⟨by omega, by omega⟩)

/-- **(a) Costlier wrongful passage gives more than a majority.** If wrongly passing costs more than wrongly
rejecting (`b < a`) and passing costs those without a vote nothing net (`e ≥ 0` at least), every optimal quota is
more than half the voters: `n < 2 q`. -/
theorem atThreshold_costlier_passage {n : ℕ} {a b e : ℝ} (hba : b < a) (hb : 0 ≤ b) (he : 0 ≤ e) (hn : 0 < n)
    {q : ℕ} (h : AtThreshold n a b e q) : n < 2 * q := by
  rcases h.2 with h2 | h2
  · omega
  · by_contra hc
    push Not at hc
    have hc' : 2 * (q : ℝ) ≤ n := by exact_mod_cast hc
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_left hc' (by linarith : (0 : ℝ) ≤ a + b), mul_pos (sub_pos.2 hba) hn']

/-- **(a) The optimal quota as a fraction.** Away from the end quotas, an optimal quota satisfies
`a / (a + b) ≤ q / n ≤ a / (a + b) + 1 / n` (with `e = 0`): the veil's quota is the share `a / (a + b)` of the voters,
rounded up. -/
theorem quota_fraction {n : ℕ} {a b : ℝ} (hab : 0 < a + b) (hn : 0 < n) {q : ℕ} (hq0 : q ≠ 0) (hq1 : q ≠ n + 1)
    (h : AtThreshold n a b 0 q) : a / (a + b) ≤ q / n ∧ (q : ℝ) / n ≤ a / (a + b) + 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases h with ⟨h1 | h1, h2 | h2⟩
  · exact absurd h1 hq0
  · exact absurd h1 hq0
  · exact absurd h2 hq1
  · constructor
    · rw [div_le_div_iff₀ hab hn']
      linarith
    · have h3 : ((q : ℝ) - 1) / n ≤ a / (a + b) := by
        rw [div_le_div_iff₀ hn' hab]
        linarith
      have h4 : (q : ℝ) / n = ((q : ℝ) - 1) / n + 1 / n := by
        rw [← add_div, sub_add_cancel]
      linarith

/-- **(c) Costlier wrongful rejection gives at most a bare majority.** If wrongly rejecting costs more than wrongly
passing (`a < b`) and failing costs those without a vote nothing net (`e ≤ 0`), every optimal quota has
`2 q ≤ n + 1`: no supermajority. -/
theorem atThreshold_costlier_rejection {n : ℕ} {a b e : ℝ} (hab : a < b) (ha : 0 ≤ a) (he : e ≤ 0) (hn : 0 < n)
    {q : ℕ} (h : AtThreshold n a b e q) : 2 * q ≤ n + 1 := by
  rcases h.1 with h1 | h1
  · omega
  · by_contra hc
    push Not at hc
    have hc2 : n + 2 ≤ 2 * q := by omega
    have hc' : (n : ℝ) + 2 ≤ 2 * q := by exact_mod_cast hc2
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_left hc' (by linarith : (0 : ℝ) ≤ a + b), mul_pos (sub_pos.2 hab) hn']

/-- **(c) The quota falls below a half.** If wrongly rejecting costs enough more than wrongly passing,
`2 (a + b) ≤ n (b - a)`, and `e ≤ 0`, every optimal quota is at most half the voters: a minority can pass the
measure. -/
theorem atThreshold_minority {n : ℕ} {a b e : ℝ} (hab : 0 < a + b) (he : e ≤ 0)
    (hmargin : 2 * (a + b) ≤ n * (b - a)) {q : ℕ} (h : AtThreshold n a b e q) : 2 * q ≤ n := by
  rcases h.1 with h1 | h1
  · omega
  · have : 2 * (q : ℝ) ≤ n := by nlinarith
    exact_mod_cast this

/-- **(b) Unanimity, exactly.** With `0 < b`, `0 ≤ a`, `e = 0` and `n ≥ 1`: if wrongly passing costs more than
`n - 1` times wrongly rejecting, unanimity (`q = n`) is the one quota at the threshold. -/
theorem atThreshold_unanimity_iff {n : ℕ} {a b : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hn : 0 < n)
    (hlex : ((n : ℝ) - 1) * b < a) {q : ℕ} (hq : q ≤ n + 1) : AtThreshold n a b 0 q ↔ q = n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · rintro ⟨h1, h2⟩
    have hne : q ≠ n + 1 := by
      rintro rfl
      rcases h1 with h1 | h1
      · omega
      · push_cast at h1
        nlinarith
    rcases h2 with h2 | h2
    · exact absurd h2 hne
    · have hq' : (q : ℝ) ≤ n + 1 := by exact_mod_cast hq
      have hgt : (n : ℝ) < q + 1 := by nlinarith
      have : n < q + 1 := by exact_mod_cast hgt
      omega
  · rintro rfl
    refine ⟨Or.inr ?_, Or.inr ?_⟩ <;> nlinarith

/-- **(b) The bound is sharp.** If wrongly passing costs at most `n - 1` times wrongly rejecting, the closed-form
optimal quota is at most `n - 1`: unanimity is not needed. -/
theorem quotaStar_le_of_le {n : ℕ} {a b : ℝ} (hab : 0 < a + b) (hn : 0 < n) (h : a ≤ ((n : ℝ) - 1) * b) :
    quotaStar n a b 0 ≤ n - 1 := by
  refine (min_le_left _ _).trans (Nat.ceil_le.2 ?_)
  rw [Nat.cast_sub hn, Nat.cast_one, add_zero, div_le_iff₀ hab]
  nlinarith

section Entrench

variable {σ : Type*} {S : Finset σ} {pr : σ → ℝ} {cnt : σ → ℕ} {n : ℕ}

/-- **(b) Entrenchment: when unanimity is the one optimal quota.** If every split has positive chance, `0 < b`,
`0 ≤ a`, `e = 0` and `n ≥ 1`, then unanimity is the one optimal quota **iff** wrongly passing costs more than `n - 1`
times wrongly rejecting: `(n - 1) b < a`. As `a / b` grows the optimal quota rises to unanimity, and it reaches it
at this finite ratio. -/
theorem unanimity_unique_iff (hpr : ∀ s ∈ S, 0 ≤ pr s) (hcnt : ∀ s ∈ S, cnt s ≤ n)
    (hpos : ∀ k ≤ n, 0 < mass S pr cnt k) {a b : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hn : 0 < n) :
    (∀ q ≤ n + 1, Optimal S pr cnt n a b 0 q ↔ q = n) ↔ ((n : ℝ) - 1) * b < a := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hq := quotaStar_le_of_le (by linarith) hn hc
    have hopt := optimal_of_atThreshold hpr hcnt (by linarith)
      (atThreshold_quotaStar (n := n) (e := 0) (by linarith : 0 < a + b))
    have := (h _ (quotaStar_le n a b 0)).1 hopt
    omega
  · intro hlex q hq
    rw [optimal_iff hpr hcnt (by linarith) hpos hq]
    exact atThreshold_unanimity_iff hb ha hn hlex hq

/-- **(b) Lexical priority gives unanimity.** A chooser who ranks avoiding wrongful passage lexically first (an
irreversible violation outweighs any number of wrongful rejections) first minimizes the risk of wrongful passage
(`cost` with `a, b = 1, 0`) and then, among those quotas, the risk of wrongful rejection (`cost` with `a, b = 0, 1`).
If every split has positive chance and `n ≥ 1`, unanimity is the one quota that does both. -/
theorem lexical_unanimity (hpr : ∀ s ∈ S, 0 ≤ pr s) (hcnt : ∀ s ∈ S, cnt s ≤ n)
    (hpos : ∀ k ≤ n, 0 < mass S pr cnt k) (hn : 0 < n) {q : ℕ} (hq : q ≤ n + 1) :
    (Optimal S pr cnt n 1 0 0 q ∧ ∀ m ≤ n + 1, Optimal S pr cnt n 1 0 0 m →
      cost S pr cnt n 0 1 0 q ≤ cost S pr cnt n 0 1 0 m) ↔ q = n := by
  have key : ∀ m ≤ n + 1, Optimal S pr cnt n 1 0 0 m ↔ n ≤ m := by
    intro m hm
    rw [optimal_iff hpr hcnt (by norm_num) hpos hm]
    constructor
    · rintro ⟨-, h2 | h2⟩
      · omega
      · have : (n : ℝ) ≤ m := by linarith
        exact_mod_cast this
    · intro h
      have h' : (n : ℝ) ≤ m := by exact_mod_cast h
      have hm' : (m : ℝ) ≤ n + 1 := by exact_mod_cast hm
      exact ⟨Or.inr (by linarith), Or.inr (by linarith)⟩
  have hstep : cost S pr cnt n 0 1 0 n < cost S pr cnt n 0 1 0 (n + 1) := by
    rw [cost_succ]
    have := hpos n le_rfl
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith
  constructor
  · rintro ⟨h1, h2⟩
    have hnq := (key q hq).1 h1
    rcases (show q = n ∨ q = n + 1 by omega) with h | h
    · exact h
    · subst h
      exact absurd (h2 n (by omega) ((key n (by omega)).2 le_rfl)) (not_le.2 hstep)
  · intro hqn
    rw [hqn]
    refine ⟨(key n (by omega)).2 le_rfl, fun m hm hopt => ?_⟩
    have := (key m hm).1 hopt
    rcases (show m = n ∨ m = n + 1 by omega) with h | h
    · rw [h]
    · rw [h]
      exact hstep.le

/-- **(c) The status quo is a label.** Reading the same rule from the other side: the measure fails under the quota
`q` exactly when its negation (keeping the status quo) has at least `n + 1 - q` votes. The expected cost is then the
cost of the quota `n + 1 - q` for the negation, with the two costs swapped and `e` negated, plus the constant `e`.
So a supermajority for change is a sub-majority for the status quo: which side is called the status quo carries no
weight of its own. -/
theorem cost_relabel (hcnt : ∀ s ∈ S, cnt s ≤ n) (a b e : ℝ) {q : ℕ} (hq : q ≤ n + 1) :
    cost S pr cnt n a b e q =
      e * ∑ s ∈ S, pr s + cost S pr (fun s => n - cnt s) n b a (-e) (n + 1 - q) := by
  unfold cost
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hk := hcnt s hs
  have hcast : ((n - cnt s : ℕ) : ℝ) = n - cnt s := Nat.cast_sub hk
  by_cases h : q ≤ cnt s
  · have h' : ¬ (n + 1 - q ≤ n - cnt s) := by omega
    rw [ite_eq_left h, ite_eq_right h', hcast]
    ring
  · have h' : n + 1 - q ≤ n - cnt s := by omega
    rw [ite_eq_right h, ite_eq_left h', hcast]
    ring

end Entrench

/-- **(c) The threshold is symmetric between the sides.** The quota `q` sits at the threshold for passing the measure
iff the quota `n + 1 - q` sits at the threshold for passing its negation, with the costs swapped and `e` negated. -/
theorem atThreshold_relabel {n : ℕ} {a b e : ℝ} {q : ℕ} (hq : q ≤ n + 1) :
    AtThreshold n a b e q ↔ AtThreshold n b a (-e) (n + 1 - q) := by
  have hc : ((n + 1 - q : ℕ) : ℝ) = n + 1 - q := by
    rw [Nat.cast_sub hq]
    push_cast
    ring
  unfold AtThreshold
  rw [hc]
  have k1 : (q = 0 ∨ (a + b) * ((q : ℝ) - 1) ≤ a * n + e) ↔
      (n + 1 - q = n + 1 ∨ b * n + -e ≤ (b + a) * ((n : ℝ) + 1 - q)) := by
    constructor
    · rintro (h | h)
      · exact Or.inl (by omega)
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl (by omega)
      · exact Or.inr (by linarith)
  have k2 : (q = n + 1 ∨ a * n + e ≤ (a + b) * q) ↔
      (n + 1 - q = 0 ∨ (b + a) * ((n : ℝ) + 1 - q - 1) ≤ b * n + -e) := by
    constructor
    · rintro (h | h)
      · exact Or.inl (by omega)
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl (by omega)
      · exact Or.inr (by linarith)
  exact ⟨fun ⟨h1, h2⟩ => ⟨k2.1 h2, k1.1 h1⟩, fun ⟨h1, h2⟩ => ⟨k1.2 h2, k2.2 h1⟩⟩

/-! ## 3. Every chooser

The loss a chooser feels (`Contract.felt φ x = φ 0 - φ (-x)`), its basic facts (`Contract.felt_id`,
`Contract.felt_nonneg`, `Contract.felt_ratio_of_concave`, `Contract.felt_min`) and the chord (`Contract.chord`) are
in the core; this module first stated them. -/

/-- An increasing chooser feels a larger loss at least as much. -/
theorem felt_mono {φ : ℝ → ℝ} (hφ : Monotone φ) {x y : ℝ} (h : x ≤ y) : felt φ x ≤ felt φ y :=
  sub_le_sub_left (hφ (by linarith)) _

/-- **Larger losses loom larger, per unit.** For a concave `g`, at any level `c`, the loss felt per unit lost does
not fall as the loss grows: for `0 ≤ y ≤ x`, `x (g c - g (c - y)) ≤ y (g c - g (c - x))`. -/
theorem felt_ratio_at {g : ℝ → ℝ} (hg : ConcaveOn ℝ Set.univ g) (c : ℝ) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    x * (g c - g (c - y)) ≤ y * (g c - g (c - x)) := by
  have h := chord hg (u := c - x) (t := c - y) (v := c) (by linarith) (by linarith)
  simp only [sub_sub_cancel, sub_sub_sub_cancel_left] at h
  linarith

/-- **Every chooser weighs the larger loss at least as heavily as the utilitarian.** If `b ≤ a`, every chooser's
share of the felt costs that falls on wrongful passage, `felt a / (felt a + felt b)`, is at least the utilitarian's
`a / (a + b)`. -/
theorem share_ge {φ : ℝ → ℝ} (hφ : Chooser φ) {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    a * (felt φ a + felt φ b) ≤ (a + b) * felt φ a := by
  have := felt_ratio_of_concave hφ.2 hb hab
  linarith

/-- **More risk aversion, a higher quota (Pratt's ordering).** If `g` is a chooser, `g ∘ φ` is more averse to risk
than `φ`. For `0 ≤ b ≤ a` the more averse chooser's ratio of felt costs is at least `φ`'s:
`felt φ a · felt (g ∘ φ) b ≤ felt φ b · felt (g ∘ φ) a`, so its share on wrongful passage, and with it its threshold,
is at least `φ`'s. -/
theorem share_averse {φ g : ℝ → ℝ} (hφ : Monotone φ) (hg : Chooser g) {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    felt φ a * felt (g ∘ φ) b ≤ felt φ b * felt (g ∘ φ) a := by
  have e : ∀ x, felt (g ∘ φ) x = g (φ 0) - g (φ 0 - felt φ x) := fun x => by
    simp [felt, sub_sub_cancel]
  rw [e, e]
  exact felt_ratio_at hg.2 (φ 0) (felt_nonneg hφ hb) (felt_mono hφ hab)

/-- **Thresholds compared, upward.** If the utilitarian's step at `j` does not raise the cost
(`(a + b) j ≤ a n + e`), neither does the step of a chooser with felt costs `A, B, E` whose ratio on the larger loss is
at least the utilitarian's (`a B ≤ b A`, `e A ≤ a E`). -/
theorem threshold_up {a b e A B E j n : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hj : 0 ≤ j)
    (hAB : a * B ≤ b * A) (hE : e * A ≤ a * E) (h : (a + b) * j ≤ a * n + e) : (A + B) * j ≤ A * n + E := by
  have h1 : a * B * j ≤ b * A * j := mul_le_mul_of_nonneg_right hAB hj
  have h2 : A * ((a + b) * j) ≤ A * (a * n + e) := mul_le_mul_of_nonneg_left h hA
  have h3 : a * ((A + B) * j) ≤ a * (A * n + E) := by nlinarith
  exact le_of_mul_le_mul_left h3 ha

/-- **Thresholds compared, downward.** If the utilitarian's step at `j ≤ n` does not lower the cost
(`a n + e ≤ (a + b) j`), neither does the step of a chooser with felt costs `A, B, E` whose ratio on the larger loss
`b` is at least the utilitarian's (`b A ≤ a B`, `b E ≤ B e`). -/
theorem threshold_down {a b e A B E j n : ℝ} (hb : 0 < b) (hB : 0 ≤ B) (hjn : j ≤ n)
    (hAB : b * A ≤ a * B) (hE : b * E ≤ B * e) (h : a * n + e ≤ (a + b) * j) : A * n + E ≤ (A + B) * j := by
  have h1 : b * A * (n - j) ≤ a * B * (n - j) := mul_le_mul_of_nonneg_right hAB (by linarith)
  have h2 : B * (a * n + e) ≤ B * ((a + b) * j) := mul_le_mul_of_nonneg_left h hB
  have h3 : b * (A * n + E) ≤ b * ((A + B) * j) := by nlinarith
  exact le_of_mul_le_mul_left h3 hb

section Choosers

variable {σ : Type*} {S : Finset σ} {pr : σ → ℝ} {cnt : σ → ℕ} {n : ℕ}

/-- **(a) Every chooser's optimal quota is at least the utilitarian's.** If wrongful passage is the larger loss
(`b ≤ a`), then every chooser `φ` (felt costs `felt φ a`, `felt φ b`) that is not indifferent puts every optimal quota
at or above the utilitarian threshold: `a n ≤ (a + b) q`. Risk aversion over the larger loss raises the quota. -/
theorem chooser_quota_ge (hpr : ∀ s ∈ S, 0 ≤ pr s) (hcnt : ∀ s ∈ S, cnt s ≤ n)
    (hpos : ∀ k ≤ n, 0 < mass S pr cnt k) {φ : ℝ → ℝ} (hφ : Chooser φ) {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a)
    (hfelt : 0 < felt φ a + felt φ b) {q : ℕ} (hq : q ≤ n + 1)
    (hopt : Optimal S pr cnt n (felt φ a) (felt φ b) 0 q) : a * n ≤ (a + b) * q := by
  have hs := share_ge hφ hb hab
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases ((optimal_iff hpr hcnt hfelt.le hpos hq).1 hopt).2 with h | h
  · subst h
    push_cast
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ a + b),
      mul_le_mul_of_nonneg_right hs hn0]

/-- **(b) The cautious chooser picks unanimity.** For the maximin chooser at the level `-b` (`φ = min · (-b)`) and
`0 ≤ b < a`, if every split has positive chance, the optimal quotas are exactly unanimity and "never" (`q ≥ n`),
whatever the ratio `a / b`. So as choosers grow more averse to the larger loss, their quotas run from the
utilitarian's up to unanimity. -/
theorem maximin_optimal_iff (hpr : ∀ s ∈ S, 0 ≤ pr s) (hcnt : ∀ s ∈ S, cnt s ≤ n)
    (hpos : ∀ k ≤ n, 0 < mass S pr cnt k) {a b : ℝ} (hb : 0 ≤ b) (hab : b < a) {q : ℕ} (hq : q ≤ n + 1) :
    Optimal S pr cnt n (felt (fun x => min x (-b)) a) (felt (fun x => min x (-b)) b) 0 q ↔ n ≤ q := by
  obtain ⟨h1, h2⟩ := felt_min hb hab.le
  rw [h1, h2, optimal_iff hpr hcnt (by linarith) hpos hq]
  have hq' : (q : ℝ) ≤ n + 1 := by exact_mod_cast hq
  constructor
  · rintro ⟨-, h | h⟩
    · omega
    · have : (n : ℝ) ≤ q := by nlinarith
      exact_mod_cast this
  · intro h
    have h' : (n : ℝ) ≤ q := by exact_mod_cast h
    refine ⟨Or.inr ?_, Or.inr ?_⟩ <;> nlinarith

/-! ## 4. Decision costs (Buchanan–Tullock), utilitarian -/

/-- **(d) Decision costs lower the quota.** If assembling a larger coalition costs strictly more (`D` strictly
increasing), every quota that minimizes expected cost plus decision cost lies at or below any quota that minimizes
the expected cost alone. -/
theorem decision_costs_lower {f D : ℕ → ℝ} {q₀ q : ℕ} (hq₀ : ∀ m, f q₀ ≤ f m) (hD : StrictMono D)
    (hq : ∀ m, f q + D q ≤ f m + D m) : q ≤ q₀ := by
  by_contra h
  push Not at h
  have h1 := hq q₀
  have h2 := hq₀ q
  have h3 := hD h
  linarith

/-- **(d) Buchanan–Tullock, exactly.** With every split equally likely (weight `c > 0` each, which is what a uniform
prior over `π` gives) and a decision cost `κ ≥ 0` per vote the quota requires, a quota `q ≤ n + 1` minimizes expected
cost plus decision cost iff it sits at the threshold with `e` lowered by `κ / c`: decision costs act as a cost of
failing to act, and lower the quota by `κ / (c (a + b))` votes. -/
theorem bt_optimal_iff (hcnt : ∀ s ∈ S, cnt s ≤ n) {c κ a b e : ℝ} (hc : 0 < c)
    (hκ : 0 ≤ κ) (hab : 0 ≤ a + b) (hunif : ∀ k ≤ n, mass S pr cnt k = c) {q : ℕ} (hq : q ≤ n + 1) :
    (∀ m, cost S pr cnt n a b e q + κ * q ≤ cost S pr cnt n a b e m + κ * m) ↔
      AtThreshold n a b (e - κ / c) q := by
  have hk : c * (κ / c) = κ := mul_div_cancel₀ κ hc.ne'
  have hstep : ∀ j ≤ n, cost S pr cnt n a b e (j + 1) + κ * ((j + 1 : ℕ) : ℝ) =
      cost S pr cnt n a b e j + κ * j + c * ((a + b) * j - (a * n + (e - κ / c))) := by
    intro j hj
    rw [cost_succ, hunif j hj]
    push_cast
    linear_combination (-1 : ℝ) * hk
  have hstep' : ∀ j, n < j → cost S pr cnt n a b e (j + 1) + κ * ((j + 1 : ℕ) : ℝ) =
      cost S pr cnt n a b e j + κ * j + κ := by
    intro j hj
    rw [cost_succ, mass_eq_zero hcnt hj]
    push_cast
    ring
  constructor
  · intro hopt
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos q with h0 | hq0
      · exact Or.inl h0
      · right
        obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
        by_contra hcon
        push Not at hcon
        push_cast at hcon
        have h1 := hopt j
        rw [hstep j (by omega)] at h1
        have : 0 < c * ((a + b) * j - (a * n + (e - κ / c))) := mul_pos hc (by linarith)
        linarith
    · rcases eq_or_ne q (n + 1) with h0 | hne
      · exact Or.inl h0
      · right
        by_contra hcon
        push Not at hcon
        have h1 := hopt (q + 1)
        rw [hstep q (by omega)] at h1
        have : c * ((a + b) * q - (a * n + (e - κ / c))) < 0 := mul_neg_of_pos_of_neg hc (by linarith)
        linarith
  · intro h m
    refine le_of_steps (f := fun q => cost S pr cnt n a b e q + κ * q) (fun j hj => ?_) (fun j hj => ?_) m
    · show cost S pr cnt n a b e (j + 1) + κ * ((j + 1 : ℕ) : ℝ) ≤ cost S pr cnt n a b e j + κ * j
      rcases h.1 with h0 | h1
      · exact absurd hj (by omega)
      · rw [hstep j (by omega)]
        have hjq : (j : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hj
        have := mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ q - 1 by linarith) hab
        have : c * ((a + b) * j - (a * n + (e - κ / c))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith)
        linarith
    · show cost S pr cnt n a b e j + κ * j ≤ cost S pr cnt n a b e (j + 1) + κ * ((j + 1 : ℕ) : ℝ)
      rcases le_or_gt j n with hjn | hjn
      · rcases h.2 with h0 | h2
        · exact absurd hjn (by omega)
        · rw [hstep j hjn]
          have hqj : (q : ℝ) ≤ j := by exact_mod_cast hj
          have := mul_le_mul_of_nonneg_left hqj hab
          have : 0 ≤ c * ((a + b) * j - (a * n + (e - κ / c))) := mul_nonneg hc.le (by linarith)
          linarith
      · rw [hstep' j hjn]
        linarith

/-- **(d) A Buchanan–Tullock optimum exists**: the closed-form quota for the lowered threshold. -/
theorem bt_exists (hcnt : ∀ s ∈ S, cnt s ≤ n) {c κ a b e : ℝ} (hc : 0 < c)
    (hκ : 0 ≤ κ) (hab : 0 < a + b) (hunif : ∀ k ≤ n, mass S pr cnt k = c) :
    ∃ q ≤ n + 1, ∀ m, cost S pr cnt n a b e q + κ * q ≤ cost S pr cnt n a b e m + κ * m :=
  ⟨quotaStar n a b (e - κ / c), quotaStar_le _ _ _ _,
    (bt_optimal_iff hcnt hc hκ hab.le hunif (quotaStar_le _ _ _ _)).2 (atThreshold_quotaStar hab)⟩

/-- **(d) Without decision costs, unanimity (Wicksell).** If only wrongful passage costs anything (`b = 0`, `e = 0`:
the status quo is taken to be costless, as Buchanan and Tullock's external costs are), unanimity is optimal. -/
theorem wicksell (hpr : ∀ s ∈ S, 0 ≤ pr s) (hcnt : ∀ s ∈ S, cnt s ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    Optimal S pr cnt n a 0 0 n :=
  optimal_of_atThreshold hpr hcnt (by linarith) ⟨Or.inr (by linarith), Or.inr (by linarith)⟩

/-- **(d) The interior optimum.** Buchanan and Tullock's case (`b = 0`, `e = 0`), every split equally likely (weight
`c`), decision cost `κ` per vote required: if `a c < κ < a n c`, every optimal quota is interior, `1 ≤ q < n`.
Neither "any one voter suffices" nor unanimity is optimal. -/
theorem bt_interior (hcnt : ∀ s ∈ S, cnt s ≤ n) {c κ a : ℝ} (hc : 0 < c)
    (ha : 0 < a) (hlo : a * c < κ) (hhi : κ < a * n * c) (hunif : ∀ k ≤ n, mass S pr cnt k = c) {q : ℕ}
    (hq : q ≤ n + 1) (hopt : ∀ m, cost S pr cnt n a 0 0 q + κ * q ≤ cost S pr cnt n a 0 0 m + κ * m) :
    1 ≤ q ∧ q < n := by
  have h := (bt_optimal_iff hcnt hc ((mul_pos ha hc).trans hlo).le (by linarith) hunif hq).1 hopt
  have hk1 : a < κ / c := by rw [lt_div_iff₀ hc]; linarith
  have hk2 : κ / c < a * n := by rw [div_lt_iff₀ hc]; linarith
  obtain ⟨h1, h2⟩ := h
  rcases h2 with h2 | h2
  · subst h2
    rcases h1 with h1 | h1
    · omega
    · push_cast at h1
      nlinarith
  · constructor
    · by_contra h0
      push Not at h0
      have hq0 : q = 0 := by omega
      subst hq0
      push_cast at h2
      linarith
    · rcases h1 with h1 | h1
      · subst h1
        push_cast at h2
        linarith
      · by_contra hge
        push Not at hge
        have : (n : ℝ) ≤ q := by exact_mod_cast hge
        nlinarith

end Choosers

/-! ## 5. The bridge: the contract under the veil ranks quota laws by these costs -/

/-- **Premise Q (a vote on a measure, behind the veil).** The laws `law q` decide a measure by the quota `q`: it
passes in the state `s` iff at least `q` of the `voters` favour it there (`favours`). The voters have equal standing
(the same chance `w`). A voter loses `a` when the measure passes against their vote and `b` when it fails against
their vote, and nothing otherwise. The non-voters the measure affects (`others`: later generations, animals) lose
`F₁` if it passes and `F₂` if it fails, whatever the vote; every other being is unaffected by the quota. Welfare is
measured from the level of no loss, which loses nothing for results about every chooser (a chooser shifted by a
constant is a chooser). -/
structure QuotaVote {W : World} (C : Contract W) where
  voters : Finset W.Being
  others : Finset W.Being
  disjoint : Disjoint voters others
  w : ℝ
  w_pos : 0 < w
  chance_voter : ∀ v ∈ voters, C.chance v = w
  favours : C.State → W.Being → Bool
  law : ℕ → C.Law
  a : ℝ
  b : ℝ
  F₁ : ℝ
  F₂ : ℝ
  welfare_voter : ∀ q s v, v ∈ voters → C.welfare (law q) s v =
    if q ≤ (voters.filter fun u => favours s u = true).card then (if favours s v = true then 0 else -a)
    else (if favours s v = true then -b else 0)
  welfare_other : ∀ q s v, v ∈ others → C.welfare (law q) s v =
    if q ≤ (voters.filter fun u => favours s u = true).card then -F₁ else -F₂
  welfare_rest : ∀ q s v, v ∉ voters → v ∉ others → C.welfare (law q) s v = C.welfare (law 0) s v

namespace QuotaVote

variable {W : World} {C : Contract W} (Q : QuotaVote C)

/-- How many voters favour the measure in the state `s`. -/
def count (s : C.State) : ℕ := (Q.voters.filter fun u => Q.favours s u = true).card

/-- The number of voters. -/
def n : ℕ := Q.voters.card

/-- The weight behind the veil of the non-voters the measure affects. -/
noncomputable def m : ℝ := ∑ o ∈ Q.others, C.chance o

/-- **The expected cost of the quota `q` to the chooser `φ`** behind the veil: the cost of section 1 with the felt
losses `w · felt φ a`, `w · felt φ b`, and the non-voters' net felt loss from passage `m (φ (-F₂) - φ (-F₁))`. -/
noncomputable def costφ (φ : ℝ → ℝ) (q : ℕ) : ℝ :=
  cost C.states C.prob Q.count Q.n (Q.w * felt φ Q.a) (Q.w * felt φ Q.b) (Q.m * (φ (-Q.F₂) - φ (-Q.F₁))) q

/-- **Premise S (every split of the vote is possible):** for each `k ≤ n` some state has exactly `k` voters in
favour. Independent voters each in favour with a chance strictly between 0 and 1 (or any prior over that chance)
satisfy it. -/
def AllSplits : Prop := ∀ k ≤ Q.n, ∃ s, Q.count s = k

/-- The voter welfare clause, stated with `count`. -/
theorem welfare_voter' (q : ℕ) (s : C.State) (v : W.Being) (hv : v ∈ Q.voters) :
    C.welfare (Q.law q) s v = if q ≤ Q.count s then (if Q.favours s v = true then 0 else -Q.a)
      else (if Q.favours s v = true then -Q.b else 0) :=
  Q.welfare_voter q s v hv

/-- The non-voter welfare clause, stated with `count`. -/
theorem welfare_other' (q : ℕ) (s : C.State) (v : W.Being) (hv : v ∈ Q.others) :
    C.welfare (Q.law q) s v = if q ≤ Q.count s then -Q.F₁ else -Q.F₂ :=
  Q.welfare_other q s v hv

set_option linter.unusedSectionVars false in
include Q in
/-- No state has a negative weight. -/
theorem prob_nonneg : ∀ s ∈ C.states, 0 ≤ C.prob s := fun s _ => (C.prob_pos s).le

/-- No state has more voters in favour than there are voters. -/
theorem count_le : ∀ s ∈ C.states, Q.count s ≤ Q.n := fun _ _ => Finset.card_filter_le _ _

/-- The non-voters' weight is not negative. -/
theorem m_nonneg : 0 ≤ Q.m := Finset.sum_nonneg fun o _ => (C.chance_pos o).le

/-- Under premise S every split has positive weight. -/
theorem mass_pos (h : Q.AllSplits) {k : ℕ} (hk : k ≤ Q.n) : 0 < mass C.states C.prob Q.count k := by
  obtain ⟨s, hs⟩ := h k hk
  exact Finset.sum_pos' (fun s _ => (C.prob_pos s).le)
    ⟨s, Finset.mem_filter.2 ⟨C.mem_states s, hs⟩, C.prob_pos s⟩

/-- One more vote needed, for the chooser `φ`. -/
theorem costφ_succ (φ : ℝ → ℝ) (j : ℕ) : Q.costφ φ (j + 1) = Q.costφ φ j +
    mass C.states C.prob Q.count j * (Q.w * ((felt φ Q.a + felt φ Q.b) * j - felt φ Q.a * Q.n) -
      Q.m * (φ (-Q.F₂) - φ (-Q.F₁))) := by
  unfold costφ
  rw [cost_succ]
  ring

/-- Every quota above `n` costs every chooser what "never" (`n + 1`) costs. -/
theorem costφ_eq_of_gt (φ : ℝ → ℝ) {q : ℕ} (hq : Q.n < q) : Q.costφ φ q = Q.costφ φ (Q.n + 1) :=
  cost_eq_of_gt Q.count_le hq

open Classical in
/-- What every quota law gives the beings it does not concern, and the constant part of the rest. -/
noncomputable def base (T : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∑ s ∈ C.states, (C.prob s * (Q.w * Q.n * φ 0 + Q.m * φ (-Q.F₂)) +
    ∑ v ∈ W.upto T \ (Q.voters ∪ Q.others), C.prob s * C.chance v * φ (C.welfare (Q.law 0) s v))

open Classical in
/-- **The veil's value of a quota law, state by state.** -/
theorem state_eq {T : ℕ} (hT : Q.voters ∪ Q.others ⊆ W.upto T) (φ : ℝ → ℝ) (q : ℕ) (s : C.State) :
    ∑ v ∈ W.upto T, C.prob s * C.chance v * φ (C.welfare (Q.law q) s v) =
      (C.prob s * (Q.w * Q.n * φ 0 + Q.m * φ (-Q.F₂)) +
        ∑ v ∈ W.upto T \ (Q.voters ∪ Q.others), C.prob s * C.chance v * φ (C.welfare (Q.law 0) s v)) -
      C.prob s * (if q ≤ Q.count s then Q.w * felt φ Q.a * ((Q.n : ℝ) - Q.count s) +
          Q.m * (φ (-Q.F₂) - φ (-Q.F₁)) else Q.w * felt φ Q.b * Q.count s) := by
  rw [← Finset.sum_sdiff hT, Finset.sum_union Q.disjoint]
  have hrest : ∑ v ∈ W.upto T \ (Q.voters ∪ Q.others), C.prob s * C.chance v * φ (C.welfare (Q.law q) s v) =
      ∑ v ∈ W.upto T \ (Q.voters ∪ Q.others), C.prob s * C.chance v * φ (C.welfare (Q.law 0) s v) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' := (Finset.mem_sdiff.1 hv).2
    rw [Finset.mem_union, not_or] at hv'
    rw [Q.welfare_rest q s v hv'.1 hv'.2]
  have hoth : ∑ v ∈ Q.others, C.prob s * C.chance v * φ (C.welfare (Q.law q) s v) =
      C.prob s * Q.m * φ (if q ≤ Q.count s then -Q.F₁ else -Q.F₂) := by
    have : ∀ v ∈ Q.others, C.prob s * C.chance v * φ (C.welfare (Q.law q) s v) =
        C.prob s * φ (if q ≤ Q.count s then -Q.F₁ else -Q.F₂) * C.chance v := by
      intro v hv
      rw [Q.welfare_other' q s v hv]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    unfold m
    ring
  have hvot : ∑ v ∈ Q.voters, C.prob s * C.chance v * φ (C.welfare (Q.law q) s v) =
      C.prob s * Q.w * ((Q.count s : ℝ) * φ (if q ≤ Q.count s then 0 else -Q.b) +
        ((Q.n : ℝ) - Q.count s) * φ (if q ≤ Q.count s then -Q.a else 0)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Q.voters (fun u => Q.favours s u = true)]
    have h1 : ∀ v ∈ Q.voters.filter (fun u => Q.favours s u = true),
        C.prob s * C.chance v * φ (C.welfare (Q.law q) s v) =
          C.prob s * Q.w * φ (if q ≤ Q.count s then 0 else -Q.b) := by
      intro v hv
      obtain ⟨hv, hf⟩ := Finset.mem_filter.1 hv
      rw [Q.chance_voter v hv, Q.welfare_voter' q s v hv, ite_eq_left hf, ite_eq_left hf]
    have h2 : ∀ v ∈ Q.voters.filter (fun u => ¬ Q.favours s u = true),
        C.prob s * C.chance v * φ (C.welfare (Q.law q) s v) =
          C.prob s * Q.w * φ (if q ≤ Q.count s then -Q.a else 0) := by
      intro v hv
      obtain ⟨hv, hf⟩ := Finset.mem_filter.1 hv
      rw [Q.chance_voter v hv, Q.welfare_voter' q s v hv, ite_eq_right hf, ite_eq_right hf]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
      nsmul_eq_mul]
    have hcard := Finset.card_filter_add_card_filter_not (s := Q.voters) (fun u => Q.favours s u = true)
    have hc : ((Q.voters.filter fun u => ¬ Q.favours s u = true).card : ℝ) = Q.n - Q.count s := by
      have : ((Q.voters.filter fun u => Q.favours s u = true).card : ℝ) +
          ((Q.voters.filter fun u => ¬ Q.favours s u = true).card : ℝ) = (Q.voters.card : ℝ) := by
        exact_mod_cast hcard
      show _ = (Q.voters.card : ℝ) - ((Q.voters.filter fun u => Q.favours s u = true).card : ℝ)
      linarith
    rw [hc]
    show ((Q.voters.filter fun u => Q.favours s u = true).card : ℝ) * _ + _ = _
    unfold count
    ring
  rw [hrest, hoth, hvot]
  unfold felt
  split_ifs <;> ring

open Classical in
/-- **The bridge.** Over every horizon that includes the voters and the affected non-voters, the veil's value of the
quota law `q` to the chooser `φ` (`Contract.value`) is a constant less `costφ φ q`. -/
theorem value_eq {T : ℕ} (hT : Q.voters ∪ Q.others ⊆ W.upto T) (φ : ℝ → ℝ) (q : ℕ) :
    C.value T φ (Q.law q) = Q.base T φ - Q.costφ φ q := by
  unfold Contract.value base costφ cost
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => Q.state_eq hT φ q s

open Classical in
/-- Every long enough horizon includes the voters and the affected non-voters. -/
theorem eventually_covers : ∀ᶠ T in Filter.atTop, Q.voters ∪ Q.others ⊆ W.upto T :=
  Filter.eventually_atTop.2 ⟨(Q.voters ∪ Q.others).sup W.gen, fun _ hT _ hv =>
    W.mem_upto.2 ((Finset.le_sup hv).trans hT)⟩

/-- **A quota law that costs every chooser no more, and the utilitarian less, is superior.** -/
theorem superior_of {q q' : ℕ} (h : ∀ φ, Chooser φ → Q.costφ φ q' ≤ Q.costφ φ q)
    (hs : Q.costφ id q' < Q.costφ id q) : C.Superior (Q.law q') (Q.law q) :=
  ⟨fun φ hφ => Q.eventually_covers.mono fun T hT => by
      rw [Q.value_eq hT, Q.value_eq hT]
      linarith [h φ hφ],
    id, chooser_id, Q.eventually_covers.mono fun T hT => by
      rw [Q.value_eq hT, Q.value_eq hT]
      linarith⟩

/-- **A quota law that some chooser finds costlier is not superior.** -/
theorem not_superior_of {q q' : ℕ} {φ : ℝ → ℝ} (hφ : Chooser φ) (h : Q.costφ φ q < Q.costφ φ q') :
    ¬ C.Superior (Q.law q') (Q.law q) := by
  rintro ⟨hp, -⟩
  obtain ⟨T, hT, hT'⟩ := ((hp φ hφ).and Q.eventually_covers).exists
  rw [Q.value_eq hT', Q.value_eq hT'] at hT
  linarith

/-- **A quota law that costs every chooser the same is not superior.** -/
theorem not_superior_of_eq {q q' : ℕ} (h : ∀ φ, Q.costφ φ q' = Q.costφ φ q) :
    ¬ C.Superior (Q.law q') (Q.law q) := by
  rintro ⟨-, φ, -, hs⟩
  obtain ⟨T, hT, hT'⟩ := (hs.and Q.eventually_covers).exists
  rw [Q.value_eq hT', Q.value_eq hT', h φ] at hT
  exact lt_irrefl _ hT


/-! ### The veil's verdicts on quota laws -/

/-- **The utilitarian's strict optimum is justified.** Under premises Q and S, with `F₁ = F₂` and `0 ≤ a + b`, if
`q ≤ n`, one vote fewer falls strictly short of `a n` and `q` votes strictly clear it, and every feasible law is a
quota law, then the quota law `q` is justified: against every other quota the utilitarian strictly prefers it. -/
theorem justified_of_util_strict (hF : Q.F₁ = Q.F₂) (hab : 0 ≤ Q.a + Q.b) (hall : Q.AllSplits)
    (honly : ∀ l ∈ C.feasible, ∃ q', l = Q.law q') {q : ℕ} (hfeas : Q.law q ∈ C.feasible) (hqn : q ≤ Q.n)
    (h1 : q = 0 ∨ (Q.a + Q.b) * ((q : ℝ) - 1) < Q.a * Q.n) (h2 : Q.a * Q.n < (Q.a + Q.b) * q) :
    C.Justified (Q.law q) := by
  have hw := Q.w_pos
  refine ⟨hfeas, fun l hl hsup => ?_⟩
  obtain ⟨q', rfl⟩ := honly l hl
  rcases eq_or_ne q' q with h | h
  · rw [h] at hsup
    exact superior_irrefl _ hsup
  · refine Q.not_superior_of chooser_id ?_ hsup
    unfold costφ
    rw [felt_id, felt_id, hF, sub_self, mul_zero]
    refine cost_lt_of_strict Q.prob_nonneg Q.count_le (fun k hk => Q.mass_pos hall hk)
      (by nlinarith) hqn ?_ (by nlinarith) h
    rcases h1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by nlinarith)

/-- **(a) The veil rejects every quota below the utilitarian threshold when wrongful passage is the larger loss.**
Under premises Q and S, if the measure leaves the non-voters as they are whether it passes or fails (`F₁ = F₂`) and
`0 ≤ b ≤ a`, a justified quota law has `a n ≤ (a + b) q`: requiring one more vote would be weakly better for every
chooser and strictly better for the utilitarian. -/
theorem justified_ge (hF : Q.F₁ = Q.F₂) (hb : 0 ≤ Q.b) (hab : Q.b ≤ Q.a) (hall : Q.AllSplits) {q : ℕ}
    (hfeas : Q.law (q + 1) ∈ C.feasible) (hJ : C.Justified (Q.law q)) : Q.a * Q.n ≤ (Q.a + Q.b) * q := by
  by_contra hc
  push Not at hc
  have ha : 0 < Q.a := by
    by_contra ha
    push Not at ha
    have h1 : Q.a = 0 := le_antisymm ha (hb.trans hab)
    have h2 : Q.b = 0 := le_antisymm (hab.trans ha) hb
    rw [h1, h2] at hc
    simp at hc
  have hqn : q ≤ Q.n := by
    by_contra h
    push Not at h
    have : (Q.n : ℝ) < q := by exact_mod_cast h
    nlinarith
  refine hJ.2 _ hfeas (Q.superior_of (fun φ hφ => ?_) ?_)
  · rw [Q.costφ_succ, hF, sub_self, mul_zero, sub_zero]
    have hA := felt_nonneg hφ.1 (hb.trans hab)
    have key : (felt φ Q.a + felt φ Q.b) * q ≤ felt φ Q.a * Q.n + 0 :=
      threshold_up (e := 0) ha hA (Nat.cast_nonneg q) (felt_ratio_of_concave hφ.2 hb hab) (by simp) (by linarith)
    have hm := mass_nonneg (cnt := Q.count) Q.prob_nonneg q
    have hX : Q.w * ((felt φ Q.a + felt φ Q.b) * q - felt φ Q.a * Q.n) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos Q.w_pos.le (by linarith)
    nlinarith [mul_nonneg hm (neg_nonneg.2 hX)]
  · rw [Q.costφ_succ, felt_id, felt_id, hF, sub_self, mul_zero, sub_zero]
    have hm := Q.mass_pos hall hqn
    have : 0 < mass C.states C.prob Q.count q * (Q.w * (Q.a * Q.n - (Q.a + Q.b) * q)) :=
      mul_pos hm (mul_pos Q.w_pos (by linarith))
    nlinarith

/-- **(c) The mirror: the veil rejects every quota above the utilitarian threshold when wrongful rejection is the
larger loss.** Under premises Q and S, with `F₁ = F₂` and `0 ≤ a ≤ b`, a justified quota law `q ≤ n + 1` has
`q = 0` or `(a + b)(q - 1) ≤ a n`: requiring one vote fewer would be weakly better for every chooser and strictly
better for the utilitarian. -/
theorem justified_le (hF : Q.F₁ = Q.F₂) (ha : 0 ≤ Q.a) (hab : Q.a ≤ Q.b) (hall : Q.AllSplits) {q : ℕ}
    (hq : q ≤ Q.n + 1) (hfeas : Q.law (q - 1) ∈ C.feasible) (hJ : C.Justified (Q.law q)) :
    q = 0 ∨ (Q.a + Q.b) * ((q : ℝ) - 1) ≤ Q.a * Q.n := by
  rcases Nat.eq_zero_or_pos q with h0 | hq0
  · exact Or.inl h0
  right
  by_contra hc
  push Not at hc
  obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hfeas
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hc
  have hjn : j ≤ Q.n := by omega
  have hb : 0 < Q.b := by
    by_contra hb
    push Not at hb
    have h1 : Q.b = 0 := le_antisymm hb (ha.trans hab)
    have h2 : Q.a = 0 := le_antisymm (hab.trans hb) ha
    rw [h1, h2] at hc
    simp at hc
  refine hJ.2 _ hfeas (Q.superior_of (fun φ hφ => ?_) ?_)
  · rw [Q.costφ_succ, hF, sub_self, mul_zero, sub_zero]
    have hB := felt_nonneg hφ.1 (ha.trans hab)
    have hjn' : (j : ℝ) ≤ Q.n := by exact_mod_cast hjn
    have key : felt φ Q.a * Q.n + 0 ≤ (felt φ Q.a + felt φ Q.b) * j :=
      threshold_down (e := 0) hb hB hjn' (felt_ratio_of_concave hφ.2 ha hab) (by simp) (by linarith)
    have hm := mass_nonneg (cnt := Q.count) Q.prob_nonneg j
    have hX : 0 ≤ Q.w * ((felt φ Q.a + felt φ Q.b) * j - felt φ Q.a * Q.n) :=
      mul_nonneg Q.w_pos.le (by linarith)
    nlinarith [mul_nonneg hm hX]
  · rw [Q.costφ_succ, felt_id, felt_id, hF, sub_self, mul_zero, sub_zero]
    have hm := Q.mass_pos hall hjn
    have : 0 < mass C.states C.prob Q.count j * (Q.w * ((Q.a + Q.b) * j - Q.a * Q.n)) :=
      mul_pos hm (mul_pos Q.w_pos (by linarith))
    linarith

/-- **The veil rejects "never pass" when rejection costs anything.** Under premises Q and S, with `F₁ = F₂`,
`0 < b` and `n ≥ 1`, a justified quota law has `q ≤ n`: unanimity is weakly better for every chooser than
never passing, and strictly better for the utilitarian. -/
theorem justified_le_n (hF : Q.F₁ = Q.F₂) (hb : 0 < Q.b) (hn : 0 < Q.n) (hall : Q.AllSplits)
    {q : ℕ} (hfeas : Q.law Q.n ∈ C.feasible) (hJ : C.Justified (Q.law q)) : q ≤ Q.n := by
  by_contra hc
  push Not at hc
  have hstep : ∀ φ, Chooser φ → ∀ j, Q.n ≤ j → Q.costφ φ j ≤ Q.costφ φ (j + 1) := by
    intro φ hφ j hj
    rw [Q.costφ_succ, hF, sub_self, mul_zero, sub_zero]
    rcases eq_or_lt_of_le hj with h | h
    · rw [← h]
      have hm := mass_nonneg (cnt := Q.count) Q.prob_nonneg Q.n
      have hB := felt_nonneg hφ.1 hb.le
      have hX : 0 ≤ Q.w * ((felt φ Q.a + felt φ Q.b) * Q.n - felt φ Q.a * Q.n) := by
        have e : (felt φ Q.a + felt φ Q.b) * Q.n - felt φ Q.a * Q.n = felt φ Q.b * Q.n := by ring
        rw [e]
        exact mul_nonneg Q.w_pos.le (mul_nonneg hB (Nat.cast_nonneg _))
      nlinarith [mul_nonneg hm hX]
    · rw [mass_eq_zero Q.count_le h, zero_mul, add_zero]
  refine hJ.2 _ hfeas (Q.superior_of
    (fun φ hφ => chain_up (f := Q.costφ φ) hc.le fun j hj _ => hstep φ hφ j hj) ?_)
  have h1 : Q.costφ id Q.n < Q.costφ id (Q.n + 1) := by
    rw [Q.costφ_succ, felt_id, felt_id, hF, sub_self, mul_zero, sub_zero]
    have hm := Q.mass_pos hall le_rfl
    have hn' : (0 : ℝ) < Q.n := by exact_mod_cast hn
    have : 0 < mass C.states C.prob Q.count Q.n * (Q.w * ((Q.a + Q.b) * Q.n - Q.a * Q.n)) :=
      mul_pos hm (mul_pos Q.w_pos (by nlinarith))
    linarith
  exact h1.trans_le (chain_up (f := Q.costφ id) (Nat.succ_le_of_lt hc)
    fun j hj _ => hstep id chooser_id j (by omega))

/-- **The veil rejects "always pass" when passage costs anything.** Under premises Q and S, with `F₁ = F₂`,
`0 < a` and `n ≥ 1`, a justified quota law has `1 ≤ q`. -/
theorem justified_pos (hF : Q.F₁ = Q.F₂) (ha : 0 < Q.a) (hn : 0 < Q.n) (hall : Q.AllSplits)
    {q : ℕ} (hfeas : Q.law 1 ∈ C.feasible) (hJ : C.Justified (Q.law q)) : 1 ≤ q := by
  by_contra hc
  have hq : q = 0 := by omega
  subst hq
  have hn' : (0 : ℝ) < Q.n := by exact_mod_cast hn
  refine hJ.2 _ hfeas (Q.superior_of (fun φ hφ => ?_) ?_)
  · rw [show (1 : ℕ) = 0 + 1 from rfl, Q.costφ_succ, hF, sub_self, mul_zero, sub_zero]
    have hA := felt_nonneg hφ.1 ha.le
    have hm := mass_nonneg (cnt := Q.count) Q.prob_nonneg 0
    have hX : Q.w * ((felt φ Q.a + felt φ Q.b) * ((0 : ℕ) : ℝ) - felt φ Q.a * Q.n) ≤ 0 := by
      rw [Nat.cast_zero, mul_zero, zero_sub]
      exact mul_nonpos_of_nonneg_of_nonpos Q.w_pos.le (neg_nonpos.2 (mul_nonneg hA hn'.le))
    nlinarith [mul_nonneg hm (neg_nonneg.2 hX)]
  · rw [show (1 : ℕ) = 0 + 1 from rfl, Q.costφ_succ, felt_id, felt_id, hF, sub_self, mul_zero, sub_zero]
    have hm := Q.mass_pos hall (Nat.zero_le _)
    have : 0 < mass C.states C.prob Q.count 0 * (Q.w * (Q.a * Q.n)) :=
      mul_pos hm (mul_pos Q.w_pos (mul_pos ha hn'))
    push_cast
    linarith

/-- **(a) The band the veil justifies, when wrongful passage is the larger loss.** Under premises Q and S, with
`F₁ = F₂`, `0 ≤ b < a`, and only quota laws feasible: every quota strictly above the utilitarian threshold, up to
unanimity (`a n < (a + b) q`, `q ≤ n`), is justified. Against a lower quota the cautious chooser `min · (-b)`
strictly prefers it; against a higher one the utilitarian does. -/
theorem justified_of_gt (hF : Q.F₁ = Q.F₂) (hb : 0 ≤ Q.b) (hab : Q.b < Q.a) (hall : Q.AllSplits)
    (honly : ∀ l ∈ C.feasible, ∃ q', l = Q.law q') {q : ℕ} (hfeas : Q.law q ∈ C.feasible)
    (hlo : Q.a * Q.n < (Q.a + Q.b) * q) (hhi : q ≤ Q.n) : C.Justified (Q.law q) := by
  have hw := Q.w_pos
  refine ⟨hfeas, fun l hl hsup => ?_⟩
  obtain ⟨q', rfl⟩ := honly l hl
  rcases lt_trichotomy q' q with h | rfl | h
  · obtain ⟨h1, h2⟩ := felt_min hb hab.le
    have hstep : ∀ j, j < Q.n →
        Q.costφ (fun x => min x (-Q.b)) (j + 1) < Q.costφ (fun x => min x (-Q.b)) j := by
      intro j hj
      rw [Q.costφ_succ, h1, h2, hF, sub_self, mul_zero, sub_zero]
      have hm := Q.mass_pos hall hj.le
      have hj' : (j : ℝ) < Q.n := by exact_mod_cast hj
      have : mass C.states C.prob Q.count j * (Q.w * ((Q.a - Q.b + 0) * j - (Q.a - Q.b) * Q.n)) < 0 :=
        mul_neg_of_pos_of_neg hm (mul_neg_of_pos_of_neg hw (by nlinarith))
      linarith
    have hle : Q.costφ (fun x => min x (-Q.b)) q ≤ Q.costφ (fun x => min x (-Q.b)) (q' + 1) :=
      chain_down (f := Q.costφ (fun x => min x (-Q.b))) h fun j _ hj => (hstep j (by omega)).le
    exact Q.not_superior_of (chooser_min (-Q.b)) (hle.trans_lt (hstep q' (by omega))) hsup
  · exact superior_irrefl _ hsup
  · have hab' : (0 : ℝ) ≤ Q.a + Q.b := by linarith
    have hstep : ∀ j, q ≤ j → Q.costφ id j ≤ Q.costφ id (j + 1) := by
      intro j hj
      rw [Q.costφ_succ, felt_id, felt_id, hF, sub_self, mul_zero, sub_zero]
      have hm := mass_nonneg (cnt := Q.count) Q.prob_nonneg j
      have hj' : (q : ℝ) ≤ j := by exact_mod_cast hj
      have := mul_le_mul_of_nonneg_left hj' hab'
      have hX : 0 ≤ Q.w * ((Q.a + Q.b) * j - Q.a * Q.n) := mul_nonneg hw.le (by linarith)
      nlinarith [mul_nonneg hm hX]
    have hlt : Q.costφ id q < Q.costφ id (q + 1) := by
      rw [Q.costφ_succ, felt_id, felt_id, hF, sub_self, mul_zero, sub_zero]
      have hm := Q.mass_pos hall hhi
      have : 0 < mass C.states C.prob Q.count q * (Q.w * ((Q.a + Q.b) * q - Q.a * Q.n)) :=
        mul_pos hm (mul_pos hw (by linarith))
      linarith
    exact Q.not_superior_of chooser_id
      (hlt.trans_le (chain_up (f := Q.costφ id) h fun j hj _ => hstep j (by omega))) hsup

/-- **(c) The mirror band, when wrongful rejection is the larger loss.** Under premises Q and S, with `F₁ = F₂`,
`0 ≤ a < b`, and only quota laws feasible: every quota from 1 up to strictly below the utilitarian threshold
(`1 ≤ q`, `(a + b)(q - 1) < a n`) is justified. Against a higher quota the cautious chooser `min · (-a)` strictly
prefers it; against a lower one the utilitarian does. -/
theorem justified_of_lt (hF : Q.F₁ = Q.F₂) (ha : 0 ≤ Q.a) (hab : Q.a < Q.b) (hall : Q.AllSplits)
    (honly : ∀ l ∈ C.feasible, ∃ q', l = Q.law q') {q : ℕ} (hfeas : Q.law q ∈ C.feasible) (hlo : 1 ≤ q)
    (hhi : (Q.a + Q.b) * ((q : ℝ) - 1) < Q.a * Q.n) : C.Justified (Q.law q) := by
  have hw := Q.w_pos
  have hab' : (0 : ℝ) ≤ Q.a + Q.b := by linarith
  have hqn : q ≤ Q.n := by
    by_contra h
    push Not at h
    have : (Q.n : ℝ) + 1 ≤ q := by exact_mod_cast h
    nlinarith
  refine ⟨hfeas, fun l hl hsup => ?_⟩
  obtain ⟨q', rfl⟩ := honly l hl
  rcases lt_trichotomy q' q with h | rfl | h
  · have hstep : ∀ j, j + 1 < q → Q.costφ id (j + 1) ≤ Q.costφ id j := by
      intro j hj
      rw [Q.costφ_succ, felt_id, felt_id, hF, sub_self, mul_zero, sub_zero]
      have hm := mass_nonneg (cnt := Q.count) Q.prob_nonneg j
      have hj2 : j + 2 ≤ q := by omega
      have hj' : ((j + 2 : ℕ) : ℝ) ≤ q := by exact_mod_cast hj2
      push_cast at hj'
      have := mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ q - 1 by linarith) hab'
      have hX : Q.w * ((Q.a + Q.b) * j - Q.a * Q.n) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hw.le (by linarith)
      nlinarith [mul_nonneg hm (neg_nonneg.2 hX)]
    have hlt : Q.costφ id q < Q.costφ id (q - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
      rw [Nat.add_sub_cancel, Q.costφ_succ, felt_id, felt_id, hF, sub_self, mul_zero, sub_zero]
      have hm := Q.mass_pos hall (by omega : k ≤ Q.n)
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hhi
      have : mass C.states C.prob Q.count k * (Q.w * ((Q.a + Q.b) * k - Q.a * Q.n)) < 0 :=
        mul_neg_of_pos_of_neg hm (mul_neg_of_pos_of_neg hw (by linarith))
      linarith
    exact Q.not_superior_of chooser_id
      (hlt.trans_le (chain_down (f := Q.costφ id) (by omega) fun j _ hj => hstep j (by omega))) hsup
  · exact superior_irrefl _ hsup
  · obtain ⟨h1, h2⟩ := felt_min (a := Q.b) (b := Q.a) ha hab.le
    have hstep : ∀ j, 1 ≤ j →
        Q.costφ (fun x => min x (-Q.a)) j ≤ Q.costφ (fun x => min x (-Q.a)) (j + 1) := by
      intro j hj
      rw [Q.costφ_succ, h1, h2, hF, sub_self, mul_zero, sub_zero]
      have hm := mass_nonneg (cnt := Q.count) Q.prob_nonneg j
      have hj' : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hX : 0 ≤ Q.w * ((0 + (Q.b - Q.a)) * j - 0 * Q.n) := mul_nonneg hw.le (by nlinarith)
      nlinarith [mul_nonneg hm hX]
    have hlt : Q.costφ (fun x => min x (-Q.a)) q < Q.costφ (fun x => min x (-Q.a)) (q + 1) := by
      rw [Q.costφ_succ, h1, h2, hF, sub_self, mul_zero, sub_zero]
      have hm := Q.mass_pos hall hqn
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hlo
      have : 0 < mass C.states C.prob Q.count q * (Q.w * ((0 + (Q.b - Q.a)) * q - 0 * Q.n)) :=
        mul_pos hm (mul_pos hw (by nlinarith))
      linarith
    exact Q.not_superior_of (chooser_min (-Q.a))
      (hlt.trans_le (chain_up (f := Q.costφ (fun x => min x (-Q.a))) h fun j hj _ => hstep j (by omega)))
      hsup

/-- **(b) Entrenchment: the veil requires unanimity.** Under premises Q and S, with `F₁ = F₂`, `0 < b ≤ a`,
`n ≥ 1`, and every quota law feasible: if wrongly passing costs more than `n - 1` times wrongly rejecting,
`(n - 1) b < a`, every justified quota law is unanimity. -/
theorem entrenchment (hF : Q.F₁ = Q.F₂) (hb : 0 < Q.b) (hab : Q.b ≤ Q.a) (hlex : ((Q.n : ℝ) - 1) * Q.b < Q.a)
    (hn : 0 < Q.n) (hall : Q.AllSplits) (hfeas : ∀ q, Q.law q ∈ C.feasible) {q : ℕ}
    (hJ : C.Justified (Q.law q)) : q = Q.n := by
  have h1 := Q.justified_ge hF hb.le hab hall (hfeas _) hJ
  have h2 := Q.justified_le_n hF hb hn hall (hfeas _) hJ
  have h3 : (Q.n : ℝ) < q + 1 := by nlinarith
  have h4 : Q.n < q + 1 := by exact_mod_cast h3
  omega

/-- **(b) Unanimity is then justified** (`0 ≤ b < a`, `0 < b`, `n ≥ 1`, only quota laws feasible). -/
theorem unanimity_justified (hF : Q.F₁ = Q.F₂) (hb : 0 < Q.b) (hab : Q.b < Q.a) (hn : 0 < Q.n)
    (hall : Q.AllSplits) (honly : ∀ l ∈ C.feasible, ∃ q', l = Q.law q') (hfeas : Q.law Q.n ∈ C.feasible) :
    C.Justified (Q.law Q.n) := by
  have hn' : (0 : ℝ) < Q.n := by exact_mod_cast hn
  exact Q.justified_of_gt hF hb.le hab hall honly hfeas (by nlinarith) le_rfl

/-- **(b) The entrenchment premise is needed.** If `b < a < (n - 1) b` (and `n ≥ 1`, only quota laws feasible), the
quota `n - 1` is justified: short of `(n - 1) b < a`, the veil does not require unanimity. -/
theorem unanimity_not_needed (hF : Q.F₁ = Q.F₂) (hb : 0 ≤ Q.b) (hab : Q.b < Q.a)
    (hlt : Q.a < ((Q.n : ℝ) - 1) * Q.b) (hn : 1 ≤ Q.n) (hall : Q.AllSplits)
    (honly : ∀ l ∈ C.feasible, ∃ q', l = Q.law q') (hfeas : Q.law (Q.n - 1) ∈ C.feasible) :
    C.Justified (Q.law (Q.n - 1)) :=
  Q.justified_of_gt hF hb hab hall honly hfeas (by rw [Nat.cast_sub hn, Nat.cast_one]; nlinarith) (Nat.sub_le _ _)

/-- Under the premises of `unamendable`, each step up in the quota, up to "never", is weakly better for every
chooser. -/
theorem step_harm (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 < Q.b) (hbF : Q.b ≤ Q.F₁)
    (hharm : Q.w * Q.b * Q.n < Q.m * Q.F₁) {φ : ℝ → ℝ} (hφ : Chooser φ) {j : ℕ} (hj : j ≤ Q.n) :
    Q.costφ φ (j + 1) ≤ Q.costφ φ j := by
  rw [Q.costφ_succ, hF₂, neg_zero]
  have hA := felt_nonneg hφ.1 ha
  have hB := felt_nonneg hφ.1 hb.le
  have hr := felt_ratio_of_concave hφ.2 hb.le hbF
  have hm0 := Q.m_nonneg
  have hfeltF : φ 0 - φ (-Q.F₁) = felt φ Q.F₁ := rfl
  rw [hfeltF]
  have hjn : (j : ℝ) ≤ Q.n := by exact_mod_cast hj
  have key : Q.w * Q.n * felt φ Q.b ≤ Q.m * felt φ Q.F₁ := by
    have h1 : Q.m * (Q.F₁ * felt φ Q.b) ≤ Q.m * (Q.b * felt φ Q.F₁) := mul_le_mul_of_nonneg_left hr hm0
    have h2 : Q.w * Q.b * Q.n * felt φ Q.b ≤ Q.m * Q.F₁ * felt φ Q.b :=
      mul_le_mul_of_nonneg_right hharm.le hB
    have h3 : Q.b * (Q.w * Q.n * felt φ Q.b) ≤ Q.b * (Q.m * felt φ Q.F₁) := by linarith
    exact le_of_mul_le_mul_left h3 hb
  have e1 : Q.w * (felt φ Q.b * j) ≤ Q.w * (felt φ Q.b * Q.n) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjn hB) Q.w_pos.le
  have e2 : 0 ≤ Q.w * (felt φ Q.a * (Q.n - j)) := mul_nonneg Q.w_pos.le (mul_nonneg hA (by linarith))
  have hX : Q.w * ((felt φ Q.a + felt φ Q.b) * j - felt φ Q.a * Q.n) - Q.m * felt φ Q.F₁ ≤ 0 := by
    nlinarith
  have hm := mass_nonneg (cnt := Q.count) Q.prob_nonneg j
  nlinarith [mul_nonneg hm (neg_nonneg.2 hX)]

/-- Under the premises of `unamendable`, the utilitarian strictly prefers "never" to every quota that can pass the
measure. -/
theorem never_lt_of_harm (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 ≤ Q.b) (hharm : Q.w * Q.b * Q.n < Q.m * Q.F₁)
    (hall : Q.AllSplits) {q : ℕ} (hq : q ≤ Q.n) : Q.costφ id (Q.n + 1) < Q.costφ id q := by
  have hs : ∀ j ≤ Q.n, Q.costφ id (j + 1) < Q.costφ id j := by
    intro j hj
    rw [Q.costφ_succ, felt_id, felt_id, hF₂]
    have e : (id (-(0 : ℝ)) - id (-Q.F₁)) = Q.F₁ := by simp
    rw [e]
    have hm := Q.mass_pos hall hj
    have hjn : (j : ℝ) ≤ Q.n := by exact_mod_cast hj
    have e1 : Q.w * (Q.b * j) ≤ Q.w * (Q.b * Q.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjn hb) Q.w_pos.le
    have e2 : 0 ≤ Q.w * (Q.a * (Q.n - j)) := mul_nonneg Q.w_pos.le (mul_nonneg ha (by linarith))
    have hX : Q.w * ((Q.a + Q.b) * j - Q.a * Q.n) - Q.m * Q.F₁ < 0 := by nlinarith
    nlinarith [mul_neg_of_pos_of_neg hm hX]
  exact (hs Q.n le_rfl).trans_le (chain_down (f := Q.costφ id) hq fun j _ hj => (hs j hj.le).le)

/-- **(a) Symmetric costs: the veil picks simple majority, for every chooser.** Under premises Q and S, with
`F₁ = F₂`, `a = b > 0` and every quota law feasible, every justified quota law `q ≤ n + 1` has `n ≤ 2 q ≤ n + 2`:
for odd `n` the simple majority `(n + 1) / 2`, for even `n` one of the two middle quotas. -/
theorem justified_symmetric (hF : Q.F₁ = Q.F₂) (hab : Q.a = Q.b) (ha : 0 < Q.a) (hall : Q.AllSplits)
    (hfeas : ∀ q, Q.law q ∈ C.feasible) {q : ℕ} (hq : q ≤ Q.n + 1) (hJ : C.Justified (Q.law q)) :
    Q.n ≤ 2 * q ∧ 2 * q ≤ Q.n + 2 := by
  have h1 := Q.justified_ge hF (by linarith) hab.ge hall (hfeas _) hJ
  have h2 := Q.justified_le hF ha.le hab.le hall hq (hfeas _) hJ
  rw [← hab] at h1 h2
  constructor
  · have : (Q.n : ℝ) ≤ 2 * q := by nlinarith
    exact_mod_cast this
  · rcases h2 with h2 | h2
    · omega
    · have : 2 * (q : ℝ) ≤ Q.n + 2 := by nlinarith
      exact_mod_cast this

/-- **(b) The unamendability premise is needed.** If the harm of repeal to the non-voters is at most a voter's loss
from wrongful rejection (`0 ≤ F₁ ≤ b`, `F₂ = 0`) and falls short of the most the measure could give the voters,
`m F₁ < w b n`, the veil rejects "never": unanimity is weakly better for every chooser and strictly for the
utilitarian. At `F₁ = b` the line `m F₁ = w b n` thus separates the two verdicts for every chooser. -/
theorem never_rejected (hF₂ : Q.F₂ = 0) (hF0 : 0 ≤ Q.F₁) (hFb : Q.F₁ ≤ Q.b)
    (hless : Q.m * Q.F₁ < Q.w * Q.b * Q.n) (hall : Q.AllSplits) (hfeas : Q.law Q.n ∈ C.feasible) :
    ¬ C.Justified (Q.law (Q.n + 1)) := by
  intro hJ
  have hm0 := Q.m_nonneg
  have hb : 0 < Q.b := by
    nlinarith [mul_nonneg hm0 hF0, mul_nonneg Q.w_pos.le (Nat.cast_nonneg Q.n : (0 : ℝ) ≤ Q.n)]
  refine hJ.2 _ hfeas (Q.superior_of (fun φ hφ => ?_) ?_)
  · rw [Q.costφ_succ, hF₂, neg_zero]
    have hfeltF : φ 0 - φ (-Q.F₁) = felt φ Q.F₁ := rfl
    rw [hfeltF]
    have hB := felt_nonneg hφ.1 hb.le
    have hr := felt_ratio_of_concave hφ.2 hF0 hFb
    have key : Q.m * felt φ Q.F₁ ≤ Q.w * Q.n * felt φ Q.b := by
      have h1 : Q.m * (Q.b * felt φ Q.F₁) ≤ Q.m * (Q.F₁ * felt φ Q.b) := mul_le_mul_of_nonneg_left hr hm0
      have h2 : Q.m * Q.F₁ * felt φ Q.b ≤ Q.w * Q.b * Q.n * felt φ Q.b :=
        mul_le_mul_of_nonneg_right hless.le hB
      have h3 : Q.b * (Q.m * felt φ Q.F₁) ≤ Q.b * (Q.w * Q.n * felt φ Q.b) := by linarith
      exact le_of_mul_le_mul_left h3 hb
    have hm := mass_nonneg (cnt := Q.count) Q.prob_nonneg Q.n
    have hX : 0 ≤ Q.w * ((felt φ Q.a + felt φ Q.b) * Q.n - felt φ Q.a * Q.n) - Q.m * felt φ Q.F₁ := by
      have e : (felt φ Q.a + felt φ Q.b) * (Q.n : ℝ) - felt φ Q.a * Q.n = felt φ Q.b * Q.n := by ring
      rw [e]
      nlinarith
    nlinarith [mul_nonneg hm hX]
  · rw [Q.costφ_succ, felt_id, felt_id, hF₂]
    have e : (id (-(0 : ℝ)) - id (-Q.F₁)) = Q.F₁ := by simp
    rw [e]
    have hm := Q.mass_pos hall le_rfl
    have : 0 < mass C.states C.prob Q.count Q.n * (Q.w * ((Q.a + Q.b) * Q.n - Q.a * Q.n) - Q.m * Q.F₁) :=
      mul_pos hm (by linarith)
    linarith

/-- **(b) Unamendable provisions.** Under premises Q and S, let passing the measure (repealing the provision) harm
the non-voters (later generations, animals) by `F₁` and failing harm them by nothing (`F₂ = 0`), with
`0 < b ≤ F₁` and `0 ≤ a`. If the harm to the non-voters outweighs the most the measure could ever give the voters,
`w b n < m F₁` (every voter in favour and wrongly refused), then every justified quota law never passes it
(`n < q`): the provision is unamendable. Every chooser weakly prefers "never" to every other quota, and the
utilitarian strictly. -/
theorem unamendable (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 < Q.b) (hbF : Q.b ≤ Q.F₁)
    (hharm : Q.w * Q.b * Q.n < Q.m * Q.F₁) (hall : Q.AllSplits) {q : ℕ}
    (hfeas : Q.law (Q.n + 1) ∈ C.feasible) (hJ : C.Justified (Q.law q)) : Q.n < q := by
  by_contra hc
  push Not at hc
  exact hJ.2 _ hfeas (Q.superior_of
    (fun φ hφ => chain_down (f := Q.costφ φ) (by omega) fun j _ hj =>
      Q.step_harm hF₂ ha hb hbF hharm hφ (by omega))
    (Q.never_lt_of_harm hF₂ ha hb.le hharm hall hc))

/-- **(b) "Never" is then justified** (only quota laws feasible). -/
theorem unamendable_justified (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 ≤ Q.b)
    (hharm : Q.w * Q.b * Q.n < Q.m * Q.F₁) (hall : Q.AllSplits) (honly : ∀ l ∈ C.feasible, ∃ q', l = Q.law q')
    (hfeas : Q.law (Q.n + 1) ∈ C.feasible) : C.Justified (Q.law (Q.n + 1)) := by
  refine ⟨hfeas, fun l hl hsup => ?_⟩
  obtain ⟨q', rfl⟩ := honly l hl
  rcases le_or_gt q' Q.n with h | h
  · exact Q.not_superior_of chooser_id (Q.never_lt_of_harm hF₂ ha hb hharm hall h) hsup
  · exact Q.not_superior_of_eq (fun φ => Q.costφ_eq_of_gt φ h) hsup

/-- Under the premises of `duty_to_act`, each step up in the quota is weakly worse for every chooser. -/
theorem step_duty (hF₁ : Q.F₁ = 0) (ha : 0 < Q.a) (hb : 0 ≤ Q.b) (haG : Q.a ≤ Q.F₂)
    (hharm : Q.w * Q.a * Q.n < Q.m * Q.F₂) {φ : ℝ → ℝ} (hφ : Chooser φ) (j : ℕ) :
    Q.costφ φ j ≤ Q.costφ φ (j + 1) := by
  rw [Q.costφ_succ, hF₁, neg_zero]
  have hA := felt_nonneg hφ.1 ha.le
  have hB := felt_nonneg hφ.1 hb
  have hr := felt_ratio_of_concave hφ.2 ha.le haG
  have hm0 := Q.m_nonneg
  have hfeltG : φ (-Q.F₂) - φ 0 = -felt φ Q.F₂ := by
    unfold felt
    ring
  rw [hfeltG]
  have key : Q.w * Q.n * felt φ Q.a ≤ Q.m * felt φ Q.F₂ := by
    have h1 : Q.m * (Q.F₂ * felt φ Q.a) ≤ Q.m * (Q.a * felt φ Q.F₂) := mul_le_mul_of_nonneg_left hr hm0
    have h2 : Q.w * Q.a * Q.n * felt φ Q.a ≤ Q.m * Q.F₂ * felt φ Q.a :=
      mul_le_mul_of_nonneg_right hharm.le hA
    have h3 : Q.a * (Q.w * Q.n * felt φ Q.a) ≤ Q.a * (Q.m * felt φ Q.F₂) := by linarith
    exact le_of_mul_le_mul_left h3 ha
  have e1 : 0 ≤ Q.w * ((felt φ Q.a + felt φ Q.b) * j) :=
    mul_nonneg Q.w_pos.le (mul_nonneg (by linarith) (Nat.cast_nonneg j))
  have hX : 0 ≤ Q.w * ((felt φ Q.a + felt φ Q.b) * j - felt φ Q.a * Q.n) - Q.m * -felt φ Q.F₂ := by
    nlinarith
  have hm := mass_nonneg (cnt := Q.count) Q.prob_nonneg j
  nlinarith [mul_nonneg hm hX]

/-- Under the premises of `duty_to_act`, the utilitarian strictly prefers "always" to every quota that can block
the measure. -/
theorem duty_lt (hF₁ : Q.F₁ = 0) (ha : 0 ≤ Q.a) (hb : 0 ≤ Q.b) (hharm : Q.w * Q.a * Q.n < Q.m * Q.F₂)
    (hall : Q.AllSplits) {q : ℕ} (hq : 1 ≤ q) : Q.costφ id 0 < Q.costφ id q := by
  have e : (id (-Q.F₂) - id (-(0 : ℝ))) = -Q.F₂ := by simp
  have h0 : Q.costφ id 0 < Q.costφ id 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Q.costφ_succ, felt_id, felt_id, hF₁, e]
    have hm := Q.mass_pos hall (Nat.zero_le _)
    have : 0 < mass C.states C.prob Q.count 0 * (Q.m * Q.F₂ - Q.w * Q.a * Q.n) := mul_pos hm (by linarith)
    push_cast
    nlinarith
  refine h0.trans_le (chain_up (f := Q.costφ id) hq fun j _ _ => ?_)
  rw [Q.costφ_succ, felt_id, felt_id, hF₁, e]
  have hm := mass_nonneg (cnt := Q.count) Q.prob_nonneg j
  have e1 : 0 ≤ Q.w * ((Q.a + Q.b) * j) :=
    mul_nonneg Q.w_pos.le (mul_nonneg (by linarith) (Nat.cast_nonneg j))
  have hX : 0 ≤ Q.w * ((Q.a + Q.b) * j - Q.a * Q.n) - Q.m * -Q.F₂ := by nlinarith
  nlinarith [mul_nonneg hm hX]

/-- **(c) A duty to act.** Under premises Q and S, let failing the measure (keeping a harmful status quo) harm the
non-voters by `F₂` and passing harm them by nothing (`F₁ = 0`), with `0 < a ≤ F₂` and `0 ≤ b`. If the harm of
inaction to the non-voters outweighs the most the measure could ever cost the voters, `w a n < m F₂`, every
justified quota law adopts the measure whatever the vote (`q = 0`): the veil takes it out of the vote. -/
theorem duty_to_act (hF₁ : Q.F₁ = 0) (ha : 0 < Q.a) (hb : 0 ≤ Q.b) (haG : Q.a ≤ Q.F₂)
    (hharm : Q.w * Q.a * Q.n < Q.m * Q.F₂) (hall : Q.AllSplits) {q : ℕ} (hfeas : Q.law 0 ∈ C.feasible)
    (hJ : C.Justified (Q.law q)) : q = 0 := by
  by_contra hc
  exact hJ.2 _ hfeas (Q.superior_of
    (fun φ hφ => chain_up (f := Q.costφ φ) (Nat.zero_le q) fun j _ _ => Q.step_duty hF₁ ha hb haG hharm hφ j)
    (Q.duty_lt hF₁ ha.le hb hharm hall (by omega)))

/-- **(c) "Always" is then justified** (only quota laws feasible). -/
theorem duty_justified (hF₁ : Q.F₁ = 0) (ha : 0 ≤ Q.a) (hb : 0 ≤ Q.b) (hharm : Q.w * Q.a * Q.n < Q.m * Q.F₂)
    (hall : Q.AllSplits) (honly : ∀ l ∈ C.feasible, ∃ q', l = Q.law q') (hfeas : Q.law 0 ∈ C.feasible) :
    C.Justified (Q.law 0) := by
  refine ⟨hfeas, fun l hl hsup => ?_⟩
  obtain ⟨q', rfl⟩ := honly l hl
  rcases Nat.eq_zero_or_pos q' with h | h
  · rw [h] at hsup
    exact superior_irrefl _ hsup
  · exact Q.not_superior_of chooser_id (Q.duty_lt hF₁ ha hb hharm hall h) hsup

end QuotaVote

/-! ## 6. Models: the premises are consistent, and the asymmetry is needed -/

namespace Models

/-- The voters of the model: beings 0 to 4. -/
def votersM : Finset (Fin 6) := {0, 1, 2, 3, 4}

/-- The model world: five individuals of the present generation, who vote (beings 0 to 4), and one individual of
the next generation (being 5), who has no vote. All are on Earth, sentient, parties and actors. -/
abbrev world : World where
  Being := Fin 6
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen b := if b = 5 then 1 else 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 6
  lineage b := b
  lives _ := rfl
  entity_backed _ := ⟨0, Set.mem_univ _⟩
  animal_sentient _ _ := trivial
  animal_not_party _ h := absurd h (show ¬ (Kind.human = Kind.animal) by decide)
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind _ _ _ := rfl
  finite_lineage _ := Set.toFinite _
  lineage_single _ _ h _ := h

/-- In the state `(k, i)` the voters numbered below `k` favour the measure; actor `i` is the bad actor. -/
def favM (s : Fin 6 × Fin 6) (v : Fin 6) : Bool := decide (v.val < s.1.val)

/-- How many voters favour the measure in the state `s`. -/
def cntM (s : Fin 6 × Fin 6) : ℕ := (votersM.filter fun u => favM s u = true).card

/-- In the state `(k, i)` exactly `k` voters favour the measure (`k ≤ 5`). -/
theorem cntM_eq : ∀ k : Fin 6, cntM (k, 0) = k.val := by decide

/-- Welfare in the model under the quota law `q`: a voter loses `a` when the measure passes against their vote and
`b` when it fails against their vote; being 5 (next generation, no vote) loses `F₁` if it passes and `F₂` if not. -/
noncomputable def welM (a b F₁ F₂ : ℝ) (q : ℕ) (s : Fin 6 × Fin 6) (v : Fin 6) : ℝ :=
  if v ∈ votersM then
    (if q ≤ cntM s then (if favM s v = true then 0 else -a) else (if favM s v = true then -b else 0))
  else (if q ≤ cntM s then -F₁ else -F₂)

/-- The model's contract, for the costs `a`, `b`, `F₁`, `F₂`: the laws are the quotas `q : ℕ`, all feasible; the
states `(k, i)` (36 of them, equally likely) say how many voters favour the measure and which actor is bad. Every
axiom of `Lex.Axioms` holds. -/
noncomputable abbrev contract (a b F₁ F₂ : ℝ) : Contract world where
  Law := ℕ
  feasible := Set.univ
  State := Fin 6 × Fin 6
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := b = s.2
  bad_actor _ _ _ := trivial
  some_bad s := ⟨s.2, rfl⟩
  some_good s := ⟨s.2 + 1, trivial, (by decide : ∀ i : Fin 6, ¬ (i + 1 = i)) s.2⟩
  bad_possible b _ := ⟨⟨(0, b), rfl⟩, ⟨(0, b + 1), (by decide : ∀ i : Fin 6, ¬ (i = i + 1)) b⟩⟩
  bad_chance_eq b b' _ _ := by
    have key : ∀ c : Fin 6, ((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun s => c = s.2)).card = 6 := by
      decide
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.filter_congr_decidable, Finset.filter_congr_decidable, key b, key b']
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by simp
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower _ _ h _ := absurd h (show ¬ (Kind.human = Kind.animal) by decide)
  welfare l s v := welM a b F₁ F₂ l s v
  suffering l s v := max (-welM a b F₁ F₂ l s v) 0
  share l s v := max (welM a b F₁ F₂ l s v) 0
  good _ x _ := x
  env l s _ _ := ∑ v : Fin 6, max (welM a b F₁ F₂ l s v) 0
  use l s _ _ := ∑ v : Fin 6, max (welM a b F₁ F₂ l s v) 0
  regen _ x := 2 * x
  suffering_nonneg _ _ _ := le_max_right _ _
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq l s v := (max_zero_sub_max_neg_zero_eq_self (welM a b F₁ F₂ l s v)).symm
  good_mono_share _ _ _ _ h := h
  good_mono_env _ _ _ _ _ := le_rfl
  use_nonneg _ _ _ _ := Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_nonneg _ _ _ _ := Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_step _ _ _ _ := by ring
  regen_mono _ _ _ h := mul_le_mul_of_nonneg_left h (by norm_num)
  share_nonneg _ _ _ := le_max_right _ _
  budget _ _ _ _ G _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) fun _ _ _ => le_max_right _ _
  Action := Unit
  act _ _ _ := ()
  payoffIf l s v _ := welM a b F₁ F₂ l s v
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by
    rw [Finset.sum_filter]
    simp only [↓reduceIte]
    have : 0 < ∑ s : Fin 6 × Fin 6, (1 : ℝ) := Finset.sum_pos (fun _ _ => one_pos) Finset.univ_nonempty
    linarith
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ h _ := h
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := False
  needs _ _ := ∅
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := subset_rfl

/-- The model's vote (premise Q): the quota laws decide the measure; voters 0 to 4, each with chance 1; being 5
(next generation) is the non-voter the measure affects. -/
noncomputable def vote (a b F₁ F₂ : ℝ) : QuotaVote (contract a b F₁ F₂) where
  voters := votersM
  others := {5}
  disjoint := Finset.disjoint_singleton_right.2 (by decide)
  w := 1
  w_pos := one_pos
  chance_voter _ _ := rfl
  favours := favM
  law q := q
  a := a
  b := b
  F₁ := F₁
  F₂ := F₂
  welfare_voter q s v hv := by
    show welM a b F₁ F₂ q s v = _
    unfold welM
    rw [ite_eq_left hv]
    rfl
  welfare_other q s v hv := by
    have h5 : v ∉ votersM := by
      rw [Finset.mem_singleton] at hv
      subst hv
      decide
    show welM a b F₁ F₂ q s v = _
    unfold welM
    rw [ite_eq_right h5]
    rfl
  welfare_rest q s v h1 h2 := by
    exfalso
    have : ∀ u : Fin 6, u ∈ votersM ∨ u ∈ ({5} : Finset (Fin 6)) := by decide
    rcases this v with h | h
    · exact h1 h
    · exact h2 h

variable (a b F₁ F₂ : ℝ)

/-- The model's cost of wrongful passage is `a`. -/
@[simp] theorem vote_a : (vote a b F₁ F₂).a = a := rfl
/-- The model's cost of wrongful rejection is `b`. -/
@[simp] theorem vote_b : (vote a b F₁ F₂).b = b := rfl
/-- The non-voter's loss if the measure passes is `F₁`. -/
@[simp] theorem vote_F₁ : (vote a b F₁ F₂).F₁ = F₁ := rfl
/-- The non-voter's loss if the measure fails is `F₂`. -/
@[simp] theorem vote_F₂ : (vote a b F₁ F₂).F₂ = F₂ := rfl
/-- Each voter has chance 1. -/
@[simp] theorem vote_w : (vote a b F₁ F₂).w = 1 := rfl

/-- Five voters. -/
@[simp] theorem vote_n : (vote a b F₁ F₂).n = 5 := by
  show votersM.card = 5
  decide

/-- The non-voter has weight 1. -/
@[simp] theorem vote_m : (vote a b F₁ F₂).m = 1 := by
  show ∑ o ∈ ({5} : Finset (Fin 6)), (1 : ℝ) = 1
  simp

/-- Premise S holds in the model: every split of the vote, 0 to 5 in favour, occurs. -/
theorem vote_allSplits : (vote a b F₁ F₂).AllSplits := by
  intro k hk
  rw [vote_n] at hk
  refine ⟨(⟨k, by omega⟩, 0), ?_⟩
  show cntM (⟨k, _⟩, 0) = k
  rw [cntM_eq]

/-- In the model every feasible law is a quota law. -/
theorem vote_only : ∀ l ∈ (contract a b F₁ F₂).feasible, ∃ q', l = (vote a b F₁ F₂).law q' :=
  fun l _ => ⟨l, rfl⟩

/-- **Consistency, and a supermajority the veil requires.** A world in which every axiom of `Lex.Axioms` and
premises Q and S hold: five voters, wrongful passage costing 2 and wrongful rejection 1 (`a n / (a + b) = 10/3`).
The quotas 4 and 5 are justified; simple majority (3) is not. -/
theorem supermajority_model :
    (contract 2 1 0 0).Justified ((vote 2 1 0 0).law 4) ∧ (contract 2 1 0 0).Justified ((vote 2 1 0 0).law 5) ∧
      ¬ (contract 2 1 0 0).Justified ((vote 2 1 0 0).law 3) := by
  refine ⟨?_, ?_, fun hJ => ?_⟩
  · exact (vote 2 1 0 0).justified_of_gt rfl (by norm_num) (by norm_num) (vote_allSplits _ _ _ _)
      (vote_only _ _ _ _) (Set.mem_univ _) (by norm_num) (by norm_num)
  · exact (vote 2 1 0 0).justified_of_gt rfl (by norm_num) (by norm_num) (vote_allSplits _ _ _ _)
      (vote_only _ _ _ _) (Set.mem_univ _) (by norm_num) (by norm_num)
  · have := (vote 2 1 0 0).justified_ge rfl (by norm_num) (by norm_num) (vote_allSplits _ _ _ _)
      (Set.mem_univ _) hJ
    norm_num at this

/-- **The asymmetry is needed.** In the same world with symmetric costs (`a = b = 1`), simple majority (3 of 5) is
justified and the supermajority 4 is not: without a costlier wrongful passage the veil gives no supermajority. -/
theorem symmetric_model :
    (contract 1 1 0 0).Justified ((vote 1 1 0 0).law 3) ∧ ¬ (contract 1 1 0 0).Justified ((vote 1 1 0 0).law 4) := by
  refine ⟨?_, fun hJ => ?_⟩
  · exact (vote 1 1 0 0).justified_of_util_strict rfl (by norm_num) (vote_allSplits _ _ _ _)
      (vote_only _ _ _ _) (Set.mem_univ _) (by norm_num) (Or.inr (by norm_num)) (by norm_num)
  · have := (vote 1 1 0 0).justified_le rfl (by norm_num) (by norm_num) (vote_allSplits _ _ _ _)
      (by norm_num) (Set.mem_univ _) hJ
    norm_num at this

/-- **Entrenchment in the model.** Wrongful passage costing 5, wrongful rejection 1, five voters
(`(n - 1) b = 4 < 5 = a`): unanimity is the one justified quota. -/
theorem entrenchment_model (q : ℕ) :
    (contract 5 1 0 0).Justified ((vote 5 1 0 0).law q) ↔ q = 5 := by
  constructor
  · intro hJ
    have := (vote 5 1 0 0).entrenchment rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (vote_allSplits _ _ _ _) (fun _ => Set.mem_univ _) hJ
    simpa using this
  · rintro rfl
    have := (vote 5 1 0 0).unanimity_justified rfl (by norm_num) (by norm_num) (by norm_num)
      (vote_allSplits _ _ _ _) (vote_only _ _ _ _) (Set.mem_univ _)
    simpa using this

/-- **The entrenchment premise is needed.** Wrongful passage costing 3, wrongful rejection 1, five voters
(`a = 3 < 4 = (n - 1) b`): the quota 4 is justified, so the veil does not require unanimity. -/
theorem below_entrenchment_model : (contract 3 1 0 0).Justified ((vote 3 1 0 0).law 4) :=
  (vote 3 1 0 0).justified_of_gt rfl (by norm_num) (by norm_num) (vote_allSplits _ _ _ _)
    (vote_only _ _ _ _) (Set.mem_univ _) (by norm_num) (by norm_num)

/-- **An unamendable provision in the model.** Repeal harms the next generation by 6 (`F₁ = 6`, `F₂ = 0`), wrongful
passage costs the voters 2, wrongful rejection 1: `w b n = 5 < 6 = m F₁`. "Never" (quota 6) is justified, and every
justified quota law never passes the repeal. -/
theorem unamendable_model :
    (contract 2 1 6 0).Justified ((vote 2 1 6 0).law 6) ∧
      ∀ q, (contract 2 1 6 0).Justified ((vote 2 1 6 0).law q) → 5 < q := by
  constructor
  · have := (vote 2 1 6 0).unamendable_justified rfl (by norm_num) (by norm_num) (by norm_num)
      (vote_allSplits _ _ _ _) (vote_only _ _ _ _) (Set.mem_univ _)
    simpa using this
  · intro q hJ
    have := (vote 2 1 6 0).unamendable rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (vote_allSplits _ _ _ _) (Set.mem_univ _) hJ
    simpa using this

/-- **The unamendability premise is needed, in the model.** Repeal harms the next generation by only 1 (`F₁ = 1 = b`,
`F₂ = 0`): `m F₁ = 1 < 5 = w b n`, and the veil rejects "never" (quota 6). -/
theorem amendable_model : ¬ (contract 2 1 1 0).Justified ((vote 2 1 1 0).law 6) := by
  have := (vote 2 1 1 0).never_rejected rfl (by norm_num) (by norm_num) (by norm_num) (vote_allSplits _ _ _ _)
    (Set.mem_univ _)
  simpa using this

/-- **A duty to act in the model.** Keeping the status quo harms the next generation by 6 (`F₁ = 0`, `F₂ = 6`),
wrongful passage costs the voters 1, wrongful rejection 2: `w a n = 5 < 6 = m F₂`. The measure is adopted whatever
the vote (quota 0), and that is the only justified quota. -/
theorem duty_model :
    (contract 1 2 0 6).Justified ((vote 1 2 0 6).law 0) ∧
      ∀ q, (contract 1 2 0 6).Justified ((vote 1 2 0 6).law q) → q = 0 := by
  constructor
  · exact (vote 1 2 0 6).duty_justified rfl (by norm_num) (by norm_num) (by norm_num)
      (vote_allSplits _ _ _ _) (vote_only _ _ _ _) (Set.mem_univ _)
  · intro q hJ
    exact (vote 1 2 0 6).duty_to_act rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (vote_allSplits _ _ _ _) (Set.mem_univ _) hJ

/-- **Costlier wrongful rejection in the model.** Wrongful passage costs 1, wrongful rejection 2, five voters: the
quota 2 (two in favour suffice) is justified, and simple majority (3) is not. -/
theorem minority_model :
    (contract 1 2 0 0).Justified ((vote 1 2 0 0).law 2) ∧ ¬ (contract 1 2 0 0).Justified ((vote 1 2 0 0).law 3) := by
  refine ⟨?_, fun hJ => ?_⟩
  · exact (vote 1 2 0 0).justified_of_lt rfl (by norm_num) (by norm_num) (vote_allSplits _ _ _ _)
      (vote_only _ _ _ _) (Set.mem_univ _) (by norm_num) (by norm_num)
  · have := (vote 1 2 0 0).justified_le rfl (by norm_num) (by norm_num) (vote_allSplits _ _ _ _)
      (by norm_num) (Set.mem_univ _) hJ
    norm_num at this

end Models

end Lex.Supermajority
