/-
Lex.Courts: the court system and procedures, derived from the veil.
Imports `Lex.Axioms` and `Lex.Majority`. What it needs of `Lex.DueProcess` (the two-person world) is restated. The jury identity and the
binomial tail of `Lex.Majority` enter the bench theorems as hypotheses (`JuryLaw`, `htail`), which are now discharged
from `Majority.jury_zero`, `Majority.jury_succ_sub` and `Majority.tail_sub_succ` (`juryLaw_jury`, `tail_eq_majority`,
`tail_sub_succ_eq`), with corollaries for `Majority.jury q` beside the originals (`bench_size_jury` and the rest).

PREMISES. G (every actor, judges included, is bad with the same chance and nobody can tell ex ante: the core's G1,
G2); I (self-interest: the core's I1, I2); the veil (one may be any party, a taxpayer or a judge; a bad actor's welfare
counts, its malice does not; what the other side gains from a wrong decision is a windfall from a court's error and is
not counted either: the core's `Windfalls` premise, `Windfalls.ofGain`). "Every chooser" means
every increasing concave valuation (Rawls and Harsanyi at once); where a result holds for fewer, it says so.

THE ENGINE (sections 1-4; every chooser)
- `Separated`: a change in which whoever gains stays at or below a level `t` and whoever pays stays at or above it (a
  being facing two outcomes counts as gaining when its bad outcome becomes no likelier). For such a change every
  chooser follows the utilitarian: it weakly prefers the change iff the utilitarian does (`prefers_iff_of_separated`,
  via a supergradient at `t`, `value_sub_ge`). A threshold form of Pigou-Dalton, proved here (cf. `Lex.Checks`).
- `Reform` (G and I made concrete for courts): a law changes the states in which each party's case is decided wrongly
  (a loss `L b`) and is paid for by payers. Premises: `Reform.Progressive` (payers stay at or above every party: the
  cost never falls on those the reform is meant to protect, as with oversight in `Lex.Checks`) and `Reform.Lowers`
  (no party's chance of a wrong decision rises). The exact condition: `Reform.prefers_iff` (every chooser weakly
  prefers the reform iff its expected cost is at most the expected harm it prevents); `Reform.superior`,
  `Reform.superior_of_le` (the chooser `min (·) t` strictly, even when the utilitarian is indifferent),
  `Reform.not_superior` (a reform not worth its cost is never superior, whoever pays), `Reform.not_superior_back`
  (undoing a reform that prevents harm is never superior), `Reform.justified_new` / `justified_old` (the veil's choice
  between two laws); in rates of error, `prefers_iff_rates`, `superior_rates`, `not_superior_rates`.
- `Transfer`: the same protection with its cost moved from the protected to progressive payers is superior for every
  chooser whenever the levy is at most the relief, the utilitarian indifferent (`Transfer.superior`).
- `Ladder`: court systems with `0, ..., K` rungs (layers of review, or pairs of judges). `Ladder.justified_iff`: under
  progressive funding, strictly falling errors and diminishing falls, the system with `n` rungs is justified iff
  `n ≥ min k K`, `k` the first rung not worth its cost. `util_best`, `util_best_lt`: the utilitarian picks `k`.

THE FIVE PARTS
(a) Appeals as error correction. `errAfter e r e'`: the first instance errs with chance `e`; each layer of review
  catches an error with chance `r` and reverses a correct decision with chance `e'`. One appeal helps iff
  `e r > (1 - e) e'` (`appeal_lowers_iff`). The `(n+1)`-th layer is worth `(e r - (1 - e) e') (1 - r - e')ⁿ`
  (`drop_errAfter`): the second is worth `1 - r - e'` times the first, and raises errors when `r + e' > 1`
  (`second_layer`); values diminish (`drop_errAfter_antitone`); no number of layers goes below `e' / (r + e')`
  (`errAfter_eq`). Veil, every chooser, progressive funding: `appeal_prefers_iff` (the right of appeal iff its cost is
  at most `(e r - (1 - e) e')` times the stake), `appeal_rejected` (whoever pays), `appeal_layers` (the justified
  numbers of layers are exactly `n ≥ min k K`; the utilitarian's is `k`). Under G: `single_reviewer_same_pool` (a
  review by one judge from the same pool never helps when honest judges do not err), `appeal_value_under_G` (it
  corrects honest error only), `appeal_value_panel` (the value is `p - P`: review helps against corruption exactly
  when the reviewing body is less likely bad than the judge reviewed), `panel_review_helps` (a panel of three or more
  is, by Condorcet).
(b) Judicial independence. Under I: `Contract.act_ne_of_lt` (in the core; this module's `not_act_of_payoff` was the
  same theorem: a selfish judge for whom ruling for one side pays more does
  not rule on the merits: dependence on a party, or on the government as a party, and any stake bias it),
  `merits_of_insulated`. Veil, every chooser: `dependence_rate`, `insulation_prefers_iff`, `insulation_superior`.
  Under G: `assignment_rates`, `assignment_lowers` (random assignment neutralizes a bad judge's choice of cases;
  recusal removes the stake), `random_assignment_superior`, `recusal_superior`.
(c) Adversarial versus inquisitorial. Under I: `stake_investigates_more` (revealed preference: whoever has more at
  stake finds at least what the judge would), `Contract.act_ne_of_lt` (each side presents only what favours it). Rates
  (`procedure_rates`): adversarial `(1 - f α)/2`, inquisitorial `(1 - β)/2`; adversarial is better iff `β < f α`.
  Veil, every chooser: `adversarial_prefers` (both sides informed), `inquisitorial_superior` (one side cannot afford
  to investigate), `aid_restores` (legal aid sets `f = 1`).
(d) Legal aid. Veil, every chooser: `counsel_prefers_iff`, `counsel_superior` (a right to counsel funded by general
  revenue iff its cost is at most the fall in the rate of wrong decisions times the stake); `public_counsel_superior`
  (general revenue beats the litigant paying for the same counsel); `self_funded_not_superior` (counsel at the
  litigant's own expense is not superior to none: the chooser `min (·) (w - L)` objects).
(e) Bench size. `JuryLaw` (the jury identity of `Lex.Majority`, which satisfies it: `juryLaw_jury`); `jury_inc_lt` (two
  more judges are worth
  strictly less than the two before), `jury_inc_le_geom`; `bench_size` (veil, every chooser: the justified benches
  `2n + 1` are exactly those with `n ≥ min k K`; the utilitarian's is `2k + 1`); `even_bench_eq_odd` (an even bench
  with a fair draw on ties is exactly as reliable as the odd bench one smaller: benches are odd; unconditionally,
  `even_bench_eq_odd_jury`). Under G3 (`BadMinority`, bad actors a minority) with a judge's competence read as its
  chance of being good: `bench_size_of_badMinority`, `panel_review_helps_of_badMinority`,
  `benchErr_strictAnti_of_badMinority`. The court world of this module has two actors, so it cannot carry G3
  (`court_not_badMinority`, by `BadMinority.not_two`); the G3 forms are for worlds of three actors or more.

PREMISES NEEDED AND CONSISTENT (models built with `court`: two individuals, G with `p = 1/2`, every axiom holds)
- Progressive funding: needed (`progressive_needed`: the reform paid by the litigant lowers errors from 1/2 to 1/4 and
  the utilitarian strictly prefers it, yet the law without it is justified); consistent (`model_public_reform`).
- Worth its cost: needed (`worth_needed`); consistent (`model_public_reform`).
- Each part's rate hypotheses: consistent (`parts_consistent`).
- The ladder premises: consistent (`model_appeal_layers`: one or two layers of review justified, none not;
  `model_bench`: a bench of three justified, a single judge not); `JuryLaw` consistent (`juryRec_law`).
- Not shown needed: `Reform.Lowers`, the ladder's strictly falling errors and diminishing falls. `q > 1/2` is shown
  needed in `Lex.Majority` (`jury_strictAnti`), and follows from G3 for a judge's chance of being good.

NOT DERIVABLE, AND THE SUGGESTED PRIORITY RULES
- The exact number of layers of review and the exact bench size: the veil fixes a floor (the utilitarian's `k`, within
  the feasible `K`), not the number; risk-averse choosers may want more (`Ladder.justified_iff`). Priority rule, below
  the veil as a tie-break: the fewest justified rungs, which is the utilitarian optimum (`util_best`).
- Where the only funding on offer falls on the litigants a reform fails to protect, the veil does not require the
  reform (`progressive_needed`). No rule is needed: where general-revenue funding is feasible the veil prefers it
  (`public_counsel_superior`).
- Adversarial versus inquisitorial: no unconditional verdict; the veil's condition is `β < f α` (`procedure_rates`).
-/
import Lex.Majority

open Finset

namespace Lex.Courts

variable {W : World} {C : Contract W}

/-! ## 1. The engine: reforms that keep payers above those they protect -/

/-- **Slopes left of a level.** If the line through `(t, φ t)` with slope `k` lies above the chooser `φ`, every chord
of `φ` at or below `t` has slope at least `k`. -/
theorem slope_left {φ : ℝ → ℝ} (hφ : Chooser φ) {t k : ℝ} (hk : ∀ y, φ y ≤ φ t + k * (y - t)) {a b : ℝ}
    (hab : a ≤ b) (hbt : b ≤ t) : k * (b - a) ≤ φ b - φ a := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  rcases hbt.eq_or_lt with rfl | hbt
  · have := hk a
    linarith
  · have h1 := hφ.2.slope_anti_adjacent (Set.mem_univ a) (Set.mem_univ t) hab hbt
    have h2 : k ≤ (φ t - φ b) / (t - b) := by
      rw [le_div_iff₀ (sub_pos.2 hbt)]
      have := hk b
      linarith
    have h3 := h2.trans h1
    rw [le_div_iff₀ (sub_pos.2 hab)] at h3
    linarith

/-- **Slopes right of a level.** If the line through `(t, φ t)` with slope `k` lies above the chooser `φ`, every
chord of `φ` at or above `t` has slope at most `k`. -/
theorem slope_right {φ : ℝ → ℝ} (hφ : Chooser φ) {t k : ℝ} (hk : ∀ y, φ y ≤ φ t + k * (y - t)) {a b : ℝ}
    (hta : t ≤ a) (hab : a ≤ b) : φ b - φ a ≤ k * (b - a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  rcases hta.eq_or_lt with rfl | hta
  · have := hk b
    linarith
  · have h1 := hφ.2.slope_anti_adjacent (Set.mem_univ t) (Set.mem_univ b) hta hab
    have h2 : (φ a - φ t) / (a - t) ≤ k := by
      rw [div_le_iff₀ (sub_pos.2 hta)]
      have := hk a
      linarith
    have h3 := h1.trans h2
    rw [div_le_iff₀ (sub_pos.2 hab)] at h3
    linarith

/-- If, state by state, a being's change in value to `φ` is at least `k` times its change in welfare, the same
holds of what it can expect. -/
theorem expect_sub_ge_of {l l' : C.Law} {b : W.Being} {φ : ℝ → ℝ} {k : ℝ}
    (h : ∀ s, k * (C.welfare l' s b - C.welfare l s b) ≤ φ (C.welfare l' s b) - φ (C.welfare l s b)) :
    k * (C.expect id l' b - C.expect id l b) ≤ C.expect φ l' b - C.expect φ l b := by
  unfold Contract.expect
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have h' := mul_le_mul_of_nonneg_left (h s) (C.prob_pos s).le
  simp only [id]
  linarith

/-- **Two outcomes.** If a being's welfare takes only the values `lo < hi` under both laws, the change in what it
can expect, valued by any `φ`, is the change in its expected welfare times the slope of `φ` from `lo` to `hi`. -/
theorem expect_sub_two_point {l l' : C.Law} {b : W.Being} {φ : ℝ → ℝ} {lo hi : ℝ} (hlt : lo < hi)
    (h : ∀ s, (C.welfare l s b = lo ∨ C.welfare l s b = hi) ∧
      (C.welfare l' s b = lo ∨ C.welfare l' s b = hi)) :
    C.expect φ l' b - C.expect φ l b =
      (φ hi - φ lo) / (hi - lo) * (C.expect id l' b - C.expect id l b) := by
  have key : ∀ x, (x = lo ∨ x = hi) → φ x = φ lo + (φ hi - φ lo) / (hi - lo) * (x - lo) := by
    rintro x (rfl | rfl)
    · ring
    · rw [div_mul_cancel₀ _ (sub_pos.2 hlt).ne']
      ring
  unfold Contract.expect
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [key _ (h s).1, key _ (h s).2]
  simp only [id]
  ring

/-- **Separated by the level `t`.** How the change from `l` to `l'` touches the being `b`: not at all; or `b` gains,
ending at or below `t`; or `b` pays, ending at or above `t`; or `b`'s welfare takes two values `lo ≤ hi ≤ t` under
both laws and its expected welfare does not fall (the bad outcome has no greater chance). Whoever gains stays at or
below the level, whoever pays stays at or above it: the cost never falls on those the change is meant to protect. -/
def Separated (C : Contract W) (t : ℝ) (l l' : C.Law) (b : W.Being) : Prop :=
  (∀ s, C.welfare l' s b = C.welfare l s b) ∨
  (∀ s, C.welfare l s b ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ t) ∨
  (∀ s, t ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ C.welfare l s b) ∨
  ∃ lo hi, lo ≤ hi ∧ hi ≤ t ∧
    (∀ s, (C.welfare l s b = lo ∨ C.welfare l s b = hi) ∧ (C.welfare l' s b = lo ∨ C.welfare l' s b = hi)) ∧
    C.expect id l b ≤ C.expect id l' b

/-- **Per being.** For a being separated by `t`, and any chooser `φ` with a supergradient `k` at `t`, the change in
what the being can expect, valued by `φ`, is at least `k` times the change in its expected welfare. -/
theorem Separated.expect_sub {t : ℝ} {l l' : C.Law} {b : W.Being} (h : Separated C t l l' b) {φ : ℝ → ℝ}
    (hφ : Chooser φ) {k : ℝ} (hk : ∀ y, φ y ≤ φ t + k * (y - t)) :
    k * (C.expect id l' b - C.expect id l b) ≤ C.expect φ l' b - C.expect φ l b := by
  rcases h with h | h | h | ⟨lo, hi, hle, hit, h2, hm⟩
  · apply expect_sub_ge_of
    intro s
    rw [h s]
    simp
  · apply expect_sub_ge_of
    intro s
    exact slope_left hφ hk (h s).1 (h s).2
  · apply expect_sub_ge_of
    intro s
    have := slope_right hφ hk (h s).1 (h s).2
    linarith
  · rcases hle.eq_or_lt with rfl | hlt
    · have e : ∀ s, C.welfare l' s b = C.welfare l s b := fun s => by
        rcases (h2 s).1 with h1 | h1 <;> rcases (h2 s).2 with h3 | h3 <;> rw [h1, h3]
      apply expect_sub_ge_of
      intro s
      rw [e s]
      simp
    · rw [expect_sub_two_point (φ := φ) hlt h2]
      have hm' : k ≤ (φ hi - φ lo) / (hi - lo) := by
        rw [le_div_iff₀ (sub_pos.2 hlt)]
        exact slope_left hφ hk hle hit
      exact mul_le_mul_of_nonneg_right hm' (sub_nonneg.2 hm)

/-- **Every chooser follows the utilitarian on a separated change.** If the change from `l` to `l'` separates every
being by one level `t`, then for every chooser `φ` there is `k ≥ 0` such that, over every horizon, the change in `φ`'s
value is at least `k` times the change in the utilitarian value. -/
theorem value_sub_ge {t : ℝ} {l l' : C.Law} (hsep : ∀ b, Separated C t l l' b) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∃ k, 0 ≤ k ∧ ∀ T, k * (C.value T id l' - C.value T id l) ≤ C.value T φ l' - C.value T φ l := by
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ t
  refine ⟨k, hk0, fun T => ?_⟩
  rw [Contract.value_eq, Contract.value_eq, Contract.value_eq, Contract.value_eq, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have := mul_le_mul_of_nonneg_left ((hsep b).expect_sub hφ hk) (C.chance_pos b).le
  linarith

/-- **The exact condition, for every chooser.** For a change that separates every being by one level, every chooser
weakly prefers it if and only if the utilitarian does. -/
theorem prefers_iff_of_separated {t : ℝ} {l l' : C.Law} (hsep : ∀ b, Separated C t l l' b) :
    C.Prefers l' l ↔ ∀ᶠ T in Filter.atTop, C.value T id l ≤ C.value T id l' := by
  refine ⟨fun h => h.apply id chooser_id, fun h => ?_⟩
  refine h.mono fun T hT φ hφ => ?_
  obtain ⟨k, hk0, hk⟩ := value_sub_ge hsep hφ
  have h1 := hk T
  have h2 := mul_nonneg hk0 (sub_nonneg.2 hT)
  linarith

/-- **A separated change the utilitarian strictly prefers is superior** under the veil. -/
theorem superior_of_separated {t : ℝ} {l l' : C.Law} (hsep : ∀ b, Separated C t l l' b)
    (h : ∀ᶠ T in Filter.atTop, C.value T id l < C.value T id l') : C.Superior l' l :=
  ⟨(prefers_iff_of_separated hsep).2 (h.mono fun _ hT => hT.le), id, chooser_id, h⟩

/-! ## 2. Court reforms: the chance of a wrong decision, and who pays -/

section Mass

open Classical

/-- The chance (before normalizing) of the states in which `E` holds of `b`. -/
noncomputable def mass (C : Contract W) (E : C.State → W.Being → Prop) (b : W.Being) : ℝ :=
  ∑ s ∈ C.states, if E s b then C.prob s else 0

/-- A chance is never negative. -/
theorem mass_nonneg (E : C.State → W.Being → Prop) (b : W.Being) : 0 ≤ mass C E b :=
  Finset.sum_nonneg fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]

/-- A being whose welfare is `w` less `L` in the states `E` can expect `w` less `L` times the chance of `E`. -/
theorem expect_ite {l : C.Law} {b : W.Being} {w L : ℝ} {E : C.State → W.Being → Prop}
    (h : ∀ s, C.welfare l s b = w - if E s b then L else 0) :
    C.expect id l b = (∑ s ∈ C.states, C.prob s) * w - L * mass C E b := by
  unfold Contract.expect mass
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h s]
  simp only [id]
  split_ifs <;> ring

/-- A being whose welfare is `w` less `L` in the states `E` (with `0 ≤ L`) is never above `w`. -/
theorem welfare_le_of_ite {l : C.Law} {b : W.Being} {w L : ℝ} {E : C.State → W.Being → Prop} (hL : 0 ≤ L)
    (h : ∀ s, C.welfare l s b = w - if E s b then L else 0) (s : C.State) : C.welfare l s b ≤ w := by
  rw [h s]
  split_ifs <;> linarith

/-- **A court reform** (premises G and I made concrete for the courts). The law `l'` changes the law `l` in two ways
only. For each **party** (a being that may have a case: a plaintiff, a defendant, the accused, the victim), it
changes the states in which the party's case is decided wrongly (`wrong` under `l`, `wrong'` under `l'`): a party
whose case is decided rightly is at `w b`, one whose case is decided wrongly loses `L b`. What the other side gains
from a wrong decision is not counted: it is a windfall from a court's error, which the veil does not count (the
core's `Windfalls` premise; any
nonnegative gain from the error, added to the welfare counted here, is such a windfall, `Windfalls.ofGain`), as it does
not count malice. And
the **payers** bear its cost (`cost`), state by state. No other being is affected. -/
structure Reform (C : Contract W) (l l' : C.Law) where
  parties : Finset W.Being
  payers : Finset W.Being
  disjoint : Disjoint parties payers
  /-- A level no party's welfare exceeds. -/
  t : ℝ
  w : W.Being → ℝ
  L : W.Being → ℝ
  w_le : ∀ b ∈ parties, w b ≤ t
  L_nonneg : ∀ b ∈ parties, 0 ≤ L b
  wrong : C.State → W.Being → Prop
  wrong' : C.State → W.Being → Prop
  party_l : ∀ s, ∀ b ∈ parties, C.welfare l s b = w b - if wrong s b then L b else 0
  party_l' : ∀ s, ∀ b ∈ parties, C.welfare l' s b = w b - if wrong' s b then L b else 0
  cost : C.State → W.Being → ℝ
  cost_nonneg : ∀ s b, 0 ≤ cost s b
  payer_l' : ∀ s, ∀ j ∈ payers, C.welfare l' s j = C.welfare l s j - cost s j
  other : ∀ s b, b ∉ parties → b ∉ payers → C.welfare l' s b = C.welfare l s b

end Mass

/-- Over every long enough horizon, the veil reaches every being of a finite set. -/
theorem eventually_subset (F : Finset W.Being) : ∀ᶠ T in Filter.atTop, F ⊆ W.upto T :=
  Filter.eventually_atTop.2 ⟨F.sup W.gen, fun _ hT _ hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT)⟩

/-- A sum over the veil of what is zero outside two disjoint finite sets is the sum over the two. -/
theorem sum_split {P Q : Finset W.Being} (hPQ : Disjoint P Q) {T : ℕ} (hP : P ⊆ W.upto T)
    (hQ : Q ⊆ W.upto T) (f : W.Being → ℝ) (h0 : ∀ b, b ∉ P → b ∉ Q → f b = 0) :
    ∑ b ∈ W.upto T, f b = ∑ b ∈ P, f b + ∑ b ∈ Q, f b := by
  classical
  rw [← Finset.sum_union hPQ]
  exact (Finset.sum_subset (Finset.union_subset hP hQ) fun b _ hb =>
    h0 b (fun h => hb (Finset.mem_union_left _ h)) (fun h => hb (Finset.mem_union_right _ h))).symm

/-- Over every long enough horizon, the veil reaches every being of two finite sets. -/
theorem eventually_subset₂ (P Q : Finset W.Being) : ∀ᶠ T in Filter.atTop, P ⊆ W.upto T ∧ Q ⊆ W.upto T :=
  (eventually_subset P).and (eventually_subset Q)

namespace Reform

variable {l l' : C.Law} (R : Reform C l l')

/-- The expected harm of wrong decisions the reform prevents, behind the veil: each party's loss times the fall in
its chance of a wrong decision, weighted by the chance of being that party. -/
noncomputable def gain : ℝ :=
  ∑ b ∈ R.parties, C.chance b * R.L b * (mass C R.wrong b - mass C R.wrong' b)

/-- The reform's expected cost, behind the veil. -/
noncomputable def burden : ℝ :=
  ∑ j ∈ R.payers, C.chance j * ∑ s ∈ C.states, C.prob s * R.cost s j

/-- **Premise: progressive funding.** The payers, after paying, are never below the level `t` that no party exceeds:
the cost never falls on those whose cases the reform is meant to protect (as with oversight in `Lex.Checks`). -/
def Progressive : Prop := ∀ s, ∀ j ∈ R.payers, R.t ≤ C.welfare l' s j

/-- **Premise: the reform lowers errors.** No party's chance of a wrong decision rises. -/
def Lowers : Prop := ∀ b ∈ R.parties, mass C R.wrong' b ≤ mass C R.wrong b

/-- The payers pay: their welfare does not rise. -/
theorem payer_le {s : C.State} {j : W.Being} (hj : j ∈ R.payers) : C.welfare l' s j ≤ C.welfare l s j := by
  rw [R.payer_l' s j hj]
  linarith [R.cost_nonneg s j]

/-- A party is never above the level `t`, under either law. -/
theorem party_le_t {b : W.Being} (hb : b ∈ R.parties) (s : C.State) :
    C.welfare l s b ≤ R.t ∧ C.welfare l' s b ≤ R.t :=
  ⟨(welfare_le_of_ite (R.L_nonneg b hb) (fun s => R.party_l s b hb) s).trans (R.w_le b hb),
    (welfare_le_of_ite (R.L_nonneg b hb) (fun s => R.party_l' s b hb) s).trans (R.w_le b hb)⟩

/-- **The reform separates every being by the level `t`**, under progressive funding, when it lowers errors: the
parties face two outcomes with no greater chance of the bad one, the payers pay and stay at or above `t`, the rest
are untouched. -/
theorem separated (hp : R.Progressive) (hl : R.Lowers) (b : W.Being) : Separated C R.t l l' b := by
  by_cases hb : b ∈ R.parties
  · refine Or.inr (Or.inr (Or.inr ⟨R.w b - R.L b, R.w b, by linarith [R.L_nonneg b hb], R.w_le b hb,
      fun s => ⟨?_, ?_⟩, ?_⟩))
    · rw [R.party_l s b hb]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (sub_zero _)
    · rw [R.party_l' s b hb]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (sub_zero _)
    · rw [expect_ite (fun s => R.party_l s b hb), expect_ite (fun s => R.party_l' s b hb)]
      have := mul_le_mul_of_nonneg_left (hl b hb) (R.L_nonneg b hb)
      linarith
  · by_cases hj : b ∈ R.payers
    · exact Or.inr (Or.inr (Or.inl fun s => ⟨hp s b hj, R.payer_le hj⟩))
    · exact Or.inl fun s => R.other s b hb hj

/-- What the reform changes for a party: its loss times the fall in its chance of a wrong decision. -/
theorem diff_party {b : W.Being} (hb : b ∈ R.parties) :
    C.expect id l' b - C.expect id l b = R.L b * (mass C R.wrong b - mass C R.wrong' b) := by
  rw [expect_ite (fun s => R.party_l s b hb), expect_ite (fun s => R.party_l' s b hb)]
  ring

/-- What the reform changes for a payer: its expected cost. -/
theorem diff_payer {j : W.Being} (hj : j ∈ R.payers) :
    C.expect id l' j - C.expect id l j = -∑ s ∈ C.states, C.prob s * R.cost s j := by
  unfold Contract.expect
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [R.payer_l' s j hj]
  simp only [id]
  ring

/-- The reform changes nothing for any other being. -/
theorem diff_other (φ : ℝ → ℝ) {b : W.Being} (hb : b ∉ R.parties) (hj : b ∉ R.payers) :
    C.expect φ l' b = C.expect φ l b := by
  unfold Contract.expect
  exact Finset.sum_congr rfl fun s _ => by rw [R.other s b hb hj]

/-- **The utilitarian value of a reform** is the expected harm it prevents less its expected cost, over every horizon
that reaches the parties and the payers. -/
theorem value_id_sub {T : ℕ} (hP : R.parties ⊆ W.upto T) (hQ : R.payers ⊆ W.upto T) :
    C.value T id l' - C.value T id l = R.gain - R.burden := by
  rw [Contract.value_eq, Contract.value_eq, ← Finset.sum_sub_distrib,
    sum_split R.disjoint hP hQ _ fun b hb hj => by rw [R.diff_other id hb hj, sub_self]]
  have e1 : ∑ b ∈ R.parties, (C.chance b * C.expect id l' b - C.chance b * C.expect id l b) = R.gain := by
    unfold gain
    exact Finset.sum_congr rfl fun b hb => by rw [← mul_sub, R.diff_party hb]; ring
  have e2 : ∑ j ∈ R.payers, (C.chance j * C.expect id l' j - C.chance j * C.expect id l j) = -R.burden := by
    unfold burden
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => by rw [← mul_sub, R.diff_payer hj]; ring
  rw [e1, e2]
  ring

/-- Over every long enough horizon the utilitarian value of the reform is its gain less its burden. -/
theorem eventually_value_id_sub :
    ∀ᶠ T in Filter.atTop, C.value T id l' - C.value T id l = R.gain - R.burden :=
  (eventually_subset₂ R.parties R.payers).mono fun _ hT => R.value_id_sub hT.1 hT.2

/-- **The exact condition, for every chooser.** Under progressive funding, for a reform that lowers errors, every
chooser behind the veil weakly prefers it if and only if the expected harm it prevents is at least its expected
cost. Rawls and Harsanyi agree: no concave chooser asks for more than the utilitarian. -/
theorem prefers_iff (hp : R.Progressive) (hl : R.Lowers) : C.Prefers l' l ↔ R.burden ≤ R.gain := by
  rw [prefers_iff_of_separated (R.separated hp hl)]
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and R.eventually_value_id_sub).exists
    linarith
  · intro h
    exact R.eventually_value_id_sub.mono fun T hT => by linarith

/-- **A reform worth its cost is superior** under progressive funding: every chooser weakly prefers it, the
utilitarian strictly. -/
theorem superior (hp : R.Progressive) (hl : R.Lowers) (h : R.burden < R.gain) : C.Superior l' l :=
  superior_of_separated (R.separated hp hl) (R.eventually_value_id_sub.mono fun T hT => by linarith)

/-- **A reform that costs more than it prevents is never superior**, whoever pays: the utilitarian rejects it. -/
theorem not_superior (h : R.gain < R.burden) : ¬ C.Superior l' l := by
  rintro ⟨hp, -⟩
  obtain ⟨T, h1, h2⟩ := ((hp.apply id chooser_id).and R.eventually_value_id_sub).exists
  linarith

/-- **What the chooser `min (·) t` sees.** Under progressive funding the chooser that counts nothing above the level
`t` sees exactly the harm the reform prevents: the payers stay at or above `t`, the parties at or below it. -/
theorem value_min_sub (hp : R.Progressive) {T : ℕ} (hP : R.parties ⊆ W.upto T) (hQ : R.payers ⊆ W.upto T) :
    C.value T (fun x => min x R.t) l' - C.value T (fun x => min x R.t) l = R.gain := by
  rw [Contract.value_eq, Contract.value_eq, ← Finset.sum_sub_distrib,
    sum_split R.disjoint hP hQ _ fun b hb hj => by rw [R.diff_other _ hb hj, sub_self]]
  have e1 : ∀ b ∈ R.parties, C.expect (fun x => min x R.t) l' b - C.expect (fun x => min x R.t) l b =
      C.expect id l' b - C.expect id l b := by
    intro b hb
    unfold Contract.expect
    congr 1 <;> refine Finset.sum_congr rfl fun s _ => ?_
    · simp only [min_eq_left (R.party_le_t hb s).2, id]
    · simp only [min_eq_left (R.party_le_t hb s).1, id]
  have e2 : ∑ j ∈ R.payers, (C.chance j * C.expect (fun x => min x R.t) l' j -
      C.chance j * C.expect (fun x => min x R.t) l j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have e : C.expect (fun x => min x R.t) l' j = C.expect (fun x => min x R.t) l j := by
      unfold Contract.expect
      refine Finset.sum_congr rfl fun s _ => ?_
      have h1 := hp s j hj
      have h2 := h1.trans (R.payer_le hj)
      simp only [min_eq_right h1, min_eq_right h2]
    rw [e, sub_self]
  rw [e2, add_zero]
  unfold gain
  exact Finset.sum_congr rfl fun b hb => by rw [← mul_sub, e1 b hb, R.diff_party hb]; ring

/-- Over every long enough horizon, the chooser `min (·) t` values a progressive reform at its gain. -/
theorem eventually_value_min_sub (hp : R.Progressive) :
    ∀ᶠ T in Filter.atTop,
      C.value T (fun x => min x R.t) l' - C.value T (fun x => min x R.t) l = R.gain :=
  (eventually_subset₂ R.parties R.payers).mono fun _ hT => R.value_min_sub hp hT.1 hT.2

/-- **A reform that prevents harm and is worth its cost is superior** under progressive funding, even when the
utilitarian is indifferent: every chooser weakly prefers it and the chooser `min (·) t` strictly. -/
theorem superior_of_le (hp : R.Progressive) (hl : R.Lowers) (h : R.burden ≤ R.gain) (hg : 0 < R.gain) :
    C.Superior l' l :=
  ⟨(R.prefers_iff hp hl).2 h, _, chooser_min R.t,
    (R.eventually_value_min_sub hp).mono fun T hT => by linarith⟩

/-- **Undoing a reform that prevents harm is never superior** under progressive funding, whatever it costs: the
chooser `min (·) t`, who weighs only the parties' losses, strictly prefers to keep it. -/
theorem not_superior_back (hp : R.Progressive) (hg : 0 < R.gain) : ¬ C.Superior l l' := by
  rintro ⟨hpr, -⟩
  obtain ⟨T, h1, h2⟩ := ((hpr.apply _ (chooser_min R.t)).and (R.eventually_value_min_sub hp)).exists
  linarith

/-- **The veil's choice between two laws, a reform worth its cost.** If the contract chooses between `l` and the
reformed `l'` only, and the reform lowers errors, is progressively funded, prevents some harm and is worth its cost,
then `l'` is justified and `l` is not. Every chooser. -/
theorem justified_new (hfeas : C.feasible = {l, l'}) (hp : R.Progressive) (hl : R.Lowers)
    (h : R.burden ≤ R.gain) (hg : 0 < R.gain) : C.Justified l' ∧ ¬ C.Justified l := by
  refine ⟨⟨by rw [hfeas]; exact Or.inr rfl, fun k hk => ?_⟩, fun hj => hj.2 l' ?_ (R.superior_of_le hp hl h hg)⟩
  · rw [hfeas] at hk
    rcases hk with rfl | hk
    · exact R.not_superior_back hp hg
    · rw [Set.mem_singleton_iff.1 hk]; exact Contract.superior_irrefl _
  · rw [hfeas]; exact Or.inr rfl

/-- **The veil's choice between two laws, a reform not worth its cost.** If the contract chooses between `l` and the
reformed `l'` only, and the reform costs more than it prevents, `l` is justified (whoever pays). -/
theorem justified_old (hfeas : C.feasible = {l, l'}) (h : R.gain < R.burden) : C.Justified l := by
  refine ⟨by rw [hfeas]; exact Or.inl rfl, fun k hk => ?_⟩
  rw [hfeas] at hk
  rcases hk with rfl | hk
  · exact Contract.superior_irrefl _
  · rw [Set.mem_singleton_iff.1 hk]; exact R.not_superior h

/-! ### Reforms that change a rate of error -/

/-- What is at stake in the parties' cases, behind the veil: each party's loss from a wrong decision times the
weight `case b` of its cases, weighted by the chance of being that party. -/
noncomputable def stake (case : W.Being → ℝ) : ℝ := ∑ b ∈ R.parties, C.chance b * R.L b * case b

/-- **Rates.** If the reform takes every party's chance of a wrong decision from `E` to `E'` per unit of its cases,
the harm it prevents is the fall in the rate times the stake. -/
theorem gain_rates {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b) :
    R.gain = (E - E') * R.stake case := by
  unfold gain stake
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b hb => by rw [(h b hb).1, (h b hb).2]; ring

/-- A reform that lowers the rate of wrong decisions lowers every party's chance of one. -/
theorem lowers_of_rates {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b) (hE : E' ≤ E)
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) : R.Lowers := fun b hb => by
  rw [(h b hb).1, (h b hb).2]
  exact mul_le_mul_of_nonneg_right hE (hc b hb)

/-- **The exact condition in rates, for every chooser.** Under progressive funding, a reform that takes the rate of
wrong decisions from `E` down to `E'` is weakly preferred by every chooser if and only if its expected cost is at most
the fall in the rate times the stake. -/
theorem prefers_iff_rates (hp : R.Progressive) {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b) (hE : E' ≤ E)
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) : C.Prefers l' l ↔ R.burden ≤ (E - E') * R.stake case := by
  rw [R.prefers_iff hp (R.lowers_of_rates h hE hc), R.gain_rates h]

/-- **In rates: a reform worth its cost is superior** (every chooser weakly, the utilitarian strictly), under
progressive funding. -/
theorem superior_rates (hp : R.Progressive) {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b) (hE : E' ≤ E)
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) (hlt : R.burden < (E - E') * R.stake case) : C.Superior l' l :=
  R.superior hp (R.lowers_of_rates h hE hc) (by rw [R.gain_rates h]; exact hlt)

/-- **In rates: a reform that prevents some harm at no more than its worth is superior**, even when the
utilitarian is indifferent (every chooser weakly, the chooser `min (·) t` strictly). -/
theorem superior_rates_le (hp : R.Progressive) {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b) (hE : E' ≤ E)
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) (hle : R.burden ≤ (E - E') * R.stake case)
    (hpos : 0 < (E - E') * R.stake case) : C.Superior l' l :=
  R.superior_of_le hp (R.lowers_of_rates h hE hc) (by rw [R.gain_rates h]; exact hle)
    (by rw [R.gain_rates h]; exact hpos)

/-- **In rates: a reform not worth its cost is never superior**, whoever pays. -/
theorem not_superior_rates {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b)
    (hlt : (E - E') * R.stake case < R.burden) : ¬ C.Superior l' l :=
  R.not_superior (by rw [R.gain_rates h]; exact hlt)

end Reform

/-! ## 3. Transfers: who pays for the same protection -/

/-- **A transfer of a cost.** `l'` relieves the parties of a cost (`fee`) that `l` makes them bear, and the payers
bear `tax` instead. Under `l'` no party is above the level `t`; nothing else changes. (In `Lex.Courts` the parties are
litigants who would pay for their own counsel; the payers fund it from general revenue.) -/
structure Transfer (C : Contract W) (l l' : C.Law) where
  parties : Finset W.Being
  payers : Finset W.Being
  disjoint : Disjoint parties payers
  t : ℝ
  fee : C.State → W.Being → ℝ
  tax : C.State → W.Being → ℝ
  fee_nonneg : ∀ s b, 0 ≤ fee s b
  tax_nonneg : ∀ s b, 0 ≤ tax s b
  party_l' : ∀ s, ∀ b ∈ parties, C.welfare l' s b = C.welfare l s b + fee s b
  party_le : ∀ s, ∀ b ∈ parties, C.welfare l' s b ≤ t
  payer_l' : ∀ s, ∀ j ∈ payers, C.welfare l' s j = C.welfare l s j - tax s j
  other : ∀ s b, b ∉ parties → b ∉ payers → C.welfare l' s b = C.welfare l s b

namespace Transfer

variable {l l' : C.Law} (R : Transfer C l l')

/-- The parties' relief, behind the veil. -/
noncomputable def relief : ℝ := ∑ b ∈ R.parties, C.chance b * ∑ s ∈ C.states, C.prob s * R.fee s b

/-- The payers' cost, behind the veil. -/
noncomputable def levy : ℝ := ∑ j ∈ R.payers, C.chance j * ∑ s ∈ C.states, C.prob s * R.tax s j

/-- **Premise: progressive funding** (as for reforms): the payers, after paying, stay at or above `t`. -/
def Progressive : Prop := ∀ s, ∀ j ∈ R.payers, R.t ≤ C.welfare l' s j

/-- The transfer separates every being by `t`. -/
theorem separated (hp : R.Progressive) (b : W.Being) : Separated C R.t l l' b := by
  by_cases hb : b ∈ R.parties
  · refine Or.inr (Or.inl fun s => ⟨?_, R.party_le s b hb⟩)
    rw [R.party_l' s b hb]
    linarith [R.fee_nonneg s b]
  · by_cases hj : b ∈ R.payers
    · refine Or.inr (Or.inr (Or.inl fun s => ⟨hp s b hj, ?_⟩))
      rw [R.payer_l' s b hj]
      linarith [R.tax_nonneg s b]
    · exact Or.inl fun s => R.other s b hb hj

/-- The expectation of a sum over states, as used below. -/
theorem expect_sub_eq (φ : ℝ → ℝ) (b : W.Being) (f : C.State → ℝ)
    (h : ∀ s, φ (C.welfare l' s b) = φ (C.welfare l s b) + f s) :
    C.expect φ l' b - C.expect φ l b = ∑ s ∈ C.states, C.prob s * f s := by
  unfold Contract.expect
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by rw [h s]; ring

/-- **The utilitarian value of a transfer** is the relief less the levy, over every horizon reaching the beings
involved. -/
theorem value_id_sub {T : ℕ} (hP : R.parties ⊆ W.upto T) (hQ : R.payers ⊆ W.upto T) :
    C.value T id l' - C.value T id l = R.relief - R.levy := by
  rw [Contract.value_eq, Contract.value_eq, ← Finset.sum_sub_distrib,
    sum_split R.disjoint hP hQ _ fun b hb hj => by
      rw [← mul_sub, expect_sub_eq id b (fun _ => 0) fun s => by rw [R.other s b hb hj]; simp]; simp]
  have e1 : ∑ b ∈ R.parties, (C.chance b * C.expect id l' b - C.chance b * C.expect id l b) = R.relief := by
    unfold relief
    exact Finset.sum_congr rfl fun b hb => by
      rw [← mul_sub, expect_sub_eq id b (R.fee · b) fun s => by rw [R.party_l' s b hb]; rfl]
  have e2 : ∑ j ∈ R.payers, (C.chance j * C.expect id l' j - C.chance j * C.expect id l j) = -R.levy := by
    unfold levy
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← mul_sub, expect_sub_eq id j (fun s => -R.tax s j) fun s => by
      rw [R.payer_l' s j hj]; simp only [id]; ring]
    simp only [mul_neg, Finset.sum_neg_distrib]
  rw [e1, e2]
  ring

/-- **What the chooser `min (·) t` sees** of a progressive transfer: the parties' relief alone. -/
theorem value_min_sub (hp : R.Progressive) {T : ℕ} (hP : R.parties ⊆ W.upto T) (hQ : R.payers ⊆ W.upto T) :
    C.value T (fun x => min x R.t) l' - C.value T (fun x => min x R.t) l = R.relief := by
  rw [Contract.value_eq, Contract.value_eq, ← Finset.sum_sub_distrib,
    sum_split R.disjoint hP hQ _ fun b hb hj => by
      rw [← mul_sub, expect_sub_eq _ b (fun _ => 0) fun s => by rw [R.other s b hb hj]; simp]; simp]
  have e2 : ∑ j ∈ R.payers,
      (C.chance j * C.expect (fun x => min x R.t) l' j - C.chance j * C.expect (fun x => min x R.t) l j) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [← mul_sub, expect_sub_eq _ j (fun _ => 0) fun s => by
        have h1 := hp s j hj
        have h2 : R.t ≤ C.welfare l s j := by rw [R.payer_l' s j hj] at h1; linarith [R.tax_nonneg s j]
        simp only [min_eq_right h1, min_eq_right h2, add_zero]]
      simp
  rw [e2, add_zero]
  unfold relief
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← mul_sub, expect_sub_eq _ b (R.fee · b) fun s => by
    have h1 := R.party_le s b hb
    have h2 : C.welfare l s b ≤ R.t := by rw [R.party_l' s b hb] at h1; linarith [R.fee_nonneg s b]
    show min (C.welfare l' s b) R.t = min (C.welfare l s b) R.t + R.fee s b
    rw [min_eq_left h1, min_eq_left h2, R.party_l' s b hb]]

/-- **Every chooser follows the utilitarian on a progressive transfer**: every chooser weakly prefers it exactly when
the levy is at most the relief. -/
theorem prefers_iff (hp : R.Progressive) : C.Prefers l' l ↔ R.levy ≤ R.relief := by
  rw [prefers_iff_of_separated (R.separated hp)]
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and (eventually_subset₂ R.parties R.payers)).exists
    linarith [R.value_id_sub h2.1 h2.2]
  · intro h
    exact (eventually_subset₂ R.parties R.payers).mono fun T hT => by linarith [R.value_id_sub hT.1 hT.2]

/-- **Moving a cost off those it is meant to protect is superior.** A progressive transfer whose levy does not exceed
the relief, and that relieves some party of some cost, is superior: every chooser weakly prefers it and the chooser
`min (·) t` strictly. It holds when the utilitarian is indifferent (the levy equals the relief). -/
theorem superior (hp : R.Progressive) (h : R.levy ≤ R.relief) (hr : 0 < R.relief) : C.Superior l' l :=
  ⟨(R.prefers_iff hp).2 h, _, chooser_min R.t,
    (eventually_subset₂ R.parties R.payers).mono fun T hT => by linarith [R.value_min_sub hp hT.1 hT.2]⟩

end Transfer

/-! ## 4. Ladders: how many layers, how large a bench -/

/-- The fall in `E` from `n` to `n + 1`: what the `(n+1)`-th rung (a layer of review, or two more judges) is worth,
per unit at stake. -/
def drop (E : ℕ → ℝ) (n : ℕ) : ℝ := E n - E (n + 1)

/-- **Diminishing falls add up to no more than their first.** If the falls of `E` never rise, `E` falls from `n` to
`n + d` by at most `d` times its fall at `n`. -/
theorem sub_le_mul_drop {E : ℕ → ℝ} (hΔ : Antitone (drop E)) (n d : ℕ) :
    E n - E (n + d) ≤ d * drop E n := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := hΔ (Nat.le_add_right n d)
    unfold drop at h ih ⊢
    rw [show n + (d + 1) = n + d + 1 by omega]
    push_cast
    linarith

/-- **A first rung not worth its cost exists** whenever some rung is not: the least such `k`. -/
theorem exists_first {g : ℕ → ℝ} {B : ℝ} (h : ∃ k, g k < B) : ∃ k, (∀ j < k, B ≤ g j) ∧ g k < B := by
  classical
  exact ⟨Nat.find h, fun j hj => not_lt.1 (Nat.find_min h hj), Nat.find_spec h⟩

/-- **The utilitarian's best number of rungs.** With each unit of error costing `V ≥ 0` and each rung costing `B`, the
total cost `V E n + B n` is least at the first `k` at which the next rung's fall in error is worth less than its cost
(`V · drop E k < B`), provided the falls never rise. -/
theorem util_best {E : ℕ → ℝ} {V B : ℝ} (hV : 0 ≤ V) (hΔ : Antitone (drop E)) {k : ℕ}
    (hk1 : ∀ j < k, B ≤ V * drop E j) (hk2 : V * drop E k < B) (n : ℕ) :
    V * E k + B * k ≤ V * E n + B * n := by
  rcases le_total n k with hnk | hkn
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
    have key : ∀ i ≤ d, V * E (n + i) + B * ((n + i : ℕ) : ℝ) ≤ V * E n + B * n := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := hk1 (n + i) (by omega)
        unfold drop at h2
        rw [show n + (i + 1) = n + i + 1 by omega]
        push_cast at h1 ⊢
        linarith
    exact key d le_rfl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have h1 := mul_le_mul_of_nonneg_left (sub_le_mul_drop hΔ k d) hV
    have h3 := mul_le_mul_of_nonneg_left hk2.le (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    push_cast
    nlinarith

/-- **Past the best number, every further rung is a strict loss for the utilitarian.** -/
theorem util_best_lt {E : ℕ → ℝ} {V B : ℝ} (hV : 0 ≤ V) (hΔ : Antitone (drop E)) {k : ℕ}
    (hk2 : V * drop E k < B) {n : ℕ} (hn : k < n) : V * E k + B * k < V * E n + B * n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn.le
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h1 := mul_le_mul_of_nonneg_left (sub_le_mul_drop hΔ k d) hV
  have h3 := mul_lt_mul_of_pos_left hk2 hd
  push_cast
  nlinarith

section LadderDef

open Classical

/-- **A ladder of court systems** (premises G and I made concrete for the number of layers of review, or the size of
a bench). `lay n` is the court system with `n` rungs, the rest of the law unchanged, and the contract chooses among
`lay 0, …, lay K`. With `n` rungs a party's case is decided wrongly in the states `wrong n`, whose chance is `E n` per
unit of the party's cases (`case b`); a wrong decision costs the party `L b` (the other side's gain is not counted: it
is a windfall from a court's error, the core's `Windfalls` premise, read through
`Windfalls.ofGain`, as malice is not counted). Each rung costs the payers `tax`, state by state; nothing else changes. -/
structure Ladder (C : Contract W) where
  lay : ℕ → C.Law
  K : ℕ
  feasible_lay : ∀ n ≤ K, lay n ∈ C.feasible
  only_lay : ∀ l ∈ C.feasible, ∃ n ≤ K, l = lay n
  parties : Finset W.Being
  payers : Finset W.Being
  disjoint : Disjoint parties payers
  t : ℝ
  w : W.Being → ℝ
  L : W.Being → ℝ
  w_le : ∀ b ∈ parties, w b ≤ t
  L_nonneg : ∀ b ∈ parties, 0 ≤ L b
  case : W.Being → ℝ
  case_nonneg : ∀ b ∈ parties, 0 ≤ case b
  E : ℕ → ℝ
  wrong : ℕ → C.State → W.Being → Prop
  wrong_mass : ∀ n ≤ K, ∀ b ∈ parties, mass C (wrong n) b = E n * case b
  party : ∀ n ≤ K, ∀ s, ∀ b ∈ parties, C.welfare (lay n) s b = w b - if wrong n s b then L b else 0
  tax : C.State → W.Being → ℝ
  tax_nonneg : ∀ s b, 0 ≤ tax s b
  payer : ∀ n ≤ K, ∀ s, ∀ j ∈ payers, C.welfare (lay n) s j = C.welfare (lay 0) s j - n * tax s j
  other : ∀ n ≤ K, ∀ s b, b ∉ parties → b ∉ payers → C.welfare (lay n) s b = C.welfare (lay 0) s b

end LadderDef

namespace Ladder

variable (Lad : Ladder C)

/-- What is at stake in the parties' cases, behind the veil. -/
noncomputable def stake : ℝ := ∑ b ∈ Lad.parties, C.chance b * Lad.L b * Lad.case b

/-- What one rung costs, behind the veil. -/
noncomputable def perRung : ℝ := ∑ j ∈ Lad.payers, C.chance j * ∑ s ∈ C.states, C.prob s * Lad.tax s j

/-- **Premise: progressive funding.** Even with every rung the contract can choose, the payers stay at or above the
level `t` that no party exceeds. -/
def Progressive : Prop := ∀ s, ∀ j ∈ Lad.payers, Lad.t ≤ C.welfare (Lad.lay Lad.K) s j

/-- Going from `m` rungs to `n ≥ m` rungs is a court reform. -/
noncomputable def reform (m n : ℕ) (hmn : m ≤ n) (hn : n ≤ Lad.K) : Reform C (Lad.lay m) (Lad.lay n) where
  parties := Lad.parties
  payers := Lad.payers
  disjoint := Lad.disjoint
  t := Lad.t
  w := Lad.w
  L := Lad.L
  w_le := Lad.w_le
  L_nonneg := Lad.L_nonneg
  wrong := Lad.wrong m
  wrong' := Lad.wrong n
  party_l := Lad.party m (hmn.trans hn)
  party_l' := Lad.party n hn
  cost s j := ((n : ℝ) - m) * Lad.tax s j
  cost_nonneg s j := mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 hmn)) (Lad.tax_nonneg s j)
  payer_l' s j hj := by
    rw [Lad.payer n hn s j hj, Lad.payer m (hmn.trans hn) s j hj]
    ring
  other s b hb hj := by rw [Lad.other n hn s b hb hj, Lad.other m (hmn.trans hn) s b hb hj]

variable {Lad}

theorem reform_progressive (hp : Lad.Progressive) {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ Lad.K) :
    (Lad.reform m n hmn hn).Progressive := by
  intro s j hj
  have h1 := hp s j hj
  show Lad.t ≤ C.welfare (Lad.lay n) s j
  rw [Lad.payer n hn s j hj]
  rw [Lad.payer Lad.K le_rfl s j hj] at h1
  have : (n : ℝ) * Lad.tax s j ≤ Lad.K * Lad.tax s j :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) (Lad.tax_nonneg s j)
  linarith

theorem reform_rates {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ Lad.K) :
    ∀ b ∈ (Lad.reform m n hmn hn).parties, mass C (Lad.reform m n hmn hn).wrong b = Lad.E m * Lad.case b ∧
      mass C (Lad.reform m n hmn hn).wrong' b = Lad.E n * Lad.case b :=
  fun b hb => ⟨Lad.wrong_mass m (hmn.trans hn) b hb, Lad.wrong_mass n hn b hb⟩

theorem reform_gain {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ Lad.K) :
    (Lad.reform m n hmn hn).gain = (Lad.E m - Lad.E n) * Lad.stake := by
  rw [Reform.gain_rates _ (reform_rates hmn hn)]
  rfl

theorem reform_burden {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ Lad.K) :
    (Lad.reform m n hmn hn).burden = ((n : ℝ) - m) * Lad.perRung := by
  unfold Reform.burden perRung
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show C.chance j * ∑ s ∈ C.states, C.prob s * (((n : ℝ) - m) * Lad.tax s j) = _
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem reform_lowers (hE : Antitone Lad.E) {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ Lad.K) :
    (Lad.reform m n hmn hn).Lowers :=
  Reform.lowers_of_rates _ (reform_rates hmn hn) (hE hmn) Lad.case_nonneg

/-- **The veil's choice of the number of rungs, for every chooser.** Under progressive funding, if every rung lowers
the chance of a wrong decision (`E` strictly falls), the falls never rise (diminishing value), and something is at
stake, let `k` be the first rung whose fall in error is worth less than a rung's cost. Then the court system with `n`
rungs (`n ≤ K`) is justified exactly when `n ≥ min k K`. Fewer rungs are beaten by one more (every chooser weakly
prefers it, the chooser `min (·) t` strictly); more rungs are not beaten: the utilitarian rejects every further rung,
but the chooser `min (·) t` rejects every removal. So the veil fixes a floor, `k`, and the utilitarian picks it
(`util_best`); risk-averse choosers may want more. -/
theorem justified_iff (hp : Lad.Progressive) (hE : StrictAnti Lad.E) (hΔ : Antitone (drop Lad.E))
    (hV : 0 < Lad.stake) {k : ℕ} (hk1 : ∀ j < k, Lad.perRung ≤ Lad.stake * drop Lad.E j)
    (hk2 : Lad.stake * drop Lad.E k < Lad.perRung) {n : ℕ} (hn : n ≤ Lad.K) :
    C.Justified (Lad.lay n) ↔ min k Lad.K ≤ n := by
  constructor
  · intro hj
    by_contra hlt
    push Not at hlt
    have hnk : n < k := lt_of_lt_of_le hlt (min_le_left _ _)
    have hnK : n + 1 ≤ Lad.K := lt_of_lt_of_le hlt (min_le_right _ _)
    have hg := reform_gain (Lad := Lad) (Nat.le_succ n) hnK
    have hb := reform_burden (Lad := Lad) (Nat.le_succ n) hnK
    have hd : 0 < drop Lad.E n := sub_pos.2 (hE (Nat.lt_succ_self n))
    refine hj.2 _ (Lad.feasible_lay _ hnK) ((Lad.reform n (n + 1) (Nat.le_succ n) hnK).superior_of_le
      (reform_progressive hp _ hnK) (reform_lowers hE.antitone _ hnK) ?_ ?_)
    · rw [hg, hb]
      have := hk1 n hnk
      unfold drop at this
      push_cast
      linarith
    · rw [hg]
      exact mul_pos hd hV
  · intro hkn
    refine ⟨Lad.feasible_lay n hn, fun l' hl' hsup => ?_⟩
    obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · refine (Lad.reform m n hmn.le hn).not_superior_back (reform_progressive hp _ hn) ?_ hsup
      rw [reform_gain]
      exact mul_pos (sub_pos.2 (hE hmn)) hV
    · exact Contract.superior_irrefl _ hsup
    · have hkn' : k ≤ n := by
        rcases le_total k Lad.K with h | h
        · rwa [min_eq_left h] at hkn
        · rw [min_eq_right h] at hkn
          omega
      refine (Lad.reform n m hnm.le hm).not_superior ?_ hsup
      rw [reform_gain, reform_burden]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm.le
      have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      have h1 := sub_le_mul_drop hΔ n d
      have h2 := hΔ hkn'
      have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2
        (Nat.cast_nonneg d))) hV.le
      have h4 := mul_lt_mul_of_pos_left hk2 (lt_of_lt_of_le one_pos hd)
      push_cast
      nlinarith

end Ladder

/-! ## 5. (a) Appeals as error correction -/

/-- **The chance of a wrong decision after `n` layers of review.** A first-instance court errs with chance `e`. Each
layer of independent review catches an error with chance `r` and wrongly reverses a correct decision with chance
`e'`. -/
noncomputable def errAfter (e r e' : ℝ) : ℕ → ℝ
  | 0 => e
  | n + 1 => errAfter e r e' n * (1 - r) + (1 - errAfter e r e' n) * e'

variable {e r e' : ℝ}

/-- Each layer maps the error `E` to `e' + (1 - r - e') E`. -/
theorem errAfter_succ (n : ℕ) : errAfter e r e' (n + 1) = e' + (1 - r - e') * errAfter e r e' n := by
  simp only [errAfter]
  ring

/-- **When one appeal helps.** The first layer of review lowers the chance of a wrong decision exactly when it
catches more errors than it makes: `e r > (1 - e) e'`. -/
theorem appeal_lowers_iff : errAfter e r e' 1 < errAfter e r e' 0 ↔ (1 - e) * e' < e * r := by
  simp only [errAfter]
  constructor <;> intro h <;> linarith

/-- The first layer's fall in the error: `e r - (1 - e) e'`. -/
theorem drop_errAfter_zero : drop (errAfter e r e') 0 = e * r - (1 - e) * e' := by
  simp only [drop, errAfter]
  ring

/-- **Each layer is worth `1 - r - e'` times the one before.** -/
theorem drop_errAfter_succ (n : ℕ) :
    drop (errAfter e r e') (n + 1) = (1 - r - e') * drop (errAfter e r e') n := by
  simp only [drop, errAfter_succ]
  ring

/-- **The value of the `(n+1)`-th layer**: `(e r - (1 - e) e') (1 - r - e')ⁿ`, geometric in the number of layers. -/
theorem drop_errAfter (n : ℕ) :
    drop (errAfter e r e') n = (e * r - (1 - e) * e') * (1 - r - e') ^ n := by
  induction n with
  | zero => rw [drop_errAfter_zero, pow_zero, mul_one]
  | succ n ih => rw [drop_errAfter_succ, ih, pow_succ]; ring

/-- **The value of a second layer** is the value of the first times `1 - r - e'`: small when the review is good
(`r + e'` near 1), and negative, a second layer raising the error, when `r + e' > 1`. -/
theorem second_layer : drop (errAfter e r e') 1 = (1 - r - e') * drop (errAfter e r e') 0 :=
  drop_errAfter_succ 0

/-- **The floor no number of layers goes below.** With `r + e' ≠ 0` the error after `n` layers is
`e* + (1 - r - e')ⁿ (e - e*)`, where `e* = e' / (r + e')`: the errors that review itself makes. -/
theorem errAfter_eq (h : r + e' ≠ 0) (n : ℕ) :
    errAfter e r e' n = e' / (r + e') + (1 - r - e') ^ n * (e - e' / (r + e')) := by
  induction n with
  | zero => simp [errAfter]
  | succ n ih =>
    rw [errAfter_succ, ih, pow_succ]
    field_simp
    ring

/-- **More layers have diminishing value.** If the first layer helps (`e r ≥ (1 - e) e'`) and `0 ≤ 1 - r - e' ≤ 1`,
the value of each further layer is at most that of the one before. -/
theorem drop_errAfter_antitone (hD : 0 ≤ e * r - (1 - e) * e') (hρ0 : 0 ≤ 1 - r - e') (hρ1 : 1 - r - e' ≤ 1) :
    Antitone (drop (errAfter e r e')) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [drop_errAfter_succ]
  have h0 : 0 ≤ drop (errAfter e r e') n := by
    rw [drop_errAfter]
    exact mul_nonneg hD (pow_nonneg hρ0 n)
  nlinarith

/-- **Every layer lowers the error** when the first helps strictly (`e r > (1 - e) e'`) and `r + e' < 1`. -/
theorem errAfter_strictAnti (hD : 0 < e * r - (1 - e) * e') (hρ0 : 0 < 1 - r - e') :
    StrictAnti (errAfter e r e') := by
  refine strictAnti_nat_of_succ_lt fun n => ?_
  have h := drop_errAfter (e := e) (r := r) (e' := e') n
  unfold drop at h
  have : 0 < (e * r - (1 - e) * e') * (1 - r - e') ^ n := mul_pos hD (pow_pos hρ0 n)
  linarith

/-- **Some layer is not worth its cost**, when layers cost something and `1 - r - e' < 1`: the values of the layers
fall geometrically to zero. -/
theorem exists_layer_not_worth {V B : ℝ} (hB : 0 < B) (hρ1 : 1 - r - e' < 1) :
    ∃ k, (∀ j < k, B ≤ V * drop (errAfter e r e') j) ∧ V * drop (errAfter e r e') k < B := by
  apply exists_first
  simp only [drop_errAfter]
  by_cases hVD : V * (e * r - (1 - e) * e') ≤ 0
  · refine ⟨0, ?_⟩
    simp only [pow_zero, mul_one]
    linarith
  · push Not at hVD
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hB hVD) hρ1
    refine ⟨k, ?_⟩
    rw [lt_div_iff₀ hVD] at hk
    linarith

/-- **The right of appeal, for every chooser.** A court reform that adds one layer of review (the parties' rate of
wrong decisions goes from `e` to `errAfter e r e' 1`), progressively funded, is weakly preferred by every chooser if
and only if its expected cost is at most `(e r - (1 - e) e')` times the stake, when the appeal helps
(`e r ≥ (1 - e) e'`). -/
theorem appeal_prefers_iff {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b)
    (h : ∀ b ∈ R.parties, mass C R.wrong b = e * case b ∧ mass C R.wrong' b = errAfter e r e' 1 * case b)
    (hD : 0 ≤ e * r - (1 - e) * e') :
    C.Prefers l' l ↔ R.burden ≤ (e * r - (1 - e) * e') * R.stake case := by
  have e1 : errAfter e r e' 1 = e - (e * r - (1 - e) * e') := by simp only [errAfter]; ring
  rw [R.prefers_iff_rates hp h (by rw [e1]; linarith) hc, e1, sub_sub_cancel]

/-- **An appeal that does not pay is never adopted**, whoever pays: if `(e r - (1 - e) e')` times the stake is below
the expected cost (in particular whenever the review makes more errors than it catches), the reform is not superior. -/
theorem appeal_rejected {l l' : C.Law} (R : Reform C l l') {case : W.Being → ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = e * case b ∧ mass C R.wrong' b = errAfter e r e' 1 * case b)
    (hlt : (e * r - (1 - e) * e') * R.stake case < R.burden) : ¬ C.Superior l' l := by
  refine R.not_superior ?_
  rw [R.gain_rates h]
  simp only [errAfter] at hlt ⊢
  linarith [show (e - (e * (1 - r) + (1 - e) * e')) = e * r - (1 - e) * e' by ring]

/-- **The veil's number of layers of review, for every chooser.** In a ladder whose rate of wrong decisions is the
appeal recursion (`E = errAfter e r e'`), with the first layer helping strictly, `0 < 1 - r - e' < 1`, something at
stake and each layer costing something, there is a first layer `k` not worth its cost, and the court system with `n`
layers (`n ≤ K`) is justified exactly when `n ≥ min k K`. The utilitarian's choice is `k` (`util_best`). -/
theorem appeal_layers (Lad : Ladder C) (hE : Lad.E = errAfter e r e') (hp : Lad.Progressive)
    (hD : 0 < e * r - (1 - e) * e') (hρ0 : 0 < 1 - r - e') (hρ1 : 1 - r - e' < 1) (hV : 0 < Lad.stake)
    (hB : 0 < Lad.perRung) :
    ∃ k, (∀ j < k, Lad.perRung ≤ Lad.stake * drop (errAfter e r e') j) ∧
      Lad.stake * drop (errAfter e r e') k < Lad.perRung ∧
      ∀ n ≤ Lad.K, (C.Justified (Lad.lay n) ↔ min k Lad.K ≤ n) := by
  obtain ⟨k, hk1, hk2⟩ := exists_layer_not_worth (V := Lad.stake) hB hρ1
  refine ⟨k, hk1, hk2, fun n hn => ?_⟩
  have hS : StrictAnti Lad.E := by rw [hE]; exact errAfter_strictAnti hD hρ0
  have hA : Antitone (drop Lad.E) := by rw [hE]; exact drop_errAfter_antitone hD.le hρ0.le hρ1.le
  exact Ladder.justified_iff hp hS hA hV (by rw [hE]; exact hk1) (by rw [hE]; exact hk2) hn

/-! ### Review under G: who reviews matters -/

/-- **One reviewer from the same pool, under G.** If a judge is bad with chance `p` (a bad judge sides with the party
in the wrong: it makes every error it can and reverses every correct decision it reviews) and a good judge never errs
at first instance and reviews with catch chance `rg ≤ 1` and false-reversal chance `eg ≥ 0`, then `e = p`,
`r = (1 - p) rg`, `e' = p + (1 - p) eg`, and one appeal never lowers the error: `e r - (1 - e) e' ≤ 0`. A bad
reviewer undoes as many right decisions as a good one corrects bad ones. -/
theorem single_reviewer_same_pool {p rg eg : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hrg : rg ≤ 1) (heg : 0 ≤ eg) :
    p * ((1 - p) * rg) - (1 - p) * (p + (1 - p) * eg) ≤ 0 := by
  have h1 := mul_nonneg (sub_nonneg.2 hp1) (mul_nonneg hp0 (sub_nonneg.2 hrg))
  have h2 := mul_nonneg (sub_nonneg.2 hp1) (mul_nonneg (sub_nonneg.2 hp1) heg)
  nlinarith

/-- **The general form under G.** With honest first-instance error `ε` as well, `e = p + (1 - p) ε`, and the value of
one appeal is `(1 - p) ((p + (1 - p) ε) rg - (1 - ε) (p + (1 - p) eg))`: with `rg = 1`, `eg = 0` it is
`(1 - p) ε`, the honest errors alone. One reviewer from the same pool corrects honest error, not corruption. -/
theorem appeal_value_under_G (p ε rg eg : ℝ) :
    (p + (1 - p) * ε) * ((1 - p) * rg) - (1 - (p + (1 - p) * ε)) * (p + (1 - p) * eg) =
      (1 - p) * ((p + (1 - p) * ε) * rg - (1 - ε) * (p + (1 - p) * eg)) := by
  ring

/-- **A reviewing body less likely to be bad.** If the first-instance judge is bad with chance `p`, the reviewing body
(a panel deciding by majority, say) is bad with chance `P`, good judges never err, and a bad body sides with the party
in the wrong, then `e = p`, `r = 1 - P`, `e' = P`, and the value of the appeal is exactly `p - P`. Review helps
against corruption exactly when the reviewing body is less likely to be corrupt than the judge it reviews. -/
theorem appeal_value_panel (p P : ℝ) : p * (1 - P) - (1 - p) * P = p - P := by
  ring

/-! ## 6. (e) Bench size -/

/-- **Condorcet's jury identity, restated** (proved in `Lex.Majority`: `jury_zero` and `jury_succ_sub`, for
`R = Lex.Majority.jury q`; not re-proved here). `R m` is the chance that a majority of a bench of `2m + 1`
independent judges, each right with chance `q`, decides rightly. -/
def JuryLaw (R : ℕ → ℝ) (q : ℝ) : Prop :=
  R 0 = q ∧ ∀ m, R (m + 1) - R m = ((2 * m + 1).choose m : ℝ) * q ^ (m + 1) * (1 - q) ^ (m + 1) * (q - (1 - q))

/-- **The jury identity is consistent**: the sequence it defines by recursion satisfies it, for every `q`. -/
noncomputable def juryRec (q : ℝ) : ℕ → ℝ
  | 0 => q
  | m + 1 => juryRec q m + ((2 * m + 1).choose m : ℝ) * q ^ (m + 1) * (1 - q) ^ (m + 1) * (q - (1 - q))

theorem juryRec_law (q : ℝ) : JuryLaw (juryRec q) q :=
  ⟨rfl, fun m => by simp only [juryRec]; ring⟩

/-- **Condorcet's jury satisfies the jury identity**: `Majority.jury q`, the chance that a majority
of `2m + 1` independent judges, each right with chance `q`, decides rightly, satisfies `JuryLaw` for every `q`
(`Majority.jury_zero`, `Majority.jury_succ_sub`). -/
theorem juryLaw_jury (q : ℝ) : JuryLaw (Majority.jury q) q :=
  ⟨Majority.jury_zero q, Majority.jury_succ_sub q⟩

/-- A binomial identity: `(m + 2) C(2m+3, m+1) = 2 (2m+3) C(2m+1, m)`. -/
theorem choose_step (m : ℕ) :
    ((m : ℝ) + 2) * ((2 * (m + 1) + 1).choose (m + 1) : ℝ) = 2 * (2 * m + 3) * ((2 * m + 1).choose m : ℝ) := by
  have h1 := Nat.add_one_mul_choose_eq (2 * m + 2) m
  have h2 := Nat.choose_mul_succ_eq (2 * m + 1) m
  rw [show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by ring]
  rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, show 2 * m + 1 + 1 - m = m + 2 by omega] at h2
  have h1' : ((2 * m + 2 + 1 : ℕ) : ℝ) * ((2 * m + 2).choose m : ℝ) =
      ((2 * m + 2 + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : ((2 * m + 1).choose m : ℝ) * ((2 * m + 2 : ℕ) : ℝ) =
      ((2 * m + 2).choose m : ℝ) * ((m + 2 : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h1' h2'
  have key : ((m : ℝ) + 1) * (((m : ℝ) + 2) * ((2 * m + 2 + 1).choose (m + 1) : ℝ) -
      2 * (2 * m + 3) * ((2 * m + 1).choose m : ℝ)) = 0 := by
    linear_combination (-((m : ℝ) + 2)) * h1' - (2 * (m : ℝ) + 3) * h2'
  rcases mul_eq_zero.1 key with h | h
  · linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  · linarith

variable {R : ℕ → ℝ} {q : ℝ}

/-- **Each two judges added change the bench's reliability by `(2(2m+3)/(m+2)) q (1-q)` times the change before.** -/
theorem jury_inc_step (hR : JuryLaw R q) (m : ℕ) :
    ((m : ℝ) + 2) * (R (m + 2) - R (m + 1)) = 2 * (2 * m + 3) * (q * (1 - q)) * (R (m + 1) - R m) := by
  rw [hR.2 (m + 1), hR.2 m]
  have := choose_step m
  calc ((m : ℝ) + 2) * (((2 * (m + 1) + 1).choose (m + 1) : ℝ) * q ^ (m + 1 + 1) * (1 - q) ^ (m + 1 + 1) *
        (q - (1 - q)))
      = (((m : ℝ) + 2) * ((2 * (m + 1) + 1).choose (m + 1) : ℝ)) * q ^ (m + 1 + 1) * (1 - q) ^ (m + 1 + 1) *
        (q - (1 - q)) := by ring
    _ = _ := by rw [this]; ring

/-- **Two more judges always help** (Condorcet, `Lex.Majority.jury_strictMono`, here from the restated identity):
for `1/2 < q < 1`. -/
theorem jury_inc_pos (hR : JuryLaw R q) (hq : 1 / 2 < q) (hq1 : q < 1) (m : ℕ) : 0 < R (m + 1) - R m := by
  rw [hR.2 m]
  have h4 : (0 : ℝ) < ((2 * m + 1).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < q - (1 - q) := by linarith
  have h3 : 0 < q := by linarith
  positivity

/-- **Diminishing value of bench size.** For `1/2 < q < 1`, each two judges added are worth strictly less than the
two before. -/
theorem jury_inc_lt (hR : JuryLaw R q) (hq : 1 / 2 < q) (hq1 : q < 1) (m : ℕ) :
    R (m + 2) - R (m + 1) < R (m + 1) - R m := by
  have h := jury_inc_step hR m
  have hpos := jury_inc_pos hR hq hq1 m
  have hqq : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have k1 : 2 * (2 * (m : ℝ) + 3) * (q * (1 - q)) * (R (m + 1) - R m) ≤
      2 * (2 * m + 3) * (1 / 4) * (R (m + 1) - R m) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqq (by positivity)) hpos.le
  nlinarith

/-- **Geometric decay.** Each two judges added are worth at most `4 q (1 - q)` times the two before. -/
theorem jury_inc_le_geom (hR : JuryLaw R q) (hq : 1 / 2 < q) (hq1 : q < 1) (m : ℕ) :
    R (m + 2) - R (m + 1) ≤ 4 * (q * (1 - q)) * (R (m + 1) - R m) := by
  have h := jury_inc_step hR m
  have hpos := jury_inc_pos hR hq hq1 m
  have hqq : 0 ≤ q * (1 - q) := mul_nonneg (by linarith) (by linarith)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have k : 2 * (2 * (m : ℝ) + 3) * (q * (1 - q)) * (R (m + 1) - R m) ≤
      ((m : ℝ) + 2) * (4 * (q * (1 - q)) * (R (m + 1) - R m)) := by
    have := mul_nonneg hqq hpos.le
    nlinarith
  have hm2 : (0 : ℝ) < m + 2 := by positivity
  rw [← h] at k
  exact le_of_mul_le_mul_left k hm2

/-- The error of a bench of `2m + 1`: `1 - R m`. Its falls are the jury increments. -/
theorem drop_benchErr (m : ℕ) : drop (fun m => 1 - R m) m = R (m + 1) - R m := by
  simp only [drop]
  ring

/-- **Larger benches err less**, strictly, for `1/2 < q < 1`. -/
theorem benchErr_strictAnti (hR : JuryLaw R q) (hq : 1 / 2 < q) (hq1 : q < 1) :
    StrictAnti fun m => 1 - R m :=
  strictAnti_nat_of_succ_lt fun m => by linarith [jury_inc_pos hR hq hq1 m]

/-- **The value of two more judges never rises.** -/
theorem benchErr_drop_antitone (hR : JuryLaw R q) (hq : 1 / 2 < q) (hq1 : q < 1) :
    Antitone (drop fun m => 1 - R m) :=
  antitone_nat_of_succ_le fun m => by
    rw [drop_benchErr, drop_benchErr]
    exact (jury_inc_lt hR hq hq1 m).le

/-- **Some pair of judges is not worth its cost**, when judges cost something. -/
theorem exists_bench_not_worth (hR : JuryLaw R q) (hq : 1 / 2 < q) (hq1 : q < 1) {V B : ℝ} (hB : 0 < B) :
    ∃ k, (∀ j < k, B ≤ V * drop (fun m => 1 - R m) j) ∧ V * drop (fun m => 1 - R m) k < B := by
  apply exists_first
  set ρ := 4 * (q * (1 - q)) with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
  have hρ1 : ρ < 1 := by rw [hρ]; nlinarith [sq_nonneg (q - 1 / 2), sq_pos_of_pos (show 0 < q - 1 / 2 by linarith)]
  have hgeom : ∀ m, drop (fun m => 1 - R m) m ≤ ρ ^ m * (R 1 - R 0) := by
    intro m
    induction m with
    | zero => rw [drop_benchErr]; simp
    | succ m ih =>
      rw [drop_benchErr] at ih ⊢
      have := jury_inc_le_geom hR hq hq1 m
      rw [pow_succ]
      nlinarith
  have hd0 := jury_inc_pos hR hq hq1 0
  by_cases hV : V ≤ 0
  · refine ⟨0, ?_⟩
    rw [drop_benchErr]
    nlinarith
  · push Not at hV
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hB (mul_pos hV hd0)) hρ1
    refine ⟨k, ?_⟩
    rw [lt_div_iff₀ (mul_pos hV hd0)] at hk
    have := mul_le_mul_of_nonneg_left (hgeom k) hV.le
    nlinarith

/-- **The veil's bench size, for every chooser.** In a ladder whose rungs are pairs of judges (`lay m`: a bench of
`2m + 1` deciding by majority), each judge independently right with chance `1/2 < q < 1` (the bench's rate of wrong
decisions is `1 - R m`, `R` satisfying the restated jury identity), under progressive funding, with something at stake
and judges costing something: there is a first pair `k` not worth its cost, and a bench of `2n + 1` (`n ≤ K`) is
justified exactly when `n ≥ min k K`. The utilitarian's choice is `2k + 1` (`util_best`). -/
theorem bench_size (Lad : Ladder C) (hR : JuryLaw R q) (hq : 1 / 2 < q) (hq1 : q < 1)
    (hE : Lad.E = fun m => 1 - R m) (hp : Lad.Progressive) (hV : 0 < Lad.stake) (hB : 0 < Lad.perRung) :
    ∃ k, (∀ j < k, Lad.perRung ≤ Lad.stake * (R (j + 1) - R j)) ∧ Lad.stake * (R (k + 1) - R k) < Lad.perRung ∧
      ∀ n ≤ Lad.K, (C.Justified (Lad.lay n) ↔ min k Lad.K ≤ n) := by
  obtain ⟨k, hk1, hk2⟩ := exists_bench_not_worth hR hq hq1 (V := Lad.stake) hB
  refine ⟨k, fun j hj => by rw [← drop_benchErr]; exact hk1 j hj, by rw [← drop_benchErr]; exact hk2,
    fun n hn => ?_⟩
  have hS : StrictAnti Lad.E := by rw [hE]; exact benchErr_strictAnti hR hq hq1
  have hA : Antitone (drop Lad.E) := by rw [hE]; exact benchErr_drop_antitone hR hq hq1
  exact Ladder.justified_iff hp hS hA hV (by rw [hE]; exact hk1) (by rw [hE]; exact hk2) hn

/-- **A panel reviews better than one judge, under G** (with `appeal_value_panel`). If judges are bad with chance
`p = 1 - q < 1/2`, good judges never err, and the reviewing panel of `2m + 1` (`m ≥ 1`) is bad (its majority bad)
with chance `1 - R m`, the value of an appeal to it is `R m - q > 0`. One judge (`m = 0`) gives `0`
(`single_reviewer_same_pool`). -/
theorem panel_review_helps (hR : JuryLaw R q) (hq : 1 / 2 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) :
    0 < (1 - q) * (1 - (1 - R m)) - (1 - (1 - q)) * (1 - R m) := by
  have hmono : ∀ n, R 1 ≤ R (n + 1) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => linarith [jury_inc_pos hR hq hq1 (n + 1)]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h0 := jury_inc_pos hR hq hq1 0
  rw [hR.1] at h0
  have := hmono n
  nlinarith

/-! ### Odd benches -/

/-- `tail q N j`: the chance that at least `j` of `N` independent judges, each right with chance `q`, are right
(restated from `Lex.Majority.tail`, the same definition). -/
noncomputable def tail (q : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | N + 1, j + 1 => q * tail q N j + (1 - q) * tail q N (j + 1)

/-- **An even bench is no better than the odd bench one smaller.** A bench of `2m + 2` deciding by majority, with a
tie settled by a fair draw, decides rightly with chance `(P(≥ m+1 right) + P(≥ m+2 right)) / 2`; this equals the chance
for a bench of `2m + 1`. The hypothesis `htail` is `Lex.Majority.tail_sub_succ` (proved there, not re-proved here). So
the extra judge costs and adds nothing: benches are odd. -/
theorem even_bench_eq_odd (htail : ∀ N j, tail q N j - tail q N (j + 1) =
    (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j)) (m : ℕ) :
    (tail q (2 * m + 2) (m + 1) + tail q (2 * m + 2) (m + 2)) / 2 = tail q (2 * m + 1) (m + 1) := by
  have e1 : tail q (2 * m + 2) (m + 1) = q * tail q (2 * m + 1) m + (1 - q) * tail q (2 * m + 1) (m + 1) := by
    rw [show 2 * m + 2 = 2 * m + 1 + 1 by ring]
    simp only [tail]
  have e2 : tail q (2 * m + 2) (m + 2) =
      q * tail q (2 * m + 1) (m + 1) + (1 - q) * tail q (2 * m + 1) (m + 1 + 1) := by
    rw [show 2 * m + 2 = 2 * m + 1 + 1 by ring, show m + 2 = m + 1 + 1 by ring]
    simp only [tail]
  have h1 := htail (2 * m + 1) m
  have h2 := htail (2 * m + 1) (m + 1)
  rw [show 2 * m + 1 - m = m + 1 by omega] at h1
  rw [show 2 * m + 1 - (m + 1) = m by omega, Nat.choose_symm_half] at h2
  rw [e1, e2]
  linear_combination (1 / 2) * (q * h1 - (1 - q) * h2)

/-! ### The jury identity discharged: the bench theorems for `Majority.jury`

The originals above take the jury identity (`JuryLaw`) and the binomial tail identity (`htail`) as hypotheses. They hold
for Condorcet's jury of `Lex.Majority` (`juryLaw_jury`, `tail_sub_succ_eq`), so each corollary below states the
original for `Majority.jury q` with the hypothesis gone. -/

/-- **The restated tail is `Lex.Majority`'s.** `tail q N j`, the chance that at least `j` of `N` independent judges
each right with chance `q` are right, is `Majority.tail q N j`: the two definitions are the same recursion. -/
theorem tail_eq_majority (q : ℝ) (N j : ℕ) : tail q N j = Majority.tail q N j := by
  induction N generalizing j with
  | zero => cases j <;> simp [tail, Majority.tail]
  | succ N ih => cases j <;> simp [tail, Majority.tail, ih]

/-- **The binomial tail identity, discharged** (`Majority.tail_sub_succ`): the chance of at least `j` right, less the
chance of at least `j + 1`, is the chance of exactly `j`, `C(N, j) q^j (1 - q)^(N - j)`. -/
theorem tail_sub_succ_eq (q : ℝ) (N j : ℕ) :
    tail q N j - tail q N (j + 1) = (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j) := by
  rw [tail_eq_majority, tail_eq_majority]
  exact Majority.tail_sub_succ q N j

/-- **An even bench is no better than the odd bench one smaller, unconditionally.** For every `q`, a bench of `2m + 2`
deciding by majority with a fair draw on ties decides rightly with the same chance as a bench of `2m + 1`
(`even_bench_eq_odd` with its hypothesis discharged by `tail_sub_succ_eq`). -/
theorem even_bench_eq_odd_jury (q : ℝ) (m : ℕ) :
    (tail q (2 * m + 2) (m + 1) + tail q (2 * m + 2) (m + 2)) / 2 = tail q (2 * m + 1) (m + 1) :=
  even_bench_eq_odd (fun N j => tail_sub_succ_eq q N j) m

/-- **Diminishing value of bench size, for Condorcet's jury.** For `1/2 < q < 1`, each two judges added to a bench
deciding by majority are worth strictly less than the two before (`jury_inc_lt` for `Majority.jury q`). -/
theorem jury_inc_lt_jury (hq : 1 / 2 < q) (hq1 : q < 1) (m : ℕ) :
    Majority.jury q (m + 2) - Majority.jury q (m + 1) < Majority.jury q (m + 1) - Majority.jury q m :=
  jury_inc_lt (juryLaw_jury q) hq hq1 m

/-- **Geometric decay, for Condorcet's jury.** Each two judges added are worth at most `4 q (1 - q)` times the two
before (`jury_inc_le_geom` for `Majority.jury q`). -/
theorem jury_inc_le_geom_jury (hq : 1 / 2 < q) (hq1 : q < 1) (m : ℕ) :
    Majority.jury q (m + 2) - Majority.jury q (m + 1) ≤
      4 * (q * (1 - q)) * (Majority.jury q (m + 1) - Majority.jury q m) :=
  jury_inc_le_geom (juryLaw_jury q) hq hq1 m

/-- **Larger benches err less, for Condorcet's jury**, strictly, for `1/2 < q < 1` (`benchErr_strictAnti` for
`Majority.jury q`). -/
theorem benchErr_strictAnti_jury (hq : 1 / 2 < q) (hq1 : q < 1) : StrictAnti fun m => 1 - Majority.jury q m :=
  benchErr_strictAnti (juryLaw_jury q) hq hq1

/-- **The value of two more judges never rises, for Condorcet's jury** (`benchErr_drop_antitone` for
`Majority.jury q`). -/
theorem benchErr_drop_antitone_jury (hq : 1 / 2 < q) (hq1 : q < 1) :
    Antitone (drop fun m => 1 - Majority.jury q m) :=
  benchErr_drop_antitone (juryLaw_jury q) hq hq1

/-- **Some pair of judges is not worth its cost, for Condorcet's jury**, when judges cost something
(`exists_bench_not_worth` for `Majority.jury q`). -/
theorem exists_bench_not_worth_jury (hq : 1 / 2 < q) (hq1 : q < 1) {V B : ℝ} (hB : 0 < B) :
    ∃ k, (∀ j < k, B ≤ V * drop (fun m => 1 - Majority.jury q m) j) ∧
      V * drop (fun m => 1 - Majority.jury q m) k < B :=
  exists_bench_not_worth (juryLaw_jury q) hq hq1 hB

/-- **The veil's bench size, for Condorcet's jury (every chooser).** As `bench_size`, with the bench's chance of
deciding rightly `Majority.jury q` (judges independently right with chance `1/2 < q < 1`) and the jury identity
discharged: under progressive funding, with something at stake and judges costing something, there is a first pair `k`
not worth its cost, and a bench of `2n + 1` (`n ≤ K`) is justified exactly when `n ≥ min k K`. -/
theorem bench_size_jury (Lad : Ladder C) (hq : 1 / 2 < q) (hq1 : q < 1)
    (hE : Lad.E = fun m => 1 - Majority.jury q m) (hp : Lad.Progressive) (hV : 0 < Lad.stake)
    (hB : 0 < Lad.perRung) :
    ∃ k, (∀ j < k, Lad.perRung ≤ Lad.stake * (Majority.jury q (j + 1) - Majority.jury q j)) ∧
      Lad.stake * (Majority.jury q (k + 1) - Majority.jury q k) < Lad.perRung ∧
      ∀ n ≤ Lad.K, (C.Justified (Lad.lay n) ↔ min k Lad.K ≤ n) :=
  bench_size Lad (juryLaw_jury q) hq hq1 hE hp hV hB

/-- **A panel reviews better than one judge, for Condorcet's jury, under G** (`panel_review_helps` for
`Majority.jury q`): if judges are bad with chance `1 - q < 1/2` and good judges never err, an appeal to a panel of
`2m + 1` (`m ≥ 1`) deciding by majority has positive value. -/
theorem panel_review_helps_jury (hq : 1 / 2 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) :
    0 < (1 - q) * (1 - (1 - Majority.jury q m)) - (1 - (1 - q)) * (1 - Majority.jury q m) :=
  panel_review_helps (juryLaw_jury q) hq hq1 hm

/-! ### Bad judges a minority: G3 in place of the raw `p < 1/2`

The bench and panel theorems ask that a judge be bad with chance `p = 1 - q < 1/2` (and `q < 1`). Under G3
(`BadMinority C`: every actor is bad with chance below one half, `BadMinority.share_lt_half`) that holds for every judge
who is an actor, with competence read as the judge's chance of being good, `q = 1 − pBad/mass` (a good judge decides
rightly, a bad one wrongly; judges good or bad independently, each with the chance G2 gives every actor: this reading is
assumed, as in `Lex.Majority`'s `jury_strictMono_of_badMinority`); `q < 1` because every actor is bad in some state
(G2). The corollaries below take `BadMinority C` and an actor instead of `1/2 < q` and `q < 1`. **The court world of
this module (`court`) has two actors, so it cannot carry G3** (`court_not_badMinority`, by `BadMinority.not_two`): the
originals, which do not use G3, are what its models instantiate; the G3 forms apply to worlds of three actors or more
(`Lex.Worlds.oneBad`). -/

/-- **The veil's bench size under G3 (every chooser).** If bad actors are a minority (G3) and a bench's chance of
deciding rightly is Condorcet's jury at the competence of a judge `j` who is an actor (its chance of being good,
`1 − pBad/mass`), then, under progressive funding, with something at stake and judges costing something, there is a
first pair `k` not worth its cost, and a bench of `2n + 1` (`n ≤ K`) is justified exactly when `n ≥ min k K`. -/
theorem bench_size_of_badMinority (Lad : Ladder C) (hG : BadMinority C) {j : W.Being} (hj : W.actor j)
    (hE : Lad.E = fun m => 1 - Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) m)
    (hp : Lad.Progressive) (hV : 0 < Lad.stake) (hB : 0 < Lad.perRung) :
    ∃ k, (∀ i < k, Lad.perRung ≤
        Lad.stake * (Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) (i + 1) -
          Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) i)) ∧
      Lad.stake * (Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) (k + 1) -
        Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) k) < Lad.perRung ∧
      ∀ n ≤ Lad.K, (C.Justified (Lad.lay n) ↔ min k Lad.K ≤ n) :=
  bench_size_jury Lad (Majority.competence_gt_half hG hj) (Majority.competence_lt_one hj) hE hp hV hB

/-- **Larger benches err less under G3.** If bad actors are a minority, a bench of judges deciding by majority, each
right with the chance a judge `j` who is an actor has of being good, errs strictly less with every two judges added. -/
theorem benchErr_strictAnti_of_badMinority (hG : BadMinority C) {j : W.Being} (hj : W.actor j) :
    StrictAnti fun m => 1 - Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) m :=
  benchErr_strictAnti_jury (Majority.competence_gt_half hG hj) (Majority.competence_lt_one hj)

/-- **A panel reviews better than one judge under G3.** If bad actors are a minority, a judge is bad with chance
`p = pBad/mass` (an actor `j`'s), good judges never err and a bad body sides with the party in the wrong, then an
appeal to a panel of `2m + 1` (`m ≥ 1`) deciding by majority has positive value (`appeal_value_panel`: `p − P`, `P`
the chance the panel's majority is bad). -/
theorem panel_review_helps_of_badMinority (hG : BadMinority C) {j : W.Being} (hj : W.actor j) {m : ℕ}
    (hm : 1 ≤ m) :
    0 < (1 - (1 - C.pBad j / ∑ s ∈ C.states, C.prob s)) *
        (1 - (1 - Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) m)) -
      (1 - (1 - (1 - C.pBad j / ∑ s ∈ C.states, C.prob s))) *
        (1 - Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) m) :=
  panel_review_helps_jury (Majority.competence_gt_half hG hj) (Majority.competence_lt_one hj) hm

/-! ## 7. Premise I at work in the courtroom

**A self-interested actor does not take a course that pays it less than another** (premise I): the core's
`Contract.act_ne_of_lt` (this module's `not_act_of_payoff`, the same theorem, moved into the core). A selfish judge for
whom some ruling pays more than the ruling on the merits does not rule on the merits: pay or tenure that depends on a
party (or on the government as a party), or any stake of the judge's own in the case, makes ruling for that side pay.
Likewise a selfish party for whom withholding evidence pays more than presenting it does not present it: under I each
side presents only the evidence that favours it. -/

/-- **An insulated judge rules on the merits** (premise I). If no other ruling pays the judge as much as the ruling
on the merits (fixed tenure and pay, no stake in the case, some cost to a wrong ruling), a selfish judge rules on the
merits. Insulation removes the pay channel; it does not remove malice (G), which is for random assignment, review and
panels. -/
theorem merits_of_insulated {l : C.Law} {s : C.State} {j : W.Being} (hj : W.actor j) (hs : C.selfish s j)
    {merits : C.Action} (h : ∀ a, a ≠ merits → C.payoffIf l s j a < C.payoffIf l s j merits) :
    C.act l s j = merits := by
  by_contra hne
  have h1 := h _ hne
  have h2 := C.self_interest l s j hj hs merits
  linarith

/-! ## 8. (b) Judicial independence -/

/-- **What dependence costs.** A dependent judge decides wrongly at the base rate `e₀`, and also in the share `β` of
the remaining cases in which the party it depends on is in the wrong and the judge follows its interest (premise I;
`β` is the chance the party is in the wrong times the chance the judge is selfish, above one half by I2, when the two
are independent). Insulation brings the rate back to `e₀`: the fall is `β (1 - e₀)`. -/
theorem dependence_rate (e₀ β : ℝ) : (e₀ + β * (1 - e₀)) - e₀ = β * (1 - e₀) := by ring

/-- **Insulation, for every chooser.** A progressively funded reform that insulates judges (fixed tenure and pay,
no dependence on any party), taking the rate of wrong decisions from `e₀ + β (1 - e₀)` to `e₀`, is superior when
its cost is below `β (1 - e₀)` times the stake; every chooser weakly prefers it exactly when its cost is at most that.
-/
theorem insulation_prefers_iff {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧ mass C R.wrong' b = e₀ * case b) :
    C.Prefers l' l ↔ R.burden ≤ β * (1 - e₀) * R.stake case := by
  rw [R.prefers_iff_rates hp h (by nlinarith) hc, dependence_rate]

/-- **Insulation is superior** when its cost is below what it saves, for every chooser (the utilitarian strictly). -/
theorem insulation_superior {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧ mass C R.wrong' b = e₀ * case b)
    (hlt : R.burden < β * (1 - e₀) * R.stake case) : C.Superior l' l :=
  R.superior_rates hp h (by nlinarith) hc (by rw [dependence_rate]; exact hlt)

/-- **Who decides a case, under G.** There are `N ≥ 1` judges, one of whom has a stake in the case (or a target in it);
like every actor it is bad with chance `p` (G), and nobody can tell ex ante. A bad judge with a stake decides wrongly;
any other judge errs at the base rate `e₀`. If judges pick their cases, the bad judge takes this one: the rate is
`p + (1 - p) e₀`. Under random assignment it gets the case with chance `1/N`: `p/N + (1 - p/N) e₀`. With recusal of a
judge with a stake as well: `e₀`. Random assignment saves `p (1 - 1/N) (1 - e₀)`, recusal a further
`(p/N)(1 - e₀)`. -/
theorem assignment_rates (p e₀ : ℝ) {N : ℝ} (hN : N ≠ 0) :
    (p + (1 - p) * e₀) - (p / N + (1 - p / N) * e₀) = p * (1 - 1 / N) * (1 - e₀) ∧
      (p / N + (1 - p / N) * e₀) - e₀ = p / N * (1 - e₀) := by
  constructor <;> field_simp <;> ring

/-- **Random assignment neutralizes a bad judge's choice of cases**: for `N > 1` judges, a positive chance `p` of a bad
judge and `e₀ < 1`, it strictly lowers the rate of wrong decisions; recusal lowers it further. -/
theorem assignment_lowers {p e₀ N : ℝ} (hp : 0 < p) (he₀ : e₀ < 1) (hN : 1 < N) :
    p / N + (1 - p / N) * e₀ < p + (1 - p) * e₀ ∧ e₀ < p / N + (1 - p / N) * e₀ := by
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨h1, h2⟩ := assignment_rates p e₀ hN0.ne'
  have k1 : 0 < 1 - 1 / N := by rw [sub_pos, div_lt_one hN0]; exact hN
  have k2 : 0 < p / N := div_pos hp hN0
  constructor
  · have := mul_pos (mul_pos hp k1) (sub_pos.2 he₀)
    linarith
  · have := mul_pos k2 (sub_pos.2 he₀)
    linarith

/-- **Random assignment, for every chooser.** A progressively funded reform from judges picking their cases to
random assignment is superior when its cost is below `p (1 - 1/N) (1 - e₀)` times the stake. -/
theorem random_assignment_superior {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p e₀ N : ℝ} (hp0 : 0 ≤ p) (he₀ : e₀ ≤ 1) (hN : 1 ≤ N)
    (h : ∀ b ∈ R.parties, mass C R.wrong b = (p + (1 - p) * e₀) * case b ∧
      mass C R.wrong' b = (p / N + (1 - p / N) * e₀) * case b)
    (hlt : R.burden < p * (1 - 1 / N) * (1 - e₀) * R.stake case) : C.Superior l' l := by
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨h1, -⟩ := assignment_rates p e₀ hN0.ne'
  have k1 : 0 ≤ 1 - 1 / N := by rw [sub_nonneg, div_le_one hN0]; exact hN
  refine R.superior_rates hp h ?_ hc (by rw [h1]; exact hlt)
  have := mul_nonneg (mul_nonneg hp0 k1) (sub_nonneg.2 he₀)
  linarith

/-- **Recusal, for every chooser.** A progressively funded reform adding recusal of judges with a stake to random
assignment is superior when its cost is below `(p/N)(1 - e₀)` times the stake. -/
theorem recusal_superior {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p e₀ N : ℝ} (hp0 : 0 ≤ p) (he₀ : e₀ ≤ 1) (hN : 0 < N)
    (h : ∀ b ∈ R.parties, mass C R.wrong b = (p / N + (1 - p / N) * e₀) * case b ∧
      mass C R.wrong' b = e₀ * case b)
    (hlt : R.burden < p / N * (1 - e₀) * R.stake case) : C.Superior l' l := by
  obtain ⟨-, h2⟩ := assignment_rates p e₀ hN.ne'
  refine R.superior_rates hp h ?_ hc (by rw [h2]; exact hlt)
  have := mul_nonneg (div_nonneg hp0 hN.le) (sub_nonneg.2 he₀)
  linarith

/-! ## 9. (c) Adversarial versus inquisitorial procedure -/

/-- **Under I, whoever has more at stake investigates at least as successfully.** If each chooses its effort `x` to
maximize its stake in finding the evidence times the chance `a x` of finding it, less the effort's cost (premise I),
and the party's stake `S` exceeds the judge's `κ` (an insulated judge has no stake beyond its integrity), the party's
chance of finding the evidence is at least the judge's. (Revealed preference: no form of `a` or of the cost is
assumed.) -/
theorem stake_investigates_more {X : Type*} (a cost : X → ℝ) {S κ : ℝ} {xP xJ : X}
    (hP : ∀ x, S * a x - cost x ≤ S * a xP - cost xP) (hJ : ∀ x, κ * a x - cost x ≤ κ * a xJ - cost xJ)
    (hκ : κ < S) : a xJ ≤ a xP := by
  have h1 := hP xJ
  have h2 := hJ xP
  by_contra h
  push Not at h
  have : 0 < (S - κ) * (a xJ - a xP) := mul_pos (sub_pos.2 hκ) (sub_pos.2 h)
  nlinarith

/-- **The two procedures' error rates.** Each side is in the right with chance 1/2 (G); decisive evidence exists; a
case decided without it goes wrong with chance 1/2. Adversarial: under I only the side in the right presents the
evidence (the other withholds it, `Contract.act_ne_of_lt`); that side can afford to investigate with chance `f` and then
finds it with chance `α`: the rate is `(1 - f α)/2`. Inquisitorial: the judge investigates and presents what it
finds, with chance `β`: the rate is `(1 - β)/2`. Adversarial is better exactly when `β < f α`. -/
theorem procedure_rates (f α β : ℝ) :
    (1 - β) / 2 - (1 - f * α) / 2 = (f * α - β) / 2 ∧ ((1 - f * α) / 2 < (1 - β) / 2 ↔ β < f * α) := by
  constructor
  · ring
  · constructor <;> intro h <;> linarith

/-- **Both sides informed: adversarial.** When both sides can afford to investigate (`f = 1`) and, under I, a party
finds at least what the judge would (`β ≤ α`, `stake_investigates_more`), a progressively funded move from
inquisitorial to adversarial procedure is weakly preferred by every chooser whenever its cost is at most
`(α - β)/2` times the stake. -/
theorem adversarial_prefers {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {α β : ℝ} (hαβ : β ≤ α)
    (h : ∀ b ∈ R.parties, mass C R.wrong b = (1 - β) / 2 * case b ∧ mass C R.wrong' b = (1 - 1 * α) / 2 * case b)
    (hle : R.burden ≤ (α - β) / 2 * R.stake case) : C.Prefers l' l := by
  rw [R.prefers_iff_rates hp h (by linarith) hc, (procedure_rates 1 α β).1, one_mul]
  exact hle

/-- **One side cannot afford to investigate: inquisitorial.** When the side in the right can afford to investigate
only with chance `f` and `f α < β`, a progressively funded move from adversarial to inquisitorial procedure is superior
for every chooser whenever its cost is below `(β - f α)/2` times the stake. -/
theorem inquisitorial_superior {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {f α β : ℝ} (hlt : f * α < β)
    (h : ∀ b ∈ R.parties, mass C R.wrong b = (1 - f * α) / 2 * case b ∧ mass C R.wrong' b = (1 - β) / 2 * case b)
    (hc' : R.burden < (β - f * α) / 2 * R.stake case) : C.Superior l' l :=
  R.superior_rates hp h (by linarith) hc (by
    rw [show (1 - f * α) / 2 - (1 - β) / 2 = (β - f * α) / 2 by ring]; exact hc')

/-- **Legal aid restores the adversarial advantage.** With counsel for whoever cannot afford it, every side in the
right can investigate (`f = 1`); then adversarial procedure is at least as good as inquisitorial whenever a party
finds at least what the judge would (`β ≤ α`), and better than adversarial procedure without aid by `(1 - f) α / 2`. -/
theorem aid_restores {f α β : ℝ} (hαβ : β ≤ α) :
    (1 - 1 * α) / 2 ≤ (1 - β) / 2 ∧ (1 - f * α) / 2 - (1 - 1 * α) / 2 = (1 - f) * α / 2 := by
  constructor
  · linarith
  · ring

/-! ## 10. (d) Access to justice and legal aid -/

/-- **A right to counsel, for every chooser.** Behind the veil one may be a party who cannot afford a lawyer. A
reform giving such parties counsel, which takes their rate of wrong decisions from `eu` to `ec ≤ eu`, funded from
general revenue by payers who stay at or above every party (progressive funding), is weakly preferred by every chooser
exactly when its cost is at most `(eu - ec)` times the stake. -/
theorem counsel_prefers_iff {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {eu ec : ℝ} (hle : ec ≤ eu)
    (h : ∀ b ∈ R.parties, mass C R.wrong b = eu * case b ∧ mass C R.wrong' b = ec * case b) :
    C.Prefers l' l ↔ R.burden ≤ (eu - ec) * R.stake case :=
  R.prefers_iff_rates hp h hle hc

/-- **A right to counsel worth its cost is superior** (every chooser weakly, the utilitarian strictly). -/
theorem counsel_superior {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {eu ec : ℝ} (hle : ec ≤ eu)
    (h : ∀ b ∈ R.parties, mass C R.wrong b = eu * case b ∧ mass C R.wrong' b = ec * case b)
    (hlt : R.burden < (eu - ec) * R.stake case) : C.Superior l' l :=
  R.superior_rates hp h hle hc hlt

/-- **Counsel funded by general revenue beats counsel the litigant pays for**, for every chooser. Moving the cost of
the same counsel from the litigants to payers who stay at or above every litigant (`Transfer`, progressive), with a
levy no larger than the relief (in particular when they are equal, the utilitarian indifferent), is superior: the
chooser `min (·) t` strictly prefers it. -/
theorem public_counsel_superior {l l' : C.Law} (R : Transfer C l l') (hp : R.Progressive) (h : R.levy ≤ R.relief)
    (hr : 0 < R.relief) : C.Superior l' l :=
  R.superior hp h hr

/-- **Counsel at the litigant's own expense is not superior to none**, however much it lowers errors, if in some state
a litigant whose case is still decided wrongly also pays for it, and no being falls below `w - L` without it: the
chooser `min (·) (w - L)` objects (the failed protection's cost falls on those it failed to protect). -/
theorem self_funded_not_superior {l l' : C.Law} {b₀ : W.Being} {s₀ : C.State} {w L fee : ℝ}
    (hfl : ∀ s b, w - L ≤ C.welfare l s b) (hwrong : C.welfare l' s₀ b₀ = w - L - fee) (hfee : 0 < fee) :
    ¬ C.Superior l' l :=
  Contract.not_superior_of_floor hfl ⟨s₀, b₀, by rw [hwrong]; linarith⟩

/-! ## 11. Models: every axiom of `Lex.Axioms` holds in each; they show the premises consistent and needed -/

section Models

/-- A world of two individuals of the present generation, both actors and parties to the contract (restated from
`Lex.Worlds.humans 2`). In the court models individual `0` is a litigant and individual `1` a taxpayer. -/
abbrev two : World where
  Being := Fin 2
  Entity := Empty
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := ∅
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 2
  lineage b := b
  lives _ := show Substrate.body = Substrate.body from rfl
  entity_backed e := e.elim
  animal_sentient _ _ := trivial
  animal_not_party _ h := by cases h
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind _ _ _ := rfl
  finite_lineage _ := Set.toFinite _
  lineage_single _ _ h _ := h

/-- Every horizon reaches both individuals. -/
theorem upto_two (k : ℕ) : two.upto k = univ :=
  eq_univ_of_forall fun _ => two.mem_upto.2 (Nat.zero_le k)

theorem fin2_ne_succ (k : Fin 2) : ¬ k = k + 1 := by fin_cases k <;> decide

theorem fin2_succ_ne (k : Fin 2) : ¬ k + 1 = k := by fin_cases k <;> decide

open Classical in
/-- **The court models.** Two individuals; a state `(k, z)` says which of them is the bad actor (`k`: each is bad in
half the states, so G holds with `p = 1/2`) and the luck of the case (`z`, with chance `luck z`). The laws are any
type `L`, the feasible ones any set; welfare is minus a suffering `σ ≥ 0`. Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev court (n : ℕ) (luck : Fin (n + 1) → ℝ) (hluck : ∀ z, 0 < luck z) (L : Type) (feas : Set L)
    (σ : L → Fin 2 × Fin (n + 1) → Fin 2 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) : Contract two where
  Law := L
  feasible := feas
  State := Fin 2 × Fin (n + 1)
  states := univ
  mem_states := mem_univ
  prob s := luck s.2 / 2
  prob_pos s := div_pos (hluck s.2) two_pos
  bad s b := s.1 = b
  bad_actor _ _ _ := trivial
  some_bad s := ⟨s.1, rfl⟩
  some_good s := ⟨s.1 + 1, trivial, fin2_ne_succ s.1⟩
  bad_possible b _ := ⟨⟨(b, 0), rfl⟩, (b + 1, 0), fin2_succ_ne b⟩
  bad_chance_eq b b' _ _ := by
    simp only [Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases b <;> fin_cases b' <;> simp
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_one]
    exact Finset.card_eq_one.2 ⟨L, by ext; simp⟩
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower _ _ h _ := by cases h
  welfare l s b := -σ l s b
  suffering := σ
  share _ _ _ := 0
  good _ x e := x + e
  env _ _ _ _ := 0
  use _ _ _ _ := 0
  regen _ x := x
  suffering_nonneg := hσ
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := by simp
  good_mono_share _ _ _ _ h := by simpa using h
  good_mono_env _ _ _ _ h := by simpa using h
  use_nonneg _ _ _ _ := le_rfl
  env_nonneg _ _ _ _ := le_rfl
  env_step _ _ _ _ := by simp
  regen_mono _ _ _ h := h
  share_nonneg _ _ _ := le_rfl
  budget _ _ _ _ _ _ := by simp
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b x := if x = () then -σ l s b else -σ l s b - 1
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := by simp
  selfish _ _ := True
  self_interest _ _ _ _ _ x := by cases x; exact le_rfl
  mostly_selfish _ _ := by
    have h : 0 < ∑ s ∈ (univ : Finset (Fin 2 × Fin (n + 1))), luck s.2 / 2 :=
      sum_pos (fun s _ => div_pos (hluck s.2) two_pos) univ_nonempty
    simp only [filter_true]
    linarith
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ hl _ := hl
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

/-- **The court world cannot carry G3.** Its two individuals are its only actors, and one of them is bad in every state,
so they are not bad with chance below one half each (`BadMinority.not_two`). The module's models instantiate the
originals, which do not use G3; the G3 forms (`bench_size_of_badMinority` and the rest) need three actors or more. -/
theorem court_not_badMinority (n : ℕ) (luck : Fin (n + 1) → ℝ) (hluck : ∀ z, 0 < luck z) (L : Type) (feas : Set L)
    (σ : L → Fin 2 × Fin (n + 1) → Fin 2 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) :
    ¬ BadMinority (court n luck hluck L feas σ hσ) :=
  fun h => h.not_two (a := 0) (b := 1) trivial trivial fun x _ => by fin_cases x <;> simp

/-- The luck of a case in the appeal models: chances 1/8, 1/8, 1/4, 1/2. -/
noncomputable def luck4 : Fin 4 → ℝ := ![1 / 8, 1 / 8, 1 / 4, 1 / 2]

theorem luck4_pos (z : Fin 4) : 0 < luck4 z := by fin_cases z <;> norm_num [luck4]

/-- In the appeal models, the case of luck `z` is decided wrongly with `m` layers of review when `z + m < 3`: with
`m = 0, 1, 2` that has chance `1/2, 1/4, 1/8`, the appeal recursion with `e = r = 1/2`, `e' = 0`. -/
theorem mass_court4 {L : Type} {feas : Set L} {σ : L → Fin 2 × Fin 4 → Fin 2 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b}
    {m : ℕ} (hm : m ≤ 2) (b : Fin 2) :
    mass (court 3 luck4 luck4_pos L feas σ hσ) (fun s _ => (s.2 : ℕ) + m < 3) b = errAfter (1 / 2) (1 / 2) 0 m := by
  interval_cases m <;>
    simp [mass, Fintype.sum_prod_type, Fin.sum_univ_four, luck4, errAfter] <;> norm_num

/-- Every state's chances add up to one, in the appeal models. -/
theorem total_court4 {L : Type} {feas : Set L} {σ : L → Fin 2 × Fin 4 → Fin 2 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b}
    (τ : ℝ) : ∑ s ∈ (court 3 luck4 luck4_pos L feas σ hσ).states,
      (court 3 luck4 luck4_pos L feas σ hσ).prob s * τ = τ := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_four, luck4]
  ring

/-! ### The two-law models: a reform halving the rate of wrong decisions -/

/-- **Three laws** (`Fin 3`): `0`, no reform (the litigant's case goes wrong with chance 1/2); `1`, the reform funded
from general revenue (the rate falls to 1/4, the taxpayer pays `τ`); `2`, the same reform paid by the litigant. The
reform may be read as a right of appeal (`e = r = 1/2`, `e' = 0`), insulation of judges (`e₀ = 1/4`, `β = 1/3`),
random assignment (`p = 1/2`, `e₀ = 0`, two judges), adversarial procedure (`α = 1/2` against `β = 0`) or counsel
(`eu = 1/2`, `ec = 1/4`). The litigant is at `-1`, `-2` when its case goes wrong. -/
noncomputable def σD (τ : ℝ) (l : Fin 3) (s : Fin 2 × Fin 4) (b : Fin 2) : ℝ :=
  if b = 0 then 1 + (if l = 2 then τ else 0) + (if (s.2 : ℕ) + (if l = 0 then 0 else 1) < 3 then 1 else 0)
  else (if l = 1 then τ else 0)

theorem σD_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (l : Fin 3) (s : Fin 2 × Fin 4) (b : Fin 2) : 0 ≤ σD τ l s b := by
  unfold σD
  split_ifs <;> linarith

/-- The two-law court model with feasible laws `feas`. -/
noncomputable abbrev CD (τ : ℝ) (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : Contract two :=
  court 3 luck4 luck4_pos (Fin 3) feas (σD τ) (σD_nonneg hτ)

theorem disj01 : Disjoint ({0} : Finset (Fin 2)) {1} := Finset.disjoint_singleton.2 (by decide)

theorem not_mem01 {b : Fin 2} (h0 : b ∉ ({0} : Finset (Fin 2))) (h1 : b ∉ ({1} : Finset (Fin 2))) : False := by
  fin_cases b <;> simp_all

/-- **The reform, publicly funded** (from law `0` to law `1`). -/
noncomputable def RD (τ : ℝ) (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : Reform (CD τ hτ feas) 0 1 where
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  wrong s _ := (s.2 : ℕ) + 0 < 3
  wrong' s _ := (s.2 : ℕ) + 1 < 3
  party_l s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σD τ 0 s 0 = _
    simp only [σD]
    split_ifs <;> norm_num at *
  party_l' s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σD τ 1 s 0 = _
    simp only [σD]
    split_ifs <;> norm_num at *
  cost _ _ := τ
  cost_nonneg _ _ := hτ
  payer_l' s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σD τ 1 s 1 = -σD τ 0 s 1 - τ
    simp [σD]
  other _ _ hb hj := (not_mem01 hb hj).elim

theorem RD_progressive {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (feas : Set (Fin 3)) : (RD τ hτ feas).Progressive := by
  intro s j hj
  rw [Finset.mem_singleton.1 hj]
  show (-1 : ℝ) ≤ -σD τ 1 s 1
  simp [σD]
  exact hτ1

theorem RD_rates {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) :
    ∀ b ∈ (RD τ hτ feas).parties, mass (CD τ hτ feas) (RD τ hτ feas).wrong b = 1 / 2 * 1 ∧
      mass (CD τ hτ feas) (RD τ hτ feas).wrong' b = 1 / 4 * 1 := by
  intro b _
  refine ⟨?_, ?_⟩
  · rw [show (RD τ hτ feas).wrong = fun s _ => (s.2 : ℕ) + 0 < 3 from rfl, mass_court4 (by norm_num)]
    norm_num [errAfter]
  · rw [show (RD τ hτ feas).wrong' = fun s _ => (s.2 : ℕ) + 1 < 3 from rfl, mass_court4 (by norm_num)]
    norm_num [errAfter]

theorem RD_stake {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : (RD τ hτ feas).stake (fun _ => 1) = 1 := by
  simp [Reform.stake, RD]

theorem RD_burden {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : (RD τ hτ feas).burden = τ := by
  unfold Reform.burden
  rw [show (RD τ hτ feas).payers = {1} from rfl, Finset.sum_singleton]
  show 1 * _ = τ
  rw [one_mul]
  exact total_court4 τ

theorem RD_gain {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : (RD τ hτ feas).gain = 1 / 4 := by
  rw [Reform.gain_rates _ (RD_rates hτ feas), RD_stake]
  norm_num

/-- **The same reform, its cost moved from the litigant to the taxpayer** (from law `2` to law `1`). -/
noncomputable def TD (τ : ℝ) (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : Transfer (CD τ hτ feas) 2 1 where
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  fee _ _ := τ
  tax _ _ := τ
  fee_nonneg _ _ := hτ
  tax_nonneg _ _ := hτ
  party_l' s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σD τ 1 s 0 = -σD τ 2 s 0 + τ
    simp only [σD]
    split_ifs <;> norm_num at *
    ring
  party_le s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σD τ 1 s 0 ≤ -1
    simp only [σD]
    split_ifs <;> norm_num at *
  payer_l' s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σD τ 1 s 1 = -σD τ 2 s 1 - τ
    simp [σD]
  other _ _ hb hj := (not_mem01 hb hj).elim

theorem TD_progressive {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (feas : Set (Fin 3)) :
    (TD τ hτ feas).Progressive := by
  intro s j hj
  rw [Finset.mem_singleton.1 hj]
  show (-1 : ℝ) ≤ -σD τ 1 s 1
  simp [σD]
  exact hτ1

theorem TD_relief {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : (TD τ hτ feas).relief = τ := by
  unfold Transfer.relief
  rw [show (TD τ hτ feas).parties = {0} from rfl, Finset.sum_singleton]
  show 1 * _ = τ
  rw [one_mul]
  exact total_court4 τ

theorem TD_levy {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : (TD τ hτ feas).levy = τ := by
  unfold Transfer.levy
  rw [show (TD τ hτ feas).payers = {1} from rfl, Finset.sum_singleton]
  show 1 * _ = τ
  rw [one_mul]
  exact total_court4 τ

/-- **Consistency (every part's two-law premises).** With a cost `0 < τ < 1/4` and all three laws feasible, the veil
chooses the publicly funded reform: law `1` is justified, and neither no reform (`0`) nor the reform paid by the
litigant (`2`) is. Every axiom holds, and every premise of the two-law theorems: progressive funding, lower errors,
worth the cost. -/
theorem model_public_reform {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < 1 / 4) :
    (CD τ hτ0.le Set.univ).Justified 1 ∧ ¬ (CD τ hτ0.le Set.univ).Justified 0 ∧
      ¬ (CD τ hτ0.le Set.univ).Justified 2 := by
  have hp := RD_progressive hτ0.le (by linarith) Set.univ
  have hl : (RD τ hτ0.le Set.univ).Lowers :=
    Reform.lowers_of_rates _ (RD_rates hτ0.le Set.univ) (by norm_num) (fun _ _ => zero_le_one)
  have hsup10 : (CD τ hτ0.le Set.univ).Superior 1 0 :=
    (RD τ hτ0.le Set.univ).superior hp hl (by rw [RD_burden, RD_gain]; exact hτ)
  have hsup12 : (CD τ hτ0.le Set.univ).Superior 1 2 :=
    (TD τ hτ0.le Set.univ).superior (TD_progressive hτ0.le (by linarith) Set.univ)
      (by rw [TD_levy, TD_relief]) (by rw [TD_relief]; exact hτ0)
  refine ⟨⟨trivial, fun k _ hk => ?_⟩, fun hj => hj.2 1 trivial hsup10, fun hj => hj.2 1 trivial hsup12⟩
  fin_cases k
  · exact (RD τ hτ0.le Set.univ).not_superior_back hp (by rw [RD_gain]; norm_num) hk
  · exact Contract.superior_irrefl _ hk
  · exact Contract.superior_asymm hsup12 hk

/-- **Progressive funding is needed.** If the only reform on offer is paid by the litigant (feasible laws `0` and
`2`), then although it lowers the rate of wrong decisions from 1/2 to 1/4 and the utilitarian strictly prefers it
(`0 < τ < 1/4`), the law without it is justified: the chooser `min (·) (-2)` objects, since a litigant whose case
still goes wrong now also pays. Every axiom holds. -/
theorem progressive_needed {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < 1 / 4) :
    (CD τ hτ0.le {0, 2}).Justified 0 ∧
      ∀ T, (CD τ hτ0.le {0, 2}).value T id 0 < (CD τ hτ0.le {0, 2}).value T id 2 := by
  constructor
  · refine ⟨Or.inl rfl, fun k hk => ?_⟩
    rcases hk with rfl | hk
    · exact Contract.superior_irrefl _
    · rw [Set.mem_singleton_iff.1 hk]
      refine self_funded_not_superior (w := -1) (L := 1) (fee := τ) (b₀ := 0) (s₀ := (0, 0)) ?_ ?_ hτ0
      · intro s b
        show (-1 : ℝ) - 1 ≤ -σD τ 0 s b
        simp only [σD]
        split_ifs <;> norm_num at *
      · show -σD τ 2 (0, 0) 0 = -1 - 1 - τ
        simp [σD]
        ring
  · intro T
    have h1 := (RD τ hτ0.le {0, 2}).value_id_sub (T := T) (by simp [upto_two]) (by simp [upto_two])
    have h2 := (TD τ hτ0.le {0, 2}).value_id_sub (T := T) (by simp [upto_two]) (by simp [upto_two])
    rw [RD_gain, RD_burden] at h1
    rw [TD_relief, TD_levy] at h2
    linarith

/-- **Worth the cost is needed.** If the publicly funded reform costs more than it prevents (`1/4 < τ ≤ 1`), with
feasible laws `0` and `1`, the law without it is justified, though progressive funding holds and errors fall. -/
theorem worth_needed {τ : ℝ} (hτ0 : 1 / 4 < τ) (hτ1 : τ ≤ 1) :
    (CD τ (by linarith) {0, 1}).Justified 0 ∧ (RD τ (by linarith) {0, 1}).Progressive :=
  ⟨(RD τ (by linarith) {0, 1}).justified_old rfl (by rw [RD_gain, RD_burden]; exact hτ0),
    RD_progressive (by linarith) hτ1 _⟩

/-- **Each part's two-law hypotheses are consistent.** In the model with `τ = 1/8` (all three laws feasible), the
publicly funded reform meets the hypotheses of, and so receives the verdict of, in order: `appeal_prefers_iff`
(`e = r = 1/2`, `e' = 0`), `insulation_superior` (`e₀ = 1/4`, `β = 1/3`), `random_assignment_superior` (`p = 1/2`,
`e₀ = 0`, `N = 2`), `adversarial_prefers` (`α = 1/2`, `β = 0`) and `counsel_superior` (`eu = 1/2`, `ec = 1/4`). -/
theorem parts_consistent :
    (CD (1 / 8) (by norm_num) Set.univ).Prefers 1 0 ∧ (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧
      (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧ (CD (1 / 8) (by norm_num) Set.univ).Prefers 1 0 ∧
      (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hc : ∀ b ∈ (RD (1 / 8) (by norm_num) Set.univ).parties, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) b :=
    fun _ _ => zero_le_one
  have hr := RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have hb : (RD (1 / 8) (by norm_num) Set.univ).burden = 1 / 8 := RD_burden _ _
  have hs : (RD (1 / 8) (by norm_num) Set.univ).stake (fun _ => 1) = 1 := RD_stake _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (appeal_prefers_iff (e := 1 / 2) (r := 1 / 2) (e' := 0) _ hp hc (fun b hb' => ?_) (by norm_num)).2 ?_
    · rw [(hr b hb').1, (hr b hb').2]; norm_num [errAfter]
    · rw [hb, hs]; norm_num
  · refine insulation_superior (e₀ := 1 / 4) (β := 1 / 3) _ hp hc (by norm_num) (by norm_num)
      (fun b hb' => ?_) ?_
    · rw [(hr b hb').1, (hr b hb').2]; norm_num
    · rw [hb, hs]; norm_num
  · refine random_assignment_superior (p := 1 / 2) (e₀ := 0) (N := 2) _ hp hc (by norm_num) (by norm_num)
      (by norm_num) (fun b hb' => ?_) ?_
    · rw [(hr b hb').1, (hr b hb').2]; norm_num
    · rw [hb, hs]; norm_num
  · refine adversarial_prefers (α := 1 / 2) (β := 0) _ hp hc (by norm_num) (fun b hb' => ?_) ?_
    · rw [(hr b hb').1, (hr b hb').2]; norm_num
    · rw [hb, hs]; norm_num
  · refine counsel_superior (eu := 1 / 2) (ec := 1 / 4) _ hp hc (by norm_num) (fun b hb' => hr b hb') ?_
    rw [hb, hs]; norm_num

/-! ### The ladder models -/

/-- **Layers of review.** With `m` layers the litigant's case (luck `z`) goes wrong when `z + m < 3`; the taxpayer pays
`τ` per layer. -/
noncomputable def σA (τ : ℝ) (m : ℕ) (s : Fin 2 × Fin 4) (b : Fin 2) : ℝ :=
  if b = 0 then 1 + (if (s.2 : ℕ) + m < 3 then 1 else 0) else m * τ

theorem σA_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) (s : Fin 2 × Fin 4) (b : Fin 2) : 0 ≤ σA τ m s b := by
  unfold σA
  split_ifs <;> positivity

/-- The appeal ladder model: zero, one or two layers of review are feasible. -/
noncomputable abbrev CA (τ : ℝ) (hτ : 0 ≤ τ) : Contract two :=
  court 3 luck4 luck4_pos ℕ {m | m ≤ 2} (σA τ) (σA_nonneg hτ)

/-- The ladder of the appeal model: its rate of wrong decisions is the appeal recursion with `e = r = 1/2`, `e' = 0`. -/
noncomputable def LA (τ : ℝ) (hτ : 0 ≤ τ) : Ladder (CA τ hτ) where
  lay m := m
  K := 2
  feasible_lay _ hm := hm
  only_lay l hl := ⟨l, hl, rfl⟩
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  case _ := 1
  case_nonneg _ _ := zero_le_one
  E := errAfter (1 / 2) (1 / 2) 0
  wrong m s _ := (s.2 : ℕ) + m < 3
  wrong_mass m hm b _ := (mass_court4 hm b).trans (mul_one _).symm
  party m _ s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σA τ m s 0 = _
    simp only [σA]
    split_ifs <;> norm_num at *
  tax _ _ := τ
  tax_nonneg _ _ := hτ
  payer m _ s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σA τ m s 1 = -σA τ 0 s 1 - m * τ
    simp [σA]
  other _ _ _ _ hb hj := (not_mem01 hb hj).elim

theorem LA_progressive {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2) : (LA τ hτ).Progressive := by
  intro s j hj
  rw [Finset.mem_singleton.1 hj]
  show (-1 : ℝ) ≤ -σA τ 2 s 1
  simp only [σA]
  norm_num
  linarith

theorem LA_stake {τ : ℝ} (hτ : 0 ≤ τ) : (LA τ hτ).stake = 1 := by
  simp [Ladder.stake, LA]

theorem LA_perRung {τ : ℝ} (hτ : 0 ≤ τ) : (LA τ hτ).perRung = τ := by
  unfold Ladder.perRung
  rw [show (LA τ hτ).payers = {1} from rfl, Finset.sum_singleton]
  show 1 * _ = τ
  rw [one_mul]
  exact total_court4 τ

/-- **Consistency of the ladder premises, and the veil's number of layers in a model.** With layers costing `3/16`
of what a wrong decision costs (first layer worth `1/4`, second `1/8`), every axiom holds, and so do progressive
funding, strictly falling errors and diminishing falls. The veil (every chooser) justifies exactly one or two layers:
no appeal is beaten by one appeal; two layers are not beaten (the utilitarian rejects the second, the chooser
`min (·) (-1)` its removal). -/
theorem model_appeal_layers (n : ℕ) (hn : n ≤ 2) : (CA (3 / 16) (by norm_num)).Justified n ↔ 1 ≤ n := by
  have hD : (0 : ℝ) < 1 / 2 * (1 / 2) - (1 - 1 / 2) * 0 := by norm_num
  have hρ0 : (0 : ℝ) < 1 - 1 / 2 - 0 := by norm_num
  have h := Ladder.justified_iff (Lad := LA (3 / 16) (by norm_num)) (k := 1)
    (LA_progressive (by norm_num) (by norm_num)) (errAfter_strictAnti hD hρ0)
    (drop_errAfter_antitone hD.le hρ0.le (by norm_num)) (by rw [LA_stake]; norm_num)
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [LA_perRung, LA_stake, show (LA (3 / 16) (by norm_num)).E = errAfter (1 / 2) (1 / 2) 0 from rfl,
        drop_errAfter_zero]
      norm_num)
    (by
      rw [LA_perRung, LA_stake, show (LA (3 / 16) (by norm_num)).E = errAfter (1 / 2) (1 / 2) 0 from rfl,
        drop_errAfter]
      norm_num) hn
  exact h

/-- In the appeal ladder model the utilitarian's best number of layers is one (`util_best`). -/
theorem model_appeal_util (n : ℕ) :
    1 * errAfter (1 / 2) (1 / 2) 0 1 + 3 / 16 * ((1 : ℕ) : ℝ) ≤ 1 * errAfter (1 / 2) (1 / 2) 0 n + 3 / 16 * n := by
  have hD : (0 : ℝ) ≤ 1 / 2 * (1 / 2) - (1 - 1 / 2) * 0 := by norm_num
  refine util_best zero_le_one (drop_errAfter_antitone hD (by norm_num) (by norm_num)) (fun j hj => ?_) ?_ n
  · obtain rfl : j = 0 := by omega
    rw [drop_errAfter_zero]
    norm_num
  · rw [drop_errAfter]
    norm_num

/-- The luck of a case in the bench model: chances 5/32, 3/32, 3/4. -/
noncomputable def luck3 : Fin 3 → ℝ := ![5 / 32, 3 / 32, 3 / 4]

theorem luck3_pos (z : Fin 3) : 0 < luck3 z := by fin_cases z <;> norm_num [luck3]

/-- **Bench size.** With a bench of `2m + 1` the litigant's case (luck `z`) goes wrong when `z + m < 2`; the taxpayer
pays `τ` per two judges. -/
noncomputable def σB (τ : ℝ) (m : ℕ) (s : Fin 2 × Fin 3) (b : Fin 2) : ℝ :=
  if b = 0 then 1 + (if (s.2 : ℕ) + m < 2 then 1 else 0) else m * τ

theorem σB_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) (s : Fin 2 × Fin 3) (b : Fin 2) : 0 ≤ σB τ m s b := by
  unfold σB
  split_ifs <;> positivity

/-- The bench model: a single judge or a bench of three is feasible. -/
noncomputable abbrev CB (τ : ℝ) (hτ : 0 ≤ τ) : Contract two :=
  court 2 luck3 luck3_pos ℕ {m | m ≤ 1} (σB τ) (σB_nonneg hτ)

/-- In the bench model the chance of a wrong decision by a bench of `2m + 1` (`m ≤ 1`) is `1 - R m`, with `R` the
jury sequence for judges right with chance `3/4`: `1/4` for one judge, `5/32` for three. -/
theorem mass_bench {τ : ℝ} {hτ : 0 ≤ τ} {m : ℕ} (hm : m ≤ 1) (b : Fin 2) :
    mass (CB τ hτ) (fun s _ => (s.2 : ℕ) + m < 2) b = 1 - juryRec (3 / 4) m := by
  interval_cases m <;>
    simp [mass, Fintype.sum_prod_type, Fin.sum_univ_three, luck3, juryRec] <;> norm_num

/-- The ladder of the bench model. -/
noncomputable def LB (τ : ℝ) (hτ : 0 ≤ τ) : Ladder (CB τ hτ) where
  lay m := m
  K := 1
  feasible_lay _ hm := hm
  only_lay l hl := ⟨l, hl, rfl⟩
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  case _ := 1
  case_nonneg _ _ := zero_le_one
  E m := 1 - juryRec (3 / 4) m
  wrong m s _ := (s.2 : ℕ) + m < 2
  wrong_mass m hm b _ := (mass_bench hm b).trans (mul_one _).symm
  party m _ s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σB τ m s 0 = _
    simp only [σB]
    split_ifs <;> norm_num at *
  tax _ _ := τ
  tax_nonneg _ _ := hτ
  payer m _ s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σB τ m s 1 = -σB τ 0 s 1 - m * τ
    simp [σB]
  other _ _ _ _ hb hj := (not_mem01 hb hj).elim

/-- **Consistency of the bench premises, and the veil's bench size in a model.** Judges each right with chance `3/4`
(independently; G with `p = 1/4` bad judges, honest ones never wrong), two judges costing `1/16` of what a wrong
decision costs: two more judges are worth `3/32`, two more again `27/512`. Every axiom holds, the jury identity
(`juryRec_law`), progressive funding; and the veil (every chooser) justifies the bench of three, not the single
judge. -/
theorem model_bench (n : ℕ) (hn : n ≤ 1) : (CB (1 / 16) (by norm_num)).Justified n ↔ 1 ≤ n := by
  have hR := juryRec_law (3 / 4)
  have hq : (1 : ℝ) / 2 < 3 / 4 := by norm_num
  have hq1 : (3 : ℝ) / 4 < 1 := by norm_num
  have hp : (LB (1 / 16) (by norm_num)).Progressive := by
    intro s j hj
    rw [Finset.mem_singleton.1 hj]
    show (-1 : ℝ) ≤ -σB (1 / 16) 1 s 1
    simp only [σB]
    norm_num
  have hstake : (LB (1 / 16) (by norm_num)).stake = 1 := by simp [Ladder.stake, LB]
  have hrung : (LB (1 / 16) (by norm_num)).perRung = 1 / 16 := by
    unfold Ladder.perRung
    rw [show (LB (1 / 16) (by norm_num)).payers = {1} from rfl, Finset.sum_singleton]
    show 1 * ∑ s : Fin 2 × Fin 3, luck3 s.2 / 2 * (1 / 16) = 1 / 16
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, luck3]
    norm_num
  have hE : (LB (1 / 16) (by norm_num)).E = fun m => 1 - juryRec (3 / 4) m := rfl
  have h := Ladder.justified_iff (Lad := LB (1 / 16) (by norm_num)) (k := 1) hp
    (by rw [hE]; exact benchErr_strictAnti hR hq hq1) (by rw [hE]; exact benchErr_drop_antitone hR hq hq1)
    (by rw [hstake]; norm_num)
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [hrung, hstake, hE, drop_benchErr, hR.2 0]
      norm_num)
    (by
      rw [hrung, hstake, hE, drop_benchErr, hR.2 1]
      norm_num) hn
  exact h

end Models

end Lex.Courts

/-! ## Moved here: compensation of honest error, chances of events, capture (from `Lex.Administration`) -/

namespace Lex.Courts

open Finset
variable {W : World} {C : Contract W}

open Classical in
/-- **Compensation for an honest error of an office** (002.26 (a), 003.02, 003.33). Under the law `l` an office (a
court, an agency, the police) errs honestly against the beings of `injured`: in the states `err s b` the being `b`,
otherwise at `w b`, loses `L b` (a conviction later set aside, a detention not followed by conviction, a permit wrongly
refused, a benefit wrongly withheld). Under `l'` a being whose loss a later decision establishes (`found s b`, only in
states of error: review, appeal, reopening) is paid `k b`, at most its loss, and the payers (general revenue) bear
`tax`. Nothing else changes. -/
structure ErrorComp (C : Contract W) (l l' : C.Law) where
  injured : Finset W.Being
  payers : Finset W.Being
  disjoint : Disjoint injured payers
  /-- A level no injured being's welfare exceeds. -/
  t : ℝ
  w : W.Being → ℝ
  L : W.Being → ℝ
  k : W.Being → ℝ
  w_le : ∀ b ∈ injured, w b ≤ t
  k_nonneg : ∀ b, 0 ≤ k b
  /-- Compensation never exceeds the loss. -/
  k_le : ∀ b ∈ injured, k b ≤ L b
  err : C.State → W.Being → Prop
  found : C.State → W.Being → Prop
  /-- Compensation is paid only on a later finding of an error that happened. -/
  found_err : ∀ s b, found s b → err s b
  injured_l : ∀ s, ∀ b ∈ injured, C.welfare l s b = w b - if err s b then L b else 0
  injured_l' : ∀ s, ∀ b ∈ injured, C.welfare l' s b = C.welfare l s b + if found s b then k b else 0
  tax : C.State → W.Being → ℝ
  tax_nonneg : ∀ s b, 0 ≤ tax s b
  payer_l' : ∀ s, ∀ j ∈ payers, C.welfare l' s j = C.welfare l s j - tax s j
  other : ∀ s b, b ∉ injured → b ∉ payers → C.welfare l' s b = C.welfare l s b

namespace ErrorComp

variable {l l' : C.Law} (E : ErrorComp C l l')

open Classical in
/-- **Compensation is a transfer** in the sense of `Lex.Courts`: the cost of an established error moves from the
being that bore it to the payers. Because compensation never exceeds the loss, no injured being ends above the level
`t` (`party_le`): it is never better off for having been wronged. -/
noncomputable def toTransfer : Transfer C l l' where
  parties := E.injured
  payers := E.payers
  disjoint := E.disjoint
  t := E.t
  fee s b := if E.found s b then E.k b else 0
  tax := E.tax
  fee_nonneg s b := by split_ifs; exacts [E.k_nonneg b, le_rfl]
  tax_nonneg := E.tax_nonneg
  party_l' s b hb := E.injured_l' s b hb
  party_le s b hb := by
    rw [E.injured_l' s b hb, E.injured_l s b hb]
    have hk := E.k_le b hb
    have hk0 := E.k_nonneg b
    have hw := E.w_le b hb
    by_cases hf : E.found s b
    · have he := E.found_err s b hf
      simp only [he, hf, ↓reduceIte]
      linarith
    · simp only [hf, ↓reduceIte]
      split_ifs <;> linarith
  payer_l' := E.payer_l'
  other := E.other

/-- **The relief, behind the veil**: each injured being's compensation times the chance that its error is found,
weighted by the chance of being that being. -/
theorem relief_eq :
    E.toTransfer.relief = ∑ b ∈ E.injured, C.chance b * (E.k b * Courts.mass C E.found b) := by
  classical
  unfold Transfer.relief Courts.mass
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  show C.prob s * (if E.found s b then E.k b else 0) = E.k b * (if E.found s b then C.prob s else 0)
  split_ifs <;> ring

/-- **Compensation for an established honest error is superior to none** (002.26 (a), 003.02, 003.33; every chooser
weakly, the chooser `min (·) t` strictly). Where the payers stay at or above every injured being (progressive
funding: general revenue), the levy is at most the relief (the transfer wastes nothing) and some error is found with
positive chance, the law that compensates is superior to the law that leaves the loss where it fell. It holds even
when the utilitarian is indifferent: the takings argument (`Property.compensation_superior`) with the office as taker.
(`Transfer.superior`.) -/
theorem superior (hp : E.toTransfer.Progressive) (h : E.toTransfer.levy ≤ E.toTransfer.relief)
    (hr : 0 < E.toTransfer.relief) : C.Superior l' l :=
  E.toTransfer.superior hp h hr

/-- **Leaving an established error uncompensated is not justified** (every chooser) where compensation as above is
feasible. -/
theorem uncompensated_not_justified (hp : E.toTransfer.Progressive) (h : E.toTransfer.levy ≤ E.toTransfer.relief)
    (hr : 0 < E.toTransfer.relief) (hl' : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hl' (E.superior hp h hr)

/-- **Every chooser follows the utilitarian on compensation** (exact): with progressive funding every chooser weakly
prefers the compensating law exactly when the levy is at most the relief. -/
theorem prefers_iff (hp : E.toTransfer.Progressive) :
    C.Prefers l' l ↔ E.toTransfer.levy ≤ E.toTransfer.relief :=
  E.toTransfer.prefers_iff hp

end ErrorComp

open Classical in
/-- **A narrower event has no greater chance.** If `E'` holds only where `E` does, the weight of `E'` for each being is
at most the weight of `E`. -/
theorem mass_le_of_imp {E E' : C.State → W.Being → Prop} (h : ∀ s b, E' s b → E s b) (b : W.Being) :
    mass C E' b ≤ mass C E b := by
  unfold mass
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h1 : E' s b
  · simp only [h1, h s b h1, ↓reduceIte, le_refl]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact (C.prob_pos s).le
    · exact le_rfl

open Classical in
/-- **What detection removes.** The chance of `E` less the chance of `E` undetected is the chance of `E` detected. -/
theorem mass_sub_undetected (E : C.State → W.Being → Prop) (det : C.State → Prop) (b : W.Being) :
    mass C E b - mass C (fun s b => E s b ∧ ¬ det s) b =
      mass C (fun s b => E s b ∧ det s) b := by
  unfold mass
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : E s b <;> by_cases h2 : det s <;> simp [h1, h2]

/-- **The chance a body decides a question wrongly**: it is bad or captured with chance `p` (then it decides wrongly),
and otherwise errs honestly with chance `e`. -/
def finalErr (p e : ℝ) : ℝ := p + (1 - p) * e

/-- **More capture or more honest error, more wrong decisions** (clean). -/
theorem finalErr_mono {p p' e e' : ℝ} (hp : p ≤ p') (he : e ≤ e') (he1 : e' ≤ 1) (hp1 : p' ≤ 1) :
    finalErr p e ≤ finalErr p' e' := by
  unfold finalErr
  nlinarith [mul_nonneg (sub_nonneg.2 hp) (by linarith : (0 : ℝ) ≤ 1 - e),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - p') (sub_nonneg.2 he)]

/-- **Capture is dependence** (clean; cf. `Courts.dependence_rate`). A body bad with chance `p` (G2: as every actor)
that, when good, follows a party it depends on in the share `β` of cases (a regulator and the industry it regulates;
an agency on the scope of its own power), errs at `finalErr (p + (1 − p) β) e = finalErr p (β + (1 − β) e)`. -/
theorem capture_eq (p β e : ℝ) : finalErr (p + (1 - p) * β) e = finalErr p (β + (1 - β) * e) := by
  unfold finalErr
  ring

/-! ## Court reforms in rates (shared with `Lex.Adjudication`)

The shared form of every court reform stated in rates of wrong decisions: a reform that lowers the parties' rate from
`E` to `E'` at an expected cost below `(E − E')` times the stake is superior under progressive funding; one that raises
it is never superior. -/

section ReformRates

variable {W : World} {C : Contract W}

/-- A court reform's expected cost behind the veil is never negative. -/
theorem Reform.burden_nonneg {l l' : C.Law} (R : Reform C l l') : 0 ≤ R.burden := by
  unfold Reform.burden
  exact Finset.sum_nonneg fun j _ => mul_nonneg (C.chance_pos j).le
    (Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (R.cost_nonneg s j))

/-- What is at stake in a court reform is never negative when every party has a nonnegative weight of cases. -/
theorem Reform.stake_nonneg {l l' : C.Law} (R : Reform C l l') {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) : 0 ≤ R.stake case := by
  unfold Reform.stake
  exact Finset.sum_nonneg fun b hb => mul_nonneg (mul_nonneg (C.chance_pos b).le (R.L_nonneg b hb)) (hc b hb)

/-- **A court reform in rates, for every chooser** (`Reform.superior_rates`): under progressive funding, a
change that takes the parties' rate of wrong decisions from `E` down to `E'` at an expected cost below `(E − E')`
times the stake is superior. Every contract theorem of `Lex.Adjudication` is an instance. -/
theorem Reform.superior_of_rates {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b)
    (hE : E' ≤ E) (hlt : R.burden < (E - E') * R.stake case) : C.Superior l' l :=
  R.superior_rates hp h hE hc hlt

/-- **A change that raises the rate of wrong decisions is never superior**, whoever pays and whatever it costs, when
something is at stake: the utilitarian rejects it. -/
theorem Reform.not_superior_of_raises {l l' : C.Law} (R : Reform C l l') {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b)
    (hE : E < E') (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  R.not_superior_rates h (lt_of_lt_of_le (mul_neg_of_neg_of_pos (by linarith) hs) (Reform.burden_nonneg R))

/-- **The law without a reform worth its cost is not justified** (every chooser), when the reformed law is feasible. -/
theorem Reform.not_justified_of_rates {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b)
    (hE : E' ≤ E) (hlt : R.burden < (E - E') * R.stake case) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hf (Reform.superior_of_rates R hp hc h hE hlt)

end ReformRates

/-! ## Hearings and review (from `Lex.Regulation` and `Lex.Associations`)

The one error-cost test of a hearing (Mathews v. Eldridge) and of review graded by exit cost, for offices, courts,
platforms and associations alike (`Lex.Regulation`, `Lex.Intermediaries`, `Lex.Immigration`, `Lex.Associations`,
`Lex.EducationII` cite it here). -/

section Mathews

/-- **The expected cost of a decision on one being**: the chance `e` of a wrong deprivation (a benefit, licence or
status withdrawn that should not be) times the private interest `L`, plus the procedure's cost `h` (the office's
fiscal and administrative burden). -/
def mathewsLoss (e L h : ℝ) : ℝ := e * L + h

/-- **Mathews v. Eldridge as an error-cost theorem** (003.59; clean). A hearing that takes the rate of wrong
deprivations from `e₀` to `e₁` at cost `h` is worth it exactly when `h < (e₀ − e₁) L`: the private interest, times the
reduction in the risk of error, against the burden. -/
theorem mathews_iff (e₀ e₁ L h : ℝ) : mathewsLoss e₁ L h < mathewsLoss e₀ L 0 ↔ h < (e₀ - e₁) * L := by
  unfold mathewsLoss
  constructor <;> intro h <;> nlinarith

/-- **A larger private interest owes the hearing a fortiori** (clean): where it is owed at `L`, it is owed at every
`L' ≥ L`, the hearing lowering the risk (`e₁ ≤ e₀`). -/
theorem mathews_mono_stake {e₀ e₁ L L' h : ℝ} (he : e₁ ≤ e₀) (hL : L ≤ L') (hh : h < (e₀ - e₁) * L) :
    h < (e₀ - e₁) * L' := by
  nlinarith [mul_le_mul_of_nonneg_left hL (sub_nonneg.2 he)]

/-- **A larger reduction of risk owes the hearing a fortiori** (clean). -/
theorem mathews_mono_risk {e₀ e₁ e₁' L h : ℝ} (hL : 0 ≤ L) (he : e₁' ≤ e₁) (hh : h < (e₀ - e₁) * L) :
    h < (e₀ - e₁') * L := by
  nlinarith [mul_le_mul_of_nonneg_right he hL]

/-- **The expected loss of a decision with a hearing before the deprivation**: errors at `e₁` on the interest `L`, the
hearing's cost `h`, and, while it runs, the harm `D` a being that is in fact dangerous (chance `q`) does with the licence
or benefit it keeps. -/
def preLoss (e₁ L h q D : ℝ) : ℝ := e₁ * L + h + q * D

/-- **The expected loss with summary action and a prompt hearing after it**: errors at `e₁`, the cost `h`, and the
interim loss `ℓ` of a being wrongly deprived until the hearing (chance `e₀`, the rate without a hearing). -/
def postLoss (e₀ e₁ L h ℓ : ℝ) : ℝ := e₁ * L + h + e₀ * ℓ

/-- **Before or after** (003.59; clean). The hearing before the deprivation is better than a prompt one after it
exactly when the expected harm of delay is below the interim loss of the wrongly deprived: `q D < e₀ ℓ`. -/
theorem pre_better_iff (e₀ e₁ L h q D ℓ : ℝ) : preLoss e₁ L h q D < postLoss e₀ e₁ L h ℓ ↔ q * D < e₀ * ℓ := by
  unfold preLoss postLoss
  constructor <;> intro h <;> linarith

/-- **In an emergency the hearing comes after** (003.59; clean): where the expected harm of delay exceeds the
interim loss of the wrongly deprived, summary action followed by a prompt hearing does strictly better. -/
theorem post_of_emergency {e₀ e₁ L h q D ℓ : ℝ} (hD : e₀ * ℓ < q * D) :
    postLoss e₀ e₁ L h ℓ < preLoss e₁ L h q D := by
  unfold preLoss postLoss
  linarith

/-- **Some hearing is owed** (003.59; clean): the hearing before the deprivation beats none (`mathewsLoss e₀ L 0`)
exactly when its cost and the expected harm of delay are below the errors it prevents. -/
theorem pre_vs_none_iff (e₀ e₁ L h q D : ℝ) :
    preLoss e₁ L h q D < mathewsLoss e₀ L 0 ↔ h + q * D < (e₀ - e₁) * L := by
  unfold preLoss mathewsLoss
  constructor <;> intro h <;> nlinarith

/-- **Expected loss from an association's bad decisions without review.** A decision harming a member by `L` is made
with chance `q`; the member can escape it at its exit cost `e`, so bears `min L e`. -/
noncomputable def noReview (q L e : ℝ) : ℝ := q * min L e

/-- **Expected loss with review** (an internal appeal, then a court): review at cost `h` reverses a share `r` of the
bad decisions. -/
noncomputable def withReview (q r L e h : ℝ) : ℝ := q * (1 - r) * min L e + h

/-- **Review is worth its cost iff `h < q r min L e`** (clean, exact). -/
theorem review_worth_iff (q r L e h : ℝ) : withReview q r L e h < noReview q L e ↔ h < q * r * min L e := by
  have hx : withReview q r L e h = noReview q L e - q * r * min L e + h := by
    unfold withReview noReview
    ring
  rw [hx]
  constructor <;> intro h' <;> linarith

/-- **The value of review rises with the cost of exit** (clean). The loss review prevents, `q r min L e`, is weakly
increasing in the exit cost `e`: review is owed a fortiori where leaving is dearer (a home in a common-interest
community, a job under exclusive representation, a sport with one federation). -/
theorem review_value_mono_exit {q r L e e' : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (he : e ≤ e') :
    q * r * min L e ≤ q * r * min L e' :=
  mul_le_mul_of_nonneg_left (min_le_min le_rfl he) (mul_nonneg hq hr)

/-- **Cheap exit: review is not worth it** (clean). Where the most review could prevent at the exit cost, `q r e`, is no
more than its cost, review does not lower the expected loss: courts defer to a social club that one can leave. -/
theorem cheap_exit_review_idle {q r L e h : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hcheap : q * r * e ≤ h) :
    ¬ withReview q r L e h < noReview q L e := by
  rw [review_worth_iff]
  have := mul_le_mul_of_nonneg_left (min_le_right L e) (mul_nonneg hq hr)
  linarith

/-- **The sole gate: full review** (clean). Where exit costs at least the harm (`L ≤ e`: no other association gives
the good, or leaving means losing one's home or job), review is worth it iff its cost is below the whole expected
harm it prevents, `q r L`. -/
theorem sole_gate_review_iff {q r L e h : ℝ} (he : L ≤ e) :
    withReview q r L e h < noReview q L e ↔ h < q * r * L := by
  rw [review_worth_iff, min_eq_left he]

end Mathews

/-! ## Court reforms: the gap form, and the band where the choosers split (shared with `Lex.OrgansII`
and `Lex.Regulation`) -/

section ReformGap

variable {W : World} {C : Contract W}

/-- **A reform whose rate falls by at least `g`, at a cost below `g` times the stake, is superior** (every chooser;
`Reform.superior_rates`), under progressive funding. Every contract theorem of `Lex.OrgansII` is an instance, and
`Lex.Interpretation`'s canons. -/
theorem Reform.superior_of_gap {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' g : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b)
    (hg0 : 0 ≤ g) (hg : g ≤ E - E') (hlt : R.burden < g * R.stake case) : C.Superior l' l :=
  R.superior_rates hp h (by linarith) hc
    (lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hg (Reform.stake_nonneg R hc)))

/-- **The law without a reform worth its cost is not justified** (every chooser), when the reformed law is feasible. -/
theorem Reform.not_justified_of_gap {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' g : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b)
    (hg0 : 0 ≤ g) (hg : g ≤ E - E') (hlt : R.burden < g * R.stake case) (hf : l' ∈ C.feasible) :
    ¬ C.Justified l :=
  fun hj => hj.2 l' hf (Reform.superior_of_gap R hp hc h hg0 hg hlt)

/-- **Where a reform costs more than it prevents, the choosers split, and the veil admits both** (every chooser;
`Lex.Regulation`'s `hearing_band_both_justified`, between Mathews and Goldberg). If the contract chooses between a law
`l` and a reform of it `l'` that lowers errors, is progressively funded but costs more than it prevents, both laws are
justified: the utilitarian rejects the reform
(`Reform.justified_old`), and no chooser can reject it in favour of the law without, because the cautious
chooser strictly prefers it (`Reform.not_superior_back`). -/
theorem Reform.band_both_justified {l l' : C.Law} (R : Reform C l l') (hfeas : C.feasible = {l, l'})
    (hp : R.Progressive) (hg : 0 < R.gain) (hlt : R.gain < R.burden) : C.Justified l ∧ C.Justified l' := by
  refine ⟨R.justified_old hfeas hlt, ⟨by rw [hfeas]; exact Or.inr rfl, fun k hk => ?_⟩⟩
  rw [hfeas] at hk
  rcases hk with rfl | hk
  · exact R.not_superior_back hp hg
  · rw [Set.mem_singleton_iff.1 hk]; exact Contract.superior_irrefl _

end ReformGap

/-! ## Holders bad together (shared with `Lex.OrgansII`). Premise C (`Corporations.ControlTogether`)
gives its hypothesis for holders under one controller. -/

section Together

variable {W : World} {C : Contract W}

/-- **Holders bad together concur as one.** If two beings turn bad in exactly the same states (one lineage, one
controller, an associate acting for the holder, or the holder itself), the chance that both are bad is the chance
that one is: requiring the second's concurrence prevents nothing (Const. Art. 67(3), 79). -/
theorem together_mass {a b : W.Being} (h : ∀ s, C.bad s a ↔ C.bad s b) (x : W.Being) :
    mass C (fun s _ => C.bad s a ∧ C.bad s b) x = mass C (fun s _ => C.bad s a) x := by
  unfold mass
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases ha : C.bad s a
  · simp [ha, (h s).1 ha]
  · simp [ha]

end Together

end Lex.Courts
