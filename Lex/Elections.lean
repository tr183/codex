/-
Lex.Elections: the vote, representation and its finance. The strict half of Rae–Taylor (`winStanding_lt`, `veilValue_lt`,
`majorityOn`) moved to `Lex.Majority`, the weight of an event (`chanceOf`, `selfish_gt_half`, `bad_lt_half`) to the
core (`Lex.Contract`), and the two-exposure bridge (`lv_dominance`, `prefers_of_lv`, `superior_of_error_lt`) to
`Lex.Concentration`; the old names remain as deprecated aliases.

Articles 002.28 (suffrage and eligibility), 002.45 (the electoral system: representation, apportionment,
districts, thresholds), 002.46 (two-tier bodies), 002.47 (direct democracy), 002.48 (parties, campaign finance, rent
seeking), 002.49 (turnout and compulsory voting) and 008.06 (weights in councils of polities). Imports `Lex.Organs`
(with it `Lex.Checks`, `Lex.WeightedVoting`, `Lex.Arrow`, `Lex.Worlds`), `Lex.Majority`
(Rae–Taylor, the jury theorem) and `Lex.Concentration` (two-outcome lotteries, premise X, splitting control). "Every chooser" means every increasing concave valuation (Rawls and Harsanyi at
once); where a result holds for fewer, it says so.

WHAT IS DERIVED
1. **Who votes, and where** (002.28). Rae–Taylor read for the electorate: with equal stakes, majority by stake at
   standing is weakly best behind the veil for every chooser under every prior (`stake_majority_best`), and strictly
   best for every chooser valuing its way where another rule departs from it (`Majority.winStanding_lt`, `Majority.veilValue_lt`).
   Excluding beings able to vote (by age, kind or substrate instead of capacity) changes outcomes and is strictly worse
   (`exclusion_flips`, `exclusion_worse`); voting by membership instead of residence likewise (`membership_flips`,
   `membership_worse`). An age limit is a proxy for capacity: rejected where checking capacity costs each being less
   than misclassification, preferred where it costs more (`Proxy.age_not_justified`, `Proxy.test_not_justified`,
   `Proxy.expect_id_sub`); in between, a DEFAULT.
2. **Proportional representation: Rae–Taylor in two tiers** (002.45(a)). Where each party's voters agree on a question
   and seats are proportional to standing, the assembly's majority is the voters' majority (`assembly_isMajority`), so
   it is weakly best for every chooser (`pr_best`). Seats that do not follow votes can give a minority of votes a
   majority of seats (`minority_wins_seats`), strictly worse (`disproportional_worse`). In `2a + 1` single-member
   districts of `2c + 1` voters, `(a + 1)(c + 1)` voters (about a quarter) win a majority of seats (`gerrymander`),
   and no fewer can (`seats_need_votes`, `majority_of_seats_needs`; worked case `district_example`).
3. **Who draws the districts** (002.45(c)). A law whose map is gerrymandered less often is preferred by every chooser
   (`Drawing.prefers`, `Drawing.superior`, `Drawing.not_justified`). Lot, or a rule fixed in advance, beats any drawer
   (`Drawing.lot_superior`); an independent office (no seat at stake: it gerrymanders only from malice, when bad, in
   states weighing less than half by G3) beats incumbents (who gerrymander whenever self-interested, in states
   weighing more than half by I2) (`Drawing.independent_superior`; `Contract.selfish_gt_half`, `Contract.bad_lt_half`).
4. **Apportionment** (002.45(b); Balinski–Young). Every divisor method has no population paradox, across house sizes
   too (`divisor_popMonotone`); divisor apportionments exist for every house and can be built seat by seat, so the
   method is house monotone (`divisor_step`, `divisor_house_monotone`, `divisor_exists`). Hamilton's method satisfies
   quota (`IsHamilton.quota`) and has the population paradox (`hamilton_pH`, `hamilton_pH'`, `hamilton_paradox`);
   D'Hondt and Webster break quota (`dhondt_breaks_quota`, `webster_breaks_quota`); together `quota_or_monotone`.
5. **Councils of polities, colonies and cyber polities: Penrose's square-root rule** (002.46, 008.06). A voter in a
   polity of `2m + 1` decides its vote with chance `psi m = C(2m, m)/4^m` (`decisive_eq`, from `Majority.winChance_eq`),
   strictly falling (`psi_strictAnti`, `psi_succ`), with `1/(4m) ≤ psi m² ≤ 1/(3m + 1)` (`psi_sq_ge`, `psi_sq_le`) and
   `√m · psi m → 1/√π` (`psi_sqrt_tendsto`, through Stirling: `sqrt_mul_psi`). Under independence a voter's power in
   the two tiers is `psi m · beta` (`Council.power`); equal power for every voter holds exactly under Penrose's rule
   `beta = c / psi m` (`Council.equal_power_iff`), which gives each delegate power proportional to the square root of
   its population within the proved bounds (`Council.penrose_sq_bounds`; worked case `penrose_example`). One vote per
   polity over-weights the small (`Council.equal_votes_favour_small`), power proportional to population the large
   (`Council.proportional_favours_large`, `size_psi_strictMono`). With correlated voters (blocs) weights proportional
   to population return and square-root weights are strictly worse (`bloc_flips`, `bloc_sqrt_worse`).
6. **Referendums against representation** (002.47). On a question of common interest, the decision right more often
   is superior (`Concentration.lv_dominance`, `Concentration.prefers_of_lv`, `Concentration.superior_of_error_lt`,
   every chooser weakly, the utilitarian
   strictly). A referendum beats a representative no more competent than a voter and possibly bad
   (`referendum_superior`, from the jury theorem); on the representatives' own stake it wins whenever voters are at
   least as good as a coin (`referendum_on_own_stake`, with I2); representation wins where voters are worse than a
   coin (`representation_superior`); the cost of a referendum enters the utilitarian test (`referendum_cost_iff`); and
   a referendum is bound by the contract like any law (`referendum_bound`, Article 61).
7. **Compulsory voting** (002.49). Forcing two abstainers of competence `q` to vote changes the chance of a right
   majority by `C(2m+1, m) p^m (1-p)^m (q²(1-p) - (1-q)² p)` (`forced_sub`), so it helps exactly when
   `q²(1-p) > (1-q)² p` (`forced_raises_iff`); forcing the uninformed lowers accuracy (`forced_uninformed_lowers`), and
   even the slightly informed may (`forced_slightly_informed_lowers`). Then voluntary voting is superior and compulsion
   not justified (`voluntary_superior`, `compulsory_not_justified`, every chooser weakly).
8. **Rent seeking** (002.48(a); Tullock 1967, 1980). The symmetric equilibrium of the contest (`tullock_best`,
   `tullock_payoff`) spends `(n - 1)V/n` in all (`tullock_total`), rising with `n` (`tullock_total_strictMono`) and
   tending to the whole transfer (`tullock_tendsto`). A transfer by rule (or lot) is Pareto-better than the same
   transfer at an office's discretion (`Contest.rule_superior`, `Contest.discretion_not_justified`).
9. **Campaign finance** (002.48(b), (c)). Contributions buy political power, so a contribution cap at which bought
   power stays under the political-domain cap implements Article 72 (`contribution_cap`), counted per controller
   (`contribution_cap_ctrl`), at the least restrictive level (`least_restrictive_cap`); disclosure comes before caps
   (`disclosure_before_cap`, `informed_ge`); public funding per vote is preferred by every chooser where it costs less
   than the capture risk it removes (`public_funding_every_chooser`, `private_funding_not_justified`).
10. **Thresholds** (002.45(d)). The utilitarian ledger of a threshold (`Threshold.expect_id_sub`); without
   fragmentation to remove it is not justified (`Threshold.not_justified_of_no_fragmentation`); otherwise the veil
   may leave it open (`Models.threshold_open`): a DEFAULT.

PREMISES (hypotheses and premise structures; no new axiom)
- Equal stakes (Rae–Taylor; needed: `Majority.unequal_stakes`). Party-line agreement for (2) (needed: the arithmetic of
  `district_example` read as parties split 2–1, 2–1, 0–3).
- `Drawing` (a gerrymander costs the same whoever draws; a good drawer draws the rule's map). Needed:
  `Models.adapt_open`. Consistent with bite: `Models.drawingIndInc`, `Models.drawingLotInd`, `Models.drawing_model`.
- Positive increasing divisors (excludes Adams's `d 0 = 0`).
- Penrose's independence premise (`Council.power`: decisiveness multiplies). Its failure: `bloc_sqrt_worse`.
- Premise X with a common value (`Concentration.Exposure`, every being exposed in the same states), the error chances
  given by the jury theorem. Consistent: `Models.cvExpR`, `Models.cvExpA`, `Models.cv_model`.
- `Contest` (the seekers spend; I1 makes it Tullock's equilibrium). Consistent: `Models.contest`,
  `Models.tullock_model`.
- `Bought` (power bought rises with what is given). `Threshold` (consistent: `Models.threshold`). `Proxy`.
- G3 holds in every model (`Models.models_badMinority`).

NOT DERIVABLE, AND THE RANK PROPOSED (below the veil, DEFAULTs for the legislature at step 6)
- Which divisor method (all are population monotone; none satisfies quota in general: Balinski–Young, cited, not
  proved in general). DEFAULT: Webster–Sainte-Laguë.
- Whether to have a threshold (`Models.threshold_open`). DEFAULT: none.
- An age limit where checking costs some beings more and others less (`Proxy`). DEFAULT: a rebuttable age presumption.
- Whether to hold a referendum where costs and accuracy trade off (`referendum_cost_iff`). DEFAULT: representation,
  with referendums on the representatives' own stake.
- The exact pivotal chances that implement Penrose's rule in a given council (a computation for the legislature).

CHOICES MADE
- Suffrage by capacity; a fixed age only as a rebuttable presumption. Where a being votes: residence (hardware's
  place for a cyber being).
- Proportional representation with Webster–Sainte-Laguë; no legal threshold by default; districts, where used, by lot
  or a rule fixed in advance, else by an independent office.
- Councils of polities, colonies and cyber polities: Penrose's square-root rule.
- Laws on the representatives' own stake (electoral law, their pay and terms) confirmed by referendum.
- Contribution caps per controller at the political-domain cap; disclosure first; public funding per vote cast.
- Transfers by rule, not by an office's discretion. Voluntary voting.
-/
import Lex.Organs
import Lex.Majority
import Lex.Concentration

open Finset

namespace Lex.Elections

open Contract (chanceOf chanceOf_nonneg chanceOf_pos chanceOf_false selfish_gt_half bad_lt_half)
open Majority (winStanding_lt veilValue_lt majorityOn only sum_only majorityOn_isMajority)
open Concentration (lv_dominance prefers_of_lv superior_of_error_lt)

/-! ## 1. Rae–Taylor, strictly: who votes, and with which weight (002.28) -/

section RaeTaylor

variable {V : Type*} [Fintype V] [DecidableEq V]

open Majority

/-- **(a) Suffrage for every being able to vote; (b) residence decides where it votes** (002.28, every chooser). Let
`w v` be the stake of each voter in the decision, at its standing: its standing if the decision affects it, nothing if
it does not. Then the rule that counts every affected voter by standing, majority by `w`, is weakly preferred behind
the veil, by every chooser and under every prior, to every rule that counts other votes or other weights: one that
excludes affected beings able to vote (by age, kind or substrate rather than capacity), one that counts the votes of
beings the decision does not affect (members who do not reside), one that weighs votes otherwise than by standing.
This is Rae–Taylor (`Majority.veilValue_le`) read for the electorate. -/
theorem stake_majority_best {w : V → ℝ} (E : Finset V) (hE : ∀ v, v ∉ E → w v = 0) {μ : Finset V → ℝ}
    (hμ : ∀ S, 0 ≤ μ S) {φ : ℝ → ℝ} (hφ : Monotone φ) (f : Majority.Decision V) :
    veilValue w μ φ f ≤ veilValue w μ φ (majorityOn w E) := by
  have hw : only w E = w := funext fun v => by
    unfold Majority.only
    split_ifs with h
    · rfl
    · exact (hE v h).symm
  have hg : IsMajority w (majorityOn w E) := by
    have := majorityOn_isMajority w E
    rwa [hw] at this
  exact veilValue_le hg hμ hφ f

end RaeTaylor

/-! ### Worked cases: exclusion, and membership without residence -/

/-- Three voters, each with stake and standing one. -/
noncomputable def w3 : Fin 3 → ℝ := fun _ => 1

/-- **Excluding capable voters changes outcomes** (002.28(a)). Of three voters with equal stakes, the rule that counts
only voter `0` (the others excluded by an age or kind test although able to vote) fails the proposal that voters `1`
and `2` favour, while majority of all three passes it. -/
theorem exclusion_flips :
    majorityOn w3 {0} {1, 2} = false ∧ majorityOn w3 univ {1, 2} = true := by
  have e1 : ({1, 2}ᶜ ∩ {0} : Finset (Fin 3)) = {0} := by decide
  have e2 : ({1, 2} ∩ {0} : Finset (Fin 3)) = ∅ := by decide
  have e3 : ({1, 2}ᶜ ∩ univ : Finset (Fin 3)) = {0} := by decide
  have e4 : ({1, 2} ∩ univ : Finset (Fin 3)) = {1, 2} := by decide
  simp only [majorityOn, w3, e1, e2, e3, e4]
  norm_num [Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide)]

/-- The three voters' weights are not split evenly on the profile `{1, 2}`: one against, two in favour. -/
theorem w3_split : ∑ v ∈ ({1, 2} : Finset (Fin 3))ᶜ, w3 v ≠ ∑ v ∈ ({1, 2} : Finset (Fin 3)), w3 v := by
  have e : ({1, 2} : Finset (Fin 3))ᶜ = {0} := by decide
  rw [e]
  norm_num [w3, Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide)]

/-- **Excluding capable voters is strictly worse behind the veil** (002.28(a)): under any prior that gives the profile
`{1, 2}` a positive chance, every chooser who values getting its way strictly prefers the vote of all three to the
vote of voter `0` alone. -/
theorem exclusion_worse {μ : Finset (Fin 3) → ℝ} (hμ : ∀ S, 0 ≤ μ S) (hS : 0 < μ {1, 2}) {φ : ℝ → ℝ}
    (h01 : φ 0 < φ 1) :
    Majority.veilValue w3 μ φ (majorityOn w3 {0}) < Majority.veilValue w3 μ φ (majorityOn w3 univ) := by
  have hw : only w3 univ = w3 := funext fun v => by simp [only]
  have hg : Majority.IsMajority w3 (majorityOn w3 univ) := by
    have := majorityOn_isMajority w3 univ
    rwa [hw] at this
  refine veilValue_lt hg hμ h01 hS w3_split ?_
  rw [exclusion_flips.1, exclusion_flips.2]
  decide

/-- Four beings: `0`, `1` and `2` reside where the decision applies (stake one each); `3` is a member who resides
elsewhere (stake zero). -/
noncomputable def w4 : Fin 4 → ℝ := fun v => if v = 3 then 0 else 1

/-- Four voters with one vote each. -/
noncomputable def one4 : Fin 4 → ℝ := fun _ => 1

/-- **Membership without residence changes outcomes** (002.28(b)). Residents `0` and `1` favour the proposal and
resident `2` opposes it: the residents' vote passes it. If the vote goes by membership instead (members `1`, `2`, `3`:
resident `0` is not a member, `3` is a member residing elsewhere), it fails. -/
theorem membership_flips :
    majorityOn one4 {1, 2, 3} {0, 1} = false ∧ majorityOn w4 {0, 1, 2} {0, 1} = true := by
  have e1 : ({0, 1}ᶜ ∩ {1, 2, 3} : Finset (Fin 4)) = {2, 3} := by decide
  have e2 : ({0, 1} ∩ {1, 2, 3} : Finset (Fin 4)) = {1} := by decide
  have e3 : ({0, 1}ᶜ ∩ {0, 1, 2} : Finset (Fin 4)) = {2} := by decide
  have e4 : ({0, 1} ∩ {0, 1, 2} : Finset (Fin 4)) = {0, 1} := by decide
  simp only [majorityOn, w4, one4, e1, e2, e3, e4]
  norm_num [Finset.sum_pair (show (2 : Fin 4) ≠ 3 by decide), Finset.sum_pair (show (0 : Fin 4) ≠ 1 by decide)]

/-- The stakes are not split evenly on the profile `{0, 1}`: one resident against, two in favour. -/
theorem w4_split : ∑ v ∈ ({0, 1} : Finset (Fin 4))ᶜ, w4 v ≠ ∑ v ∈ ({0, 1} : Finset (Fin 4)), w4 v := by
  have e : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
  rw [e]
  norm_num [w4, Finset.sum_pair (show (2 : Fin 4) ≠ 3 by decide), Finset.sum_pair (show (0 : Fin 4) ≠ 1 by decide)]

/-- **Voting by membership instead of residence is strictly worse behind the veil** (002.28(b)): the veil weighs each
being by its stake (residents one, the non-resident member nothing), and under any prior giving the profile `{0, 1}`
a positive chance every chooser who values getting its way strictly prefers the residents' vote. -/
theorem membership_worse {μ : Finset (Fin 4) → ℝ} (hμ : ∀ S, 0 ≤ μ S) (hS : 0 < μ {0, 1}) {φ : ℝ → ℝ}
    (h01 : φ 0 < φ 1) :
    Majority.veilValue w4 μ φ (majorityOn one4 {1, 2, 3}) <
      Majority.veilValue w4 μ φ (majorityOn w4 {0, 1, 2}) := by
  have hw : only w4 {0, 1, 2} = w4 := funext fun v => by
    fin_cases v <;> simp [only, w4]
  have hg : Majority.IsMajority w4 (majorityOn w4 {0, 1, 2}) := by
    have := majorityOn_isMajority w4 {0, 1, 2}
    rwa [hw] at this
  refine veilValue_lt hg hμ h01 hS w4_split ?_
  rw [membership_flips.1, membership_flips.2]
  decide


/-! ### An age limit as a proxy for capacity -/

section Proxy

variable {W : World} {C : Contract W}

/-- **An age limit as a proxy for capacity** (002.28(a)). Under `lTest` the capacity to vote is checked case by case (a
soft check that keeps the choice the being's own, Article 13(4)), which costs each being `c b`; under `lAge` a fixed age
decides, which costs nothing to run but costs each being `m b` through misclassification (a capable being below the
age loses its vote; an incapable one above it is counted). Nothing else differs. -/
structure Proxy (C : Contract W) (lAge lTest : C.Law) where
  /-- What checking capacity costs each being. -/
  c : W.Being → ℝ
  /-- What misclassification by age costs each being. -/
  m : W.Being → ℝ
  wel : ∀ s b, C.welfare lAge s b = C.welfare lTest s b + c b - m b

namespace Proxy

variable {lAge lTest : C.Law} (X : Proxy C lAge lTest)

/-- **The utilitarian ledger of an age limit**: each being gains the cost of the check and loses what misclassification
costs it, in every state. -/
theorem expect_id_sub (b : W.Being) :
    C.expect id lAge b - C.expect id lTest b = Contract.mass C * (X.c b - X.m b) := by
  unfold Contract.expect Contract.mass
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by simp only [id, X.wel]; ring

/-- **Capacity, not age, where checking costs less than misclassifying** (002.28(a); every chooser): if for every
being the check costs no more than misclassification by age, and for some strictly less, the age limit is not
justified. -/
theorem age_not_justified (hle : ∀ b, X.c b ≤ X.m b) {b₀ : W.Being} (hlt : X.c b₀ < X.m b₀)
    (hT : lTest ∈ C.feasible) [Nonempty C.State] : ¬ C.Justified lAge :=
  Contract.not_justified_of_better hT (fun s b => by rw [X.wel]; linarith [hle b])
    ⟨Classical.arbitrary _, b₀, by rw [X.wel]; linarith⟩

/-- **An age limit where checking costs more** (002.28(a); every chooser): if for every being misclassification by age
costs no more than the check, and for some strictly less, case-by-case checking is not justified, and a fixed age is
the proxy. Where neither holds for every being, the choosers may split: a DEFAULT. -/
theorem test_not_justified (hle : ∀ b, X.m b ≤ X.c b) {b₀ : W.Being} (hlt : X.m b₀ < X.c b₀)
    (hA : lAge ∈ C.feasible) [Nonempty C.State] : ¬ C.Justified lTest :=
  Contract.not_justified_of_better hA (fun s b => by rw [X.wel]; linarith [hle b])
    ⟨Classical.arbitrary _, b₀, by rw [X.wel]; linarith⟩

end Proxy

end Proxy

/-! ## 2. Proportional representation: Rae–Taylor in two tiers (002.45(a)) -/

section PR

variable {P : Type*} [Fintype P] [DecidableEq P]

open Majority

/-- **An assembly voting by delegations.** Each party (or list) `p` holds `seats p` seats, and its members vote
together: a proposal passes when the seats of the parties in favour exceed the seats of those against. -/
noncomputable def assembly (seats : P → ℝ) : Majority.Decision P := majorityOn seats univ

/-- **Proportional representation reproduces the voters' majority** (002.45(a)). Where every party's voters agree on a
question (they voted for the party on it) and the seats are proportional to the standing of each party's voters
(`seats p = c · st p`, `c > 0`), the assembly's majority is a majority rule for the voters' standing: the two tiers
decide as the voters would. -/
theorem assembly_isMajority {st seats : P → ℝ} {c : ℝ} (hc : 0 < c) (hs : ∀ p, seats p = c * st p) :
    IsMajority st (assembly seats) := by
  intro S
  have e : ∀ T : Finset P, ∑ v ∈ T ∩ univ, seats v = c * ∑ v ∈ T, st v := fun T => by
    rw [Finset.inter_univ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => hs v
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [assembly, majorityOn, e, decide_eq_true_eq]
    exact mul_lt_mul_of_pos_left h hc
  · simp only [assembly, majorityOn, e, decide_eq_false_iff_not, not_lt]
    exact (mul_lt_mul_of_pos_left h hc).le

/-- **Rae–Taylor in two tiers: proportional representation is best** (002.45(a), every chooser). Behind the veil
(one is a voter of each party with chance proportional to its standing), with equal stakes and every party's voters
agreeing on the question, every chooser weakly prefers the assembly elected by proportional representation to any
other way of deciding, under every prior: to an assembly whose seats are not proportional (plurality in districts), and
to every other rule. The premise that each party's voters agree is needed: where they split, a delegation voting by
its party's internal majority is a two-tier majority, and four voters of nine can carry six seats of nine (the
arithmetic of `district_example`, read as three parties of three split 2–1, 2–1, 0–3). -/
theorem pr_best {st seats : P → ℝ} {c : ℝ} (hc : 0 < c) (hs : ∀ p, seats p = c * st p) {μ : Finset P → ℝ}
    (hμ : ∀ S, 0 ≤ μ S) {φ : ℝ → ℝ} (hφ : Monotone φ) (f : Majority.Decision P) :
    veilValue st μ φ f ≤ veilValue st μ φ (assembly seats) :=
  veilValue_le (assembly_isMajority hc hs) hμ hφ f

end PR

/-- The standing of two parties' voters: party `0` has 4 voters, party `1` has 5. -/
noncomputable def st2 : Fin 2 → ℝ := fun p => if p = 0 then 4 else 5

/-- The seats the two parties win in three districts of three voters each, when party `0`'s four voters are placed
two, two and none (`district_example`): two seats to one. -/
noncomputable def seats2 : Fin 2 → ℝ := fun p => if p = 0 then 2 else 1

/-- **A majority of seats for a minority of votes.** With the seats of `seats2`, the assembly passes the proposal of
party `0` (two seats to one) although its voters are a minority (four to five). -/
theorem minority_wins_seats : assembly seats2 {0} = true ∧ assembly st2 {0} = false := by
  have e1 : ({0}ᶜ ∩ univ : Finset (Fin 2)) = {1} := by decide
  have e2 : ({0} ∩ univ : Finset (Fin 2)) = {0} := by decide
  simp only [assembly, majorityOn, seats2, st2, e1, e2]
  norm_num

/-- **Seats that do not follow the votes are strictly worse behind the veil** (002.45(a)): under any prior that gives
the profile "party `0` in favour" a positive chance, every chooser who values getting its way strictly prefers the
proportional assembly to the one elected in the districts of `seats2`. -/
theorem disproportional_worse {μ : Finset (Fin 2) → ℝ} (hμ : ∀ S, 0 ≤ μ S) (hS : 0 < μ {0}) {φ : ℝ → ℝ}
    (h01 : φ 0 < φ 1) :
    Majority.veilValue st2 μ φ (assembly seats2) < Majority.veilValue st2 μ φ (assembly st2) := by
  have hg : Majority.IsMajority st2 (assembly st2) := assembly_isMajority one_pos fun p => (one_mul _).symm
  have e : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  refine veilValue_lt hg hμ h01 hS ?_ ?_
  · rw [e]
    norm_num [st2]
  · rw [minority_wins_seats.1, minority_wins_seats.2]
    decide

/-! ### Plurality in single-member districts: how few votes win a majority of seats -/

/-- The number of the `d` districts (numbered `0, …, d - 1`, each of `k` voters) a faction wins against one other
faction, when it has `votes i` voters in district `i`: those where it has more than half. -/
def wonSeats (d k : ℕ) (votes : ℕ → ℕ) : ℕ := ((range d).filter fun i => k < 2 * votes i).card

/-- The faction's voters over all `d` districts. -/
def totalVotes (d : ℕ) (votes : ℕ → ℕ) : ℕ := ∑ i ∈ range d, votes i

/-- **Every seat won needs a majority of its district** (`k = 2c + 1` voters per district): a faction's total vote is
at least `c + 1` times the number of seats it wins. -/
theorem seats_need_votes (d c : ℕ) (votes : ℕ → ℕ) : (c + 1) * wonSeats d (2 * c + 1) votes ≤ totalVotes d votes := by
  unfold wonSeats totalVotes
  calc (c + 1) * ((range d).filter fun i => 2 * c + 1 < 2 * votes i).card
      = ((range d).filter fun i => 2 * c + 1 < 2 * votes i).card • (c + 1) := by rw [smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ (range d).filter (fun i => 2 * c + 1 < 2 * votes i), votes i :=
        Finset.card_nsmul_le_sum _ _ _ fun i hi => by
          have := (Finset.mem_filter.1 hi).2
          omega
    _ ≤ ∑ i ∈ range d, votes i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- **A gerrymander: about a quarter of the votes wins a majority of the seats** (002.45(a), (c)). With `2a + 1`
districts of `2c + 1` voters each (`a, c ≥ 1`), a faction with `(a + 1)(c + 1)` voters, placed `c + 1` in each of
`a + 1` districts and none elsewhere, wins `a + 1` seats, a majority, although its voters are a minority:
`2 (a + 1)(c + 1) < (2a + 1)(2c + 1)`. By `seats_need_votes` no faction wins a majority of seats with fewer, so the
least share of the votes that can carry a majority of the seats is `(a + 1)(c + 1) / ((2a + 1)(2c + 1))`, which falls
towards one quarter as the districts multiply. -/
theorem gerrymander (a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) :
    ∃ votes : ℕ → ℕ, (∀ i, votes i ≤ 2 * c + 1) ∧ wonSeats (2 * a + 1) (2 * c + 1) votes = a + 1 ∧
      totalVotes (2 * a + 1) votes = (a + 1) * (c + 1) ∧ 2 * ((a + 1) * (c + 1)) < (2 * a + 1) * (2 * c + 1) := by
  refine ⟨fun i => if i < a + 1 then c + 1 else 0, fun i => by dsimp only; split_ifs <;> omega, ?_, ?_, by nlinarith⟩
  · unfold wonSeats
    have : (range (2 * a + 1)).filter (fun i => 2 * c + 1 < 2 * (if i < a + 1 then c + 1 else 0)) =
        range (a + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      split_ifs <;> omega
    rw [this, card_range]
  · unfold totalVotes
    rw [show 2 * a + 1 = (a + 1) + a by ring, Finset.sum_range_add]
    have h1 : ∑ i ∈ range (a + 1), (if i < a + 1 then c + 1 else 0) = ∑ _i ∈ range (a + 1), (c + 1) :=
      Finset.sum_congr rfl fun i hi => by have := Finset.mem_range.1 hi; simp [this]
    have h2 : ∑ j ∈ range a, (if a + 1 + j < a + 1 then c + 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by split_ifs <;> omega
    rw [h1, h2, Finset.sum_const, card_range, smul_eq_mul, add_zero]

/-- **The bound is exact**: a faction that wins a majority of the `2a + 1` seats has at least `(a + 1)(c + 1)`
voters. -/
theorem majority_of_seats_needs (a c : ℕ) (votes : ℕ → ℕ) (h : a + 1 ≤ wonSeats (2 * a + 1) (2 * c + 1) votes) :
    (a + 1) * (c + 1) ≤ totalVotes (2 * a + 1) votes := by
  have := seats_need_votes (2 * a + 1) c votes
  nlinarith

/-- **The worked case**: nine voters in three districts of three. A faction of four voters, placed two, two and none,
wins two of the three seats. -/
theorem district_example :
    wonSeats 3 3 (fun i => if i < 2 then 2 else 0) = 2 ∧ totalVotes 3 (fun i => if i < 2 then 2 else 0) = 4 := by
  decide

/-! ## 3. Who draws the districts (002.45(c)) -/

section Drawing

variable {W : World} {C : Contract W}

open Classical in
/-- **Who draws the districts** (002.45(c)). Under the law `l` the map is gerrymandered in the states of the event
`E`, under `l'` in those of `E'`; a gerrymander costs each being `harm b ≥ 0` (the seats stop following the votes:
`gerrymander`, `disproportional_worse`); otherwise each being gets `base b` under both laws. -/
structure Drawing (C : Contract W) (l l' : C.Law) where
  /-- The states in which the map is gerrymandered under `l`. -/
  E : C.State → Prop
  /-- The states in which the map is gerrymandered under `l'`. -/
  E' : C.State → Prop
  /-- What each being gets with a map that follows the votes. -/
  base : W.Being → ℝ
  /-- What a gerrymander costs each being. -/
  harm : W.Being → ℝ
  harm_nonneg : ∀ b, 0 ≤ harm b
  wel : ∀ s b, C.welfare l s b = base b - if E s then harm b else 0
  wel' : ∀ s b, C.welfare l' s b = base b - if E' s then harm b else 0

namespace Drawing

variable {l l' : C.Law} (D : Drawing C l l')

open Classical in
/-- What a being can expect under a law whose map is gerrymandered in the states of `F`. -/
theorem expect_eq {F : C.State → Prop} {l₀ : C.Law} {x h : ℝ} {b : W.Being}
    (hw : ∀ s, C.welfare l₀ s b = x - if F s then h else 0) (φ : ℝ → ℝ) :
    C.expect φ l₀ b = chanceOf C F * φ (x - h) + (Contract.mass C - chanceOf C F) * φ x := by
  have e : ∀ s, φ (C.welfare l₀ s b) = if F s then φ (x - h) else φ x := fun s => by
    rw [hw s]
    split_ifs <;> simp
  unfold Contract.expect
  simp only [e]
  exact Contract.sum_ite_prop F _ _

/-- **The rarer gerrymander is preferred by every being, for every chooser**: if the map is gerrymandered under `l`
in states of no greater weight than under `l'`, every being can expect at least as much under `l`. -/
theorem expect_le (hm : chanceOf C D.E ≤ chanceOf C D.E') {φ : ℝ → ℝ} (hφ : Monotone φ) (b : W.Being) :
    C.expect φ l' b ≤ C.expect φ l b := by
  rw [expect_eq (D.wel' · b), expect_eq (D.wel · b)]
  have h1 : φ (D.base b - D.harm b) ≤ φ (D.base b) := hφ (by linarith [D.harm_nonneg b])
  nlinarith

/-- **Every chooser prefers the law whose map is gerrymandered less often.** -/
theorem prefers (hm : chanceOf C D.E ≤ chanceOf C D.E') : C.Prefers l l' :=
  Contract.prefers_of_expect fun _ hφ b => D.expect_le hm hφ.1 b

/-- **Superior where it is strictly rarer and the gerrymander harms someone** (every chooser weakly, the utilitarian
strictly). -/
theorem superior (hm : chanceOf C D.E < chanceOf C D.E') {b₀ : W.Being} (hb₀ : 0 < D.harm b₀) :
    C.Superior l l' := by
  refine Contract.superior_of_expect (fun _ hφ b => D.expect_le hm.le hφ.1 b) ⟨b₀, ?_⟩
  rw [expect_eq (D.wel' · b₀), expect_eq (D.wel · b₀)]
  simp only [id]
  nlinarith

/-- **The law whose map is gerrymandered more often is not justified** where the other is feasible. -/
theorem not_justified (hm : chanceOf C D.E < chanceOf C D.E') {b₀ : W.Being} (hb₀ : 0 < D.harm b₀)
    (hf : l ∈ C.feasible) : ¬ C.Justified l' :=
  Contract.not_justified_of_superior hf (D.superior hm hb₀)

/-- **Districts by lot, or by a rule fixed in advance, beat districts drawn by anyone** (every chooser weakly, the
utilitarian strictly): with no one to draw the map, it is never gerrymandered (`E` never happens), while under the
drawn map a gerrymander happens in some state and harms someone. -/
theorem lot_superior (hE : ∀ s, ¬ D.E s) {s₀ : C.State} (hs₀ : D.E' s₀) {b₀ : W.Being} (hb₀ : 0 < D.harm b₀) :
    C.Superior l l' := by
  have h0 : chanceOf C D.E = 0 := by
    have : D.E = fun _ => False := funext fun s => propext ⟨fun h => hE s h, False.elim⟩
    rw [this, chanceOf_false]
  exact D.superior (by rw [h0]; exact chanceOf_pos hs₀) hb₀

/-- **An independent office beats the elected incumbents** (002.45(c); every chooser weakly, the utilitarian strictly;
from I2 and G3). An incumbent elected from the districts gains seats from a gerrymander, so it draws one whenever it
follows its self-interest (I1): in the states of `selfish · inc`, which weigh more than half (I2,
`mostly_selfish`). A drawer with no seat at stake (an independent office with a different holder, not under the
control of any candidate) gains nothing from one and draws it only from malice, when it is bad: in states weighing
less than half (G3). -/
theorem independent_superior (hG : BadMinority C) {ind inc : W.Being} (hind : W.actor ind) (hinc : W.actor inc)
    (hE : D.E = fun s => C.bad s ind) (hE' : D.E' = fun s => C.selfish s inc) {b₀ : W.Being}
    (hb₀ : 0 < D.harm b₀) : C.Superior l l' := by
  classical
  refine D.superior ?_ hb₀
  have h1 : chanceOf C D.E = Contract.pBad C ind := by
    rw [hE]
    rfl
  have h2 : chanceOf C D.E' = ∑ s ∈ C.states.filter (C.selfish · inc), C.prob s := by
    rw [hE']
    unfold chanceOf
    congr 1
  have h3 := hG.lt_half ind hind
  have h4 := C.mostly_selfish inc hinc
  rw [h1, h2]
  linarith

end Drawing

end Drawing

/-! ## 4. Apportionment: quota against population monotonicity, and the divisor methods (002.45(b)) -/

section Apportionment

variable {ι : Type*}

/-- **A divisor apportionment** (Huntington's characterization of the divisor methods). `d k > 0` is the divisor of a
region's `(k + 1)`-th seat: `k + 1` for Jefferson–D'Hondt, `k + 1/2` for Webster–Sainte-Laguë. The apportionment `a`
gives `a i` seats to the region `i` of population `p i` when no region's claim to its next seat, `p i / d (a i)`,
exceeds the claim with which another region won its last seat, `p j / d (a j - 1)`. -/
def IsDivisor (d : ℕ → ℝ) (p : ι → ℝ) (a : ι → ℕ) : Prop :=
  ∀ i j, 1 ≤ a j → p i * d (a j - 1) ≤ p j * d (a i)

/-- **No population paradox under a divisor method** (Balinski–Young; every divisor method with positive, increasing
divisors). If region `i` grows relative to region `j` (`p' i / p i > p' j / p j`), no divisor apportionment takes a
seat from `i` while giving one to `j`, whatever the two house sizes. (The Alabama paradox, a region losing a seat when
the house grows and no population changes, is excluded by `divisor_house_monotone`.) -/
theorem divisor_popMonotone {d : ℕ → ℝ} (hd : ∀ k, 0 < d k) (hdm : Monotone d) {p p' : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i) {a a' : ι → ℕ} (ha : IsDivisor d p a) (ha' : IsDivisor d p' a')
    {i j : ι} (hgrow : p' j * p i < p' i * p j) : ¬ (a' i < a i ∧ a j < a' j) := by
  rintro ⟨hi, hj⟩
  have h1 := ha' i j (by omega)
  have h2 := ha j i (by omega)
  have m1 : d (a' i) ≤ d (a i - 1) := hdm (by omega)
  have m2 : d (a j) ≤ d (a' j - 1) := hdm (by omega)
  have k1 : p' i * d (a j) ≤ p' j * d (a i - 1) :=
    calc p' i * d (a j) ≤ p' i * d (a' j - 1) := mul_le_mul_of_nonneg_left m2 (hp' i)
      _ ≤ p' j * d (a' i) := h1
      _ ≤ p' j * d (a i - 1) := mul_le_mul_of_nonneg_left m1 (hp' j)
  have k2 : p' i * p j * d (a j) ≤ p' j * p i * d (a j) :=
    calc p' i * p j * d (a j) = p j * (p' i * d (a j)) := by ring
      _ ≤ p j * (p' j * d (a i - 1)) := mul_le_mul_of_nonneg_left k1 (hp j)
      _ = p' j * (p j * d (a i - 1)) := by ring
      _ ≤ p' j * (p i * d (a j)) := mul_le_mul_of_nonneg_left h2 (hp' j)
      _ = p' j * p i * d (a j) := by ring
  have := le_of_mul_le_mul_right k2 (hd (a j))
  linarith

/-- With no seats, every apportionment rule is a divisor apportionment: there is no last seat to compare. -/
theorem isDivisor_zero (d : ℕ → ℝ) (p : ι → ℝ) : IsDivisor d p (fun _ => 0) := by
  intro i j h
  simp at h

/-- **The divisor method seat by seat** (Huntington's sequential form). Giving one more seat to a region with the
highest claim `p k / d (a k)` keeps a divisor apportionment one. -/
theorem divisor_step [Fintype ι] [Nonempty ι] [DecidableEq ι] {d : ℕ → ℝ} (hd : ∀ k, 0 < d k)
    (hdm : Monotone d) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {a : ι → ℕ} (ha : IsDivisor d p a) :
    ∃ k, IsDivisor d p (Function.update a k (a k + 1)) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image univ (fun i => p i / d (a i)) univ_nonempty
  have hmax : ∀ i, p i * d (a k) ≤ p k * d (a i) := fun i => by
    have := hk i (mem_univ i)
    rwa [div_le_div_iff₀ (hd (a i)) (hd (a k))] at this
  refine ⟨k, fun i j hj => ?_⟩
  by_cases hjk : j = k
  · subst hjk
    rw [Function.update_self] at hj ⊢
    rw [show a j + 1 - 1 = a j by omega]
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      exact mul_le_mul_of_nonneg_left (hdm (by omega)) (hp i)
    · rw [Function.update_of_ne hij]
      exact hmax i
  · rw [Function.update_of_ne hjk] at hj ⊢
    by_cases hik : i = k
    · subst hik
      rw [Function.update_self]
      exact (ha i j hj).trans (mul_le_mul_of_nonneg_left (hdm (by omega)) (hp j))
    · rw [Function.update_of_ne hik]
      exact ha i j hj

/-- Adding a seat to one region adds one to the house. -/
theorem sum_update_succ [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (k : ι) :
    ∑ i, Function.update a k (a k + 1) i = ∑ i, a i + 1 := by
  have e : ∀ i, Function.update a k (a k + 1) i = a i + if i = k then 1 else 0 := fun i => by
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]

/-- **Divisor apportionments exist for every house size, and can be built seat by seat** (house monotonicity: no
Alabama paradox). For every divisor apportionment of `h` seats there is one of `h + 1` seats giving no region fewer
seats. -/
theorem divisor_house_monotone [Fintype ι] [Nonempty ι] [DecidableEq ι] {d : ℕ → ℝ} (hd : ∀ k, 0 < d k)
    (hdm : Monotone d) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {a : ι → ℕ} (ha : IsDivisor d p a) :
    ∃ a', IsDivisor d p a' ∧ ∑ i, a' i = ∑ i, a i + 1 ∧ ∀ i, a i ≤ a' i := by
  obtain ⟨k, hk⟩ := divisor_step hd hdm hp ha
  refine ⟨_, hk, sum_update_succ a k, fun i => ?_⟩
  by_cases h : i = k
  · subst h; simp
  · rw [Function.update_of_ne h]

/-- **Every house size has a divisor apportionment.** -/
theorem divisor_exists [Fintype ι] [Nonempty ι] [DecidableEq ι] {d : ℕ → ℝ} (hd : ∀ k, 0 < d k)
    (hdm : Monotone d) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (h : ℕ) : ∃ a, IsDivisor d p a ∧ ∑ i, a i = h := by
  induction h with
  | zero => exact ⟨fun _ => 0, isDivisor_zero d p, by simp⟩
  | succ h ih =>
    obtain ⟨a, ha, hs⟩ := ih
    obtain ⟨a', ha', hs', -⟩ := divisor_house_monotone hd hdm hp ha
    exact ⟨a', ha', by rw [hs', hs]⟩

/-- **Quota**: every region gets its exact share `h p i / Σ p` rounded down or up: its seats are within one of it. -/
def Quota [Fintype ι] (p : ι → ℝ) (h : ℕ) (a : ι → ℕ) : Prop :=
  ∀ i, |(a i : ℝ) - h * p i / ∑ j, p j| < 1

/-- **Hamilton's method (largest remainders)**: the seats add up to `h`, every region gets its share rounded down or up,
and a region rounded up never has a smaller remainder than a region rounded down. -/
def IsHamilton [Fintype ι] (p : ι → ℝ) (h : ℕ) (a : ι → ℕ) : Prop :=
  ∑ i, a i = h ∧ Quota p h a ∧
    ∀ i j, h * p i / ∑ k, p k < a i → (a j : ℝ) ≤ h * p j / ∑ k, p k →
      h * p j / ∑ k, p k - a j ≤ h * p i / ∑ k, p k - (a i - 1)

/-- Hamilton's method satisfies quota, by construction. -/
theorem IsHamilton.quota [Fintype ι] {p : ι → ℝ} {h : ℕ} {a : ι → ℕ} (ha : IsHamilton p h a) : Quota p h a :=
  ha.2.1

/-- The divisors of Jefferson–D'Hondt: `k + 1`. -/
def dhondt (k : ℕ) : ℝ := k + 1

/-- The divisors of Webster–Sainte-Laguë: `k + 1/2`. -/
noncomputable def webster (k : ℕ) : ℝ := k + 1 / 2

/-- D'Hondt's divisors are positive and increasing. -/
theorem dhondt_pos (k : ℕ) : 0 < dhondt k := by unfold dhondt; positivity

/-- D'Hondt's divisors increase. -/
theorem dhondt_mono : Monotone dhondt := fun x y h => by
  unfold dhondt
  have : (x : ℝ) ≤ y := by exact_mod_cast h
  linarith

/-- Webster's divisors are positive. -/
theorem webster_pos (k : ℕ) : 0 < webster k := by unfold webster; positivity

/-- Webster's divisors increase. -/
theorem webster_mono : Monotone webster := fun x y h => by
  unfold webster
  have : (x : ℝ) ≤ y := by exact_mod_cast h
  linarith

/-- The cast of `n - 1` for `n ≥ 1`. -/
theorem cast_pred {n : ℕ} (h : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) = n - 1 := by
  rw [Nat.cast_sub h, Nat.cast_one]

end Apportionment

/-! ### Worked cases: every method gives up one of the two -/

/-- Four regions of populations 7, 1, 1 and 1. -/
def pD : Fin 4 → ℝ := ![7, 1, 1, 1]

/-- **D'Hondt breaks quota.** With populations 7, 1, 1, 1 and five seats, the only D'Hondt apportionment gives all five
seats to the large region, whose exact share is 3.5: more than its share rounded up. -/
theorem dhondt_breaks_quota {a : Fin 4 → ℕ} (ha : IsDivisor dhondt pD a) (hs : ∑ i, a i = 5) :
    a = ![5, 0, 0, 0] ∧ ¬ Quota pD 5 a := by
  rw [Fin.sum_univ_four] at hs
  have small : ∀ j : Fin 4, j ≠ 0 → a j = 0 := by
    intro j hj
    by_contra hne
    have h1 : 1 ≤ a j := by omega
    have h := ha 0 j h1
    have hpj : pD j = 1 := by fin_cases j <;> simp_all [pD]
    rw [hpj] at h
    simp only [pD, dhondt, Matrix.cons_val_zero, cast_pred h1] at h
    have h' : 7 * a j ≤ a 0 + 1 := by
      have : (7 : ℝ) * a j ≤ a 0 + 1 := by linarith
      exact_mod_cast this
    have : a 0 ≤ 5 := by omega
    omega
  have e1 := small 1 (by decide)
  have e2 := small 2 (by decide)
  have e3 := small 3 (by decide)
  have e0 : a 0 = 5 := by omega
  have ha5 : a = ![5, 0, 0, 0] := by
    funext i
    fin_cases i <;> simp [e0, e1, e2, e3]
  refine ⟨ha5, fun hq => ?_⟩
  have h0 := hq 0
  rw [ha5] at h0
  simp only [pD, Fin.sum_univ_four] at h0
  norm_num [abs_lt] at h0

/-- Four regions of populations 1, 1, 6 and 1. -/
def pW : Fin 4 → ℝ := ![1, 1, 6, 1]

/-- **Webster breaks quota too.** With populations 1, 1, 6, 1 and six seats, the only Webster–Sainte-Laguë
apportionment gives the large region three seats, while its exact share is four. -/
theorem webster_breaks_quota {a : Fin 4 → ℕ} (ha : IsDivisor webster pW a) (hs : ∑ i, a i = 6) :
    a = ![1, 1, 3, 1] ∧ ¬ Quota pW 6 a := by
  rw [Fin.sum_univ_four] at hs
  have hp : ∀ j : Fin 4, j ≠ 2 → pW j = 1 := by intro j hj; fin_cases j <;> simp_all [pW]
  have hp2 : pW 2 = 6 := by simp [pW]
  have big : ∀ j : Fin 4, j ≠ 2 → 1 ≤ a j → 12 * a j ≤ 2 * a 2 + 7 := by
    intro j hj h1
    have h := ha 2 j h1
    rw [hp j hj, hp2] at h
    simp only [webster, cast_pred h1] at h
    have : (12 : ℝ) * a j ≤ 2 * a 2 + 7 := by linarith
    exact_mod_cast this
  have small : ∀ i : Fin 4, i ≠ 2 → 1 ≤ a 2 → 2 * a 2 ≤ 12 * a i + 7 := by
    intro i hi h1
    have h := ha i 2 h1
    rw [hp i hi, hp2] at h
    simp only [webster, cast_pred h1] at h
    have : (2 : ℝ) * a 2 ≤ 12 * a i + 7 := by linarith
    exact_mod_cast this
  have b0 := big 0 (by decide)
  have b1 := big 1 (by decide)
  have b3 := big 3 (by decide)
  have s0 := small 0 (by decide)
  have s1 := small 1 (by decide)
  have s3 := small 3 (by decide)
  have e0 : a 0 = 1 := by omega
  have e1 : a 1 = 1 := by omega
  have e3 : a 3 = 1 := by omega
  have e2 : a 2 = 3 := by omega
  have ha3 : a = ![1, 1, 3, 1] := by
    funext i
    fin_cases i <;> simp [e0, e1, e2, e3]
  refine ⟨ha3, fun hq => ?_⟩
  have h2 := hq 2
  rw [ha3] at h2
  simp only [pW, Fin.sum_univ_four] at h2
  norm_num [abs_lt] at h2

/-- Three regions of populations 6, 2 and 11. -/
def pH : Fin 3 → ℝ := ![6, 2, 11]

/-- The same three regions at the next census: populations 7, 2 and 18. -/
def pH' : Fin 3 → ℝ := ![7, 2, 18]

/-- The populations of `pH` add up to 19. -/
theorem pH_sum : ∑ k, pH k = 19 := by
  simp only [pH, Fin.sum_univ_three]
  norm_num

/-- The populations of `pH'` add up to 27. -/
theorem pH'_sum : ∑ k, pH' k = 27 := by
  simp only [pH', Fin.sum_univ_three]
  norm_num

/-- **Hamilton's apportionment of five seats to the populations 6, 2, 11** is two, none and three. -/
theorem hamilton_pH {a : Fin 3 → ℕ} (ha : IsHamilton pH 5 a) : a = ![2, 0, 3] := by
  obtain ⟨hs, hq, hr⟩ := ha
  rw [Fin.sum_univ_three] at hs
  have q0 := abs_lt.1 (hq 0)
  have q1 := abs_lt.1 (hq 1)
  have q2 := abs_lt.1 (hq 2)
  rw [pH_sum] at q0 q1 q2 hr
  simp only [pH] at q0 q1 q2
  norm_num at q0 q1 q2
  have l0 : 0 < a 0 := by
    have : (0 : ℝ) < a 0 := by linarith
    exact_mod_cast this
  have u0 : a 0 < 3 := by
    have : (a 0 : ℝ) < 3 := by linarith
    exact_mod_cast this
  have u1 : a 1 < 2 := by
    have : (a 1 : ℝ) < 2 := by linarith
    exact_mod_cast this
  have l2 : 1 < a 2 := by
    have : (1 : ℝ) < a 2 := by linarith
    exact_mod_cast this
  have u2 : a 2 < 4 := by
    have : (a 2 : ℝ) < 4 := by linarith
    exact_mod_cast this
  have e1 : a 1 = 0 := by
    by_contra h1
    have e1 : a 1 = 1 := by omega
    rcases (by omega : a 0 = 1 ∨ a 0 = 2) with e0 | e0
    · have h := hr 1 0 (by rw [e1]; norm_num [pH]) (by rw [e0]; norm_num [pH])
      rw [e0, e1] at h
      norm_num [pH] at h
    · have e2 : a 2 = 2 := by omega
      have h := hr 1 2 (by rw [e1]; norm_num [pH]) (by rw [e2]; norm_num [pH])
      rw [e1, e2] at h
      norm_num [pH] at h
  have e0 : a 0 = 2 := by omega
  have e2 : a 2 = 3 := by omega
  funext i
  fin_cases i <;> simp [e0, e1, e2]

/-- **Hamilton's apportionment of five seats to the populations 7, 2, 18** is one, one and three. -/
theorem hamilton_pH' {a : Fin 3 → ℕ} (ha : IsHamilton pH' 5 a) : a = ![1, 1, 3] := by
  obtain ⟨hs, hq, hr⟩ := ha
  rw [Fin.sum_univ_three] at hs
  have q0 := abs_lt.1 (hq 0)
  have q1 := abs_lt.1 (hq 1)
  have q2 := abs_lt.1 (hq 2)
  rw [pH'_sum] at q0 q1 q2 hr
  simp only [pH'] at q0 q1 q2
  norm_num at q0 q1 q2
  have l0 : 0 < a 0 := by
    have : (0 : ℝ) < a 0 := by linarith
    exact_mod_cast this
  have u0 : a 0 < 3 := by
    have : (a 0 : ℝ) < 3 := by linarith
    exact_mod_cast this
  have u1 : a 1 < 2 := by
    have : (a 1 : ℝ) < 2 := by linarith
    exact_mod_cast this
  have l2 : 2 < a 2 := by
    have : (2 : ℝ) < a 2 := by linarith
    exact_mod_cast this
  have u2 : a 2 < 5 := by
    have : (a 2 : ℝ) < 5 := by linarith
    exact_mod_cast this
  have e1 : a 1 = 1 := by
    by_contra h1
    have e1 : a 1 = 0 := by omega
    rcases (by omega : a 0 = 2 ∨ a 0 = 1) with e0 | e0
    · have h := hr 0 1 (by rw [e0]; norm_num [pH']) (by rw [e1]; norm_num [pH'])
      rw [e0, e1] at h
      norm_num [pH'] at h
    · have e2 : a 2 = 4 := by omega
      have h := hr 2 1 (by rw [e2]; norm_num [pH']) (by rw [e1]; norm_num [pH'])
      rw [e1, e2] at h
      norm_num [pH'] at h
  have e0 : a 0 = 1 := by omega
  have e2 : a 2 = 3 := by omega
  funext i
  fin_cases i <;> simp [e0, e1, e2]

/-- **Hamilton's method has the population paradox** (Balinski–Young). From one census to the next, region `0` grows
(6 to 7) and region `1` does not (2 to 2), so region `0` grows relative to region `1`; yet Hamilton's method, which
satisfies quota (`IsHamilton.quota`), takes a seat from region `0` and gives one to region `1`. A divisor method never
does (`divisor_popMonotone`). -/
theorem hamilton_paradox {a a' : Fin 3 → ℕ} (ha : IsHamilton pH 5 a) (ha' : IsHamilton pH' 5 a') :
    pH' 1 * pH 0 < pH' 0 * pH 1 ∧ a' 0 < a 0 ∧ a 1 < a' 1 := by
  rw [hamilton_pH ha, hamilton_pH' ha']
  refine ⟨by norm_num [pH, pH'], by decide, by decide⟩

/-- **Quota and population monotonicity cannot both be had, in the worked cases** (Balinski–Young). The method that
satisfies quota (Hamilton's) has the population paradox (`hamilton_paradox`); the methods without it (D'Hondt,
Webster) break quota (`dhondt_breaks_quota`, `webster_breaks_quota`). The general theorem (no method satisfies both,
for four or more regions) is Balinski and Young's (1982) and is not proved here. -/
theorem quota_or_monotone :
    (∀ a a' : Fin 3 → ℕ, IsHamilton pH 5 a → IsHamilton pH' 5 a' → a' 0 < a 0 ∧ a 1 < a' 1) ∧
    (∀ a : Fin 4 → ℕ, IsDivisor webster pW a → ∑ i, a i = 6 → ¬ Quota pW 6 a) :=
  ⟨fun _ _ ha ha' => (hamilton_paradox ha ha').2, fun _ ha hs => (webster_breaks_quota ha hs).2⟩

/-! ## 5. Councils of polities, colonies and cyber polities: Penrose's square-root rule (002.46, 008.06) -/

/-- **The chance that one voter decides its polity's vote**: with `2m + 1` voters, each favouring a measure with chance
one half independently of the others, the chance that the other `2m` split evenly, `C(2m, m) / 4^m`. -/
noncomputable def psi (m : ℕ) : ℝ := (Nat.centralBinom m : ℝ) / 4 ^ m

/-- **The decisive chance is Rae–Taylor's gain** (`Majority.winChance_eq`): in a polity of `2m + 1` voters deciding by
simple majority, a voter gets its way with chance `1/2 + psi m / 2`; `psi m` is twice what its own vote adds. -/
theorem decisive_eq {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (hn : Fintype.card V = 2 * m + 1) (i : V) :
    2 * (Majority.winChance i (m + 1) - 1 / 2) = psi m := by
  rw [Majority.winChance_eq, hn]
  have hg : Majority.gain (2 * m + 1 - 1) (m + 1) = Nat.centralBinom m := by
    simp [Majority.gain, Nat.centralBinom_eq_two_mul_choose]
  rw [hg, psi, pow_succ, pow_mul]
  norm_num
  ring

/-- One voter decides alone. -/
theorem psi_zero : psi 0 = 1 := by simp [psi]

/-- The decisive chance is positive. -/
theorem psi_pos (m : ℕ) : 0 < psi m := by
  unfold psi
  have := Nat.centralBinom_pos m
  positivity

/-- **The decisive chance, polity size by polity size**: adding two voters multiplies it by `(2m + 1)/(2m + 2)`. -/
theorem psi_succ (m : ℕ) : psi (m + 1) = psi m * (2 * m + 1) / (2 * m + 2) := by
  have h : ((m : ℝ) + 1) * (Nat.centralBinom (m + 1) : ℝ) = 2 * (2 * m + 1) * Nat.centralBinom m := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hcb : (Nat.centralBinom (m + 1) : ℝ) = 2 * (2 * m + 1) * Nat.centralBinom m / (m + 1) := by
    rw [eq_div_iff hm.ne']
    linarith
  unfold psi
  rw [hcb, pow_succ]
  field_simp
  ring

/-- **A voter of a larger polity is less likely to decide its vote** (strictly). -/
theorem psi_strictAnti : StrictAnti psi := by
  refine strictAnti_nat_of_succ_lt fun m => ?_
  rw [psi_succ]
  have h := psi_pos m
  have hd : (0 : ℝ) < 2 * m + 2 := by positivity
  rw [div_lt_iff₀ hd]
  nlinarith

/-- **The square-root law, upper bound**: `psi m ≤ 1 / √(3m + 1)`. -/
theorem psi_sq_le (m : ℕ) : psi m ^ 2 * (3 * m + 1) ≤ 1 := by
  induction m with
  | zero => simp [psi_zero]
  | succ m ih =>
    rw [psi_succ]
    have hd : (0 : ℝ) < 2 * m + 2 := by positivity
    have hX : 0 ≤ psi m ^ 2 := sq_nonneg _
    have hm : (0 : ℝ) ≤ m := by positivity
    have key : (2 * (m : ℝ) + 1) ^ 2 * (3 * m + 4) ≤ (3 * m + 1) * (2 * m + 2) ^ 2 := by nlinarith
    have e : (psi m * (2 * m + 1) / (2 * m + 2)) ^ 2 * (3 * ((m + 1 : ℕ) : ℝ) + 1) =
        psi m ^ 2 * ((2 * m + 1) ^ 2 * (3 * m + 4)) / (2 * m + 2) ^ 2 := by
      push_cast
      field_simp
      ring
    rw [e, div_le_one (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left key hX, mul_le_mul_of_nonneg_right ih (sq_nonneg (2 * (m : ℝ) + 2))]

/-- **The square-root law, lower bound**: `psi m ≥ 1 / (2 √m)` for `m ≥ 1`. -/
theorem psi_sq_ge {m : ℕ} (hm : 1 ≤ m) : 1 ≤ psi m ^ 2 * (4 * m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [show (1 : ℕ) = 0 + 1 from rfl, psi_succ, psi_zero]
    norm_num
  | succ m hm ih =>
    rw [psi_succ]
    have hd : (0 : ℝ) < 2 * m + 2 := by positivity
    have hX : 0 ≤ psi m ^ 2 := sq_nonneg _
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have e : (psi m * (2 * m + 1) / (2 * m + 2)) ^ 2 * (4 * ((m + 1 : ℕ) : ℝ)) =
        psi m ^ 2 * (4 * m) * ((2 * m + 1) ^ 2 / (4 * m * (m + 1))) := by
      push_cast
      field_simp
      ring
    rw [e]
    have hr : 1 ≤ (2 * (m : ℝ) + 1) ^ 2 / (4 * m * (m + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ psi m ^ 2 * (4 * m) * ((2 * m + 1) ^ 2 / (4 * m * (m + 1))) :=
        mul_le_mul ih hr zero_le_one (by positivity)

/-- **A polity's voters, together, decide more as it grows**: `(2m + 1) · psi m` rises strictly with `m` (it grows like
`√n`). -/
theorem size_psi_strictMono : StrictMono fun m : ℕ => (2 * (m : ℝ) + 1) * psi m := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  show (2 * (m : ℝ) + 1) * psi m < (2 * ((m + 1 : ℕ) : ℝ) + 1) * psi (m + 1)
  rw [psi_succ]
  have h := psi_pos m
  have hd : (0 : ℝ) < 2 * m + 2 := by positivity
  push_cast
  rw [show (2 * ((m : ℝ) + 1) + 1) * (psi m * (2 * m + 1) / (2 * m + 2)) =
    (2 * m + 3) * (2 * m + 1) * psi m / (2 * m + 2) by ring, lt_div_iff₀ hd]
  nlinarith

/-- **The decisive chance through Stirling's formula**: for `m ≥ 1`, `√m · psi m = s(2m) / s(m)²`, where `s` is
Stirling's sequence `n! / (√(2n) (n/e)^n)`. -/
theorem sqrt_mul_psi {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt m * psi m = Stirling.stirlingSeq (2 * m) / Stirling.stirlingSeq m ^ 2 := by
  have hf : ((2 * m).factorial : ℝ) = Nat.centralBinom m * (m.factorial : ℝ) ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
    rw [← h]
    push_cast
    ring
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hs4 : Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) = 2 * Real.sqrt m := by
    rw [show (2 * ((2 * m : ℕ) : ℝ)) = 2 ^ 2 * m by push_cast; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt (2 * (m : ℝ)) ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
  have hsm : Real.sqrt (m : ℝ) ^ 2 = m := Real.sq_sqrt hm0.le
  have hsq : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm0
  have hpow : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) = 4 ^ m * (((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by
    have h4 : (4 : ℝ) ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
    push_cast
    rw [h4, show (2 * (m : ℝ)) / Real.exp 1 = 2 * ((m : ℝ) / Real.exp 1) by ring]
    ring
  unfold psi Stirling.stirlingSeq
  rw [hf, hs4, hpow]
  set y := ((m : ℝ) / Real.exp 1) ^ m with hy
  have hy0 : 0 < y := by positivity
  rw [div_pow, mul_pow, hs2]
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hmt : (m : ℝ) = Real.sqrt m ^ 2 := hsm.symm
  generalize Real.sqrt (m : ℝ) = t at hmt hsq ⊢
  rw [hmt]
  field_simp

/-- **Penrose's square-root law, exactly** (Stirling): `√m · psi m → 1/√π`. A voter in a polity of `n = 2m + 1` voters
decides its polity's vote with chance about `√(2 / (π n))`. -/
theorem psi_sqrt_tendsto :
    Filter.Tendsto (fun m : ℕ => Real.sqrt m * psi m) Filter.atTop (nhds (1 / Real.sqrt Real.pi)) := by
  have h2 : Filter.Tendsto (fun m : ℕ => 2 * m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩
  have hA : Filter.Tendsto (fun m : ℕ => Stirling.stirlingSeq (2 * m)) Filter.atTop (nhds (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp h2
  have hB : Filter.Tendsto (fun m : ℕ => Stirling.stirlingSeq m ^ 2) Filter.atTop
      (nhds (Real.sqrt Real.pi ^ 2)) := Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2
  have hpi : Real.sqrt Real.pi ^ 2 ≠ 0 := by positivity
  have hQ := hA.div hB hpi
  have e : Real.sqrt Real.pi / Real.sqrt Real.pi ^ 2 = 1 / Real.sqrt Real.pi := by
    have : Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp
  rw [e] at hQ
  refine hQ.congr' (Filter.eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
  exact (sqrt_mul_psi hm).symm

/-- **A council of polities.** Polity `k` has `2 m k + 1` voters, each favouring a measure with chance one half,
independently of all others; its delegate votes as its polity's majority. `beta k > 0` is the chance that the
delegate is pivotal in the council (its Banzhaf power), the other delegates voting as their polities do. -/
structure Council (K : Type*) where
  /-- Polity `k` has `2 m k + 1` voters. -/
  m : K → ℕ
  /-- The delegate's chance of being pivotal in the council. -/
  beta : K → ℝ
  beta_pos : ∀ k, 0 < beta k

namespace Council

variable {K : Type*} (Q : Council K)

/-- **A voter's power in the two tiers**: under independence (Penrose's premise) a voter decides the council's vote
exactly when it decides its polity's vote and its delegate is pivotal, two independent events. -/
noncomputable def power (k : K) : ℝ := psi (Q.m k) * Q.beta k

/-- Every voter has some power. -/
theorem power_pos (k : K) : 0 < Q.power k := mul_pos (psi_pos _) (Q.beta_pos k)

/-- **Penrose's rule** (002.46; equal rights in the vote, Article 8): every voter of every polity has the same power
exactly when each delegate's pivotal chance is inversely proportional to its voters' decisive chance,
`beta k = c / psi (m k)`. -/
theorem equal_power_iff [Nonempty K] :
    (∀ k k', Q.power k = Q.power k') ↔ ∃ c, 0 < c ∧ ∀ k, Q.beta k = c / psi (Q.m k) := by
  constructor
  · intro h
    obtain ⟨k₀⟩ := ‹Nonempty K›
    refine ⟨Q.power k₀, Q.power_pos k₀, fun k => ?_⟩
    rw [← h k k₀, power, eq_div_iff (psi_pos _).ne']
    ring
  · rintro ⟨c, -, hc⟩ k k'
    simp only [power, hc]
    rw [mul_div_cancel₀ _ (psi_pos _).ne', mul_div_cancel₀ _ (psi_pos _).ne']

/-- **The square-root law** (Penrose 1946): under Penrose's rule a delegate's pivotal chance squared lies between
`c² (3m + 1)` and `4 c² m` (for `m ≥ 1`); with `n = 2m + 1` voters, between `c² (3n - 1)/2` and `2 c² (n - 1)`. The
delegate's power is proportional to the square root of its polity's population, within these bounds. -/
theorem penrose_sq_bounds {c : ℝ} (hc : ∀ k, Q.beta k = c / psi (Q.m k)) (k : K) :
    c ^ 2 * (3 * Q.m k + 1) ≤ Q.beta k ^ 2 ∧ (1 ≤ Q.m k → Q.beta k ^ 2 ≤ c ^ 2 * (4 * Q.m k)) := by
  have hp := psi_pos (Q.m k)
  have e : Q.beta k ^ 2 = c ^ 2 / psi (Q.m k) ^ 2 := by rw [hc, div_pow]
  rw [e]
  refine ⟨?_, fun hm => ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [psi_sq_le (Q.m k), sq_nonneg c]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [psi_sq_ge hm, sq_nonneg c]

/-- **One vote per polity over-weights the small** (002.46): if every delegate is equally likely to be pivotal, a
voter of a smaller polity has strictly more power than a voter of a larger one. -/
theorem equal_votes_favour_small {b : ℝ} (hb : ∀ k, Q.beta k = b) {k k' : K} (h : Q.m k < Q.m k') :
    Q.power k' < Q.power k := by
  simp only [power, hb]
  exact mul_lt_mul_of_pos_right (psi_strictAnti h) (by rw [← hb k]; exact Q.beta_pos k)

/-- **Power proportional to population over-weights the large** (002.46): if each delegate's pivotal chance is
proportional to its polity's population, a voter of a larger polity has strictly more power than a voter of a smaller
one. -/
theorem proportional_favours_large {c : ℝ} (hc : 0 < c) (hb : ∀ k, Q.beta k = c * (2 * Q.m k + 1)) {k k' : K}
    (h : Q.m k < Q.m k') : Q.power k < Q.power k' := by
  simp only [power, hb]
  have := size_psi_strictMono h
  simp only at this
  nlinarith

end Council

/-- The decisive chance in a polity of nine voters (`m = 4`): `35/128`. -/
theorem psi_four : psi 4 = 35 / 128 := by
  have h1 := psi_succ 0
  have h2 := psi_succ 1
  have h3 := psi_succ 2
  have h4 := psi_succ 3
  rw [psi_zero] at h1
  norm_num at h1 h2 h3 h4
  rw [h4, h3, h2, h1]
  norm_num

/-- A council of a polity of one voter (`m = 0`) and a polity of nine (`m = 4`), with Penrose's pivotal chances
`c / psi m`. -/
noncomputable def council19 (c : ℝ) (hc : 0 < c) : Council (Fin 2) where
  m := ![0, 4]
  beta k := c / psi (![0, 4] k)
  beta_pos _ := div_pos hc (psi_pos _)

/-- **Penrose's rule in a worked case** (002.46). In `council19` every voter has the same power, and the large polity's
delegate is pivotal `128/35` (about 3.66) times as often as the small one's: close to `√9 = 3`, nowhere near `9`
(power proportional to population) or `1` (one vote per polity). -/
theorem penrose_example {c : ℝ} (hc : 0 < c) :
    (council19 c hc).power 0 = (council19 c hc).power 1 ∧
      (council19 c hc).beta 1 / (council19 c hc).beta 0 = 128 / 35 := by
  have h0 := (psi_pos 0).ne'
  have h4 := (psi_pos 4).ne'
  refine ⟨?_, ?_⟩
  · simp only [Council.power, council19, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h4]
  · simp only [council19, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [psi_four, psi_zero]
    field_simp

/-- Three polities voting as blocs: populations 9, 4 and 4. -/
noncomputable def nB : Fin 3 → ℝ := ![9, 4, 4]

/-- Square-root weights for them: 3, 2 and 2. -/
noncomputable def sB : Fin 3 → ℝ := ![3, 2, 2]

/-- **Correlated voters: the square-root rule fails, proportional weights return** (002.46). If each polity's voters
vote alike (a bloc), the council weighted by population decides as the whole population would
(`assembly_isMajority`), while square-root weights let the two small polities (8 voters) outvote the large one
(9 voters). -/
theorem bloc_flips : assembly sB {1, 2} = true ∧ assembly nB {1, 2} = false := by
  have e1 : ({1, 2}ᶜ ∩ univ : Finset (Fin 3)) = {0} := by decide
  have e2 : ({1, 2} ∩ univ : Finset (Fin 3)) = {1, 2} := by decide
  simp only [assembly, majorityOn, sB, nB, e1, e2]
  norm_num [Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide)]

/-- **Under correlation, square-root weights are strictly worse behind the veil**: with blocs, under any prior giving
the profile "the two small polities in favour" a positive chance, every chooser who values getting its way strictly
prefers weights proportional to population. -/
theorem bloc_sqrt_worse {μ : Finset (Fin 3) → ℝ} (hμ : ∀ S, 0 ≤ μ S) (hS : 0 < μ {1, 2}) {φ : ℝ → ℝ}
    (h01 : φ 0 < φ 1) :
    Majority.veilValue nB μ φ (assembly sB) < Majority.veilValue nB μ φ (assembly nB) := by
  have hg : Majority.IsMajority nB (assembly nB) := assembly_isMajority one_pos fun p => (one_mul _).symm
  have e : ({1, 2} : Finset (Fin 3))ᶜ = {0} := by decide
  refine veilValue_lt hg hμ h01 hS ?_ ?_
  · rw [e]
    norm_num [nB, Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide)]
  · rw [bloc_flips.1, bloc_flips.2]
    decide

/-! ## 6. Questions of common interest: referendums, representation, compulsory voting (002.47, 002.49) -/

section CommonValue

variable {W : World} {C : Contract W}

/-- **A referendum beats representation where voters are competent and representatives may be bad** (002.47; every
chooser weakly, the utilitarian strictly). The referendum is decided by `2m + 1` voters each right with chance
`q ≥ 1/2`, independently (the jury theorem: right with chance `Majority.jury q m`); the representative is right with
chance `c ≤ q` when good and wrong when bad, bad with chance `β > 0` (G). If the error chances of the two laws are
these (`hE`, `hE'`), the referendum is superior. -/
theorem referendum_superior {lR lA : C.Law} (E E' : Concentration.Exposure C) {g w : ℝ} (hR : E.Gives lR g w)
    (hA : E'.Gives lA g w) {q c β : ℝ} {m : ℕ} (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c) (hcq : c ≤ q)
    (hβ : 0 < β) (hE : E.p = 1 - Majority.jury q m) (hE' : E'.p = 1 - (1 - β) * c) (hwg : w < g) :
    C.Superior lR lA := by
  refine superior_of_error_lt E E' hR hA ?_ hwg le_rfl le_rfl
  have hj := Majority.jury_ge hq hq1 m
  rw [hE, hE']
  nlinarith

/-- **A referendum on the representatives' own stake** (002.47; every chooser weakly, the utilitarian strictly). On a
question in which the representatives have a stake of their own (the electoral law, their pay, their terms), a
self-interested representative decides against the voters; it is self-interested with chance above one half (I2), so
`β > 1/2`, and it is right with chance at most `(1 - β) c < 1/2`. A referendum of voters each right with chance
`q ≥ 1/2` is then superior, however small the electorate. -/
theorem referendum_on_own_stake {lR lA : C.Law} (E E' : Concentration.Exposure C) {g w : ℝ}
    (hR : E.Gives lR g w) (hA : E'.Gives lA g w) {q c β : ℝ} {m : ℕ} (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1)
    (hc0 : 0 ≤ c) (hc : c ≤ 1) (hβ : 1 / 2 < β) (hE : E.p = 1 - Majority.jury q m)
    (hE' : E'.p = 1 - (1 - β) * c) (hwg : w < g) : C.Superior lR lA := by
  refine superior_of_error_lt E E' hR hA ?_ hwg le_rfl le_rfl
  have hj := Majority.jury_ge hq hq1 m
  have hlt : (1 - β) * c < 1 / 2 := by
    by_cases h : 0 ≤ 1 - β
    · have := mul_le_mul_of_nonneg_left hc h
      linarith
    · have := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.1 h)) hc0
      linarith
  rw [hE, hE']
  linarith

/-- **Representation beats a referendum on questions where voters are less competent than a coin** (002.47; every
chooser weakly, the utilitarian strictly). If each voter is right with chance `q < 1/2`, a majority of `2m + 1` is
right with chance at most `q` (`Majority.jury_strictAnti`), while a representative right with chance above one half
(an expert who is good with chance above one half, as G3 gives) does better. -/
theorem representation_superior {lR lA : C.Law} (E E' : Concentration.Exposure C) {g w : ℝ} (hR : E.Gives lR g w)
    (hA : E'.Gives lA g w) {q r : ℝ} {m : ℕ} (hq0 : 0 < q) (hq : q < 1 / 2) (hr : 1 / 2 < r)
    (hE : E.p = 1 - Majority.jury q m) (hE' : E'.p = 1 - r) (hwg : w < g) : C.Superior lA lR := by
  refine superior_of_error_lt E' E hA hR ?_ hwg le_rfl le_rfl
  have hj : Majority.jury q m ≤ q := by
    have := (Majority.jury_strictAnti hq0 hq).antitone (Nat.zero_le m)
    rwa [Majority.jury_zero] at this
  rw [hE, hE']
  linarith

/-- **The cost of a referendum, for the utilitarian** (002.47). If a referendum lowers the chance of a wrong decision
from `pA` to `pR` but costs every being `κ` (informing itself, holding the vote), the utilitarian prefers it exactly
when the accuracy it adds, times what is at stake, exceeds the cost: `(pA - pR)(g - w) > κ`. -/
theorem referendum_cost_iff {pR pA g w κ : ℝ} :
    Concentration.lv id pA g w < Concentration.lv id pR (g - κ) (w - κ) ↔ κ < (pA - pR) * (g - w) := by
  simp only [Concentration.lv, id]
  constructor <;> intro h <;> nlinarith

/-- **A referendum is bound by the contract like any law** (002.47; Article 61). A measure adopted by referendum to
which some feasible law meeting the priority rules is Pareto-better is not among the laws step 6 can pick, whatever majority
votes for it (`Contract.not_mem_decision_of_better`). -/
theorem referendum_bound {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {task : C.Task} {j : C.Level}
    {E : Finset W.Being} {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hRl : l' ∈ C.PaternalismRules I.toLiberties bySurrender irreversible) (hpb : C.ParetoBetter l' l) :
    l ∉ C.Decision I t bySurrender irreversible task j E :=
  Contract.not_mem_decision_of_better hl' hRl hpb

end CommonValue

/-- **Accuracy when two more voters are made to vote**: `2m + 1` voters vote of their own accord, each right with
chance `p`; two more, who would have abstained, are each right with chance `q`; all independently. A majority of the
`2m + 3` is right if both newcomers are right and at least `m` of the others, or one and `m + 1`, or none and
`m + 2`. -/
noncomputable def accForced (p q : ℝ) (m : ℕ) : ℝ :=
  q ^ 2 * Majority.tail p (2 * m + 1) m + 2 * q * (1 - q) * Majority.tail p (2 * m + 1) (m + 1) +
    (1 - q) ^ 2 * Majority.tail p (2 * m + 1) (m + 2)

/-- **The compulsory-voting identity** (002.49). Forcing two abstainers of competence `q` to vote changes the chance of
a right majority by `C(2m+1, m) p^m (1-p)^m (q² (1 - p) - (1 - q)² p)`. (With `q = p` this is the jury identity,
`Majority.jury_succ_sub`.) -/
theorem forced_sub (p q : ℝ) (m : ℕ) :
    accForced p q m - Majority.jury p m =
      ((2 * m + 1).choose m : ℝ) * p ^ m * (1 - p) ^ m * (q ^ 2 * (1 - p) - (1 - q) ^ 2 * p) := by
  have hA := Majority.tail_sub_succ p (2 * m + 1) m
  have hB := Majority.tail_sub_succ p (2 * m + 1) (m + 1)
  have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := Nat.choose_symm_half m
  unfold accForced Majority.jury
  unfold Majority.point at hA hB
  rw [show 2 * m + 1 - m = m + 1 by omega] at hA
  rw [show 2 * m + 1 - (m + 1) = m by omega, hsym] at hB
  rw [show Majority.tail p (2 * m + 1) m = Majority.tail p (2 * m + 1) (m + 1) +
      ((2 * m + 1).choose m : ℝ) * p ^ m * (1 - p) ^ (m + 1) by linarith,
    show Majority.tail p (2 * m + 1) (m + 2) = Majority.tail p (2 * m + 1) (m + 1) -
      ((2 * m + 1).choose m : ℝ) * p ^ (m + 1) * (1 - p) ^ m by linarith]
  ring

/-- **When compulsion helps** (002.49): for voters of competence `0 < p < 1`, forcing two abstainers of competence `q`
to vote raises the chance of a right majority exactly when their odds, squared, beat the voters' odds:
`q² (1 - p) > (1 - q)² p`. -/
theorem forced_raises_iff {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    Majority.jury p m < accForced p q m ↔ (1 - q) ^ 2 * p < q ^ 2 * (1 - p) := by
  have hpos : 0 < ((2 * m + 1).choose m : ℝ) * p ^ m * (1 - p) ^ m := by
    have := Nat.choose_pos (show m ≤ 2 * m + 1 by omega)
    have h1 : (0 : ℝ) < 1 - p := by linarith
    positivity
  have h := forced_sub p q m
  constructor
  · intro hlt
    by_contra hc
    have : ((2 * m + 1).choose m : ℝ) * p ^ m * (1 - p) ^ m * (q ^ 2 * (1 - p) - (1 - q) ^ 2 * p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith [not_lt.1 hc])
    linarith
  · intro hlt
    have := mul_pos hpos (sub_pos.2 hlt)
    linarith

/-- **Forcing the uninformed to vote lowers accuracy** (002.49). Where the voters are competent (`1/2 < p < 1`) and the
abstainers no better than a coin (`q ≤ 1/2`), a majority is right less often with them than without them. -/
theorem forced_uninformed_lowers {p q : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hq : q ≤ 1 / 2)
    (m : ℕ) : accForced p q m < Majority.jury p m := by
  have hpos : 0 < ((2 * m + 1).choose m : ℝ) * p ^ m * (1 - p) ^ m := by
    have := Nat.choose_pos (show m ≤ 2 * m + 1 by omega)
    have h1 : (0 : ℝ) < 1 - p := by linarith
    have h2 : (0 : ℝ) < p := by linarith
    positivity
  have hneg : q ^ 2 * (1 - p) - (1 - q) ^ 2 * p < 0 := by
    have h1 : q ^ 2 ≤ (1 - q) ^ 2 := by nlinarith
    have h2 : 0 < (1 - q) ^ 2 := by nlinarith
    nlinarith
  have h := forced_sub p q m
  have := mul_neg_of_pos_of_neg hpos hneg
  linarith

/-- **Even competent abstainers may not help** (002.49): forcing two abstainers as competent as the voters helps (the
jury theorem), but an abstainer only a little better than a coin does not when the voters are very competent. With
voters right with chance `9/10`, two abstainers right with chance `3/5` lower the chance of a right majority. -/
theorem forced_slightly_informed_lowers (m : ℕ) : accForced (9 / 10) (3 / 5) m < Majority.jury (9 / 10) m := by
  have hpos : 0 < ((2 * m + 1).choose m : ℝ) * (9 / 10) ^ m * (1 - 9 / 10) ^ m := by
    have := Nat.choose_pos (show m ≤ 2 * m + 1 by omega)
    positivity
  have h := forced_sub (9 / 10) (3 / 5) m
  have := mul_neg_of_pos_of_neg hpos (show (3 / 5 : ℝ) ^ 2 * (1 - 9 / 10) - (1 - 3 / 5) ^ 2 * (9 / 10) < 0 by
    norm_num)
  linarith

section Compulsory

variable {W : World} {C : Contract W}

/-- **Voluntary voting is superior to compulsion that forces the uninformed to vote** (002.49; every chooser weakly,
the utilitarian strictly). On a question of common interest, with competent voters (`1/2 < p < 1`) and abstainers no
better than a coin, compulsory voting is wrong more often; even at no cost of voting (`g' ≤ g`, `w' ≤ w` allow a
cost), the voluntary law is superior, and the compulsory law is not justified. Compulsion curtails a liberty (not to
vote) without protecting anyone: the strict freedom step would keep voluntary voting in any case. -/
theorem voluntary_superior {lV lF : C.Law} (E E' : Concentration.Exposure C) {g w g' w' : ℝ}
    (hV : E.Gives lV g w) (hF : E'.Gives lF g' w') {p q : ℝ} {m : ℕ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hq : q ≤ 1 / 2) (hE : E.p = 1 - Majority.jury p m) (hE' : E'.p = 1 - accForced p q m) (hwg : w < g)
    (hg : g' ≤ g) (hw : w' ≤ w) : C.Superior lV lF := by
  refine superior_of_error_lt E E' hV hF ?_ hwg hg hw
  rw [hE, hE']
  linarith [forced_uninformed_lowers hp hp1 hq m]

/-- **Compulsory voting is not justified** where voluntary voting is feasible, under the premises of
`voluntary_superior`. -/
theorem compulsory_not_justified {lV lF : C.Law} (E E' : Concentration.Exposure C) {g w g' w' : ℝ}
    (hV : E.Gives lV g w) (hF : E'.Gives lF g' w') {p q : ℝ} {m : ℕ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hq : q ≤ 1 / 2) (hE : E.p = 1 - Majority.jury p m) (hE' : E'.p = 1 - accForced p q m)
    (hwg : w < g) (hg : g' ≤ g) (hw : w' ≤ w) (hf : lV ∈ C.feasible) : ¬ C.Justified lF :=
  Contract.not_justified_of_superior hf (voluntary_superior E E' hV hF hp hp1 hq hE hE' hwg hg hw)

end Compulsory

/-! ## 7. Rent seeking: Tullock's dissipation (002.48(a)) -/

/-- **A seeker's expected gain in Tullock's contest** for a transfer worth `V` that an office grants at its
discretion: the seeker spends `x` on seeking it (lobbying, favours), the others `S` in all, and it wins with chance
`x / (x + S)`. -/
noncomputable def tullockPay (V x S : ℝ) : ℝ := V * x / (x + S) - x

/-- **The equilibrium spending** of each of `n` symmetric seekers: `(n - 1) V / n²`. -/
noncomputable def tullockSpend (n : ℕ) (V : ℝ) : ℝ := (n - 1) * V / n ^ 2

/-- At the equilibrium each seeker expects `V / n²`. -/
theorem tullock_payoff {n : ℕ} (hn : 2 ≤ n) {V : ℝ} (hV : 0 < V) :
    tullockPay V (tullockSpend n V) ((n - 1) * tullockSpend n V) = V / n ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < n - 1 := by linarith
  unfold tullockPay tullockSpend
  have hd : (n - 1) * V / n ^ 2 + (n - 1) * ((n - 1) * V / n ^ 2) = (n - 1) * V / n := by
    field_simp
    ring
  rw [hd]
  field_simp
  ring

/-- **Tullock's equilibrium** (I1: no seeker can do better for itself). If the other `n - 1` seekers spend the
equilibrium amount, no spending `x ≥ 0` gives a seeker more than `V / n²`, which the equilibrium spending gives. -/
theorem tullock_best {n : ℕ} (hn : 2 ≤ n) {V : ℝ} (hV : 0 < V) {x : ℝ} (hx : 0 ≤ x) :
    tullockPay V x ((n - 1) * tullockSpend n V) ≤ tullockPay V (tullockSpend n V) ((n - 1) * tullockSpend n V) := by
  rw [tullock_payoff hn hV]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < n - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  unfold tullockPay tullockSpend
  have hS : 0 < (n - 1) * ((n - 1) * V / n ^ 2) := by positivity
  have ht : 0 < x + (n - 1) * ((n - 1) * V / n ^ 2) := by linarith
  rw [sub_le_iff_le_add, div_le_iff₀ ht]
  have e : (V / n ^ 2 + x) * (x + (n - 1) * ((n - 1) * V / n ^ 2)) - V * x = (x - (n - 1) * V / n ^ 2) ^ 2 := by
    field_simp
    ring
  nlinarith [sq_nonneg (x - (n - 1) * V / n ^ 2)]

/-- **Dissipation**: in equilibrium the `n` seekers together spend `(n - 1) V / n` on a transfer worth `V`. -/
theorem tullock_total {n : ℕ} (hn : 1 ≤ n) (V : ℝ) : n * tullockSpend n V = (n - 1) * V / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold tullockSpend
  field_simp

/-- **Dissipation rises with the number of seekers.** -/
theorem tullock_total_strictMono {V : ℝ} (hV : 0 < V) {n n' : ℕ} (hn : 1 ≤ n) (h : n < n') :
    n * tullockSpend n V < n' * tullockSpend n' V := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : (n : ℝ) < n' := by exact_mod_cast h
  rw [tullock_total hn, tullock_total (hn.trans h.le), div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Tullock: with many seekers the whole transfer is dissipated** (002.48(a)): total spending tends to `V`. Every
transfer an office can grant at its discretion destroys up to its whole value in the seeking. -/
theorem tullock_tendsto (V : ℝ) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * tullockSpend n V) Filter.atTop (nhds V) := by
  have h : Filter.Tendsto (fun n : ℕ => V - V / (n : ℝ)) Filter.atTop (nhds (V - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat V)
  rw [sub_zero] at h
  refine h.congr' (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  show V - V / n = n * tullockSpend n V
  rw [tullock_total hn]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

section Contest

variable {W : World} {C : Contract W}

/-- **A transfer granted at an office's discretion, against one granted by rule** (002.48(a)). The laws `lD`
(discretion) and `lR` (a rule fixed in advance: the same transfer to the same beneficiaries, by entitlement or by lot,
or no transfer) differ only in what the `seekers` spend on seeking it, `spend > 0` each, in every state; under I1 that
spending is Tullock's equilibrium (`tullock_best`). -/
structure Contest (C : Contract W) (lD lR : C.Law) where
  /-- The beings who seek the transfer. -/
  seekers : Finset W.Being
  /-- What each spends on seeking it. -/
  spend : ℝ
  spend_pos : 0 < spend
  nonempty : seekers.Nonempty
  wel_in : ∀ s b, b ∈ seekers → C.welfare lD s b = C.welfare lR s b - spend
  wel_out : ∀ s b, b ∉ seekers → C.welfare lD s b = C.welfare lR s b

namespace Contest

variable {lD lR : C.Law}

/-- **Rules beat discretion** (002.48(a); every chooser weakly, the utilitarian strictly): the rule leaves everyone
as well off and spares the seekers what they spend. -/
theorem rule_superior (K : Contest C lD lR) [Nonempty C.State] : C.Superior lR lD := by
  refine Contract.superior_of_paretoBetter ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ K.seekers
    · rw [K.wel_in s b hb]; linarith [K.spend_pos]
    · rw [K.wel_out s b hb]
  · obtain ⟨b, hb⟩ := K.nonempty
    exact ⟨Classical.arbitrary _, b, by rw [K.wel_in _ b hb]; linarith [K.spend_pos]⟩

/-- **Discretion is not justified** where the rule is feasible: hence rules over discretion (Article 29) wherever an
office would grant a transfer. -/
theorem discretion_not_justified (K : Contest C lD lR) [Nonempty C.State] (hR : lR ∈ C.feasible) :
    ¬ C.Justified lD :=
  Contract.not_justified_of_superior hR K.rule_superior

end Contest

end Contest

/-! ## 8. Campaign finance: caps from the political-domain cap, disclosure, public funding (002.48(b), (c)) -/

/-- **Public funding against private funding** (002.48(c); every chooser). Private funding of campaigns lets a funder
buy influence; a bad funder (with chance `p`, G) then does harm `D`. Public funding per vote cast costs every being
`κ ≥ 0` from general revenue and cuts that harm to `Ds`. If it costs no more than the risk it removes,
`κ ≤ p (D - Ds)`, every chooser weakly prefers it. This is splitting control in the political domain
(`Concentration.split_every_chooser`); the utilitarian's exact threshold is `Concentration.split_util_iff`, the
maximin chooser's `Concentration.split_maximin_iff`. -/
theorem public_funding_every_chooser {p G D Ds κ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hDs : 0 ≤ Ds)
    (hDsD : Ds ≤ D) (hκ0 : 0 ≤ κ) (hκ : κ ≤ p * (D - Ds)) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    Concentration.lv φ p G (G - D) ≤ Concentration.lv φ p (G - κ) (G - κ - Ds) :=
  Concentration.split_every_chooser hp0 hp1 hDs hDsD hκ0 hκ hφ

/-- **In the axioms: private funding is not justified** when public funding is feasible and costs less than the
risk of capture it removes (`Concentration.Exposure.split_rejects_concentrated`). -/
theorem private_funding_not_justified {W : World} {C : Contract W} (E : Concentration.Exposure C)
    {lPriv lPub : C.Law} {G D Ds κ : ℝ} (hPriv : E.Gives lPriv G (G - D)) (hPub : E.Gives lPub (G - κ) (G - κ - Ds))
    (hf : lPub ∈ C.feasible) (hDs : 0 ≤ Ds) (hDsD : Ds ≤ D) (hκ0 : 0 ≤ κ) (hκ : κ < E.p * (D - Ds)) :
    ¬ C.Justified lPriv :=
  E.split_rejects_concentrated hPriv hPub hf hDs hDsD hκ0 hκ

section Contributions

variable {W : World} {C : Contract W}

/-- **Contributions buy political power** (002.48(b)). Under the law `l`, what each holder (a being or a legal entity,
holders under common control counted as one) gives to campaigns, `given s h`, buys it at most `π (given s h)` of the
political domain's power. -/
structure Bought (C : Contract W) (l : C.Law) (π : ℝ → ℝ) where
  /-- What each holder gives in each state. -/
  given : C.State → W.Being ⊕ W.Entity → ℝ
  bought : ∀ s h, C.power l s .political h ≤ π (given s h)

/-- **A contribution cap that keeps bought power under the political cap** (002.48(b)). If what a holder can give is
capped at `c` (`given ≤ c`), power bought rises with what is given (`π` monotone), and `π c ≤ κ`, no holder's
political power exceeds `κ`: the cap on contributions implements the political-domain cap of Article 72. -/
theorem contribution_cap {l : C.Law} {π : ℝ → ℝ} (B : Bought C l π) (hπ : Monotone π) {c κ : ℝ}
    (hcap : ∀ s h, B.given s h ≤ c) (hc : π c ≤ κ) : ∀ s h, C.power l s .political h ≤ κ :=
  fun s h => (B.bought s h).trans ((hπ (hcap s h)).trans hc)

/-- **The least restrictive such cap** (002.48(b); the freedom step and Article 72(4) for the political domain): where
power bought rises strictly with what is given and the amount `c*` buys exactly the derived cap `κ`, a contribution
cap `c` keeps bought power within `κ` exactly when `c ≤ c*`; so the cap is `c*`, and no lower. -/
theorem least_restrictive_cap {π : ℝ → ℝ} (hπ : StrictMono π) {cStar κ : ℝ} (hc : π cStar = κ) (c : ℝ) :
    π c ≤ κ ↔ c ≤ cStar := by
  rw [← hc]
  exact hπ.le_iff_le

/-- **Contributions are capped per controller** (002.48(b); Article 72(2): holders under common control count as one).
If what each controller gives through all the holders it controls is capped at `c`, the power each controller's
holders buy together is at most `π` of what it gives, and `π c ≤ κ`, then every holder's political power is at most
`κ` (`Contract.cap_of_ctrlCap`). A cap per donor that does not add up a controller's donors is evaded by giving
through many. -/
theorem contribution_cap_ctrl {K : Type*} [DecidableEq K] {l : C.Law} {π : ℝ → ℝ} (hπ : Monotone π)
    (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity)) (given : C.State → K → ℝ)
    (bought : ∀ s k, Contract.ctrlPower C ctrl H l s .political k ≤ π (given s k)) {c κ : ℝ}
    (hcap : ∀ s k, given s k ≤ c) (hc : π c ≤ κ) : ∀ s, ∀ h ∈ H, C.power l s .political h ≤ κ :=
  fun s => Contract.cap_of_ctrlCap fun k => (bought s k).trans ((hπ (hcap s k)).trans hc)

/-- **Disclosure before caps** (002.48(b); Article 132's least restrictive measure, and the freedom tie-break). If a law
requiring disclosure of contributions is justified, leaves free every liberty a law capping contributions leaves free,
and leaves free a contribution the cap forbids, the cap law is not the freest justified law
(`Contract.not_freestJustified_of_freer`). -/
theorem disclosure_before_cap {lCap lDisc : C.Law} {b : W.Being} {x : W.Liberty} (hD : C.Justified lDisc)
    (hkeeps : ∀ c u, C.free lCap c u → C.free lDisc c u) (hfree : C.free lDisc b x) (hcur : ¬ C.free lCap b x) :
    ¬ C.FreestJustified lCap :=
  Contract.not_freestJustified_of_freer hD hkeeps hfree hcur

/-- **Information never hurts the one who decides** (Blackwell, in its simplest form; why disclosure helps voters,
002.48(b)). A voter who learns which state holds (here: who funds whom), and so can pick its choice state by state,
does at least as well, in expectation over the states, as with any single choice made without knowing. -/
theorem informed_ge {σ α : Type*} (S : Finset σ) (π : σ → ℝ) (hπ : ∀ s ∈ S, 0 ≤ π s) (u : α → σ → ℝ)
    (best : σ → α) (hbest : ∀ s a, u a s ≤ u (best s) s) (a₀ : α) :
    ∑ s ∈ S, π s * u a₀ s ≤ ∑ s ∈ S, π s * u (best s) s :=
  Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hbest s a₀) (hπ s hs)

end Contributions

/-! ## 9. Thresholds for seats (002.45(d)) -/

section Threshold

variable {W : World} {C : Contract W}

open Classical in
/-- **A threshold for seats** (002.45(d)). Under `lT` parties below the threshold win no seats: their voters (the
beings of `minor`) each lose `r b ≥ 0`, their say in the assembly. Under `lN` there is no threshold, and in the states
`Frag` the fragmented assembly costs every being `f b ≥ 0` (unstable government, costly bargaining). Nothing else
differs. -/
structure Threshold (C : Contract W) (lT lN : C.Law) where
  /-- The states in which a fragmented assembly costs something. -/
  Frag : C.State → Prop
  /-- What fragmentation costs each being there. -/
  f : W.Being → ℝ
  /-- What each being loses when its party is shut out. -/
  r : W.Being → ℝ
  f_nonneg : ∀ b, 0 ≤ f b
  r_nonneg : ∀ b, 0 ≤ r b
  wel : ∀ s b, C.welfare lT s b = C.welfare lN s b + (if Frag s then f b else 0) - r b

namespace Threshold

variable {lT lN : C.Law} (Th : Threshold C lT lN)

open Classical in
/-- **The utilitarian ledger of a threshold**: each being gains the fragmentation cost it removes, weighted by the
chance of fragmentation, and loses its representation in every state. -/
theorem expect_id_sub (b : W.Being) :
    C.expect id lT b - C.expect id lN b = chanceOf C Th.Frag * Th.f b - Contract.mass C * Th.r b := by
  unfold Contract.expect
  rw [← Finset.sum_sub_distrib]
  have e : ∀ s, C.prob s * id (C.welfare lT s b) - C.prob s * id (C.welfare lN s b) =
      C.prob s * (if Th.Frag s then Th.f b else 0) - C.prob s * Th.r b := fun s => by
    simp only [id, Th.wel]
    ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have h := Contract.sum_ite_prop (C := C) Th.Frag (Th.f b) 0
  rw [h]
  unfold Contract.chanceOf Contract.mass
  ring

/-- **A threshold that removes no fragmentation is not justified** (002.45(d); every chooser): if fragmentation never
costs anything and the threshold shuts out some voters who lose by it, the law without the threshold is
Pareto-better. -/
theorem not_justified_of_no_fragmentation (hf : ∀ b, Th.f b = 0) {b₀ : W.Being} (hr : 0 < Th.r b₀)
    (hN : lN ∈ C.feasible) [Nonempty C.State] : ¬ C.Justified lT := by
  refine Contract.not_justified_of_better hN (fun s b => ?_) ⟨Classical.arbitrary _, b₀, ?_⟩
  · rw [Th.wel, hf]
    split_ifs <;> linarith [Th.r_nonneg b]
  · rw [Th.wel, hf]
    split_ifs <;> linarith

end Threshold

end Threshold

/-! ## 10. Models: every axiom of `Lex.Axioms` holds, G3 too; the premises are consistent, and needed -/

namespace Models

open Worlds Worlds.Free

/-! ### Model D: who draws the districts -/

/-- Three individuals: `0` is an incumbent elected from the districts, `1` holds an independent office, `2` is a
citizen. Law `0`: the incumbents draw the map; law `1`: the independent office draws it; law `2`: the map is drawn by
lot. A gerrymander costs the citizen `1`. The incumbent gerrymanders whenever it follows its self-interest (in these
models, in every state); the independent office only when it is bad (state `1`); the lot never. -/
def drσ (l s b : Fin 3) : ℝ := if b = 2 ∧ (l = 0 ∨ (l = 1 ∧ s = 1)) then 1 else 0

/-- The model's sufferings are not negative. -/
theorem drσ_nonneg (l s b : Fin 3) : 0 ≤ drσ l s b := by
  unfold drσ
  split_ifs <;> norm_num

/-- The districting model. -/
noncomputable abbrev drC : Contract (humans 3) :=
  mk (by norm_num) (Fin 3) Unit drσ drσ_nonneg (fun _ _ _ => ())

/-- What a gerrymander costs: one for the citizen. -/
def drHarm (b : Fin 3) : ℝ := if b = 2 then 1 else 0

/-- **The premise `Drawing` holds** for the independent office (law `1`) against the incumbents (law `0`). -/
noncomputable def drawingIndInc : Drawing drC 1 0 where
  E s := drC.bad s 1
  E' s := drC.selfish s 0
  base _ := 0
  harm := drHarm
  harm_nonneg b := by unfold drHarm; split_ifs <;> norm_num
  wel s b := by
    rw [show drC.welfare 1 s b = -drσ 1 s b from rfl]
    split_ifs with h
    · have h' : (1 : Fin 3) = s := h
      subst h'
      fin_cases b <;> simp [drσ, drHarm]
    · have h' : ¬ (1 : Fin 3) = s := h
      fin_cases s <;> fin_cases b <;> simp_all [drσ]
  wel' s b := by
    rw [show drC.welfare 0 s b = -drσ 0 s b from rfl]
    split_ifs with h
    · fin_cases b <;> simp [drσ, drHarm]
    · exact absurd trivial h

/-- **The premise `Drawing` holds** for the lot (law `2`) against the independent office (law `1`). -/
noncomputable def drawingLotInd : Drawing drC 2 1 where
  E _ := False
  E' s := drC.bad s 1
  base _ := 0
  harm := drHarm
  harm_nonneg b := by unfold drHarm; split_ifs <;> norm_num
  wel s b := by
    rw [show drC.welfare 2 s b = -drσ 2 s b from rfl]
    split_ifs with h
    · exact h.elim
    · fin_cases b <;> simp [drσ]
  wel' s b := by
    rw [show drC.welfare 1 s b = -drσ 1 s b from rfl]
    split_ifs with h
    · have h' : (1 : Fin 3) = s := h
      subst h'
      fin_cases b <;> simp [drσ, drHarm]
    · have h' : ¬ (1 : Fin 3) = s := h
      fin_cases s <;> fin_cases b <;> simp_all [drσ]

/-- **Consistency with bite (districting).** In the model (every axiom of `Lex.Axioms`, and G3), the independent office
is superior to the incumbents (from I2 and G3: `Drawing.independent_superior`), the lot is superior to the
independent office (`Drawing.lot_superior`), and the lot is justified. -/
theorem drawing_model : drC.Superior 1 0 ∧ drC.Superior 2 1 ∧ drC.Justified 2 := by
  have hG : BadMinority drC := mk_badMinority (by norm_num) le_rfl
  have hb : (0 : ℝ) < drHarm 2 := by simp [drHarm]
  refine ⟨drawingIndInc.independent_superior hG (ind := 1) (inc := 0) trivial trivial rfl rfl (b₀ := 2) hb,
    drawingLotInd.lot_superior (fun _ h => h) (s₀ := 1) (show drC.bad 1 1 from rfl) (b₀ := 2) hb,
    ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩⟩
  change -drσ l' s b ≤ -drσ 2 s b
  have := drσ_nonneg l' s b
  simp [drσ] at this ⊢
  linarith

/-- The cost of a map drawn by lot when the drawer could have adapted the map (to communities, say): law `true`, the
incumbents draw and gerrymander in state `0`, costing the citizen `1`; law `false`, the lot, costs the citizen `1/2` in
every state. -/
noncomputable def adσ (l : Bool) (s b : Fin 3) : ℝ :=
  if l then (if b = 2 ∧ s = 0 then 1 else 0) else (if b = 2 then 1 / 2 else 0)

/-- The model's sufferings are not negative. -/
theorem adσ_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ adσ l s b := by
  unfold adσ
  split_ifs <;> norm_num

/-- The adaptation model. -/
noncomputable abbrev adC : Contract (humans 3) :=
  mk (by norm_num) Bool Unit adσ adσ_nonneg (fun _ _ _ => ())

/-- **The premise that the drawn map gains nothing is needed.** Where a drawer could adapt the map, so that the lot
costs something in every state, the drawn map is justified (the utilitarian strictly prefers it), and so is the lot
(the cautious chooser `min (·, -1/2)` strictly prefers it): the veil leaves the choice open. -/
theorem adapt_open : adC.Justified true ∧ adC.Justified false := by
  constructor
  · refine Checks.justified_of_util_best (Set.mem_univ _) fun l' _ hne => Filter.Eventually.of_forall fun T => ?_
    cases l'
    · rw [value_mk, value_mk]
      simp [adσ, Fin.sum_univ_three, Finset.filter_eq']
      norm_num
    · exact absurd rfl hne
  · refine Checks.justified_of_best_for (Set.mem_univ _) (chooser_min (-1 / 2)) fun l' _ hne =>
      Filter.Eventually.of_forall fun T => ?_
    cases l'
    · exact absurd rfl hne
    · rw [value_mk, value_mk]
      simp [adσ, Fin.sum_univ_three]
      norm_num

/-! ### Model R: a referendum against representation (a common value) -/

/-- Three individuals; every being loses `1` when the decision is wrong. Law `true` (referendum) is wrong in state `0`
only; law `false` (representation) in states `0` and `1`. -/
def cvσ (l : Bool) (s _b : Fin 3) : ℝ := if l then (if s = 0 then 1 else 0) else (if s = 0 ∨ s = 1 then 1 else 0)

/-- The model's sufferings are not negative. -/
theorem cvσ_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ cvσ l s b := by
  unfold cvσ
  split_ifs <;> norm_num

/-- The common-value model. -/
noncomputable abbrev cvC : Contract (humans 3) :=
  mk (by norm_num) Bool Unit cvσ cvσ_nonneg (fun _ _ _ => ())

/-- **Premise X holds for the referendum**: every being is exposed to a wrong decision in the same states, with
chance one third. -/
noncomputable def cvExpR : Concentration.Exposure cvC where
  exposed s _ := s = 0
  p := 1 / 3
  uniform _ := by
    rw [Finset.sum_filter, show cvC.states = Finset.univ from rfl, show cvC.prob = fun _ => (1 : ℝ) from rfl,
      Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num
    decide
  inhabited := ⟨0⟩

/-- **Premise X holds for representation**: wrong with chance two thirds. -/
noncomputable def cvExpA : Concentration.Exposure cvC where
  exposed s _ := s = 0 ∨ s = 1
  p := 2 / 3
  uniform _ := by
    rw [Finset.sum_filter, show cvC.states = Finset.univ from rfl, show cvC.prob = fun _ => (1 : ℝ) from rfl,
      Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num
    decide
  inhabited := ⟨0⟩

/-- **Consistency with bite (referendums).** In the model the decision rule that is right more often is superior
(`superior_of_error_lt`), and the other is not justified. -/
theorem cv_model : cvC.Superior true false ∧ ¬ cvC.Justified false := by
  have hR : cvExpR.Gives true 0 (-1) := fun s b => by
    rw [show cvC.welfare true s b = -cvσ true s b from rfl]
    fin_cases s <;> simp [cvσ, cvExpR]
  have hA : cvExpA.Gives false 0 (-1) := fun s b => by
    rw [show cvC.welfare false s b = -cvσ false s b from rfl]
    fin_cases s <;> simp [cvσ, cvExpA]
  have hs : cvC.Superior true false :=
    superior_of_error_lt cvExpR cvExpA hR hA (by norm_num [cvExpR, cvExpA]) (by norm_num) le_rfl le_rfl
  exact ⟨hs, Contract.not_justified_of_superior (Set.mem_univ _) hs⟩

/-! ### Model T: rent seeking -/

/-- Three individuals seek a transfer worth `1`; in state `s` being `s` gets it. Law `true`: an office grants it at its
discretion, and each seeker spends Tullock's equilibrium amount `2/9` (`tullockSpend 3 1`); law `false`: a rule fixed
in advance grants it (by lot, the same winner), and nobody spends. -/
noncomputable def tlσ (l : Bool) (s b : Fin 3) : ℝ := (if b = s then 0 else 1) + if l then tullockSpend 3 1 else 0

/-- The model's sufferings are not negative. -/
theorem tlσ_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ tlσ l s b := by
  unfold tlσ tullockSpend
  split_ifs <;> norm_num

/-- The rent-seeking model. -/
noncomputable abbrev tlC : Contract (humans 3) :=
  mk (by norm_num) Bool Unit tlσ tlσ_nonneg (fun _ _ _ => ())

/-- **The premise `Contest` holds** in the model: the seekers are all three, each spending `2/9`. -/
noncomputable def contest : Contest tlC true false where
  seekers := univ
  spend := tullockSpend 3 1
  spend_pos := by unfold tullockSpend; norm_num
  nonempty := univ_nonempty
  wel_in s b _ := by
    change -tlσ true s b = -tlσ false s b - tullockSpend 3 1
    simp only [tlσ]
    simp
    ring
  wel_out _ b hb := absurd (mem_univ b) hb

/-- **Consistency with bite (rent seeking).** In the model the rule is superior to discretion, and discretion is not
justified; each seeker's spending `2/9` is Tullock's equilibrium (`tullock_best` with `n = 3`, `V = 1`), and the three
together dissipate `2/3` of the transfer (`tullock_total`). -/
theorem tullock_model : tlC.Superior false true ∧ ¬ tlC.Justified true ∧ 3 * tullockSpend 3 1 = 2 / 3 := by
  have : Nonempty tlC.State := ⟨(0 : Fin 3)⟩
  refine ⟨contest.rule_superior, contest.discretion_not_justified (Set.mem_univ _), ?_⟩
  unfold tullockSpend
  norm_num

/-! ### Model H: a threshold the veil leaves to the legislature -/

/-- Four individuals; being `3` votes for a small party. Law `true`: a threshold shuts the party out, costing being `3`
`3/2` in every state. Law `false`: no threshold, and in states `0` and `1` the fragmented assembly costs everyone
`1`. -/
noncomputable def thσ (l : Bool) (s b : Fin 4) : ℝ :=
  if l then (if b = 3 then 3 / 2 else 0) else (if s.val < 2 then 1 else 0)

/-- The model's sufferings are not negative. -/
theorem thσ_nonneg (l : Bool) (s b : Fin 4) : 0 ≤ thσ l s b := by
  unfold thσ
  split_ifs <;> norm_num

/-- The threshold model. -/
noncomputable abbrev thC : Contract (humans 4) :=
  mk (by norm_num) Bool Unit thσ thσ_nonneg (fun _ _ _ => ())

/-- **The premise `Threshold` holds** in the model. -/
noncomputable def threshold : Threshold thC true false where
  Frag s := s.val < 2
  f _ := 1
  r b := if b = 3 then 3 / 2 else 0
  f_nonneg _ := zero_le_one
  r_nonneg b := by split_ifs <;> norm_num
  wel s b := by
    rw [show thC.welfare true s b = -thσ true s b from rfl, show thC.welfare false s b = -thσ false s b from rfl]
    unfold thσ
    split_ifs <;> first | (norm_num; done) | (exfalso; simp_all)

/-- **A threshold is not settled by the veil** (002.45(d)): in the model both the threshold and its absence are
justified. The utilitarian strictly prefers the threshold (it removes more fragmentation than it costs the small
party's voters); the cautious chooser `min (·, -1)` strictly prefers none (the shut-out voters lose more than anyone
loses from fragmentation). Hence a DEFAULT, justified only by the fragmentation it removes. -/
theorem threshold_open : thC.Justified true ∧ thC.Justified false := by
  constructor
  · refine Checks.justified_of_util_best (Set.mem_univ _) fun l' _ hne => Filter.Eventually.of_forall fun T => ?_
    cases l'
    · rw [value_mk, value_mk]
      simp [thσ, Fin.sum_univ_four]
      norm_num
    · exact absurd rfl hne
  · refine Checks.justified_of_best_for (Set.mem_univ _) (chooser_min (-1)) fun l' _ hne =>
      Filter.Eventually.of_forall fun T => ?_
    cases l'
    · exact absurd rfl hne
    · rw [value_mk, value_mk]
      simp [thσ, Fin.sum_univ_four]
      norm_num

/-- **G3 holds in every model of this module** (three or four individuals, one bad actor per state). -/
theorem models_badMinority :
    BadMinority drC ∧ BadMinority adC ∧ BadMinority cvC ∧ BadMinority tlC ∧ BadMinority thC :=
  ⟨mk_badMinority (by norm_num) le_rfl, mk_badMinority (by norm_num) le_rfl, mk_badMinority (by norm_num) le_rfl,
    mk_badMinority (by norm_num) le_rfl, mk_badMinority (by norm_num) (by norm_num)⟩

end Models

/-! ## Names moved to other modules (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias winStanding_lt := Majority.winStanding_lt
@[deprecated (since := "2026-12-11")] alias veilValue_lt := Majority.veilValue_lt
@[deprecated (since := "2026-12-11")] alias majorityOn := Majority.majorityOn
@[deprecated (since := "2026-12-11")] alias only := Majority.only
@[deprecated (since := "2026-12-11")] alias sum_only := Majority.sum_only
@[deprecated (since := "2026-12-11")] alias majorityOn_isMajority := Majority.majorityOn_isMajority
@[deprecated (since := "2026-12-11")] alias chanceOf := Contract.chanceOf
@[deprecated (since := "2026-12-11")] alias chanceOf_nonneg := Contract.chanceOf_nonneg
@[deprecated (since := "2026-12-11")] alias chanceOf_pos := Contract.chanceOf_pos
@[deprecated (since := "2026-12-11")] alias chanceOf_false := Contract.chanceOf_false
@[deprecated (since := "2026-12-11")] alias selfish_gt_half := Contract.selfish_gt_half
@[deprecated (since := "2026-12-11")] alias bad_lt_half := Contract.bad_lt_half
@[deprecated (since := "2026-12-11")] alias lv_dominance := Concentration.lv_dominance
@[deprecated (since := "2026-12-11")] alias prefers_of_lv := Concentration.prefers_of_lv
@[deprecated (since := "2026-12-11")] alias superior_of_error_lt := Concentration.superior_of_error_lt

end Lex.Elections
