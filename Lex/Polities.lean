/-
Lex.Polities: the formation, size, borders and membership of polities, the right to leave, and fiscal federalism.
Moved to the core (deprecated aliases at the end of this file): `justified_of_equal`, `margin_pos_of_all`, `Unharmed`, `not_justified_of_unharmed`
(now `Contract.*`) and `ban_fails_freedom_step` (now `International.ban_fails_freedom_step`). Articles 002.22,
002.62, 002.63, 002.64, 007.35, 008.02, 008.31 and 008.32 (the right to leave; exit taxes are Lex.TaxInternational's).

Imports `Lex.International` and `Lex.Subsidiarity` (core modules) and `Lex.Elections`
(with its Lex dependencies `Lex.Organs`, `Lex.Arrow` and `Lex.WeightedVoting`). Lex.HumanRights, Lex.PublicDebt,
Lex.Tax and Lex.Space are cited, not imported.

"Every chooser" means every increasing concave valuation (Rawls and Harsanyi at once); where a result holds for fewer
choosers, it says which. "Clean" marks a statement about real numbers (an economy, no veil).

WHAT IS DERIVED

§1 The size of polities (002.63(a); Alesina and Spolaore 1997). Clean. On a line of preferences with unit density, a
  polity of size `s` costs each member `perCap k g s = k / s + g s / 4`: its share of the fixed cost `k` of public
  goods, and the mean distance `s / 4` from its policy, at `g` per unit. `perCap_sub`, `enlarge_iff` (exact: growing
  from `s₁` to `s₂` pays exactly when `g s₁ s₂ < 4 k`), `perCap_ge` (never below `√(k g)`), `perCap_opt` (attained
  at `s* = 2 √k / √g`), `scale_only` (no heterogeneity: one polity of everyone), `het_only` (no fixed cost: the
  smallest polities), `merge_iff` (two polities: merging pays exactly when the fixed cost saved exceeds the
  heterogeneity cost borne by the smaller one's members).
  Veil. `equal_shares_superior` (every chooser weakly, a maximin-type chooser strictly): equal shares of the largest
  total are superior to any law whose total is no larger and which leaves someone below. With transfers, the veil's
  partition of the beings into polities is the one with the least total cost of public goods and heterogeneity
  (`border_change_rejected`, below).

§2 Secession, merger and accession (002.63(b), (c); 008.02). `border_change_rejected` (every chooser; premise:
  transfers within the beings affected, `Contract.Transfers`): a change of borders, or its refusal, whose total over
  the beings it affects is beaten by the alternative's is not justified. `secession_by_part_rejected`: a secession
  every member of the seceding part favours (so a vote of the part alone passes it, `Contract.margin_pos_of_all`) is not
  justified where the remainder loses more than the part gains. `veto_by_remainder_rejected`: the remainder's veto
  of a secession that raises the total is not justified either. Merger and accession are border changes, judged by
  the same test (`merge_iff` gives the total). The level that decides: `not_able_of_unreached` (L1: a level that does
  not reach every being a task affects cannot handle it), `Justified.secession_level` (premise U of
  Lex.Subsidiarity: every justified law gives a secession to a level whose reach contains both the seceding part and
  the remainder), `subsidiary_secession_level` (the same for the earlier form of P4, `SubsidiaryCapable`), `decides_reaches`,
  `part_level_cannot_decide` and `remainder_votes` (step 5: the part's own level cannot decide; at the level that
  decides, every affected party of the remainder is in the electorate). `recognition_no_weight` (every chooser): a polity's recognition, as such, changes no verdict; a
  polity is a level, recognized for the tasks it is able to handle (Montevideo's territory is not required: the
  model's cyber club, `Models.levels_model`).

§3 Colonies' independence (002.63(d), 008.53 with Lex.Space). Clean. `independence_iff`: with `N` tasks of which a
  share `f` are the colony's own (delay-driven or local), independence (saving the union's overhead `K`, the shared
  tasks handled by treaty at `τ` more each) pays exactly when `f > 1 - K / (τ N)`; `independence_mono` (once
  justified it stays justified as `f` grows); `independence_majority` (if the overhead is at most half the cost of
  handling every task by treaty, independence needs more than half of government to be the colony's own). The veil's
  test and the level are §2's (the level containing Earth and the colony). Colonists' standing equals Earth's
  (`Contract.chance_eq_of_human`; restated here from the core instead of imported from Lex.Space).

§4 Membership (002.64, 008.31). `equal_shares_superior`, read for benefits: rights that follow membership by birth or
  descent are beaten, for every chooser, by the same total shared among the residents alike in standing (birthplace
  and descent are traits the veil does not reward); votes follow residence (`Elections.membership_worse`, cited).
  `Unharmed` (premise: under the second law no being other than `b` is worse off): with rights by residence,
  membership reduces to a register giving its holder a guaranteed place (no restriction on its entry or residence
  stands). `stateless_not_justified` (every chooser): leaving a being without membership is not justified where
  registering it harms no one and helps it in some state. `dual_ban_rejected` (every chooser; derived P7) and
  `International.ban_fails_freedom_step` (the cascade's freedom step): a ban on further memberships that protects no
  one fails.
  `electorate_territorial`, `same_place_same_electorate` (premise `International.Territorial`): a being votes where
  its body or hardware is, a cyber being at its hardware's place, a colonist in its colony. With the core's
  `Territory` (`electorate_in_territory`, `electorate_territory`): every voter lives in the level's territory.

§5 The right to leave, and exit as a check (002.22, 008.32). `leave_fails_weighing` (the cascade's freedom step,
  utilitarian, as the step is): a restriction on leaving fails whenever the leaver's expected gain is at least its net
  fiscal contribution, the only loss leaving inflicts on others where the rest is a pecuniary effect.
  `International.ban_fails_freedom_step` (where taxes and benefits are set at a level containing both places, leaving
  costs no one
  anything): the restriction fails outright; read also for a colonist's return to Earth at its own cost.
  `charge_beats_ban` (every chooser): a charge that makes the others whole beats a ban wherever the leaver would
  pay it. Exit as a check (Hirschman; Tiebout): `take_le_min`, `take_min` (clean: a bad government facing exit at
  cost `e` takes at most `e` from a resident, and takes `min X e` at best); `ExitCap` (premise: the right to leave
  caps what a polity imposes on a resident at the cost of leaving), `ExitCap.prefers` (every chooser),
  `ExitCap.superior`, `ExitCap.hirschman` (G2: a bad government's extraction above the exit cost, so the right to
  leave is superior), `ExitCap.idle` (needed: where leaving costs more than anything a polity imposes, the right
  changes nothing).

§6 Fiscal federalism (002.62, 007.35). (a) Equalization as insurance across regions. Clean: `effort_le` (a region
  keeping `κ` of its marginal base exerts `κ`), `capacity_effort` (with the transfer fixed by formula on capacity,
  full effort, and every region gets `ā + 1/2`), `revenue_loss` (equalizing revenue at rate `θ` loses `θ²/2` per
  region), `regionW_eq`, `full_revenue_dominated`, `pair_util_split`, `maximin_split` (without a measure of capacity
  the choosers split on the rate: the utilitarian wants none, the maximin chooser `θ = d`; full revenue
  equalization is dominated when no region is far below the mean). Veil: `capacity_equalization_prefers` and
  `capacity_equalization_superior` (every chooser weakly, a maximin-type chooser strictly; `capacity_mean` bounds
  every scheme's total): equalizing capacity by formula beats every other scheme of balanced transfers and efforts. (b) Soft budget constraints (Qian and
  Weingast 1997). Clean: `borrow_le`, `own_margin`, `region_cost` (bailouts at chance `β` shared by `n` regions make
  each borrow as if its debt cost `perceived R β n < R`), `perceived_lt`, `soft_loss` (every region loses
  `(R - ρ)²/2`), `debt_limit` (a limit at the efficient debt restores it whatever the bailout chance),
  `bailout_tempting` (every chooser: ex post a bailout is insurance, so the rule must be fixed in the law). Veil:
  `SoftBudget.paretoBetter`, `SoftBudget.not_justified` (every chooser): a no-bailout rule backed by debt limits
  beats bailouts at discretion; `SoftBudget.idle` (needed: without a bailout expectation there is no gap).
  (c) Unfunded mandates: `unfunded_ge` (any benefit function: the level that does not bear a mandate's cost never
  orders less of it than one that does; via `International.le_of_argmax`), `mandate_loss` (quadratic: the loss is
  `c²/2`). (007.35) Grants by formula: `matching_choice`, `matching_loss` (a grant that grows with the region's own
  spending lowers its price and loses `m²/2`: the flypaper effect's mechanism); `formula_over_discretion` (every
  chooser weakly, the utilitarian strictly; `Elections.Contest`: grants at discretion are sought, and the seeking
  is waste).

§7 Models (every axiom of `Lex.Axioms` holds in each, and G3: `Models.mk_badMinority`). One world of four beings:
  0 an individual of region A, 1 an individual and 2 an AI living purely in cyberspace (hardware on Earth) of region
  B, 3 an individual of the next generation in a colony; four states, one bad actor in each. Levels: A, B, Earth,
  the interplanetary level, and a cyber club reaching the AI alone.

PREMISES INTRODUCED, each shown consistent and needed
  - Transfers (`Contract.Transfers`, the core's one transfers premise) for border changes: consistent
    (`Models.mkT_transfers`, `Models.s1_results`, `Models.s3_results`); needed (`Models.n_both_justified`: without
    transfers a merger that raises the total and the status quo are both justified).
  - U (`Subsidiarity.Unable`) for the level of a secession: consistency and need are Lex.Subsidiarity's
    (`Subsidiarity.Models.het_premisesC`, `Subsidiarity.Models.noLevel_needs_unable`); here
    `Models.levels_model` shows the seceding region's own level unable.
  - `Unharmed` (rights by residence): consistent (`Models.m0_results`); needed (`Models.m1_results`: where a further
    membership carries votes that dilute others', the ban passes the freedom step and statelessness is justified).
  - The fiscal bound of `leave_fails_weighing` (gain at least the net fiscal loss): consistent (`Models.m0_leave`);
    needed (`Models.m1_results`: protection above the gain, the restriction passes).
  - `ExitCap` with an exit cost below the loss: consistent (`Models.x_results`); needed (`ExitCap.idle`,
    `Models.x_idle`).
  - Capacity measurable by formula (the capacity law feasible): consistent (`Models.e_results`); needed
    (`Models.e_split`: without it, no equalization and revenue equalization are both justified).
  - `SoftBudget` with a bailout expectation (`ρ < R`): consistent (`Models.b_results`); needed (`SoftBudget.idle`).
  - `Elections.Contest`: consistency and need are Lex.Elections' (`Elections.Models.tullock_model`).

NOT DERIVABLE, AND THE SUGGESTED RANK
  1. How the gain of a border change is shared (who compensates whom, by how much): every balanced sharing that
     leaves no one worse off is a Pareto improvement; the veil does not pick one. Rank: below the veil, the
     cascade's equal-rights step (equal shares per being of standing), then step 5.
  2. The rate of revenue equalization where capacity cannot be measured: the choosers split (`pair_util_split`,
     `maximin_split`). Rank: a DEFAULT for the legislature within the band `[0, θ̄)` (full equalization of revenue
     excluded where `full_revenue_dominated` applies).
  3. A unilateral right of secession (self-determination as a right of the part alone) is NOT derived; the veil
     gives secession by the total with compensation, decided at the level containing both. No rule is added above
     the veil; this is a verdict against an intuitive absolute.
  4. A restriction on leaving where the leaver's gain is below its net fiscal contribution and no charge is
     feasible: the strict weighing lets it stand (`Models.m1_results`). The code avoids the case by setting
     redistribution at the level containing the mobility (Lex.Tax (e)), where leaving costs others nothing
     (`International.ban_fails_freedom_step`). This is the derived verdict, not an absolute right to leave.

CHOICES MADE
  D1 Secession, merger, accession and colonies' independence: decided by the beings affected (the part and the
     remainder), at the smallest level containing both, by the veil's test (the total, with compensation).
  D2 Membership by residence: a register with a guaranteed place; votes and benefits by residence; no
     statelessness; multiple membership free.
  D3 Equalization of fiscal capacity by formula; revenue equalization only where capacity cannot be measured, at a
     DEFAULT rate; no grants at discretion or tied to the recipient's own spending (except Pigouvian matching for
     spillovers, Lex.Tax).
  D4 No bailouts of lower levels at discretion; debt limits on lower levels at the debt whose marginal benefit
     covers its cost; the level that decides a mandate funds it.
  D5 Restrictions on leaving only under the cascade's freedom step; redistribution at the level containing the
     mobility, so that leaving costs others nothing.
-/
import Lex.International
import Lex.Subsidiarity
import Lex.Elections

open Finset Filter

namespace Lex.Polities

open Contract

/-! ## 0. Tools (general axiom system) -/

section Tools

variable {W : World} {C : Contract W}

/-! `justified_of_equal`, `margin_pos_of_all`, `Unharmed`, `not_justified_of_unharmed` (now in `Lex.Contract`) and
`ban_fails_freedom_step` (now `International.ban_fails_freedom_step`) moved to the core. -/

/-- **Equal shares of the larger total are superior** (every chooser weakly, a maximin-type chooser strictly). Let the
beings of `G` weigh the same behind the veil. If `lE` gives each of them, in each state, the level `m s`, while `l`
gives them in all no more than `|G| · m s`, leaves someone below it in some state and treats every other being as
`lE` does, then `lE` is superior and `l` is not justified. Two readings: for borders (Alesina–Spolaore), the partition
with the least total cost of public goods and heterogeneity, its cost shared equally, beats every other partition;
for membership, benefits that follow birth or descent are beaten by the same total shared among residents alike. -/
theorem equal_shares_superior {G : Finset W.Being} {w0 : ℝ} (hch : ∀ b ∈ G, C.chance b = w0) {l lE : C.Law}
    {m : C.State → ℝ} (hE : lE ∈ C.feasible) (heq : ∀ s, ∀ b ∈ G, C.welfare lE s b = m s)
    (hmean : ∀ s, ∑ b ∈ G, C.welfare l s b ≤ G.card * m s)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare lE s b)
    (hgap : ∃ s, ∃ b ∈ G, C.welfare l s b < m s) : C.Superior lE l ∧ ¬ C.Justified l := by
  have h := superior_of_equalize hch heq hmean hout hgap
  exact ⟨h, not_justified_of_superior hE h⟩

end Tools

/-! ## 1. The size of polities (Alesina and Spolaore) -/

/-- **The per-being cost of a polity of size `s`** (Alesina and Spolaore 1997, preferences spread on a line with unit
density): each member's share `k / s` of the fixed cost `k` of the polity's public goods, plus `g` times the mean
distance `s / 4` between a member's preferred policy and the polity's (set at its centre). -/
noncomputable def perCap (k g s : ℝ) : ℝ := k / s + g * s / 4

/-- **The trade-off, exactly** (clean). For sizes `s₁, s₂ > 0`, the difference in per-being cost is
`(s₂ - s₁)(4k - g s₁ s₂) / (4 s₁ s₂)`: the fixed cost spread more thinly against the policy further from more
members. -/
theorem perCap_sub (k g : ℝ) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) :
    perCap k g s₁ - perCap k g s₂ = (s₂ - s₁) * (4 * k - g * s₁ * s₂) / (4 * s₁ * s₂) := by
  unfold perCap
  field_simp
  ring

/-- **When a larger polity pays** (clean, exact). Growing from size `s₁` to a larger `s₂` lowers the per-being cost
exactly when `g s₁ s₂ < 4 k`: below the optimum both sizes' product is less than its square `4 k / g`. -/
theorem enlarge_iff {k g s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₁₂ : s₁ < s₂) :
    perCap k g s₂ < perCap k g s₁ ↔ g * s₁ * s₂ < 4 * k := by
  have h₂ : 0 < s₂ := h₁.trans h₁₂
  have hd : 0 < 4 * s₁ * s₂ := by positivity
  have hs : 0 < s₂ - s₁ := sub_pos.2 h₁₂
  rw [← sub_pos, perCap_sub k g h₁ h₂, div_pos_iff_of_pos_right hd, mul_pos_iff_of_pos_left hs, sub_pos]

/-- **The least per-being cost** (clean; the arithmetic–geometric mean bound). Whatever its size, a polity costs each
member at least `√(k g)`. -/
theorem perCap_ge {k g s : ℝ} (hk : 0 ≤ k) (hg : 0 ≤ g) (hs : 0 < s) : Real.sqrt (k * g) ≤ perCap k g s := by
  have hY : 0 ≤ k + g * s ^ 2 / 4 := by positivity
  have h1 : Real.sqrt (k * g) * s ≤ k + g * s ^ 2 / 4 :=
    calc Real.sqrt (k * g) * s = Real.sqrt (k * g * s ^ 2) := by
          rw [Real.sqrt_mul (mul_nonneg hk hg), Real.sqrt_sq hs.le]
      _ ≤ Real.sqrt ((k + g * s ^ 2 / 4) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (k - g * s ^ 2 / 4)])
      _ = k + g * s ^ 2 / 4 := Real.sqrt_sq hY
  have e : perCap k g s = (k + g * s ^ 2 / 4) / s := by
    unfold perCap
    field_simp
  rw [e, le_div_iff₀ hs]
  exact h1

/-- **The optimal size** (clean). With fixed cost `k = a²` and heterogeneity cost `g = c²` (`a, c > 0`), the size
`s* = 2 a / c` attains the least per-being cost `√(k g) = a c`. -/
theorem perCap_opt {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    perCap (a ^ 2) (c ^ 2) (2 * a / c) = Real.sqrt (a ^ 2 * c ^ 2) := by
  rw [← mul_pow, Real.sqrt_sq (by positivity)]
  unfold perCap
  field_simp
  ring

/-- **Without heterogeneity, one polity of everyone** (clean). With a fixed cost `k > 0` and no cost of distance
(`g = 0`), every enlargement lowers the per-being cost: the premise of heterogeneity is needed for any bound on
size. -/
theorem scale_only {k s₁ s₂ : ℝ} (hk : 0 < k) (h₁ : 0 < s₁) (h₁₂ : s₁ < s₂) : perCap k 0 s₂ < perCap k 0 s₁ :=
  (enlarge_iff h₁ h₁₂).2 (by linarith)

/-- **Without economies of scale, the smallest polities** (clean). With no fixed cost (`k = 0`) and a cost of
distance `g > 0`, every enlargement strictly raises the per-being cost: the premise of economies of scale is needed
for polities of any size. -/
theorem het_only {g s₁ s₂ : ℝ} (hg : 0 < g) (h₁₂ : s₁ < s₂) : perCap 0 g s₁ < perCap 0 g s₂ := by
  unfold perCap
  rw [zero_div, zero_div, zero_add, zero_add]
  have := mul_lt_mul_of_pos_left h₁₂ hg
  linarith

/-- **Merging two polities** (clean; the discrete form). Two polities each pay the fixed cost `k` of their public
goods; merged, they pay it once, and each of the `nB` members of the smaller one bears the heterogeneity cost `h` of
the merged policy. The merger lowers the total cost exactly when the fixed cost saved exceeds the heterogeneity cost
borne: `k + nB h < 2 k ↔ nB h < k`. -/
theorem merge_iff (k h nB : ℝ) : k + nB * h < 2 * k ↔ nB * h < k := by
  constructor <;> intro h' <;> linarith

/-! ## 2. Secession, merger and accession -/

section Borders

open Classical

variable {W : World} {C : Contract W}

/-- **A change of borders is judged by the total it gives the beings it affects** (every chooser; premise: transfers
within the affected group `G`, the core's one transfers premise). If the feasible law `l'` leaves every being outside
`G` no worse off than `l` and gives `G` at least `l`'s total in every state, more in some, then `l` is not justified:
`l'` with the gain shared out is better for some and worse for none. Read `l` as a secession and `l'` as the union,
or the other way round; a merger or an accession likewise. -/
theorem border_change_rejected {G : Finset W.Being} (hT : Transfers C G) {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) :
    ¬ C.Justified l :=
  not_justified_of_redistribution (hT.redistributable hl') hout hge hgt

/-- **Secession by the part alone is rejected where the remainder loses more** (every chooser; premise: transfers
within the part and the remainder). If every member of the seceding part `S` expects strictly more under secession
`lX` than under the union `lU`, a vote of `S` alone passes the secession (positive standing-weighted margin); yet
where the total of `S ∪ R` is lower under secession in every state, the secession is not justified. -/
theorem secession_by_part_rejected [Nonempty C.State] {S R : Finset W.Being} (hS : S.Nonempty)
    (hT : Transfers C (S ∪ R)) {lU lX : C.Law} (hU : lU ∈ C.feasible)
    (hgain : ∀ b ∈ S, C.expWelfare lU b < C.expWelfare lX b)
    (hout : ∀ s b, b ∉ S ∪ R → C.welfare lX s b ≤ C.welfare lU s b)
    (hloss : ∀ s, total C (S ∪ R) lX s < total C (S ∪ R) lU s) :
    0 < margin C S lX lU ∧ ¬ C.Justified lX :=
  ⟨margin_pos_of_all hS hgain, border_change_rejected hT hU hout (fun s => (hloss s).le)
    ⟨Classical.arbitrary _, hloss _⟩⟩

/-- **The remainder's veto is rejected where secession raises the total** (every chooser; premise: transfers). If
every member of the remainder `R` expects strictly more under the union, a vote of `R` alone keeps the union; yet
where the total of `S ∪ R` is higher under secession in every state, the union is not justified. -/
theorem veto_by_remainder_rejected [Nonempty C.State] {S R : Finset W.Being} (hR : R.Nonempty)
    (hT : Transfers C (S ∪ R)) {lU lX : C.Law} (hX : lX ∈ C.feasible)
    (hkeep : ∀ b ∈ R, C.expWelfare lX b < C.expWelfare lU b)
    (hout : ∀ s b, b ∉ S ∪ R → C.welfare lU s b ≤ C.welfare lX s b)
    (hgain : ∀ s, total C (S ∪ R) lU s < total C (S ∪ R) lX s) :
    0 < margin C R lU lX ∧ ¬ C.Justified lU :=
  ⟨margin_pos_of_all hR hkeep, border_change_rejected hT hX hout (fun s => (hgain s).le)
    ⟨Classical.arbitrary _, hgain _⟩⟩

/-- **A level that does not reach every being a task affects cannot handle it** (L1). In particular the seceding
part's own level, which does not reach the remainder, cannot handle the secession. -/
theorem not_able_of_unreached {j : C.Level} {t : C.Task} {b : W.Being} (hb : b ∈ C.affected t)
    (hj : b ∉ C.scope j) : ¬ C.able j t :=
  fun h => hj (C.able_scope j t h hb)

/-- **The seceding part's own level cannot decide the secession** (step 5). A level that does not reach some being
of the remainder affected by the secession is not the level that decides it (`Decides` needs a level that reaches
everyone affected). -/
theorem part_level_cannot_decide {V : Levels C} {t : C.Task} {j : C.Level} {b : W.Being} (hb : b ∈ C.affected t)
    (hj : b ∉ C.scope j) : ¬ Decides C V t j :=
  fun h => hj (h.1.1 hb)

/-- **Secession is decided at a level containing both** (every chooser; premise U of Lex.Subsidiarity: a law leaving
a task with a level unable to handle it is beaten). If the task `t` (the secession) affects the seceding part `S` and
the remainder `R`, every justified law gives it to a level whose reach contains both. -/
theorem Justified.secession_level {l : C.Law} (h : C.Justified l) (hU : Subsidiarity.Unable C) {t : C.Task}
    {S R : Set W.Being} (hS : S ⊆ C.affected t) (hR : R ⊆ C.affected t) : S ∪ R ⊆ C.scope (C.assigned l t) :=
  fun _ hb => C.able_scope _ t (Subsidiarity.Justified.able_assigned h hU t) (Set.union_subset hS hR hb)

/-- **The same under the earlier form of P4** (`SubsidiaryCapable`): a subsidiary law gives a secession to a level whose
reach contains the part and the remainder. -/
theorem subsidiary_secession_level {move : C.Law → C.Task → C.Level → C.Law} {can : C.Level → C.Task → Prop}
    {l : C.Law} (hP4 : C.SubsidiaryCapable move can l) {t : C.Task} {S R : Set W.Being} (hS : S ⊆ C.affected t)
    (hR : R ⊆ C.affected t) : S ∪ R ⊆ C.scope (C.assigned l t) :=
  fun _ hb => (hP4 t).1.1 (Set.union_subset hS hR hb)

/-- **The level that decides reaches everyone affected** (step 5's `Decides`). -/
theorem decides_reaches {V : Levels C} {t : C.Task} {j : C.Level} (h : Decides C V t j) :
    C.affected t ⊆ C.scope j :=
  h.1.1

/-- **The remainder votes** (step 5). At the level that decides a secession, every affected party on the roll `E`,
the remainder's members included, is in the electorate. -/
theorem remainder_votes {V : Levels C} {t : C.Task} {j : C.Level} (h : Decides C V t j) {E : Finset W.Being}
    {b : W.Being} (hE : b ∈ E) (ha : b ∈ C.affected t) (hp : W.party b) : b ∈ electorate C t j E := by
  unfold electorate
  exact Finset.mem_filter.2 ⟨hE, ha, decides_reaches h ha, hp⟩

/-- **Recognition carries no weight of its own** (every chooser; Lex.International). Two feasible laws that give
every being the same welfare in every state, whatever polities they recognize, are both justified or both not: a
polity is recognized as a fact, as a level able to handle its tasks, not by a grant that changes any verdict. -/
theorem recognition_no_weight {l l' : C.Law} (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l' s b = C.welfare l s b) : C.Justified l ↔ C.Justified l' :=
  International.justified_iff_of_welfare hl hl' h

end Borders

/-! ## 3. Colonies' independence -/

/-- **When independence pays** (clean, exact). A colony has `N` tasks of government; a share `f` of them are its own
(delay-driven, or local), and the rest are shared with Earth. Independence saves the union's overhead `K`, and each
shared task is then handled by treaty at an extra cost `τ > 0`. It pays exactly when `f > 1 - K / (τ N)`. -/
theorem independence_iff {K τ N f : ℝ} (hτ : 0 < τ) (hN : 0 < N) :
    (1 - f) * N * τ < K ↔ 1 - K / (τ * N) < f := by
  have hτN : 0 < τ * N := mul_pos hτ hN
  have e : (1 - f) * N * τ = (1 - f) * (τ * N) := by ring
  rw [e, ← lt_div_iff₀ hτN]
  constructor <;> intro h <;> linarith

/-- **Once independence pays, it keeps paying as the colony's own share grows** (clean). -/
theorem independence_mono {K τ N f f' : ℝ} (hτ : 0 ≤ τ) (hN : 0 ≤ N) (h : (1 - f) * N * τ < K) (hf : f ≤ f') :
    (1 - f') * N * τ < K := by
  have : (1 - f') * N * τ ≤ (1 - f) * N * τ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN) hτ
  linarith

/-- **Most of government must be the colony's own** (clean). If the union's overhead is at most half what handling
every task by treaty would cost (`2 K ≤ τ N`), independence pays only when more than half of the colony's tasks
are its own. -/
theorem independence_majority {K τ N f : ℝ} (hτ : 0 < τ) (hN : 0 < N) (h2 : 2 * K ≤ τ * N)
    (h : (1 - f) * N * τ < K) : 1 / 2 < f := by
  have h1 := (independence_iff hτ hN).1 h
  have h3 : K / (τ * N) ≤ 1 / 2 := by
    rw [div_le_iff₀ (mul_pos hτ hN)]
    linarith
  linarith

/-! ## 4. Membership -/

section Membership

open Classical

variable {W : World} {C : Contract W}

/-- **No statelessness** (every chooser; premise `Unharmed`). Let `l` leave the being `b` without membership of any
polity and `l'` register it (a guaranteed place: no restriction on its entry or residence there stands). If
registering it harms no other being (votes and benefits follow residence) and `b` is no worse off and better off in
some state (where it would otherwise have nowhere it may always enter), `l` is not justified. -/
theorem stateless_not_justified {l l' : C.Law} {b : W.Being} (hl' : l' ∈ C.feasible) (hu : Unharmed C l l' b)
    (hself : ∀ s, C.welfare l s b ≤ C.welfare l' s b) (hgain : ∃ s, C.welfare l s b < C.welfare l' s b) :
    ¬ C.Justified l :=
  not_justified_of_unharmed hl' hu hself hgain

/-- **Multiple membership is free** (every chooser; the derived P7; premise `Unharmed`). A ban on a further
membership whose lift harms no other being (a member votes and draws benefits only where it resides) and helps the
being in some state breaks P7 in its derived form. -/
theorem dual_ban_rejected (L : Liberties C) {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x)
    (hf : L.lift l b x ∈ C.feasible) (hu : Unharmed C l (L.lift l b x) b)
    (hself : ∀ s, ¬ L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b)
    (hgain : ∃ s, C.welfare l s b < C.welfare (L.lift l b x) s b) :
    ¬ C.ExAnteFreedom L.competent L.lift l :=
  International.restriction_rejected L hx hf hu hself hgain

/-- **A being votes where its body or hardware is** (premise `International.Territorial`: each level reaches exactly
the beings whose body or hardware is in its territory). At any level, a being is in step 5's electorate exactly when
it is on the roll, affected, placed in the level's territory, and a party. -/
theorem electorate_territorial {terr : C.Level → Set Place} (hT : International.Territorial C terr) (t : C.Task)
    (j : C.Level) (E : Finset W.Being) (b : W.Being) :
    b ∈ electorate C t j E ↔ b ∈ E ∧ b ∈ C.affected t ∧ W.place b ∈ terr j ∧ W.party b := by
  unfold electorate
  rw [Finset.mem_filter, hT.scope_eq]

/-- **Residence, not kind or substrate, places the vote** (premise `International.Territorial`). Two beings at the
same place (a being living purely in cyberspace and a being in a body where its hardware is, or two colonists),
both on the roll, affected and parties, are in the electorate of the same levels. -/
theorem same_place_same_electorate {terr : C.Level → Set Place} (hT : International.Territorial C terr)
    {t : C.Task} {E : Finset W.Being} {b b' : W.Being} (hp : W.place b = W.place b') (hE : b ∈ E) (hE' : b' ∈ E)
    (ha : b ∈ C.affected t) (ha' : b' ∈ C.affected t) (hb : W.party b) (hb' : W.party b') (j : C.Level) :
    b ∈ electorate C t j E ↔ b' ∈ electorate C t j E := by
  rw [electorate_territorial hT, electorate_territorial hT, hp]
  exact ⟨fun h => ⟨hE', ha', h.2.2.1, hb'⟩, fun h => ⟨hE, ha, h.2.2.1, hb⟩⟩

/-- **Every voter lives in the level's territory** (the core's `Territory`: every being a level reaches is
in its territory). The one direction of `electorate_territorial` that the core's
`Territory` gives by itself. -/
theorem electorate_in_territory {V : Levels C} (T : Territory V) {t : C.Task} {j : C.Level} {E : Finset W.Being}
    {b : W.Being} (h : b ∈ electorate C t j E) : W.place b ∈ T.territory j :=
  T.scope_in j b (Finset.mem_filter.1 h).2.2.1

/-- **`electorate_territorial` stated with the core's `Territory`**. `International.Territorial` is the
exact form of the premise (each level reaches exactly the beings placed in its territory); read with a `Territory`'s
territories, a being is in step 5's electorate exactly when it is on the roll, affected, in the territory, and a
party. -/
theorem electorate_territory {V : Levels C} (T : Territory V) (hT : International.Territorial C T.territory)
    (t : C.Task) (j : C.Level) (E : Finset W.Being) (b : W.Being) :
    b ∈ electorate C t j E ↔ b ∈ E ∧ b ∈ C.affected t ∧ W.place b ∈ T.territory j ∧ W.party b :=
  electorate_territorial hT t j E b

end Membership

/-! ## 5. The right to leave, and exit as a check -/

section Leave

open Classical

variable {W : World} {C : Contract W}

/-- **A restriction on leaving fails the freedom step where the leaver gains at least its net fiscal
contribution** (the cascade's step 1, utilitarian, as the step is). Let `l` keep `b` from leaving (its liberty `x`),
the lift be feasible and never make `b` worse off. If over every horizon the others' expected losses from its
leaving, at their standing, add up to no more than `b`'s net fiscal contribution `τ` at `b`'s standing (the taxes it
would have paid less the services it would have drawn: a pecuniary effect), and `b`'s expected gain from leaving is
at least `τ`, then `l` fails the strict weighing. -/
theorem leave_fails_weighing (L : Liberties C) {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x)
    (hf : L.lift l b x ∈ C.feasible) (hsov : ∀ s, C.welfare l s b ≤ C.welfare (L.lift l b x) s b) {τ : ℝ}
    (hfisc : ∀ T, W.gen b ≤ T → ∑ c ∈ (W.upto T).erase b,
      C.chance c * (C.expWelfare l c - C.expWelfare (L.lift l b x) c) ≤ C.chance b * τ)
    (hgain : τ ≤ C.expWelfare (L.lift l b x) b - C.expWelfare l b) :
    ¬ WeighedFreedomStrict C L.competent L.lift l := by
  intro h
  obtain ⟨T, hT, hTb⟩ := ((International.WeighedFreedomStrict.movement L h hx hf hsov).and
    (eventually_ge_atTop (W.gen b))).exists
  have h1 := hfisc T hTb
  have h2 := mul_le_mul_of_nonneg_left hgain (C.chance_pos b).le
  linarith

/-- **A charge that makes the others whole beats a ban on leaving** (every chooser; Pareto). If a feasible law lets
`b` leave against a charge that leaves every other being no worse off than the ban does, and `b` no worse off and
better off in some state (where its gain from leaving exceeds the charge), the ban is not justified. The size of any
such charge is Lex.TaxInternational's (exit taxes). -/
theorem charge_beats_ban {lB lK : C.Law} {b : W.Being} (hK : lK ∈ C.feasible) (hu : Unharmed C lB lK b)
    (hself : ∀ s, C.welfare lB s b ≤ C.welfare lK s b) (hgain : ∃ s, C.welfare lB s b < C.welfare lK s b) :
    ¬ C.Justified lB :=
  not_justified_of_unharmed hK hu hself hgain

end Leave

/-- **What a bad government takes from a resident who can leave** (clean). It demands `x`; the resident, who can
leave at cost `e`, pays when `x ≤ e` and leaves otherwise, taking its base with it. -/
noncomputable def take (e x : ℝ) : ℝ := if x ≤ e then x else 0

/-- **Exit caps extraction** (clean; Hirschman). Whatever it demands up to its means `X`, a government facing exit at
cost `e ≥ 0` gets at most `min X e`. -/
theorem take_le_min {e X x : ℝ} (he : 0 ≤ e) (hx : x ≤ X) : take e x ≤ min X e := by
  unfold take
  split_ifs with h
  · exact le_min hx h
  · exact le_min (by linarith) he

/-- **And it gets exactly that by demanding it** (clean): the bad government's best demand is `min X e`, so a resident
who stays loses `min X e`, never more than the cost of leaving. -/
theorem take_min {e X : ℝ} : take e (min X e) = min X e := by
  unfold take
  split_ifs with h
  · rfl
  · exact absurd (min_le_right X e) h

/-! `ExitCap` (the premise that exit caps what a polity imposes) and its lemmas moved to the core
(`Contract.ExitCap`), for `Lex.Associations`. -/

/-! ## 6. Fiscal federalism -/

/-! ### (a) Equalization as insurance across regions -/

/-- **Effort follows the share kept** (clean). A region that keeps `κ` of each unit its base gains, and bears effort
`e` at cost `e²/2`, gains at most `κ²/2`, at `e = κ`. -/
theorem effort_le (κ e : ℝ) : κ * e - e ^ 2 / 2 ≤ κ * κ - κ ^ 2 / 2 := by
  nlinarith [sq_nonneg (e - κ)]

/-- **Capacity equalization keeps the incentive** (clean). With a transfer `ā - a` fixed by formula on the region's
capacity `a` (what its base would be at a standard effort), the region keeps all of its marginal base: its net
`a + e + (ā - a) - e²/2` is largest at full effort `e = 1`, where it is `ā + 1/2` for every region. -/
theorem capacity_effort (a abar e : ℝ) :
    a + e + (abar - a) - e ^ 2 / 2 ≤ a + 1 + (abar - a) - 1 ^ 2 / 2 ∧ a + 1 + (abar - a) - 1 ^ 2 / 2 = abar + 1 / 2 :=
  ⟨by nlinarith [sq_nonneg (e - 1)], by ring⟩

/-- **Revenue equalization blunts it** (clean). Equalizing revenue at rate `θ` leaves a region `1 - θ` of its marginal
base, so it exerts `1 - θ` (`effort_le`) and its effort yields `θ²/2` less than at full effort. -/
theorem revenue_loss (θ : ℝ) : (1 * 1 - 1 ^ 2 / 2) - ((1 - θ) - (1 - θ) ^ 2 / 2) = θ ^ 2 / 2 := by
  ring

/-- **A region's welfare under revenue equalization at rate `θ`** (clean): `ā + (1 - θ)(a - ā) + (1 - θ²)/2`, for a
region of capacity `a` among regions of mean capacity `ā`, each small enough to take the mean as given. -/
noncomputable def regionW (abar a θ : ℝ) : ℝ := abar + (1 - θ) * (a - abar) + (1 - θ ^ 2) / 2

/-- **Where `regionW` comes from** (clean). A region keeping `1 - θ` of its own base `a + e` and receiving `θ` of the
mean base `ā + e` (every region exerting the effort `e = 1 - θ` the rate induces) has, net of effort, `regionW`. -/
theorem regionW_eq (abar a θ : ℝ) :
    (1 - θ) * (a + (1 - θ)) + θ * (abar + (1 - θ)) - (1 - θ) ^ 2 / 2 = regionW abar a θ := by
  unfold regionW
  ring

/-- **Full revenue equalization is dominated where no region is far below the mean** (clean). At `θ = 1` every
region gets `ā` and no one exerts effort. A rate `θ < 1` gives a region strictly more whenever
`a - ā + (1 + θ)/2 > 0`; if that holds for every region, every region strictly prefers `θ`. -/
theorem full_revenue_dominated {abar a θ : ℝ} (hθ : θ < 1) (ha : 0 < a - abar + (1 + θ) / 2) :
    regionW abar a 1 < regionW abar a θ := by
  have e : regionW abar a θ - regionW abar a 1 = (1 - θ) * (a - abar + (1 + θ) / 2) := by
    unfold regionW
    ring
  have : 0 < (1 - θ) * (a - abar + (1 + θ) / 2) := mul_pos (by linarith) ha
  linarith

/-- **The utilitarian wants no revenue equalization** (clean). For two regions at `ā ± d`, the sum of their welfare
under rate `θ ≠ 0` is strictly below its value with no equalization: equalizing revenue costs effort and, at a
linear valuation, insures nothing. -/
theorem pair_util_split {abar d θ : ℝ} (hθ : θ ≠ 0) :
    regionW abar (abar + d) θ + regionW abar (abar - d) θ < regionW abar (abar + d) 0 + regionW abar (abar - d) 0 := by
  have : 0 < θ ^ 2 := by positivity
  unfold regionW
  nlinarith

/-- **The maximin chooser wants some** (clean). The poorer region, at `ā - d` with `0 < d`, is strictly better off at
the rate `θ = d` than with none, by `d²/2`. With capacity not measurable, the choosers split on the rate. -/
theorem maximin_split {abar d : ℝ} (hd : 0 < d) :
    regionW abar (abar - d) 0 < regionW abar (abar - d) d := by
  have e : regionW abar (abar - d) d - regionW abar (abar - d) 0 = d ^ 2 / 2 := by
    unfold regionW
    ring
  have : 0 < d ^ 2 / 2 := by positivity
  linarith

section Equalization

variable {W : World} {C : Contract W}

/-- **Under any scheme the regions' total is at most the capacity-equalized level times their number.** If every
being of `G` gets a common part `c0 s`, its region's capacity `a b`, the yield of effort `e s b` less its cost
`(e s b)²/2`, and a transfer `τ s b`, the transfers balancing within `G`, then the total of `G` is at most
`|G| (c0 s + ā + 1/2)`, `ā` the mean capacity: effort yields at most `1/2` net (`effort_le`), and transfers add
nothing in total. -/
theorem capacity_mean {G : Finset W.Being} {l : C.Law} {c0 : C.State → ℝ} {a : W.Being → ℝ}
    {e τ : C.State → W.Being → ℝ}
    (hl : ∀ s, ∀ b ∈ G, C.welfare l s b = c0 s + a b + e s b - e s b ^ 2 / 2 + τ s b)
    (hτ : ∀ s, ∑ b ∈ G, τ s b = 0) (s : C.State) :
    ∑ b ∈ G, C.welfare l s b ≤ G.card * (c0 s + (∑ b ∈ G, a b) / G.card + 1 / 2) := by
  have h1 : ∑ b ∈ G, C.welfare l s b ≤ ∑ b ∈ G, (c0 s + 1 / 2 + a b + τ s b) :=
    Finset.sum_le_sum fun b hb => by rw [hl s b hb]; nlinarith [sq_nonneg (e s b - 1)]
  have h2 : ∑ b ∈ G, (c0 s + 1 / 2 + a b + τ s b) = G.card * (c0 s + 1 / 2) + ∑ b ∈ G, a b + ∑ b ∈ G, τ s b := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hτ s] at h2
  rcases G.eq_empty_or_nonempty with hG | hG
  · subst hG
    simp
  · have hc : (G.card : ℝ) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
    have h3 : (G.card : ℝ) * ((∑ b ∈ G, a b) / G.card) = ∑ b ∈ G, a b := mul_div_cancel₀ _ hc
    have h4 : (G.card : ℝ) * (c0 s + (∑ b ∈ G, a b) / G.card + 1 / 2) =
        G.card * (c0 s + 1 / 2) + G.card * ((∑ b ∈ G, a b) / G.card) := by ring
    rw [h4, h3]
    linarith

/-- **Equalizing capacity by formula is weakly preferred by every chooser to any scheme** (premise: the capacity of
each region is measurable by formula, so `lC` is a law). Let the beings of `G` weigh the same. Under any law `l`, each
gets a common part `c0 s`, its region's capacity `a b`, the yield of its region's effort `e s b` less its cost
`(e s b)²/2`, and a transfer `τ s b`, the transfers balancing within `G`. Under `lC` each gets
`c0 s + ā + 1/2`, `ā` the mean capacity: capacity equalized, full effort (`capacity_effort`). Then every chooser
weakly prefers `lC`, whatever transfers and efforts `l` has. -/
theorem capacity_equalization_prefers {G : Finset W.Being} {w0 : ℝ} (hch : ∀ b ∈ G, C.chance b = w0) {l lC : C.Law}
    {c0 : C.State → ℝ} {a : W.Being → ℝ} {e τ : C.State → W.Being → ℝ}
    (hl : ∀ s, ∀ b ∈ G, C.welfare l s b = c0 s + a b + e s b - e s b ^ 2 / 2 + τ s b)
    (hτ : ∀ s, ∑ b ∈ G, τ s b = 0)
    (hC : ∀ s, ∀ b ∈ G, C.welfare lC s b = c0 s + (∑ b ∈ G, a b) / G.card + 1 / 2)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare lC s b) : C.Prefers lC l :=
  prefers_of_equalize hch hC (capacity_mean hl hτ) hout

/-- **Equalizing capacity by formula is superior** (every chooser weakly, a maximin-type chooser strictly) to any
scheme of balanced transfers and efforts that leaves some being below the capacity-equalized level in some state:
to no equalization where capacities differ, and to revenue equalization (whose blunted effort lowers the total). The
scheme is then not justified. -/
theorem capacity_equalization_superior {G : Finset W.Being} {w0 : ℝ} (hch : ∀ b ∈ G, C.chance b = w0)
    {l lC : C.Law} (hlC : lC ∈ C.feasible) {c0 : C.State → ℝ} {a : W.Being → ℝ} {e τ : C.State → W.Being → ℝ}
    (hl : ∀ s, ∀ b ∈ G, C.welfare l s b = c0 s + a b + e s b - e s b ^ 2 / 2 + τ s b)
    (hτ : ∀ s, ∑ b ∈ G, τ s b = 0)
    (hC : ∀ s, ∀ b ∈ G, C.welfare lC s b = c0 s + (∑ b ∈ G, a b) / G.card + 1 / 2)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare lC s b)
    (hgap : ∃ s, ∃ b ∈ G, C.welfare l s b < c0 s + (∑ b ∈ G, a b) / G.card + 1 / 2) :
    C.Superior lC l ∧ ¬ C.Justified l :=
  equal_shares_superior hch hlC hC (capacity_mean hl hτ) hout hgap

end Equalization

/-! ### (b) Soft budget constraints and the no-bailout rule (Qian and Weingast) -/

/-- **A region's own net from borrowing `D`** (clean) when it bears `ρ` per unit of debt at the margin: the benefit
`D - D²/2` of spending it now less `ρ D`. -/
noncomputable def borrowNet (ρ D : ℝ) : ℝ := D - D ^ 2 / 2 - ρ * D

/-- **A region borrows where its margin meets the cost it bears** (clean): `1 - ρ` is its best debt. -/
theorem borrow_le (ρ D : ℝ) : borrowNet ρ D ≤ borrowNet ρ (1 - ρ) := by
  unfold borrowNet
  nlinarith [sq_nonneg (D - (1 - ρ))]

/-- **The price of debt a region sees under bailouts** (clean). If its debt (repaid at the factor `R`) is bailed out
with chance `β`, the bailout falling on all `n` regions alike, the region bears `(1 - β) R + β R / n` per unit:
`perceived R β n = R (1 - β (n - 1) / n)`. -/
noncomputable def perceived (R β : ℝ) (n : ℕ) : ℝ := R * (1 - β * (n - 1) / n)

/-- The region's own margin is `perceived` (clean). -/
theorem own_margin (R β : ℝ) {n : ℕ} (hn : (n : ℝ) ≠ 0) : (1 - β) * R + β * R / n = perceived R β n := by
  unfold perceived
  field_simp
  ring

/-- **The common pool** (clean). When every region borrows `D`, each pays its own share `(1 - β) R D` and a `1/n`
share of all `n` bailouts, `β R / n · n D`: in all `R D`, the full cost. -/
theorem region_cost (R β D : ℝ) {n : ℕ} (hn : (n : ℝ) ≠ 0) : (1 - β) * R * D + β * R / n * (n * D) = R * D := by
  field_simp
  ring

/-- **Bailouts make debt look cheaper** (clean): with a positive bailout chance and at least two regions, the
perceived price is strictly below the true one. -/
theorem perceived_lt {R β : ℝ} {n : ℕ} (hR : 0 < R) (hβ : 0 < β) (hn : 2 ≤ n) : perceived R β n < R := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < β * (n - 1) / n := by
    have : (0 : ℝ) < n - 1 := by linarith
    positivity
  unfold perceived
  nlinarith

/-- **Every region loses from the soft budget constraint** (clean). Each region borrows `1 - ρ` (its best reply at
the perceived price) but bears the full cost (`region_cost`), so each gets `borrowNet R (1 - ρ)`, which falls short of
what the efficient debt `1 - R` gives by `(R - ρ)²/2`. -/
theorem soft_loss (R ρ : ℝ) : borrowNet R (1 - R) - borrowNet R (1 - ρ) = (R - ρ) ^ 2 / 2 := by
  unfold borrowNet
  ring

/-- **Ex post, a bailout is tempting** (every chooser). Once a region's debt is sunk and it cannot pay, spreading its
loss `L ≥ 0` evenly over two regions is weakly preferred by every chooser to leaving it where it falls (insurance:
`Contract.spread_le`). This is why the no-bailout rule must be part of the law, fixed before the state is known, and
not left to discretion: ex ante the rule is better for every region (`SoftBudget.paretoBetter`), ex post the bailout
looks better. -/
theorem bailout_tempting {φ : ℝ → ℝ} (hφ : Chooser φ) {L : ℝ} (hL : 0 ≤ L) :
    φ (-L) + φ 0 ≤ φ (-L / 2) + φ (-L / 2) :=
  spread_le hφ (by linarith) (by linarith) (by linarith)

/-- **A debt limit restores the efficient debt, whatever the bailout chance** (clean). With the limit at the
efficient debt `1 - R`, a region that sees the price `ρ ≤ R` does best by borrowing up to the limit: no debt within
it gives the region more. -/
theorem debt_limit {ρ R D : ℝ} (hρR : ρ ≤ R) (hD : D ≤ 1 - R) : borrowNet ρ D ≤ borrowNet ρ (1 - R) := by
  unfold borrowNet
  nlinarith [mul_nonneg (sub_nonneg.2 hD) (by linarith : (0 : ℝ) ≤ (1 - ρ) - ((1 - R) + D) / 2)]

section SoftBudget

variable {W : World} {C : Contract W}

/-- **Premise (the soft budget constraint).** The beings of the regions `G` get, under `lS` (bailouts at the upper
level's discretion), a base `base s b` plus what borrowing at the perceived price `ρ` leaves them once the common pool
is paid (`borrowNet R (1 - ρ)`); under `lH` (no bailout, or a debt limit at `1 - R`), the base plus
`borrowNet R (1 - R)`. Every other being fares alike. -/
structure SoftBudget (C : Contract W) (lS lH : C.Law) (G : Finset W.Being) (R ρ : ℝ)
    (base : C.State → W.Being → ℝ) : Prop where
  soft : ∀ s, ∀ b ∈ G, C.welfare lS s b = base s b + borrowNet R (1 - ρ)
  hard : ∀ s, ∀ b ∈ G, C.welfare lH s b = base s b + borrowNet R (1 - R)
  out : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lH s b

namespace SoftBudget

variable {lS lH : C.Law} {G : Finset W.Being} {R ρ : ℝ} {base : C.State → W.Being → ℝ}

/-- **The hard budget constraint is better for every region's beings and worse for none** (`soft_loss`) wherever
bailouts are expected (`ρ ≠ R`). -/
theorem paretoBetter [Nonempty C.State] (h : SoftBudget C lS lH G R ρ base) (hG : G.Nonempty) (hρ : ρ ≠ R) :
    C.ParetoBetter lH lS := by
  have hgap : 0 < (R - ρ) ^ 2 / 2 := by
    have : R - ρ ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
    positivity
  have key : borrowNet R (1 - ρ) < borrowNet R (1 - R) := by linarith [soft_loss R ρ]
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ G
    · rw [h.soft s b hb, h.hard s b hb]
      linarith
    · rw [h.out s b hb]
  · obtain ⟨b, hb⟩ := hG
    exact ⟨Classical.arbitrary _, b, by rw [h.soft _ b hb, h.hard _ b hb]; linarith⟩

/-- **Bailouts at discretion are not justified** (every chooser) where a no-bailout rule, or a debt limit at the
efficient debt (`debt_limit`), is feasible. -/
theorem not_justified [Nonempty C.State] (h : SoftBudget C lS lH G R ρ base) (hG : G.Nonempty) (hρ : ρ ≠ R)
    (hH : lH ∈ C.feasible) : ¬ C.Justified lS :=
  fun hj => hj.efficient ⟨lH, hH, h.paretoBetter hG hρ⟩

/-- **Without a bailout expectation there is nothing to fix** (the premise is needed): where the perceived price is
the true one, the two laws give every being the same, and the hard constraint is not superior. -/
theorem idle (h : SoftBudget C lS lH G R ρ base) (hρ : ρ = R) : ¬ C.Superior lH lS := by
  refine not_superior_of_le fun s b => ?_
  by_cases hb : b ∈ G
  · rw [h.soft s b hb, h.hard s b hb, hρ]
  · rw [h.out s b hb]

end SoftBudget

end SoftBudget

/-! ### (c) Unfunded mandates -/

/-- **The level that does not bear a mandate's cost orders at least as much** (clean; any benefit function, no
smoothness; `International.le_of_argmax`). If `qF` is best for the level that bears the cost `c > 0` per unit
(`B q - c q`) and `qU` for a level that does not (`B q`), on the same options, then `qF ≤ qU`. -/
theorem unfunded_ge {D : Set ℝ} {B : ℝ → ℝ} {c qF qU : ℝ} (hc : 0 < c) (hF : qF ∈ D) (hU : qU ∈ D)
    (hFmax : ∀ z ∈ D, B z - c * z ≤ B qF - c * qF) (hUmax : ∀ z ∈ D, B z ≤ B qU) : qF ≤ qU :=
  International.le_of_argmax (c := fun z => -B z) (β := -c) (β' := 0) (by linarith) hF hU
    (fun z hz => by have := hFmax z hz; simp only [neg_mul, sub_neg_eq_add]; linarith)
    (fun z hz => by have := hUmax z hz; simp only [zero_mul, sub_neg_eq_add]; linarith)

/-- **The loss from an unfunded mandate** (clean; quadratic benefit `b q - q²/2`, cost `c` per unit): the deciding
level orders `b`, the efficient amount is `b - c`, and the total falls short by `c²/2`. -/
theorem mandate_loss (b c : ℝ) :
    (b * (b - c) - (b - c) ^ 2 / 2 - c * (b - c)) - (b * b - b ^ 2 / 2 - c * b) = c ^ 2 / 2 := by
  ring

/-! ### Grants by formula, not by discretion or by spending (007.35) -/

/-- **A grant that grows with spending lowers its price** (clean). With value `v g - g²/2` of public spending `g` and
a grant paying `m` per unit spent, the region pays `1 - m` per unit and chooses `g = v - 1 + m`. -/
theorem matching_choice (v m g : ℝ) :
    v * g - g ^ 2 / 2 - (1 - m) * g ≤ v * (v - 1 + m) - (v - 1 + m) ^ 2 / 2 - (1 - m) * (v - 1 + m) := by
  nlinarith [sq_nonneg (g - (v - 1 + m))]

/-- **And loses `m²/2` of the total** (clean; the flypaper effect's mechanism): counting the whole cost of spending,
the region's choice under the matching grant falls short of the efficient spending `v - 1` by `m²/2`. A lump-sum
grant by formula, which does not change the price, loses nothing. -/
theorem matching_loss (v m : ℝ) :
    (v * (v - 1) - (v - 1) ^ 2 / 2 - (v - 1)) - (v * (v - 1 + m) - (v - 1 + m) ^ 2 / 2 - (v - 1 + m)) =
      m ^ 2 / 2 := by
  ring

/-- **Grants by formula beat grants at discretion** (every chooser weakly, the utilitarian strictly;
`Elections.Contest`, Tullock). Where the same grants could be paid by a formula fixed in advance, granting them at an
office's discretion only adds what the regions spend on seeking them, and is not justified. -/
theorem formula_over_discretion {W : World} {C : Contract W} [Nonempty C.State] {lD lR : C.Law}
    (K : Elections.Contest C lD lR) (hR : lR ∈ C.feasible) : C.Superior lR lD ∧ ¬ C.Justified lD :=
  ⟨K.rule_superior, K.discretion_not_justified hR⟩

/-! ## 7. Models

One world of four beings: `0` an individual of region A; `1` an individual and `2` an AI living purely in cyberspace,
on hardware on Earth, of region B (all of the present generation, on Earth); `3` an individual of the next generation,
in a colony. Four states; in state `s` the actor `s` is bad, and no other, so each is bad with chance `1/4` (G3).
Levels: `0` region A's (reaching `0`), `1` region B's (`1`, `2`), `2` Earth's (`0`–`2`), `3` the interplanetary level
(everyone), `4` a cyber club reaching the AI alone (no territory of its own); one level is smaller than another when
its reach is strictly contained in the other's. Tasks: `0` a secession of region A (affecting `0`–`2`), `1` a
colony's independence (affecting everyone), `2` the cyber club's own affairs (affecting the AI). A model is a
`Contract` over this world given by a welfare table. -/

namespace Models

/-- Kinds: three individuals and an AI. -/
def kindP : Fin 4 → Kind := ![.human, .human, .ai, .human]

/-- Substrates: the AI lives purely in cyberspace. -/
def substrateP : Fin 4 → Substrate := ![.body, .body, .cyber, .body]

/-- Places: the colonist is in a colony; the AI's hardware is on Earth. -/
def placeP : Fin 4 → Place := ![.earth, .earth, .earth, .colony 0]

/-- Generations: the colonist is of the next generation. -/
def genP : Fin 4 → ℕ := ![0, 0, 0, 1]

/-- The world of the models. -/
abbrev world : World where
  Being := Fin 4
  Entity := Empty
  kind := kindP
  substrate := substrateP
  place := placeP
  gen := genP
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := ∅
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 4
  lineage b := b
  lives := fun b => by fin_cases b <;> simp [kindP, substrateP, Kind.Lives]
  entity_backed := fun e => e.elim
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun b hb => by fin_cases b <;> simp_all [kindP]
  earth_now := fun b hb => by fin_cases b <;> simp_all [genP, placeP]
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

/-- The levels' reach: region A's, region B's, Earth's, the interplanetary level's, the cyber club's. -/
def lvScope : Fin 5 → Finset (Fin 4) := ![{0}, {1, 2}, {0, 1, 2}, Finset.univ, {2}]

/-- The beings each task affects: region A's secession, the colony's independence, the cyber club's affairs. -/
def tkAff : Fin 3 → Finset (Fin 4) := ![{0, 1, 2}, Finset.univ, {2}]

/-- **The contract of a model** with laws `L`, feasible laws `feas`, welfare table `w` and liberties `fr`. Every being
has chance and standing 1; the four states are equally likely; welfare is resources less suffering; a level is able
to handle a task when it reaches everyone the task affects; every task sits with the interplanetary level. -/
noncomputable abbrev mk (L : Type) (feas : Set L) (w : L → Fin 4 → Fin 4 → ℝ) (fr : L → Fin 4 → Unit → Prop) :
    Contract world where
  Law := L
  feasible := feas
  State := Fin 4
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := b = s
  bad_actor _ _ _ := trivial
  some_bad s := ⟨s, rfl⟩
  some_good s := ⟨s + 1, trivial, by fin_cases s <;> decide⟩
  bad_possible b _ := ⟨⟨b, rfl⟩, b + 1, by fin_cases b <;> decide⟩
  bad_chance_eq b b' _ _ := by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_four]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by
    have : (world.finite_lineage L).toFinset = {L} := by ext; simp
    rw [this, Finset.sum_singleton]
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower b _ hb _ := by fin_cases b <;> simp_all [kindP]
  welfare l s b := w l s b
  suffering l s b := max (-(w l s b)) 0
  share l s b := max (w l s b) 0
  good _ x _ := x
  env l s _ _ := ∑ c : Fin 4, max (w l s c) 0
  use l s _ _ := ∑ c : Fin 4, max (w l s c) 0
  regen _ x := 2 * x
  suffering_nonneg _ _ _ := le_max_right _ _
  suffering_sentient _ _ _ h := (h trivial).elim
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq l s b := (max_zero_sub_eq_self (w l s b)).symm
  good_mono_share _ _ _ _ h := h
  good_mono_env _ _ _ _ _ := le_rfl
  use_nonneg _ _ _ _ := Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_nonneg _ _ _ _ := Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_step _ _ _ _ := by ring
  regen_mono _ a b h := by show 2 * a ≤ 2 * b; linarith
  share_nonneg _ _ _ := le_max_right _ _
  budget _ _ _ _ g _ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ g) fun _ _ _ => le_max_right _ _
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := w l s b
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by norm_num
  holds _ _ _ := True
  free := fr
  Measure := Empty
  inForce _ _ := False
  without _ m := m.elim
  without_feasible _ m _ _ := m.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := ∅
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Fin 5
  Task := Fin 3
  smaller j k := lvScope j ⊂ lvScope k
  scope j := ↑(lvScope j)
  affected t := ↑(tkAff t)
  able j t := tkAff t ⊆ lvScope j
  assigned _ _ := 3
  smaller_scope _ _ h := Finset.coe_subset.2 h.subset
  smaller_irrefl _ h := ssubset_irrefl _ h
  able_scope _ _ h := Finset.coe_subset.2 h

variable {L : Type} {feas : Set L} {w : L → Fin 4 → Fin 4 → ℝ} {fr : L → Fin 4 → Unit → Prop}

/-- Over every horizon from 1 on, the veil reaches all four beings. -/
theorem mk_upto {T : ℕ} (hT : 1 ≤ T) : world.upto T = Finset.univ := by
  ext b
  refine ⟨fun _ => Finset.mem_univ b, fun _ => world.mem_upto.2 ?_⟩
  exact (show genP b ≤ 1 by fin_cases b <;> decide).trans hT

/-- A law's worth to a chooser, over every horizon from 1 on: the sum of the chooser's values over states and beings. -/
theorem mk_value {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : L) :
    (mk L feas w fr).value T φ l = ∑ s : Fin 4, ∑ b : Fin 4, φ (w l s b) := by
  unfold Contract.value
  rw [mk_upto hT]
  simp

/-- A being's expected welfare: the sum over the four states. -/
theorem mk_expWelfare (l : L) (b : Fin 4) : (mk L feas w fr).expWelfare l b = ∑ s : Fin 4, w l s b := by
  simp [Contract.expWelfare]

/-- Every actor is bad with chance 1 (of total weight 4). -/
theorem mk_pBad (b : Fin 4) : Contract.pBad (mk L feas w fr) b = 1 := by
  unfold Contract.pBad
  rw [Finset.sum_filter]
  fin_cases b <;> simp

/-- **G3 holds in every model**: each actor is bad with chance `1/4 < 1/2`. -/
theorem mk_badMinority : BadMinority (mk L feas w fr) :=
  ⟨fun b _ => by rw [mk_pBad]; simp; norm_num⟩

/-- **The levels of the models** (`able`, `smaller`): region A's own level cannot handle its secession (it does not
reach the remainder), Earth's can; the cyber club, which has no territory of its own, can handle its own affairs and
is smaller than region B's level. -/
theorem levels_model :
    ¬ (mk L feas w fr).able 0 0 ∧ (mk L feas w fr).able 2 0 ∧ (mk L feas w fr).able 3 1 ∧
      (mk L feas w fr).able 4 2 ∧ (mk L feas w fr).smaller 4 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ¬ tkAff 0 ⊆ lvScope 0
    decide
  · show tkAff 0 ⊆ lvScope 2
    decide
  · show tkAff 1 ⊆ lvScope 3
    decide
  · show tkAff 2 ⊆ lvScope 4
    decide
  · show lvScope 4 ⊂ lvScope 1
    decide

/-! ### Laws with transfers: the secession models -/

/-- Laws with transfers: a base law (`false` the union, `true` the secession) and a transfer to each being in each
state. -/
abbrev TL := Bool × (Fin 4 → Fin 4 → ℝ)

/-- The feasible laws: transfers balance in every state. -/
def balanced : Set TL := {l | ∀ s, ∑ b, l.2 s b = 0}

/-- Welfare under a law with transfers: the base law's, plus the transfer. -/
noncomputable def tw (base : Bool → Fin 4 → ℝ) (l : TL) (s b : Fin 4) : ℝ := base l.1 b + l.2 s b

/-- The contract with transfers over the base welfare `base`. -/
noncomputable abbrev mkT (base : Bool → Fin 4 → ℝ) : Contract world := mk TL balanced (tw base) (fun _ _ _ => True)

/-- **The transfers premise holds in every model with transfers**, for every group: any balanced transfers within the
group, added to a feasible law, give a feasible law. -/
theorem mkT_transfers (base : Bool → Fin 4 → ℝ) (G : Finset (Fin 4)) : Transfers (mkT base) G := by
  intro l' hl' τ hτ
  refine ⟨(l'.1, fun s b => l'.2 s b + if b ∈ G then τ s b else 0), ?_, ?_⟩
  · intro s
    show ∑ b, (l'.2 s b + if b ∈ G then τ s b else 0) = 0
    rw [Finset.sum_add_distrib, hl' s, Finset.sum_ite_mem, Finset.univ_inter, zero_add]
    exact hτ s
  · intro s b
    show tw base _ s b = tw base l' s b + _
    simp only [tw]
    split_ifs <;> ring

/-- With transfers, a law that gives no being more than the level `m` in total (`4 m`) can give all at least `m` only
by giving each exactly `m`. -/
theorem mkT_top {base : Bool → Fin 4 → ℝ} {m : ℝ} (hb : ∀ β, ∑ b, base β b ≤ 4 * m) :
    ∀ l' ∈ (mkT base).feasible, (∀ s b, m ≤ (mkT base).welfare l' s b) → ∀ s b, (mkT base).welfare l' s b = m := by
  intro l' hl' hge s b
  have hsum : ∑ c, tw base l' s c ≤ 4 * m := by
    simp only [tw, Finset.sum_add_distrib]
    rw [hl' s]
    linarith [hb l'.1]
  have h0 : m ≤ tw base l' s 0 := hge s 0
  have h1 : m ≤ tw base l' s 1 := hge s 1
  have h2 : m ≤ tw base l' s 2 := hge s 2
  have h3 : m ≤ tw base l' s 3 := hge s 3
  rw [Fin.sum_univ_four] at hsum
  show tw base l' s b = m
  fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- The base welfare of the secession models: under the union everyone gets 0; under secession the seceding being `0`
gets `g`, the remainder `1` and `2` lose 1 each, the colonist is untouched. -/
noncomputable def baseS (g : ℝ) : Bool → Fin 4 → ℝ
  | false => fun _ => 0
  | true => ![g, -1, -1, 0]

/-- **Model S1: the part gains less than the remainder loses** (`g = 1`). The transfers premise holds; the union with
no transfers is justified; region A's member alone would vote for secession (positive margin among `{0}`), yet the
secession is not justified; G3 holds. -/
theorem s1_results :
    Transfers (mkT (baseS 1)) Finset.univ ∧ (mkT (baseS 1)).Justified (false, 0) ∧
      0 < margin (mkT (baseS 1)) {0} (true, 0) (false, 0) ∧ ¬ (mkT (baseS 1)).Justified (true, 0) ∧
      BadMinority (mkT (baseS 1)) := by
  have hT := mkT_transfers (baseS 1) Finset.univ
  have hU : ((false, 0) : TL) ∈ (mkT (baseS 1)).feasible := fun s => by simp
  refine ⟨hT, ?_, ?_, ?_, mk_badMinority⟩
  · refine justified_of_equal hU (m := 0) (fun s b => by simp [tw, baseS]) (mkT_top fun β => ?_)
    cases β <;> simp [baseS, Fin.sum_univ_four]
  · refine margin_pos_of_all ⟨(0 : Fin 4), by simp⟩ fun b hb => ?_
    rw [Finset.mem_singleton] at hb
    subst hb
    rw [mk_expWelfare, mk_expWelfare]
    simp [tw, baseS]
  · refine border_change_rejected hT hU (fun s b hb => absurd (Finset.mem_univ b) hb) (fun s => ?_) ⟨0, ?_⟩ <;>
      simp [Contract.total, tw, baseS, Fin.sum_univ_four]

/-- The compensating transfers of Model S3: after secession each being gets `1/4`. -/
noncomputable def τ3 : Fin 4 → Fin 4 → ℝ := fun _ => ![1 / 4 - 3, 1 / 4 + 1, 1 / 4 + 1, 1 / 4]

/-- **Model S3: the part gains more than the remainder loses** (`g = 3`). Secession with compensation (`τ3`: each
being `1/4`) is justified; the remainder's members alone would keep the union (positive margin among `{1, 2}`), yet
the union is not justified. -/
theorem s3_results :
    (mkT (baseS 3)).Justified (true, τ3) ∧ 0 < margin (mkT (baseS 3)) {1, 2} (false, 0) (true, 0) ∧
      ¬ (mkT (baseS 3)).Justified (false, 0) := by
  have hT := mkT_transfers (baseS 3) Finset.univ
  have hX0 : ((true, 0) : TL) ∈ (mkT (baseS 3)).feasible := fun s => by simp
  have hX : ((true, τ3) : TL) ∈ (mkT (baseS 3)).feasible := fun s => by
    show ∑ b, τ3 s b = 0
    simp [τ3, Fin.sum_univ_four]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · refine justified_of_equal hX (m := 1 / 4) (fun s b => ?_) (mkT_top fun β => ?_)
    · show baseS 3 true b + τ3 s b = 1 / 4
      fin_cases b <;> simp [baseS, τ3]
    · cases β <;> simp [baseS, Fin.sum_univ_four]
      norm_num
  · refine margin_pos_of_all ⟨(1 : Fin 4), by simp⟩ fun b hb => ?_
    rw [mk_expWelfare, mk_expWelfare]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [tw, baseS]
  · refine border_change_rejected hT hX0 (fun s b hb => absurd (Finset.mem_univ b) hb) (fun s => ?_) ⟨0, ?_⟩ <;>
      simp [Contract.total, tw, baseS, Fin.sum_univ_four] <;> norm_num

/-! ### Without transfers -/

/-- The merger model without transfers: separate (`false`) gives everyone 0; merged (`true`) gives `0` and `1` 2 each
(the fixed cost saved), `2` loses 1 (the heterogeneity cost of the merged policy), the colonist is untouched. -/
noncomputable def wN (l : Bool) (_ : Fin 4) (b : Fin 4) : ℝ := if l then ![2, 2, -1, 0] b else 0

/-- **The transfers premise is needed** (Model N). Without transfers, the merger raises the total (3 against 0) and
yet both the merger and the separate polities are justified: the utilitarian prefers the merger, the cautious chooser
`min (·, 0)` the separate polities. -/
theorem n_both_justified :
    (mk Bool Set.univ wN (fun _ _ _ => True)).Justified false ∧
      (mk Bool Set.univ wN (fun _ _ _ => True)).Justified true := by
  have hlow : ∃ s b, (mk Bool Set.univ wN (fun _ _ _ => True)).welfare true s b < 0 :=
    ⟨0, 2, by simp [wN]⟩
  have hval : ∀ᶠ T in atTop, (mk Bool Set.univ wN (fun _ _ _ => True)).value T id false <
      (mk Bool Set.univ wN (fun _ _ _ => True)).value T id true :=
    (eventually_ge_atTop 1).mono fun T hT => by
      rw [mk_value hT, mk_value hT]
      simp [wN, Fin.sum_univ_four]
      norm_num
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact superior_irrefl _
    · exact not_superior_of_floor (t := 0) (fun s b => by simp [wN]) hlow
  · cases l'
    · exact not_superior_of_lt chooser_id hval
    · exact superior_irrefl _

/-! ### Exit as a check -/

/-- The exit model: being `1` holds the government of region B, whose resident is the AI `2`. When `1` is bad (state
`1`) it imposes a loss of 2 on the resident; with the right to leave at cost `e` the resident bears `min 2 e`. -/
noncomputable def wX (e : ℝ) (l : Bool) (s : Fin 4) (b : Fin 4) : ℝ :=
  if b = 2 then -(if l then min (if s = 1 then 2 else 0) e else (if s = 1 then 2 else 0)) else 0

/-- The exit model's contract. -/
noncomputable abbrev cX (e : ℝ) : Contract world := mk Bool Set.univ (wX e) (fun _ _ _ => True)

/-- The exit model satisfies `ExitCap` for every exit cost. -/
theorem x_exitCap (e : ℝ) :
    ExitCap (cX e) false true {2} e (fun _ _ => 0) (fun s _ => if s = 1 then 2 else 0) where
  stay s r hr := by
    rw [Finset.mem_singleton] at hr
    subst hr
    simp [wX]
  leave s r hr := by
    rw [Finset.mem_singleton] at hr
    subst hr
    simp [wX]
  out s b hb := by
    rw [Finset.mem_singleton] at hb
    simp [wX, hb]

/-- **Model X: exit checks a bad government** (`e = 1`). The right to leave is superior (`ExitCap.hirschman`, through
G2: the government's holder is bad in some state), the law without it is not justified, and G3 holds. -/
theorem x_results : (cX 1).Superior true false ∧ ¬ (cX 1).Justified false ∧ BadMinority (cX 1) := by
  have h := (x_exitCap 1).hirschman (g := 1) trivial ⟨2, by simp⟩ (fun s hs r _ => by
    have : (1 : Fin 4) = s := hs
    subst this
    norm_num)
  exact ⟨h, not_justified_of_superior (Set.mem_univ _) h, mk_badMinority⟩

/-- **The low exit cost is needed** (Model X with `e = 3`): leaving costs more than the government can take, the right
to leave changes nothing, and both laws are justified. -/
theorem x_idle : ¬ (cX 3).Superior true false ∧ (cX 3).Justified false ∧ (cX 3).Justified true := by
  have hidle := (x_exitCap 3).idle fun s r _ => by split_ifs <;> norm_num
  have heq : ∀ s b, (cX 3).welfare true s b = (cX 3).welfare false s b := fun s b => by
    show wX 3 true s b = wX 3 false s b
    unfold wX
    split_ifs <;> norm_num
  have hrev : ¬ (cX 3).Superior false true := not_superior_of_le fun s b => (heq s b).ge
  refine ⟨hidle, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact superior_irrefl _
    · exact hidle
  · cases l'
    · exact hrev
    · exact superior_irrefl _

/-! ### Membership and leaving -/

/-- The liberty of being `0` (a further membership, or leaving) is curtailed under `false` and free under `true`. -/
def frM (l : Bool) (b : Fin 4) (_ : Unit) : Prop := l = true ∨ b ≠ 0

/-- The membership model: under `true` (registered, or free to leave) being `0` gains 1 and beings `1`, `2` lose `k`
each (a vote diluted, or taxes lost); under `false` everyone gets 0. -/
noncomputable def wM (k : ℝ) (l : Bool) (_ : Fin 4) (b : Fin 4) : ℝ := if l then ![1, -k, -k, 0] b else 0

/-- The membership model's contract. -/
noncomputable abbrev cM (k : ℝ) : Contract world := mk Bool Set.univ (wM k) frM

/-- The liberties of the membership model: lifting a curtailment frees everything; every being can judge its own good. -/
def libM (k : ℝ) : Liberties (cM k) where
  lift _ _ _ := true
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  competent _ _ := True

/-- Under `false`, being `0`'s liberty is curtailed. -/
theorem m_curtailed (k : ℝ) : ¬ (cM k).free false 0 () := by
  show ¬ (false = true ∨ (0 : Fin 4) ≠ 0)
  simp

/-- In the membership model with `k = 0` (rights by residence), registering or freeing being `0` harms no one. -/
theorem m0_unharmed : Unharmed (cM 0) false true 0 := fun s c hc => by
  show wM 0 false s c ≤ wM 0 true s c
  fin_cases c <;> simp_all [wM]

/-- **Model M0: rights by residence** (`k = 0`). The ban on a further membership breaks the derived P7 and fails the
cascade's freedom step; leaving the being unregistered (stateless) is not justified; G3 holds. -/
theorem m0_results :
    ¬ (cM 0).ExAnteFreedom (libM 0).competent (libM 0).lift false ∧
      ¬ WeighedFreedomStrict (cM 0) (libM 0).competent (libM 0).lift false ∧ ¬ (cM 0).Justified false ∧
      BadMinority (cM 0) := by
  have hgain : ∃ s, (cM 0).welfare false s 0 < (cM 0).welfare true s 0 := ⟨0, by simp [wM]⟩
  refine ⟨dual_ban_rejected (libM 0) (m_curtailed 0) (Set.mem_univ _) m0_unharmed (fun _ h => (h trivial).elim)
      hgain, International.ban_fails_freedom_step (libM 0) (m_curtailed 0) (Set.mem_univ _) m0_unharmed
      (fun _ h => (h trivial).elim),
    stateless_not_justified (Set.mem_univ true) m0_unharmed (fun s => by simp [wM]) hgain, mk_badMinority⟩

/-- **Model M0, read for leaving**: the fiscal bound of `leave_fails_weighing` holds with `τ = 0` (taxes and
benefits at a level containing both places: leaving costs the others nothing), so the restriction on leaving fails
the freedom step. -/
theorem m0_leave : ¬ WeighedFreedomStrict (cM 0) (libM 0).competent (libM 0).lift false := by
  refine leave_fails_weighing (libM 0) (m_curtailed 0) (Set.mem_univ _) (fun s => by simp [wM, libM]) (τ := 0)
    (fun T _ => ?_) ?_
  · rw [mul_zero]
    refine Finset.sum_nonpos fun c _ => ?_
    show (1 : ℝ) * ((cM 0).expWelfare false c - (cM 0).expWelfare true c) ≤ 0
    rw [mk_expWelfare, mk_expWelfare]
    fin_cases c <;> simp [wM]
  · show (0 : ℝ) ≤ (cM 0).expWelfare true 0 - (cM 0).expWelfare false 0
    rw [mk_expWelfare, mk_expWelfare]
    simp [wM]

/-- **The premises are needed** (Model M1, `k = 1`: a further membership carries votes that dilute others', or
leaving takes taxes the others needed, 2 in all against a gain of 1). The ban passes the cascade's freedom step (the
protection of others strictly exceeds the gain); the being left unregistered is justified. -/
theorem m1_results : WeighedFreedomStrict (cM 1) (libM 1).competent (libM 1).lift false ∧ (cM 1).Justified false := by
  refine ⟨fun b x hx _ => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · have hb : b = 0 := by
      by_contra hb
      exact hx (Or.inr hb)
    subst hb
    refine (eventually_ge_atTop 1).mono fun T hT => ?_
    rw [mk_value hT]
    unfold valueP judged
    rw [mk_upto hT]
    simp [wM, Fin.sum_univ_four, libM]
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt chooser_id ((eventually_ge_atTop 1).mono fun T hT => ?_)
      rw [mk_value hT, mk_value hT]
      simp [wM, Fin.sum_univ_four]

/-! ### Equalization -/

/-- The equalization model: three laws for the beings `0` (region A, capacity 0) and `1`, `2` (region B, capacity 3;
mean capacity 2); law `0` equalizes capacity by formula (each `5/2`), law `1` equalizes nothing (`a + 1/2`), law `2`
equalizes revenue at rate `1/2` (`regionW 2 a (1/2)`: `11/8` and `23/8`). The colonist is untouched. -/
noncomputable def wE (l : Fin 3) (_ : Fin 4) (b : Fin 4) : ℝ :=
  ![![5 / 2, 5 / 2, 5 / 2, 0], ![1 / 2, 7 / 2, 7 / 2, 0], ![11 / 8, 23 / 8, 23 / 8, 0]] l b

/-- The equalization model's contract, with feasible laws `feas`. -/
noncomputable abbrev cE (feas : Set (Fin 3)) : Contract world := mk (Fin 3) feas wE (fun _ _ _ => True)

/-- The regions' capacities. -/
def capE : Fin 4 → ℝ := ![0, 3, 3, 0]

/-- The two regions of the model. -/
def GE : Finset (Fin 4) := {0, 1, 2}

/-- The table matches the clean formulas: the revenue-equalized welfare is `regionW 2 a (1/2)`. -/
theorem wE_regionW : wE 2 0 0 = regionW 2 0 (1 / 2) ∧ wE 2 0 1 = regionW 2 3 (1 / 2) := by
  simp [wE, regionW]
  norm_num

/-- **Model E: capacity equalization is superior** to no equalization and to revenue equalization (both written in the
form of `capacity_equalization_superior`: law `1` with full effort and no transfers, law `2` with effort `1/2` and
transfers `1, -1/2, -1/2`), neither of these is justified, capacity equalization is, and G3 holds. -/
theorem e_results :
    (cE Set.univ).Superior 0 1 ∧ (cE Set.univ).Superior 0 2 ∧ ¬ (cE Set.univ).Justified 1 ∧
      ¬ (cE Set.univ).Justified 2 ∧ (cE Set.univ).Justified 0 ∧ BadMinority (cE Set.univ) := by
  have hch : ∀ b ∈ GE, (cE Set.univ).chance b = 1 := fun _ _ => rfl
  have hsumA : (∑ b ∈ GE, capE b) / (GE.card : ℝ) = 2 := by
    simp [GE, capE]
    norm_num
  have hC : ∀ s, ∀ b ∈ GE, (cE Set.univ).welfare 0 s b = 0 + (∑ b ∈ GE, capE b) / GE.card + 1 / 2 := by
    intro s b hb
    rw [hsumA]
    simp only [GE, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> simp [wE] <;> norm_num
  have hout : ∀ (l : Fin 3) s b, b ∉ GE → (cE Set.univ).welfare l s b = (cE Set.univ).welfare 0 s b := by
    intro l s b hb
    have : b = 3 := by
      fin_cases b <;> simp_all [GE]
    subst this
    fin_cases l <;> simp [wE]
  have h1 := capacity_equalization_superior (C := cE Set.univ) hch (Set.mem_univ 0) (l := 1) (c0 := fun _ => 0)
    (a := capE) (e := fun _ _ => 1) (τ := fun _ _ => 0)
    (fun s b hb => by
      simp only [GE, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> simp [wE, capE] <;> norm_num)
    (fun s => by simp) hC (hout 1) ⟨0, 0, by simp [GE], by rw [hsumA]; simp [wE]⟩
  have hτ2 : ∀ _s : Fin 4, ∑ b ∈ GE, (![1, -1 / 2, -1 / 2, 0] : Fin 4 → ℝ) b = 0 := fun _ => by
    simp [GE]
  have h2 := capacity_equalization_superior (C := cE Set.univ) hch (Set.mem_univ 0) (l := 2) (c0 := fun _ => 0)
    (a := capE) (e := fun _ _ => 1 / 2) (τ := fun _ b => ![1, -1 / 2, -1 / 2, 0] b)
    (fun s b hb => by
      simp only [GE, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> simp [wE, capE] <;> norm_num)
    hτ2 hC (hout 2) ⟨0, 0, by simp [GE], by rw [hsumA]; simp [wE]; norm_num⟩
  refine ⟨h1.1, h2.1, h1.2, h2.2, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  have hfl : ∀ s, ∀ b ∈ GE, (5 / 2 : ℝ) ≤ (cE Set.univ).welfare 0 s b := fun s b hb => by
    rw [hC s b hb, hsumA]
    norm_num
  fin_cases l'
  · exact superior_irrefl _
  · exact not_superior_of_floorOn (hout 1) (fun s b hb => hfl s b hb) ⟨0, 0, by simp [GE], by simp [wE]; norm_num⟩
  · exact not_superior_of_floorOn (hout 2) (fun s b hb => hfl s b hb) ⟨0, 0, by simp [GE], by simp [wE]; norm_num⟩

/-- **A measure of capacity is needed** (Model E without the capacity law): no equalization and revenue equalization
are both justified. The utilitarian prefers none (`pair_util_split`), the cautious chooser `min (·, 11/8)` the
revenue equalization (`maximin_split`): the choosers split on the rate. -/
theorem e_split : (cE {1, 2}).Justified 1 ∧ (cE {1, 2}).Justified 2 := by
  have hout : ∀ (l l' : Fin 3) s b, b ∉ GE → (cE {1, 2}).welfare l s b = (cE {1, 2}).welfare l' s b := by
    intro l l' s b hb
    have : b = 3 := by
      fin_cases b <;> simp_all [GE]
    subst this
    fin_cases l <;> fin_cases l' <;> simp [wE]
  refine ⟨⟨by simp, fun l' hl' => ?_⟩, ⟨by simp, fun l' hl' => ?_⟩⟩
  · rcases hl' with rfl | hl'
    · exact superior_irrefl _
    · rw [Set.mem_singleton_iff] at hl'
      subst hl'
      refine not_superior_of_lt chooser_id ((eventually_ge_atTop 1).mono fun T hT => ?_)
      rw [mk_value hT, mk_value hT]
      simp [wE, Fin.sum_univ_four]
      norm_num
  · rcases hl' with rfl | hl'
    · refine not_superior_of_floorOn (G := GE) (t := 11 / 8) (hout 1 2) (fun s b hb => ?_)
        ⟨0, 0, by simp [GE], by simp [wE]; norm_num⟩
      simp only [GE, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> simp [wE] <;> norm_num
    · rw [Set.mem_singleton_iff] at hl'
      subst hl'
      exact superior_irrefl _

/-! ### Bailouts -/

/-- The bailout model: two regions (`0`; `1`, `2`), repayment factor `R = 1/2`, bailouts for sure (`β = 1`) shared by
`n = 2` regions, so the perceived price is `1/4`. Under `false` (bailouts at discretion) each gets
`borrowNet (1/2) (3/4) = 3/32`; under `true` (no bailout, or a debt limit at `1/2`) `borrowNet (1/2) (1/2) = 1/8`. -/
noncomputable def wB (l : Bool) (_ : Fin 4) (b : Fin 4) : ℝ := if b = 3 then 0 else if l then 1 / 8 else 3 / 32

/-- The bailout model's contract. -/
noncomputable abbrev cB : Contract world := mk Bool Set.univ wB (fun _ _ _ => True)

/-- **Model B: the no-bailout rule** (consistency of `SoftBudget`). The perceived price is `perceived (1/2) 1 2 = 1/4`;
the model satisfies `SoftBudget` with `ρ = 1/4 < R = 1/2`; the hard constraint is better for some and worse for none,
bailouts at discretion are not justified, and G3 holds. -/
theorem b_results :
    perceived (1 / 2) 1 2 = 1 / 4 ∧ SoftBudget cB false true {0, 1, 2} (1 / 2) (1 / 4) (fun _ _ => 0) ∧
      cB.ParetoBetter true false ∧ ¬ cB.Justified false ∧ BadMinority cB := by
  have hS : SoftBudget cB false true {0, 1, 2} (1 / 2) (1 / 4) (fun _ _ => 0) := by
    refine ⟨fun s b hb => ?_, fun s b hb => ?_, fun s b hb => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> simp [wB, borrowNet] <;> norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> simp [wB, borrowNet] <;> norm_num
    · have : b = 3 := by
        fin_cases b <;> simp_all
      subst this
      simp [wB]
  refine ⟨by unfold perceived; norm_num, hS, hS.paretoBetter ⟨0, by simp⟩ (by norm_num),
    hS.not_justified ⟨0, by simp⟩ (by norm_num) (Set.mem_univ _), mk_badMinority⟩

/-- **The models' independence threshold** (a nonvacuous instance of `independence_iff`): with overhead `K = 3`,
treaty cost `τ = 1` per shared task and `N = 10` tasks, independence pays exactly when more than 70% of the tasks are
the colony's own. -/
theorem independence_example (f : ℝ) : (1 - f) * 10 * 1 < 3 ↔ 7 / 10 < f := by
  rw [independence_iff one_pos (by norm_num : (0 : ℝ) < 10)]
  norm_num

end Models

/-! ## Names moved to the core (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias justified_of_equal := Contract.justified_of_equal
@[deprecated (since := "2026-12-11")] alias margin_pos_of_all := Contract.margin_pos_of_all
@[deprecated (since := "2026-12-11")] alias Unharmed := Contract.Unharmed
@[deprecated (since := "2026-12-11")] alias not_justified_of_unharmed := Contract.not_justified_of_unharmed
@[deprecated (since := "2026-12-11")] alias ban_fails_freedom_step := International.ban_fails_freedom_step

/-! ## Names moved to the core, continued (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias ExitCap := Contract.ExitCap
@[deprecated (since := "2026-12-11")] alias ExitCap.le := Contract.ExitCap.le
@[deprecated (since := "2026-12-11")] alias ExitCap.prefers := Contract.ExitCap.prefers
@[deprecated (since := "2026-12-11")] alias ExitCap.superior := Contract.ExitCap.superior
@[deprecated (since := "2026-12-11")] alias ExitCap.not_justified := Contract.ExitCap.not_justified
@[deprecated (since := "2026-12-11")] alias ExitCap.hirschman := Contract.ExitCap.hirschman
@[deprecated (since := "2026-12-11")] alias ExitCap.idle := Contract.ExitCap.idle

end Lex.Polities
