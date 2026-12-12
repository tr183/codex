/-
Lex.WeightedVoting: collective decisions with votes weighted by standing.

The constitution (Arts 3, 16–21) weighs each vote by its holder's standing: a copy in an AI lineage of k copies
weighs 1/k of its lineage's standing, and individuals, AIs and merged beings weigh 1 per lineage. Lex.Majority proved
the two-option case with these weights; Lex.Arrow (Condorcet, Arrow, Black) and Lex.Supermajority (quotas) counted
heads. This module proves the weighted versions. It imports `Lex.Arrow`. The definitions it needs from Lex.Arrow (`Pref`, `Profile`, `SWF`, `SinglePeaked`), Lex.Supermajority
(`quotaStar`) and Lex.Representation (`no_lineage_majority`, as the premise `NoLineageMajority`) are restated locally;
`felt`, `turnout`, `sfor` and `wcost` are the core's. Arrow's theorem is not re-proved but taken as the
hypothesis `ArrowHolds`, which `Lex.Arrow.arrow` now discharges (`arrowHolds`, through a bridge between the restated
and the original `SWF`), with unconditional corollaries beside the originals (`weighted_arrow_three`,
`weighted_impossibility_three`, `weighted_impossibility'_three`, `wborda_not_iia_three`).

Weights are any nonnegative function on the voters; the adopted rule is `tweight ℓ σ` (lineage `ℓ v`, lineage standing `σ`,
shared equally by the copies present), and in the axiom system the veil's own chances `C.chance` (section 6).

WHAT IS DERIVED
(a) Weighted pairwise majority (`WMaj`: `a` beats `b` iff the standing preferring `a` exceeds the standing preferring
    `b`). It is IIA and Pareto (`wmaj_iia`, `wmaj_pareto`), and its decisive coalitions are exactly those carrying more
    than half the standing (`wmaj_decisive_iff`).
    - Condorcet cycles still occur: whenever the electorate splits into three groups each carrying less than half the
      standing (`wcycle`); in particular among any three lineages of persons, whatever their copy counts
      (`cycle_three_lineages`, `cycle_three_persons`). They cannot occur while one bloc voting as one carries half the
      standing or more (`wmaj_follows_bloc`, `no_wcycle_of_bloc`).
    - Arrow with weights: given Arrow's theorem, a weighted-Pareto, IIA rule has a dictator of positive standing
      (`weighted_arrow`). A rule *respecting standing* (`Respecting`: only coalitions with more than half the standing
      decide, as weighted majority does) has no dictator carrying at most half the standing
      (`not_dictator_of_respecting`); with no lineage carrying more than half (`NoLineageMajority`) it has none at all
      (`not_dictatorial`). Hence no ranking of three or more options is weakly Pareto, IIA and standing-respecting
      (`weighted_impossibility`, `weighted_impossibility'`): IIA must be relaxed.
    - Anonymity is not the condition to keep: weights violate it (`wmaj_not_anonymous`; worked case: an individual and
      an AI lineage of two copies, `lin3_not_anonymous`).
    - Each condition is needed: without `NoLineageMajority`, the dictatorship of a voter with two thirds of the
      standing is Pareto, IIA and respecting (`lineage_majority_needed`, `dictatorship_respecting_iff`); the tie rule
      is IIA and respecting but not Pareto (`tie_iia_respecting_not_pareto`); the weighted Borda count is weighted
      Pareto and respecting (`wborda_wpareto`, `wborda_respecting`), so Pareto and weighted non-dictatorship are
      consistent together, and by the impossibility it is not IIA (`wborda_not_iia`).
(b) Weighted median voter (Black). With single-peaked preferences (`SinglePeaked`):
    - strict weighted majority is transitive for every nonnegative weighting, with no genericity condition
      (`wmaj_trans_sp`);
    - a weighted median (`IsWMedian`: at least half the standing at or left of it, and at or right of it) exists
      (`exists_wmedian`) and is never beaten (`wmedian_unbeaten`); a strict weighted median beats every other option
      (`wmedian_beats`);
    - with generic weights (`Generic`: no coalition carries exactly half the standing) every weighted median is strict
      (`IsWMedian.strict_of_generic`), weighted majority is complete (`wmaj_or_of_generic`) and so a strict linear
      order (`wmajPref`), and the weighted median is the unique weighted Condorcet winner (`weighted_black`). Black's
      oddness condition is the equal-weight case (`generic_one_of_odd`).
    - Genericity is needed: the adopted weights are not generic, and an individual against a two-copy AI lineage has no strict
      winner on a single-peaked profile (`lin3_no_strict_winner`, from `no_strict_winner_of_half`); two individuals
      make the weak majority relation intransitive (`weak_not_transitive`).
(c) Weighted quotas: the quota is a fraction of the standing cast (`quotaRule`). The threshold rule, passing iff
    `a W + e ≤ (a + b) f` (`W` the standing cast, `f` the standing in favour), has the least expected cost among all
    decision rules, for any weights and any prior (`wcost_threshold_le`); with `e = 0` it is the fraction
    `a / (a + b)` (`threshold_iff_quota`, `optimal_fraction`): **the optimal fraction is unchanged by weights**. The
    optimal rules are exactly those agreeing with the threshold off exact ties (`optimal_iff`, `wcost_lt`); they do
    not depend on the prior (`optimal_indep_prior`); with equal weights the threshold is Supermajority's quota
    `⌈(a n + e) / (a + b)⌉` (`unit_threshold_iff`). Every chooser acts as a utilitarian with its felt losses
    (`wvalue_eq`), so its best fraction is `felt φ a / (felt φ a + felt φ b)`, as without weights (`chooser_best`); for
    `0 ≤ b ≤ a` every chooser weakly prefers the fraction `a / (a + b)` to every lower one (`Contract.felt_ratio`,
    `chooser_prefers_threshold`). In the axiom system (premise WQ, `WQuotaVote`, weights = the veil's chances): every
    chooser prefers the threshold law to lower quota laws (`WQuotaVote.prefers_threshold`), it is superior to a lower
    quota law that passes below the threshold (`WQuotaVote.superior_threshold`), and a justified quota law passes a
    measure only with at least `a / (a + b)` of the standing cast (`WQuotaVote.justified_passes_above`).
(d) Copies cannot manipulate. Copying dilutes and never adds: a lineage casts exactly its standing however many copies
    it has (`lineage_sum`, `total_tweight`). When copies vote as their lineage, every standing tally is a sum over
    lineages (`tally_by_lineage`), so two electorates with the same lineages and any copy counts give the same
    weighted pairwise majorities (`copies_wmaj`), the same weighted medians (`copies_median`) and the same quota
    decisions (`copies_quota`). In the axiom system the veil's chances give the same (`chance_tally`, from
    `Contract.standing_split`). Under one copy, one vote, copying changes the outcome (`headcount_copying_changes`).

"Every chooser": (c) holds for every chooser (every increasing concave φ), Rawls and Harsanyi at once, and the
strict rejection of lower quotas is the utilitarian's (`WQuotaVote.superior_threshold`). (a), (b) and (d) are about
rules over all strict preferences; choosers do not enter.

PREMISES (hypotheses of the theorems; no new axiom)
- Nonnegative weights throughout (the adopted weights and the veil's chances are positive).
- `ArrowHolds ι α`: Arrow's theorem for the electorate and alternatives, proved by `Lex.Arrow.arrow` (finite
  electorate, three or more alternatives); discharged by `arrowHolds`, so the `_three` corollaries assume only a
  finite electorate and three distinct alternatives.
- `NoLineageMajority w ℓ`: no lineage carries more than half the standing (restated from
  `Lex.Representation.no_lineage_majority`, which derives it for persons, every copy voting, at least two lineages).
  Needed: `lineage_majority_needed`. Consistent: any three lineages of persons (`cycle_three_persons` uses one).
- `Generic w` for the strict median winner and completeness. Needed: `lin3_no_strict_winner`, `weak_not_transitive`.
  Consistent: equal weights with an odd electorate (`generic_one_of_odd`).
- Single-peaked preferences for (b) (needed: the Condorcet profile `wcycle` is not single-peaked, as in Lex.Arrow).
- Copies vote as their lineage, for (d).
- WQ, `WQuotaVote`: voters lose `a` when the measure passes against their vote and `b` when it fails against it, and no
  one else is affected by the quota. Consistent and not vacuous: `Models.wqVote` (two individuals; `a = 1`,
  `b = 1/2`), where the quota law passing by half the standing is not justified (`Models.wq_half_rejected`).

NOT DERIVABLE, AND THE SUGGESTED PRIORITY RULES (all below the veil, as tie-breaks)
- Which of Arrow's conditions to relax: the mathematics says only that one of weak Pareto, IIA and standing-respecting
  non-dictatorship must go. Keep Pareto (`Contract.Justified.efficient`) and respect for standing (the rule of
  Article 16), relax IIA; anonymity is not available under weights. The completion rule for cycles (ranked pairs,
  Schulze, ...) and the agenda are fixed in advance by law (Article 18(2)).
- Ties. The adopted weights are not generic, so exact half splits occur. For two options Article 17 keeps the status quo. For
  a question on a line, the weighted medians form an interval, every point of which is unbeaten
  (`wmedian_unbeaten`); suggested tie-break: the weighted median nearest the status quo (the status quo itself if it
  is a weighted median).
- The costs `a`, `b` (and `e`) of a class of decisions are valuations, fixed once per class, as in Lex.Supermajority.
-/
import Lex.Arrow

open Finset

namespace Lex.WeightedVoting

open Contract (turnout sfor wcost felt felt_id felt_ratio)

universe u v

/-! ## 0. Ballots and rankings (restated from `Lex.Arrow`)

The definitions in this section are verbatim copies of `Lex.Arrow`'s (`Pref`, `Profile`, `SWF` and its conditions,
`SinglePeaked`, `leftFirst`). Arrow's theorem itself is
not re-proved here: it is taken as the hypothesis `ArrowHolds` (section 2), which `Lex.Arrow.arrow` discharges. -/

/-- A strict (linear) preference over the alternatives `α`: `rel a b` says `a` is strictly preferred to `b`
(restated from `Lex.Arrow.Pref`). -/
structure Pref (α : Type v) where
  rel : α → α → Prop
  irrefl : ∀ a, ¬ rel a a
  trans : ∀ {a b c}, rel a b → rel b c → rel a c
  total : ∀ {a b}, a ≠ b → rel a b ∨ rel b a

namespace Pref

variable {α : Type v}

/-- A strict preference is asymmetric. -/
theorem asymm (p : Pref α) {a b : α} (h : p.rel a b) : ¬ p.rel b a :=
  fun h' => p.irrefl a (p.trans h h')

/-- Only distinct alternatives are strictly ranked. -/
theorem ne (p : Pref α) {a b : α} (h : p.rel a b) : a ≠ b := by
  rintro rfl
  exact p.irrefl a h

/-- For distinct alternatives, `b` is preferred to `a` exactly when `a` is not preferred to `b`. -/
theorem rel_swap (p : Pref α) {a b : α} (hab : a ≠ b) : p.rel b a ↔ ¬ p.rel a b :=
  ⟨p.asymm, fun h => (p.total hab).resolve_left h⟩

/-- `lex f p` ranks by `f` first (a lower value is better) and breaks ties by `p`. -/
def lex (f : α → ℕ) (p : Pref α) : Pref α where
  rel a b := f a < f b ∨ (f a = f b ∧ p.rel a b)
  irrefl a h := by
    rcases h with h | ⟨-, h⟩
    · exact lt_irrefl _ h
    · exact p.irrefl a h
  trans {a b c} h1 h2 := by
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨e1.trans e2, p.trans h1 h2⟩
  total {a b} hab := by
    rcases lt_trichotomy (f a) (f b) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases p.total hab with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)

/-- Under `lex f p`, a lower `f` value is preferred. -/
theorem lex_of_lt {f : α → ℕ} {p : Pref α} {a b : α} (h : f a < f b) : (lex f p).rel a b := Or.inl h

/-- Under `lex f p`, alternatives with equal `f` values keep their order under `p`. -/
theorem lex_iff_of_eq {f : α → ℕ} {p : Pref α} {a b : α} (h : f a = f b) : (lex f p).rel a b ↔ p.rel a b :=
  ⟨fun h' => h'.elim (fun h' => absurd h' (by omega)) And.right, fun h' => Or.inr ⟨h, h'⟩⟩

/-- The strict preference pulled back from an injective map into a linear order. -/
def ofEmb {β : Type*} [LinearOrder β] (e : α ↪ β) : Pref α where
  rel a b := e a < e b
  irrefl _ := lt_irrefl _
  trans h1 h2 := h1.trans h2
  total hab := lt_or_gt_of_ne (e.injective.ne hab)

/-- Some strict preference over any set of alternatives (from the well-ordering theorem). -/
noncomputable def base (α : Type v) : Pref α := ofEmb embeddingToCardinal

/-- `b` is ranked first. -/
def First (p : Pref α) (b : α) : Prop := ∀ x, x ≠ b → p.rel b x

/-- `b` is ranked last. -/
def Last (p : Pref α) (b : α) : Prop := ∀ x, x ≠ b → p.rel x b

variable [DecidableEq α]

/-- `p` with `b` moved to the top, the rest in their order. -/
def toFirst (p : Pref α) (b : α) : Pref α := lex (fun x => if x = b then 0 else 1) p

/-- `p` with `b` moved to the bottom, the rest in their order. -/
def toLast (p : Pref α) (b : α) : Pref α := lex (fun x => if x = b then 1 else 0) p

/-- Moving `b` to the top puts it first. -/
theorem toFirst_first (p : Pref α) (b : α) : (p.toFirst b).First b :=
  fun x hx => lex_of_lt (by simp [hx])

/-- Moving `b` to the bottom puts it last. -/
theorem toLast_last (p : Pref α) (b : α) : (p.toLast b).Last b :=
  fun x hx => lex_of_lt (by simp [hx])

/-- Moving `b` to the top keeps the order of every pair not involving `b`. -/
theorem toFirst_rel (p : Pref α) {b x y : α} (hx : x ≠ b) (hy : y ≠ b) : (p.toFirst b).rel x y ↔ p.rel x y :=
  lex_iff_of_eq (by simp [hx, hy])

end Pref

open Pref

/-- A profile: one strict preference for each voter (restated from `Lex.Arrow.Profile`). -/
abbrev Profile (ι : Type u) (α : Type v) := ι → Pref α

/-- A social welfare function on the unrestricted domain (restated from `Lex.Arrow.SWF`): every profile of strict
preferences is turned into a social weak order `R P` (`R P a b`: society ranks `a` at least as high as `b`). -/
structure SWF (ι : Type u) (α : Type v) where
  R : Profile ι α → α → α → Prop
  total : ∀ P a b, R P a b ∨ R P b a
  trans : ∀ P {a b c}, R P a b → R P b c → R P a c

namespace SWF

variable {ι : Type u} {α : Type v} (F : SWF ι α)

/-- Weak Pareto: if every voter prefers `a` to `b`, society strictly prefers `a` to `b`. -/
def WeakPareto : Prop := ∀ (P : Profile ι α) a b, (∀ i, (P i).rel a b) → ¬ F.R P b a

/-- Independence of irrelevant alternatives. -/
def IIA : Prop :=
  ∀ (P P' : Profile ι α) a b, (∀ i, ((P i).rel a b ↔ (P' i).rel a b) ∧ ((P i).rel b a ↔ (P' i).rel b a)) →
    (F.R P a b ↔ F.R P' a b)

/-- Voter `d` is a dictator: society strictly prefers whatever `d` strictly prefers. -/
def Dictator (d : ι) : Prop := ∀ (P : Profile ι α) a b, (P d).rel a b → ¬ F.R P b a

/-- The rule has a dictator. -/
def Dictatorial : Prop := ∃ d, F.Dictator d

/-- **A decisive coalition.** Whenever every member of `S` strictly prefers `a` to `b`, society strictly prefers `a`
to `b`, whatever the others want. A dictator is a decisive coalition of one. -/
def Decisive (S : Finset ι) : Prop := ∀ (P : Profile ι α) a b, (∀ i ∈ S, (P i).rel a b) → ¬ F.R P b a

end SWF

open SWF

/-! ## 1. Weighted tallies and weighted pairwise majority -/

section Tally

variable {ι : Type u} {α : Type v} [Fintype ι] (w : ι → ℝ)

/-- The standing a coalition `S` carries: the sum of its members' weights. Under the adopted rule (Article 3) a copy in a
lineage of `k` copies weighs `1/k` of its lineage's standing, and individuals, AIs and merged beings weigh 1 per
lineage. -/
noncomputable def standing (S : Finset ι) : ℝ := ∑ i ∈ S, w i

/-- The standing of the whole electorate. -/
noncomputable def total : ℝ := ∑ i, w i

open Classical in
/-- The standing of the voters who strictly prefer `a` to `b`. -/
noncomputable def wfor (P : Profile ι α) (a b : α) : ℝ := ∑ i ∈ univ.filter (fun i => (P i).rel a b), w i

/-- **Weighted pairwise majority**: `a` beats `b` when the standing preferring `a` to `b` exceeds the standing
preferring `b` to `a`. -/
def WMaj (P : Profile ι α) (a b : α) : Prop := wfor w P b a < wfor w P a b

/-- **Generic weights**: no coalition carries exactly half the standing, so no weighted vote can tie. -/
def Generic : Prop := ∀ S : Finset ι, 2 * standing w S ≠ total w

variable {w}

/-- The standing of the whole electorate is that of the coalition of all. -/
theorem standing_univ : standing w univ = total w := rfl

omit [Fintype ι] in
/-- With nonnegative weights a coalition's standing is nonnegative. -/
theorem standing_nonneg (hw : ∀ i, 0 ≤ w i) (S : Finset ι) : 0 ≤ standing w S :=
  sum_nonneg fun i _ => hw i

/-- With nonnegative weights the total standing is nonnegative. -/
theorem total_nonneg (hw : ∀ i, 0 ≤ w i) : 0 ≤ total w :=
  sum_nonneg fun i _ => hw i

/-- A coalition and the rest carry the whole standing. -/
theorem standing_add_compl [DecidableEq ι] (S : Finset ι) : standing w S + standing w Sᶜ = total w :=
  sum_add_sum_compl S w

omit [Fintype ι] in
/-- With nonnegative weights a larger coalition carries at least as much standing. -/
theorem standing_mono (hw : ∀ i, 0 ≤ w i) {S T : Finset ι} (h : S ⊆ T) : standing w S ≤ standing w T :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => hw i

omit [Fintype ι] in
/-- With nonnegative weights a single voter's weight is at most the standing of any coalition containing it. -/
theorem le_standing (hw : ∀ i, 0 ≤ w i) {S : Finset ι} {i : ι} (hi : i ∈ S) : w i ≤ standing w S :=
  single_le_sum (fun j _ => hw j) hi

/-- Every voter strictly ranks two distinct alternatives, so the standings on the two sides add up to the total. -/
theorem wfor_add (P : Profile ι α) {a b : α} (hab : a ≠ b) : wfor w P a b + wfor w P b a = total w := by
  classical
  have h := sum_filter_add_sum_filter_not (univ : Finset ι) (fun i => (P i).rel a b) w
  have e : (univ.filter fun i => ¬ (P i).rel a b) = univ.filter fun i => (P i).rel b a :=
    filter_congr fun i _ => ((P i).rel_swap hab).symm
  rw [e] at h
  exact h

/-- With nonnegative weights: if every voter preferring `a` to `b` under `P` prefers `c` to `d` under `Q`, the
standing for `a` over `b` is at most the standing for `c` over `d`. -/
theorem wfor_mono (hw : ∀ i, 0 ≤ w i) {P Q : Profile ι α} {a b c d : α} (h : ∀ i, (P i).rel a b → (Q i).rel c d) :
    wfor w P a b ≤ wfor w Q c d := by
  classical
  exact sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_filter.2 ⟨mem_univ _, h i (mem_filter.1 hi).2⟩) fun i _ _ => hw i

/-- With nonnegative weights a coalition all of whose members prefer `a` to `b` carries at most the standing for `a`
over `b`. -/
theorem standing_le_wfor (hw : ∀ i, 0 ≤ w i) (P : Profile ι α) {a b : α} (S : Finset ι)
    (h : ∀ i ∈ S, (P i).rel a b) : standing w S ≤ wfor w P a b := by
  classical
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_filter.2 ⟨mem_univ _, h i hi⟩) fun i _ _ => hw i

/-- If exactly the members of `S` prefer `a` to `b`, the standing for `a` over `b` is the standing of `S`. -/
theorem wfor_eq_standing {P : Profile ι α} {a b : α} {S : Finset ι} (h : ∀ i, (P i).rel a b ↔ i ∈ S) :
    wfor w P a b = standing w S := by
  classical
  unfold wfor standing
  congr 1
  ext i
  simp [h i]

/-- The standing for `a` over `b` depends only on how each voter ranks `a` against `b`. -/
theorem wfor_congr {P Q : Profile ι α} {a b : α} (h : ∀ i, (P i).rel a b ↔ (Q i).rel a b) :
    wfor w P a b = wfor w Q a b := by
  classical
  unfold wfor
  congr 1
  ext i
  simp [h i]

/-- Weighted majority is asymmetric. -/
theorem WMaj.asymm {P : Profile ι α} {a b : α} (h : WMaj w P a b) : ¬ WMaj w P b a :=
  fun h' => lt_asymm h h'

/-- Weighted majority holds only between distinct alternatives. -/
theorem WMaj.ne {P : Profile ι α} {a b : α} (h : WMaj w P a b) : a ≠ b := by
  rintro rfl
  exact lt_irrefl _ h

/-- **Weighted majority is independent of irrelevant alternatives**: whether `a` beats `b` depends only on how each
voter ranks `a` against `b`. -/
theorem wmaj_iia {P Q : Profile ι α} {a b : α} (hab : a ≠ b) (h : ∀ i, (P i).rel a b ↔ (Q i).rel a b) :
    WMaj w P a b ↔ WMaj w Q a b := by
  have h' : ∀ i, (P i).rel b a ↔ (Q i).rel b a := fun i => by
    rw [(P i).rel_swap hab, (Q i).rel_swap hab, h i]
  unfold WMaj
  rw [wfor_congr h, wfor_congr h']

/-- **Weighted majority is Pareto**: if every voter of positive standing prefers `a` to `b`, and some voter has
positive standing, `a` beats `b` (nonnegative weights). -/
theorem wmaj_pareto (hw : ∀ i, 0 ≤ w i) {P : Profile ι α} {a b : α} (h : ∀ i, 0 < w i → (P i).rel a b)
    (hpos : ∃ i, 0 < w i) : WMaj w P a b := by
  classical
  obtain ⟨i₀, hi₀⟩ := hpos
  have hab : a ≠ b := (P i₀).ne (h i₀ hi₀)
  have hz : wfor w P b a = 0 := by
    unfold wfor
    refine sum_eq_zero fun i hi => ?_
    rcases (hw i).lt_or_eq with hp | hp
    · exact absurd (mem_filter.1 hi).2 ((P i).asymm (h i hp))
    · exact hp.symm
  have hp : w i₀ ≤ wfor w P a b :=
    single_le_sum (f := w) (fun j _ => hw j) (mem_filter.2 ⟨mem_univ _, h i₀ hi₀⟩)
  unfold WMaj
  linarith

/-! ### Condorcet cycles under weights -/

open Classical in
/-- Ranks `a`, `b`, `c` first, second and third, everything else after (restated from `Lex.Arrow.rank3`). -/
noncomputable def rank3 (a b c : α) (t : α) : ℕ :=
  if t = a then 0 else if t = b then 1 else if t = c then 2 else 3

open Classical in
/-- **The three-group Condorcet profile.** The voters fall into three groups (`g i`): group 0 ranks `x y z`,
group 1 `y z x`, group 2 `z x y`. -/
noncomputable def cycleProfile (g : ι → Fin 3) (x y z : α) : Profile ι α := fun i =>
  (base α).lex (if g i = 0 then rank3 x y z else if g i = 1 then rank3 y z x else rank3 z x y)

/-- An element of `Fin 3` is 0, 1 or 2. -/
theorem fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

omit [Fintype ι] in
set_option linter.unusedSimpArgs false in
/-- In the three-group profile, exactly group 1 prefers `y` to `x`, group 2 `z` to `y`, group 0 `x` to `z`. -/
theorem cycleProfile_rel {g : ι → Fin 3} {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (i : ι) :
    ((cycleProfile g x y z i).rel y x ↔ g i = 1) ∧ ((cycleProfile g x y z i).rel z y ↔ g i = 2) ∧
      ((cycleProfile g x y z i).rel x z ↔ g i = 0) := by
  have r : ∀ {a b : α} {f : α → ℕ}, f a < f b → ((base α).lex f).rel a b := fun h => lex_of_lt h
  rcases fin3_cases (g i) with h | h | h
  · have h1 : (cycleProfile g x y z i).rel x y := r (by simp [h, rank3, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hyz,
      Ne.symm hxz])
    have h2 : (cycleProfile g x y z i).rel y z := r (by simp [h, rank3, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hyz,
      Ne.symm hxz])
    have h3 : (cycleProfile g x y z i).rel x z := r (by simp [h, rank3, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hyz,
      Ne.symm hxz])
    exact ⟨iff_of_false (Pref.asymm _ h1) (by rw [h]; decide), iff_of_false (Pref.asymm _ h2) (by rw [h]; decide),
      iff_of_true h3 h⟩
  · have h1 : (cycleProfile g x y z i).rel y x := r (by simp [h, rank3, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hyz,
      Ne.symm hxz])
    have h2 : (cycleProfile g x y z i).rel y z := r (by simp [h, rank3, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hyz,
      Ne.symm hxz])
    have h3 : (cycleProfile g x y z i).rel z x := r (by simp [h, rank3, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hyz,
      Ne.symm hxz])
    exact ⟨iff_of_true h1 h, iff_of_false (Pref.asymm _ h2) (by rw [h]; decide),
      iff_of_false (Pref.asymm _ h3) (by rw [h]; decide)⟩
  · have h1 : (cycleProfile g x y z i).rel x y := r (by simp [h, rank3, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hyz,
      Ne.symm hxz])
    have h2 : (cycleProfile g x y z i).rel z y := r (by simp [h, rank3, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hyz,
      Ne.symm hxz])
    have h3 : (cycleProfile g x y z i).rel z x := r (by simp [h, rank3, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hyz,
      Ne.symm hxz])
    exact ⟨iff_of_false (Pref.asymm _ h1) (by rw [h]; decide), iff_of_true h2 h,
      iff_of_false (Pref.asymm _ h3) (by rw [h]; decide)⟩

/-- **Condorcet cycles occur under weighted majority.** If the electorate can be split into three groups, each
carrying less than half the standing, the three-group profile gives strict weighted majorities for `x` over `y`, `y`
over `z` and `z` over `x`. Weighting votes by standing does not remove Condorcet's paradox. -/
theorem wcycle {g : ι → Fin 3} (hg : ∀ k, 2 * standing w (univ.filter fun i => g i = k) < total w) {x y z : α}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    WMaj w (cycleProfile g x y z) x y ∧ WMaj w (cycleProfile g x y z) y z ∧ WMaj w (cycleProfile g x y z) z x := by
  have e1 : wfor w (cycleProfile g x y z) y x = standing w (univ.filter fun i => g i = 1) :=
    wfor_eq_standing fun i => by simp [(cycleProfile_rel hxy hyz hxz i).1]
  have e2 : wfor w (cycleProfile g x y z) z y = standing w (univ.filter fun i => g i = 2) :=
    wfor_eq_standing fun i => by simp [(cycleProfile_rel hxy hyz hxz i).2.1]
  have e0 : wfor w (cycleProfile g x y z) x z = standing w (univ.filter fun i => g i = 0) :=
    wfor_eq_standing fun i => by simp [(cycleProfile_rel hxy hyz hxz i).2.2]
  have a1 := wfor_add (w := w) (cycleProfile g x y z) hxy
  have a2 := wfor_add (w := w) (cycleProfile g x y z) hyz
  have a3 := wfor_add (w := w) (cycleProfile g x y z) hxz
  have g0 := hg 0
  have g1 := hg 1
  have g2 := hg 2
  refine ⟨?_, ?_, ?_⟩ <;> unfold WMaj <;> linarith

/-- **No cycle while one bloc carries half the standing.** If the voters of a coalition `S` all hold the same
preference `p` and carry at least half the standing, every strict weighted majority agrees with `p`. -/
theorem wmaj_follows_bloc (hw : ∀ i, 0 ≤ w i) {P : Profile ι α} {p : Pref α} {S : Finset ι}
    (hS : ∀ i ∈ S, P i = p) (hh : total w ≤ 2 * standing w S) {a b : α} (h : WMaj w P a b) : p.rel a b := by
  have hab := h.ne
  by_contra hn
  have hba : p.rel b a := (p.total hab).resolve_left hn
  have h1 := standing_le_wfor hw P S fun i hi => by rw [hS i hi]; exact hba
  have h2 := wfor_add (w := w) P hab
  unfold WMaj at h
  linarith

/-- **No weighted cycle with a heavy bloc.** If a coalition voting as one carries at least half the standing, weighted
majority has no strict cycle `x` over `y` over `z` over `x`. In particular, with only two lineages, each voting as
one, Condorcet cycles cannot occur. -/
theorem no_wcycle_of_bloc (hw : ∀ i, 0 ≤ w i) {P : Profile ι α} {p : Pref α} {S : Finset ι}
    (hS : ∀ i ∈ S, P i = p) (hh : total w ≤ 2 * standing w S) {x y z : α} (h1 : WMaj w P x y)
    (h2 : WMaj w P y z) : ¬ WMaj w P z x := fun h3 =>
  p.asymm (p.trans (wmaj_follows_bloc hw hS hh h1) (wmaj_follows_bloc hw hS hh h2))
    (wmaj_follows_bloc hw hS hh h3)

end Tally

/-! ### The adopted weights: a lineage's standing shared by its copies -/

section TWeights

variable {ι : Type u} {α : Type v} {Λ : Type*} [Fintype ι] [DecidableEq Λ]

/-- **The standing rule as voting weights** (Article 3). A voter of lineage `ℓ v` casts its lineage's standing
`σ (ℓ v)` divided by the number of its lineage's copies among the voters. With `σ = 1` every person's lineage weighs 1
and a copy in a lineage of `k` copies weighs `1/k` (`Lex.Majority.lineageWeight`). -/
noncomputable def tweight (ℓ : ι → Λ) (σ : Λ → ℝ) (v : ι) : ℝ :=
  σ (ℓ v) / ((univ.filter fun u => ℓ u = ℓ v).card : ℝ)

/-- The adopted weights are nonnegative when standings are. -/
theorem tweight_nonneg {ℓ : ι → Λ} {σ : Λ → ℝ} (hσ : ∀ L, 0 ≤ σ L) (v : ι) : 0 ≤ tweight ℓ σ v :=
  div_nonneg (hσ _) (Nat.cast_nonneg _)

/-- **A lineage casts exactly its standing, however many copies it has** (copying dilutes and never adds). -/
theorem lineage_sum (ℓ : ι → Λ) (σ : Λ → ℝ) (v : ι) :
    standing (tweight ℓ σ) (univ.filter fun u => ℓ u = ℓ v) = σ (ℓ v) := by
  have hpos : (0 : ℝ) < (univ.filter fun u => ℓ u = ℓ v).card := by
    exact_mod_cast Finset.card_pos.2 ⟨v, by simp⟩
  have : ∀ u ∈ univ.filter (fun u => ℓ u = ℓ v),
      tweight ℓ σ u = σ (ℓ v) / ((univ.filter fun u' => ℓ u' = ℓ v).card : ℝ) := by
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    unfold tweight
    rw [hu]
  unfold standing
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- The standing a lineage present among the voters casts is its standing. -/
theorem standing_lineage (ℓ : ι → Λ) (σ : Λ → ℝ) {L : Λ} (hL : L ∈ univ.image ℓ) :
    standing (tweight ℓ σ) (univ.filter fun u => ℓ u = L) = σ L := by
  obtain ⟨v, -, rfl⟩ := mem_image.1 hL
  exact lineage_sum ℓ σ v

/-- **The electorate's standing is the sum of its lineages' standings**, whatever the copy counts. -/
theorem total_tweight (ℓ : ι → Λ) (σ : Λ → ℝ) : total (tweight ℓ σ) = ∑ L ∈ univ.image ℓ, σ L := by
  unfold total
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image ℓ) (g := ℓ)
    (fun i _ => mem_image_of_mem ℓ (mem_univ i))]
  exact sum_congr rfl fun L hL => standing_lineage ℓ σ hL

/-- **Condorcet cycles occur among three lineages, whatever their copy counts.** Let the voters belong to three
lineages (`ℓ` onto `Fin 3`) with standings `σ`, none carrying half the electorate's, each copy voting with the adopted weight.
If each lineage's copies vote alike, by the Condorcet profile, weighted majority cycles. For persons (equal standing,
Article 3(1)) the condition always holds. -/
theorem cycle_three_lineages {ℓ : ι → Fin 3} (hℓ : Function.Surjective ℓ) {σ : Fin 3 → ℝ}
    (hσ : ∀ k, 2 * σ k < σ 0 + σ 1 + σ 2) {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    WMaj (tweight ℓ σ) (cycleProfile ℓ x y z) x y ∧ WMaj (tweight ℓ σ) (cycleProfile ℓ x y z) y z ∧
      WMaj (tweight ℓ σ) (cycleProfile ℓ x y z) z x := by
  have himg : univ.image ℓ = univ := image_univ_of_surjective hℓ
  have ht : total (tweight ℓ σ) = σ 0 + σ 1 + σ 2 := by
    rw [total_tweight, himg, Fin.sum_univ_three]
  refine wcycle (fun k => ?_) hxy hyz hxz
  rw [standing_lineage ℓ σ (by rw [himg]; exact mem_univ k), ht]
  exact hσ k

/-- **Three lineages of persons can cycle, whatever their copy counts**: with every lineage's standing 1. -/
theorem cycle_three_persons {ℓ : ι → Fin 3} (hℓ : Function.Surjective ℓ) {x y z : α} (hxy : x ≠ y)
    (hyz : y ≠ z) (hxz : x ≠ z) :
    WMaj (tweight ℓ fun _ => 1) (cycleProfile ℓ x y z) x y ∧ WMaj (tweight ℓ fun _ => 1) (cycleProfile ℓ x y z) y z ∧
      WMaj (tweight ℓ fun _ => 1) (cycleProfile ℓ x y z) z x :=
  cycle_three_lineages hℓ (fun _ => by norm_num) hxy hyz hxz

end TWeights

/-! ## 2. Arrow's theorem with weights -/

section WArrow

variable {ι : Type u} {α : Type v} [Fintype ι] {w : ι → ℝ}

omit [Fintype ι] in
/-- A dictator is a decisive coalition of one. -/
theorem dictator_iff_decisive {F : SWF ι α} {d : ι} : F.Dictator d ↔ F.Decisive {d} :=
  ⟨fun h P a b hS => h P a b (hS d (mem_singleton_self d)),
    fun h P a b hd => h P a b fun i hi => by rw [mem_singleton.1 hi]; exact hd⟩

/-- **The decisive coalitions of weighted majority are exactly those carrying more than half the standing**
(nonnegative weights, at least two alternatives). -/
theorem wmaj_decisive_iff (hw : ∀ i, 0 ≤ w i) (hα : ∃ a b : α, a ≠ b) (S : Finset ι) :
    (∀ (P : Profile ι α) a b, (∀ i ∈ S, (P i).rel a b) → WMaj w P a b) ↔ total w < 2 * standing w S := by
  classical
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := hα
    let P : Profile ι α := fun i => if i ∈ S then (base α).toFirst a else (base α).toFirst b
    have hPa : ∀ i ∈ S, (P i).rel a b := fun i hi => by
      simp only [P, ite_eq_left hi]; exact toFirst_first _ a b (Ne.symm hab)
    have hPb : ∀ i, i ∉ S → (P i).rel b a := fun i hi => by
      simp only [P, ite_eq_right hi]; exact toFirst_first _ b a hab
    have e : wfor w P a b = standing w S := wfor_eq_standing fun i =>
      ⟨fun h' => by_contra fun hi => (P i).asymm h' (hPb i hi), fun hi => hPa i hi⟩
    have hm := h P a b hPa
    have h2 := wfor_add (w := w) P hab
    unfold WMaj at hm
    linarith
  · intro h P a b hS
    have hne : S.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne] at h
      simp only [standing, sum_empty, mul_zero] at h
      linarith [total_nonneg hw]
    obtain ⟨i, hi⟩ := hne
    have hab : a ≠ b := (P i).ne (hS i hi)
    have h1 := standing_le_wfor hw P S hS
    have h2 := wfor_add (w := w) P hab
    unfold WMaj
    linarith

/-- **A rule that respects standing** (non-dictatorship in the weighted sense): only coalitions carrying more than
half the standing are decisive. Weighted majority has exactly these decisive coalitions (`wmaj_decisive_iff`); it is
the weighted form of "no voter, and no minority, decides against the rest". -/
def Respecting (w : ι → ℝ) (F : SWF ι α) : Prop := ∀ S, F.Decisive S → total w < 2 * standing w S

/-- **Weighted Pareto**: whenever every voter of positive standing strictly prefers `a` to `b`, society strictly
prefers `a` to `b`. -/
def WPareto (w : ι → ℝ) (F : SWF ι α) : Prop :=
  ∀ (P : Profile ι α) a b, (∀ i, 0 < w i → (P i).rel a b) → ¬ F.R P b a

omit [Fintype ι] in
/-- Weighted Pareto implies weak Pareto. -/
theorem WPareto.weakPareto {F : SWF ι α} (h : WPareto w F) : F.WeakPareto :=
  fun P a b hab => h P a b fun i _ => hab i

/-- **Arrow's theorem, as a hypothesis** for the electorate `ι` and the alternatives `α`: every weakly Pareto, IIA
social welfare function has a dictator. `Lex.Arrow.arrow` proves it for every finite electorate and at least three
alternatives. It is taken here as a hypothesis, not re-proved; every use is discharged by `Lex.Arrow.arrow h3`. -/
def ArrowHolds (ι : Type u) (α : Type v) : Prop := ∀ F : SWF ι α, F.WeakPareto → F.IIA → F.Dictatorial

omit [Fintype ι] in
/-- **Arrow's theorem with weights.** Given Arrow's theorem (`ArrowHolds`), every weighted-Pareto, IIA social welfare
function has a dictator of positive standing: one voter, carrying only its own weight, decides every pair. -/
theorem weighted_arrow (hA : ArrowHolds ι α) {F : SWF ι α} (hP : WPareto w F) (hI : F.IIA)
    (hα : ∃ a b : α, a ≠ b) : ∃ d, 0 < w d ∧ F.Dictator d := by
  classical
  obtain ⟨d, hd⟩ := hA F hP.weakPareto hI
  refine ⟨d, ?_, hd⟩
  by_contra hpos
  obtain ⟨a, b, hab⟩ := hα
  let P : Profile ι α := fun i => if i = d then (base α).toFirst b else (base α).toFirst a
  have h1 : ¬ F.R P b a := hP P a b fun i hi => by
    have : i ≠ d := fun h => hpos (h ▸ hi)
    simp only [P, ite_eq_right this]
    exact toFirst_first _ a b (Ne.symm hab)
  have h2 : ¬ F.R P a b := hd P b a (by simp only [P, ite_eq_left rfl]; exact toFirst_first _ b a hab)
  rcases F.total P a b with h | h
  · exact h2 h
  · exact h1 h

/-- **A rule that respects standing has no dictator carrying at most half the standing.** -/
theorem not_dictator_of_respecting {F : SWF ι α} (hR : Respecting w F) {d : ι} (hd : 2 * w d ≤ total w) :
    ¬ F.Dictator d := fun h => by
  have := hR {d} (dictator_iff_decisive.1 h)
  rw [standing, sum_singleton] at this
  linarith

variable {Λ : Type*} [DecidableEq Λ]

/-- **No lineage carries more than half the standing** (restated from `Lex.Representation.no_lineage_majority`,
which derives it in the axiom system for persons voting by standing, every copy voting, at least two lineages). -/
def NoLineageMajority (w : ι → ℝ) (ℓ : ι → Λ) : Prop :=
  ∀ L, 2 * standing w (univ.filter fun i => ℓ i = L) ≤ total w

/-- With no lineage carrying more than half the standing, no single voter (a copy) does either. -/
theorem NoLineageMajority.voter_le_half (hw : ∀ i, 0 ≤ w i) {ℓ : ι → Λ} (h : NoLineageMajority w ℓ) (d : ι) :
    2 * w d ≤ total w := by
  have h1 := le_standing hw (mem_filter.2 ⟨mem_univ d, rfl⟩ : d ∈ univ.filter fun i => ℓ i = ℓ d)
  have h2 := h (ℓ d)
  linarith

/-- **No dictator.** If no lineage carries more than half the standing, a rule that respects standing has no
dictator. -/
theorem not_dictatorial (hw : ∀ i, 0 ≤ w i) {ℓ : ι → Λ} (hL : NoLineageMajority w ℓ) {F : SWF ι α}
    (hR : Respecting w F) : ¬ F.Dictatorial :=
  fun ⟨d, hd⟩ => not_dictator_of_respecting hR (hL.voter_le_half hw d) hd

/-- **The weighted impossibility: IIA must be relaxed.** Given Arrow's theorem (three or more options), if no
lineage carries more than half the standing, no social welfare function is weakly Pareto, independent of irrelevant
alternatives, and respecting of standing. Anonymity is not among the conditions: weights violate it
(`wmaj_not_anonymous`). -/
theorem weighted_impossibility (hA : ArrowHolds ι α) (hw : ∀ i, 0 ≤ w i) {ℓ : ι → Λ}
    (hL : NoLineageMajority w ℓ) (F : SWF ι α) : ¬ (F.WeakPareto ∧ F.IIA ∧ Respecting w F) :=
  fun ⟨hP, hI, hR⟩ => not_dictatorial hw hL hR (hA F hP hI)

/-- The same with weighted Pareto. -/
theorem weighted_impossibility' (hA : ArrowHolds ι α) (hw : ∀ i, 0 ≤ w i) {ℓ : ι → Λ}
    (hL : NoLineageMajority w ℓ) (F : SWF ι α) : ¬ (WPareto w F ∧ F.IIA ∧ Respecting w F) :=
  fun ⟨hP, hI, hR⟩ => weighted_impossibility hA hw hL F ⟨hP.weakPareto, hI, hR⟩

/-! ### Arrow's theorem discharged: `Lex.Arrow.arrow`

`ArrowHolds` is stated for this module's `SWF`, a verbatim restatement of `Lex.Arrow.SWF` (section 0), so
`Lex.Arrow.arrow` does not apply to it as it stands. The bridge: a ballot here is a ballot there with the same relation
(`Pref.toArrow`, `Pref.ofArrow`, inverse to each other by structure eta), and a social welfare function here is one
there that reads each ballot back (`SWF.toArrow`); weak Pareto, IIA and dictators carry over unchanged. -/

omit [Fintype ι] in
/-- A ballot of this module read as a ballot of `Lex.Arrow`: the same relation. -/
def Pref.toArrow (p : Pref α) : Lex.Arrow.Pref α := ⟨p.rel, p.irrefl, p.trans, p.total⟩

omit [Fintype ι] in
/-- A ballot of `Lex.Arrow` read as a ballot of this module: the same relation. -/
def Pref.ofArrow (p : Lex.Arrow.Pref α) : Pref α := ⟨p.rel, p.irrefl, p.trans, p.total⟩

omit [Fintype ι] in
/-- A social welfare function of this module read as one of `Lex.Arrow`: it ranks a profile of `Lex.Arrow` ballots as
it ranks the same ballots read here. -/
def SWF.toArrow (F : SWF ι α) : Lex.Arrow.SWF ι α where
  R P a b := F.R (fun i => Pref.ofArrow (P i)) a b
  total _ a b := F.total _ a b
  trans _ _ _ _ h1 h2 := F.trans _ h1 h2

/-- **Arrow's theorem, for this module's social welfare functions** (`Lex.Arrow.arrow`, through the bridge): with a
finite electorate and at least three alternatives, every weakly Pareto, IIA social welfare function has a dictator.
It discharges the hypothesis `ArrowHolds`. -/
theorem arrowHolds (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) : ArrowHolds ι α := by
  intro F hP hI
  obtain ⟨d, hd⟩ := Lex.Arrow.arrow h3 F.toArrow
    (fun P a b h => hP (fun i => Pref.ofArrow (P i)) a b h)
    (fun P P' a b h => hI (fun i => Pref.ofArrow (P i)) (fun i => Pref.ofArrow (P' i)) a b h)
  exact ⟨d, fun P a b h => hd (fun i => (P i).toArrow) a b h⟩

/-- **Arrow's theorem with weights, unconditionally** (`weighted_arrow` with `ArrowHolds` discharged by
`Lex.Arrow.arrow`): with a finite electorate and at least three alternatives, every weighted-Pareto, IIA social welfare
function has a dictator of positive standing. -/
theorem weighted_arrow_three (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) {F : SWF ι α} (hP : WPareto w F)
    (hI : F.IIA) : ∃ d, 0 < w d ∧ F.Dictator d :=
  let ⟨a, b, _, hab, _, _⟩ := h3
  weighted_arrow (arrowHolds h3) hP hI ⟨a, b, hab⟩

/-- **The weighted impossibility, unconditionally: IIA must be relaxed** (`weighted_impossibility` with `ArrowHolds`
discharged by `Lex.Arrow.arrow`). With a finite electorate and three or more options, if no lineage carries more than
half the standing, no social welfare function is weakly Pareto, independent of irrelevant alternatives, and respecting
of standing. -/
theorem weighted_impossibility_three (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) (hw : ∀ i, 0 ≤ w i)
    {ℓ : ι → Λ} (hL : NoLineageMajority w ℓ) (F : SWF ι α) : ¬ (F.WeakPareto ∧ F.IIA ∧ Respecting w F) :=
  weighted_impossibility (arrowHolds h3) hw hL F

/-- **The weighted impossibility with weighted Pareto, unconditionally** (`weighted_impossibility'` with `ArrowHolds`
discharged by `Lex.Arrow.arrow`). -/
theorem weighted_impossibility'_three (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) (hw : ∀ i, 0 ≤ w i)
    {ℓ : ι → Λ} (hL : NoLineageMajority w ℓ) (F : SWF ι α) : ¬ (WPareto w F ∧ F.IIA ∧ Respecting w F) :=
  weighted_impossibility' (arrowHolds h3) hw hL F

/-! ### Each condition of the weighted impossibility is needed -/

/-- The dictatorship of voter `d`: society ranks as `d` does. -/
def dictatorship (d : ι) : SWF ι α where
  R P a b := ¬ (P d).rel b a
  total P a b := by
    by_cases h : (P d).rel b a
    · exact Or.inr ((P d).asymm h)
    · exact Or.inl h
  trans P {a b c} h1 h2 := by
    intro hca
    by_cases hab : a = b
    · subst hab; exact h2 hca
    · have h' : (P d).rel a b := ((P d).total hab).resolve_right h1
      exact h2 ((P d).trans hca h')

omit [Fintype ι] in
/-- A dictatorship is weakly Pareto. -/
theorem dictatorship_pareto (d : ι) : (dictatorship d : SWF ι α).WeakPareto :=
  fun _ _ _ h hn => hn (h d)

omit [Fintype ι] in
/-- A dictatorship is independent of irrelevant alternatives. -/
theorem dictatorship_iia (d : ι) : (dictatorship d : SWF ι α).IIA :=
  fun _ _ _ _ h => not_congr (h d).2

omit [Fintype ι] in
/-- In a dictatorship of `d`, the voter `d` is a dictator. -/
theorem dictatorship_dictator (d : ι) : (dictatorship d : SWF ι α).Dictator d :=
  fun _ _ _ h hn => hn h

/-- **A dictatorship respects standing exactly when the dictator carries more than half of it** (nonnegative
weights, two or more alternatives). -/
theorem dictatorship_respecting_iff (hw : ∀ i, 0 ≤ w i) (hα : ∃ a b : α, a ≠ b) (d : ι) :
    Respecting w (dictatorship d : SWF ι α) ↔ total w < 2 * w d := by
  classical
  constructor
  · intro h
    have := h {d} (dictator_iff_decisive.1 (dictatorship_dictator d))
    rwa [standing, sum_singleton] at this
  · intro h S hS
    have hd : d ∈ S := by
      by_contra hdS
      obtain ⟨a, b, hab⟩ := hα
      let P : Profile ι α := fun i => if i = d then (base α).toFirst b else (base α).toFirst a
      have h1 := hS P a b fun i hi => by
        have : i ≠ d := fun e => hdS (e ▸ hi)
        simp only [P, ite_eq_right this]
        exact toFirst_first _ a b (Ne.symm hab)
      have h2 : (P d).rel b a := by simp only [P, ite_eq_left rfl]; exact toFirst_first _ b a hab
      exact h1 fun h3 => (P d).asymm h3 h2
    linarith [le_standing hw hd]

/-- **The premise "no lineage carries more than half" is needed.** With two voters of weights 2 and 1 (a lineage
carrying two thirds of the standing), the dictatorship of the heavier voter is weakly Pareto, IIA and respecting of
standing: the weighted impossibility fails. -/
theorem lineage_majority_needed (hα : ∃ a b : α, a ≠ b) :
    ∃ F : SWF (Fin 2) α, F.WeakPareto ∧ F.IIA ∧ Respecting (fun i : Fin 2 => if i = 0 then (2 : ℝ) else 1) F ∧
      ¬ NoLineageMajority (fun i : Fin 2 => if i = 0 then (2 : ℝ) else 1) id := by
  have hw : ∀ i : Fin 2, (0 : ℝ) ≤ if i = 0 then 2 else 1 := fun i => by split_ifs <;> norm_num
  have ht : total (fun i : Fin 2 => if i = 0 then (2 : ℝ) else 1) = 3 := by
    simp [total, Fin.sum_univ_two]; norm_num
  refine ⟨dictatorship 0, dictatorship_pareto 0, dictatorship_iia 0,
    (dictatorship_respecting_iff hw hα 0).2 (by rw [ht]; norm_num), fun h => ?_⟩
  have h0 := h 0
  have e : (univ.filter fun i : Fin 2 => id i = 0) = {0} := by decide
  rw [e, standing, sum_singleton, ht] at h0
  norm_num at h0

/-- The rule that ties every pair. -/
def tieRule : SWF ι α where
  R _ _ _ := True
  total _ _ _ := Or.inl trivial
  trans _ {_ _ _} _ _ := trivial

/-- **Pareto is needed**: the tie rule is IIA and respects standing (no coalition decides anything), but is not
weakly Pareto. -/
theorem tie_iia_respecting_not_pareto (hα : ∃ a b : α, a ≠ b) :
    (tieRule : SWF ι α).IIA ∧ Respecting w (tieRule : SWF ι α) ∧ ¬ (tieRule : SWF ι α).WeakPareto := by
  obtain ⟨a, b, hab⟩ := hα
  have key : ∃ a' b' : α, (base α).rel a' b' := by
    rcases (base α).total hab with h | h
    · exact ⟨a, b, h⟩
    · exact ⟨b, a, h⟩
  obtain ⟨a', b', h'⟩ := key
  refine ⟨fun _ _ _ _ _ => Iff.rfl, fun S hS => ?_, fun hP => hP (fun _ => base α) a' b' (fun _ => h') trivial⟩
  exact absurd trivial (hS (fun _ => base α) a' b' fun _ _ => h')

end WArrow

/-! ### The weighted Borda count: Pareto and respecting standing, so it must give up IIA -/

section Borda

variable {ι : Type u} {α : Type v} [Fintype ι] [Fintype α] {w : ι → ℝ}

open Classical in
/-- A voter's Borda points for `a`: the number of alternatives it ranks below `a`. -/
noncomputable def points (p : Pref α) (a : α) : ℕ := (univ.filter fun x => p.rel a x).card

/-- **The weighted Borda count**: society ranks the alternatives by their standing-weighted Borda points. -/
noncomputable def wborda (w : ι → ℝ) : SWF ι α where
  R P a b := ∑ i, w i * (points (P i) b : ℝ) ≤ ∑ i, w i * (points (P i) a : ℝ)
  total _ _ _ := le_total _ _
  trans _ {_ _ _} h1 h2 := h2.trans h1

/-- A voter who prefers `a` to `b` gives `a` more points than `b`. -/
theorem points_lt (p : Pref α) {a b : α} (h : p.rel a b) : points p b < points p a := by
  classical
  unfold points
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨b, ?_, ?_⟩)
  · intro x hx
    exact mem_filter.2 ⟨mem_univ x, p.trans h (mem_filter.1 hx).2⟩
  · exact mem_filter.2 ⟨mem_univ b, h⟩
  · intro hb
    exact p.irrefl b (mem_filter.1 hb).2

/-- No alternative gets more than `|α| - 1` points. -/
theorem points_le (p : Pref α) (a : α) : points p a ≤ Fintype.card α - 1 := by
  classical
  unfold points
  have : (univ.filter fun x => p.rel a x) ⊆ univ.erase a := fun x hx =>
    mem_erase.2 ⟨fun e => p.irrefl a (e ▸ (mem_filter.1 hx).2), mem_univ x⟩
  have h := card_le_card this
  rwa [card_erase_of_mem (mem_univ a), card_univ] at h

/-- An alternative ranked first gets `|α| - 1` points. -/
theorem points_first {p : Pref α} {a : α} (h : p.First a) : points p a = Fintype.card α - 1 := by
  classical
  unfold points
  have : (univ.filter fun x => p.rel a x) = univ.erase a := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
    exact ⟨fun h' e => p.irrefl a (e ▸ h'), fun hx => h x hx⟩
  rw [this, card_erase_of_mem (mem_univ a), card_univ]

/-- An alternative ranked last gets no points. -/
theorem points_last {p : Pref α} {a : α} (h : p.Last a) : points p a = 0 := by
  classical
  unfold points
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x _ hx
  by_cases e : x = a
  · exact p.irrefl a (e ▸ hx)
  · exact p.asymm hx (h x e)

/-- **The weighted Borda count is weighted Pareto** (nonnegative weights, some voter of positive standing). -/
theorem wborda_wpareto (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) : WPareto w (wborda w : SWF ι α) := by
  intro P a b h
  show ¬ ∑ i, w i * (points (P i) a : ℝ) ≤ ∑ i, w i * (points (P i) b : ℝ)
  refine not_le.2 (sum_lt_sum (fun i _ => ?_) ?_)
  · rcases (hw i).lt_or_eq with hp | hp
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast (points_lt _ (h i hp)).le) (hw i)
    · rw [← hp]; simp
  · obtain ⟨i, hi⟩ := hpos
    exact ⟨i, mem_univ i, mul_lt_mul_of_pos_left (by exact_mod_cast points_lt _ (h i hi)) hi⟩

/-- **The weighted Borda count respects standing**: no coalition carrying at most half the standing is decisive
(nonnegative weights, two or more alternatives). -/
theorem wborda_respecting (hw : ∀ i, 0 ≤ w i) (hα : ∃ a b : α, a ≠ b) : Respecting w (wborda w : SWF ι α) := by
  classical
  intro S hS
  by_contra hle
  push Not at hle
  obtain ⟨a, b, hab⟩ := hα
  let P : Profile ι α := fun i => if i ∈ S then (base α).toFirst a else ((base α).toLast a).toFirst b
  have hPS : ∀ i ∈ S, (P i).rel a b := fun i hi => by
    simp only [P, ite_eq_left hi]; exact toFirst_first _ a b (Ne.symm hab)
  have hfirst : ∀ i, i ∉ S → (P i).First b := fun i hi => by
    simp only [P, ite_eq_right hi]; exact toFirst_first _ b
  have hlast : ∀ i, i ∉ S → (P i).Last a := fun i hi x hx => by
    simp only [P, ite_eq_right hi]
    by_cases hxb : x = b
    · rw [hxb]; exact toFirst_first _ b a hab
    · exact (toFirst_rel _ hxb hab).2 (toLast_last _ a x hx)
  apply hS P a b hPS
  show ∑ i, w i * (points (P i) a : ℝ) ≤ ∑ i, w i * (points (P i) b : ℝ)
  set k : ℝ := ((Fintype.card α - 1 : ℕ) : ℝ) with hkdef
  have hk : 0 ≤ k := Nat.cast_nonneg _
  rw [← sum_add_sum_compl S, ← sum_add_sum_compl S (fun i => w i * (points (P i) b : ℝ))]
  have e1 : ∑ i ∈ Sᶜ, w i * (points (P i) a : ℝ) = 0 :=
    sum_eq_zero fun i hi => by rw [points_last (hlast i (mem_compl.1 hi))]; simp
  have e2 : ∑ i ∈ Sᶜ, w i * (points (P i) b : ℝ) = standing w Sᶜ * k := by
    rw [standing, sum_mul]
    exact sum_congr rfl fun i hi => by rw [points_first (hfirst i (mem_compl.1 hi))]
  have l1 : ∑ i ∈ S, w i * (points (P i) a : ℝ) ≤ standing w S * k := by
    rw [standing, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by rw [hkdef]; exact_mod_cast points_le _ a) (hw i)
  have l2 : 0 ≤ ∑ i ∈ S, w i * (points (P i) b : ℝ) :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)
  have hc := standing_add_compl (w := w) S
  have : standing w S * k ≤ standing w Sᶜ * k := mul_le_mul_of_nonneg_right (by linarith) hk
  linarith

/-- **IIA is the condition to relax.** Given Arrow's theorem, and with no lineage carrying more than half the
standing, the weighted Borda count (weighted Pareto and respecting standing) is not IIA. So Pareto and standing-
respecting non-dictatorship can be kept together, and IIA is what gives. -/
theorem wborda_not_iia (hA : ArrowHolds ι α) (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) {Λ : Type*} [DecidableEq Λ]
    {ℓ : ι → Λ} (hL : NoLineageMajority w ℓ) (hα : ∃ a b : α, a ≠ b) : ¬ (wborda w : SWF ι α).IIA :=
  fun hI => weighted_impossibility' hA hw hL _ ⟨wborda_wpareto hw hpos, hI, wborda_respecting hw hα⟩

/-- **IIA is the condition to relax, unconditionally** (`wborda_not_iia` with `ArrowHolds` discharged by
`Lex.Arrow.arrow`). With three or more options and no lineage carrying more than half the standing, the weighted Borda
count (weighted Pareto and respecting standing) is not IIA. -/
theorem wborda_not_iia_three (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i)
    {Λ : Type*} [DecidableEq Λ] {ℓ : ι → Λ} (hL : NoLineageMajority w ℓ) : ¬ (wborda w : SWF ι α).IIA :=
  let ⟨a, b, _, hab, _, _⟩ := h3
  wborda_not_iia (arrowHolds h3) hw hpos hL ⟨a, b, hab⟩

end Borda

/-! ### Weights violate anonymity -/

section Anonymity

variable {ι : Type u} {α : Type v} [Fintype ι] {w : ι → ℝ}

/-- A relation-valued rule is anonymous: relabelling the voters changes no social comparison. -/
def RelAnonymous (Rel : Profile ι α → α → α → Prop) : Prop :=
  ∀ (σ : Equiv.Perm ι) (P : Profile ι α) a b, Rel (fun i => P (σ i)) a b ↔ Rel P a b

/-- **Weighted majority is not anonymous** when swapping two voters' ballots can move a coalition across one half:
`S` contains `u` but not `v`, carries more than half the standing, and the swapped coalition at most half. -/
theorem wmaj_not_anonymous [DecidableEq ι] (hw : ∀ i, 0 ≤ w i) {u v : ι} {S : Finset ι}
    (hu : u ∈ S) (hv : v ∉ S) (h1 : total w < 2 * standing w S) (h2 : 2 * (standing w S - w u + w v) ≤ total w)
    (hα : ∃ a b : α, a ≠ b) : ¬ RelAnonymous (WMaj w : Profile ι α → α → α → Prop) := by
  classical
  intro hA
  obtain ⟨a, b, hab⟩ := hα
  let P : Profile ι α := fun i => if i ∈ S then (base α).toFirst a else (base α).toFirst b
  have hPa : ∀ i, i ∈ S → (P i).rel a b := fun i hi => by
    simp only [P, ite_eq_left hi]; exact toFirst_first _ a b (Ne.symm hab)
  have hPb : ∀ i, i ∉ S → (P i).rel b a := fun i hi => by
    simp only [P, ite_eq_right hi]; exact toFirst_first _ b a hab
  have hwin : WMaj w P a b := (wmaj_decisive_iff hw ⟨a, b, hab⟩ S).2 h1 P a b hPa
  have hlose : ¬ WMaj w (fun i => P (Equiv.swap u v i)) a b := by
    have e : wfor w (fun i => P (Equiv.swap u v i)) a b = ∑ i, if Equiv.swap u v i ∈ S then w i else 0 := by
      unfold wfor
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : Equiv.swap u v i ∈ S
      · rw [ite_eq_left (hPa _ hi), ite_eq_left hi]
      · rw [ite_eq_right (fun h => (P (Equiv.swap u v i)).asymm h (hPb _ hi)), ite_eq_right hi]
    have e2 : (∑ i, if Equiv.swap u v i ∈ S then w i else 0) = ∑ j ∈ S, w (Equiv.swap u v j) := by
      have := Equiv.sum_comp (Equiv.swap u v) (fun j => if j ∈ S then w (Equiv.swap u v j) else 0)
      simp only [Equiv.swap_apply_self] at this
      rw [this, sum_ite_mem, univ_inter]
    have e3 : ∑ j ∈ S, w (Equiv.swap u v j) = standing w S - w u + w v := by
      rw [← add_sum_erase S _ hu, standing, ← add_sum_erase S w hu]
      have : ∑ j ∈ S.erase u, w (Equiv.swap u v j) = ∑ j ∈ S.erase u, w j := sum_congr rfl fun j hj => by
        have hju : j ≠ u := ne_of_mem_erase hj
        have hjv : j ≠ v := fun e => hv (e ▸ mem_of_mem_erase hj)
        rw [Equiv.swap_apply_of_ne_of_ne hju hjv]
      rw [this, Equiv.swap_apply_left]
      ring
    have h3 := wfor_add (w := w) (fun i => P (Equiv.swap u v i)) hab
    unfold WMaj
    linarith
  exact hlose ((hA (Equiv.swap u v) P a b).2 hwin)

end Anonymity

/-! ### A worked case: one individual and an AI lineage of two copies -/

/-- Three voters: an individual (voter 0) and the two copies of an AI lineage (voters 1 and 2). -/
def lin3 : Fin 3 → Fin 2 := fun i => if i = 0 then 0 else 1

/-- Under the adopted rule the individual weighs 1 and each copy 1/2. -/
theorem tweight_lin3 : tweight lin3 (fun _ => (1 : ℝ)) = fun i => if i = 0 then 1 else 1 / 2 := by
  have hc : ∀ v : Fin 3, (univ.filter fun u => lin3 u = lin3 v).card = if v = 0 then 1 else 2 := by decide
  funext v
  rw [tweight, hc]
  split_ifs <;> norm_num

/-- The electorate of `lin3` carries standing 2 (two lineages of standing 1). -/
theorem total_lin3 : total (tweight lin3 fun _ => (1 : ℝ)) = 2 := by
  rw [tweight_lin3]
  simp [total, Fin.sum_univ_three]
  norm_num

/-- **Weights violate anonymity: a worked case.** With an individual and an AI lineage of two copies, weighted
majority is not anonymous: if the individual and one copy are for `a` and the other copy for `b`, `a` wins (3/2 to
1/2); swap the individual's ballot with that of the copy for `b`, so that both copies are for `a` and the individual
for `b`, and `a` no longer wins (1 to 1). -/
theorem lin3_not_anonymous {α : Type v} (hα : ∃ a b : α, a ≠ b) :
    ¬ RelAnonymous (WMaj (tweight lin3 fun _ => (1 : ℝ)) : Profile (Fin 3) α → α → α → Prop) := by
  have hw : ∀ i, 0 ≤ tweight lin3 (fun _ => (1 : ℝ)) i := tweight_nonneg fun _ => zero_le_one
  have hS : standing (tweight lin3 fun _ => (1 : ℝ)) {0, 2} = 3 / 2 := by
    rw [tweight_lin3, standing, sum_pair (by decide)]
    norm_num
  refine wmaj_not_anonymous (u := 0) (v := 1) (S := {0, 2}) hw (by decide) (by decide) ?_ ?_ hα
  · rw [total_lin3, hS]; norm_num
  · rw [total_lin3, hS, tweight_lin3]; norm_num

/-! ### Ties: an exact half split leaves no strict winner -/

section Ties

variable {ι : Type u} {α : Type v} [Fintype ι] {w : ι → ℝ}

/-- **An exact half split has no strict Condorcet winner.** If a coalition `S` carries exactly half the standing, all
of `S` rank `a` first and all the others rank `b ≠ a` first, no option beats every other by weighted majority. This
is why generic weights (`Generic`) are needed for a strict winner; the adopted weights are not generic (two individuals, or an
individual and a two-copy lineage, can split exactly). -/
theorem no_strict_winner_of_half (hw : ∀ i, 0 ≤ w i) {P : Profile ι α} {S : Finset ι}
    (hS : 2 * standing w S = total w) {a b : α} (hab : a ≠ b) (ha : ∀ i ∈ S, (P i).First a)
    (hb : ∀ i ∉ S, (P i).First b) : ¬ ∃ m, ∀ x, x ≠ m → WMaj w P m x := by
  classical
  rintro ⟨m, hm⟩
  have hc := standing_add_compl (w := w) S
  by_cases hma : m = a
  · subst hma
    have h := hm b (Ne.symm hab)
    have h1 := standing_le_wfor hw P Sᶜ fun i hi => hb i (mem_compl.1 hi) m hab
    have h2 := wfor_add (w := w) P hab
    unfold WMaj at h
    linarith
  · have h := hm a (Ne.symm hma)
    have h1 := standing_le_wfor hw P S fun i hi => ha i hi m hma
    have h2 := wfor_add (w := w) P hma
    unfold WMaj at h
    linarith

end Ties

/-! ## 3. Single-peaked preferences: the weighted median voter -/

section SinglePeaked

variable {ι : Type u} {α : Type v} [Fintype ι] [LinearOrder α] {w : ι → ℝ}

/-- `p` is single-peaked on the line `α` with peak `t` (restated from `Lex.Arrow.SinglePeaked`). -/
def SinglePeaked (p : Pref α) (t : α) : Prop :=
  (∀ x y, y < x → x ≤ t → p.rel x y) ∧ (∀ x y, x < y → t ≤ x → p.rel x y)

/-- The peak is the voter's favourite. -/
theorem SinglePeaked.top {p : Pref α} {t : α} (h : SinglePeaked p t) {x : α} (hx : x ≠ t) : p.rel t x := by
  rcases hx.lt_or_gt with hx | hx
  · exact h.1 t x hx le_rfl
  · exact h.2 t x hx le_rfl

/-- The peak is ranked first. -/
theorem SinglePeaked.first {p : Pref α} {t : α} (h : SinglePeaked p t) : p.First t := fun _ hx => h.top hx

/-- `m` lies strictly between `u` and `w` on the line. -/
def Btw (u m w : α) : Prop := (u < m ∧ m < w) ∨ (w < m ∧ m < u)

/-- A single-peaked voter never ranks the middle one of three alternatives last. -/
theorem SinglePeaked.never_last {p : Pref α} {t : α} (h : SinglePeaked p t) {u m w : α} (hb : Btw u m w) :
    ¬ (p.rel u m ∧ p.rel w m) := by
  rintro ⟨hu, hw⟩
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases le_or_gt m t with hm | hm
    · exact p.asymm hu (h.1 m u h1 hm)
    · exact p.asymm hw (h.2 m w h2 hm.le)
  · rcases le_or_gt m t with hm | hm
    · exact p.asymm hw (h.1 m w h1 hm)
    · exact p.asymm hu (h.2 m u h2 hm.le)

/-- Of three distinct points on a line, one lies between the other two. -/
theorem btw3 {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : Btw a b c ∨ Btw b c a ∨ Btw c a b := by
  unfold Btw
  rcases hab.lt_or_gt with h1 | h1 <;> rcases hbc.lt_or_gt with h2 | h2 <;> rcases hac.lt_or_gt with h3 | h3 <;>
    first | (exfalso; order) | tauto

/-- **Weighted majority is transitive on single-peaked profiles, for every nonnegative weighting.** If strict
weighted majorities prefer `a` to `b` and `b` to `c`, one prefers `a` to `c`. No genericity is needed: the strict
relation never cycles; only completeness needs generic weights (`wmaj_or_of_generic`). -/
theorem wmaj_trans_sp (hw : ∀ i, 0 ≤ w i) {P : Profile ι α} {pk : ι → α} (hsp : ∀ i, SinglePeaked (P i) (pk i))
    {a b c : α} (h1 : WMaj w P a b) (h2 : WMaj w P b c) : WMaj w P a c := by
  have hab := h1.ne
  have hbc := h2.ne
  have hac : a ≠ c := by
    rintro rfl
    exact h1.asymm h2
  unfold WMaj at h1 h2 ⊢
  rcases btw3 hab hbc hac with hm | hm | hm
  · -- `b` lies between `a` and `c`: nobody ranks `b` last
    have nl : ∀ i, ¬ ((P i).rel a b ∧ (P i).rel c b) := fun i => (hsp i).never_last hm
    have m1 : wfor w P a b ≤ wfor w P a c := wfor_mono hw fun i h =>
      (P i).trans h (((P i).total hbc).resolve_right fun h' => nl i ⟨h, h'⟩)
    have m2 : wfor w P c a ≤ wfor w P b a := wfor_mono hw fun i h => by
      rcases (P i).total hab with h' | h'
      · exact absurd ⟨h', (P i).trans h h'⟩ (nl i)
      · exact h'
    linarith
  · -- `c` lies between `b` and `a`: impossible
    have nl : ∀ i, ¬ ((P i).rel b c ∧ (P i).rel a c) := fun i => (hsp i).never_last hm
    have m1 : wfor w P a b ≤ wfor w P c b := wfor_mono hw fun i h => by
      rcases (P i).total hbc with h' | h'
      · exact absurd ⟨h', (P i).trans h h'⟩ (nl i)
      · exact h'
    have m2 : wfor w P b c ≤ wfor w P b a := wfor_mono hw fun i h => by
      rcases (P i).total hab with h' | h'
      · exact absurd ⟨h, (P i).trans h' h⟩ (nl i)
      · exact h'
    linarith
  · -- `a` lies between `c` and `b`: nobody ranks `a` last
    have nl : ∀ i, ¬ ((P i).rel c a ∧ (P i).rel b a) := fun i => (hsp i).never_last hm
    have m1 : wfor w P b c ≤ wfor w P a c := wfor_mono hw fun i h => by
      rcases (P i).total hac with h' | h'
      · exact h'
      · exact absurd ⟨h', (P i).trans h h'⟩ (nl i)
    have m2 : wfor w P c a ≤ wfor w P c b := wfor_mono hw fun i h => by
      rcases (P i).total hab with h' | h'
      · exact (P i).trans h h'
      · exact absurd ⟨h, h'⟩ (nl i)
    linarith

omit [LinearOrder α] in
/-- **With generic weights there are no ties**: of two distinct alternatives, one beats the other. -/
theorem wmaj_or_of_generic (hg : Generic w) (P : Profile ι α) {a b : α} (hab : a ≠ b) :
    WMaj w P a b ∨ WMaj w P b a := by
  classical
  have h1 := hg (univ.filter fun i => (P i).rel a b)
  have e : standing w (univ.filter fun i => (P i).rel a b) = wfor w P a b := rfl
  rw [e] at h1
  have h2 := wfor_add (w := w) P hab
  rcases lt_or_gt_of_ne (show wfor w P a b ≠ wfor w P b a by intro h; apply h1; linarith) with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- **Weighted majority is a strict linear order** on single-peaked profiles with generic weights. -/
def wmajPref (hw : ∀ i, 0 ≤ w i) (hg : Generic w) (P : Profile ι α) (pk : ι → α)
    (hsp : ∀ i, SinglePeaked (P i) (pk i)) : Pref α where
  rel := WMaj w P
  irrefl _ h := lt_irrefl _ h
  trans h1 h2 := wmaj_trans_sp hw hsp h1 h2
  total hab := wmaj_or_of_generic hg P hab

/-- **Equal weights with an odd electorate are generic**: Black's oddness condition is the special case. -/
theorem generic_one_of_odd (hodd : Odd (Fintype.card ι)) : Generic (fun _ : ι => (1 : ℝ)) := by
  intro S h
  simp only [standing, total, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  obtain ⟨k, hk⟩ := hodd
  have h' : ((2 * S.card : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by rw [← hk]; push_cast; linarith
  have h2 : 2 * S.card = 2 * k + 1 := by exact_mod_cast h'
  omega

/-- `m` is a **weighted median** of the peaks: the peaks at or left of `m` carry at least half the standing, and so do
the peaks at or right of `m`. -/
def IsWMedian (w : ι → ℝ) (pk : ι → α) (m : α) : Prop :=
  total w ≤ 2 * standing w (univ.filter fun i => pk i ≤ m) ∧
    total w ≤ 2 * standing w (univ.filter fun i => m ≤ pk i)

/-- `m` is a **strict weighted median**: more than half the standing lies at or left of it, and more than half at or
right of it. -/
def IsStrictWMedian (w : ι → ℝ) (pk : ι → α) (m : α) : Prop :=
  total w < 2 * standing w (univ.filter fun i => pk i ≤ m) ∧
    total w < 2 * standing w (univ.filter fun i => m ≤ pk i)

/-- **A weighted median exists** (nonnegative weights, at least one voter), and it can be taken among the peaks. -/
theorem exists_wmedian (hw : ∀ i, 0 ≤ w i) [Nonempty ι] (pk : ι → α) : ∃ m, IsWMedian w pk m := by
  let A := (univ.image pk).filter fun t => total w ≤ 2 * standing w (univ.filter fun i => pk i ≤ t)
  have hA : A.Nonempty := by
    obtain ⟨i0, -, hmax⟩ := univ.exists_max_image pk univ_nonempty
    refine ⟨pk i0, mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), ?_⟩⟩
    rw [filter_true_of_mem fun i _ => hmax i (mem_univ _), standing_univ]
    linarith [total_nonneg hw]
  obtain ⟨m, hmA, hmin⟩ := A.exists_min_image id hA
  have hm1 : total w ≤ 2 * standing w (univ.filter fun i => pk i ≤ m) := (mem_filter.1 hmA).2
  refine ⟨m, hm1, ?_⟩
  have hlt : 2 * standing w (univ.filter fun i => pk i < m) ≤ total w := by
    by_contra hcon
    push Not at hcon
    have hne : (univ.filter fun i => pk i < m).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, standing, sum_empty] at hcon
      linarith [total_nonneg hw]
    obtain ⟨j, hj, hjmax⟩ := (univ.filter fun i => pk i < m).exists_max_image pk hne
    have hjm : pk j < m := (mem_filter.1 hj).2
    have hsub : (univ.filter fun i => pk i < m) ⊆ univ.filter fun i => pk i ≤ pk j :=
      fun i hi => mem_filter.2 ⟨mem_univ _, hjmax i hi⟩
    have hjA : pk j ∈ A :=
      mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), by linarith [standing_mono hw hsub]⟩
    exact absurd (hmin _ hjA) (not_le.2 hjm)
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset ι) (fun i => pk i < m) w
  have e : (univ.filter fun i => ¬ pk i < m) = univ.filter fun i => m ≤ pk i := filter_congr fun i _ => not_lt
  rw [e] at hsplit
  have : standing w (univ.filter fun i => pk i < m) + standing w (univ.filter fun i => m ≤ pk i) = total w :=
    hsplit
  linarith

/-- With generic weights every weighted median is strict. -/
theorem IsWMedian.strict_of_generic {pk : ι → α} {m : α} (h : IsWMedian w pk m) (hg : Generic w) :
    IsStrictWMedian w pk m :=
  ⟨lt_of_le_of_ne h.1 (Ne.symm (hg _)), lt_of_le_of_ne h.2 (Ne.symm (hg _))⟩

/-- **The weighted median is never beaten** (single-peaked preferences, any nonnegative weights): no option has a
strict weighted majority against it. -/
theorem wmedian_unbeaten (hw : ∀ i, 0 ≤ w i) {P : Profile ι α} {pk : ι → α}
    (hsp : ∀ i, SinglePeaked (P i) (pk i)) {m : α} (hm : IsWMedian w pk m) (x : α) : ¬ WMaj w P x m := by
  intro h
  have hxm : x ≠ m := h.ne
  have hc := wfor_add (w := w) P hxm
  unfold WMaj at h
  rcases hxm.lt_or_gt with hlt | hgt
  · have := standing_le_wfor hw P (univ.filter fun i => m ≤ pk i) fun i hi =>
      (hsp i).1 m x hlt (mem_filter.1 hi).2
    have := hm.2
    linarith
  · have := standing_le_wfor hw P (univ.filter fun i => pk i ≤ m) fun i hi =>
      (hsp i).2 m x hgt (mem_filter.1 hi).2
    have := hm.1
    linarith

/-- **The strict weighted median beats every other option** by weighted majority (single-peaked preferences). -/
theorem wmedian_beats (hw : ∀ i, 0 ≤ w i) {P : Profile ι α} {pk : ι → α} (hsp : ∀ i, SinglePeaked (P i) (pk i))
    {m : α} (hm : IsStrictWMedian w pk m) {x : α} (hx : x ≠ m) : WMaj w P m x := by
  have hc := wfor_add (w := w) P (Ne.symm hx)
  unfold WMaj
  rcases hx.lt_or_gt with hlt | hgt
  · have := standing_le_wfor hw P (univ.filter fun i => m ≤ pk i) fun i hi =>
      (hsp i).1 m x hlt (mem_filter.1 hi).2
    have := hm.2
    linarith
  · have := standing_le_wfor hw P (univ.filter fun i => pk i ≤ m) fun i hi =>
      (hsp i).2 m x hgt (mem_filter.1 hi).2
    have := hm.1
    linarith

omit [LinearOrder α] in
/-- A weighted Condorcet winner (an option beating each other option) is unique. -/
theorem wwinner_unique {P : Profile ι α} {m m' : α} (hm : ∀ x, x ≠ m → WMaj w P m x)
    (hm' : ∀ x, x ≠ m' → WMaj w P m' x) : m = m' := by
  by_contra h
  exact (hm m' (Ne.symm h)).asymm (hm' m h)

/-- **Black's median voter theorem, weighted by standing.** With single-peaked preferences and generic weights, the
weighted median peak is the unique weighted Condorcet winner, and weighted majority is transitive and complete (a
strict linear order). -/
theorem weighted_black (hw : ∀ i, 0 ≤ w i) (hg : Generic w) [Nonempty ι] (P : Profile ι α) (pk : ι → α)
    (hsp : ∀ i, SinglePeaked (P i) (pk i)) :
    (∃ m, IsWMedian w pk m ∧ (∀ x, x ≠ m → WMaj w P m x) ∧ ∀ m', (∀ x, x ≠ m' → WMaj w P m' x) → m' = m) ∧
      (∀ a b c, WMaj w P a b → WMaj w P b c → WMaj w P a c) ∧ (∀ a b, a ≠ b → WMaj w P a b ∨ WMaj w P b a) := by
  obtain ⟨m, hm⟩ := exists_wmedian hw pk
  have hwin := fun x (hx : x ≠ m) => wmedian_beats hw hsp (hm.strict_of_generic hg) hx
  exact ⟨⟨m, hm, hwin, fun m' hm' => wwinner_unique hm' hwin⟩, fun a b c => wmaj_trans_sp hw hsp,
    fun a b => wmaj_or_of_generic hg P⟩

end SinglePeaked

/-! ### Genericity is needed: worked cases -/

/-- The strict preference on `Fin n` ranking by an injective `f` (lower first). -/
def ofRank {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) : Pref (Fin n) := ofEmb ⟨f, hf⟩

/-- Under `ofRank f`, `x` is preferred to `y` iff `f x < f y`. -/
theorem ofRank_rel {n : ℕ} {f : Fin n → ℕ} {hf : Function.Injective f} {x y : Fin n} :
    (ofRank f hf).rel x y ↔ f x < f y := Iff.rfl

/-- The rank `0, 1, 2` on `Fin 3` (peak at 0). -/
def rk0 : Fin 3 → ℕ := fun x => x.val

/-- The rank `1, 2, 0` on `Fin 3` (peak at 1, then 2, then 0). -/
def rk1 : Fin 3 → ℕ := fun x => if x = 0 then 2 else x.val - 1

/-- The rank `rk0` is injective. -/
theorem rk0_inj : Function.Injective rk0 := by decide
/-- The rank `rk1` is injective. -/
theorem rk1_inj : Function.Injective rk1 := by decide

/-- Both ranks are single-peaked on the line `0 < 1 < 2`, with peaks 0 and 1. -/
theorem rk_sp : SinglePeaked (ofRank rk0 rk0_inj) 0 ∧ SinglePeaked (ofRank rk1 rk1_inj) 1 := by
  simp only [SinglePeaked, ofRank_rel]
  decide

/-- Two voters with the ranks `0 1 2` and `1 2 0`. -/
def twoVoters : Profile (Fin 2) (Fin 3) := fun i => if i = 0 then ofRank rk0 rk0_inj else ofRank rk1 rk1_inj

/-- The weak weighted majority relation: `a` gets at least as much standing as `b`. -/
def WR {ι : Type u} {α : Type v} [Fintype ι] (w : ι → ℝ) (P : Profile ι α) (a b : α) : Prop :=
  wfor w P b a ≤ wfor w P a b

/-- **Without generic weights the weak majority relation is not transitive**, even on single-peaked profiles. Two
individuals (weight 1 each, peaks 0 and 1): 2 ties 0 and 0 ties 1, yet 1 beats 2 outright. -/
theorem weak_not_transitive :
    (∀ i, SinglePeaked (twoVoters i) (if i = 0 then 0 else 1)) ∧
      WR (fun _ : Fin 2 => (1 : ℝ)) twoVoters 2 0 ∧ WR (fun _ : Fin 2 => (1 : ℝ)) twoVoters 0 1 ∧
        ¬ WR (fun _ : Fin 2 => (1 : ℝ)) twoVoters 2 1 := by
  have e20 : wfor (fun _ : Fin 2 => (1 : ℝ)) twoVoters 2 0 = standing (fun _ : Fin 2 => (1 : ℝ)) {1} :=
    wfor_eq_standing (w := fun _ : Fin 2 => (1 : ℝ)) (P := twoVoters) fun i => by fin_cases i <;> simp [twoVoters, ofRank_rel, rk0, rk1]
  have e02 : wfor (fun _ : Fin 2 => (1 : ℝ)) twoVoters 0 2 = standing (fun _ : Fin 2 => (1 : ℝ)) {0} :=
    wfor_eq_standing (w := fun _ : Fin 2 => (1 : ℝ)) (P := twoVoters) fun i => by fin_cases i <;> simp [twoVoters, ofRank_rel, rk0, rk1]
  have e01 : wfor (fun _ : Fin 2 => (1 : ℝ)) twoVoters 0 1 = standing (fun _ : Fin 2 => (1 : ℝ)) {0} :=
    wfor_eq_standing (w := fun _ : Fin 2 => (1 : ℝ)) (P := twoVoters) fun i => by fin_cases i <;> simp [twoVoters, ofRank_rel, rk0, rk1]
  have e10 : wfor (fun _ : Fin 2 => (1 : ℝ)) twoVoters 1 0 = standing (fun _ : Fin 2 => (1 : ℝ)) {1} :=
    wfor_eq_standing (w := fun _ : Fin 2 => (1 : ℝ)) (P := twoVoters) fun i => by fin_cases i <;> simp [twoVoters, ofRank_rel, rk0, rk1]
  have e12 : wfor (fun _ : Fin 2 => (1 : ℝ)) twoVoters 1 2 = standing (fun _ : Fin 2 => (1 : ℝ)) univ :=
    wfor_eq_standing (w := fun _ : Fin 2 => (1 : ℝ)) (P := twoVoters) fun i => by fin_cases i <;> simp [twoVoters, ofRank_rel, rk0, rk1]
  have e21 : wfor (fun _ : Fin 2 => (1 : ℝ)) twoVoters 2 1 = standing (fun _ : Fin 2 => (1 : ℝ)) ∅ :=
    wfor_eq_standing (w := fun _ : Fin 2 => (1 : ℝ)) (P := twoVoters) fun i => by fin_cases i <;> simp [twoVoters, ofRank_rel, rk0, rk1]
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · fin_cases i
    · simpa [twoVoters] using rk_sp.1
    · simpa [twoVoters] using rk_sp.2
  · unfold WR; rw [e20, e02]; simp [standing]
  · unfold WR; rw [e01, e10]; simp [standing]
  · unfold WR; rw [e12, e21]; simp [standing]

/-- Three voters: the individual of `lin3` with rank `0 1 2`, the two copies with rank `1 2 0`. -/
def lin3Voters : Profile (Fin 3) (Fin 3) := fun i => if i = 0 then ofRank rk0 rk0_inj else ofRank rk1 rk1_inj

/-- **Genericity is needed for a strict weighted Condorcet winner, under the adopted weights.** An individual (peak 0) and
an AI lineage of two copies (peak 1), weighted 1, 1/2, 1/2: preferences are single-peaked, yet no option beats every
other, since the individual and the lineage carry exactly half the standing each. -/
theorem lin3_no_strict_winner :
    (∀ i, SinglePeaked (lin3Voters i) (if i = 0 then 0 else 1)) ∧
      ¬ ∃ m, ∀ x, x ≠ m → WMaj (tweight lin3 fun _ => (1 : ℝ)) lin3Voters m x := by
  have hsp : ∀ i, SinglePeaked (lin3Voters i) (if i = 0 then 0 else 1) := fun i => by
    by_cases h : i = 0
    · simpa [lin3Voters, h] using rk_sp.1
    · simpa [lin3Voters, h] using rk_sp.2
  refine ⟨hsp, no_strict_winner_of_half (S := {0}) (tweight_nonneg fun _ => zero_le_one) ?_ (a := 0) (b := 1)
    (by decide) (fun i hi => ?_) (fun i hi => ?_)⟩
  · rw [total_lin3, standing, sum_singleton, tweight_lin3]; norm_num
  · rw [mem_singleton.1 hi]; simpa using (hsp 0).first
  · have h : i ≠ 0 := fun e => hi (mem_singleton.2 e)
    simpa [h] using (hsp i).first

/-! ## 4. Weighted quotas: the optimal fraction of the standing cast -/

section Quota

variable {ι : Type u} {σ : Type*} (w : ι → ℝ) (E : Finset ι) (S : Finset σ) (pr : σ → ℝ) (fav : σ → ι → Prop)

/-! The standing cast (`Contract.turnout w E`), the standing in favour (`Contract.sfor w E fav s`) and **the expected
cost of a decision rule** `pass` (`Contract.wcost w E S pr fav a b e pass`, the utilitarian chooser's cost, with
weights: in the state `s`, of chance `pr s`, the measure passes iff `pass s`; passing costs `a` to each unit of
standing against it, and `e` net to those without a vote; failing costs `b` to each unit of standing in favour; behind
the veil one is each voter with chance proportional to its standing, so this is the expected cost to a voter who does
not know its side) were defined here and are now in the core, with the same arguments. -/

/-- **The threshold rule**: pass iff `a W + e ≤ (a + b) f`, where `W` is the standing cast and `f` the standing in
favour. With `e = 0` it passes iff the standing in favour is at least `a / (a + b)` of the standing cast
(`threshold_iff_quota`). -/
def thresholdRule (a b e : ℝ) : σ → Prop := fun s => a * turnout w E + e ≤ (a + b) * sfor w E fav s

/-- **The weighted quota rule** with fraction `θ`: pass iff the standing in favour is at least `θ` of the standing
cast. -/
def quotaRule (θ : ℝ) : σ → Prop := fun s => θ * turnout w E ≤ sfor w E fav s

variable {w E S pr fav}

/-- In each state the threshold decision costs no more than the other decision. -/
theorem step_le {a b e W f : ℝ} (p : Prop) [Decidable p] [Decidable (a * W + e ≤ (a + b) * f)] :
    (if a * W + e ≤ (a + b) * f then a * (W - f) + e else b * f) ≤ (if p then a * (W - f) + e else b * f) := by
  by_cases h : a * W + e ≤ (a + b) * f <;> by_cases hp : p <;> simp only [h, hp, ite_true, ite_false] <;> linarith

/-- **The threshold rule is optimal among all decision rules**, whatever the weights and whatever the prior over the
states: no rule has a lower expected cost. -/
theorem wcost_threshold_le (hpr : ∀ s ∈ S, 0 ≤ pr s) (a b e : ℝ) (pass : σ → Prop) :
    wcost w E S pr fav a b e (thresholdRule w E fav a b e) ≤ wcost w E S pr fav a b e pass := by
  classical
  unfold wcost thresholdRule
  exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (step_le (pass s)) (hpr s hs)

/-- Two rules deciding alike in every state have the same expected cost. -/
theorem wcost_congr {a b e : ℝ} {p q : σ → Prop} (h : ∀ s, p s ↔ q s) :
    wcost w E S pr fav a b e p = wcost w E S pr fav a b e q := by
  classical
  unfold wcost
  exact sum_congr rfl fun s _ => by simp only [h s]

/-- **With no cost to those without a vote, the threshold is the fraction `a / (a + b)` of the standing cast.** -/
theorem threshold_iff_quota {a b : ℝ} (hab : 0 < a + b) (s : σ) :
    thresholdRule w E fav a b 0 s ↔ quotaRule w E fav (a / (a + b)) s := by
  unfold thresholdRule quotaRule
  rw [add_zero, div_mul_eq_mul_div, div_le_iff₀ hab, mul_comm (sfor w E fav s)]

/-- **(c) The optimal quota fraction is unchanged by weights: `a / (a + b)` of the standing cast.** For any weights
and any prior, the weighted quota with fraction `a / (a + b)` has the least expected cost of all decision rules. With
equal weights it is Supermajority's quota `⌈n a / (a + b)⌉` (`unit_threshold_iff`). -/
theorem optimal_fraction (hpr : ∀ s ∈ S, 0 ≤ pr s) {a b : ℝ} (hab : 0 < a + b) (pass : σ → Prop) :
    wcost w E S pr fav a b 0 (quotaRule w E fav (a / (a + b))) ≤ wcost w E S pr fav a b 0 pass := by
  rw [← wcost_congr fun s => threshold_iff_quota hab s]
  exact wcost_threshold_le hpr a b 0 pass

/-- **A rule that decides some state of positive chance against the threshold, off the exact tie, costs strictly
more.** -/
theorem wcost_lt (hpr : ∀ s ∈ S, 0 ≤ pr s) {a b e : ℝ} {pass : σ → Prop} {s₀ : σ} (hs₀ : s₀ ∈ S)
    (hp₀ : 0 < pr s₀) (hne : a * turnout w E + e ≠ (a + b) * sfor w E fav s₀)
    (hd : ¬ (pass s₀ ↔ thresholdRule w E fav a b e s₀)) :
    wcost w E S pr fav a b e (thresholdRule w E fav a b e) < wcost w E S pr fav a b e pass := by
  classical
  unfold wcost
  refine sum_lt_sum (fun s hs => mul_le_mul_of_nonneg_left (step_le (pass s)) (hpr s hs)) ⟨s₀, hs₀, ?_⟩
  refine mul_lt_mul_of_pos_left ?_ hp₀
  unfold thresholdRule at hd ⊢
  by_cases h : a * turnout w E + e ≤ (a + b) * sfor w E fav s₀
  · have hp : ¬ pass s₀ := fun hp => hd ⟨fun _ => h, fun _ => hp⟩
    have h' := lt_of_le_of_ne h hne
    simp only [h, hp, ite_true, ite_false]
    linarith
  · have hp : pass s₀ := by
      by_contra hp
      exact hd ⟨fun h' => absurd h' hp, fun h' => absurd h' h⟩
    simp only [h, hp, ite_true, ite_false]
    push Not at h
    linarith

/-- **Exactly which rules are optimal.** A decision rule has the least expected cost iff, in every state of positive
chance that is not an exact tie (`a W + e = (a + b) f`), it decides as the threshold rule. -/
theorem optimal_iff (hpr : ∀ s ∈ S, 0 ≤ pr s) {a b e : ℝ} (pass : σ → Prop) :
    (∀ q, wcost w E S pr fav a b e pass ≤ wcost w E S pr fav a b e q) ↔
      ∀ s ∈ S, 0 < pr s → a * turnout w E + e ≠ (a + b) * sfor w E fav s →
        (pass s ↔ thresholdRule w E fav a b e s) := by
  classical
  constructor
  · intro hopt s hs hp hne
    by_contra hd
    exact absurd (hopt (thresholdRule w E fav a b e)) (not_le.2 (wcost_lt hpr hs hp hne hd))
  · intro h q
    refine le_trans (le_of_eq ?_) (wcost_threshold_le hpr a b e q)
    unfold wcost
    refine sum_congr rfl fun s hs => ?_
    rcases (hpr s hs).lt_or_eq with hp | hp
    · by_cases hne : a * turnout w E + e = (a + b) * sfor w E fav s
      · have : a * (turnout w E - sfor w E fav s) + e = b * sfor w E fav s := by linarith
        split_ifs <;> simp only [this]
      · simp only [h s hs hp hne]
    · rw [← hp]; simp

/-- **The optimal fraction does not depend on the prior**: two priors giving every state positive chance have the same
optimal rules. -/
theorem optimal_indep_prior {pr' : σ → ℝ} (hpr : ∀ s ∈ S, 0 < pr s) (hpr' : ∀ s ∈ S, 0 < pr' s) {a b e : ℝ}
    (pass : σ → Prop) :
    (∀ q, wcost w E S pr fav a b e pass ≤ wcost w E S pr fav a b e q) ↔
      (∀ q, wcost w E S pr' fav a b e pass ≤ wcost w E S pr' fav a b e q) := by
  rw [optimal_iff (fun s hs => (hpr s hs).le), optimal_iff (fun s hs => (hpr' s hs).le)]
  exact ⟨fun h s hs _ => h s hs (hpr s hs), fun h s hs _ => h s hs (hpr' s hs)⟩

/-- Supermajority's closed-form quota (restated from `Lex.Supermajority.quotaStar`): `⌈(a n + e) / (a + b)⌉`, at most
`n + 1`. -/
noncomputable def quotaStar (n : ℕ) (a b e : ℝ) : ℕ := min ⌈(a * n + e) / (a + b)⌉₊ (n + 1)

open Classical in
/-- **With equal weights the threshold rule is Supermajority's quota.** With every voter of `E` weighing 1, the
threshold rule passes exactly when at least `⌈(a n + e) / (a + b)⌉` of the `n` voters are in favour. -/
theorem unit_threshold_iff {a b e : ℝ} (hab : 0 < a + b) (s : σ) :
    thresholdRule (fun _ => (1 : ℝ)) E fav a b e s ↔ quotaStar E.card a b e ≤ (E.filter (fav s)).card := by
  have hc : (E.filter (fav s)).card ≤ E.card := card_filter_le _ _
  have hs : sfor (fun _ => (1 : ℝ)) E fav s = (E.filter (fav s)).card := by simp [sfor]
  have ht : turnout (fun _ => (1 : ℝ)) E = E.card := by simp [turnout]
  unfold thresholdRule quotaStar
  rw [hs, ht, min_le_iff, Nat.ceil_le, div_le_iff₀ hab, mul_comm _ (a + b)]
  constructor
  · exact Or.inl
  · rintro (h | h)
    · exact h
    · omega

/-! ### Every chooser, with weights

What a loss of `x` costs the chooser `φ` is `Contract.felt φ x = φ 0 - φ (-x)` (Supermajority's `felt`, now in the
core with `Contract.felt_id`, and `Contract.felt_ratio`, which replaces this module's `felt_chord`). -/

open Classical in
/-- What a voter's welfare is under a rule: a loss of `a` if the measure passes against its vote, of `b` if it fails
against its vote, nothing otherwise. -/
noncomputable def outcome (fav : σ → ι → Prop) (a b : ℝ) (pass : σ → Prop) (s : σ) (i : ι) : ℝ :=
  if pass s then (if fav s i then 0 else -a) else (if fav s i then -b else 0)

variable (w E S pr fav) in
/-- **The chooser's value of a rule, weighted by standing**: behind the veil one is each voter with chance
proportional to its standing, and the chooser `φ` values the welfare it gets. -/
noncomputable def wvalue (φ : ℝ → ℝ) (a b : ℝ) (pass : σ → Prop) : ℝ :=
  ∑ s ∈ S, pr s * ∑ i ∈ E, w i * φ (outcome fav a b pass s i)

/-- **Every chooser acts as a utilitarian with its felt losses.** The chooser's value of a rule is a constant less the
weighted expected cost with losses `felt φ a` and `felt φ b`. -/
theorem wvalue_eq (φ : ℝ → ℝ) (a b : ℝ) (pass : σ → Prop) :
    wvalue w E S pr fav φ a b pass =
      (∑ s ∈ S, pr s) * turnout w E * φ 0 - wcost w E S pr fav (felt φ a) (felt φ b) 0 pass := by
  classical
  unfold wvalue wcost
  rw [sum_mul, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  have hsplit := sum_filter_add_sum_filter_not E (fav s) fun i => w i * φ (outcome fav a b pass s i)
  have hW := sum_filter_add_sum_filter_not E (fav s) w
  have hf : sfor w E fav s = ∑ i ∈ E.filter (fav s), w i := rfl
  have ht : turnout w E = ∑ i ∈ E, w i := rfl
  by_cases hp : pass s
  · have e1 : ∑ i ∈ E.filter (fav s), w i * φ (outcome fav a b pass s i) =
        (∑ i ∈ E.filter (fav s), w i) * φ 0 := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by simp [outcome, hp, (mem_filter.1 hi).2]
    have e2 : ∑ i ∈ E.filter (fun i => ¬ fav s i), w i * φ (outcome fav a b pass s i) =
        (∑ i ∈ E.filter (fun i => ¬ fav s i), w i) * φ (-a) := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by simp [outcome, hp, (mem_filter.1 hi).2]
    rw [← hsplit, e1, e2, ite_eq_left hp, hf, ht, ← hW, felt]
    ring
  · have e1 : ∑ i ∈ E.filter (fav s), w i * φ (outcome fav a b pass s i) =
        (∑ i ∈ E.filter (fav s), w i) * φ (-b) := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by simp [outcome, hp, (mem_filter.1 hi).2]
    have e2 : ∑ i ∈ E.filter (fun i => ¬ fav s i), w i * φ (outcome fav a b pass s i) =
        (∑ i ∈ E.filter (fun i => ¬ fav s i), w i) * φ 0 := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by simp [outcome, hp, (mem_filter.1 hi).2]
    rw [← hsplit, e1, e2, ite_eq_right hp, hf, ht, ← hW, felt]
    ring

/-- **Every chooser's best rule is the threshold with its felt losses**: the fraction
`felt φ a / (felt φ a + felt φ b)` of the standing cast, the same fraction as with equal weights (Supermajority). -/
theorem chooser_best (hpr : ∀ s ∈ S, 0 ≤ pr s) (φ : ℝ → ℝ) (a b : ℝ) (pass : σ → Prop) :
    wvalue w E S pr fav φ a b pass ≤
      wvalue w E S pr fav φ a b (thresholdRule w E fav (felt φ a) (felt φ b) 0) := by
  rw [wvalue_eq, wvalue_eq]
  linarith [wcost_threshold_le (w := w) (E := E) (fav := fav) hpr (felt φ a) (felt φ b) 0 pass]

/-- **Every chooser weakly prefers the fraction `a / (a + b)` to every lower fraction** (when wrongful passage is the
larger loss, `0 ≤ b ≤ a`, `0 < a`, nonnegative weights). So, with weights as without, every quota below
`a / (a + b)` of the standing cast is rejected by the veil wherever the utilitarian strictly prefers the threshold; the
band runs from `a / (a + b)` up. -/
theorem chooser_prefers_threshold {φ : ℝ → ℝ} (hφ : Chooser φ) (hpr : ∀ s ∈ S, 0 ≤ pr s)
    (hw : ∀ i ∈ E, 0 ≤ w i) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) {θ : ℝ} (hθ : θ ≤ a / (a + b)) :
    wvalue w E S pr fav φ a b (quotaRule w E fav θ) ≤ wvalue w E S pr fav φ a b (quotaRule w E fav (a / (a + b))) := by
  classical
  rw [wvalue_eq, wvalue_eq]
  have hab : 0 < a + b := by linarith
  have hW : 0 ≤ turnout w E := sum_nonneg hw
  have hfa : 0 ≤ felt φ a := sub_nonneg.2 (hφ.1 (by linarith))
  have hfb : 0 ≤ felt φ b := sub_nonneg.2 (hφ.1 (by linarith))
  have hch := felt_ratio hφ hb hba
  suffices h : wcost w E S pr fav (felt φ a) (felt φ b) 0 (quotaRule w E fav (a / (a + b))) ≤
      wcost w E S pr fav (felt φ a) (felt φ b) 0 (quotaRule w E fav θ) by linarith
  unfold wcost
  refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (hpr s hs)
  have hf0 : 0 ≤ sfor w E fav s := sum_nonneg fun i hi => hw i (mem_filter.1 hi).1
  have hfW : sfor w E fav s ≤ turnout w E :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hw i hi
  unfold quotaRule
  by_cases h1 : a / (a + b) * turnout w E ≤ sfor w E fav s
  · have h2 : θ * turnout w E ≤ sfor w E fav s := le_trans (mul_le_mul_of_nonneg_right hθ hW) h1
    simp only [h1, h2, ite_true, le_refl]
  · by_cases h2 : θ * turnout w E ≤ sfor w E fav s
    · simp only [h1, h2, ite_true, ite_false, add_zero]
      push Not at h1
      rw [div_mul_eq_mul_div, lt_div_iff₀ hab] at h1
      -- (a + b) f < a W, so b f < a (W - f); with a·felt b ≤ b·felt a: f·felt b ≤ (W - f)·felt a
      have k1 : b * sfor w E fav s ≤ a * (turnout w E - sfor w E fav s) := by nlinarith
      have k2 : a * (sfor w E fav s * felt φ b) ≤ a * ((turnout w E - sfor w E fav s) * felt φ a) := by
        nlinarith [mul_le_mul_of_nonneg_left hch hf0, mul_le_mul_of_nonneg_right k1 hfa]
      have k3 := le_of_mul_le_mul_left k2 ha
      linarith
    · simp only [h1, h2, ite_false, le_refl]

end Quota

/-! ## 5. Copies cannot manipulate -/

section Copies

variable {Λ : Type*} [DecidableEq Λ] (σ : Λ → ℝ)

/-- **The tally by lineages.** If every copy votes as its lineage does (`q` is a property of the lineage's ballot),
the standing of the voters with the property is the sum of the standings of the lineages with it: the copy counts do
not enter. -/
theorem tally_by_lineage {ι : Type u} [Fintype ι] (ℓ : ι → Λ) (q : Λ → Prop) [DecidablePred q] :
    standing (tweight ℓ σ) (univ.filter fun v => q (ℓ v)) = ∑ L ∈ (univ.image ℓ).filter q, σ L := by
  unfold standing
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun v => q (ℓ v)) (t := (univ.image ℓ).filter q) (g := ℓ)
    (fun v hv => mem_filter.2 ⟨mem_image_of_mem ℓ (mem_univ v), (mem_filter.1 hv).2⟩)]
  refine sum_congr rfl fun L hL => ?_
  obtain ⟨hLi, hq⟩ := mem_filter.1 hL
  have e : ((univ.filter fun v => q (ℓ v)).filter fun v => ℓ v = L) = univ.filter fun v => ℓ v = L := by
    ext v
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hq, h⟩⟩
  rw [e]
  exact standing_lineage ℓ σ hLi

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {ℓ₁ : ι₁ → Λ} {ℓ₂ : ι₂ → Λ}

/-- **Copying leaves every tally unchanged.** Two electorates with the same lineages (`ℓ₁` and `ℓ₂` reach the same
lineages), whatever the number of copies of each, the copies of a lineage voting as it does: the standing with any
property of the lineage's ballot is the same. -/
theorem copies_tally (h : univ.image ℓ₁ = univ.image ℓ₂) (q : Λ → Prop) [DecidablePred q] :
    standing (tweight ℓ₁ σ) (univ.filter fun v => q (ℓ₁ v)) =
      standing (tweight ℓ₂ σ) (univ.filter fun v => q (ℓ₂ v)) := by
  rw [tally_by_lineage, tally_by_lineage, h]

/-- Copying leaves the standing of the electorate unchanged. -/
theorem copies_total (h : univ.image ℓ₁ = univ.image ℓ₂) : total (tweight ℓ₁ σ) = total (tweight ℓ₂ σ) := by
  rw [total_tweight, total_tweight, h]

/-- **(d) Copying never changes weighted pairwise majority.** With the lineages' ballots `P'` and the adopted weights, `a`
beats `b` in one electorate iff it does in any other with the same lineages, however many copies each lineage has. -/
theorem copies_wmaj {α : Type v} (h : univ.image ℓ₁ = univ.image ℓ₂) (P' : Λ → Pref α) (a b : α) :
    WMaj (tweight ℓ₁ σ) (fun v => P' (ℓ₁ v)) a b ↔ WMaj (tweight ℓ₂ σ) (fun v => P' (ℓ₂ v)) a b := by
  classical
  have e : ∀ x y : α, wfor (tweight ℓ₁ σ) (fun v => P' (ℓ₁ v)) x y = wfor (tweight ℓ₂ σ) (fun v => P' (ℓ₂ v)) x y :=
    fun x y => copies_tally σ h fun L => (P' L).rel x y
  unfold WMaj
  rw [e, e]

/-- **(d) Copying never changes the weighted median.** With the lineages' peaks `pk'`, `m` is a weighted median in one
electorate iff it is in any other with the same lineages, however many copies each has. -/
theorem copies_median {α : Type v} [LinearOrder α] (h : univ.image ℓ₁ = univ.image ℓ₂) (pk' : Λ → α) (m : α) :
    IsWMedian (tweight ℓ₁ σ) (fun v => pk' (ℓ₁ v)) m ↔ IsWMedian (tweight ℓ₂ σ) (fun v => pk' (ℓ₂ v)) m := by
  unfold IsWMedian
  rw [copies_total σ h, copies_tally σ h fun L => pk' L ≤ m, copies_tally σ h fun L => m ≤ pk' L]

/-- **(d) Copying never changes a weighted quota's decision.** With the lineages' votes `fav'`, the quota with fraction
`θ` passes in one electorate iff it does in any other with the same lineages, however many copies each has. -/
theorem copies_quota {τ : Type*} (h : univ.image ℓ₁ = univ.image ℓ₂) (fav' : τ → Λ → Prop) (θ : ℝ) (s : τ) :
    quotaRule (tweight ℓ₁ σ) univ (fun s v => fav' s (ℓ₁ v)) θ s ↔
      quotaRule (tweight ℓ₂ σ) univ (fun s v => fav' s (ℓ₂ v)) θ s := by
  classical
  unfold quotaRule turnout sfor
  have e := copies_tally σ h (fav' s)
  have t := copies_total σ h
  unfold standing at e
  unfold total at t
  rw [t, e]

/-- The lineages' ballots for the contrast below: lineage 0 (an individual) puts `a` first, lineage 1 (an AI) `b`. -/
noncomputable def ballotAB {α : Type v} [DecidableEq α] (a b : α) : Fin 2 → Pref α :=
  fun L => if L = 0 then (base α).toFirst a else (base α).toFirst b

/-- **Contrast: under one copy, one vote, copying changes the outcome; under the adopted weights it does not.** An individual
is for `a` and an AI is for `b`. With one copy each, headcount majority ties. When the AI makes a second copy
(the electorate `lin3`), headcount majority gives `b` the win, while under the adopted weights the vote still ties
(as `copies_wmaj` guarantees in general). -/
theorem headcount_copying_changes {α : Type v} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ¬ WMaj (fun _ : Fin 2 => (1 : ℝ)) (fun v => ballotAB a b v) b a ∧
      WMaj (fun _ : Fin 3 => (1 : ℝ)) (fun v => ballotAB a b (lin3 v)) b a ∧
        ¬ WMaj (tweight lin3 fun _ => (1 : ℝ)) (fun v => ballotAB a b (lin3 v)) b a := by
  have hA : ¬ ((base α).toFirst a).rel b a := Pref.asymm _ (toFirst_first _ a b (Ne.symm hab))
  have hB : ((base α).toFirst b).rel b a := toFirst_first _ b a hab
  have hA' : ((base α).toFirst a).rel a b := toFirst_first _ a b (Ne.symm hab)
  have hB' : ¬ ((base α).toFirst b).rel a b := Pref.asymm _ hB
  have e1 : wfor (fun _ : Fin 2 => (1 : ℝ)) (fun v => ballotAB a b v) b a = standing (fun _ : Fin 2 => (1 : ℝ)) {1} :=
    wfor_eq_standing fun v => by fin_cases v <;> simp [ballotAB, hA, hB]
  have e2 : wfor (fun _ : Fin 2 => (1 : ℝ)) (fun v => ballotAB a b v) a b = standing (fun _ : Fin 2 => (1 : ℝ)) {0} :=
    wfor_eq_standing fun v => by fin_cases v <;> simp [ballotAB, hA', hB']
  have e3 : wfor (fun _ : Fin 3 => (1 : ℝ)) (fun v => ballotAB a b (lin3 v)) b a =
      standing (fun _ : Fin 3 => (1 : ℝ)) {1, 2} :=
    wfor_eq_standing fun v => by fin_cases v <;> simp [ballotAB, lin3, hA, hB]
  have e4 : wfor (fun _ : Fin 3 => (1 : ℝ)) (fun v => ballotAB a b (lin3 v)) a b =
      standing (fun _ : Fin 3 => (1 : ℝ)) {0} :=
    wfor_eq_standing fun v => by fin_cases v <;> simp [ballotAB, lin3, hA', hB']
  have e5 : wfor (tweight lin3 fun _ => (1 : ℝ)) (fun v => ballotAB a b (lin3 v)) b a =
      standing (tweight lin3 fun _ => (1 : ℝ)) {1, 2} :=
    wfor_eq_standing fun v => by fin_cases v <;> simp [ballotAB, lin3, hA, hB]
  have e6 : wfor (tweight lin3 fun _ => (1 : ℝ)) (fun v => ballotAB a b (lin3 v)) a b =
      standing (tweight lin3 fun _ => (1 : ℝ)) {0} :=
    wfor_eq_standing fun v => by fin_cases v <;> simp [ballotAB, lin3, hA', hB']
  refine ⟨?_, ?_, ?_⟩ <;> unfold WMaj
  · rw [e1, e2]; simp [standing]
  · rw [e3, e4]; simp [standing, sum_pair (show (1 : Fin 3) ≠ 2 by decide)]
  · rw [e5, e6, tweight_lin3]; simp [standing, sum_pair (show (1 : Fin 3) ≠ 2 by decide)]; norm_num

end Copies

/-! ## 6. In the axiom system: the veil's chances are the adopted weights -/

section Veil

variable {W : World} {C : Contract W}

/-- **(d) in the axiom system: copying cannot change a tally weighted by the veil's chances.** For an electorate `E`
of beings containing every copy of each of its lineages, each copy voting as its lineage (`q` a property of the
lineage's ballot), the chance-weighted standing of the voters with the property is the sum of their lineages'
standings (`Contract.standing_split`): it does not depend on how many copies any lineage has. The veil's chances are
the adopted weights: a copy's chance times its lineage's number of copies is the lineage's standing
(`Contract.copies_mul_chance`). -/
theorem chance_tally (C : Contract W) [DecidableEq W.Lineage] (E : Finset W.Being)
    (hE : ∀ b ∈ E, ∀ b', W.lineage b' = W.lineage b → b' ∈ E) (q : W.Lineage → Prop) [DecidablePred q] :
    ∑ b ∈ E.filter (fun b => q (W.lineage b)), C.chance b = ∑ L ∈ (E.image W.lineage).filter q, C.standing L := by
  rw [← sum_fiberwise_of_maps_to (s := E.filter fun b => q (W.lineage b)) (t := (E.image W.lineage).filter q)
    (g := W.lineage) (fun b hb => mem_filter.2 ⟨mem_image_of_mem _ (mem_filter.1 hb).1, (mem_filter.1 hb).2⟩)]
  refine sum_congr rfl fun L hL => ?_
  obtain ⟨hLi, hq⟩ := mem_filter.1 hL
  obtain ⟨b₀, hb₀, rfl⟩ := mem_image.1 hLi
  rw [← C.standing_split]
  congr 1
  ext b
  simp only [mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨⟨hE b₀ hb₀ b h, by rw [h]; exact hq⟩, h⟩⟩

/-- A chooser shifted by a constant welfare is a chooser. -/
theorem chooser_shift {φ : ℝ → ℝ} (hφ : Chooser φ) (c : ℝ) : Chooser fun x => φ (c + x) := by
  refine ⟨fun x y h => hφ.1 (by linarith), convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := hφ.2.2 (Set.mem_univ (c + x)) (Set.mem_univ (c + y)) ha hb hab
  have e : a • (c + x) + b • (c + y) = c + (a • x + b • y) := by
    simp only [smul_eq_mul]
    calc a * (c + x) + b * (c + y) = (a + b) * c + (a * x + b * y) := by ring
      _ = c + (a * x + b * y) := by rw [hab, one_mul]
  rw [e] at h
  exact h

/-- **Premise WQ: a weighted quota vote in the axiom system.** The voters `voters` vote on a measure; the quota law
`law θ` passes it in the state `s` iff the standing in favour, weighted by the veil's chances (the adopted weights), is at
least `θ` of the standing cast. A voter's welfare is `base`, less `a` when the measure passes against its vote and
`b` when it fails against its vote; no other being is affected by the choice of quota. -/
structure WQuotaVote (C : Contract W) where
  voters : Finset W.Being
  favours : C.State → W.Being → Prop
  a : ℝ
  b : ℝ
  base : ℝ
  law : ℝ → C.Law
  welfare_voter : ∀ θ s v, v ∈ voters →
    C.welfare (law θ) s v = base + outcome favours a b (quotaRule C.chance voters favours θ) s v
  welfare_other : ∀ θ θ' s v, v ∉ voters → C.welfare (law θ) s v = C.welfare (law θ') s v

namespace WQuotaVote

variable (Q : WQuotaVote C)

/-- Over long enough horizons the veil covers every voter. -/
theorem eventually_covers : ∀ᶠ T in Filter.atTop, Q.voters ⊆ W.upto T :=
  Filter.eventually_atTop.2 ⟨Q.voters.sup W.gen, fun _ hT _ hv => W.mem_upto.2 ((le_sup hv).trans hT)⟩

open Classical in
/-- **The bridge**: the veil values a quota law as the unaffected rest plus the voters' standing-weighted value
(`wvalue`) for the chooser shifted by `base`. -/
theorem value_split {T : ℕ} (hT : Q.voters ⊆ W.upto T) (φ : ℝ → ℝ) (θ : ℝ) :
    C.value T φ (Q.law θ) =
      ∑ s ∈ C.states, ∑ b ∈ W.upto T \ Q.voters, C.prob s * C.chance b * φ (C.welfare (Q.law 0) s b) +
        wvalue C.chance Q.voters C.states C.prob Q.favours (fun x => φ (Q.base + x)) Q.a Q.b
          (quotaRule C.chance Q.voters Q.favours θ) := by
  classical
  unfold Contract.value wvalue
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_sdiff hT, mul_sum]
  congr 1
  · exact sum_congr rfl fun b hb => by rw [Q.welfare_other θ 0 s b (mem_sdiff.1 hb).2]
  · exact sum_congr rfl fun b hb => by rw [Q.welfare_voter θ s b hb]; simp only [mul_assoc]

/-- **(c) in the axiom system, every chooser.** When wrongful passage is the larger loss (`0 ≤ b ≤ a`, `0 < a`),
every chooser weakly prefers the quota law with fraction `a / (a + b)` of the standing cast to every quota law with a
lower fraction. -/
theorem prefers_threshold (ha : 0 < Q.a) (hb : 0 ≤ Q.b) (hba : Q.b ≤ Q.a) {θ : ℝ} (hθ : θ ≤ Q.a / (Q.a + Q.b)) :
    C.Prefers (Q.law (Q.a / (Q.a + Q.b))) (Q.law θ) := by
  intro φ hφ
  refine Q.eventually_covers.mono fun T hT => ?_
  rw [Q.value_split hT, Q.value_split hT]
  have := chooser_prefers_threshold (w := C.chance) (E := Q.voters) (S := C.states) (pr := C.prob)
    (fav := Q.favours) (chooser_shift hφ Q.base) (fun s _ => (C.prob_pos s).le) (fun i _ => (C.chance_pos i).le)
    ha hb hba hθ
  linarith

/-- **(c) in the axiom system: lower quotas are rejected.** If moreover the lower quota passes the measure in some
state with less than `a / (a + b)` of the standing cast in favour, the quota law with fraction `a / (a + b)` is
superior to it (every chooser weakly, the utilitarian strictly). -/
theorem superior_threshold (ha : 0 < Q.a) (hb : 0 ≤ Q.b) (hba : Q.b ≤ Q.a) {θ : ℝ} (hθ : θ ≤ Q.a / (Q.a + Q.b))
    {s₀ : C.State} (hpass : quotaRule C.chance Q.voters Q.favours θ s₀)
    (hlow : (Q.a + Q.b) * sfor C.chance Q.voters Q.favours s₀ < Q.a * turnout C.chance Q.voters) :
    C.Superior (Q.law (Q.a / (Q.a + Q.b))) (Q.law θ) := by
  have hab : 0 < Q.a + Q.b := by linarith
  refine ⟨Q.prefers_threshold ha hb hba hθ, id, chooser_id, Q.eventually_covers.mono fun T hT => ?_⟩
  rw [Q.value_split hT, Q.value_split hT, wvalue_eq, wvalue_eq]
  have hfa : felt (fun x => id (Q.base + x)) Q.a = Q.a := by simp [felt]
  have hfb : felt (fun x => id (Q.base + x)) Q.b = Q.b := by simp [felt]
  rw [hfa, hfb]
  have hlt := wcost_lt (w := C.chance) (E := Q.voters) (S := C.states) (pr := C.prob) (fav := Q.favours)
    (a := Q.a) (b := Q.b) (e := 0) (pass := quotaRule C.chance Q.voters Q.favours θ)
    (fun s _ => (C.prob_pos s).le) (C.mem_states s₀) (C.prob_pos s₀) (ne_of_gt (by linarith))
    (fun h => by have := h.1 hpass; unfold thresholdRule at this; linarith)
  rw [wcost_congr fun s => threshold_iff_quota hab s] at hlt
  linarith

/-- **(c) in the axiom system: what a justified quota law does.** If the quota law with fraction `a / (a + b)` is
feasible, a justified quota law passes a measure only when at least `a / (a + b)` of the standing cast is in favour,
for any weights the veil gives (`0 ≤ b ≤ a`, `0 < a`). With equal standing this is Supermajority's
`QuotaVote.justified_ge`; with the adopted weights the fraction is unchanged. -/
theorem justified_passes_above (ha : 0 < Q.a) (hb : 0 ≤ Q.b) (hba : Q.b ≤ Q.a) {θ : ℝ}
    (hJ : C.Justified (Q.law θ)) (hf : Q.law (Q.a / (Q.a + Q.b)) ∈ C.feasible) {s : C.State}
    (hpass : quotaRule C.chance Q.voters Q.favours θ s) :
    Q.a * turnout C.chance Q.voters ≤ (Q.a + Q.b) * sfor C.chance Q.voters Q.favours s := by
  have hab : 0 < Q.a + Q.b := by linarith
  by_contra hlow
  push Not at hlow
  rcases le_or_gt θ (Q.a / (Q.a + Q.b)) with hθ | hθ
  · exact hJ.2 _ hf (Q.superior_threshold ha hb hba hθ hpass hlow)
  · have hW : 0 ≤ turnout C.chance Q.voters := sum_nonneg fun i _ => (C.chance_pos i).le
    have h1 : Q.a / (Q.a + Q.b) * turnout C.chance Q.voters ≤ sfor C.chance Q.voters Q.favours s :=
      le_trans (mul_le_mul_of_nonneg_right hθ.le hW) hpass
    have := (threshold_iff_quota hab s).2 h1
    unfold thresholdRule at this
    linarith

end WQuotaVote

end Veil

/-! ## 7. A model: premise WQ is consistent with the axioms -/

namespace Models

/-- Two individuals of the present generation, on Earth. -/
abbrev wqWorld : World where
  Being := Fin 2
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 2
  lineage b := b
  lives := fun _ => by simp [Kind.Lives]
  entity_backed := fun _ => ⟨0, trivial⟩
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun _ h => by simp at h
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun _ _ _ => rfl
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

/-- In the state `s`, the voter `s` favours the measure (and is the bad actor). -/
def favM (s : Fin 2) (v : Fin 2) : Prop := v = s

/-- What each individual gets under the quota law with fraction `θ`: the measure costs `1` to a voter it passes
against and `1/2` to a voter it fails against. -/
noncomputable def outM (θ : ℝ) (s : Fin 2) (v : Fin 2) : ℝ :=
  outcome favM 1 (1 / 2) (quotaRule (fun _ : Fin 2 => (1 : ℝ)) univ favM θ) s v

/-- In the model no one gains from the vote: every outcome is a loss or nothing. -/
theorem outM_le (θ : ℝ) (s v : Fin 2) : outM θ s v ≤ 0 := by
  unfold outM outcome; split_ifs <;> norm_num

/-- In the model no one loses more than 1 from the vote. -/
theorem outM_ge (θ : ℝ) (s v : Fin 2) : -1 ≤ outM θ s v := by
  unfold outM outcome; split_ifs <;> norm_num

/-- The model's contract: the laws are the quota fractions, all feasible; two equally likely states. -/
noncomputable abbrev wqContract : Contract wqWorld where
  Law := ℝ
  feasible := Set.univ
  State := Fin 2
  states := univ
  mem_states := mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := b = s
  bad_actor := fun _ _ _ => trivial
  some_bad := fun s => ⟨s, rfl⟩
  some_good := fun s => by
    fin_cases s
    · exact ⟨(1 : Fin 2), trivial, by decide⟩
    · exact ⟨(0 : Fin 2), trivial, by decide⟩
  bad_possible := fun b _ => by
    fin_cases b
    · exact ⟨⟨0, rfl⟩, ⟨1, by decide⟩⟩
    · exact ⟨⟨1, rfl⟩, ⟨0, by decide⟩⟩
  bad_chance_eq := fun b b' _ _ => by
    rw [sum_filter, sum_filter]
    fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_two]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split := fun L => by
    have : (Set.toFinite {b : Fin 2 | b = L}).toFinset = {L} := by ext; simp
    simp
  copies_equal := fun _ _ _ => rfl
  persons_equal := fun _ _ _ _ => rfl
  animal_lower := fun _ _ h _ => by simp at h
  welfare θ s v := (1 + outM θ s v) - 1 - 0
  suffering _ _ _ := 0
  share θ s v := 1 + outM θ s v
  good _ sh _ := sh - 1
  env _ _ _ _ := 0
  use _ _ _ _ := 2
  regen _ x := x + 2
  suffering_nonneg := fun _ _ _ => le_rfl
  suffering_sentient := fun _ _ _ _ => rfl
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun _ _ _ => rfl
  good_mono_share := fun _ _ _ _ h => by simpa using h
  good_mono_env := fun _ _ _ _ _ => le_rfl
  use_nonneg := fun _ _ _ _ => by norm_num
  env_nonneg := fun _ _ _ _ => le_rfl
  env_step := fun _ _ _ _ => by norm_num
  regen_mono := fun _ _ _ h => by simpa using h
  share_nonneg := fun θ s v => by linarith [outM_ge θ s v]
  budget := fun θ s _ _ g _ => by
    calc ∑ v ∈ g, (1 + outM θ s v) ≤ ∑ _v ∈ g, (1 : ℝ) := sum_le_sum fun v _ => by linarith [outM_le θ s v]
      _ = g.card := by simp
      _ ≤ 2 := by exact_mod_cast (card_le_univ g).trans (by simp)
  Action := Unit
  act _ _ _ := ()
  payoffIf θ s v _ := (1 + outM θ s v) - 1 - 0
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun _ _ _ => (add_zero _).symm
  selfish _ _ := True
  self_interest := fun _ _ _ _ _ _ => le_rfl
  mostly_selfish := fun _ _ => by simp
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Empty
  inForce _ m := m.elim
  without _ m := m.elim
  without_feasible := fun _ m => m.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := ∅
  power _ _ _ _ := 0
  power_nonneg := fun _ _ _ _ => le_rfl
  power_total := fun _ _ _ _ => by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := ∅
  able _ _ := True
  assigned _ _ := ()
  smaller_scope := fun _ _ h => h.elim
  smaller_irrefl := fun _ h => h
  able_scope := fun _ _ _ => Set.empty_subset _

/-- **Premise WQ holds in the model**: both individuals vote, `a = 1`, `b = 1/2`, the quota law with fraction `θ` is
the law `θ`. -/
noncomputable def wqVote : WQuotaVote wqContract where
  voters := univ
  favours := favM
  a := 1
  b := 1 / 2
  base := 0
  law θ := θ
  welfare_voter := fun θ s v _ => by simp [outM]
  welfare_other := fun _ _ _ v hv => absurd (mem_univ v) hv

/-- In the model one of the two voters is in favour in each state, half the standing cast. -/
theorem wq_sfor (s : Fin 2) : sfor wqContract.chance wqVote.voters wqVote.favours s = 1 := by
  unfold sfor
  rw [sum_filter]
  fin_cases s <;> simp [wqVote, favM]

/-- In the model the standing cast is 2 (two individuals of chance 1). -/
theorem wq_turnout : turnout wqContract.chance wqVote.voters = 2 := by
  simp [turnout, wqVote]

/-- **The premise is not vacuous: in the model the veil rejects passing by a bare half of the standing.** Wrongful
passage costs twice wrongful rejection, so the threshold is 2/3 of the standing cast; the quota law with fraction
1/2, which passes the measure with half the standing in favour, is not justified. -/
theorem wq_half_rejected : ¬ wqContract.Justified (1 / 2 : ℝ) := by
  intro hJ
  have h := wqVote.justified_passes_above (by norm_num [wqVote]) (by norm_num [wqVote]) (by norm_num [wqVote])
    (θ := 1 / 2) hJ (Set.mem_univ _) (s := 0)
    (by unfold quotaRule; rw [wq_sfor, wq_turnout]; norm_num)
  rw [wq_sfor, wq_turnout] at h
  norm_num [wqVote] at h

end Models

end Lex.WeightedVoting
