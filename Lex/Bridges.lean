/-
Lex.Bridges: general bridges from a chooser's optimum, a parametrised family and the order of decision to the veil's
verdict, and the exact comparison of fixed welfare shifts from unequal starting levels.

"Every chooser" means every increasing concave valuation (`Chooser`). The utilitarian chooser is `id`.

WHAT IS DERIVED
1. **A chooser's optimum** (section 1). A law that some chooser values strictly above every feasible permitted law
   with a different welfare profile, over every long enough horizon (`StrictOptimum`), is justified within the
   permitted laws (`justifiedWithin_of_strictOptimum`), justified when the permitted laws are all the feasible ones
   (`justified_of_strictOptimum`), and justified in the contract within the rules (`justified_restrict_of_strictOptimum`).
   It is superior to every other permitted law that every chooser finds no better (`superior_of_strictOptimum`), so
   every such law, in particular every one pointwise no better, is rejected (`not_justifiedWithin_of_strictOptimum`).
   For the utilitarian chooser: `justified_of_utilitarian_strictOptimum`. A **weak** optimum (ties allowed,
   `Optimum`) is justified exactly when no tying law is superior to it (`justifiedWithin_iff_of_optimum`); for a
   strictly increasing chooser, a weak optimum is at least efficient among the permitted laws
   (`not_paretoBetter_of_optimum`). A weak utilitarian optimum need not be justified: in `Models.util_tie_rejected`
   an unequal law ties with an equal one for the utilitarian and every chooser prefers the equal one.
2. **From a family to the whole set** (section 2). If every feasible law outside a family `F` is weakly worse, for
   every chooser, than some feasible law of `F` (`Covers`), a law justified within `F` is justified
   (`justified_of_family`); without the condition, exactly when no law outside `F` is superior to it
   (`justified_iff_of_family`). For a family indexed by a parameter (`F = range law`) and a chooser's strict optimum
   over it: `justified_of_param_strictOptimum`. `Models.family_covers` and `Models.family_not_covered` show the
   condition holding and failing.
3. **Through the order of decision** (section 3). A justified law that meets every ranked rule, or for each rule
   either meets it or no feasible law does (`MeetsOrVoid`), is justified within the rules
   (`justifiedRules_of_justified_void`). It then passes steps 1–5 (`mem_stepFloor_of_steps`) wherever for each step
   it meets the step's test or no law of the set the steps start from does (`StepsOk`; the steps narrow that set, so
   the condition is read on the largest set), hence lies in the cascade (`mem_cascade_of_steps`) and in the order of
   decision (`mem_orderL_of_steps`); step 6 keeps it if it is unbeaten or every admitted law is beaten
   (`mem_decisionL_of_unbeaten`). Where every step's test is constant on a set, steps 1–5 keep all of it
   (`stepFloor_eq_of_const`, modelled on `ChecksOrder.filterOr_eq_of_const`), so the cascade is the justified set
   (`cascade_eq_of_const`). The only justified law is always in the cascade (`mem_cascade_of_unique`), and the only
   law justified within the rules is always in the order of decision and in step 6's set
   (`mem_orderL_of_unique`, `mem_decisionL_of_unique`). `Models.unique_in_cascade` shows a chooser's strict optimum
   that is the only justified law, in the cascade for every set of institutions and every floor.
4. **Fixed shifts from unequal starting levels** (section 4). Two laws that differ only on a finite set of beings,
   each starting at its own level `base b` under one law and shifted by a fixed `gain b` under the other
   (`Shift`): every chooser weakly prefers the shifted law exactly when, for every chooser, the chance-weighted sum of
   the valuation's rise over the beings is not negative (`Shift.prefers_iff`). Necessary: every threshold
   `x` has `∑ chance b (min (base b + gain b) x − min (base b) x) ≥ 0`, and the utilitarian sum is not negative
   (`Shift.thresholds`). Sufficient for any number of beings: a transport plan pairing the gainers' weight with the
   losers' so that every pair satisfies the two-being condition `RetreatRegion.GainCovers`
   (`Shift.prefers_of_transport`). For one gainer and one loser the condition is exact, at any two starting levels:
   `Shift.prefers_iff_pair` and `Shift.superior_iff_pair` (from `RetreatRegion.gain_covers_iff`).

NOT DERIVED HERE
- Whether the threshold conditions of `Shift.thresholds` are also sufficient for three or more beings in general (they
  are for two). The transport condition is sufficient, not shown necessary.
- That the legislature's default should follow the utilitarian chooser where the choosers split: a normative choice.
-/
import Lex.WithinRules
import Lex.RetreatRegion
import Lex.ChecksOrder

open Finset Filter

namespace Lex.Bridges

open Contract

variable {W : World} {C : Contract W}

/-! ## 1. A chooser's optimum -/

/-- `l` is a weak optimum of the chooser `φ` among the feasible laws of `S`: no feasible law of `S` is worth more to
`φ` than `l`, over every long enough horizon. -/
def Optimum (C : Contract W) (φ : ℝ → ℝ) (S : Set C.Law) (l : C.Law) : Prop :=
  ∀ l' ∈ C.feasible, l' ∈ S → ∀ᶠ T in atTop, C.value T φ l' ≤ C.value T φ l

/-- `l` is a strict optimum of the chooser `φ` among the feasible laws of `S`: every feasible law of `S` that gives
some being in some state a different welfare is worth strictly less to `φ` than `l`, over every long enough horizon.
(Laws with the same welfare as `l` are the same to the veil; uniqueness is asked only up to them.) -/
def StrictOptimum (C : Contract W) (φ : ℝ → ℝ) (S : Set C.Law) (l : C.Law) : Prop :=
  ∀ l' ∈ C.feasible, l' ∈ S → C.welfare l' ≠ C.welfare l → ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l

/-- A strict optimum is a weak one. -/
theorem StrictOptimum.optimum {φ : ℝ → ℝ} {S : Set C.Law} {l : C.Law} (h : StrictOptimum C φ S l) :
    Optimum C φ S l := by
  intro l' hl' hS
  by_cases e : C.welfare l' = C.welfare l
  · exact Eventually.of_forall fun T => le_of_eq (by unfold Contract.value; rw [e])
  · exact (h l' hl' hS e).mono fun _ h => h.le

/-- **A chooser's strict optimum among the permitted laws is justified within them** (every chooser `φ`). -/
theorem justifiedWithin_of_strictOptimum {φ : ℝ → ℝ} (hφ : Chooser φ) {S : Set C.Law} {l : C.Law}
    (hl : l ∈ C.feasible) (hS : l ∈ S) (h : StrictOptimum C φ S l) : C.JustifiedWithin S l := by
  refine ⟨hl, hS, fun l' hl' hS' hsup => ?_⟩
  by_cases e : C.welfare l' = C.welfare l
  · exact not_superior_of_le (fun s b => by rw [e]) hsup
  · obtain ⟨T, h1, h2⟩ := ((h l' hl' hS' e).and (hsup.1.apply φ hφ)).exists
    exact absurd h1 (not_lt.2 h2)

/-- **A chooser's strict optimum over all feasible laws is justified.** -/
theorem justified_of_strictOptimum {φ : ℝ → ℝ} (hφ : Chooser φ) {l : C.Law} (hl : l ∈ C.feasible)
    (h : StrictOptimum C φ Set.univ l) : C.Justified l := by
  have := justifiedWithin_of_strictOptimum hφ hl (Set.mem_univ l) h
  exact ⟨hl, fun l' hl' => this.2.2 l' hl' (Set.mem_univ _)⟩

/-- **The utilitarian case**: the strict utilitarian optimum over all feasible laws is justified. -/
theorem justified_of_utilitarian_strictOptimum {l : C.Law} (hl : l ∈ C.feasible)
    (h : StrictOptimum C id Set.univ l) : C.Justified l :=
  justified_of_strictOptimum chooser_id hl h

/-- **The eligible set**: a chooser's strict optimum among the laws `S` leaves (for instance the laws the ranked
rules leave) is justified in the contract within `S` (`WithinRules.restrict`). -/
theorem justified_restrict_of_strictOptimum {φ : ℝ → ℝ} (hφ : Chooser φ) {S : Set C.Law} {l : C.Law}
    (hl : l ∈ C.feasible) (hS : l ∈ S) (h : StrictOptimum C φ S l) : (WithinRules.restrict C S).Justified l :=
  WithinRules.justified_restrict_iff.2 (justifiedWithin_of_strictOptimum hφ hl hS h)

/-- **A strict optimum beats every law every chooser finds no better.** If `l` is a chooser's strict optimum among
the permitted laws, it is superior to every permitted feasible law with a different welfare that every chooser weakly
ranks below it. -/
theorem superior_of_strictOptimum {φ : ℝ → ℝ} (hφ : Chooser φ) {S : Set C.Law} {l l' : C.Law}
    (h : StrictOptimum C φ S l) (hl' : l' ∈ C.feasible) (hS' : l' ∈ S) (e : C.welfare l' ≠ C.welfare l)
    (hp : C.Prefers l l') : C.Superior l l' :=
  ⟨hp, φ, hφ, h l' hl' hS' e⟩

/-- **... and so rejects it**: such a law is not justified within the permitted laws. In particular every permitted law
pointwise no better than the strict optimum, and not equal to it in welfare, is rejected. -/
theorem not_justifiedWithin_of_strictOptimum {φ : ℝ → ℝ} (hφ : Chooser φ) {S : Set C.Law} {l l' : C.Law}
    (h : StrictOptimum C φ S l) (hl : l ∈ C.feasible) (hS : l ∈ S) (e : C.welfare l' ≠ C.welfare l)
    (hp : C.Prefers l l') : ¬ C.JustifiedWithin S l' := fun hj =>
  hj.2.2 l hl hS (superior_of_strictOptimum hφ h hj.1 hj.2.1 e hp)

/-- The pointwise case of `not_justifiedWithin_of_strictOptimum`. -/
theorem not_justifiedWithin_of_le_strictOptimum {φ : ℝ → ℝ} (hφ : Chooser φ) {S : Set C.Law} {l l' : C.Law}
    (h : StrictOptimum C φ S l) (hl : l ∈ C.feasible) (hS : l ∈ S) (e : C.welfare l' ≠ C.welfare l)
    (hle : ∀ s b, C.welfare l' s b ≤ C.welfare l s b) : ¬ C.JustifiedWithin S l' :=
  not_justifiedWithin_of_strictOptimum hφ h hl hS e (prefers_of_le hle)

/-- **A weak optimum is justified exactly when no tying law is superior to it** (every chooser `φ`): a feasible
permitted law superior to a weak optimum of `φ` must tie with it for `φ`. -/
theorem justifiedWithin_iff_of_optimum {φ : ℝ → ℝ} (hφ : Chooser φ) {S : Set C.Law} {l : C.Law}
    (hl : l ∈ C.feasible) (hS : l ∈ S) (h : Optimum C φ S l) :
    C.JustifiedWithin S l ↔ ∀ l' ∈ C.feasible, l' ∈ S →
      (∀ᶠ T in atTop, C.value T φ l' = C.value T φ l) → ¬ C.Superior l' l := by
  refine ⟨fun hj l' hl' hS' _ => hj.2.2 l' hl' hS', fun H => ⟨hl, hS, fun l' hl' hS' hsup => ?_⟩⟩
  refine H l' hl' hS' ?_ hsup
  exact ((h l' hl' hS').and (hsup.1.apply φ hφ)).mono fun _ k => le_antisymm k.1 k.2

/-- **A strictly increasing chooser's weak optimum is efficient among the permitted laws**: no feasible permitted
law is better for some being and worse for none. (For the utilitarian chooser, `StrictMono id`.) -/
theorem not_paretoBetter_of_optimum {φ : ℝ → ℝ} (hφ : StrictMono φ) {S : Set C.Law} {l : C.Law}
    (h : Optimum C φ S l) : ¬ ∃ l' ∈ C.feasible, l' ∈ S ∧ C.ParetoBetter l' l := by
  rintro ⟨l', hl', hS', hle, s, b, hb⟩
  have hlt : ∀ᶠ T in atTop, C.value T φ l < C.value T φ l' := by
    refine eventually_atTop.2 ⟨W.gen b, fun T hT => ?_⟩
    refine Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (hφ.monotone (hle s' c)) (weight_pos s' c).le) ⟨s, C.mem_states s, ?_⟩
    refine Finset.sum_lt_sum (fun c _ =>
      mul_le_mul_of_nonneg_left (hφ.monotone (hle s c)) (weight_pos s c).le) ?_
    exact ⟨b, W.mem_upto.2 hT, mul_lt_mul_of_pos_left (hφ hb) (weight_pos s b)⟩
  obtain ⟨T, h1, h2⟩ := ((h l' hl' hS').and hlt).exists
  exact absurd h1 (not_le.2 h2)

/-! ## 2. From a family to the whole set -/

/-- **Every law outside the family `F` is covered**: for every feasible law outside `F` some feasible law of `F` is
weakly preferred to it by every chooser (it beats it, or is welfare-equivalent to it for every chooser). -/
def Covers (C : Contract W) (F : Set C.Law) : Prop :=
  ∀ l'' ∈ C.feasible, l'' ∉ F → ∃ m ∈ C.feasible, m ∈ F ∧ C.Prefers m l''

/-- **Justified within the family, exactly when nothing outside it defeats it**: a law justified within `F` is
justified if and only if no feasible law outside `F` is superior to it. -/
theorem justified_iff_of_family {F : Set C.Law} {l : C.Law} (h : C.JustifiedWithin F l) :
    C.Justified l ↔ ∀ l'' ∈ C.feasible, l'' ∉ F → ¬ C.Superior l'' l := by
  refine ⟨fun hj l'' hl'' _ => hj.2 l'' hl'', fun H => ⟨h.1, fun l'' hl'' => ?_⟩⟩
  by_cases hF : l'' ∈ F
  · exact h.2.2 l'' hl'' hF
  · exact H l'' hl'' hF

/-- **From the family to the whole set** (every chooser). If every feasible law outside the family is covered by a
feasible law of the family, a law justified within the family is justified over all feasible laws. -/
theorem justified_of_family {F : Set C.Law} (hF : Covers C F) {l : C.Law} (h : C.JustifiedWithin F l) :
    C.Justified l := by
  refine (justified_iff_of_family h).2 fun l'' hl'' hout hsup => ?_
  obtain ⟨m, hm, hmF, hp⟩ := hF l'' hl'' hout
  exact h.2.2 m hm hmF (superior_of_prefers_of_superior hp hsup)

/-- **A parametrised family.** The laws `law θ`, `θ ∈ Θ`, differ in a parameter and agree on the rest. If every
feasible law outside the family is covered by a feasible member, then a chooser's strict optimum over the family is
justified over all feasible laws. -/
theorem justified_of_param_strictOptimum {Θ : Type*} (law : Θ → C.Law) (hF : Covers C (Set.range law))
    {φ : ℝ → ℝ} (hφ : Chooser φ) {θ : Θ} (hl : law θ ∈ C.feasible)
    (h : StrictOptimum C φ (Set.range law) (law θ)) : C.Justified (law θ) :=
  justified_of_family hF (justifiedWithin_of_strictOptimum hφ hl ⟨θ, rfl⟩ h)

/-- **The whole set's optimum, in the family.** A chooser's strict optimum over all feasible laws that is a member of
the family is justified over all feasible laws, and within the family; no covering condition is needed. -/
theorem justified_of_strictOptimum_mem {F : Set C.Law} {φ : ℝ → ℝ} (hφ : Chooser φ) {l : C.Law}
    (hl : l ∈ C.feasible) (hlF : l ∈ F) (h : StrictOptimum C φ Set.univ l) :
    C.Justified l ∧ C.JustifiedWithin F l :=
  ⟨justified_of_strictOptimum hφ hl h,
    justifiedWithin_of_strictOptimum hφ hl hlF fun l' hl' _ e => h l' hl' (Set.mem_univ _) e⟩

/-! ## 3. Through the order of decision -/

/-- A ranked rule binds a law or is void: the law meets it, or no feasible law does. -/
def MeetsOrVoid (C : Contract W) (rules : List (Set C.Law)) (l : C.Law) : Prop :=
  ∀ R ∈ rules, l ∈ R ∨ ∀ l' ∈ C.feasible, l' ∉ R

theorem mem_foldl_rules {rules : List (Set C.Law)} {S : Set C.Law} {l : C.Law} (hS : S ⊆ C.feasible) (hl : l ∈ S)
    (h : ∀ R ∈ rules, l ∈ R ∨ ∀ l' ∈ C.feasible, l' ∉ R) :
    l ∈ rules.foldl (fun S R => filterOr C S (· ∈ R)) S := by
  induction rules generalizing S with
  | nil => exact hl
  | cons R rs ih =>
    rw [List.foldl_cons]
    refine ih ((filterOr_subset _ _).trans hS) ?_ fun R' hR' => h R' (List.mem_cons.2 (Or.inr hR'))
    rcases h R (List.mem_cons.2 (Or.inl rfl)) with hR | hv
    · exact mem_filterOr hl hR
    · exact ⟨hl, Or.inr fun l' hl' hR => hv l' (hS hl') hR⟩

/-- **A feasible law the rules bind or leave void is left by the rules.** -/
theorem mem_ruleBase_of_void {rules : List (Set C.Law)} {l : C.Law} (hl : l ∈ C.feasible)
    (h : MeetsOrVoid C rules l) : l ∈ ruleBase C rules :=
  mem_foldl_rules subset_rfl hl h

/-- **A justified law that each ranked rule binds or leaves void is justified within the rules.** -/
theorem justifiedRules_of_justified_void {rules : List (Set C.Law)} {l : C.Law} (hj : C.Justified l)
    (h : MeetsOrVoid C rules l) : JustifiedRules C rules l :=
  ⟨hj.1, mem_ruleBase_of_void hj.1 h, fun l' hl' _ => hj.2 l' hl'⟩

/-- A law meets a step's test, or no law of `S` does (the step cannot exclude it). -/
def StepOk (S : Set C.Law) (P : C.Law → Prop) (l : C.Law) : Prop := P l ∨ ∀ l' ∈ S, ¬ P l'

/-- **The five tests of steps 1–5 cannot exclude `l`** when read on the set `S` they start from. -/
structure StepsOk (C : Contract W) (I : Institutions C) (t : ℝ) (S : Set C.Law) (l : C.Law) : Prop where
  suffering : StepOk S (ProtectsExAnte C) l
  freedom : StepOk S (WeighedFreedomStrict C I.competent I.lift) l
  checks : StepOk S (CheckedC C I.holder I.toControl) l
  rights : StepOk S (fun l => EqualRightsAmong C (Alike C l) l) l
  floor : StepOk S (Floor C t) l

theorem mem_filterOr_of_ok {S S' : Set C.Law} (hS' : S' ⊆ S) {P : C.Law → Prop} {l : C.Law} (hl : l ∈ S')
    (h : StepOk S P l) : l ∈ filterOr C S' P :=
  ⟨hl, h.imp id fun hn l' hl' => hn l' (hS' hl')⟩

/-- **Steps 1–5 keep a law no test can exclude.** If `l ∈ S` and for each step `l` meets its test or no law of `S`
does, steps 1–5 keep `l`. (The intermediate sets lie inside `S`, so a test no law of `S` meets excludes nothing.) -/
theorem mem_stepFloor_of_steps {I : Institutions C} {t : ℝ} {S : Set C.Law} {l : C.Law} (hl : l ∈ S)
    (h : StepsOk C I t S l) : l ∈ stepFloor C I t S := by
  have s0 := mem_filterOr_of_ok subset_rfl hl h.suffering
  have s1 := mem_filterOr_of_ok (filterOr_subset _ _) s0 h.freedom
  have s2 := mem_filterOr_of_ok ((filterOr_subset _ _).trans (filterOr_subset _ _)) s1 h.checks
  have s3 := mem_filterOr_of_ok ((filterOr_subset _ _).trans ((filterOr_subset _ _).trans (filterOr_subset _ _)))
    s2 h.rights
  exact mem_filterOr_of_ok ((filterOr_subset _ _).trans ((filterOr_subset _ _).trans
    ((filterOr_subset _ _).trans (filterOr_subset _ _)))) s3 h.floor

/-- **A justified law the steps cannot exclude is in the cascade.** -/
theorem mem_cascade_of_steps {I : Institutions C} {t : ℝ} {l : C.Law} (hj : C.Justified l)
    (h : StepsOk C I t {l | C.Justified l} l) : l ∈ Cascade C I t :=
  mem_stepFloor_of_steps hj h

/-- **A justified law that the ranked rules bind or leave void, and the steps cannot exclude, is admitted by the order
of decision.** The steps are read on the laws justified within the rules. -/
theorem mem_orderL_of_steps {I : Institutions C} {t : ℝ} {rules : List (Set C.Law)} {l : C.Law}
    (hj : C.Justified l) (hr : MeetsOrVoid C rules l)
    (h : StepsOk C I t {l | JustifiedRules C rules l} l) : l ∈ OrderL C I t rules :=
  mem_stepFloor_of_steps (justifiedRules_of_justified_void hj hr) h

/-- **Step 6 keeps an admitted law that no admitted law beats by the weighted majority, or any admitted law if every
one is beaten.** -/
theorem mem_decisionL_of_unbeaten {I : Institutions C} {t : ℝ} {rules : List (Set C.Law)} {task : C.Task}
    {j : C.Level} {E : Finset W.Being} {l : C.Law} (hl : l ∈ OrderL C I t rules)
    (h : StepOk (OrderL C I t rules) (Unbeaten C (electorate C task j E) (OrderL C I t rules)) l) :
    l ∈ DecisionL C I t rules task j E :=
  mem_filterOr_of_ok subset_rfl hl h

/-- **Where no test separates the laws of `S`, steps 1–5 keep all of `S`**: each of the five tests holds of all the
laws of `S` or of none. -/
theorem stepFloor_eq_of_const {I : Institutions C} {t : ℝ} {S : Set C.Law}
    (h0 : ∀ l ∈ S, ∀ l' ∈ S, ProtectsExAnte C l → ProtectsExAnte C l')
    (h1 : ∀ l ∈ S, ∀ l' ∈ S, WeighedFreedomStrict C I.competent I.lift l → WeighedFreedomStrict C I.competent I.lift l')
    (h2 : ∀ l ∈ S, ∀ l' ∈ S, CheckedC C I.holder I.toControl l → CheckedC C I.holder I.toControl l')
    (h3 : ∀ l ∈ S, ∀ l' ∈ S, EqualRightsAmong C (Alike C l) l → EqualRightsAmong C (Alike C l') l')
    (h4 : ∀ l ∈ S, ∀ l' ∈ S, Floor C t l → Floor C t l') : stepFloor C I t S = S := by
  unfold stepFloor stepRights stepChecks stepFreedom stepSuffering
  rw [ChecksOrder.filterOr_eq_of_const h0, ChecksOrder.filterOr_eq_of_const h1, ChecksOrder.filterOr_eq_of_const h2,
    ChecksOrder.filterOr_eq_of_const (P := fun l => EqualRightsAmong C (Alike C l) l) h3,
    ChecksOrder.filterOr_eq_of_const h4]

/-- **Where no test separates the justified laws, the cascade is the justified set.** -/
theorem cascade_eq_of_const {I : Institutions C} {t : ℝ}
    (h0 : ∀ l l', C.Justified l → C.Justified l' → ProtectsExAnte C l → ProtectsExAnte C l')
    (h1 : ∀ l l', C.Justified l → C.Justified l' →
      WeighedFreedomStrict C I.competent I.lift l → WeighedFreedomStrict C I.competent I.lift l')
    (h2 : ∀ l l', C.Justified l → C.Justified l' →
      CheckedC C I.holder I.toControl l → CheckedC C I.holder I.toControl l')
    (h3 : ∀ l l', C.Justified l → C.Justified l' →
      EqualRightsAmong C (Alike C l) l → EqualRightsAmong C (Alike C l') l')
    (h4 : ∀ l l', C.Justified l → C.Justified l' → Floor C t l → Floor C t l') :
    Cascade C I t = {l | C.Justified l} :=
  stepFloor_eq_of_const (fun l hl l' hl' => h0 l l' hl hl') (fun l hl l' hl' => h1 l l' hl hl')
    (fun l hl l' hl' => h2 l l' hl hl') (fun l hl l' hl' => h3 l l' hl hl') (fun l hl l' hl' => h4 l l' hl hl')

/-- Every test is satisfied or void at the only law of a set. -/
theorem stepsOk_of_unique {I : Institutions C} {t : ℝ} {S : Set C.Law} {l : C.Law} (hu : ∀ l' ∈ S, l' = l) :
    StepsOk C I t S l := by
  have k : ∀ P : C.Law → Prop, StepOk S P l := fun P => by
    by_cases hP : P l
    · exact Or.inl hP
    · exact Or.inr fun l' hl' hP' => hP (hu l' hl' ▸ hP')
  exact ⟨k _, k _, k _, k _, k _⟩

/-- **The only justified law is in the cascade**, whatever the institutions and the floor. -/
theorem mem_cascade_of_unique {I : Institutions C} {t : ℝ} {l : C.Law} (hj : C.Justified l)
    (hu : ∀ l', C.Justified l' → l' = l) : l ∈ Cascade C I t :=
  mem_cascade_of_steps hj (stepsOk_of_unique fun l' hl' => hu l' hl')

/-- **The only law justified within the rules is admitted by the order of decision**, whatever the institutions and
the floor. -/
theorem mem_orderL_of_unique {I : Institutions C} {t : ℝ} {rules : List (Set C.Law)} {l : C.Law}
    (hj : JustifiedRules C rules l) (hu : ∀ l', JustifiedRules C rules l' → l' = l) : l ∈ OrderL C I t rules :=
  mem_stepFloor_of_steps hj (stepsOk_of_unique fun l' hl' => hu l' hl')

/-- **... and kept by step 5.** -/
theorem mem_decisionL_of_unique {I : Institutions C} {t : ℝ} {rules : List (Set C.Law)} {task : C.Task}
    {j : C.Level} {E : Finset W.Being} {l : C.Law}
    (hj : JustifiedRules C rules l) (hu : ∀ l', JustifiedRules C rules l' → l' = l) :
    l ∈ DecisionL C I t rules task j E := by
  have hO := mem_orderL_of_unique (I := I) (t := t) hj hu
  refine mem_decisionL_of_unbeaten hO ?_
  by_cases hP : Unbeaten C (electorate C task j E) (OrderL C I t rules) l
  · exact Or.inl hP
  · refine Or.inr fun l' hl' hP' => hP ?_
    have : l' = l := hu l' (orderL_subset I t rules hl')
    exact this ▸ hP'

/-! ## 4. Fixed shifts from unequal starting levels -/

/-- **Two laws that shift welfare by fixed amounts.** The laws `l` and `l'` give the same welfare to every being
outside the finite set `G`; a being `b` of `G` is at `base b` under `l'` and at `base b + gain b` under `l`, in every
state. Starting levels may differ from being to being. -/
structure Shift (C : Contract W) (l l' : C.Law) where
  G : Finset W.Being
  base : W.Being → ℝ
  gain : W.Being → ℝ
  before : ∀ s, ∀ b ∈ G, C.welfare l' s b = base b
  after : ∀ s, ∀ b ∈ G, C.welfare l s b = base b + gain b
  outside : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b

namespace Shift

variable {l l' : C.Law} (H : Shift C l l')

/-- The chance-weighted rise of the valuation `φ` over the shifted beings. -/
noncomputable def rise (φ : ℝ → ℝ) : ℝ := ∑ b ∈ H.G, C.chance b * (φ (H.base b + H.gain b) - φ (H.base b))

/-- Over every long enough horizon (one for every valuation) the difference of worth is the mass of the states
times the rise. -/
theorem value_sub_unif :
    ∀ᶠ T in atTop, ∀ φ : ℝ → ℝ, C.value T φ l - C.value T φ l' = mass C * H.rise φ := by
  refine (RetreatRegion.value_sub_local_unif (fun _ => H.G) H.outside).mono fun T hT φ => ?_
  rw [hT φ, rise, mass, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b hb => ?_
  rw [H.after s b hb, H.before s b hb]
  ring

/-- Over every long enough horizon the difference of worth is the mass of the states times the rise. -/
theorem value_sub (φ : ℝ → ℝ) :
    ∀ᶠ T in atTop, C.value T φ l - C.value T φ l' = mass C * H.rise φ :=
  H.value_sub_unif.mono fun _ hT => hT φ

/-- **Every chooser weakly prefers the shifted law exactly when the rise is not negative for every chooser.** -/
theorem prefers_iff [Nonempty C.State] : C.Prefers l l' ↔ ∀ φ, Chooser φ → 0 ≤ H.rise φ := by
  rw [RetreatRegion.prefers_iff_of_eq H.value_sub_unif]
  have hm := Contract.mass_pos (C := C)
  exact forall_congr' fun φ => imp_congr_right fun _ =>
    ⟨fun h => nonneg_of_mul_nonneg_right (by linarith) hm, fun h => mul_nonneg hm.le h⟩

/-- **Necessary conditions** (every number of beings): if every chooser weakly prefers the shifted law, then at every
threshold `x` the cautious chooser `min (·, x)` finds the rise not negative, and so does the utilitarian. -/
theorem thresholds [Nonempty C.State] (h : C.Prefers l l') :
    (∀ x, 0 ≤ ∑ b ∈ H.G, C.chance b * (min (H.base b + H.gain b) x - min (H.base b) x)) ∧
      0 ≤ ∑ b ∈ H.G, C.chance b * H.gain b := by
  have k := H.prefers_iff.1 h
  refine ⟨fun x => k _ (chooser_min x), ?_⟩
  have := k id chooser_id
  simpa [rise] using this

/-- **A transport plan from gainers to losers** (any number of beings). The weight `πP i j ≥ 0` of each gainer `i`
(`gain i ≥ 0`) and `πQ i j ≥ 0` of each loser `j` (`gain j < 0`) is split among pairs; each gainer gives out no more
than its chance and each loser's chance is wholly assigned; and each pair satisfies the two-being condition
`RetreatRegion.GainCovers` for its weights: the gainer rises from `base i` to `base i + gain i`, the loser falls from
`base j` to `base j + gain j`. -/
structure Transport (H : Shift C l l') (πP πQ : W.Being → W.Being → ℝ) : Prop where
  p_nonneg : ∀ i ∈ H.G.filter (fun b => 0 ≤ H.gain b), ∀ j ∈ H.G.filter (fun b => ¬ 0 ≤ H.gain b), 0 ≤ πP i j
  q_nonneg : ∀ i ∈ H.G.filter (fun b => 0 ≤ H.gain b), ∀ j ∈ H.G.filter (fun b => ¬ 0 ≤ H.gain b), 0 ≤ πQ i j
  p_sum : ∀ i ∈ H.G.filter (fun b => 0 ≤ H.gain b),
    ∑ j ∈ H.G.filter (fun b => ¬ 0 ≤ H.gain b), πP i j ≤ C.chance i
  q_sum : ∀ j ∈ H.G.filter (fun b => ¬ 0 ≤ H.gain b),
    ∑ i ∈ H.G.filter (fun b => 0 ≤ H.gain b), πQ i j = C.chance j
  covers : ∀ i ∈ H.G.filter (fun b => 0 ≤ H.gain b), ∀ j ∈ H.G.filter (fun b => ¬ 0 ≤ H.gain b),
    RetreatRegion.GainCovers (πP i j) (πQ i j) (H.gain i) (-H.gain j) (H.base i + H.gain i) (H.base j)

/-- **A transport plan makes every chooser weakly prefer the shifted law** (every number of beings, any starting
levels). -/
theorem rise_nonneg_of_transport {πP πQ : W.Being → W.Being → ℝ} (hT : H.Transport πP πQ) {φ : ℝ → ℝ}
    (hφ : Chooser φ) : 0 ≤ H.rise φ := by
  set Gp := H.G.filter (fun b => 0 ≤ H.gain b)
  set Gm := H.G.filter (fun b => ¬ 0 ≤ H.gain b)
  set A : W.Being → ℝ := fun i => φ (H.base i + H.gain i) - φ (H.base i)
  set L : W.Being → ℝ := fun j => φ (H.base j) - φ (H.base j + H.gain j)
  have hsplit : H.rise φ = ∑ i ∈ Gp, C.chance i * A i - ∑ j ∈ Gm, C.chance j * L j := by
    rw [rise, ← Finset.sum_filter_add_sum_filter_not H.G (fun b => 0 ≤ H.gain b)]
    have : ∑ j ∈ Gm, C.chance j * (φ (H.base j + H.gain j) - φ (H.base j)) = - ∑ j ∈ Gm, C.chance j * L j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [L]; ring
    rw [this]; ring
  have hA : ∀ i ∈ Gp, 0 ≤ A i := fun i hi =>
    sub_nonneg.2 (hφ.1 (by linarith [(Finset.mem_filter.1 hi).2]))
  have hpair : ∀ i ∈ Gp, ∀ j ∈ Gm, πQ i j * L j ≤ πP i j * A i := fun i hi j hj => by
    have k := (RetreatRegion.gain_covers_iff (hT.p_nonneg i hi j hj) (hT.q_nonneg i hi j hj)
      (Finset.mem_filter.1 hi).2 (by linarith [not_le.1 (Finset.mem_filter.1 hj).2])).2 (hT.covers i hi j hj) φ hφ
    simp only [A, L]
    rw [add_sub_cancel_right, sub_neg_eq_add] at k
    exact k
  have e1 : ∑ j ∈ Gm, C.chance j * L j = ∑ i ∈ Gp, ∑ j ∈ Gm, πQ i j * L j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← hT.q_sum j hj, Finset.sum_mul]
  have e2 : ∑ i ∈ Gp, ∑ j ∈ Gm, πP i j * A i ≤ ∑ i ∈ Gp, C.chance i * A i := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hT.p_sum i hi) (hA i hi)
  have e3 : ∑ i ∈ Gp, ∑ j ∈ Gm, πQ i j * L j ≤ ∑ i ∈ Gp, ∑ j ∈ Gm, πP i j * A i :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpair i hi j hj
  rw [hsplit, e1]
  linarith

/-- **Sufficient condition for any number of beings**: with a transport plan, every chooser weakly prefers the
shifted law. -/
theorem prefers_of_transport [Nonempty C.State] {πP πQ : W.Being → W.Being → ℝ} (hT : H.Transport πP πQ) :
    C.Prefers l l' :=
  H.prefers_iff.2 fun _ hφ => H.rise_nonneg_of_transport hT hφ

open Classical in
/-- The rise over one gainer `a` and one loser `d`. -/
theorem rise_pair {a d : W.Being} (hG : H.G = {a, d}) (had : a ≠ d) (φ : ℝ → ℝ) :
    H.rise φ = C.chance a * (φ (H.base a + H.gain a) - φ (H.base a + H.gain a - H.gain a)) -
      C.chance d * (φ (H.base d) - φ (H.base d - -H.gain d)) := by
  rw [rise, hG, Finset.sum_pair had, add_sub_cancel_right, sub_neg_eq_add]
  ring

open Classical in
/-- **One gainer, one loser, any two starting levels: exact** (`RetreatRegion.gain_covers_iff`). With `a` gaining
`gain a ≥ 0` from `base a` and `d` losing `−gain d ≥ 0` from `base d`, every chooser weakly prefers the shifted law
exactly when `GainCovers (chance a) (chance d) (gain a) (−gain d) (base a + gain a) (base d)`: no loss at stake, or the
gainer's interval starts no higher than the loser's ends (`base a ≤ base d + gain d`) and
`chance d · (−gain d) ≤ chance a · (gain a − (base a + gain a − base d)⁺)`. -/
theorem prefers_iff_pair [Nonempty C.State] {a d : W.Being} (hG : H.G = {a, d}) (had : a ≠ d)
    (ha : 0 ≤ H.gain a) (hd : H.gain d ≤ 0) :
    C.Prefers l l' ↔ RetreatRegion.GainCovers (C.chance a) (C.chance d) (H.gain a) (-H.gain d)
      (H.base a + H.gain a) (H.base d) := by
  rw [H.prefers_iff, ← RetreatRegion.gain_covers_iff (C.chance_pos a).le (C.chance_pos d).le ha (by linarith)]
  exact forall_congr' fun φ => imp_congr_right fun _ => by rw [H.rise_pair hG had]; exact sub_nonneg

/-- `GainCovers` does not depend on the scale of the weights. -/
theorem gainCovers_smul {k P Q f c wA wD : ℝ} (hk : 0 < k) :
    RetreatRegion.GainCovers (k * P) (k * Q) f c wA wD ↔ RetreatRegion.GainCovers P Q f c wA wD := by
  unfold RetreatRegion.GainCovers
  have e1 : k * Q * c = 0 ↔ Q * c = 0 := by
    rw [mul_assoc]; exact ⟨fun h => (mul_eq_zero.1 h).resolve_left hk.ne', fun h => by rw [h, mul_zero]⟩
  have e2 : k * Q * c ≤ k * P * (f - max (wA - wD) 0) ↔ Q * c ≤ P * (f - max (wA - wD) 0) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_iff_of_pos_left hk
  rw [e1, e2]

open Classical in
/-- **One gainer, one loser: superiority, exactly.** Under the hypotheses of `prefers_iff_pair`, the shifted law is
superior exactly when `GainCovers` holds one way and fails the other; and the unshifted law is superior exactly when
the reverse holds. -/
theorem superior_iff_pair {a d : W.Being} (hG : H.G = {a, d}) (had : a ≠ d) (s₀ : C.State)
    (ha : 0 ≤ H.gain a) (hd : H.gain d ≤ 0) :
    (C.Superior l l' ↔ RetreatRegion.GainCovers (C.chance a) (C.chance d) (H.gain a) (-H.gain d)
        (H.base a + H.gain a) (H.base d) ∧
      ¬ RetreatRegion.GainCovers (C.chance d) (C.chance a) (-H.gain d) (H.gain a) (H.base d) (H.base a + H.gain a)) ∧
    (C.Superior l' l ↔ RetreatRegion.GainCovers (C.chance d) (C.chance a) (-H.gain d) (H.gain a) (H.base d)
        (H.base a + H.gain a) ∧
      ¬ RetreatRegion.GainCovers (C.chance a) (C.chance d) (H.gain a) (-H.gain d) (H.base a + H.gain a) (H.base d)) := by
  have hm := Contract.mass_pos_of (C := C) s₀
  have hD : ∀ᶠ T in atTop, ∀ φ, C.value T φ l - C.value T φ l' =
      (mass C * C.chance a) * (φ (H.base a + H.gain a) - φ (H.base a + H.gain a - H.gain a)) -
        (mass C * C.chance d) * (φ (H.base d) - φ (H.base d - -H.gain d)) :=
    H.value_sub_unif.mono fun T hT φ => by rw [hT φ, H.rise_pair hG had]; ring
  have k := RetreatRegion.superior_iff_of_eq (mul_pos hm (C.chance_pos a)).le (mul_pos hm (C.chance_pos d)).le ha
    (by linarith) hD
  rw [gainCovers_smul hm, gainCovers_smul hm] at k
  exact ⟨k.2.2.1, k.2.2.2⟩

end Shift

/-! ## 5. Models -/

namespace Models

open Worlds (mk3 mk3_value)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-- Three laws for three persons, the same in every state: law `0` gives everyone 1; law `1` gives `0, 2, 1`; law
`2` gives `0, 1, 1`. Laws `0` and `1` tie for the utilitarian (3 each); law `2` is worse for one person. -/
noncomputable def tbl (l b : Fin 3) : ℝ :=
  if l = 0 then 1 else if l = 1 then (if b = 0 then 0 else if b = 1 then 2 else 1) else (if b = 0 then 0 else 1)

/-- The contract of the models: all three laws feasible, G3 (one bad person in each state). -/
noncomputable abbrev cB : Contract (Worlds.pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit (Fin 3) Unit (fun l _ b => tbl l b) (fun _ _ _ => ()) (fun _ _ => True)

theorem value_cB (T : ℕ) (φ : ℝ → ℝ) (l : Fin 3) :
    (cB (kd := kd) (hna := hna)).value T φ l = 3 * (φ (tbl l 0) + φ (tbl l 1) + φ (tbl l 2)) := by
  rw [mk3_value]
  simp [Finset.sum_const, Fintype.card_prod]
  ring

theorem tbl0 (b : Fin 3) : tbl 0 b = 1 := by simp [tbl]
theorem tbl1 : tbl 1 0 = 0 ∧ tbl 1 1 = 2 ∧ tbl 1 2 = 1 := by simp [tbl]
theorem tbl2 : tbl 2 0 = 0 ∧ tbl 2 1 = 1 ∧ tbl 2 2 = 1 := by simp [tbl]

/-- Every chooser weakly prefers the equal law `0` to each law. -/
theorem prefers0 (l : Fin 3) : (cB (kd := kd) (hna := hna)).Prefers 0 l := by
  refine Eventually.of_forall fun T φ hφ => ?_
  rw [value_cB, value_cB, tbl0, tbl0, tbl0]
  have m01 : φ 0 ≤ φ 1 := hφ.1 (by norm_num)
  have cc : φ 0 + φ 2 ≤ 2 * φ 1 := by
    have := hφ.2.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    norm_num at this
    linarith
  fin_cases l
  · exact le_rfl
  · simp only [Fin.mk_one, Fin.isValue]; rw [tbl1.1, tbl1.2.1, tbl1.2.2]; linarith
  · show _ ≤ _; rw [show ((⟨2, by norm_num⟩ : Fin 3)) = 2 from rfl, tbl2.1, tbl2.2.1, tbl2.2.2]; linarith

/-- The cautious chooser `min (·, 1)` values law `0` at 9, laws `1` and `2` at 6. -/
theorem cautious_values (T : ℕ) :
    (cB (kd := kd) (hna := hna)).value T (fun x => min x 1) 0 = 9 ∧
      (cB (kd := kd) (hna := hna)).value T (fun x => min x 1) 1 = 6 ∧
      (cB (kd := kd) (hna := hna)).value T (fun x => min x 1) 2 = 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [value_cB] <;> simp [tbl] <;> norm_num

/-- The utilitarian values laws `0` and `1` at 9, law `2` at 6. -/
theorem util_values (T : ℕ) :
    (cB (kd := kd) (hna := hna)).value T id 0 = 9 ∧ (cB (kd := kd) (hna := hna)).value T id 1 = 9 ∧
      (cB (kd := kd) (hna := hna)).value T id 2 = 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [value_cB] <;> simp [tbl] <;> norm_num

/-- Law `0` is the cautious chooser's strict optimum over all feasible laws. -/
theorem strictOptimum0 : StrictOptimum (cB (kd := kd) (hna := hna)) (fun x => min x 1) Set.univ 0 := by
  intro l _ _ e
  refine Eventually.of_forall fun T => ?_
  obtain ⟨h0, h1, h2⟩ := cautious_values (kd := kd) (hna := hna) T
  fin_cases l
  · exact absurd rfl e
  · simp only [Fin.mk_one, Fin.isValue]; rw [h0, h1]; norm_num
  · show _ < _; rw [show ((⟨2, by norm_num⟩ : Fin 3)) = 2 from rfl, h0, h2]; norm_num

theorem welfare_ne0 {l : Fin 3} (hl : l ≠ 0) :
    (cB (kd := kd) (hna := hna)).welfare l ≠ (cB (kd := kd) (hna := hna)).welfare 0 := fun e => by
  have := congrFun (congrFun e ((0 : Fin 3), ())) 0
  change tbl l 0 = tbl 0 0 at this
  fin_cases l
  · exact hl rfl
  · simp [tbl] at this
  · simp [tbl] at this

/-- Law `0` is the only justified law. -/
theorem justified_cB (l : Fin 3) : (cB (kd := kd) (hna := hna)).Justified l ↔ l = 0 := by
  constructor
  · intro hj
    by_contra hl
    have hw : (cB (kd := kd) (hna := hna)).JustifiedWithin Set.univ l :=
      ⟨hj.1, Set.mem_univ _, fun l' hl' _ => hj.2 l' hl'⟩
    exact not_justifiedWithin_of_strictOptimum (chooser_min 1) strictOptimum0 (Set.mem_univ _) (Set.mem_univ _)
      (welfare_ne0 hl) (prefers0 l) hw
  · rintro rfl
    exact justified_of_strictOptimum (chooser_min 1) (Set.mem_univ _) strictOptimum0

/-- **A weak utilitarian optimum need not be justified.** Law `1` ties with law `0` for the utilitarian, so it is a
utilitarian optimum over all feasible laws; every chooser weakly prefers the equal law `0`, and the cautious chooser
strictly, so law `0` is superior and law `1` is rejected. -/
theorem util_tie_rejected :
    Optimum (cB (kd := kd) (hna := hna)) id Set.univ 1 ∧ (cB (kd := kd) (hna := hna)).Superior 0 1 ∧
      ¬ (cB (kd := kd) (hna := hna)).Justified 1 := by
  refine ⟨fun l _ _ => Eventually.of_forall fun T => ?_, ?_, fun h => by simpa using (justified_cB 1).1 h⟩
  · obtain ⟨h0, h1, h2⟩ := util_values (kd := kd) (hna := hna) T
    fin_cases l
    · rw [show ((⟨0, by norm_num⟩ : Fin 3)) = 0 from rfl, h0, h1]
    · simp only [Fin.mk_one, Fin.isValue]; exact le_rfl
    · show _ ≤ _; rw [show ((⟨2, by norm_num⟩ : Fin 3)) = 2 from rfl, h2, h1]; norm_num
  · refine superior_of_strictOptimum (chooser_min 1) strictOptimum0 (Set.mem_univ _) (Set.mem_univ _)
      (welfare_ne0 (show (1 : Fin 3) ≠ 0 by decide)) (prefers0 1)

/-- **The covering condition cannot be dropped.** Within the family `{1, 2}` law `1` is the utilitarian's strict
optimum and justified; the law `0` outside the family is covered by no member, and is superior to law `1`, which is not
justified over the whole set. -/
theorem family_not_covered :
    StrictOptimum (cB (kd := kd) (hna := hna)) id {1, 2} 1 ∧
      (cB (kd := kd) (hna := hna)).JustifiedWithin {1, 2} 1 ∧
      ¬ Covers (cB (kd := kd) (hna := hna)) {1, 2} ∧ ¬ (cB (kd := kd) (hna := hna)).Justified 1 := by
  have hso : StrictOptimum (cB (kd := kd) (hna := hna)) id {1, 2} 1 := by
    intro l _ hS e
    refine Eventually.of_forall fun T => ?_
    obtain ⟨-, h1, h2⟩ := util_values (kd := kd) (hna := hna) T
    rcases hS with rfl | hS
    · exact absurd rfl e
    · rw [Set.mem_singleton_iff.1 hS, h1, h2]; norm_num
  refine ⟨hso, justifiedWithin_of_strictOptimum chooser_id (Set.mem_univ _) (Or.inl rfl) hso, fun hc => ?_,
    fun h => by simpa using (justified_cB 1).1 h⟩
  obtain ⟨m, -, hm, hp⟩ := hc 0 (Set.mem_univ _) (by simp)
  obtain ⟨T, hT⟩ := (hp.apply _ (chooser_min 1)).exists
  obtain ⟨h0, h1, h2⟩ := cautious_values (kd := kd) (hna := hna) T
  rcases hm with rfl | hm
  · rw [h0, h1] at hT; norm_num at hT
  · rw [Set.mem_singleton_iff.1 hm, h0, h2] at hT; norm_num at hT

/-- **The covering condition at work.** Every law outside the family `{0, 2}` is covered by law `0`, which is
justified within the family, hence over the whole set (`justified_of_family`). -/
theorem family_covers :
    Covers (cB (kd := kd) (hna := hna)) {0, 2} ∧ (cB (kd := kd) (hna := hna)).JustifiedWithin {0, 2} 0 ∧
      (cB (kd := kd) (hna := hna)).Justified 0 := by
  have hc : Covers (cB (kd := kd) (hna := hna)) {0, 2} := fun l _ _ =>
    ⟨0, Set.mem_univ _, Or.inl rfl, prefers0 l⟩
  have hw : (cB (kd := kd) (hna := hna)).JustifiedWithin {0, 2} 0 :=
    justifiedWithin_of_strictOptimum (chooser_min 1) (Set.mem_univ _) (Or.inl rfl)
      fun l hl _ e => strictOptimum0 l hl (Set.mem_univ _) e
  exact ⟨hc, hw, justified_of_family hc hw⟩

/-- **A chooser's strict optimum that is the only justified law is in the cascade**, for every set of institutions and
every floor. -/
theorem unique_in_cascade :
    StrictOptimum (cB (kd := kd) (hna := hna)) (fun x => min x 1) Set.univ 0 ∧
      (∀ l, (cB (kd := kd) (hna := hna)).Justified l ↔ l = 0) ∧
      ∀ (I : Institutions (cB (kd := kd) (hna := hna))) (t : ℝ), (0 : Fin 3) ∈ Cascade _ I t :=
  ⟨strictOptimum0, justified_cB, fun _ _ =>
    mem_cascade_of_unique ((justified_cB 0).2 rfl) fun l h => (justified_cB l).1 h⟩

open Classical in
/-- **A shift between two beings at a common level, exactly.** From law `0` to law `1` person `1` gains 1 and person
`0` loses 1, both from 1 (`Shift`); `GainCovers` fails (the gainer's interval `[1, 2]` starts above the loser's end
`0`), so not every chooser weakly prefers law `1`: `prefers_iff_pair` applies and agrees with `prefers0`. -/
theorem pair_shift :
    ∃ H : Shift (cB (kd := kd) (hna := hna)) 1 0, H.G = {1, 0} ∧
      ¬ RetreatRegion.GainCovers 1 1 (H.gain 1) (-H.gain 0) (H.base 1 + H.gain 1) (H.base 0) ∧
      ¬ (cB (kd := kd) (hna := hna)).Prefers 1 0 := by
  let H : Shift (cB (kd := kd) (hna := hna)) 1 0 :=
    { G := {1, 0}
      base := fun _ => 1
      gain := fun b => if b = 1 then 1 else if b = 0 then -1 else 0
      before := fun s b _ => tbl0 b
      after := fun s b hb => by
        change tbl 1 b = _
        rcases Finset.mem_insert.1 hb with rfl | hb
        · norm_num [tbl]
        · rw [Finset.mem_singleton.1 hb]; norm_num [tbl]
      outside := fun s b hb => by
        change tbl 1 b = tbl 0 b
        have h1 : b ≠ 1 := fun e => hb (e ▸ Finset.mem_insert_self _ _)
        have h0 : b ≠ 0 := fun e => hb (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        fin_cases b
        · exact absurd rfl h0
        · exact absurd rfl h1
        · simp [tbl] }
  have hg : ¬ RetreatRegion.GainCovers 1 1 (H.gain 1) (-H.gain 0) (H.base 1 + H.gain 1) (H.base 0) := by
    simp only [H, RetreatRegion.GainCovers]; norm_num
  refine ⟨H, rfl, hg, fun hp => hg ?_⟩
  have := (H.prefers_iff_pair (a := 1) (d := 0) (by ext b; simp [H]) (show (1 : Fin 3) ≠ 0 by decide) (by simp [H]) (by simp [H])).1 hp
  simpa using this

end Models

end Lex.Bridges
