/-
Lex.DoubleDistortion: redistribute through the tax system, not through legal rules (Kaplow and Shavell 1994), and
where the veil agrees or differs. Imports
`Lex.CostBenefit` (it brings `Lex.ThreeActors`, `Lex.Tax`, `Lex.Courts`, `Lex.Speech`);
its G3 model builder is `Worlds.Gen3.econS` (formerly `CostBenefit.Models.econS`). Its premise `TaxRule` is an
instance of the core's one hidden-ability premise (`TaxRule.toHidden`, the core's `HiddenAbility`), and
`Justified.efficient_rule` is proved through `HiddenAbility.not_justified`.
Articles 004.77 and 007.03 (the theorem under the transfers premise of volume 004).

THE SETTING (hidden ability). Beings of several types `θ` (abilities, which no law can observe) choose an income `y`
from a set `Y`; earning `y` costs type `θ` the amount `v θ y`. A regime (`Regime`) is an income tax `T` (a function of
income only: ability is hidden), the burden `b y` that the legal rule puts on a being earning `y` (expected damages
paid less damages received, care costs, harm suffered), the incomes the types choose, and a lump-sum grant `g`. A
type's utility is `y - v θ y - T y - b y + g` (`util`). Each type chooses its best income (`SelfSelects`: I1), and the
tax revenue covers public spending `E` and the grants (`Budget`, with type masses `w`). The rule's aggregate burden at
the chosen incomes (`burden`) is its social cost: damages paid and received cancel in the sum, waste remains.

WHAT IS DERIVED
(a) Kaplow–Shavell, clean (every type strictly). Replace an inefficient rule `b` by an efficient one `bₑ` (smaller
  aggregate burden at the chosen incomes), change the income tax by `b y - bₑ y` at every income, and rebate the
  saving equally (`ksReplace`). Every type's utility moves by the same constant at every income (`util_ksReplace`), so
  every type chooses the same income (`selfSelects_ksReplace`: work incentives unchanged), the budget still balances
  (`budget_ksReplace`), and every type is strictly better off (`kaplow_shavell`). The inefficient rule distorts work as
  a tax would (its burden is a function of income) and wastes resources besides: the double distortion
  (`rule_as_tax`).
(b) Behind the veil (every chooser; Pareto). Under the premise `TaxRule` (the beings of a group `G` are of the types,
  each law gives each being its type's utility, beings outside `G` are untouched, and every admissible regime built from
  an available rule is a feasible law), every justified law uses a rule with the least aggregate burden at its incomes
  among the available rules (`Justified.efficient_rule`; contrapositive `not_justified_of_costlier_rule`). Private law
  is chosen for efficiency, and whatever redistribution the veil wants (`Tax.Justified.redistributes`,
  `Tax.Justified.mirrlees`) is done by the tax.
(c) Where the veil agrees and where it differs. It agrees wherever the rule's burden is a function of what the tax can
  see (income): then the result holds for every chooser, Rawls and Harsanyi alike, with no lump-sum transfers (the
  tax is the self-selecting income tax of hidden ability). It differs where the legal rule conditions on a fact the
  tax cannot reach: two beings the tax must treat alike (the same income) whom the rule treats differently (an
  injury, which the court sees and the income tax does not; a being with no tradable share, such as an animal). There
  the choosers split: the utilitarian keeps the efficient rule, the cautious chooser may keep the redistributive one
  (`Models.exception_split`). Kaplow and Shavell's own exceptions are this case.

PREMISES. `TaxRule` (with `G` nonempty), as above. Consistent with every axiom and G3 (`Models.ksP`,
`Models.ks_consistent`: a two-type economy with a rule that shifts burden toward the higher income at a waste of 1/4;
the inefficient regime is not justified). Needed: where the rule's burden is not a function of income, `TaxRule` fails
and the inefficient rule is justified (`Models.exception_split`). The clean theorem's hypotheses are consistent
(`Models.ks_instance`: each type gains 1/8).

NOT DERIVABLE, AND THE SUGGESTED RANK. In the exception (the rule sees what the tax cannot) the choosers split. Rank:
a DEFAULT below the veil: first a tax-financed fund that pays on the fact the rule sees (as the victims' fund:
a public fund from general revenue and fines); a redistributive private-law
rule only where no such fund is feasible, and then within the band (the legislature at the majority step).

CHOICES MADE
1. Private-law rules are chosen for efficiency (the least aggregate burden); redistribution between income groups is
   done by tax and transfers. 2. Where a rule conditions on a fact the tax cannot reach, a tax-financed fund paying on
   that fact comes first; a redistributive rule is a residual choice within the band.
-/
import Lex.CostBenefit

open Finset

namespace Lex.DoubleDistortion

open Contract

/-! ## 1. Kaplow and Shavell (1994), clean: hidden ability, an income tax, a legal rule -/

section Clean

variable {Θ : Type*} [Fintype Θ]

/-- **A regime**: the income tax `T` (a function of income only: ability is hidden), the burden `b y` the legal rule
puts on a being earning `y`, the income `y θ` each type earns, and a lump-sum grant `g` to every being. -/
structure Regime (Θ : Type*) where
  T : ℝ → ℝ
  b : ℝ → ℝ
  y : Θ → ℝ
  g : ℝ

/-- What type `θ` gets by earning `y` under the regime `R`: income, less the cost of earning it, the tax and the rule's
burden, plus the grant. -/
noncomputable def util (v : Θ → ℝ → ℝ) (R : Regime Θ) (θ : Θ) (y : ℝ) : ℝ := y - v θ y - R.T y - R.b y + R.g

/-- **Self-selection (I1)**: every type's income is in `Y` and is the best income in `Y` for it. -/
def SelfSelects (v : Θ → ℝ → ℝ) (Y : Set ℝ) (R : Regime Θ) : Prop :=
  ∀ θ, R.y θ ∈ Y ∧ ∀ y ∈ Y, util v R θ y ≤ util v R θ (R.y θ)

/-- **The budget**: tax revenue, with the types' masses `w`, covers public spending `E` and the grants. -/
def Budget (w : Θ → ℝ) (E : ℝ) (R : Regime Θ) : Prop :=
  E + (∑ θ, w θ) * R.g ≤ ∑ θ, w θ * R.T (R.y θ)

/-- **The aggregate burden** of the rule `b` at the incomes `y`: its social cost (damages paid and received cancel;
harm, care and litigation remain). -/
noncomputable def burden (w : Θ → ℝ) (b : ℝ → ℝ) (y : Θ → ℝ) : ℝ := ∑ θ, w θ * b (y θ)

/-- **The Kaplow–Shavell replacement**: the efficient rule `bₑ`, the tax changed by `b y - bₑ y` at every income, and
the saving in aggregate burden rebated equally as a grant. -/
noncomputable def ksReplace (w : Θ → ℝ) (R : Regime Θ) (bₑ : ℝ → ℝ) : Regime Θ where
  T y := R.T y + R.b y - bₑ y
  b := bₑ
  y := R.y
  g := R.g + (burden w R.b R.y - burden w bₑ R.y) / ∑ θ, w θ

omit [Fintype Θ] in
/-- **The legal rule enters utilities as an income tax would** (the first distortion). Under any regime, every type's
utility at every income is what it would be with the efficient rule `bₑ` and the tax `T + b - bₑ`: a rule whose burden
rises with income discourages earning exactly as that tax does. What the inefficient rule adds is waste (the second
distortion: `util_ksReplace`). -/
theorem rule_as_tax (v : Θ → ℝ → ℝ) (R : Regime Θ) (bₑ : ℝ → ℝ) (θ : Θ) (y : ℝ) :
    util v R θ y = util v ⟨fun y => R.T y + R.b y - bₑ y, bₑ, R.y, R.g⟩ θ y := by
  simp only [util]
  ring

/-- **Every income, the same gain.** Under the replacement every type's utility at every income is its utility under
the old regime plus the same constant: the saving in aggregate burden, per unit of mass. -/
theorem util_ksReplace (v : Θ → ℝ → ℝ) (w : Θ → ℝ) (R : Regime Θ) (bₑ : ℝ → ℝ) (θ : Θ) (y : ℝ) :
    util v (ksReplace w R bₑ) θ y = util v R θ y + (burden w R.b R.y - burden w bₑ R.y) / ∑ θ, w θ := by
  simp only [util, ksReplace]
  ring

/-- **Work incentives are unchanged**: a regime under which every type self-selects stays one after the replacement,
with the same incomes. -/
theorem selfSelects_ksReplace {v : Θ → ℝ → ℝ} {Y : Set ℝ} {R : Regime Θ} (w : Θ → ℝ) (bₑ : ℝ → ℝ)
    (h : SelfSelects v Y R) : SelfSelects v Y (ksReplace w R bₑ) := by
  unfold SelfSelects at h ⊢
  intro θ
  have e : (ksReplace w R bₑ).y = R.y := rfl
  rw [e]
  refine ⟨(h θ).1, fun y hy => ?_⟩
  rw [util_ksReplace, util_ksReplace]
  linarith [(h θ).2 y hy]

/-- **The budget still balances**: the tax change raises exactly the saving in aggregate burden, which pays for the
rebate. -/
theorem budget_ksReplace {w : Θ → ℝ} {E : ℝ} {R : Regime Θ} (bₑ : ℝ → ℝ) (hW : 0 < ∑ θ, w θ)
    (h : Budget w E R) : Budget w E (ksReplace w R bₑ) := by
  unfold Budget at h ⊢
  have e1 : ∑ θ, w θ * (ksReplace w R bₑ).T ((ksReplace w R bₑ).y θ) =
      ∑ θ, w θ * R.T (R.y θ) + (burden w R.b R.y - burden w bₑ R.y) := by
    unfold burden
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun θ _ => by simp only [ksReplace]; ring
  have e2 : (∑ θ, w θ) * (ksReplace w R bₑ).g =
      (∑ θ, w θ) * R.g + (burden w R.b R.y - burden w bₑ R.y) := by
    simp only [ksReplace]
    field_simp
  rw [e1, e2]
  linarith

/-- **Kaplow and Shavell (1994)** (clean; every type strictly). If every type self-selects under `R`, the budget
balances, the masses are positive in total, and the rule `bₑ` has a smaller aggregate burden than `R`'s rule at the
chosen incomes, then the replacement keeps self-selection, the budget and the incomes, and makes every type strictly
better off. Any redistribution achieved by an inefficient legal rule is achieved by the efficient rule and the income
tax, with something left over for everyone. -/
theorem kaplow_shavell {v : Θ → ℝ → ℝ} {Y : Set ℝ} {w : Θ → ℝ} {E : ℝ} {R : Regime Θ} {bₑ : ℝ → ℝ}
    (hW : 0 < ∑ θ, w θ) (hS : SelfSelects v Y R) (hB : Budget w E R) (hΔ : burden w bₑ R.y < burden w R.b R.y) :
    SelfSelects v Y (ksReplace w R bₑ) ∧ Budget w E (ksReplace w R bₑ) ∧ (ksReplace w R bₑ).y = R.y ∧
      ∀ θ, util v R θ (R.y θ) < util v (ksReplace w R bₑ) θ ((ksReplace w R bₑ).y θ) := by
  refine ⟨selfSelects_ksReplace w bₑ hS, budget_ksReplace bₑ hW hB, rfl, fun θ => ?_⟩
  rw [util_ksReplace]
  have : 0 < (burden w R.b R.y - burden w bₑ R.y) / ∑ θ, w θ := div_pos (by linarith) hW
  show util v R θ (R.y θ) < util v R θ (R.y θ) + _
  linarith

end Clean

/-! ## 2. Behind the veil: every justified law uses an efficient rule (every chooser) -/

section Veil

variable {W : World} {C : Contract W} {Θ : Type*} [Fintype Θ]

/-- **Premise `TaxRule`** (hidden ability, an income tax, legal rules). The beings of the group `G` are of the types
`ty b`; under each law `l`, with its regime `regime l`, each of them gets its type's utility at its type's income;
beings outside `G` are untouched by the choice among these laws; the type masses are positive in total; and every
regime whose rule is among the available `Rules`, under which every type self-selects within `Y` and the budget for
public spending `E` balances, is the regime of some feasible law (the tax law can be any income tax, and any available
rule can be enacted). -/
structure TaxRule (C : Contract W) (G : Finset W.Being) (ty : W.Being → Θ) (v : Θ → ℝ → ℝ) (Y : Set ℝ)
    (w : Θ → ℝ) (E : ℝ) (Rules : Set (ℝ → ℝ)) where
  regime : C.Law → Regime Θ
  w_pos : 0 < ∑ θ, w θ
  inside : ∀ l s b, b ∈ G → C.welfare l s b = util v (regime l) (ty b) ((regime l).y (ty b))
  outside : ∀ l l' s b, b ∉ G → C.welfare l s b = C.welfare l' s b
  rich : ∀ R : Regime Θ, R.b ∈ Rules → SelfSelects v Y R → Budget w E R → ∃ l ∈ C.feasible, regime l = R

variable {G : Finset W.Being} {ty : W.Being → Θ} {v : Θ → ℝ → ℝ} {Y : Set ℝ} {w : Θ → ℝ} {E : ℝ}
  {Rules : Set (ℝ → ℝ)}

/-- **`TaxRule` is an instance of the one hidden-ability premise** (`HiddenAbility`): the types are hidden,
each being of `G` gets its type's utility at its type's income in the law's regime, and the admissible regimes (an
available rule, self-selection within `Y`, the budget) are the regimes of feasible laws. -/
theorem TaxRule.toHidden (P : TaxRule C G ty v Y w E Rules) :
    HiddenAbility C G ty (fun θ R => util v R θ (R.y θ)) {R | R.b ∈ Rules ∧ SelfSelects v Y R ∧ Budget w E R}
      P.regime :=
  ⟨P.inside, P.outside, fun R hR => P.rich R hR.1 hR.2.1 hR.2.2⟩

/-- **Private law is chosen for efficiency (every chooser).** Under `TaxRule`, with `G` nonempty, every justified law
whose regime self-selects and balances its budget uses a rule with the least aggregate burden, at the incomes it
induces, among the available rules. Otherwise the Kaplow–Shavell replacement is a feasible law better for every being
of `G` and worse for none, so the law is not justified. No lump-sum transfers are assumed: the tax is an income tax,
ability hidden. -/
theorem Justified.efficient_rule [Nonempty C.State] (P : TaxRule C G ty v Y w E Rules) (hG : G.Nonempty)
    {l : C.Law} (h : C.Justified l) (hS : SelfSelects v Y (P.regime l)) (hB : Budget w E (P.regime l))
    {bₑ : ℝ → ℝ} (hbₑ : bₑ ∈ Rules) :
    burden w (P.regime l).b (P.regime l).y ≤ burden w bₑ (P.regime l).y := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hS', hB', -, hgain⟩ := kaplow_shavell P.w_pos hS hB hlt
  obtain ⟨b₀, hb₀⟩ := hG
  exact P.toHidden.not_justified (a := ksReplace w (P.regime l) bₑ) ⟨hbₑ, hS', hB'⟩
    (fun b _ => (hgain (ty b)).le) ⟨b₀, hb₀, hgain (ty b₀)⟩ h

/-- **The rejection form** (every chooser). Under `TaxRule`, with `G` nonempty, a law whose regime self-selects and
balances its budget, but whose rule has a larger aggregate burden at its incomes than an available rule, is not
justified, whatever redistribution the rule achieves. -/
theorem not_justified_of_costlier_rule [Nonempty C.State] (P : TaxRule C G ty v Y w E Rules) (hG : G.Nonempty)
    {l : C.Law} (hS : SelfSelects v Y (P.regime l)) (hB : Budget w E (P.regime l)) {bₑ : ℝ → ℝ}
    (hbₑ : bₑ ∈ Rules) (hΔ : burden w bₑ (P.regime l).y < burden w (P.regime l).b (P.regime l).y) :
    ¬ C.Justified l :=
  fun h => absurd (Justified.efficient_rule P hG h hS hB hbₑ) (not_le.2 hΔ)

end Veil

/-! ## 3. Models: the premise consistent with the axioms and G3, and needed -/

namespace Models

open Worlds.Gen3 (world B3 upto_univ econS econS_value econS_badMinority)

/-- The cost of earning `y`: for the low type (`false`) `y - 1`, for the high type (`true`) `(y - 1)/4`. -/
noncomputable def vM (θ : Bool) (y : ℝ) : ℝ := if θ then (y - 1) / 4 else y - 1

/-- An inefficient rule that shifts burden toward the higher income: a being earning 1 receives 1/4, a being earning
2 pays 1/2 (liability skewed toward the rich; 1/4 is lost on the way). -/
noncomputable def bR (y : ℝ) : ℝ := 3 / 4 * y - 1

/-- The efficient rule: no burden beyond what efficiency requires (normalized to 0). -/
noncomputable def bE (_ : ℝ) : ℝ := 0

/-- The regime with no income tax and the redistributive rule: the low type earns 1, the high type 2. -/
noncomputable def R₀ : Regime Bool := ⟨fun _ => 0, bR, fun θ => if θ then 2 else 1, 0⟩

/-- Under `R₀` both types self-select among the incomes 1 and 2. -/
theorem R₀_selfSelects : SelfSelects vM {1, 2} R₀ := by
  intro θ
  cases θ
  · refine ⟨by simp [R₀], fun y hy => ?_⟩
    rcases hy with rfl | rfl <;> norm_num [util, vM, R₀, bR]
  · refine ⟨by simp [R₀], fun y hy => ?_⟩
    rcases hy with rfl | rfl <;> norm_num [util, vM, R₀, bR]

/-- Under `R₀` the budget (no spending, no grant, no tax) balances. -/
theorem R₀_budget : Budget (fun _ : Bool => (1 : ℝ)) 0 R₀ := by
  simp [Budget, R₀]

/-- The redistributive rule's aggregate burden is 1/4, the efficient rule's 0. -/
theorem R₀_burden : burden (fun _ : Bool => (1 : ℝ)) bE R₀.y < burden (fun _ : Bool => (1 : ℝ)) bR R₀.y := by
  norm_num [burden, bE, bR, R₀, Fintype.sum_bool]

/-- **The clean theorem's hypotheses are consistent** (`kaplow_shavell` in numbers). Each type gets 5/4 under `R₀`;
the replacement (the efficient rule, the tax `bR`, a grant of 1/8) keeps the incomes and gives each 5/4 + 1/8. -/
theorem ks_instance :
    (∀ θ, util vM R₀ θ (R₀.y θ) = 5 / 4) ∧
      ∀ θ, util vM (ksReplace (fun _ => 1) R₀ bE) θ ((ksReplace (fun _ => 1) R₀ bE).y θ) = 5 / 4 + 1 / 8 := by
  refine ⟨fun θ => ?_, fun θ => ?_⟩
  · cases θ <;> norm_num [util, vM, R₀, bR]
  · rw [util_ksReplace]
    cases θ <;> norm_num [util, vM, R₀, bR, bE, burden, ksReplace, Fintype.sum_bool]

/-- The welfare of the three beings under a regime: being 0 is of the low type, being 1 of the high type, being 2
outside the tax economy. -/
noncomputable def wR (R : Regime Bool) (_ : Fin 3) (b : B3) : ℝ :=
  if b = 0 then util vM R false (R.y false) else if b = 1 then util vM R true (R.y true) else 0

/-- The type of a being: being 1 high, the others low. -/
def tyM (b : B3) : Bool := decide (b = 1)

/-- **The contract**: laws are regimes; the feasible ones use one of the two rules, self-select among the incomes 1
and 2, and balance the budget. Three states, one bad actor in each (G3). -/
noncomputable abbrev ksC : Contract world :=
  econS (Regime Bool) {R | R.b ∈ ({bR, bE} : Set (ℝ → ℝ)) ∧ SelfSelects vM {1, 2} R ∧ Budget (fun _ => 1) 0 R} wR

/-- **`TaxRule` holds in the contract.** -/
noncomputable def ksP : TaxRule ksC {0, 1} tyM vM {1, 2} (fun _ => 1) 0 {bR, bE} where
  regime R := R
  w_pos := by norm_num [Fintype.sum_bool]
  inside l s b hb := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [wR, tyM]
  outside l l' s b hb := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    simp [wR, hb.1, hb.2]
  rich R hb hS hB := ⟨R, ⟨hb, hS, hB⟩, rfl⟩

/-- **The premise is consistent with the axioms and G3, and has bite**: the regime with the redistributive rule
self-selects and balances its budget, yet it is not justified (`not_justified_of_costlier_rule`), every chooser. -/
theorem ks_consistent : ¬ ksC.Justified R₀ ∧ BadMinority ksC := by
  have : Nonempty ksC.State := ⟨(0 : Fin 3)⟩
  exact ⟨not_justified_of_costlier_rule ksP ⟨0, by simp⟩ R₀_selfSelects R₀_budget
    (show bE ∈ ({bR, bE} : Set (ℝ → ℝ)) from Or.inr rfl) R₀_burden, econS_badMinority⟩

/-- Two beings the income tax must treat alike (the same income), one of whom (being 1) suffers an injury the court
sees: under the efficient rule (`false`) the injury lies where it falls (4 and 0), under the redistributive rule
(`true`) being 0 pays being 1 at a waste of 1 (2 and 1). No tax can move welfare between them. -/
noncomputable def wX (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then ![2, 1, 0] b else ![4, 0, 0] b

/-- **The premise is needed: where the rule sees what the tax cannot, the choosers split.** Both rules are justified:
the utilitarian strictly prefers the efficient rule, the chooser `min (·, 1)` the redistributive one. (`TaxRule` fails
here: beings 0 and 1 have the same income, hence the same tax, but different burdens.) G3 holds. -/
theorem exception_split :
    (econS Bool Set.univ wX).Justified false ∧ (econS Bool Set.univ wX).Justified true ∧
      BadMinority (econS Bool Set.univ wX) := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, econS_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wX]
  · cases l'
    · refine not_superior_of_lt (chooser_min 1) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wX, min_def]
    · exact superior_irrefl _

end Models

end Lex.DoubleDistortion
