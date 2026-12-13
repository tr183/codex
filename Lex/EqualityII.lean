/-
Lex.EqualityII: remedial and affirmative measures, indirect discrimination, accommodation, legal sex and
sex-separated settings. `groupRule_best` moved to the core (`Lex.groupRule_best`, beside `Lex.matchSurplus` and
`Lex.individual_beats_group`, formerly Lex.Employment's) and the models use `Worlds.Kinds`. Articles 002.80, 002.81 and
002.82.

Imports `Lex.SocialInsurance`, which brings `Lex.Employment`, `Lex.Insurance`, `Lex.EqualRights`, `Lex.Freedom`
and the core.
`Lex.DoubleDistortion`, `Lex.Standing`, `Lex.PersonalRights` and `Lex.Population` are cited, not imported.

Premises: the veil (`Contract.Justified`, the one normative axiom); G (G2; G3 in every model: three actors, one bad
per state, `Worlds.Kinds.mkF_badMinority`); I1 (incentives: a worker invests, an employer hires, by its own
lights); the adopted premises that disapproval is not counted and that redistribution corrects the missing insurance
before birth; the transfers premise (`Contract.Transfers`) wherever a verdict says "given transfers". Every result holds
for every chooser (every increasing concave `φ`: Rawls and Harsanyi at once) unless it says otherwise.

**The one tool.** Lex.Employment's matching surplus (`Lex.matchSurplus I θ c d`: a rule `d` acts on each
candidate `i`, gaining `θ i - c` when it acts) measures every rule of this module: a hiring rule, a measure targeted at
beings, a duty to adapt, a classification into a category. The rule that acts on each being's own relevant feature
(`fun i => decide (c ≤ θ i)`) is never beaten (`Lex.individual_beats_group`), and is strictly better wherever a
rule by group errs (`Lex.individual_beats_group_strict`); given transfers the veil then rejects the group rule
(`Employment.groupRule_not_justified`). Where only the group can be observed, the best rule by group is exact
(`groupRule_best`): a group-conscious rule is then not beaten.

**Derived.**
* (002.80(a)) **Remedial measures in the Coate–Loury model** (Coate and Loury 1993; Fryer and Loury 2005).
  `clPath` is the dynamics: employers assign the group when the share of its workers who invested last period is at
  least `πs`; the share who invest is `F` of the gain (the premium `ω` if assigned) plus any subsidy. Without a measure
  a group in the bad equilibrium stays there for ever (`bad_persists`), and one in the good equilibrium stays there
  (`good_persists`). A temporary investment subsidy that once lifts the share to `πs` moves the group to the good
  equilibrium for ever and can then be withdrawn (`temporary_moves`); it is paid once (`temporary_cost`). A subsidy
  too small to reach `πs` leaves nothing (`too_small_fails`). A preference (a lower standard for the group) raises
  the group's investment exactly when it widens the gap between the pass rates of those who invest and those who do
  not (`preference_raises_iff`); where it narrows it (Coate and Loury's patronizing equilibrium,
  `patronization`, `patronization_strict`) and leaves the share below `πs`, it must stay for ever: withdrawn, the
  group falls back (`preference_must_stay`). Behind the veil: leaving a self-confirming bad equilibrium in place is
  rejected where a temporary measure costs less than it gains (`stuck_not_justified`), and a permanent preference is
  rejected where a temporary measure has the larger surplus (`permanentPreference_not_justified`), every chooser given
  transfers. Without transfers the choosers split (`Models.split_results`).
* (002.80(b)) **The form of the measure.** Where an individual signal of the disadvantage exists, a measure targeted
  by group is beaten by one targeted on the individual signal (`groupTarget_not_justified`, every chooser given
  transfers). Where only the group can be observed, the best group rule is the individual rule for the information
  there is (`groupRule_best`): group-conscious targeting is then not rejected.
* (002.80(c)) **Indirect discrimination.** A facially neutral criterion that only screens out (never admits an
  unqualified candidate) loses exactly the surplus of the qualified candidates it turns away
  (`screenLoss_eq`): the cost to the group it excludes is its information loss. A criterion is rejected wherever a
  feasible alternative criterion has the larger surplus (`proxy_not_justified`, every chooser given transfers); a
  criterion that carries all the information (business necessity) is never beaten (`necessary_criterion_unbeaten`),
  whatever its disparate effect. A criterion that is a function of group membership alone is a group rule
  (`proxyByGroup_not_justified`). Without transfers the choosers split (`Models.split_results`).
* (002.81) **Accommodation.** A duty on the employer to bear the cost `a` of adapting the work to a being's condition
  makes hiring that being strictly less profitable (`mandate_deters_hiring`, I1; Jolls 2000, the ADA employment
  effects in Acemoglu and Angrist 2001); paid from general revenue it does not (`fund_neutral`). Where wages adjust
  instead, the being pays for its own condition (`passthrough_wage`), a rating on an unchosen trait that the veil
  rejects (`ownCost_not_justified`, from `Insurance.traitRating_not_justified`: every chooser weakly, the cautious
  strictly). A duty to adapt is worth its cost exactly when the gain covers it (`reasonable_iff`); among adequate
  adaptations the cheapest exists and maximizes the surplus (`cheapest_adaptation`). A duty that ignores cost
  (`unconditionalDuty_not_justified`) or depends on kind (`kindAccommodation_not_justified`) is rejected, every chooser
  given transfers; an adaptation worth less to the being than its cost is beaten by cash of that cost
  (`inKind_not_justified`, every chooser, without transfers; `SocialInsurance.cash_ge_kind`).
* (002.82) **Legal sex and sex-separated settings.** Where no law's protection of another being turns on the record,
  a record assigned against the being's own judgment is rejected (`assignedRecord_not_justified`, every chooser,
  Pareto); where a third party's protection turns on it, the self-declared record can be rejected
  (`Models.r2_results`). Separate categories by the relevant capacity in a contest that one capacity decides are
  superior to one open contest with the same prizes (`categories_mid`, `categories_superior`: every chooser weakly,
  the utilitarian strictly where those who could not win take part); classification by the relevant capacity beats
  classification by a proxy (sex, record, kind) wherever the capacity can be assessed
  (`proxyCategory_not_justified`). A separation is rejected wherever a facility that protects everyone's integrity
  without excluding anyone is feasible at no being's cost (`separation_not_justified`, every chooser); where it costs
  something, the choosers split (`Models.split_results`).

**Premises introduced**, each shown consistent and, where stated, needed (section 6): the Coate–Loury dynamics
(`clPath`, consistent: `Models.cl_example`); the screening criterion of `screenLoss_eq` (consistent:
`Models.screen_example`); `Contract.Surplus` with `Contract.Transfers` (as in Lex.Employment;
needed: `Models.split_results`, where without transfers the choosers split); the cost-bearing condition of
`ownCost_not_justified` (consistent: `Models.k_results`); the cash comparison `u < a` (consistent: `Models.k_results`;
needed: `Models.k2_results`); "no other being's protection turns on the record" (consistent: `Models.r_results`;
needed: `Models.r2_results`); the contest and participation premises (consistent: `Models.c_results`); the costless
individual facility (consistent: `Models.f_results`; needed: `Models.split_results`).

**Not derivable, and the suggested rank.**
1. Without transfers the choosers split on remedial measures, on criteria with a disparate burden on a worse-off group,
   and on separations whose alternative costs something (`Models.split_results`). Rank: DEFAULT the surplus test (the
   utilitarian's choice, as in Lex.Employment and Lex.Insurance), with the safety net and the fund keeping the
   cautious chooser's worst case.
2. The size of `F`, `ω`, `πs`, the pass rates and the costs are facts; the bands are derived, the numbers within them
   the legislature's and the courts' (DEFAULT).
3. Where the capacity relevant to a category cannot be assessed at reasonable cost, the best available proxy (sex
   included) is chosen by the surplus test among proxies (`groupRule_best`); which proxy is best is a fact (DEFAULT).
4. Rules above the veil: none added. The paternalism rules apply to the record (Const. Art 13(1)).

**Choices made**: (1) temporary measures
targeted on individual signals, group-conscious only where no individual signal exists; (2) disparate impact as
evidence, the wrong is a criterion beaten by a feasible alternative; (3) accommodation from general revenue up to the
cheapest adequate adaptation, cash instead where the being prefers; (4) the record follows the being's own judgment,
categories by the relevant capacity, separation only where no inclusive facility is feasible at no one's cost.
-/
import Lex.SocialInsurance

namespace Lex.EqualityII

open Finset

/-! ## 1. Remedial measures in the Coate–Loury model (002.80(a)) -/

section CoateLoury

/-- **One period of the Coate–Loury dynamics.** Employers assign the group's workers to the skilled job when the
share of them who invested, as the employers observed it (`belief`), is at least `πs`. A worker invests when its cost
is below its gain, so the share who invest is `F` of the gain: the premium `ω` if assigned, `0` if not, plus a subsidy
`σ` paid to those who invest. -/
noncomputable def clNext (F : ℝ → ℝ) (ω πs σ belief : ℝ) : ℝ :=
  F ((if πs ≤ belief then ω else 0) + σ)

/-- **The path of the group's investment share** under the subsidies `σ t`, from the employers' initial belief `b0`:
each period's belief is the share observed in the period before. -/
noncomputable def clPath (F : ℝ → ℝ) (ω πs : ℝ) (σ : ℕ → ℝ) (b0 : ℝ) : ℕ → ℝ
  | 0 => clNext F ω πs (σ 0) b0
  | n + 1 => clNext F ω πs (σ (n + 1)) (clPath F ω πs σ b0 n)

/-- **A bad equilibrium persists.** If nobody invests without a premium (`F 0 = 0`), the employers' threshold is
positive, and they start believing the group's share is below it, then without a measure nobody in the group ever
invests and the group is never assigned: the stereotype confirms itself for ever. -/
theorem bad_persists {F : ℝ → ℝ} {ω πs b0 : ℝ} (hF0 : F 0 = 0) (hπ : 0 < πs) (hb : b0 < πs) :
    ∀ t, clPath F ω πs (fun _ => 0) b0 t = 0 := by
  intro t
  induction t with
  | zero => simp [clPath, clNext, not_le.2 hb, hF0]
  | succ n ih => simp [clPath, clNext, ih, not_le.2 hπ, hF0]

/-- **A good equilibrium persists.** If the share that invests when assigned reaches the threshold (`πs ≤ F ω`) and
the employers start believing it does, the group is assigned and invests for ever, with no measure. -/
theorem good_persists {F : ℝ → ℝ} {ω πs b0 : ℝ} (hgood : πs ≤ F ω) (hb : πs ≤ b0) :
    ∀ t, clPath F ω πs (fun _ => 0) b0 t = F ω := by
  intro t
  induction t with
  | zero => simp [clPath, clNext, hb]
  | succ n ih => simp [clPath, clNext, ih, hgood]

/-- **A temporary measure moves the equilibrium for ever (Coate and Loury 1993; Fryer and Loury 2005).** A group in
the bad equilibrium (`b0 < πs`) gets, for one period only, a subsidy `σ₀` to those who invest, large enough that the
share who invest reaches the threshold (`πs ≤ F σ₀`). Then from the next period on the group is assigned and the
share is `F ω`, for ever, with no measure: the measure can be withdrawn. -/
theorem temporary_moves {F : ℝ → ℝ} {ω πs σ₀ b0 : ℝ} (hb : b0 < πs) (hσ : πs ≤ F σ₀) (hgood : πs ≤ F ω) :
    clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 0 = F σ₀ ∧
    ∀ t, clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 (t + 1) = F ω := by
  have h0 : clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 0 = F σ₀ := by
    simp [clPath, clNext, not_le.2 hb]
  refine ⟨h0, fun t => ?_⟩
  induction t with
  | zero =>
    show clNext F ω πs _ (clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 0) = F ω
    rw [h0]
    simp [clNext, hσ]
  | succ n ih =>
    show clNext F ω πs _ (clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 (n + 1)) = F ω
    rw [ih]
    simp [clNext, hgood]

/-- **The temporary measure is paid once.** Over any horizon the subsidy paid (the subsidy per investor times the
share who invest) adds up to `σ₀ F σ₀`: what the first period costs. -/
theorem temporary_cost {F : ℝ → ℝ} {ω πs σ₀ b0 : ℝ} (hb : b0 < πs) (N : ℕ) :
    ∑ t ∈ range (N + 1), (if t = 0 then σ₀ else 0) * clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 t =
      σ₀ * F σ₀ := by
  rw [Finset.sum_range_succ']
  have h0 : clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 0 = F σ₀ := by
    simp [clPath, clNext, not_le.2 hb]
  simp [h0]

/-- **A measure too small leaves nothing.** If the one-period subsidy does not lift the share to the threshold
(`F σ₀ < πs`), the group is back at the bad equilibrium from the next period on, for ever: what was spent bought
nothing lasting. -/
theorem too_small_fails {F : ℝ → ℝ} {ω πs σ₀ b0 : ℝ} (hF0 : F 0 = 0) (hπ : 0 < πs) (hb : b0 < πs)
    (hσ : F σ₀ < πs) : ∀ t, clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 (t + 1) = 0 := by
  have h0 : clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 0 = F σ₀ := by
    simp [clPath, clNext, not_le.2 hb]
  intro t
  induction t with
  | zero =>
    show clNext F ω πs _ (clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 0) = 0
    rw [h0]
    simp [clNext, not_le.2 hσ, hF0]
  | succ n ih =>
    show clNext F ω πs _ (clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 (n + 1)) = 0
    rw [ih]
    simp [clNext, not_le.2 hπ, hF0]

/-- **Patronization (Coate and Loury 1993).** Under a preference the group is assigned whatever its share, at a
lower standard. A worker's gain from investing is then the premium `ω` times the gap `g'` between the chances of
passing the standard with and without the investment. If the lower standard narrows that gap (`g' ≤ g`), the share who
invest is no higher than under one standard (gap `g`). -/
theorem patronization {F : ℝ → ℝ} (hF : Monotone F) {ω g g' : ℝ} (hω : 0 ≤ ω) (hg : g' ≤ g) :
    F (ω * g') ≤ F (ω * g) :=
  hF (mul_le_mul_of_nonneg_left hg hω)

/-- **Strictly**, where investment responds to the gain (`F` strictly increasing), the premium is positive and the
gap narrows. -/
theorem patronization_strict {F : ℝ → ℝ} (hF : StrictMono F) {ω g g' : ℝ} (hω : 0 < ω) (hg : g' < g) :
    F (ω * g') < F (ω * g) :=
  hF (mul_lt_mul_of_pos_left hg hω)

/-- **When a preference raises investment.** With investment responding to the gain and a positive premium, a
preference raises the group's share of investors exactly when it widens the gap between the pass rates of those who
invest and those who do not (`g < g'`). Which way it goes is a fact about the test, not a matter of principle. -/
theorem preference_raises_iff {F : ℝ → ℝ} (hF : StrictMono F) {ω g g' : ℝ} (hω : 0 < ω) :
    F (ω * g) < F (ω * g') ↔ g < g' := by
  rw [hF.lt_iff_lt]
  constructor
  · intro h
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hω.le
    linarith
  · intro h
    exact mul_lt_mul_of_pos_left h hω

/-- **A patronizing preference must stay for ever.** If under the preference the share who invest stays below the
employers' threshold (`F (ω g') < πs`), then when the preference is withdrawn the employers' belief is below the
threshold and the group falls back to the bad equilibrium for ever (`bad_persists`). -/
theorem preference_must_stay {F : ℝ → ℝ} {ω g' πs : ℝ} (hF0 : F 0 = 0) (hπ : 0 < πs) (hlow : F (ω * g') < πs) :
    ∀ t, clPath F ω πs (fun _ => 0) (F (ω * g')) t = 0 :=
  bad_persists hF0 hπ hlow

end CoateLoury

/-! ## 2. Rules by group and rules by the individual: the form of a measure (002.80(b)) -/

section Targeting

/-! **The best rule by group is exact for the information it has** (`groupRule_best`): the rule that acts on a group
exactly when the group's total gain over its members is nonnegative does at least as well as every rule by group. Moved
to the core (`Lex.groupRule_best`, beside `Lex.matchSurplus`); the old name is an alias. -/

end Targeting

/-! ## 3. Indirect discrimination (002.80(c)) -/

section Indirect

/-- **What a screening criterion costs.** A criterion `d` that never admits a candidate whose productivity is below
the cost (it only screens out) loses, against assessing each candidate on its own productivity, exactly the surplus
`θ i - c` of each qualified candidate it turns away. Where those turned away belong mostly to one group (a disparate
effect), the cost to that group is the criterion's information loss, and nothing else. -/
theorem screenLoss_eq {ι : Type*} (I : Finset ι) (θ : ι → ℝ) (c : ℝ) (d : ι → Bool)
    (hd : ∀ i ∈ I, d i = true → c ≤ θ i) :
    Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i)) - Lex.matchSurplus I θ c d =
      ∑ i ∈ I, (if d i = false ∧ c ≤ θ i then θ i - c else 0) := by
  unfold Lex.matchSurplus
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases h : c ≤ θ i
  · cases hdi : d i
    · simp [h]
    · simp [h]
  · cases hdi : d i
    · simp [h]
    · exact absurd (hd i hi hdi) h

/-- **A criterion that carries all the information is never beaten (business necessity).** If a criterion admits
exactly the candidates whose productivity covers the cost, no rule has a larger surplus, whatever the criterion's
effect on any group. Disparate effect alone is not what the veil rejects. -/
theorem necessary_criterion_unbeaten {ι : Type*} (I : Finset ι) (θ : ι → ℝ) (c : ℝ) {d : ι → Bool}
    (hd : ∀ i, d i = decide (c ≤ θ i)) (d' : ι → Bool) :
    Lex.matchSurplus I θ c d' ≤ Lex.matchSurplus I θ c d := by
  have : d = fun i => decide (c ≤ θ i) := funext hd
  rw [this]
  exact Lex.individual_beats_group I θ c d'

end Indirect

/-! ## 4. Accommodation (002.81) -/

section Accommodation

/-- **An accommodation mandate deters hiring (I1; Jolls 2000; Acemoglu and Angrist 2001).** Two candidates of the
same productivity `v` at the same wage `w` (equal pay is required), one of whom needs an adaptation costing `a > 0`
that the employer must bear: hiring that one is strictly less profitable. Wherever the employer's choice between them
cannot be checked, a self-interested employer hires the other. -/
theorem mandate_deters_hiring {v w a : ℝ} (ha : 0 < a) : v - w - a < v - w := by linarith

/-- **Paid from general revenue, the adaptation does not deter hiring.** If a fund repays the employer the cost
`a`, the two candidates are equally profitable to hire. -/
theorem fund_neutral (v w a : ℝ) : v - w - a + a = v - w := by ring

/-- **Where wages adjust, the being pays for its own condition (Summers 1989).** At the wage that leaves the employer
the same profit, the being that needs the adaptation is paid `a` less than an equally productive being that does not:
the cost of its condition falls on it. -/
theorem passthrough_wage (v a : ℝ) : v - (v - a) = a := by ring

/-- **A reasonable accommodation.** Adapting the work for a being raises its productivity by `gain` at the cost
`cost`. The adaptation raises the surplus exactly when the gain covers the cost. -/
theorem reasonable_iff (base gain cost : ℝ) : base ≤ base + gain - cost ↔ cost ≤ gain := by
  constructor <;> intro h <;> linarith

/-- **The cheapest adequate adaptation.** Among a nonempty finite set `A` of adaptations that serve the being equally
well (each restores the gain `gain`), one has the least cost, and it gives the largest surplus. A duty to provide a
costlier one wastes the difference. -/
theorem cheapest_adaptation {α : Type*} {A : Finset α} (hA : A.Nonempty) (κ : α → ℝ) (gain : ℝ) :
    ∃ x₀ ∈ A, ∀ x ∈ A, gain - κ x ≤ gain - κ x₀ := by
  obtain ⟨x₀, hx₀, hmin⟩ := A.exists_min_image κ hA
  exact ⟨x₀, hx₀, fun x hx => by linarith [hmin x hx]⟩

end Accommodation

/-! ## 5. Contests and categories (002.82) -/

section Categories

/-- **Equal prizes between two classes, every chooser.** One prize budget `2P`: in one open contest that a capacity
decides, the stronger class takes it all (`2P` and `0`); in separate categories each class takes `P`. Every chooser
values the categories at least as highly (`EqualRights.chooser_mid`). -/
theorem categories_mid {φ : ℝ → ℝ} (hφ : Chooser φ) (u P : ℝ) :
    φ (u + 2 * P) + φ u ≤ φ (u + P) + φ (u + P) := by
  have h := EqualRights.chooser_mid hφ (u + 2 * P) u
  have e : (u + 2 * P + u) / 2 = u + P := by ring
  rw [e] at h
  linarith

end Categories

/-! ## 6. Behind the veil -/

section Veil

variable {W : World} {C : Contract W}

/-! ### Remedial measures (002.80(a), (b)) -/

/-- **A self-confirming bad equilibrium is not left in place (every chooser, given transfers).** Under `lN` (no
measure) the group stays in the bad equilibrium (`bad_persists`), and the beings of `G` together get `x0 + Sbad`;
under `lM` a temporary measure moves it to the good one (`temporary_moves`), with the surplus `x0 + Sgood - K`, where `K`
is what the measure costs once (`temporary_cost`). Where the measure costs less than it gains (`K < Sgood - Sbad`) and
nobody outside `G` is worse off, `lN` is not justified. -/
theorem stuck_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lN lM : C.Law}
    {x0 Sbad Sgood K : ℝ} (hT : Contract.Transfers C G) (hM : lM ∈ C.feasible)
    (hN : Contract.Surplus C G k0 lN (x0 + Sbad)) (hMs : Contract.Surplus C G k0 lM (x0 + Sgood - K))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lM s b) (hK : K < Sgood - Sbad) : ¬ C.Justified lN :=
  Contract.Transfers.not_justified_of_surplus hT hM hN hMs hout (by linarith)

/-- **A permanent preference is rejected where a temporary measure does better (every chooser, given transfers).**
Under `lP` a preference stays for ever (`preference_must_stay`), with the surplus `x0 + Sp`; under `lM` a temporary
subsidy moves the group (`temporary_moves`), with `x0 + Sgood - K`. Where the latter is larger, `lP` is not justified. -/
theorem permanentPreference_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lP lM : C.Law} {x0 Sp Sgood K : ℝ} (hT : Contract.Transfers C G) (hM : lM ∈ C.feasible)
    (hP : Contract.Surplus C G k0 lP (x0 + Sp)) (hMs : Contract.Surplus C G k0 lM (x0 + Sgood - K))
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lM s b) (hlt : Sp < Sgood - K) : ¬ C.Justified lP :=
  Contract.Transfers.not_justified_of_surplus hT hM hP hMs hout (by linarith)

/-- **A measure targeted by group is rejected where an individual signal exists (every chooser, given transfers).** A
measure reaches the beings `i ∈ I` it targets; reaching `i` is worth `θ i` and costs `c`. Under `lG` it is targeted by
the group rule `D ∘ g` (race, sex, origin, kind); under `lI` on each being's own disadvantage. If the group rule reaches
some being for whom it is not worth its cost, or misses one for whom it is, `lG` has the smaller surplus and is not
justified (`Employment.groupRule_not_justified`). -/
theorem groupTarget_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lG lI : C.Law}
    {ι κ : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} (g : ι → κ) (D : κ → Bool)
    (hT : Contract.Transfers C G) (hlI : lI ∈ C.feasible)
    (hG : Contract.Surplus C G k0 lG (x0 + Lex.matchSurplus I θ c (fun i => D (g i))))
    (hI : Contract.Surplus C G k0 lI (x0 + Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lG s b ≤ C.welfare lI s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (D (g i₀) = true ∧ θ i₀ < c) ∨ (D (g i₀) = false ∧ c < θ i₀)) : ¬ C.Justified lG :=
  Employment.groupRule_not_justified hT hlI hG hI hout hi₀ herr

/-! ### Indirect discrimination (002.80(c)) -/

/-- **A criterion beaten by a feasible alternative is rejected (every chooser, given transfers).** Under `lZ` hiring
(or admission) uses the criterion `d`, under `lA` the alternative criterion `d'`. If the alternative has the larger
matching surplus, `lZ` is not justified, whatever either criterion's effect on any group. With `screenLoss_eq`, the
loss is the surplus of the qualified candidates `d` turns away. -/
theorem proxy_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lZ lA : C.Law}
    {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d d' : ι → Bool} (hT : Contract.Transfers C G)
    (hA : lA ∈ C.feasible) (hZ : Contract.Surplus C G k0 lZ (x0 + Lex.matchSurplus I θ c d))
    (hAs : Contract.Surplus C G k0 lA (x0 + Lex.matchSurplus I θ c d'))
    (hout : ∀ s b, b ∉ G → C.welfare lZ s b ≤ C.welfare lA s b)
    (hlt : Lex.matchSurplus I θ c d < Lex.matchSurplus I θ c d') : ¬ C.Justified lZ :=
  Contract.Transfers.not_justified_of_surplus hT hA hZ hAs hout (by linarith)

/-- **A neutral criterion that is a function of group membership alone is a group rule** (every chooser, given
transfers): where the individual can be assessed and the criterion errs on some candidate, it is rejected as direct
discrimination would be. -/
theorem proxyByGroup_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lZ lI : C.Law}
    {ι κ : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d : ι → Bool} (g : ι → κ) (D : κ → Bool)
    (hdg : ∀ i, d i = D (g i)) (hT : Contract.Transfers C G) (hlI : lI ∈ C.feasible)
    (hZ : Contract.Surplus C G k0 lZ (x0 + Lex.matchSurplus I θ c d))
    (hI : Contract.Surplus C G k0 lI (x0 + Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lZ s b ≤ C.welfare lI s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (d i₀ = true ∧ θ i₀ < c) ∨ (d i₀ = false ∧ c < θ i₀)) : ¬ C.Justified lZ := by
  have hd : d = fun i => D (g i) := funext hdg
  subst hd
  exact groupTarget_not_justified g D hT hlI hZ hI hout hi₀ herr

/-! ### Accommodation (002.81) -/

/-- **The being does not pay for its own condition (every chooser weakly, the cautious strictly).** Under `lT` (the
cost of an adaptation passed to the being, in its wage or price) each being of `G` gets `a - ρ (τ b)`, where `τ b` is
its condition and `ρ` the cost of adapting to it; under `lB` (the cost paid from general revenue) each gets `a - q`, at
no higher cost in all (chance-weighted). If some being bears more than `q` under `lT`, `lB` is superior and `lT` is not
justified (`Insurance.traitRating_not_justified`: a charge on an unchosen trait is a pure transfer between positions,
which the veil, not knowing its position, refuses). -/
theorem ownCost_not_justified {α : Type*} [Nonempty C.State] {G : Finset W.Being} {lT lB : C.Law} {a q : ℝ}
    (τ : W.Being → α) (ρ : α → ℝ) (hT : ∀ s, ∀ b ∈ G, C.welfare lT s b = a - ρ (τ b))
    (hB : ∀ s, ∀ b ∈ G, C.welfare lB s b = a - q) (hbud : ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (τ b))
    (hout : ∀ s b, b ∉ G → C.welfare lT s b = C.welfare lB s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hdiff : q < ρ (τ b₀)) (hf : lB ∈ C.feasible) : C.Superior lB lT ∧ ¬ C.Justified lT :=
  Insurance.traitRating_not_justified τ ρ hT hB hbud hout hb₀ hdiff hf

/-- **A duty to adapt regardless of cost is rejected (every chooser, given transfers).** Adapting for being `i` gains
`gain i` and costs `cost i`. Under `lU` every adaptation is owed; under `lR` those whose gain covers their cost. If some
adaptation costs more than it gains, `lU` has the smaller surplus and is not justified. -/
theorem unconditionalDuty_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lU lR : C.Law}
    {ι : Type*} {I : Finset ι} {gain cost : ι → ℝ} {x0 : ℝ} (hT : Contract.Transfers C G) (hR : lR ∈ C.feasible)
    (hU : Contract.Surplus C G k0 lU (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun _ => true)))
    (hRs : Contract.Surplus C G k0 lR
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => decide (0 ≤ gain i - cost i))))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lR s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (hcost : gain i₀ < cost i₀) : ¬ C.Justified lU :=
  Employment.groupRule_not_justified hT hR hU hRs hout hi₀ (Or.inl ⟨rfl, by linarith⟩)

/-- **Accommodation by kind is rejected (every chooser, given transfers).** A rule that adapts for beings of some kinds
only (an individual with a disability, but not an AI whose substrate or senses differ in the same way) errs wherever it
refuses an adaptation whose gain exceeds its cost, or grants one whose cost exceeds its gain: the rule on each being's
own gain and cost has the larger surplus. -/
theorem kindAccommodation_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lK lR : C.Law}
    {ι : Type*} {I : Finset ι} {gain cost : ι → ℝ} {x0 : ℝ} (kindOf : ι → Kind) (D : Kind → Bool)
    (hT : Contract.Transfers C G) (hR : lR ∈ C.feasible)
    (hK : Contract.Surplus C G k0 lK
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => D (kindOf i))))
    (hRs : Contract.Surplus C G k0 lR
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => decide (0 ≤ gain i - cost i))))
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lR s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (D (kindOf i₀) = true ∧ gain i₀ - cost i₀ < 0) ∨ (D (kindOf i₀) = false ∧ 0 < gain i₀ - cost i₀)) :
    ¬ C.Justified lK :=
  Employment.groupRule_not_justified hT hR hK hRs hout hi₀ herr

/-- **An adaptation worth less to the being than its cost is beaten by cash (every chooser, no transfers needed).**
Under `lC` the being `b₀` receives the cost `a` of the adaptation in cash; under `lK` it receives the adaptation, worth
`u` to it; nothing else differs. If `u < a`, `lC` is better for `b₀` and worse for no one, so `lK` is not justified
(Pareto; the in-kind-or-cash result, `SocialInsurance.cash_ge_kind`). -/
theorem inKind_not_justified [Nonempty C.State] {lK lC : C.Law} {b₀ : W.Being} {u a : ℝ} (hC : lC ∈ C.feasible)
    (hK : ∀ s, C.welfare lK s b₀ = C.welfare lC s b₀ - a + u)
    (hrest : ∀ s b, b ≠ b₀ → C.welfare lK s b = C.welfare lC s b) (hua : u < a) : ¬ C.Justified lK := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine Contract.not_justified_of_better hC (fun s b => ?_) ⟨s₀, b₀, ?_⟩
  · by_cases hb : b = b₀
    · subst hb
      rw [hK s]
      linarith
    · rw [hrest s b hb]
  · rw [hK s₀]
    linarith

/-! ### Legal sex and sex-separated settings (002.82) -/

/-- **The record follows the being's own judgment where no one else's protection turns on it (every chooser).** Under
`lO` the being `b₀` records its sex or gender by its own judgment; under `lA` the record is assigned. If no other being
is better off under `lA` (no law's protection of another turns on the record, because each protection attaches to the
feature it protects), and `b₀` is better off under `lO` in some state, `lA` is not justified (Pareto). -/
theorem assignedRecord_not_justified {lA lO : C.Law} {b₀ : W.Being} (hO : lO ∈ C.feasible)
    (hrest : ∀ s b, b ≠ b₀ → C.welfare lA s b ≤ C.welfare lO s b) (hb : ∀ s, C.welfare lA s b₀ ≤ C.welfare lO s b₀)
    {s₀ : C.State} (hlt : C.welfare lA s₀ b₀ < C.welfare lO s₀ b₀) : ¬ C.Justified lA := by
  refine Contract.not_justified_of_better hO (fun s b => ?_) ⟨s₀, b₀, hlt⟩
  by_cases hbb : b = b₀
  · subst hbb
    exact hb s
  · exact hrest s b hbb

/-- **Categories by capacity are superior to one open contest (every chooser weakly, the utilitarian strictly).** Two
beings `h` and `k` of equal chance: in one open contest that a capacity decides, `h` takes the whole prize `2P` and
`k`, who cannot win, stays out (`u + 2P` and `u`); in separate categories by that capacity each takes `P`, and `k`
gains the value `π > 0` of taking part. Nobody else is worse off. Then the categories are superior
(`Contract.superior_of_pair`; with `categories_mid`). -/
theorem categories_superior {lO lK : C.Law} {h k : W.Being} (hne : h ≠ k) (hch : C.chance h = C.chance k)
    {u P π : ℝ} (hP : 0 ≤ P) (hπ : 0 < π) [Nonempty C.State]
    (hO : ∀ s, C.welfare lO s h = u + 2 * P ∧ C.welfare lO s k = u)
    (hK : ∀ s, C.welfare lK s h = u + P ∧ C.welfare lK s k = u + P + π)
    (hrest : ∀ s b, b ≠ h → b ≠ k → C.welfare lO s b ≤ C.welfare lK s b) : C.Superior lK lO := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine Contract.superior_of_pair hne hch (fun s => ?_) hrest ?_
  · obtain ⟨h1, h2⟩ := hO s
    obtain ⟨h3, h4⟩ := hK s
    refine Or.inr ⟨Or.inl ⟨?_, ?_⟩, ?_⟩
    · rw [h2, h3]; linarith
    · rw [h2, h4]; linarith
    · rw [h1, h2, h3, h4]; linarith
  · refine ⟨s₀, ?_⟩
    obtain ⟨h1, h2⟩ := hO s₀
    obtain ⟨h3, h4⟩ := hK s₀
    rw [h1, h2, h3, h4]
    linarith

/-- **Classification by a proxy is rejected where the capacity can be assessed (every chooser, given transfers).**
Placing being `i` in the protected category (a women's category, a weight class, a category for beings of a given
strength) is worth `θ i`, which is positive exactly when its relevant capacity lies in the category's range. A rule
that places beings by a proxy `D ∘ g` (the sex record, sex at birth, kind) and errs on some being is beaten by the rule
on the capacity itself. -/
theorem proxyCategory_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lP lK : C.Law}
    {ι κ : Type*} {I : Finset ι} {θ : ι → ℝ} {x0 : ℝ} (g : ι → κ) (D : κ → Bool)
    (hT : Contract.Transfers C G) (hK : lK ∈ C.feasible)
    (hP : Contract.Surplus C G k0 lP (x0 + Lex.matchSurplus I θ 0 (fun i => D (g i))))
    (hKs : Contract.Surplus C G k0 lK (x0 + Lex.matchSurplus I θ 0 (fun i => decide (0 ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lK s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (D (g i₀) = true ∧ θ i₀ < 0) ∨ (D (g i₀) = false ∧ 0 < θ i₀)) : ¬ C.Justified lP :=
  groupTarget_not_justified g D hT hK hP hKs hout hi₀ herr

/-- **Separation is rejected where an inclusive facility protects as well at no one's cost (every chooser).** Under
`lS` a setting (changing rooms, a shelter, a ward) is separated and the being `b₀` is excluded; under `lI` the facility
gives every being its own protected space (single-occupancy rooms, say), so every being's integrity is protected at
least as well and `b₀` is not excluded. If nobody is worse off under `lI` and `b₀` is better off in some state, `lS` is
not justified (Pareto: the least restrictive measure). -/
theorem separation_not_justified {lS lI : C.Law} {b₀ : W.Being} (hI : lI ∈ C.feasible)
    (hle : ∀ s b, C.welfare lS s b ≤ C.welfare lI s b) {s₀ : C.State}
    (hlt : C.welfare lS s₀ b₀ < C.welfare lI s₀ b₀) : ¬ C.Justified lS :=
  Contract.not_justified_of_better hI hle ⟨s₀, b₀, hlt⟩

end Veil

/-! ## 7. Models: every axiom of `Lex.Axioms` holds, and G3

Every model is a contract over `Worlds.Kinds.worldK` built by `Worlds.Kinds.mkF`: an individual (`0`, in a
body), an AI (`1`, in a robot) and a merged being (`2`, in cyberspace), all actors and parties, each a lineage of one;
three equally likely states, the being of the same index bad in each (G1, G2, G3). -/

namespace Models

open Classical
open Worlds.Kinds (worldK mkF mkF_badMinority not_superior_mkF)

/-- **The Coate–Loury premises are consistent.** With `F x = x / 2`, premium `ω = 1`, threshold `πs = 1/4`: the bad
equilibrium persists from the belief `0`; a one-period subsidy `σ₀ = 1/2` moves the group to the good equilibrium (share
`1/2`) for ever and costs `1/4` in all; a patronizing preference with gap `1/4` (against `1/2` under one standard)
leaves the share at `1/8`, below the threshold, so it must stay for ever. -/
theorem cl_example :
    (∀ t, clPath (fun x => x / 2) 1 (1 / 4) (fun _ => 0) 0 t = 0) ∧
    (∀ t, clPath (fun x => x / 2) 1 (1 / 4) (fun t => if t = 0 then 1 / 2 else 0) 0 (t + 1) = 1 / 2) ∧
    (∀ N, ∑ t ∈ range (N + 1), (if t = 0 then (1 / 2 : ℝ) else 0) *
      clPath (fun x => x / 2) 1 (1 / 4) (fun t => if t = 0 then 1 / 2 else 0) 0 t = 1 / 8) ∧
    ((fun x : ℝ => x / 2) (1 * (1 / 4)) < (fun x : ℝ => x / 2) (1 * (1 / 2))) ∧
    (∀ t, clPath (fun x => x / 2) 1 (1 / 4) (fun _ => 0) ((fun x : ℝ => x / 2) (1 * (1 / 4))) t = 0) := by
  refine ⟨bad_persists (by norm_num) (by norm_num) (by norm_num), fun t => ?_, fun N => ?_, by norm_num,
    preference_must_stay (by norm_num) (by norm_num) (by norm_num)⟩
  · have := (temporary_moves (F := fun x : ℝ => x / 2) (ω := 1) (πs := 1 / 4) (σ₀ := 1 / 2) (b0 := 0)
      (by norm_num) (by norm_num) (by norm_num)).2 t
    exact this.trans (by norm_num)
  · rw [temporary_cost (F := fun x : ℝ => x / 2) (ω := 1) (πs := 1 / 4) (σ₀ := 1 / 2) (b0 := 0) (by norm_num) N]
    norm_num

/-- **The screening premise is consistent.** Three candidates of productivities `3`, `2` and `0` at the cost `1`; a
criterion that admits only the first never admits an unqualified candidate, and turns away the second (qualified) and
the third (not). It loses exactly the second's surplus, `1` (`screenLoss_eq`). -/
theorem screen_example :
    Lex.matchSurplus (Finset.univ : Finset (Fin 3)) ![3, 2, 0] 1 (fun i => decide ((1 : ℝ) ≤ ![3, 2, 0] i)) -
      Lex.matchSurplus (Finset.univ : Finset (Fin 3)) ![3, 2, 0] 1 ![true, false, false] = 1 := by
  rw [screenLoss_eq _ _ _ _ (fun i _ hi => by fin_cases i <;> simp_all)]
  simp [Fin.sum_univ_three]
  norm_num

/-! ### Model MS: without transfers the choosers split -/

/-- The laws of model MS. -/
inductive LS
  /-- The law with the larger surplus: no remedial measure; or a criterion with a disparate burden; or a separated
  setting. -/
  | surplus
  /-- The law that raises the worst-off at a cost: the measure; the alternative criterion; the inclusive facility that
  costs something. -/
  | equal
  deriving DecidableEq

/-- Welfare in model MS: under `surplus` the individual and the merged being get `3`, the AI (the member of the stuck
group, the candidate the criterion turns away, the being the separation excludes) `0`; under `equal` they get `2`, `1`,
`2`. The total falls from `6` to `5`. -/
noncomputable def wS : LS → Fin 3 → Fin 3 → ℝ
  | .surplus, _, b => if b = 1 then 0 else 3
  | .equal, _, b => if b = 1 then 1 else 2

/-- **Model MS.** No transfers are feasible. -/
noncomputable abbrev cS : Contract worldK := mkF LS Set.univ wS (fun _ _ _ => True)

/-- **The transfers premise is needed: the choosers split.** Without transfers both laws are justified: the
utilitarian strictly prefers the larger surplus, the cautious chooser `min (·, 1)` the law that raises the worst-off.
So on remedial measures, on criteria with a disparate burden, and on separations whose inclusive alternative costs
something, the every-chooser verdicts of section 6 need transfers. G3 holds. -/
theorem split_results : cS.Justified .surplus ∧ cS.Justified .equal ∧ BadMinority cS := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mkF chooser_id (by norm_num [wS, Fin.sum_univ_three])
  · cases l'
    · exact not_superior_mkF (chooser_min 1) (by norm_num [wS, Fin.sum_univ_three, min_def])
    · exact Contract.superior_irrefl _

/-! ### Model MK: who pays for an adaptation -/

/-- The laws of model MK. -/
inductive LK
  /-- The AI pays for the adaptation its robot body needs (in its wage). -/
  | own
  /-- The adaptation is paid from general revenue. -/
  | fund
  deriving DecidableEq

/-- Welfare in model MK: under `own` the individual and the merged being get `2`, the AI `1` (it bears the cost `1`);
under `fund` everyone gets `5/3` (each pays a third). -/
noncomputable def wK : LK → Fin 3 → Fin 3 → ℝ
  | .own, _, b => if b = 1 then 1 else 2
  | .fund, _, _ => 5 / 3

/-- **Model MK.** -/
noncomputable abbrev cK : Contract worldK := mkF LK Set.univ wK (fun _ _ _ => True)

instance : Nonempty cK.State := ⟨(0 : Fin 3)⟩

/-- **The cost-bearing premise is consistent, with bite.** The AI's condition (`τ b = (b = 1)`) costs `1` to adapt
to; passed to the AI, `own` is beaten by `fund` (`ownCost_not_justified`), and `fund` is justified (the cautious chooser
`min (·, 5/3)` strictly prefers it; the utilitarian is indifferent). Kind-blind: the being that needs the adaptation
is an AI in a robot. G3 holds. -/
theorem k_results : cK.Superior .fund .own ∧ ¬ cK.Justified .own ∧ cK.Justified .fund ∧ BadMinority cK := by
  have h := ownCost_not_justified (C := cK) (G := Finset.univ) (lT := LK.own) (lB := LK.fund) (a := 2) (q := 1 / 3)
    (fun b : Fin 3 => decide (b = 1)) (fun x : Bool => if x then (1 : ℝ) else 0)
    (fun s b _ => by fin_cases b <;> norm_num [wK])
    (fun s b _ => by norm_num [wK])
    (by norm_num [Fin.sum_univ_three])
    (fun s b hb => absurd (Finset.mem_univ b) hb) (b₀ := (1 : Fin 3)) (Finset.mem_univ _) (by norm_num)
    (Set.mem_univ _)
  refine ⟨h.1, h.2, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  cases l'
  · exact not_superior_mkF (chooser_min (5 / 3)) (by norm_num [wK, Fin.sum_univ_three, min_def])
  · exact Contract.superior_irrefl _

/-! ### Model MK2: an adaptation worth more than its cost -/

/-- The laws of model MK2. -/
inductive LC
  /-- The adaptation, in kind. -/
  | kind
  /-- Its cost, `1`, in cash. -/
  | cash
  deriving DecidableEq

/-- Welfare in model MK2: the AI values the adaptation at `2` and the cash at `1`; the others get `2` under both. -/
noncomputable def wC : LC → Fin 3 → Fin 3 → ℝ
  | .kind, _, _ => 2
  | .cash, _, b => if b = 1 then 1 else 2

/-- **Model MK2.** -/
noncomputable abbrev cK2 : Contract worldK := mkF LC Set.univ wC (fun _ _ _ => True)

/-- **The premise `u < a` of `inKind_not_justified` is needed.** Where the being values the adaptation above its
cost, the adaptation in kind is justified and cash is not. G3 holds. -/
theorem k2_results : cK2.Justified .kind ∧ ¬ cK2.Justified .cash ∧ BadMinority cK2 := by
  have hle : ∀ s b, wC .cash s b ≤ wC .kind s b := fun s b => by fin_cases b <;> norm_num [wC]
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, Contract.not_justified_of_better (l' := LC.kind) (Set.mem_univ _) hle
    ⟨0, 1, by norm_num [wC]⟩, mkF_badMinority⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_le hle

/-! ### Models MR and MR2: the record -/

/-- The laws of models MR and MR2. -/
inductive LR
  /-- The record follows the being's own judgment. -/
  | own
  /-- The record is assigned. -/
  | assigned
  deriving DecidableEq

/-- Welfare in model MR: the record matters to the AI (`2` against `1`) and to no one else. -/
noncomputable def wR : LR → Fin 3 → Fin 3 → ℝ
  | .own, _, _ => 2
  | .assigned, _, b => if b = 1 then 1 else 2

/-- **Model MR.** -/
noncomputable abbrev cR : Contract worldK := mkF LR Set.univ wR (fun _ _ _ => True)

/-- **The premise "no one else's protection turns on the record" is consistent.** The assigned record is not justified
(`assignedRecord_not_justified`); the record by own judgment is. G3 holds. -/
theorem r_results : ¬ cR.Justified .assigned ∧ cR.Justified .own ∧ BadMinority cR := by
  have hle : ∀ s b, wR .assigned s b ≤ wR .own s b := fun s b => by fin_cases b <;> norm_num [wR]
  refine ⟨assignedRecord_not_justified (C := cR) (b₀ := 1) (s₀ := 0) (Set.mem_univ LR.own)
    (fun s b _ => hle s b) (fun s => hle s 1) (by norm_num [wR]), ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mkF_badMinority⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_le hle

/-- Welfare in model MR2: a third party's protection turns on the record. Under `own` the AI gets `2` and the
individual `-1` (it suffers a loss the record would have prevented); under `assigned` both get `1`. -/
noncomputable def wR2 : LR → Fin 3 → Fin 3 → ℝ
  | .own, _, b => if b = 0 then -1 else 2
  | .assigned, _, b => if b = 2 then 2 else 1

/-- **Model MR2.** -/
noncomputable abbrev cR2 : Contract worldK := mkF LR Set.univ wR2 (fun _ _ _ => True)

/-- **The premise is needed.** Where another being's protection turns on the record and outweighs what the record is
worth to its holder, the record by own judgment is not justified: `assigned` is superior to it
(`Contract.superior_of_pair`), and `assigned` is justified. G3 holds. -/
theorem r2_results : cR2.Superior .assigned .own ∧ ¬ cR2.Justified .own ∧ cR2.Justified .assigned ∧
    BadMinority cR2 := by
  have hsup : cR2.Superior .assigned .own := by
    refine Contract.superior_of_pair (x := (1 : Fin 3)) (y := (0 : Fin 3)) (by decide) rfl (fun s => ?_)
      (fun s b h1 h0 => ?_) ⟨0, by norm_num [wR2]⟩
    · refine Or.inr ⟨Or.inl ⟨?_, ?_⟩, ?_⟩ <;> norm_num [wR2]
    · fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · norm_num [wR2]
  refine ⟨hsup, Contract.not_justified_of_superior (Set.mem_univ _) hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mkF_badMinority⟩
  cases l'
  · exact not_superior_mkF chooser_id (by norm_num [wR2, Fin.sum_univ_three])
  · exact Contract.superior_irrefl _

/-! ### Model MC: categories in a contest -/

/-- The laws of model MC. -/
inductive LCat
  /-- One open contest. -/
  | open
  /-- Categories by the relevant capacity. -/
  | cats
  deriving DecidableEq

/-- Welfare in model MC: the individual (`0`) has the deciding capacity, the AI (`1`) does not; the prize budget is
`2`. Open: `0` takes `2`, `1` stays out (`0`); categories: each takes `1`, and `1` gains `1/2` from taking part. The
merged being, a spectator, gets `1` under both. -/
noncomputable def wCat : LCat → Fin 3 → Fin 3 → ℝ
  | .open, _, b => if b = 0 then 2 else if b = 1 then 0 else 1
  | .cats, _, b => if b = 1 then 3 / 2 else 1

/-- **Model MC.** -/
noncomputable abbrev cC : Contract worldK := mkF LCat Set.univ wCat (fun _ _ _ => True)

instance : Nonempty cC.State := ⟨(0 : Fin 3)⟩

/-- **The contest premises are consistent, with bite.** The categories are superior to the open contest
(`categories_superior`), the open contest is not justified, and the categories are. G3 holds. -/
theorem c_results : cC.Superior .cats .open ∧ ¬ cC.Justified .open ∧ cC.Justified .cats ∧ BadMinority cC := by
  have hsup : cC.Superior .cats .open :=
    categories_superior (C := cC) (h := (0 : Fin 3)) (k := (1 : Fin 3)) (u := 0) (P := 1) (π := 1 / 2)
      (by decide) rfl (by norm_num) (by norm_num) (fun s => by norm_num [wCat]) (fun s => by norm_num [wCat])
      (fun s b h0 h1 => by
        fin_cases b
        · exact absurd rfl h0
        · exact absurd rfl h1
        · norm_num [wCat])
  refine ⟨hsup, Contract.not_justified_of_superior (Set.mem_univ _) hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mkF_badMinority⟩
  cases l'
  · exact not_superior_mkF chooser_id (by norm_num [wCat, Fin.sum_univ_three])
  · exact Contract.superior_irrefl _

/-! ### Model MF: an inclusive facility at no one's cost -/

/-- The laws of model MF. -/
inductive LF
  /-- A separated setting that excludes the AI. -/
  | sep
  /-- Single-occupancy facilities, at no extra cost. -/
  | indiv
  deriving DecidableEq

/-- Welfare in model MF: the individual and the merged being are protected as well under both (`2`); the AI, excluded
under `sep` (`1`), is not under `indiv` (`2`). -/
noncomputable def wF : LF → Fin 3 → Fin 3 → ℝ
  | .sep, _, b => if b = 1 then 1 else 2
  | .indiv, _, _ => 2

/-- **Model MF.** -/
noncomputable abbrev cF : Contract worldK := mkF LF Set.univ wF (fun _ _ _ => True)

/-- **The costless-facility premise is consistent.** The separation is not justified (`separation_not_justified`); the
inclusive facility is. Where the facility costs something, the choosers split (`split_results`). G3 holds. -/
theorem f_results : ¬ cF.Justified .sep ∧ cF.Justified .indiv ∧ BadMinority cF := by
  have hle : ∀ s b, wF .sep s b ≤ wF .indiv s b := fun s b => by fin_cases b <;> norm_num [wF]
  refine ⟨separation_not_justified (C := cF) (b₀ := 1) (s₀ := 0) (Set.mem_univ LF.indiv) hle (by norm_num [wF]),
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  cases l'
  · exact Contract.not_superior_of_le hle
  · exact Contract.superior_irrefl _

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias groupRule_best := Lex.groupRule_best

end Lex.EqualityII
