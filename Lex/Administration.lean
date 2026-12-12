/-
Lex.Administration: liability of the polity for honest error and wrongful acts (compensation from general revenue,
the office's Hand rule), compensation for wrongful conviction and detention and the standard of proof, access to the
records of offices and reasons for their acts, standing for review, the standard of review (deference by error and
capture rates), the civil service (budgets set by another office, merit and tenure against patronage, neutrality),
procurement by auction against discretion, licensing against certification, and public production against
contracting out. Moved to other modules: `ErrorComp` and its verdicts, `mass_le_of_imp`, `mass_sub_undetected`, `finalErr`,
`finalErr_mono` and `capture_eq` to `Lex.Courts` (beside `Courts.Transfer` and `Courts.dependence_rate`);
`chanceOf_bad` to the core (`Contract.chanceOf_bad`); the two-law model helpers (`Models.M` and its lemmas) to
`Lex.Worlds` (`Worlds.Two3`). The old names remain as deprecated aliases at the end of this file.

Imports: Lex.Policing (which brings Lex.Defences, Lex.CriminalProcedure, Lex.ThreeActors, Lex.Courts, Lex.Checks,
Lex.DueProcess, Lex.MarketFailures, Lex.Worlds), Lex.Property, Lex.PublicDebt (which brings
Lex.CostBenefit, Lex.Elections, Lex.Organs, Lex.Insolvency), Lex.Litigation. Lex.Accountability is cited,
not imported.

Articles: 002.26, 002.27, 002.55, 003.02, 003.19, 003.33, 006.21, 006.22, 006.56. "Every chooser" means every
increasing concave valuation (Rawls and Harsanyi at once); where a result holds for fewer it says so. "Clean" means
hypotheses on real numbers, no veil (premise I where an actor's conduct is used).

WHAT IS DERIVED
1. Liability of the polity for honest error (002.26 (a), 003.02, 003.33). `ErrorComp`: an office errs honestly
   against some beings; under the compensating law a being whose loss a later decision establishes is paid at most its
   loss, from general revenue. It is a transfer of `Lex.Courts` (`ErrorComp.toTransfer`; compensation within the loss
   keeps the wronged at or below the level `t`). Compensation is superior to none, every chooser weakly and the chooser
   `min (·) t` strictly, even where the utilitarian is indifferent (`ErrorComp.superior`; `uncompensated_not_justified`;
   exact: `ErrorComp.prefers_iff`; `relief_eq`). Bounded by the loss (otherwise it pays a being to be wronged,
   `overcompensation_invites`; `bounded_no_gain`) and paid only on a finding of error (otherwise claims without error
   pay, `pay_on_claim_invites`; `pay_on_finding_deters`). Wrongful acts: personal liability alone leaves the wronged
   short where the official cannot pay (`personal_liability_shortfall`), so the polity pays first, with recourse.
2. The office's Hand rule (002.26 (b); clean). An office that weighs an act's value at the share `α` its budget
   reflects takes exactly the acts worth more than their harm, for every act, iff its budget bears the share `σ = α` of
   the compensation (`office_efficient_iff`, from the takings condition `Property.compensation_efficient_iff`); more
   over-deters useful acts (`overdeter_of_gt`), less under-deters (`underdeter_of_lt`); with `σ = α` the office's
   objective is the public's, scaled, so its acts and its care are efficient (`office_objective_eq`,
   `office_choice_efficient`).
3. Wrongful conviction and the standard of proof (003.33). Compensation from payers no worse off than the innocent
   convicted never raises any chooser's threshold of proof (`compThr_le`, every chooser), leaves the utilitarian's
   (the code's `t*`, Courts K15) unchanged (`compThr_id`), and lowers a cautious chooser's to that of a smaller sanction
   (`compThr_min`); with poorer payers it can raise it (`compThr_needed`). Compensation does not license a lower
   standard of proof.
4. Access to records and reasons (002.27). Disclosure of acts and documents, as a reform under which a wrong goes ahead
   only where undetected, is superior where publishing costs less than the harm detection prevents
   (`disclosure_superior`, with `mass_le_of_imp`, `mass_sub_undetected`); where the cost, counting the privacy loss of
   the being whose data the record holds or a security interest, exceeds it, it is not (`privacy_exception`), and
   secrecy is justified (`secrecy_justified`). Reasons raise the value of review, `e r − (1 − e) e'`
   (`reasons_raise_review`, strictly `reasons_raise_review_strict`), and a duty to give them is superior where worth its
   cost (`reasons_superior`).
5. Standing for review (Courts K18, "who may bring a case"). A being the act does not affect sues only from malice
   (`unaffected_good_no_suit`, I and G); the affected sue where their stake exceeds their cost (`affected_sues`); a
   diffuse harm is brought by no one affected (`diffuse_no_suit`) but by an association or trustee
   (`association_sues`). Popular standing is not justified where the affected and their associations bring every suit
   worth bringing (`popular_standing_not_justified`, every chooser).
6. The standard of review (003.19). A body bad or captured with chance `p` and otherwise erring with chance `e` decides
   wrongly with chance `finalErr p e` (monotone, `finalErr_mono`); capture is dependence (`capture_eq`). Deference where
   the agency is both more expert and less captured (`deference_of_le`); deference needs expertise
   (`deference_needs_expertise`); on the law, the contract and the scope of the office's own power the court decides
   afresh (`own_power_de_novo`: the agency has a stake there, G2 gives both the same chance of being bad). In the
   contract: de novo review superior where worth its cost (`de_novo_superior`), deference kept where not
   (`deference_kept`).
7. The civil service (002.55). Niskanen (clean): a bureau's all-or-nothing offer is accepted only up to twice the
   efficient output (`niskanen_feasible_le`), the budget-maximizing bureau supplies exactly that in the
   budget-constrained case (`niskanen_budget_max`), with the whole surplus gone (`niskanen_surplus_zero`, `niskanen`);
   in the demand-constrained case it still oversupplies (`niskanen_demand`); every inefficient output loses
   `b (q − q*)²/2` (`nSurplus_gap`, `nSurplus_lt`). In the contract, budgets set by the bureau are not justified, given
   transfers (`bureau_budget_not_justified`). Merit is no worse than patronage (`merit_le_patronage`); a patronage
   appointee does not decide on the merits (`dependent_official`), a neutral official with tenure does
   (`neutral_official_on_merits`); patronage adds dependence to error (`patronage_rate_ge`); merit with tenure is
   superior where worth its cost (`merit_superior`).
8. Procurement (006.21). The second-price procurement auction: bidding one's cost is dominant (`vickrey_truthful`),
   never loses money (`vickrey_rational`), and the lowest-cost supplier wins (`vickrey_winner`). Myerson's revenue
   equivalence in the case of two suppliers with uniform costs: the first-price bid `(1 + c)/2` is a symmetric
   equilibrium (`first_price_best`) and each supplier expects the same payment in both auctions
   (`revenue_equivalence`). Under G, rules fixed in advance beat discretion where they cost less than the expected sale
   of the contract by a bad official (`rules_superior`, `rules_prefers`; read as `PublicDebt.Audit`, `chanceOf_bad`),
   and discretion is kept where quality cannot be specified (`discretion_kept`).
9. Licensing against certification (006.22). An informed buyer is never better off under licensing
   (`certification_ge`; strictly iff it wants the low-quality service, `certification_gt_iff`); licensing is better only
   by third-party harm (`licensing_better_iff_harm`, Shapiro) or for buyers who cannot use the information
   (`uninformed_licensing_iff`, Leland); a board controlled by incumbents admits the monopoly number
   (`board_restricts`). In the contract: under premise `Informed`, certification is superior and licensing not
   justified (`Informed.superior`, `Informed.licensing_not_justified`).
10. Public production against contracting out (006.56; Hart, Shleifer and Vishny 1997; clean). The contractor cuts cost
   to `σ` (`contractor_choice`), the employee to `λ σ` (`employee_choice`), the efficient level is `σ − θ`
   (`efficient_choice`); the gap is `(1 − λ) σ (θ − (1 − λ) σ / 2)` (`hsv_gap`), so public provision is better exactly
   when `θ > (1 − λ) σ / 2` (`public_better_iff`); the contractor over-cuts (`contractor_overcuts`); where quality is
   contractible, contracting out is efficient (`contractible_private_best`). In the contract, given transfers:
   `contracting_out_not_justified`, `public_not_justified_of_contractible`.

PREMISES, EACH CONSISTENT AND NEEDED (models of §11: three persons of any kinds but animals, one bad person per
state, G3; every axiom of `Lex.Axioms` holds)
- `ErrorComp` with progressive funding: consistent (`Models.ec_model`); progressive funding needed
  (`Models.ec_progressive_needed`); the bound by the loss and the finding needed under I (`overcompensation_invites`,
  `pay_on_claim_invites`).
- Progressive payers for `compThr_le`: needed (`compThr_needed`).
- Disclosure as a reform: consistent (`Models.ds_model`); worth its cost needed (`Models.privacy_needed`).
- Popular standing (the suits of the unaffected change nothing else): consistent (`Models.standing_model`); needed
  (`Models.standing_needed`).
- Procurement as an audit: consistent (`Models.procurement_model`); the cost condition needed
  (`Models.discretion_needed`).
- `Informed`: consistent (`Models.licensing_model`); no third-party harm needed (`Models.harm_needed`).
- The review standard, reasons and merit as court reforms: consistent with G3 (`Models.reform_models`,
  `Models.reasons_model`, `Models.merit_model`, in `ThreeActors.Courts3`'s court model); worth the cost and
  progressive funding needed (`ThreeActors.Courts3.worth_needed`, `ThreeActors.Courts3.progressive_needed`, cited).
- TU for the Niskanen and contracting-out results: consistent (`MarketFailures.Models.modelA_TU`) and needed
  (`MarketFailures.Models.modelB_not_TU`), cited.
- The office's Hand rule: exact (`office_efficient_iff`).

NOT DERIVABLE, AND THE RANK (no rule is added above the veil)
- The numbers: the share `σ` of compensation each office's budget bears (the share `α` is not observable), the
  amounts, the classes of questions on which an office is shown to err less than the courts, the cost thresholds of
  disclosure, procurement rules, licensing and contracting out. DEFAULTs below the veil, set by the legislature.
- Where a measure is neither separated nor compensated (a disclosure whose privacy cost falls on a being poorer than
  those it protects; rules against discretion in the band where the utilitarian prefers discretion and a cautious
  chooser the sure cost of the rule), the choosers split; the utilitarian's expected-cost test is the DEFAULT, as in
  Const. Arts. 15(5), M2 and M3.
- Without transfers (TU), the Niskanen and contracting-out verdicts are the utilitarian's only.

CHOICES MADE
AD1 compensation for an established honest error of any office, from general revenue, within the loss, on a later
finding; AD2 the office's budget bears the share of the compensation equal to the share of the value its budget
reflects (DEFAULT); AD3 the polity liable first for wrongful acts, with recourse against the official; AD4 records of
offices open to every being without showing an interest, exceptions case by case under the bar of Const. Art.
15(5), reasons for every act that affects a being; AD5 standing for every being whose position the act affects, and
for associations and trustees, no actio popularis; AD6 de novo review on law, the contract and the scope of an office's
power, deference on facts only to an office shown to err less, capture included; AD7 merit and tenure for posts without
policy discretion, political appointment only for posts with it, neutrality in office only, budgets set by the
legislature; AD8 procurement by auction or scoring fixed in advance, discretion only where quality cannot be specified,
awards published; AD9 certification by default, licensing only for buyers unable to use information or harm to third
parties, boards not controlled by those they license; AD10 public provision of prisons, police and armed force,
contracting out by auction where quality can be contracted.
-/
import Lex.Policing
import Lex.Property
import Lex.PublicDebt
import Lex.Litigation

open Finset Filter

namespace Lex.Administration

open Courts (ErrorComp mass_le_of_imp mass_sub_undetected finalErr finalErr_mono capture_eq)

/-! ## 1. Liability of the polity for honest error (002.26 (a), 003.02, 003.33) -/

section ErrorComp

variable {W : World} {C : Contract W}

/- The premise `ErrorComp` (compensation for an honest error of an office) and its transfer form and verdicts
(`ErrorComp.toTransfer`, `relief_eq`, `superior`, `uncompensated_not_justified`, `prefers_iff`) moved
to `Lex.Courts`, beside `Courts.Transfer` (`Courts.ErrorComp`). -/

/-- **Compensation above the loss pays a being to be wronged** (premise I). A self-interested actor that can avoid an
error against itself (presenting its evidence, say; payoff `w`) or provoke it (payoff `w − L + k`) does not avoid it
when compensation `k` exceeds the loss `L`. Hence compensation is bounded by the loss (`ErrorComp.k_le`). -/
theorem overcompensation_invites {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {avoid provoke : C.Action} {w L k : ℝ} (havoid : C.payoffIf l s b avoid = w)
    (hprov : C.payoffIf l s b provoke = w - L + k) (hk : L < k) : C.act l s b ≠ avoid :=
  Contract.act_ne_of_lt (a := avoid) (a' := provoke) hb hs (by rw [havoid, hprov]; linarith)

/-- **Compensation within the loss never makes an error pay** (clean): `w − L + k ≤ w` whenever `k ≤ L`. -/
theorem bounded_no_gain {w L k : ℝ} (hk : k ≤ L) : w - L + k ≤ w := by linarith

/-- **Personal liability alone leaves the wronged short where the official cannot pay** (clean; 002.26, wrongful acts).
An official of means `m` liable for a wrong of harm `H` pays at most `min m H`; where `m < H` the wronged being bears
the rest. Liability of the polity first, with recourse against the official (personal liability as the deterrent,
`Policing.abuse_deterred_iff`), makes it whole. -/
theorem personal_liability_shortfall {m H : ℝ} (hm : m < H) : 0 < H - min m H := by
  rw [min_eq_left hm.le]
  linarith

/-- **Paying on a claim alone invites claims without error** (premise I; `Litigation.selfish_sues`). If compensation
`k` were paid on a claim, a self-interested being that suffered no error would claim whenever its cost `cf` of
claiming is below `k`. -/
theorem pay_on_claim_invites {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {claim stay : C.Action} {a k cf : ℝ} (hclaim : C.payoffIf l s b claim = a + k - cf)
    (hstay : C.payoffIf l s b stay = a) (hk : cf < k) : C.act l s b ≠ stay :=
  Litigation.selfish_sues hb hs hclaim hstay hk

/-- **Paying only on a finding of error removes the claim without error** (premise I; `Litigation.selfish_stays`).
If compensation is paid only where a later decision finds the error, a claim by a being that suffered none gets
nothing, and a self-interested being with any cost of claiming does not claim. -/
theorem pay_on_finding_deters {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {claim stay : C.Action} {a cf : ℝ} (hclaim : C.payoffIf l s b claim = a + 0 - cf)
    (hstay : C.payoffIf l s b stay = a) (hcf : 0 < cf) : C.act l s b ≠ claim :=
  Litigation.selfish_stays hb hs hclaim hstay hcf

end ErrorComp

/-! ## 2. The office's Hand rule: how much of the compensation its budget bears (002.26 (b)) -/

section HandRule

/-- **What an act is worth to the office that decides it.** The office weighs the act's value to the public `V` at
the share `α` its budget or mission reflects, and the expected compensation `H` the act will cost (its expected harm
to the beings it wrongs) at the share `σ` charged to its budget. -/
def officeNet (α σ V H : ℝ) : ℝ := α * V - σ * H

/-- **The office's Hand rule, exact** (clean; Posner, Cohen on governmental liability). An office with `α > 0` takes
exactly the acts worth more than the harm they cause (`V > H`), for every act, if and only if its budget is charged
the share `σ = α` of the compensation. The proof is the takings condition (`Property.compensation_efficient_iff`)
read for an office. -/
theorem office_efficient_iff {α σ : ℝ} (hα : 0 < α) :
    (∀ V H : ℝ, 0 < officeNet α σ V H ↔ 0 < V - H) ↔ σ = α := by
  constructor
  · intro h
    have key : ∀ V : ℝ, σ / α < V ↔ 1 < V := fun V => by
      have := h V 1
      unfold officeNet at this
      rw [div_lt_iff₀ hα]
      constructor
      · intro hV; exact (sub_pos.1 (this.1 (by linarith)))
      · intro hV; have := this.2 (by linarith); linarith
    have := (Property.compensation_efficient_iff (k := σ / α) (v := 1)).1 key
    field_simp at this
    linarith
  · rintro rfl V H
    unfold officeNet
    constructor
    · intro h; have : 0 < σ * (V - H) := by linarith
      exact pos_of_mul_pos_right this hα.le
    · intro h; nlinarith

/-- **Charging more over-deters** (clean). With `σ > α > 0` some useful act (`V > H > 0`) is not worth taking to
the office. -/
theorem overdeter_of_gt {α σ : ℝ} (hα : 0 < α) (h : α < σ) :
    ∃ V H : ℝ, 0 < H ∧ 0 < V - H ∧ officeNet α σ V H ≤ 0 := by
  refine ⟨σ / α, 1, one_pos, ?_, ?_⟩
  · rw [sub_pos, one_lt_div hα]; exact h
  · unfold officeNet; rw [mul_div_cancel₀ _ hα.ne']; linarith

/-- **Charging less under-deters** (clean). With `0 ≤ σ < α` some harmful act (`V < H`) is worth taking to the
office; with no charge at all (`σ = 0`, compensation from general revenue alone) every act of positive value is. -/
theorem underdeter_of_lt {α σ : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ) (h : σ < α) :
    ∃ V H : ℝ, 0 < V ∧ V - H < 0 ∧ 0 < officeNet α σ V H := by
  refine ⟨(σ / α + 1) / 2, 1, ?_, ?_, ?_⟩
  · have : 0 ≤ σ / α := div_nonneg hσ hα.le
    linarith
  · have : σ / α < 1 := (div_lt_one hα).2 h
    linarith
  · unfold officeNet
    have e : α * ((σ / α + 1) / 2) = (σ + α) / 2 := by field_simp
    rw [e]
    linarith

/-- **With the right share, the office's objective is the public's, scaled** (clean). If the office weighs the net
value of what it does, value less the cost of care `κ`, at `α`, and the expected compensation `e · L` at `σ = α`, its
objective is `α` times the social surplus `V − κ − e L`. -/
theorem office_objective_eq (α V κ e L : ℝ) : α * (V - κ) - α * (e * L) = α * (V - κ - e * L) := by ring

/-- **With the right share, every choice the office makes is efficient** (clean): over any set of options (acts, and
levels of care), an option that maximizes the office's objective with `σ = α > 0` maximizes the social surplus. -/
theorem office_choice_efficient {ι : Type*} (S : Set ι) (V κ e : ι → ℝ) (L : ℝ) {α : ℝ} (hα : 0 < α) {x : ι}
    (hx : ∀ y ∈ S, α * (V y - κ y) - α * (e y * L) ≤ α * (V x - κ x) - α * (e x * L)) :
    ∀ y ∈ S, V y - κ y - e y * L ≤ V x - κ x - e x * L := by
  intro y hy
  have := hx y hy
  rw [office_objective_eq, office_objective_eq] at this
  exact le_of_mul_le_mul_left this hα

end HandRule

/-! ## 3. Compensation for wrongful conviction and the standard of proof (003.33) -/

section Threshold

/-- **A chooser's threshold of proof with compensation for wrongful conviction.** Without compensation a conviction
costs an innocent accused (welfare `wA`) the sanction `c`; the chooser `φ`'s threshold is
`DueProcess.measureThr φ χA χV wA wV c h` (Lex.DueProcess' `t*`). With compensation `k` paid when the conviction is
set aside, the innocent bears `c − k` and payers at the level `wP` bear `k`, with the same weight `χA` (the levy equals
the relief). -/
noncomputable def compThr (φ : ℝ → ℝ) (χA χV wA wP wV c k h : ℝ) : ℝ :=
  (χA * (φ wA - φ (wA - (c - k))) + χA * (φ wP - φ (wP - k))) / (χV * (φ wV - φ (wV - h)))

/-- **Compensation from progressive payers never raises any chooser's threshold** (every chooser). If the payers
after paying are no worse off than the innocent convicted before compensation (`wA − c ≤ wP − k`), the loss moved to
them weighs no more for a concave chooser than it weighed on the innocent, so the threshold of proof with
compensation is at most the threshold without it. -/
theorem compThr_le {φ : ℝ → ℝ} (hφ : Chooser φ) {χA χV wA wP wV c k h : ℝ} (hχA : 0 ≤ χA)
    (hD : 0 < χV * (φ wV - φ (wV - h))) (hk : 0 ≤ k) (hprog : wA - c ≤ wP - k) :
    compThr φ χA χV wA wP wV c k h ≤ DueProcess.measureThr φ χA χV wA wV c h := by
  unfold compThr DueProcess.measureThr
  rw [div_le_div_iff₀ hD hD]
  refine mul_le_mul_of_nonneg_right ?_ hD.le
  have h1 : φ wP - φ (wP - k) ≤ φ (wA - (c - k)) - φ (wA - c) :=
    Contract.chooser_incr hφ (a := wA - c) (b := wA - (c - k)) (c := wP - k) (d := wP) hprog (by linarith)
      (by ring)
  have h2 := mul_le_mul_of_nonneg_left h1 hχA
  linarith

/-- **The utilitarian's threshold is unchanged** (utilitarian, exact): moving `k` of the innocent's loss to payers of
equal weight leaves `χA c / (χV h)` as it was. Compensation does not license a lower standard of proof in the code
(Courts K15, whose `t*` is the utilitarian's); it lowers only the cautious choosers' thresholds, and those only toward
it. -/
theorem compThr_id (χA χV wA wP wV c k h : ℝ) :
    compThr id χA χV wA wP wV c k h = DueProcess.measureThr id χA χV wA wV c h := by
  unfold compThr DueProcess.measureThr
  simp only [id]
  congr 1
  ring

/-- **What a cautious chooser sees** (the chooser `min (·) t`): where the payers stay at or above the level `t` after
paying (`t ≤ wP − k`), the chooser `min (·) t` does not count their cost at all, and its threshold is the threshold
of a sanction `c − k`: lower than without compensation, strictly where the innocent's loss reaches below `t`
(`DueProcess.measureThr_mono`). -/
theorem compThr_min {χA χV wA wP wV c k h t : ℝ} (hk : 0 ≤ k) (hP : t ≤ wP - k) :
    compThr (fun x => min x t) χA χV wA wP wV c k h =
      DueProcess.measureThr (fun x => min x t) χA χV wA wV (c - k) h := by
  unfold compThr DueProcess.measureThr
  have e1 : min wP t = t := min_eq_right (by linarith)
  have e2 : min (wP - k) t = t := min_eq_right hP
  simp only [e1, e2, sub_self, mul_zero, add_zero]

/-- **Progressive payers are needed** (clean). Where the payers end below the innocent convicted (`wP − k < wA − c`),
compensation can raise a cautious chooser's threshold: for the chooser `min (·) (−1)`, with `wA = 0`, `c = 1`,
`k = 1`, payers at `wP = −1`, `wV = 0`, `h = 2`, the threshold rises from 0 to 1. -/
theorem compThr_needed :
    ∃ φ : ℝ → ℝ, Chooser φ ∧ DueProcess.measureThr φ 1 1 0 0 1 2 < compThr φ 1 1 0 (-1) 0 1 1 2 :=
  ⟨fun x => min x (-1), chooser_min (-1), by norm_num [compThr, DueProcess.measureThr]⟩

end Threshold

/-! ## 4. Freedom of information and reasons for acts of office (002.27) -/

section Information

variable {W : World} {C : Contract W}

/-- **Disclosure is superior to secrecy where it pays for itself** (002.27 (a); every chooser weakly, the utilitarian
strictly). Read `Courts.Reform C lS lD` as the move from secrecy (`lS`) to disclosure of the acts and documents of
office (`lD`): the parties are the beings an act of office may wrong (`wrong`: a bad or erring office's act harms them
by `L`); under disclosure the wrong goes ahead only where it is not detected (`det`: the public, the press, a reviewing
court see the record); the payers bear the cost of publishing (general revenue). Where publishing costs less than the
harm detection prevents, and its cost is progressive, disclosure is superior. -/
theorem disclosure_superior {lS lD : C.Law} (R : Courts.Reform C lS lD) {det : C.State → Prop}
    (hdet : ∀ s b, R.wrong' s b ↔ R.wrong s b ∧ ¬ det s) (hp : R.Progressive)
    (hlt : R.burden < ∑ b ∈ R.parties, C.chance b * R.L b * Courts.mass C (fun s b => R.wrong s b ∧ det s) b) :
    C.Superior lD lS := by
  have e : R.wrong' = fun s b => R.wrong s b ∧ ¬ det s := funext fun s => funext fun b => propext (hdet s b)
  have hl : R.Lowers := fun b _ => mass_le_of_imp (fun s b h => ((hdet s b).1 h).1) b
  refine R.superior hp hl ?_
  have hg : R.gain = ∑ b ∈ R.parties, C.chance b * R.L b * Courts.mass C (fun s b => R.wrong s b ∧ det s) b := by
    unfold Courts.Reform.gain
    rw [e]
    exact Finset.sum_congr rfl fun b _ => by rw [mass_sub_undetected]
  rw [hg]
  exact hlt

/-- **The exception for privacy and security** (002.27 (a); the utilitarian rejects, whoever pays). Count among the
payers of the disclosure the being whose private data it exposes, or those a security interest protects, with their
expected loss in its cost. Where that cost exceeds the harm detection prevents, disclosure is not superior: the bar is
the one of Const. Art. 15(5) for disclosure without consent. -/
theorem privacy_exception {lS lD : C.Law} (R : Courts.Reform C lS lD) (h : R.gain < R.burden) :
    ¬ C.Superior lD lS :=
  R.not_superior h

/-- **Secrecy is then justified** in the choice between the two (every chooser; `Courts.Reform.justified_old`). -/
theorem secrecy_justified {lS lD : C.Law} (R : Courts.Reform C lS lD) (hfeas : C.feasible = {lS, lD})
    (h : R.gain < R.burden) : C.Justified lS :=
  R.justified_old hfeas h

/-- After one layer of review the rate of wrong decisions is `e (1 − r) + (1 − e) e'` (`Courts.errAfter`). -/
theorem errAfter_one (e r e' : ℝ) : Courts.errAfter e r e' 1 = e * (1 - r) + (1 - e) * e' := by
  simp [Courts.errAfter]

/-- **Reasons raise the value of review** (002.27 (b); clean). A layer of review is worth `e r − (1 − e) e'`
(`Courts.drop_errAfter_zero`). Reasons let the reviewer catch more errors (`r ≤ r'`) and reverse fewer right decisions
(`e'' ≤ e'`), so the value of review with reasons is at least its value without. -/
theorem reasons_raise_review {e r r' e' e'' : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hr : r ≤ r') (he : e'' ≤ e') :
    Courts.drop (Courts.errAfter e r e') 0 ≤ Courts.drop (Courts.errAfter e r' e'') 0 := by
  rw [Courts.drop_errAfter_zero, Courts.drop_errAfter_zero]
  nlinarith [mul_le_mul_of_nonneg_left hr he0, mul_le_mul_of_nonneg_left he (by linarith : (0 : ℝ) ≤ 1 - e)]

/-- **Strictly, where errors happen and reasons help the reviewer catch them** (clean). -/
theorem reasons_raise_review_strict {e r r' e' e'' : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) (hr : r < r') (he : e'' ≤ e') :
    Courts.drop (Courts.errAfter e r e') 0 < Courts.drop (Courts.errAfter e r' e'') 0 := by
  rw [Courts.drop_errAfter_zero, Courts.drop_errAfter_zero]
  nlinarith [mul_lt_mul_of_pos_left hr he0, mul_le_mul_of_nonneg_left he (by linarith : (0 : ℝ) ≤ 1 - e)]

/-- **A duty to give reasons is superior where it is worth its cost** (002.27 (b); every chooser weakly, the
utilitarian strictly). Read `Courts.Reform C l l'` as the move to a law under which every act of office states its
reasons: the rate of wrong decisions after review falls from `errAfter e r e' 1` to `errAfter e r' e'' 1`, by
`e (r' − r) + (1 − e)(e' − e'')`. Where the cost of stating reasons, progressively funded, is below that fall times
the stake, the duty is superior. -/
theorem reasons_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e r r' e' e'' : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hr : r ≤ r')
    (he : e'' ≤ e')
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = Courts.errAfter e r e' 1 * case b ∧
      Courts.mass C R.wrong' b = Courts.errAfter e r' e'' 1 * case b)
    (hlt : R.burden < (e * (r' - r) + (1 - e) * (e' - e'')) * R.stake case) : C.Superior l' l := by
  refine R.superior_rates hp h ?_ hc ?_
  · rw [errAfter_one, errAfter_one]
    nlinarith [mul_le_mul_of_nonneg_left hr he0, mul_le_mul_of_nonneg_left he (by linarith : (0 : ℝ) ≤ 1 - e)]
  · rw [errAfter_one, errAfter_one]
    have : e * (1 - r) + (1 - e) * e' - (e * (1 - r') + (1 - e) * e'') = e * (r' - r) + (1 - e) * (e' - e'') := by
      ring
    rw [this]
    exact hlt

end Information

/-! ## 5. Standing for review (Courts K18: who may bring a case) -/

section Standing

variable {W : World} {C : Contract W}

/-- **A being the act does not affect sues only from malice** (premise I, G; `Litigation.good_no_nuisance`). A being
whose position an act of office leaves untouched gains nothing from its review except what harming the office or
others gives it (malice). A good self-interested being, with any cost of suing, does not sue: under popular standing
(an actio popularis) the suits by the unaffected come only from bad actors. -/
theorem unaffected_good_no_suit {l : C.Law} {s : C.State} {x : W.Being} (hx : W.actor x) (hs : C.selfish s x)
    (hgood : ¬ C.bad s x) {sue stay : C.Action} {a cf : ℝ}
    (hsue : C.payoffIf l s x sue = a - cf + C.malice l s x) (hstay : C.payoffIf l s x stay = a) (hcf : 0 < cf) :
    C.act l s x ≠ sue :=
  Litigation.good_no_nuisance hx hs hgood hsue hstay hcf

/-- **An affected being sues where its stake exceeds its cost** (premise I; `Litigation.selfish_sues`): the expected
relief `J` from review of an act that wronged it, against its cost `cf`. -/
theorem affected_sues {l : C.Law} {s : C.State} {x : W.Being} (hx : W.actor x) (hs : C.selfish s x)
    {sue stay : C.Action} {a J cf : ℝ} (hsue : C.payoffIf l s x sue = a + J - cf)
    (hstay : C.payoffIf l s x stay = a) (hJ : cf < J) : C.act l s x ≠ stay :=
  Litigation.selfish_sues hx hs hsue hstay hJ

/-- **A diffuse harm goes unreviewed by those it affects one by one** (premise I; `Litigation.selfish_stays`): where
each affected being's stake `J` is below its cost of suing, none sues, whatever the harm to all of them together. -/
theorem diffuse_no_suit {l : C.Law} {s : C.State} {x : W.Being} (hx : W.actor x) (hs : C.selfish s x)
    {sue stay : C.Action} {a J cf : ℝ} (hsue : C.payoffIf l s x sue = a + J - cf)
    (hstay : C.payoffIf l s x stay = a) (hJ : J < cf) : C.act l s x ≠ sue :=
  Litigation.selfish_stays hx hs hsue hstay hJ

/-- **An association or trustee standing for the affected brings the suit** (clean; `Litigation.aggregate_brought`).
One suit for `n` affected beings, each with expected relief `q h` from it, at a fixed cost `F` and `k` per being, is
worth bringing once `n > F / (q h − k)`. -/
theorem association_sues {n : ℕ} {q h F k : ℝ} (hk : k < q * h) (hn : F / (q * h - k) < n) :
    F + k * n < q * h * n :=
  Litigation.aggregate_brought hk hn

open Classical in
/-- **Popular standing is not justified where the affected and their associations bring every suit worth bringing**
(every chooser). Compare standing for the affected (`lA`) with popular standing (`lP`) under which, in addition, a
being `x` the act does not affect may sue. By `unaffected_good_no_suit` it sues only in states where it is bad; each
such suit costs the office and those who fund it (`G`) an amount `κ > 0`, and the suitor itself gains nothing the veil
counts (its malice is not counted). If nothing else differs, the law with popular standing is worse for some and better
for none. -/
theorem popular_standing_not_justified {lA lP : C.Law} {G : Finset W.Being} {x : W.Being} {κ : ℝ}
    (hx : W.actor x) (hκ : 0 < κ) (hG : G.Nonempty) (hlA : lA ∈ C.feasible)
    (hcost : ∀ s, ∀ b ∈ G, C.welfare lP s b = C.welfare lA s b - if C.bad s x then κ else 0)
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lA s b) : ¬ C.Justified lP := by
  refine Contract.not_justified_of_better hlA (fun s b => ?_) ?_
  · by_cases hb : b ∈ G
    · rw [hcost s b hb]
      split_ifs <;> linarith
    · exact hout s b hb
  · obtain ⟨s, hs⟩ := Contract.exists_bad (C := C) hx
    obtain ⟨b, hb⟩ := hG
    exact ⟨s, b, by rw [hcost s b hb]; simp only [hs, ↓reduceIte]; linarith⟩

end Standing

/-! ## 6. The standard of review: deference by error and capture rates (003.19) -/

section ReviewStandard

/-- **Deference where the agency is both more expert and less captured** (clean; 003.19). If the agency's honest
error and its capture chance on a question are no higher than the court's, deferring to its finding gives no more
wrong decisions than deciding afresh. -/
theorem deference_of_le {pA eA pC eC : ℝ} (hp : pA ≤ pC) (he : eA ≤ eC) (heC : eC ≤ 1) (hpC : pC ≤ 1) :
    finalErr pA eA ≤ finalErr pC eC :=
  finalErr_mono hp he heC hpC

/-- **Deference needs expertise** (clean). Where the agency is at least as likely to be captured as the court, deference
gives fewer wrong decisions only if the agency's honest error is strictly lower. -/
theorem deference_needs_expertise {pA eA pC eC : ℝ} (hp : pC ≤ pA) (heA : eA ≤ 1) (hpA : pA ≤ 1)
    (hlt : finalErr pA eA < finalErr pC eC) : eA < eC := by
  by_contra hle
  push Not at hle
  exact absurd (finalErr_mono hp hle heA hpA) (not_le.2 hlt)

/-- **No deference on the scope of the office's own power, or on the law** (clean; 003.19). On such a question the
agency has a stake (`β > 0`: a self-interested agency reads its powers widely, `Contract.act_ne_of_lt`), the court
none; both are bad with the same chance `p < 1` (G2); and the court's honest error on the law is no higher
(`eC ≤ eA < 1`). Then the court deciding afresh errs strictly less. -/
theorem own_power_de_novo {p β eA eC : ℝ} (hp1 : p < 1) (hβ : 0 < β) (heC : eC ≤ eA) (heA : eA < 1) :
    finalErr p eC < finalErr (p + (1 - p) * β) eA := by
  rw [capture_eq]
  unfold finalErr
  have h1 : 0 < β * (1 - eA) := mul_pos hβ (by linarith)
  have h2 : 0 < 1 - p := by linarith
  nlinarith [mul_pos h2 h1, mul_le_mul_of_nonneg_left heC h2.le]

variable {W : World} {C : Contract W}

/-- **De novo review is superior where it lowers wrong decisions by more than it costs** (003.19; every chooser
weakly, the utilitarian strictly). Read `Courts.Reform C lD lN` as the move from deference to the agency's finding
(rate `finalErr pA eA`) to the court deciding afresh (rate `finalErr pC eC`), progressively funded. -/
theorem de_novo_superior {lD lN : C.Law} (R : Courts.Reform C lD lN) (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {pA eA pC eC : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = finalErr pA eA * case b ∧
      Courts.mass C R.wrong' b = finalErr pC eC * case b)
    (hE : finalErr pC eC ≤ finalErr pA eA)
    (hlt : R.burden < (finalErr pA eA - finalErr pC eC) * R.stake case) : C.Superior lN lD :=
  R.superior_rates hp h hE hc hlt

/-- **Deference is kept where de novo review is not worth its cost** (003.19; the utilitarian rejects de novo
review, whoever pays): in particular wherever the agency errs less than the court (`finalErr pA eA ≤ finalErr pC eC`,
a nonpositive gain) and review costs anything. -/
theorem deference_kept {lD lN : C.Law} (R : Courts.Reform C lD lN) {case : W.Being → ℝ} {pA eA pC eC : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = finalErr pA eA * case b ∧
      Courts.mass C R.wrong' b = finalErr pC eC * case b)
    (hlt : (finalErr pA eA - finalErr pC eC) * R.stake case < R.burden) : ¬ C.Superior lN lD :=
  R.not_superior_rates h hlt

end ReviewStandard

/-! ## 7. The civil service: budgets, merit, tenure and neutrality (002.55) -/

section CivilService

/-- **The sponsor's total valuation of a bureau's output** `q`: `a q − b q²/2` (marginal value `a − b q`). -/
noncomputable def nBen (a b q : ℝ) : ℝ := a * q - b * q ^ 2 / 2

/-- **The social surplus of output `q`** at constant marginal cost `c`. -/
noncomputable def nSurplus (a b c q : ℝ) : ℝ := nBen a b q - c * q

/-- **The efficient output** `q* = (a − c)/b` maximizes the surplus; every other output loses `b (q − q*)²/2`
(clean). -/
theorem nSurplus_gap {a b c : ℝ} (hb : 0 < b) (q : ℝ) :
    nSurplus a b c ((a - c) / b) - nSurplus a b c q = b * (q - (a - c) / b) ^ 2 / 2 := by
  unfold nSurplus nBen
  field_simp
  ring

/-- **Every output other than the efficient one has strictly less surplus** (clean). -/
theorem nSurplus_lt {a b c q : ℝ} (hb : 0 < b) (hq : q ≠ (a - c) / b) :
    nSurplus a b c q < nSurplus a b c ((a - c) / b) := by
  have h := nSurplus_gap (a := a) (c := c) hb q
  have : 0 < b * (q - (a - c) / b) ^ 2 / 2 := by
    have : 0 < (q - (a - c) / b) ^ 2 := by positivity [sub_ne_zero.2 hq]
    positivity
  linarith

/-- **The sponsor accepts no more than twice the efficient output** (clean; Niskanen 1971). A bureau that makes an
all-or-nothing offer gets it accepted only if the sponsor values the output at least at its cost; that bounds the
output by `2 (a − c)/b`. -/
theorem niskanen_feasible_le {a b c q : ℝ} (hb : 0 < b) (hac : c ≤ a) (hq : 0 ≤ q) (hacc : c * q ≤ nBen a b q) :
    q ≤ 2 * ((a - c) / b) := by
  unfold nBen at hacc
  rw [mul_div_assoc', le_div_iff₀ hb]
  rcases hq.eq_or_lt with rfl | hq
  · nlinarith
  · nlinarith

/-- **At twice the efficient output the whole surplus is gone** (clean): the bureau's budget equals the sponsor's
whole valuation and its cost absorbs it. -/
theorem niskanen_surplus_zero {a b c : ℝ} (hb : 0 < b) : nSurplus a b c (2 * ((a - c) / b)) = 0 := by
  unfold nSurplus nBen
  field_simp
  ring

/-- **The budget-maximizing bureau's choice** (clean; Niskanen 1971, the budget-constrained case `a ≤ 2c`). The
largest budget (the sponsor's valuation `nBen`) among the offers the sponsor accepts is at `q = 2 (a − c)/b`. -/
theorem niskanen_budget_max {a b c : ℝ} (hb : 0 < b) (hac : c ≤ a) (ha2 : a ≤ 2 * c) {q : ℝ} (hq : 0 ≤ q)
    (hacc : c * q ≤ nBen a b q) : nBen a b q ≤ nBen a b (2 * ((a - c) / b)) := by
  have hqN := niskanen_feasible_le hb hac hq hacc
  set qN := 2 * ((a - c) / b) with hN
  have hbN : b * qN = 2 * (a - c) := by rw [hN]; field_simp
  unfold nBen
  have : a * qN - b * qN ^ 2 / 2 - (a * q - b * q ^ 2 / 2) = (qN - q) * (a - b * (qN + q) / 2) := by ring
  have h2 : b * (qN + q) / 2 ≤ a := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hqN) (sub_nonneg.2 h2)]

/-- **Niskanen: a bureau that sets its own budget supplies too much at too high a cost** (clean). In the
budget-constrained case its output `2 (a − c)/b` is twice the efficient output, the surplus is zero, and the efficient
output's surplus `(a − c)²/(2b)` is positive. In the demand-constrained case (`a > 2c`) it supplies `a/b`, still more
than `q*` whenever `c > 0`, with strictly less surplus (`nSurplus_lt`). -/
theorem niskanen {a b c : ℝ} (hb : 0 < b) (hac : c < a) :
    (a - c) / b < 2 * ((a - c) / b) ∧ nSurplus a b c (2 * ((a - c) / b)) = 0 ∧
      nSurplus a b c ((a - c) / b) = (a - c) ^ 2 / (2 * b) ∧ 0 < (a - c) ^ 2 / (2 * b) := by
  have hq : 0 < (a - c) / b := div_pos (by linarith) hb
  refine ⟨by linarith, niskanen_surplus_zero hb, ?_, by positivity [sub_pos.2 hac]⟩
  unfold nSurplus nBen
  field_simp
  ring

/-- **The demand-constrained case** (clean): a bureau that supplies `a/b`, the output the sponsor values most, still
supplies more than the efficient output when output has a cost, and the surplus is strictly lower. -/
theorem niskanen_demand {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (a - c) / b < a / b ∧ nSurplus a b c (a / b) < nSurplus a b c ((a - c) / b) := by
  have h1 : (a - c) / b < a / b := div_lt_div_of_pos_right (by linarith) hb
  exact ⟨h1, nSurplus_lt hb h1.ne'⟩

variable {W : World} {C : Contract W}

/-- **The veil rejects budgets set by the bureau itself** (002.55 (a); every chooser, given transfers). Compare the law
under which a bureau makes the all-or-nothing offer (`lB`, output `q`) with the law under which a different office,
the legislature, sets the budget with the information rights of 002.27 (`lL`, the efficient output). If the group
`G` (the sponsor's public and the bureau's members) gets the common part `base s` plus the surplus of the output, and
no one outside `G` is better off under `lB`, then, with transfers within `G` (TU), `lB` is not justified. -/
theorem bureau_budget_not_justified [Nonempty C.State] {G : Finset W.Being} {lB lL : C.Law} (hTU : C.TU G)
    (hlL : lL ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lL s b) {base : C.State → ℝ}
    {a b c q : ℝ} (hb : 0 < b) (hq : q ≠ (a - c) / b) (hB : ∀ s, C.total G lB s = base s + nSurplus a b c q)
    (hL : ∀ s, C.total G lL s = base s + nSurplus a b c ((a - c) / b)) : ¬ C.Justified lB := by
  have hlt := nSurplus_lt (a := a) (c := c) hb hq
  obtain ⟨s⟩ := (inferInstance : Nonempty C.State)
  refine MarketFailures.not_justified_of_total_lt hTU hlL hout (fun s => ?_) ⟨s, ?_⟩
  · rw [hB, hL]; linarith
  · rw [hB, hL]; linarith

/-- **Merit selection is no worse than patronage** (clean; 002.55 (b)). Merit picks the candidate with the lowest
rate of error; patronage picks by party favour, which is some lottery `w` over the same candidates. The expected
error under patronage is at least the error under merit. -/
theorem merit_le_patronage {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (e w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hw1 : ∑ i ∈ S, w i = 1) : S.inf' hS e ≤ ∑ i ∈ S, w i * e i :=
  calc S.inf' hS e = ∑ i ∈ S, w i * S.inf' hS e := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ i ∈ S, w i * e i :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (Finset.inf'_le _ hi) (hw i hi)

/-- **A patronage appointee depends on the party that appointed it** (premise I; `Contract.act_ne_of_lt`). If its
retention depends on a party's favour, so that deciding for the party pays it more than deciding on the merits, a
self-interested official does not decide on the merits. -/
theorem dependent_official {l : C.Law} {s : C.State} {o : W.Being} (ho : W.actor o) (hs : C.selfish s o)
    {merits forParty : C.Action} (hlt : C.payoffIf l s o merits < C.payoffIf l s o forParty) :
    C.act l s o ≠ merits :=
  Contract.act_ne_of_lt ho hs hlt

/-- **A neutral official with tenure decides on the merits** (premise I; `Courts.merits_of_insulated`). Political
neutrality in the exercise of office, with tenure and pay that no party's favour moves, removes every pay channel:
where no other decision pays the official as much as the decision on the merits, it decides on the merits. -/
theorem neutral_official_on_merits {l : C.Law} {s : C.State} {o : W.Being} (ho : W.actor o) (hs : C.selfish s o)
    {merits : C.Action} (h : ∀ a, a ≠ merits → C.payoffIf l s o a < C.payoffIf l s o merits) :
    C.act l s o = merits :=
  Courts.merits_of_insulated ho hs h

/-- **Patronage adds dependence to error** (clean): an official of honest error `e ≤ 1` who follows its patron in the
share `β ≥ 0` of cases errs at `e + β (1 − e) ≥ e`. -/
theorem patronage_rate_ge {e β : ℝ} (he : e ≤ 1) (hβ : 0 ≤ β) : e ≤ e + β * (1 - e) := by
  nlinarith [mul_nonneg hβ (by linarith : (0 : ℝ) ≤ 1 - e)]

/-- **Merit and tenure are superior to patronage where worth their cost** (002.55 (b); every chooser weakly, the
utilitarian strictly). Read `Courts.Reform C lP lM` as the move from patronage (rate of wrong decisions `eP + β (1 −
eP)`) to merit selection with tenure (rate `eM ≤ eP`), progressively funded. -/
theorem merit_superior {lP lM : C.Law} (R : Courts.Reform C lP lM) (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {eP eM β : ℝ} (he : eM ≤ eP) (heP : eP ≤ 1) (hβ : 0 ≤ β)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (eP + β * (1 - eP)) * case b ∧
      Courts.mass C R.wrong' b = eM * case b)
    (hlt : R.burden < (eP + β * (1 - eP) - eM) * R.stake case) : C.Superior lM lP :=
  R.superior_rates hp h ((he.trans (patronage_rate_ge heP hβ))) hc hlt

end CivilService

/-! ## 8. Procurement: auctions against discretion (006.21) -/

section Procurement

/-- **A supplier's payoff in a procurement auction of the second price** (Vickrey 1961, reversed): it bids `b`, the
lowest rival bid is `m`; it wins if `b < m`, is paid `m`, and bears its cost `c`. -/
noncomputable def vickreyPay (c b m : ℝ) : ℝ := if b < m then m - c else 0

/-- **Bidding one's cost is a dominant strategy** (clean; Vickrey 1961). Whatever the rivals bid, no bid pays a
supplier more than bidding its true cost. -/
theorem vickrey_truthful (c b m : ℝ) : vickreyPay c b m ≤ vickreyPay c c m := by
  unfold vickreyPay
  by_cases hb : b < m <;> by_cases hc : c < m <;> simp only [hb, hc, ↓reduceIte] <;> linarith

/-- **A truthful bidder never loses money** (clean): its payoff is at least zero. -/
theorem vickrey_rational (c m : ℝ) : 0 ≤ vickreyPay c c m := by
  unfold vickreyPay
  split_ifs with h <;> linarith

/-- **The lowest-cost supplier wins** (clean). When every supplier bids its cost, the supplier `i` wins (its bid is
below the lowest rival bid) exactly when its cost is below every rival's: the contract goes to the supplier who can
do the work most cheaply, and no official's choice enters. -/
theorem vickrey_winner {ι : Type*} [DecidableEq ι] (S : Finset ι) (c : ι → ℝ) (i : ι) (hS : (S.erase i).Nonempty) :
    c i < (S.erase i).inf' hS c ↔ ∀ j ∈ S, j ≠ i → c i < c j := by
  rw [Finset.lt_inf'_iff]
  constructor
  · intro h j hj hji
    exact h j (Finset.mem_erase.2 ⟨hji, hj⟩)
  · intro h j hj
    exact h j (Finset.mem_erase.1 hj).2 (Finset.mem_erase.1 hj).1

/-- **The first-price bid** in the symmetric equilibrium of a procurement auction with two suppliers whose costs are
independent and uniform on `[0, 1]`: `(1 + c)/2`. -/
noncomputable def fpBid (c : ℝ) : ℝ := (1 + c) / 2

/-- **The chance of winning with the bid `x`** against a rival bidding `fpBid` with a uniform cost: the rival's bid
exceeds `x` with chance `1` for `x < 1/2`, `2 − 2x` on `[1/2, 1]`, and `0` above. -/
noncomputable def fpWin (x : ℝ) : ℝ := if x < 1 / 2 then 1 else if x ≤ 1 then 2 - 2 * x else 0

/-- **The first-price bid is a best response** (clean). Against a rival bidding `fpBid`, a supplier of cost
`c ∈ [0, 1]` earns at most `(1 − c)²/2` with any bid, and `fpBid c` earns exactly that: `fpBid` is a symmetric
equilibrium. -/
theorem first_price_best {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : ℝ) :
    (x - c) * fpWin x ≤ (1 - c) ^ 2 / 2 ∧ (fpBid c - c) * fpWin (fpBid c) = (1 - c) ^ 2 / 2 := by
  constructor
  · unfold fpWin
    split_ifs with h1 h2
    · nlinarith [sq_nonneg c]
    · nlinarith [sq_nonneg (x - (1 + c) / 2)]
    · nlinarith [sq_nonneg (1 - c)]
  · unfold fpWin fpBid
    have h1 : ¬ (1 + c) / 2 < 1 / 2 := by linarith
    have h2 : (1 + c) / 2 ≤ 1 := by linarith
    simp only [h1, h2, ↓reduceIte]
    ring

/-- **Revenue equivalence, two suppliers with uniform costs** (Myerson 1981, a special case; clean). A supplier of cost
`c` expects to be paid the same in the first-price equilibrium, `fpBid c · (1 − c)` (its bid times its chance of
winning), as in the second-price auction, `∫_c^1 t dt` (it wins when the rival's cost `t` is higher, and is paid `t`).
Both auctions give the contract to the lowest-cost supplier at the same expected price; the second-price auction does
so in dominant strategies (`vickrey_truthful`). -/
theorem revenue_equivalence (c : ℝ) : fpBid c * (1 - c) = ∫ t in c..1, t := by
  rw [integral_id]
  unfold fpBid
  ring

variable {W : World} {C : Contract W}

/-- **Rules beat discretion under G** (006.21 (b); every chooser weakly, the utilitarian strictly). Read
`PublicDebt.Audit C G lD lR w0 Δ ρ (C.bad · o)` as follows: under discretion (`lD`), in the states in which the
official `o` is bad, it sells the contract (to a crony, at the excess cost `Δ` to each of the public `G`); under rules
fixed in advance (`lR`: lowest price for given specifications, or scoring fixed in advance), nothing is sold, but each
member of `G` loses `ρ` in every state (the value a good official's judgment would have added). Where
`mass · ρ < Δ · pBad o`, the rule is superior and discretion is not justified. -/
theorem rules_superior {G : Finset W.Being} {lD lR : C.Law} {w0 Δ ρ : ℝ} {o : W.Being}
    (h : PublicDebt.Audit C G lD lR w0 Δ ρ (C.bad · o)) (hlt : C.mass * ρ < Δ * Contract.pBad C o)
    (hG : G.Nonempty) (hlR : lR ∈ C.feasible) : C.Superior lR lD ∧ ¬ C.Justified lD :=
  h.superior (by rw [Contract.chanceOf_bad]; exact hlt) hG hlR

/-- **Every chooser weakly prefers the rule where it costs no more than the expected sale** (006.21 (b)). -/
theorem rules_prefers {G : Finset W.Being} {lD lR : C.Law} {w0 Δ ρ : ℝ} {o : W.Being}
    (h : PublicDebt.Audit C G lD lR w0 Δ ρ (C.bad · o)) (hle : C.mass * ρ ≤ Δ * Contract.pBad C o) :
    C.Prefers lR lD :=
  h.prefers (by rw [Contract.chanceOf_bad]; exact hle)

/-- **Discretion is kept where quality cannot be specified** (006.21 (b); the utilitarian rejects the rule): where
the rule's loss `ρ` exceeds the expected sale, `mass · ρ > Δ · pBad o`, the rule is not superior; the choice is then
the incomplete-contract one of §10. -/
theorem discretion_kept [Nonempty C.State] {G : Finset W.Being} {lD lR : C.Law} {w0 Δ ρ : ℝ} {o : W.Being}
    (h : PublicDebt.Audit C G lD lR w0 Δ ρ (C.bad · o)) (hlt : Δ * Contract.pBad C o < C.mass * ρ)
    (hG : G.Nonempty) : ¬ C.Superior lR lD :=
  h.not_superior_of_costly (by rw [Contract.chanceOf_bad]; exact hlt) hG

end Procurement

/-! ## 9. Licensing against certification (006.22) -/

section Licensing

/-- **An informed buyer is never better off under licensing** (clean). With certification it chooses among the
certified high-quality service (surplus `sH`), the certified low-quality one (`sL`) and none; licensing bans the
low-quality service. -/
theorem certification_ge (sH sL : ℝ) : max sH 0 ≤ max (max sH sL) 0 :=
  max_le_max (le_max_left _ _) le_rfl

/-- **Strictly, exactly when the buyer wants the low-quality service** (clean): certification is strictly better for
it iff `sL` exceeds both `sH` and nothing. -/
theorem certification_gt_iff (sH sL : ℝ) : max sH 0 < max (max sH sL) 0 ↔ max sH 0 < sL := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have : max (max sH sL) 0 ≤ max sH 0 :=
      max_le (max_le (le_max_left _ _) hle) (le_max_right _ _)
    linarith
  · intro h
    exact lt_of_lt_of_le h ((le_max_right _ _).trans (le_max_left _ _))

/-- **Licensing is better only by the harm the low-quality service does to others** (clean; Shapiro 1986). Where an
informed buyer chooses the low-quality service (`max sH 0 < sL`) and it harms third parties by `h`, licensing raises
the total exactly when `h` exceeds the buyer's gain from the choice. -/
theorem licensing_better_iff_harm {sH sL h : ℝ} : sL - h < max sH 0 ↔ sL - max sH 0 < h := by
  constructor <;> intro h' <;> linarith

/-- **Licensing protects a buyer who cannot use the information** (clean; Leland 1979). A buyer that cannot judge
(incapacity, an emergency) gets the high-quality service only with chance `λ < 1` and the low-quality one otherwise;
licensing, which leaves only the high-quality service, is better for it exactly when `sL < sH`. -/
theorem uninformed_licensing_iff {lam sH sL : ℝ} (hl1 : lam < 1) :
    lam * sH + (1 - lam) * sL < sH ↔ sL < sH := by
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- **A board controlled by incumbents restricts entry to the monopoly level** (clean; Leland 1979, Stigler).
With demand `a − b Q` and cost `c`, a board that admits practitioners to maximize the incumbents' joint profit admits
`(a − c)/(2b)`, half the efficient number `(a − c)/b`, with the deadweight loss `(a − c)²/(8b) > 0`
(`MarketFailures.linear_monopoly`). So a licensing board is an office checked like any other, not controlled by those
it licenses. -/
theorem board_restricts {a b c : ℝ} (hb : 0 < b) (hac : c < a) :
    (∀ q, (a - b * q - c) * q ≤ (a - b * ((a - c) / (2 * b)) - c) * ((a - c) / (2 * b))) ∧
      (a - c) / (2 * b) < (a - c) / b ∧ 0 < (a - c) ^ 2 / (8 * b) := by
  have h := MarketFailures.linear_monopoly (a := a) (b := b) (c := c) (qM := (a - c) / (2 * b))
    (qE := (a - c) / b) hb hac (by field_simp) (by field_simp)
  exact ⟨h.1, h.2.2.1, h.2.2.2.2.2⟩

variable {W : World} {C : Contract W}

/-- **Premise: an informed market** (006.22). Certification (`lC`) leaves every being at least as well off as licensing
(`lL`), and some being better off: buyers can use the certified information (`certification_ge`), the low-quality
service harms no third party, and some buyer prefers it or some practitioner it would exclude can serve. -/
structure Informed (C : Contract W) (lL lC : C.Law) : Prop where
  no_worse : ∀ s b, C.welfare lL s b ≤ C.welfare lC s b
  some_gain : ∃ s b, C.welfare lL s b < C.welfare lC s b

/-- **Certification is the least restrictive correction; licensing is then not justified** (006.22; every chooser). -/
theorem Informed.licensing_not_justified {lL lC : C.Law} (h : Informed C lL lC) (hlC : lC ∈ C.feasible) :
    ¬ C.Justified lL :=
  Contract.not_justified_of_better hlC h.no_worse h.some_gain

/-- **Certification is superior to licensing** in an informed market (every chooser weakly, the utilitarian
strictly). -/
theorem Informed.superior {lL lC : C.Law} (h : Informed C lL lC) : C.Superior lC lL :=
  Contract.superior_of_paretoBetter ⟨h.no_worse, h.some_gain⟩

end Licensing

/-! ## 10. Public production against contracting out (006.56; Hart, Shleifer and Vishny 1997) -/

section Production

/-- **The social surplus of cost-cutting `x`** in a public service: it saves `σ x`, lowers quality that no contract
can specify by `θ x`, and takes effort `x²/2`. -/
noncomputable def hsv (σ θ x : ℝ) : ℝ := (σ - θ) * x - x ^ 2 / 2

/-- **The private contractor's choice** (clean). Owning the savings and bearing none of the quality loss, it chooses
`x = σ`: no other level pays it more. -/
theorem contractor_choice (σ x : ℝ) : σ * x - x ^ 2 / 2 ≤ σ * σ - σ ^ 2 / 2 := by
  nlinarith [sq_nonneg (x - σ)]

/-- **The public employee's choice** (clean). Without residual rights it keeps only the share `λ` of the savings, and
chooses `x = λ σ`. -/
theorem employee_choice (lam σ x : ℝ) : lam * σ * x - x ^ 2 / 2 ≤ lam * σ * (lam * σ) - (lam * σ) ^ 2 / 2 := by
  nlinarith [sq_nonneg (x - lam * σ)]

/-- **The efficient level** is `σ − θ` (clean). -/
theorem efficient_choice (σ θ x : ℝ) : hsv σ θ x ≤ hsv σ θ (σ - θ) := by
  unfold hsv
  nlinarith [sq_nonneg (x - (σ - θ))]

/-- **The gap between public and private provision** (clean, exact): `hsv σ θ (λ σ) − hsv σ θ σ =
(1 − λ) σ (θ − (1 − λ) σ / 2)`. -/
theorem hsv_gap (σ θ lam : ℝ) : hsv σ θ (lam * σ) - hsv σ θ σ = (1 - lam) * σ * (θ - (1 - lam) * σ / 2) := by
  unfold hsv
  ring

/-- **Hart, Shleifer and Vishny: public provision is better exactly where the quality loss is large** (clean, exact).
With savings per unit `σ > 0` and the employee's share `λ < 1`, the public employee's choice gives more surplus than
the contractor's iff the quality loss per unit of cost-cutting exceeds `(1 − λ) σ / 2`. (In a prison the quality lost
includes the inmates' suffering, which counts unweighted by standing, P5; in policing, force.) -/
theorem public_better_iff {σ θ lam : ℝ} (hσ : 0 < σ) (hl : lam < 1) :
    hsv σ θ σ < hsv σ θ (lam * σ) ↔ (1 - lam) * σ / 2 < θ := by
  have h := hsv_gap σ θ lam
  have hpos : 0 < (1 - lam) * σ := mul_pos (by linarith) hσ
  constructor
  · intro hlt
    have : 0 < (1 - lam) * σ * (θ - (1 - lam) * σ / 2) := by linarith
    have := pos_of_mul_pos_right this hpos.le
    linarith
  · intro hθ
    have : 0 < (1 - lam) * σ * (θ - (1 - lam) * σ / 2) := mul_pos hpos (by linarith)
    linarith

/-- **The contractor cuts too much** (clean): with any quality loss (`θ > 0`) its choice `σ` exceeds the efficient
`σ − θ`. -/
theorem contractor_overcuts {σ θ : ℝ} (hθ : 0 < θ) : σ - θ < σ := by linarith

/-- **Where quality can be contracted, contracting out is efficient** (clean). If the contract prices the quality loss
(the contractor pays `θ` per unit of cost-cutting), the contractor chooses `σ − θ`, the efficient level, which is no
worse than the public employee's choice. -/
theorem contractible_private_best (σ θ lam : ℝ) :
    (∀ x, (σ - θ) * x - x ^ 2 / 2 ≤ (σ - θ) * (σ - θ) - (σ - θ) ^ 2 / 2) ∧
      hsv σ θ (lam * σ) ≤ hsv σ θ (σ - θ) :=
  ⟨fun x => contractor_choice (σ - θ) x, efficient_choice σ θ _⟩

variable {W : World} {C : Contract W}

/-- **The veil rejects contracting out where public provision has the larger surplus** (006.56; every chooser, given
transfers). If the group `G` (users of the service, those it holds, those who pay for it, the providers) gets a common
part plus the surplus of the cost-cutting chosen, the contractor choosing `σ` and the employee `λ σ`, and the quality
loss is large, `θ > (1 − λ) σ / 2`, then with transfers within `G` contracting out (`lK`) is not justified when public
provision (`lG`) is feasible and no one outside `G` is better off under `lK`. -/
theorem contracting_out_not_justified [Nonempty C.State] {G : Finset W.Being} {lK lG : C.Law} (hTU : C.TU G)
    (hlG : lG ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lG s b) {base : C.State → ℝ}
    {σ θ lam : ℝ} (hσ : 0 < σ) (hl : lam < 1) (hθ : (1 - lam) * σ / 2 < θ)
    (hK : ∀ s, C.total G lK s = base s + hsv σ θ σ) (hG : ∀ s, C.total G lG s = base s + hsv σ θ (lam * σ)) :
    ¬ C.Justified lK := by
  have hlt := (public_better_iff hσ hl).2 hθ
  obtain ⟨s⟩ := (inferInstance : Nonempty C.State)
  refine MarketFailures.not_justified_of_total_lt hTU hlG hout (fun s => ?_) ⟨s, ?_⟩
  · rw [hK, hG]; linarith
  · rw [hK, hG]; linarith

/-- **And public production where quality is contractible is not justified** (006.56; every chooser, given transfers):
with the quality loss priced in the contract the contractor reaches the efficient level `σ − θ`; where that is strictly
better than the employee's `λ σ`, public production is rejected. -/
theorem public_not_justified_of_contractible [Nonempty C.State] {G : Finset W.Being} {lK lG : C.Law}
    (hTU : C.TU G) (hlK : lK ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lG s b ≤ C.welfare lK s b)
    {base : C.State → ℝ} {σ θ lam : ℝ} (hne : lam * σ ≠ σ - θ)
    (hK : ∀ s, C.total G lK s = base s + hsv σ θ (σ - θ)) (hG : ∀ s, C.total G lG s = base s + hsv σ θ (lam * σ)) :
    ¬ C.Justified lG := by
  have hlt : hsv σ θ (lam * σ) < hsv σ θ (σ - θ) := by
    have h := efficient_choice σ θ (lam * σ)
    rcases h.lt_or_eq with h | h
    · exact h
    · exfalso
      have e : hsv σ θ (σ - θ) - hsv σ θ (lam * σ) = (lam * σ - (σ - θ)) ^ 2 / 2 := by unfold hsv; ring
      have : (lam * σ - (σ - θ)) ^ 2 / 2 = 0 := by rw [← e, h, sub_self]
      have : lam * σ - (σ - θ) = 0 := by nlinarith [sq_nonneg (lam * σ - (σ - θ))]
      exact hne (by linarith)
  obtain ⟨s⟩ := (inferInstance : Nonempty C.State)
  refine MarketFailures.not_justified_of_total_lt hTU hlK hout (fun s => ?_) ⟨s, ?_⟩
  · rw [hK, hG]; linarith
  · rw [hK, hG]; linarith

end Production

/-! ## 11. Models: the premises consistent with G3, and needed

Every model is a contract over three persons of any kinds but animals (`Worlds.pers 3 kd hna`), one bad person per
state, every state of weight 1 (`Worlds.mk3`; the two-law helpers are `Worlds.Two3`); every axiom of `Lex.Axioms` holds, and G3 (bad actors a
minority, each person bad with chance 1/3). Every result holds whatever the persons' kinds (individual, AI, merged
being). -/

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff badJ card_badJ)
open Worlds.Two3 (M M_badMinority M_justified_iff M_value M_mass M_pBad sum_states disj0_12 disj0_2 M_verdict)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

open Classical in
/-- The chance of an event for a being in the two-law model, written out over the three states. -/
theorem M_courtsMass (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) (E : Fin 3 × Unit → Fin 3 → Prop) (b : Fin 3) :
    Courts.mass (M (kd := kd) (hna := hna) w) E b =
      (if E (0, ()) b then 1 else 0) + (if E (1, ()) b then 1 else 0) + (if E (2, ()) b then 1 else 0) := by
  unfold Courts.mass
  exact sum_states (fun s => if E s b then (1 : ℝ) else 0)

/-! ### Compensation for honest error (§1) -/

/-- Model EC: person 0 suffers an honest error (a loss of 1) in the state `(0, ())`; persons 1 and 2 pay the general
revenue. Without compensation (`false`) person 0 is at `−2` there and `−1` elsewhere; with compensation (`true`) it is
at `−1` throughout, and persons 1 and 2 pay `1/2` each in that state. -/
noncomputable def wEC (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 0 then (if l then -1 else (if s.1 = 0 then -2 else -1))
  else (if l then (if s.1 = 0 then -1 / 2 else 0) else 0)

/-- The compensation of model EC as an `ErrorComp`: full compensation of the established loss, paid by persons 1
and 2. -/
noncomputable def ecEC : ErrorComp (M (kd := kd) (hna := hna) wEC) false true where
  injured := {0}
  payers := {1, 2}
  disjoint := disj0_12
  t := -1
  w _ := -1
  L _ := 1
  k _ := 1
  w_le _ _ := le_rfl
  k_nonneg _ := zero_le_one
  k_le _ _ := le_rfl
  err s _ := s.1 = 0
  found s _ := s.1 = 0
  found_err _ _ h := h
  injured_l s b hb := by
    rw [Finset.mem_singleton.1 hb]
    rcases s with ⟨j, u⟩
    change wEC false (j, u) 0 = _
    fin_cases j <;> norm_num [wEC]
  injured_l' s b hb := by
    rw [Finset.mem_singleton.1 hb]
    rcases s with ⟨j, u⟩
    change wEC true (j, u) 0 = wEC false (j, u) 0 + _
    fin_cases j <;> norm_num [wEC]
  tax s _ := if s.1 = 0 then 1 / 2 else 0
  tax_nonneg s _ := by split_ifs <;> norm_num
  payer_l' s j hj := by
    rcases s with ⟨i, u⟩
    change wEC true (i, u) j = wEC false (i, u) j - _
    have hj0 : j ≠ 0 := by intro h; subst h; simp at hj
    fin_cases i <;> norm_num [wEC, hj0]
  other s b hb hj := by
    exfalso
    fin_cases b <;> simp_all

/-- In model EC the compensation is progressive: the payers stay at or above `−1`, which no injured being exceeds. -/
theorem ecEC_progressive : (ecEC (kd := kd) (hna := hna)).toTransfer.Progressive := by
  intro s j hj
  rcases s with ⟨i, u⟩
  change (-1 : ℝ) ≤ wEC true (i, u) j
  have hj0 : j ≠ 0 := by intro h; subst h; simp [ErrorComp.toTransfer, ecEC] at hj
  fin_cases i <;> norm_num [wEC, hj0]

/-- In model EC the relief is 1: a loss of 1, found in one state of weight 1. -/
theorem ecEC_relief : (ecEC (kd := kd) (hna := hna)).toTransfer.relief = 1 := by
  rw [ErrorComp.relief_eq]
  change ∑ b ∈ ({0} : Finset (Fin 3)), (1 : ℝ) * (1 * Courts.mass (M (kd := kd) (hna := hna) wEC)
    (fun s _ => s.1 = 0) b) = 1
  rw [Finset.sum_singleton, M_courtsMass]
  norm_num

/-- In model EC the levy is 1: persons 1 and 2 pay `1/2` each in one state. -/
theorem ecEC_levy : (ecEC (kd := kd) (hna := hna)).toTransfer.levy = 1 := by
  change ∑ j ∈ ({1, 2} : Finset (Fin 3)), (1 : ℝ) * ∑ s : Fin 3 × Unit, (1 : ℝ) *
    (if s.1 = 0 then 1 / 2 else 0) = 1
  rw [Finset.sum_pair (by decide), sum_states]
  norm_num

/-- **Compensation for honest error, consistent with G3 (model EC).** Whatever the kinds of the three persons, the
compensation is progressive, its levy equals its relief (the utilitarian is indifferent), and the law that compensates
is justified while the law that leaves the established loss where it fell is not (`ErrorComp.superior`: the chooser
`min (·) (−1)` strictly prefers compensation). -/
theorem ec_model :
    BadMinority (M (kd := kd) (hna := hna) wEC) ∧ (ecEC (kd := kd) (hna := hna)).toTransfer.Progressive ∧
      (ecEC (kd := kd) (hna := hna)).toTransfer.levy = (ecEC (kd := kd) (hna := hna)).toTransfer.relief ∧
      (M (kd := kd) (hna := hna) wEC).Justified true ∧ ¬ (M (kd := kd) (hna := hna) wEC).Justified false := by
  have hs : (M (kd := kd) (hna := hna) wEC).Superior true false :=
    ErrorComp.superior _ ecEC_progressive (by rw [ecEC_levy, ecEC_relief]) (by rw [ecEC_relief]; norm_num)
  exact ⟨M_badMinority _, ecEC_progressive, by rw [ecEC_levy, ecEC_relief], M_verdict (l := true) hs⟩

/-- Model ECr: as model EC, but the injured person 0 is better off than the payers: it is at `0` without error and
`−1` with it, and persons 1 and 2 are at `−2`, paying `1/2` each when compensation is paid. -/
noncomputable def wECr (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 0 then (if l then 0 else (if s.1 = 0 then -1 else 0))
  else (if l then (if s.1 = 0 then -5 / 2 else -2) else -2)

/-- The compensation of model ECr as an `ErrorComp`, with the level `t = 0`. -/
noncomputable def ecECr : ErrorComp (M (kd := kd) (hna := hna) wECr) false true where
  injured := {0}
  payers := {1, 2}
  disjoint := disj0_12
  t := 0
  w _ := 0
  L _ := 1
  k _ := 1
  w_le _ _ := le_rfl
  k_nonneg _ := zero_le_one
  k_le _ _ := le_rfl
  err s _ := s.1 = 0
  found s _ := s.1 = 0
  found_err _ _ h := h
  injured_l s b hb := by
    rw [Finset.mem_singleton.1 hb]
    rcases s with ⟨j, u⟩
    change wECr false (j, u) 0 = _
    fin_cases j <;> norm_num [wECr]
  injured_l' s b hb := by
    rw [Finset.mem_singleton.1 hb]
    rcases s with ⟨j, u⟩
    change wECr true (j, u) 0 = wECr false (j, u) 0 + _
    fin_cases j <;> norm_num [wECr]
  tax s _ := if s.1 = 0 then 1 / 2 else 0
  tax_nonneg s _ := by split_ifs <;> norm_num
  payer_l' s j hj := by
    rcases s with ⟨i, u⟩
    change wECr true (i, u) j = wECr false (i, u) j - _
    have hj0 : j ≠ 0 := by intro h; subst h; simp at hj
    fin_cases i <;> norm_num [wECr, hj0]
  other s b hb hj := by
    exfalso
    fin_cases b <;> simp_all

/-- **Progressive funding is needed for compensation (model ECr).** With G3, the compensation of model ECr is not
progressive (the payers end below the level the injured reach), its levy equals its relief, and the law without
compensation is justified: the cautious chooser `min (·) (−2)` strictly prefers it. Compensation from those poorer
than the injured is not required by the veil (as `ThreeActors.Courts3.progressive_needed` for court reforms). -/
theorem ec_progressive_needed :
    BadMinority (M (kd := kd) (hna := hna) wECr) ∧ ¬ (ecECr (kd := kd) (hna := hna)).toTransfer.Progressive ∧
      (M (kd := kd) (hna := hna) wECr).Justified false := by
  refine ⟨M_badMinority _, fun hp => ?_, (M_justified_iff _ false).2 ?_⟩
  · have := hp ((0 : Fin 3), ()) 1 (by simp [ErrorComp.toTransfer, ecECr])
    change (0 : ℝ) ≤ wECr true ((0 : Fin 3), ()) 1 at this
    norm_num [wECr] at this
  · refine Contract.not_superior_of_lt (chooser_min (-2)) (Filter.Eventually.of_forall fun T => ?_)
    rw [M_value, M_value, sum_states, sum_states]
    norm_num [wECr]

/-! ### Disclosure, and the exception for privacy (§4) -/

/-- Model DS: person 0 is governed by an office held by person 1; in the state `(1, ())`, where person 1 is bad, the
office misuses its power against person 0 (a loss of 1) unless the act is disclosed and stopped. Disclosure (`true`)
detects it always and costs person 2 the amount `c` in every state (the cost of publishing, or a privacy loss of the
being whose data the record holds). -/
noncomputable def wDS (c : ℝ) (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 0 then (if l then -1 else (if s.1 = 1 then -2 else -1))
  else if b = 2 then (if l then -c else 0) else 0

/-- Disclosure in model DS as a court reform: the misuse is the wrong, disclosure detects it. -/
noncomputable def rDS (c : ℝ) (hc : 0 ≤ c) : Courts.Reform (M (kd := kd) (hna := hna) (wDS c)) false true where
  parties := {0}
  payers := {2}
  disjoint := disj0_2
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  wrong s _ := s.1 = 1
  wrong' s _ := s.1 = 1 ∧ ¬ True
  party_l s b hb := by
    rw [Finset.mem_singleton.1 hb]
    rcases s with ⟨j, u⟩
    change wDS c false (j, u) 0 = _
    fin_cases j <;> norm_num [wDS]
  party_l' s b hb := by
    rw [Finset.mem_singleton.1 hb]
    rcases s with ⟨j, u⟩
    change wDS c true (j, u) 0 = _
    fin_cases j <;> norm_num [wDS]
  cost _ _ := c
  cost_nonneg _ _ := hc
  payer_l' s j hj := by
    rw [Finset.mem_singleton.1 hj]
    rcases s with ⟨i, u⟩
    change wDS c true (i, u) 2 = wDS c false (i, u) 2 - c
    simp [wDS]
  other s b hb hj := by
    have hb1 : b = 1 := by fin_cases b <;> simp_all
    subst hb1
    rcases s with ⟨i, u⟩
    change wDS c true (i, u) 1 = wDS c false (i, u) 1
    simp [wDS]

/-- In model DS disclosure costs `3 c` in all. -/
theorem rDS_burden (c : ℝ) (hc : 0 ≤ c) : (rDS (kd := kd) (hna := hna) c hc).burden = 3 * c := by
  change ∑ j ∈ ({2} : Finset (Fin 3)), (1 : ℝ) * ∑ s : Fin 3 × Unit, (1 : ℝ) * c = 3 * c
  simp

/-- In model DS disclosure prevents a loss of 1 in all. -/
theorem rDS_gain (c : ℝ) (hc : 0 ≤ c) : (rDS (kd := kd) (hna := hna) c hc).gain = 1 := by
  change ∑ b ∈ ({0} : Finset (Fin 3)), (1 : ℝ) * 1 * (Courts.mass (M (kd := kd) (hna := hna) (wDS c))
    (fun s _ => s.1 = 1) b - Courts.mass (M (kd := kd) (hna := hna) (wDS c)) (fun s _ => s.1 = 1 ∧ ¬ True) b) = 1
  rw [Finset.sum_singleton, M_courtsMass, M_courtsMass]
  norm_num

/-- In model DS the cost of disclosure is progressive when `c ≤ 1`. -/
theorem rDS_progressive {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) : (rDS (kd := kd) (hna := hna) c hc).Progressive := by
  intro s j hj
  rw [Finset.mem_singleton.1 hj]
  rcases s with ⟨i, u⟩
  change (-1 : ℝ) ≤ wDS c true (i, u) 2
  simp [wDS]
  exact hc1

/-- **Disclosure, consistent with G3 (model DS, `c = 1/4`).** Whatever the kinds of the three persons, disclosure is
superior (`disclosure_superior`): the law of disclosure is justified, secrecy is not. -/
theorem ds_model :
    BadMinority (M (kd := kd) (hna := hna) (wDS (1 / 4))) ∧
      (M (kd := kd) (hna := hna) (wDS (1 / 4))).Justified true ∧
      ¬ (M (kd := kd) (hna := hna) (wDS (1 / 4))).Justified false := by
  have hc : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hs : (M (kd := kd) (hna := hna) (wDS (1 / 4))).Superior true false := by
    refine disclosure_superior (rDS (1 / 4) hc) (det := fun _ => True) (fun _ _ => Iff.rfl)
      (rDS_progressive hc (by norm_num)) ?_
    rw [rDS_burden]
    change 3 * (1 / 4 : ℝ) < ∑ b ∈ ({0} : Finset (Fin 3)), (1 : ℝ) * 1 *
      Courts.mass (M (kd := kd) (hna := hna) (wDS (1 / 4))) (fun s _ => s.1 = 1 ∧ True) b
    rw [Finset.sum_singleton, M_courtsMass]
    norm_num
  exact ⟨M_badMinority _, M_verdict (l := true) hs⟩

/-- **Worth its cost is needed: the exception for privacy (model DS, `c = 1/2`).** Where the cost of disclosure,
counting the privacy loss of the being whose data the record holds, exceeds the misuse it uncovers, disclosure is not
superior (`privacy_exception`) and secrecy is justified, with G3. -/
theorem privacy_needed :
    BadMinority (M (kd := kd) (hna := hna) (wDS (1 / 2))) ∧
      (M (kd := kd) (hna := hna) (wDS (1 / 2))).Justified false := by
  have hc : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine ⟨M_badMinority _, (M_justified_iff _ false).2 ?_⟩
  exact privacy_exception (rDS (1 / 2) hc) (by rw [rDS_gain, rDS_burden]; norm_num)

/-! ### Procurement: rules against discretion (§8) -/

/-- Model PR: persons 0 and 1 are the public, person 2 the procuring official. Under discretion (`false`), in the state
`(2, ())`, where the official is bad, it sells the contract and each of the public loses 3; under rules (`true`), each
of the public loses `ρ` in every state (the quality a rule cannot specify). -/
noncomputable def wPR (ρ : ℝ) (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 2 then 0 else (if l then -ρ else (if s.1 = 2 then -3 else 0))

open Classical in
/-- Model PR is an instance of `PublicDebt.Audit`: the rule audits the official's discretion. -/
theorem audit_PR (ρ : ℝ) :
    PublicDebt.Audit (M (kd := kd) (hna := hna) (wPR ρ)) {0, 1} false true 0 3 ρ
      ((M (kd := kd) (hna := hna) (wPR ρ)).bad · 2) where
  none s b hb := by
    rcases s with ⟨i, u⟩
    have hb2 : b ≠ 2 := by intro h; subst h; simp at hb
    change wPR ρ false (i, u) b = if badJ (i, u) 2 then 0 - 3 else 0
    fin_cases i <;> simp [wPR, hb2, badJ]
  audited s b hb := by
    have hb2 : b ≠ 2 := by intro h; subst h; simp at hb
    change wPR ρ true s b = 0 - ρ
    simp [wPR, hb2]
  outside s b hb := by
    have hb2 : b = 2 := by fin_cases b <;> simp_all
    subst hb2
    change wPR ρ true s 2 = wPR ρ false s 2
    simp [wPR]

/-- **Rules against discretion, consistent with G3 (model PR, `ρ = 1/2`).** Whatever the kinds of the three persons,
the rule costs `3/2` in all against an expected sale of 3: the rule is justified and discretion is not
(`rules_superior`). -/
theorem procurement_model :
    BadMinority (M (kd := kd) (hna := hna) (wPR (1 / 2))) ∧
      (M (kd := kd) (hna := hna) (wPR (1 / 2))).Justified true ∧
      ¬ (M (kd := kd) (hna := hna) (wPR (1 / 2))).Justified false := by
  have h := rules_superior (audit_PR (kd := kd) (hna := hna) (1 / 2)) (by rw [M_mass, M_pBad]; norm_num)
    (by simp) (Set.mem_univ _)
  exact ⟨M_badMinority _, M_verdict (l := true) h.1⟩

/-- **The cost condition is needed (model PR, `ρ = 2`):** where quality the rule cannot specify is worth more than the
expected sale, the rule is not superior and discretion is justified, with G3 (`discretion_kept`). -/
theorem discretion_needed :
    BadMinority (M (kd := kd) (hna := hna) (wPR 2)) ∧ (M (kd := kd) (hna := hna) (wPR 2)).Justified false := by
  refine ⟨M_badMinority _, (M_justified_iff _ false).2 ?_⟩
  exact discretion_kept (audit_PR (kd := kd) (hna := hna) 2) (by rw [M_mass, M_pBad]; norm_num) (by simp)

/-! ### Licensing against certification (§9) -/

/-- Model LC: person 0 buys a service, person 1 provides it at low quality, person 2 is a third party. Under licensing
(`false`) person 1 may not practise and person 0 buys the dearer high-quality service: `(−1, −1, 0)`. Under
certification (`true`) person 0 buys the certified low-quality service it prefers and person 1 practises:
`(−1/2, −1/2, −h)`, the third party bearing the harm `h` of low quality. -/
noncomputable def wLC (h : ℝ) (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 2 then -h else -1 / 2) else (if b = 2 then 0 else -1)

/-- **An informed market, consistent with G3 (model LC, `h = 0`).** Whatever the kinds of the three persons, premise
`Informed` holds, certification is justified and licensing is not. -/
theorem licensing_model :
    BadMinority (M (kd := kd) (hna := hna) (wLC 0)) ∧ Informed (M (kd := kd) (hna := hna) (wLC 0)) false true ∧
      (M (kd := kd) (hna := hna) (wLC 0)).Justified true ∧ ¬ (M (kd := kd) (hna := hna) (wLC 0)).Justified false := by
  have hI : Informed (M (kd := kd) (hna := hna) (wLC 0)) false true := by
    refine ⟨fun s b => ?_, ⟨((0 : Fin 3), ()), 0, ?_⟩⟩
    · change wLC 0 false s b ≤ wLC 0 true s b
      fin_cases b <;> norm_num [wLC]
    · change wLC 0 false ((0 : Fin 3), ()) 0 < wLC 0 true ((0 : Fin 3), ()) 0
      norm_num [wLC]
  exact ⟨M_badMinority _, hI, M_verdict (l := true) hI.superior⟩

/-- **No harm to third parties is needed (model LC, `h = 2`).** Where the low-quality service harms a third party by
more than the buyer and the practitioner gain from it, licensing is justified, with G3: the utilitarian strictly
prefers it. -/
theorem harm_needed :
    BadMinority (M (kd := kd) (hna := hna) (wLC 2)) ∧ (M (kd := kd) (hna := hna) (wLC 2)).Justified false := by
  refine ⟨M_badMinority _, (M_justified_iff _ false).2 ?_⟩
  refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_)
  rw [M_value, M_value, sum_states, sum_states]
  norm_num [wLC]

/-! ### Standing (§5) -/

/-- Model ST: person 0 funds the office, person 1 is a being the act does not affect, person 2 is untouched. Under
popular standing (`false`), in the state `(1, ())`, where person 1 is bad, it sues from malice: the suit costs person 0
the amount 1 and person 1 its own filing cost `1/2`; with standing for the affected (`true`) nothing happens. With
`D > 0`, the affected-only law leaves a diffuse wrong of `D` to person 0 unreviewed in that state, which the suit
would have stopped. -/
noncomputable def wST (D : ℝ) (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if s.1 = 1 then (if l then (if b = 0 then -D else 0) else (if b = 0 then -1 else if b = 1 then -1 / 2 else 0))
  else 0

/-- **Standing for the affected, consistent with G3 (model ST, `D = 0`).** Whatever the kinds of the three persons,
popular standing is not justified (`popular_standing_not_justified`) and standing for the affected is. -/
theorem standing_model :
    BadMinority (M (kd := kd) (hna := hna) (wST 0)) ∧ (M (kd := kd) (hna := hna) (wST 0)).Justified true ∧
      ¬ (M (kd := kd) (hna := hna) (wST 0)).Justified false := by
  classical
  have hnj : ¬ (M (kd := kd) (hna := hna) (wST 0)).Justified false := by
    refine popular_standing_not_justified (C := M (kd := kd) (hna := hna) (wST 0)) (lA := true) (lP := false)
      (G := {0}) (x := 1) (κ := 1) trivial one_pos (by simp) (Set.mem_univ _) (fun s b hb => ?_) (fun s b hb => ?_)
    · rw [Finset.mem_singleton.1 hb]
      rcases s with ⟨i, u⟩
      change wST 0 false (i, u) 0 = wST 0 true (i, u) 0 - if badJ (i, u) 1 then 1 else 0
      fin_cases i <;> norm_num [wST, badJ]
    · rcases s with ⟨i, u⟩
      change wST 0 false (i, u) b ≤ wST 0 true (i, u) b
      fin_cases i <;> fin_cases b <;> norm_num [wST]
  refine ⟨M_badMinority _, (M_justified_iff _ true).2 fun hs => ?_, hnj⟩
  have hs' : ¬ (M (kd := kd) (hna := hna) (wST 0)).Superior false true := by
    intro h
    exact Contract.not_superior_of_le (fun s b => by
      rcases s with ⟨i, u⟩
      change wST 0 false (i, u) b ≤ wST 0 true (i, u) b
      fin_cases i <;> fin_cases b <;> norm_num [wST]) h
  exact hs' hs

/-- **"Nothing else differs" is needed (model ST, `D = 2`):** where the suit of a being the act does not affect stops
a wrong that no affected being would bring to court, popular standing is justified, with G3: the utilitarian strictly
prefers it. Hence association standing and trustees for diffuse harms (`association_sues`) are part of the rule. -/
theorem standing_needed :
    BadMinority (M (kd := kd) (hna := hna) (wST 2)) ∧ (M (kd := kd) (hna := hna) (wST 2)).Justified false := by
  refine ⟨M_badMinority _, (M_justified_iff _ false).2 ?_⟩
  refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_)
  rw [M_value, M_value]
  rw [sum_states, sum_states]
  norm_num [wST]

/-! ### Review, reasons and merit as court reforms (§§4, 6, 7): `ThreeActors.Courts3`'s model -/

/-- **The review standard, consistent with G3** (the three-person court model of `ThreeActors.Courts3`, rates of wrong
decisions `1/2` and `1/4`, cost `1/8`, progressively funded). In it G3 holds and de novo review is superior to
deference (`de_novo_superior`, with the agency at capture `1/3` and honest error `1/4`, the court at `1/5` and `1/16`).
The same model carries the duty to give reasons (`reasons_model`) and merit with tenure (`merit_model`). Where the cost
exceeds `1/4` none of the three is required (`ThreeActors.Courts3.worth_needed`); where it falls on the litigant none is
(`ThreeActors.Courts3.progressive_needed`). -/
theorem reform_models :
    BadMinority (ThreeActors.Courts3.CD (1 / 8) (by norm_num) Set.univ) ∧
      (ThreeActors.Courts3.CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := ThreeActors.Courts3.RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hc : ∀ b ∈ (ThreeActors.Courts3.RD (1 / 8) (by norm_num) Set.univ).parties, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) b :=
    fun _ _ => zero_le_one
  have hr := ThreeActors.Courts3.RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have hb : (ThreeActors.Courts3.RD (1 / 8) (by norm_num) Set.univ).burden = 1 / 8 :=
    ThreeActors.Courts3.RD_burden _ _
  have hs : (ThreeActors.Courts3.RD (1 / 8) (by norm_num) Set.univ).stake (fun _ => 1) = 1 :=
    ThreeActors.Courts3.RD_stake _ _
  have e1 : finalErr (1 / 3) (1 / 4) = 1 / 2 := by norm_num [finalErr]
  have e2 : finalErr (1 / 5) (1 / 16) = 1 / 4 := by norm_num [finalErr]
  refine ⟨ThreeActors.Courts3.court_badMinority _ _ _ _ _ _ _, ?_⟩
  exact de_novo_superior _ hp hc (pA := 1 / 3) (eA := 1 / 4) (pC := 1 / 5) (eC := 1 / 16)
    (fun b hb' => by rw [e1, e2]; exact hr b hb') (by rw [e1, e2]; norm_num) (by rw [e1, e2, hb, hs]; norm_num)

/-- **The duty to give reasons, consistent with G3** (the model of `reform_models`): with `e = 3/4` and the catch rate
rising from `1/3` to `2/3`, the duty is superior (`reasons_superior`). -/
theorem reasons_model : (ThreeActors.Courts3.CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := ThreeActors.Courts3.RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hr := ThreeActors.Courts3.RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have e1 : Courts.errAfter (3 / 4) (1 / 3) 0 1 = 1 / 2 := by norm_num [errAfter_one]
  have e2 : Courts.errAfter (3 / 4) (2 / 3) 0 1 = 1 / 4 := by norm_num [errAfter_one]
  refine reasons_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (e := 3 / 4) (r := 1 / 3)
    (r' := 2 / 3) (e' := 0) (e'' := 0) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (fun b hb' => by rw [e1, e2]; exact hr b hb') ?_
  rw [ThreeActors.Courts3.RD_burden, ThreeActors.Courts3.RD_stake]
  norm_num

/-- **Merit with tenure, consistent with G3** (the model of `reform_models`): with `eP = 1/3`, `β = 1/4`, `eM = 1/4`,
merit with tenure is superior to patronage (`merit_superior`). -/
theorem merit_model : (ThreeActors.Courts3.CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := ThreeActors.Courts3.RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hr := ThreeActors.Courts3.RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have e1 : (1 / 3 : ℝ) + 1 / 4 * (1 - 1 / 3) = 1 / 2 := by norm_num
  refine merit_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (eP := 1 / 3) (eM := 1 / 4)
    (β := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (fun b hb' => by rw [e1]; exact hr b hb') ?_
  rw [ThreeActors.Courts3.RD_burden, ThreeActors.Courts3.RD_stake]
  norm_num

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias M := Worlds.Two3.M
@[deprecated (since := "2026-12-11")] alias M_badMinority := Worlds.Two3.M_badMinority
@[deprecated (since := "2026-12-11")] alias M_justified_iff := Worlds.Two3.M_justified_iff
@[deprecated (since := "2026-12-11")] alias M_value := Worlds.Two3.M_value
@[deprecated (since := "2026-12-11")] alias M_mass := Worlds.Two3.M_mass
@[deprecated (since := "2026-12-11")] alias M_pBad := Worlds.Two3.M_pBad
@[deprecated (since := "2026-12-11")] alias sum_states := Worlds.Two3.sum_states
@[deprecated (since := "2026-12-11")] alias disj0_12 := Worlds.Two3.disj0_12
@[deprecated (since := "2026-12-11")] alias disj0_2 := Worlds.Two3.disj0_2
@[deprecated (since := "2026-12-11")] alias M_verdict := Worlds.Two3.M_verdict

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias ErrorComp := Courts.ErrorComp
@[deprecated (since := "2026-12-11")] alias ErrorComp.toTransfer := Courts.ErrorComp.toTransfer
@[deprecated (since := "2026-12-11")] alias ErrorComp.relief_eq := Courts.ErrorComp.relief_eq
@[deprecated (since := "2026-12-11")] alias ErrorComp.superior := Courts.ErrorComp.superior
@[deprecated (since := "2026-12-11")] alias ErrorComp.uncompensated_not_justified := Courts.ErrorComp.uncompensated_not_justified
@[deprecated (since := "2026-12-11")] alias ErrorComp.prefers_iff := Courts.ErrorComp.prefers_iff
@[deprecated (since := "2026-12-11")] alias mass_le_of_imp := Courts.mass_le_of_imp
@[deprecated (since := "2026-12-11")] alias mass_sub_undetected := Courts.mass_sub_undetected
@[deprecated (since := "2026-12-11")] alias finalErr := Courts.finalErr
@[deprecated (since := "2026-12-11")] alias finalErr_mono := Courts.finalErr_mono
@[deprecated (since := "2026-12-11")] alias capture_eq := Courts.capture_eq
@[deprecated (since := "2026-12-11")] alias chanceOf_bad := Contract.chanceOf_bad

end Lex.Administration
