/-
Lex.CommercialFinance: secured transactions, mortgages, receivables, payments and the bankruptcy interface. Its
two premise shapes are in the core: `Saving` and `Costlier` are `Contract.Saving` and `Contract.Costlier`, and Lex.Insolvency's
`Waste`, `Cut`, `Choice` are the core's `Contract.Waste`, `Contract.Cut`, `Contract.Choice` Articles
004.78–004.84 and the contract-level theorem that V124(2) (Lex.Insolvency, 004.48(c)) left [NOT YET DERIVED].

Imports `Lex.Insolvency` only: its tool `Race` and the core's `Waste`, `Cut`, `Choice`,
its credit pricing (`breakEven`, `breakEven_spec`, `breakEven_lt`, `secret_lien_loss`, `notice_restores`) and its model
builder (`Models.mk3u`, `Models.mkT`, three individuals, three states, one bad actor in each, so G3 holds in every
model). PropertyII, ContractsII, Obligations, Securities, CorporationsII and TortsII are cited, not imported: no
declaration of theirs is needed in a proof.

Premises: the veil (`Contract.Justified`, the one normative axiom); G and G3; I (I1, I2); the adopted premises that malice
is not counted and that redistribution corrects a market failure (the core's one transfers premise, read here, as in
Lex.Insolvency, as the price and terms of credit). Results hold for every chooser (every increasing concave `φ`:
Rawls and Harsanyi at once) unless they say otherwise.

**Tools** (section 1). Two premise shapes, both used throughout:
* `Contract.Saving C l l' d κ`: under `l'` one being `d` (the debtor, a lender) saves `κ ≥ 0`, positive
  somewhere, and nobody is worse off. Then `l` is not justified, for every chooser, with no transfers needed
  (`Saving.not_justified`).
* `Contract.Costlier C G l l' κ`: `l` costs the group `G` (debtor, creditors, buyers, account debtors) `κ`
  more in total, state by state, and nobody outside gains. Then `l` is waste (`Costlier.waste`): not justified for
  every chooser given transfers (`Costlier.not_justified`), rejected by the utilitarian without them
  (`Costlier.not_superior`); the transfers premise is needed for the every-chooser form
  (`Models.costlier_transfers_needed`).
* The cheaper avoider (`bearerCost`, `loss_to_cheaper_avoider`): a loss put on the party that avoids it more cheaply
  costs strictly less, wherever avoiding is worth it.

**Derived.**
* (004.78) **Attachment and perfection; notice filing.** A secret lien is a pure transfer from later lenders who
  cannot price it (`secret_lien_transfer`, with Lex.Insolvency's `secret_lien_loss`); a self-interested debtor grants
  one where the law lets it bind (`selfish_double_pledges`). Where later lenders verify at a cost, the register is
  cheaper eventually (`register_cheaper_iff`, `register_pays_eventually`) and the law of secret liens is rejected for
  every chooser (`secretLien_not_justified`, through `Saving`); where they cannot verify and ration or overprice
  credit instead, given transfers (`hiddenLien_not_justified`, through `Costlier`). This is V124(2) at the level of the
  contract. Notice filing beats transaction filing where filing a notice and asking the debtor cost no more than
  filing and reading the documents (`notice_le_transaction`), and one notice covers every later advance
  (`one_filing_covers`). Possession and control are signals of the same kind: the price depends only on what the
  lender can see (`notice_restores`).
* (004.79) **Priority.** First to file: a lender's rank is known before it lends, so racing buys nothing and a
  self-interested lender does not race (`selfish_no_race`): the race to a register dissipates nothing, unlike
  Barzel's race to a resource. Purchase-money priority cures the first lender's situational monopoly and the debt
  overhang: the purchase-money lender is repaid in full (`newPM_whole`), the first lender is no worse and strictly
  better where the project pays (`firstPM_ge`, `firstPM_gt`), the debtor no worse (`debtorPM_ge`); without it a new
  lender cannot be repaid (`overhang_blocks`) and refuses (`selfish_refuses_overhang`); the law without it is
  rejected for every chooser (`noPM_not_justified`; model `Models.pmsi_consistent`). Buyers in ordinary course and
  the floating lien by the cheaper avoider and one monitor (`loss_to_cheaper_avoider`, `one_monitor_saves`);
  proceeds, because without them a self-interested debtor converts the collateral (`selfish_converts`) and credit
  costs more for everyone (`noProceeds_raises_rate`).
* (004.80) **Enforcement.** Repossession without a court, stopped by the debtor's objection (which sends the case to
  court), costs no more than judicial enforcement and no more than unchecked self-help (`objection_le_judicial`,
  `objection_lt_judicial`, `objection_le_selfHelp`); under I the debtor objects exactly to wrongful repossessions
  (`selfish_objects`, `selfish_no_frivolous`). A creditor paid in full is indifferent to the price
  (`creditor_indifferent`) and undersells (`selfish_undersells`), costing the debtor the difference
  (`undersale_loss`); crediting the debtor with the market value makes it sell well (`marketValue_sells_well`). Strict
  foreclosure keeps the debtor's equity (`strictForeclosure_gain`). Hardware on which a being runs, and necessities,
  fall under the exempt floor (`hardware_floor_superior`, through the core's `Cut`, from Lex.Insolvency).
* (004.81) **Mortgages.** A non-recourse borrower defaults whenever the house is worth less than the debt
  (`nonrecourse_defaults`); with recourse it repays (`recourse_repays`); each strategic default loses the foreclosure
  cost. A conclusive register beats a chain-of-title search once the chain is long enough
  (`chainCost_eq`, `register_eventually_cheaper`).
* (004.82) **Receivables.** Notice to the account debtor by the cheaper avoider; an anti-assignment clause that only
  blocks financing is rejected for every chooser where the assignor reimburses the account debtor's costs
  (`antiAssign_not_justified`, through `Saving`); true sale and remoteness bind others only as registered (as
  004.78).
* (004.83) **Negotiability, letters of credit, funds transfers.** Cut-off of defences, independence of the credit and
  the allocation of payment losses by the cheaper avoider (`loss_to_cheaper_avoider`); against consumers the holder is
  the cheaper avoider. Under pure independence a bad beneficiary presents forged documents (`selfish_presents`); the
  fraud exception makes it unprofitable (`fraud_gain_neg`, `selfish_no_forgery`).
* (004.84) **The bankruptcy interface.** Preferences: a creditor who can grab before the opening gains over its
  pro-rata share (`grab_gain`, `selfish_grabs`); avoidance removes the gain (`selfish_no_grab`), and the law without
  it is the creditors' race extended backward (`preference_not_justified`, Lex.Insolvency's `Race`); a contemporaneous
  exchange takes nothing from the others (`newValue_neutral`). The strong-arm power is the notice rule
  (`strongArm_not_justified`). Executory contracts by the option to assume (`assume_iff`). Setoff of unconnected
  claims is a hidden priority (`setoff_priority`). A stay without adequate protection moves value from the secured
  creditor (`unprotected_stay_loss`); protection restores it (`protected_stay_keeps`). Non-pro-rata exchanges within
  a class are deviations from priority (`selfish_joins_uptier`, `uptier_not_justified`).

**Premises introduced**, each consistent with every axiom and G3 in a model of section 9, and needed where shown:
* `Saving`: consistent (`Models.notice_consistent`, `Models.pmsi_consistent`); the saving is needed
  (`Models.saving_needed`: with none, the secret-lien law is justified).
* `Costlier`: consistent (`Models.costlier_consistent`); the transfers premise is needed for its every-chooser form
  (`Models.costlier_transfers_needed`).
* Reused: the core's `Choice` (`Insolvency.Models.choice_consistent`), `Race` (`Insolvency.Models.race_consistent`,
  `race_needed`), `Cut` (`Insolvency.Models.cut_consistent`, `fairPrice_needed`), `Waste`.

**Not derivable, and the priority rules suggested.**
1. Which signal perfects an interest in which asset (filing, possession, control): every signal that shows the later
   lender its recovery restores the price; the cheapest per asset class is a cost question. Suggested: DEFAULT, the
   cheapest signal per class, with filing always sufficient.
2. The length of the preference period and the threshold below which consumer goods need no filing: ranges.
3. Recourse or non-recourse: both are priced; non-recourse is a stop-loss cover (`Cut`) that every chooser weakly
   prefers only at a fair price that includes the losses of strategic default. Suggested: recourse as the default,
   bounded by discharge and the exempt floor (V149, V150), non-recourse by agreement (the freedom step).
4. Without transfers the choosers split on every `Costlier` result: the utilitarian rejects the costlier law, a
   cautious chooser may not (`Models.costlier_transfers_needed`). Suggested: DEFAULT, the cheaper rule.

**Choices made.** CF1 registration required for every
non-possessory security right, title-based ones (retention of title, security transfer of ownership, fiducie)
included; CF2 objection-stopped self-help; CF3 objective avoidance of preferences; CF4 setoff of unconnected mutual
claims binds other creditors only if registered; CF5 anti-assignment clauses void against assignees where they only
block financing, with the account debtor's costs reimbursed; CF6 holder-in-due-course cut-off not against consumers;
CF7 recourse default; CF8 a conclusive register for land; CF9 strict foreclosure only by agreement after default,
with the surplus at market value returned; CF10 hardware a being runs on under the exempt floor, with notice and a path
to move.
-/

import Lex.Insolvency

open Finset Filter

namespace Lex.CommercialFinance

open Contract (superior_of_paretoBetter not_justified_of_superior not_superior_of_le Transfers total Waste Cut Choice
  Saving Costlier)
open Insolvency (Race breakEven breakEven_spec breakEven_lt)

/-! ## 1. Tools

The two premise shapes of this module, `Saving` and `Costlier`, are in the core
(`Contract.Saving`, `Contract.Costlier`), with their lemmas. -/

section Avoider

/-- **The cost of a loss rule.** The party that bears a loss either avoids it at its cost `c` or bears its expected
size `q`, whichever is less. -/
noncomputable def bearerCost (c q : ℝ) : ℝ := min c q

/-- A cheaper avoider never makes the rule dearer. -/
theorem bearerCost_le {c c' q : ℝ} (h : c ≤ c') : bearerCost c q ≤ bearerCost c' q :=
  min_le_min_right q h

/-- **The loss goes to the cheaper avoider.** Putting a loss on the party that avoids it more cheaply costs strictly
less than putting it on the other, wherever avoiding it is worth it to the cheaper party. Used for: buyers in
ordinary course against the secured lender (004.79), notice to the account debtor (004.82), holders in due course,
letters of credit and funds transfers (004.83); Lex.PropertyII's good-faith purchase and Lex.ContractsII's
`by_control` are the same rule. -/
theorem loss_to_cheaper_avoider {c c' q : ℝ} (h : c < c') (hq : c < q) : bearerCost c q < bearerCost c' q := by
  unfold bearerCost
  rw [min_eq_left hq.le]
  exact lt_min h hq

end Avoider

/-! ## 2. Attachment and perfection; notice filing (004.78) -/

section Notice

/-- **A secret lien is a pure transfer.** A later lender prices its loan on the recovery `ρ` it can see; a lien it
cannot see cuts its recovery to `ρ'`. Its average shortfall, `p (ρ - ρ')`, is exactly what the holder of the secret
lien gains in default: value moves from a creditor who could not price it. -/
theorem secret_lien_transfer {p ρ ρ' : ℝ} (hp : p < 1) :
    1 - ((1 - p) * (1 + breakEven p ρ) + p * ρ') = p * (ρ - ρ') := by
  have h := breakEven_spec (ρ := ρ) hp
  linear_combination (-1 : ℝ) * h

/-- **The register pays when the checking it saves covers it.** Under secret liens each of `n` later lenders must
verify the debtor's assets at `σ`; under a register the lien holder files once at `F` and each lender searches at
`f`. The register is cheaper exactly when the fee is below what the searches save. -/
theorem register_cheaper_iff {n F f σ : ℝ} : F + n * f < n * σ ↔ F < n * (σ - f) := by
  rw [mul_sub]
  constructor <;> intro h <;> linarith

/-- **A register pays eventually.** If a search of the register costs less than verifying without one, the register is
cheaper for every large enough number of later lenders, whatever the cost of filing. -/
theorem register_pays_eventually {F f σ : ℝ} (hf : f < σ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → F + n * f < n * σ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (F / (σ - f))
  refine ⟨N, fun n hn => ?_⟩
  have hpos : 0 < σ - f := sub_pos.2 hf
  have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : F < n * (σ - f) := (div_lt_iff₀ hpos).1 (lt_of_lt_of_le hN h1)
  exact register_cheaper_iff.2 h2

/-- **Notice filing against transaction filing** (Baird and Jackson 1984). `N` interests are filed and `M` searches
made, a share `h` of which hit an entry. A notice costs `fn` to file and a hit costs `q` to follow up by asking the
debtor; a full transaction record costs `ft` to file and `r` to read. If neither step costs more under notice filing,
notice filing costs no more in total. -/
theorem notice_le_transaction {N M h fn ft q r : ℝ} (hN : 0 ≤ N) (hMh : 0 ≤ M * h) (hf : fn ≤ ft) (hq : q ≤ r) :
    N * fn + M * h * q ≤ N * ft + M * h * r := by
  have h1 := mul_le_mul_of_nonneg_left hf hN
  have h2 := mul_le_mul_of_nonneg_left hq hMh
  linarith

/-- **One notice covers every later advance.** A notice filed once for a relationship of `k ≥ 1` advances costs no
more than recording each advance. -/
theorem one_filing_covers {k : ℕ} (hk : 1 ≤ k) {fn ft : ℝ} (hf : fn ≤ ft) (hft : 0 ≤ ft) : fn ≤ k * ft := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

variable {W : World} {C : Contract W} {l l' lS lN : C.Law} {s : C.State} {b d : W.Being} {a a' : C.Action}
  {p g : ℝ} {κ : C.State → ℝ} {G : Finset W.Being}

/-- **A self-interested debtor grants a secret lien where the law lets it bind** (I1). If granting a second, unseen
lien raises credit worth `g > 0` to it, it does so, good or bad: the protection must come from the rule, not from
the debtor's character (G). -/
theorem selfish_double_pledges (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p g) (hg : 0 < g) :
    C.act l s b ≠ a' :=
  h.takes hb hs hg

/-- **(V124(2) at the level of the contract) Secret liens are rejected, for every chooser.** Where later lenders
protect themselves by verifying, at a cost passed on to the debtor through the price of credit, and the register costs
less (`register_pays_eventually`), the lenders break even under both laws and the debtor saves the difference
(premise `Saving`): the law under which an unregistered interest binds later creditors is not justified. No transfers
are needed. -/
theorem secretLien_not_justified (h : Saving C lS lN d κ) (hf : lN ∈ C.feasible) : ¬ C.Justified lS :=
  h.not_justified hf

/-- **Secret liens are rejected where later lenders cannot verify (every chooser, given transfers).** Where they
cannot see the lien, it moves value to its holder (`secret_lien_transfer`) and lenders who cannot tell ration or
overprice credit for every debtor: the group of debtor and creditors gets less in total (premise `Costlier`). Given
transfers, the law is not justified; without them the utilitarian still rejects it (`Costlier.not_superior`). -/
theorem hiddenLien_not_justified (h : Costlier C G lS lN κ) (hT : Transfers C G) (hf : lN ∈ C.feasible) :
    ¬ C.Justified lS :=
  h.not_justified hT hf

end Notice

/-! ## 3. Priority among secured creditors and buyers (004.79) -/

section Priority

/-- What the first lender gets without purchase-money priority: its floating lien takes the new asset too. -/
noncomputable def firstNoPM (A V D : ℝ) : ℝ := min (A + V) D

/-- What a new lender gets without purchase-money priority: what the first lender leaves, up to its loan `I`. -/
noncomputable def newNoPM (A V D I : ℝ) : ℝ := min (max (A + V - D) 0) I

/-- What a purchase-money lender gets: the new asset first, up to its loan. -/
noncomputable def newPM (V I : ℝ) : ℝ := min V I

/-- What the first lender gets under purchase-money priority: the old assets and what the new asset leaves. -/
noncomputable def firstPM (A V D I : ℝ) : ℝ := min (A + max (V - I) 0) D

/-- **The purchase-money lender is repaid in full** where the new asset is worth its loan. -/
theorem newPM_whole {V I : ℝ} (h : I ≤ V) : newPM V I = I :=
  min_eq_right h

/-- **The debt overhang** (Myers; Jackson and Kronman 1979). Where the old assets and the new one, after the first
lender's claim `D`, leave less than the new loan `I`, a new lender without purchase-money priority is not repaid in
full, however much the project is worth beyond its cost. -/
theorem overhang_blocks {A V D I : ℝ} (h : A + V - D < I) (hI : 0 < I) : newNoPM A V D I < I :=
  lt_of_le_of_lt (min_le_left _ _) (max_lt h hI)

/-- **The first lender is no worse under purchase-money priority** than without the new asset, where the asset is
worth its price: it keeps the old assets and gains the asset's surplus. -/
theorem firstPM_ge {A V D I : ℝ} (h : I ≤ V) : min A D ≤ firstPM A V D I := by
  unfold firstPM
  exact min_le_min_right D (by linarith [le_max_left (V - I) 0])

/-- **The first lender is strictly better** where the project pays (`I < V`) and it was not already paid in full. -/
theorem firstPM_gt {A V D I : ℝ} (h : I < V) (hA : A < D) : min A D < firstPM A V D I := by
  unfold firstPM
  rw [min_eq_left hA.le]
  exact lt_min (by linarith [le_max_left (V - I) 0]) hA

/-- **The debtor is no worse** under purchase-money priority than without the project, whatever the numbers: the
project's surplus, if any, is added to its assets. -/
theorem debtorPM_ge (A V D I : ℝ) : max (A - D) 0 ≤ max (A + max (V - I) 0 - D) 0 :=
  max_le_max (by linarith [le_max_right (V - I) 0]) le_rfl

/-- The numbers of model PM (section 9): old assets `2`, first lender's claim `5`, a project costing `3` worth `4`.
Without purchase-money priority a new lender gets `1 < 3`; with it, `3`; the first lender gets `2` without the project
and `3` with it. -/
theorem pmsi_numbers : newNoPM 2 4 5 3 < 3 ∧ newPM 4 3 = 3 ∧ min (2 : ℝ) 5 = 2 ∧ firstPM 2 4 5 3 = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [newNoPM, newPM, firstPM]

/-- **One monitor instead of many** (the floating lien; Scott 1986). Where `k ≥ 1` creditors would each monitor the
debtor at `m ≥ 0`, one creditor with a lien on everything monitors once and saves `(k - 1) m`. -/
theorem one_monitor_saves {k : ℕ} (hk : 1 ≤ k) {m : ℝ} (hm : 0 ≤ m) : m ≤ k * m := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- **Without a claim to proceeds, credit costs more** (Lex.Insolvency's `breakEven_lt`). If the interest ended when
the collateral is sold, the recovery would fall from `ρ` to `ρ' < ρ` by whatever a debtor converts and spends, and the
break-even rate would rise for every borrower. -/
theorem noProceeds_raises_rate {p ρ ρ' : ℝ} (hp0 : 0 < p) (hp : p < 1) (hρ : ρ' < ρ) :
    breakEven p ρ < breakEven p ρ' :=
  breakEven_lt hp0 hp hρ

variable {W : World} {C : Contract W} {l lN lP : C.Law} {s : C.State} {b d : W.Being} {a a' : C.Action}
  {p g : ℝ} {κ : C.State → ℝ}

/-- **Racing to the register buys nothing** (I1). Under first to file a lender searches, files and then lends, so it
knows its rank before it lends and prices it (`notice_restores`): spending `e > 0` to file sooner gains it nothing,
and a self-interested lender does not. The race to a register dissipates no rent, unlike the race to a resource
(Lex.Space's `race_dissipates`). -/
theorem selfish_no_race {e : ℝ} (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p (0 - e))
    (he : 0 < e) : C.act l s b ≠ a :=
  h.declines hb hs (by linarith)

/-- **A new lender refuses under the overhang** (I1): lending pays it `newNoPM A V D I - I < 0` against not lending. -/
theorem selfish_refuses_overhang {A V D I : ℝ} (hb : W.actor b) (hs : C.selfish s b)
    (h : Choice C l s b a a' p (newNoPM A V D I - I)) (hov : A + V - D < I) (hI : 0 < I) : C.act l s b ≠ a :=
  h.declines hb hs (by linarith [overhang_blocks hov hI])

/-- **A self-interested debtor converts collateral where the interest does not follow the proceeds** (I1): selling
and spending gains it `g > 0`. -/
theorem selfish_converts (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p g) (hg : 0 < g) :
    C.act l s b ≠ a' :=
  h.takes hb hs hg

/-- **The law without purchase-money priority is rejected, for every chooser.** Where the overhang blocks a project
worth more than it costs, purchase-money priority lets it be financed: the new lender breaks even (`newPM_whole`), the
debtor is no worse (`debtorPM_ge`), the first lender gains (`firstPM_gt`); premise `Saving` with the first lender as
the saver. Model PM (`Models.pmsi_consistent`). -/
theorem noPM_not_justified (h : Saving C lN lP d κ) (hf : lP ∈ C.feasible) : ¬ C.Justified lN :=
  h.not_justified hf

end Priority

/-! ## 4. Enforcement of security; debt collection (004.80) -/

section Enforcement

/-- The cost of self-help without a check: each repossession costs `cs`, and a share `w` of them is wrongful and
costs the debtor `H`. -/
noncomputable def selfHelpCost (w cs H : ℝ) : ℝ := cs + w * H

/-- The cost of self-help stopped by objection: the debtor objects to the wrongful share `w`, which then goes to
court at `cj`; the rest proceeds at `cs`. -/
noncomputable def objectionCost (w cs cj : ℝ) : ℝ := (1 - w) * cs + w * cj

/-- **Self-help with an objection costs no more than a court in every case** where self-help is cheaper than a
court. -/
theorem objection_le_judicial {w cs cj : ℝ} (hw1 : w ≤ 1) (hc : cs ≤ cj) :
    objectionCost w cs cj ≤ cj := by
  unfold objectionCost
  nlinarith

/-- **Strictly less**, where some repossessions are rightful (`w < 1`) and self-help is strictly cheaper. -/
theorem objection_lt_judicial {w cs cj : ℝ} (hw1 : w < 1) (hc : cs < cj) : objectionCost w cs cj < cj := by
  unfold objectionCost
  nlinarith

/-- **Self-help with an objection costs no more than unchecked self-help** where a wrongful repossession harms the
debtor at least as much as the court costs beyond self-help. -/
theorem objection_le_selfHelp {w cs cj H : ℝ} (hw0 : 0 ≤ w) (hH : cj - cs ≤ H) :
    objectionCost w cs cj ≤ selfHelpCost w cs H := by
  unfold objectionCost selfHelpCost
  nlinarith [mul_nonneg hw0 (sub_nonneg.2 hH)]

/-- **A creditor paid in full is indifferent to the price** of the collateral: if both prices cover the debt it
recovers the same. -/
theorem creditor_indifferent {D Pl Ph : ℝ} (hD : D ≤ Pl) (h : Pl ≤ Ph) : min Pl D = min Ph D := by
  rw [min_eq_right hD, min_eq_right (hD.trans h)]

/-- **The debtor bears an undersale in full**: its surplus falls by the whole difference in price. -/
theorem undersale_loss {D Pl Ph : ℝ} (hD : D ≤ Pl) (h : Pl ≤ Ph) :
    max (Ph - D) 0 - max (Pl - D) 0 = Ph - Pl := by
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- **Crediting the debtor with the market value makes the creditor sell well.** If the debtor is credited with the
market price `Ph` whatever the creditor sells for, the creditor keeps `D - eh` when it sells at `Ph` with effort `eh`,
and `Pl - (Ph - D) - el` when it sells at `Pl` with effort `el`: it sells well whenever the price gained exceeds the
effort saved. -/
theorem marketValue_sells_well {D Pl Ph eh el : ℝ} (h : eh - el < Ph - Pl) : Pl - (Ph - D) - el < D - eh := by
  linarith

/-- **Strict foreclosure takes the debtor's equity**: keeping collateral worth `V` in satisfaction of a debt `D < V`
gives the creditor more than its claim. -/
theorem strictForeclosure_gain {V D : ℝ} (h : D < V) : min V D < V := by
  rw [min_eq_right h.le]
  exact h

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p g : ℝ}

/-- **A debtor objects to a wrongful repossession** (I1): objecting keeps what it would lose, `g > 0`, net of the
cost of objecting. -/
theorem selfish_objects (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p g) (hg : 0 < g) :
    C.act l s b ≠ a' :=
  h.takes hb hs hg

/-- **No frivolous objection** (I1): where the debtor owes the debt, objecting gains it only the delay `δ`, and the
costs of the court, shifted to it, exceed the delay. -/
theorem selfish_no_frivolous {δ k : ℝ} (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p (δ - k))
    (hk : δ < k) : C.act l s b ≠ a :=
  h.declines hb hs (by linarith)

/-- **A creditor paid in full undersells** (I1): with the same recovery either way (`creditor_indifferent`), the
quicker sale saves it effort `g > 0`. -/
theorem selfish_undersells (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p g) (hg : 0 < g) :
    C.act l s b ≠ a' :=
  h.takes hb hs hg

variable {D : Finset W.Being} {lN lF : C.Law} {t : W.Being → ℝ} {b₀ : W.Being} {s₀ : C.State}

/-- **Necessities and the hardware a being runs on fall under the exempt floor** (the core's `Cut`, from Lex.Insolvency, read for
repossession). Where repossessing them would leave a being below its floor in some state, and the floor is priced into
credit at a fair price, the law with the floor is superior (every chooser weakly, the cautious chooser strictly). For
a being living on the hardware, the floor includes notice and a path to move (Lex.Cyberspace 004.49(c)). -/
theorem hardware_floor_superior (h : Cut C D lN lF t) (hb₀ : b₀ ∈ D) (hs₀ : C.welfare lN s₀ b₀ < t b₀) :
    C.Superior lF lN :=
  h.superior hb₀ hs₀

end Enforcement

/-! ## 5. Land mortgages, foreclosure, title assurance (004.81) -/

section Mortgage

/-- **A non-recourse borrower defaults whenever the house is worth less than the debt**, whatever its income:
repaying leaves it `V - D < 0`, walking away `0`. -/
theorem nonrecourse_defaults {V D : ℝ} (h : V < D) : V - D < 0 := by
  linarith

/-- **A recourse borrower repays.** If foreclosure loses a share `λ > 0` of the house's value `V > 0`, defaulting
leaves the borrower owing the deficiency, `(1 - λ) V - D`, worse than repaying, `V - D`. -/
theorem recourse_repays {V D lam : ℝ} (hl : 0 < lam) (hV : 0 < V) : (1 - lam) * V - D < V - D := by
  nlinarith

/-- **The cost of searching the chain of title.** Where each of `n` successive buyers searches the whole chain before
it, the `i`-th search reads `i` transfers at `s` each. -/
noncomputable def chainCost (s : ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * s

/-- **The chain search grows with the square of the chain**: `2 · chainCost s n = s n (n + 1)`. -/
theorem chainCost_eq (s : ℝ) (n : ℕ) : 2 * chainCost s n = s * n * (n + 1) := by
  induction n with
  | zero => simp [chainCost]
  | succ k ih =>
    have h : chainCost s (k + 1) = chainCost s k + ((k : ℝ) + 1) * s := by
      simp only [chainCost, Finset.sum_range_succ]
    rw [h, mul_add, ih]
    push_cast
    ring

/-- **A conclusive register beats the chain of title eventually** (Torrens against title insurance; Lex.PropertyII's
`register_conclusive`). A register that costs `R ≥ 0` to set up and `s0` per transfer is cheaper than searching the
chain at `s > 0` per transfer read, for every long enough chain. -/
theorem register_eventually_cheaper {R s0 s : ℝ} (hR : 0 ≤ R) (hs : 0 < s) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → R + n * s0 < chainCost s n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (R + |s0| + 1) / s)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hnN : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hK : 2 * (R + |s0| + 1) < N * s := (div_lt_iff₀ hs).1 hN
  have hK' : 2 * (R + |s0| + 1) < s * n := by nlinarith
  have hpos : (0 : ℝ) < n + 1 := by linarith
  have h3 : 2 * (R + |s0| + 1) * (n + 1) < s * n * (n + 1) := mul_lt_mul_of_pos_right hK' hpos
  have h2 := chainCost_eq s n
  have habs : (n : ℝ) * s0 ≤ n * |s0| := mul_le_mul_of_nonneg_left (le_abs_self s0) (by linarith)
  have habs0 : 0 ≤ |s0| := abs_nonneg s0
  nlinarith

end Mortgage

/-! ## 6. Assignment of receivables; securitization (004.82) -/

section Receivables

variable {W : World} {C : Contract W} {lK lV : C.Law} {d : W.Being} {κ : C.State → ℝ}

/-- **An anti-assignment clause that only blocks financing is rejected, for every chooser.** Where the assignment is
effective despite the clause and the assignor reimburses the account debtor's costs of paying a new creditor, the
account debtor and everyone else are no worse off and the assignor gains the financing (premise `Saving` with the
assignor as the saver): the law that enforces the clause against assignees is not justified. -/
theorem antiAssign_not_justified (h : Saving C lK lV d κ) (hf : lV ∈ C.feasible) : ¬ C.Justified lK :=
  h.not_justified hf

end Receivables

/-! ## 7. Negotiability; letters of credit; funds transfers (004.83) -/

section Payments

/-- **The fraud exception makes forgery unprofitable.** Under it a forged presentation is stopped with chance `d` and
then sanctioned `S`; it gains `g` otherwise. Its expected gain, `(1 - d) g - d S`, is negative whenever
`g < d (g + S)`. -/
theorem fraud_gain_neg {d g S : ℝ} (h : g < d * (g + S)) : (1 - d) * g - d * S < 0 := by
  have e : (1 - d) * g - d * S = g - d * (g + S) := by ring
  rw [e]
  linarith

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p g : ℝ}

/-- **Under pure independence a bad beneficiary presents forged documents** (I1): the issuer must pay against
conforming documents, so the forgery gains `g > 0`. -/
theorem selfish_presents (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p g) (hg : 0 < g) :
    C.act l s b ≠ a' :=
  h.takes hb hs hg

/-- **Under the fraud exception it does not** (I1): the forgery's expected gain is negative (`fraud_gain_neg`). -/
theorem selfish_no_forgery {d g' S : ℝ} (hb : W.actor b) (hs : C.selfish s b)
    (h : Choice C l s b a a' p ((1 - d) * g' - d * S)) (hd : g' < d * (g' + S)) : C.act l s b ≠ a :=
  h.declines hb hs (fraud_gain_neg hd)

end Payments

/-! ## 8. The bankruptcy interface (004.84) -/

section Interface

/-- **A preference gains over the pro-rata share.** A creditor of `c > 0` who is paid in full before the opening, when
the others will get a share `π < 1`, gains `c - π c > 0`. -/
theorem grab_gain {c π : ℝ} (hc : 0 < c) (hπ : π < 1) : 0 < c - π * c := by
  nlinarith

/-- **A contemporaneous exchange takes nothing from the others**: paying `c` for new value `c` leaves the estate as it
was. -/
theorem newValue_neutral (A c : ℝ) : A - c + c = A := by
  ring

/-- The value to the estate of assuming an executory contract: what the counterparty's performance is worth, `v`,
less what the estate must pay to cure and perform, `k`, if positive; otherwise it rejects. -/
noncomputable def assumeValue (v k : ℝ) : ℝ := max (v - k) 0

/-- **The trustee assumes exactly the contracts that are in the money** (the market test of Lex.Insolvency's V51). -/
theorem assume_iff {v k : ℝ} : 0 < assumeValue v k ↔ k < v := by
  unfold assumeValue
  constructor
  · intro h
    by_contra hc
    rw [max_eq_right (by linarith)] at h
    exact lt_irrefl 0 h
  · intro h
    exact lt_max_of_lt_left (by linarith)

/-- **Setoff of an unconnected claim is a priority.** A creditor of `c > 0` that owes the debtor `d ≥ c` on another
account recovers `c` in full by setoff, where the others get the share `π < 1`. -/
theorem setoff_priority {c d π : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hπ : π < 1) : π * c < min c d := by
  rw [min_eq_left hcd]
  nlinarith

/-- **A stay without adequate protection moves value from the secured creditor.** If the collateral `A` loses `δ > 0`
during the stay and covers at most the claim `S`, the secured creditor recovers strictly less. -/
theorem unprotected_stay_loss {A S δ : ℝ} (hδ : 0 < δ) (hAS : A ≤ S) : min (A - δ) S < min A S := by
  rw [min_eq_left (by linarith), min_eq_left hAS]
  linarith

/-- **Adequate protection restores it**: compensating the loss in value leaves the secured creditor's recovery as it
was without the stay. -/
theorem protected_stay_keeps (A S δ : ℝ) : min (A - δ + δ) S = min A S := by
  rw [sub_add_cancel]

variable {W : World} {C : Contract W} {l lR lS lA lD : C.Law} {s : C.State} {b d : W.Being} {a a' : C.Action}
  {p g : ℝ} {G : Finset W.Being} {m : C.State → ℝ} {w0 : ℝ} {κ : C.State → ℝ}

/-- **A self-interested creditor grabs before the opening where nothing is avoided** (I1): the grab gains it
`c - π c > 0`. -/
theorem selfish_grabs {c π : ℝ} (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p (c - π * c))
    (hc : 0 < c) (hπ : π < 1) : C.act l s b ≠ a' :=
  h.takes hb hs (grab_gain hc hπ)

/-- **Where preferences are avoided, nobody grabs** (I1): the grab is returned to the estate and its cost `κ' > 0`
is lost. -/
theorem selfish_no_grab {κ' : ℝ} (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p (0 - κ'))
    (hκ : 0 < κ') : C.act l s b ≠ a :=
  h.declines hb hs (by linarith)

/-- **The law without avoidance of preferences is rejected** (every chooser weakly, a cautious chooser strictly): it
is the creditors' race of Lex.Insolvency, run in the period before the opening (premise `Race`, `Race.not_justified`),
wherever a grab leaves some creditor below its pro-rata share. -/
theorem preference_not_justified (h : Race C G lR lS m w0) (hrace : ∃ s, ∃ b ∈ G, C.welfare lR s b < m s)
    (hf : lS ∈ C.feasible) : ¬ C.Justified lR :=
  h.not_justified hrace hf

/-- **The strong-arm power is the notice rule.** The trustee stands for the creditors who could not see an
unperfected interest; the law under which such an interest beats them in the proceeding is the law of secret liens,
rejected for every chooser where they would verify at a cost (premise `Saving`). -/
theorem strongArm_not_justified (h : Saving C lS lA d κ) (hf : lA ∈ C.feasible) : ¬ C.Justified lS :=
  h.not_justified hf

/-- **A creditor joins a non-pro-rata exchange** (I1): where a majority of the class may move its claims ahead of the
rest, each creditor gains `g > 0` by joining; every creditor joins, and the class races itself. -/
theorem selfish_joins_uptier (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p g) (hg : 0 < g) :
    C.act l s b ≠ a' :=
  h.takes hb hs hg

/-- **A non-pro-rata exchange is a deviation from priority, rejected given transfers** (every chooser): where it
costs the group of debtor and creditors (the costs of the race, value lost to a priming deal), it is waste
(Lex.Insolvency's `deviation_not_justified`, through `Contract.Costlier.waste`). -/
theorem uptier_not_justified (h : Costlier C G lD lA κ) (hT : Transfers C G) (hf : lA ∈ C.feasible) :
    ¬ C.Justified lD :=
  h.not_justified hT hf

end Interface

/-! ## 9. Models: the premises are consistent with every axiom, G3 included, and needed

Every model is a contract built by Lex.Insolvency's `Models.mk3u` (three individuals, three equally likely states,
one bad actor in each), so G3 holds (`Insolvency.Models.mk3u_badMinority`). -/

namespace Models

open Insolvency.Models

/-- Welfare in model N (notice filing). Being `0` is the debtor, `1` and `2` its lenders. Under secret liens
(`false`) the lenders verify and pass the cost, `1`, to the debtor: it gets `4`; under the register (`true`) it gets
`5`. The lenders break even under both: `10`. -/
noncomputable def wN : Bool → Fin 3 → B → ℝ
  | false, _, b => if b = 0 then 4 else 10
  | true, _, b => if b = 0 then 5 else 10

/-- **Model N.** -/
noncomputable abbrev cN : Contract Finance.Models.world := mk3u Bool Set.univ wN

/-- **Premise `Saving` is consistent, with G3; the secret-lien law is rejected and the register law justified in a
model.** -/
theorem notice_consistent : Saving cN false true 0 (fun _ => 1) ∧ ¬ cN.Justified false ∧ cN.Justified true ∧
    BadMinority cN := by
  have hS : Saving cN false true 0 (fun _ => 1) := by
    refine ⟨fun s => ?_, fun s b hb => ?_, fun _ => zero_le_one, ⟨0, one_pos⟩⟩
    · show wN false s 0 + 1 ≤ wN true s 0
      norm_num [wN]
    · show wN false s b ≤ wN true s b
      simp [wN, hb]
  refine ⟨hS, secretLien_not_justified hS (Set.mem_univ _), ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk3u_badMinority⟩
  refine not_superior_of_le fun s b => ?_
  cases l'
  · exact hS.paretoBetter.1 s b
  · exact le_rfl

/-- Welfare in model N₀: the register saves nothing; both laws give the debtor `5` and the lenders `10`. -/
noncomputable def wN0 : Bool → Fin 3 → B → ℝ := fun _ _ b => if b = 0 then 5 else 10

/-- **Model N₀.** -/
noncomputable abbrev cN0 : Contract Finance.Models.world := mk3u Bool Set.univ wN0

/-- **The saving is needed.** In model N₀ every field of `Saving` but `pos` holds (with `κ = 0`), G3 holds, and the
secret-lien law is justified: where the register saves nothing, the veil does not require it. -/
theorem saving_needed : (∀ s, cN0.welfare false s 0 + 0 ≤ cN0.welfare true s 0) ∧
    (∀ s b, b ≠ 0 → cN0.welfare false s b ≤ cN0.welfare true s b) ∧ cN0.Justified false ∧ BadMinority cN0 := by
  refine ⟨fun s => ?_, fun s b _ => le_rfl, ⟨Set.mem_univ _, fun l' _ => not_superior_of_le fun s b => le_rfl⟩,
    mk3u_badMinority⟩
  show wN0 false s 0 + 0 ≤ wN0 true s 0
  norm_num [wN0]

/-- Welfare in model PM (purchase-money priority; the numbers of `pmsi_numbers`). Being `0` is the debtor, `1` the
first lender, `2` a new lender. In the state `0` the debtor is in distress: without purchase-money priority
(`false`) the project is not financed and the first lender recovers `2`; with it (`true`) the project is financed,
the new lender breaks even and the first lender recovers `3`. In the other states every claim is paid. -/
noncomputable def wPM : Bool → Fin 3 → B → ℝ
  | false, s, b => if s = 0 then (if b = 1 then 2 else 0) else (if b = 0 then 1 else if b = 1 then 5 else 0)
  | true, s, b => if s = 0 then (if b = 1 then 3 else 0) else (if b = 0 then 1 else if b = 1 then 5 else 0)

/-- **Model PM.** -/
noncomputable abbrev cPM : Contract Finance.Models.world := mk3u Bool Set.univ wPM

/-- **Purchase-money priority is consistent, with G3, and the law without it is rejected in a model.** -/
theorem pmsi_consistent : Saving cPM false true 1 (fun s => wPM true s 1 - wPM false s 1) ∧
    ¬ cPM.Justified false ∧ BadMinority cPM := by
  have hS : Saving cPM false true 1 (fun s => wPM true s 1 - wPM false s 1) := by
    refine ⟨fun s => ?_, fun s b _ => ?_, fun s => ?_, ⟨0, by norm_num [wPM]⟩⟩
    · show wPM false s 1 + (wPM true s 1 - wPM false s 1) ≤ wPM true s 1
      linarith
    · show wPM false s b ≤ wPM true s b
      fin_cases s <;> fin_cases b <;> norm_num [wPM]
    · show (0 : ℝ) ≤ wPM true s 1 - wPM false s 1
      fin_cases s <;> norm_num [wPM]
  exact ⟨hS, noPM_not_justified hS (Set.mem_univ _), mk3u_badMinority⟩

/-- **Premise `Costlier` is consistent, with transfers and G3, and the costlier law is rejected in a model** (Lex.
Insolvency's model TR with base `baseW`: the costlier law loses creditor `0` two units in the state `0`). -/
theorem costlier_consistent :
    Costlier (mkT baseW) Finset.univ (false, 0) (true, 0) (fun s => baseW true s 0 - baseW false s 0) ∧
    ¬ (mkT baseW).Justified (false, 0) ∧ BadMinority (mkT baseW) := by
  have hC : Costlier (mkT baseW) Finset.univ (false, 0) (true, 0) (fun s => baseW true s 0 - baseW false s 0) := by
    refine ⟨fun _ b hb => absurd (Finset.mem_univ b) hb, fun s => ?_, fun s => ?_, ⟨0, by norm_num [baseW]⟩⟩
    · show ∑ b, (baseW false s b + (0 : Fin 3 → B → ℝ) s b) + (baseW true s 0 - baseW false s 0) ≤
        ∑ b, (baseW true s b + (0 : Fin 3 → B → ℝ) s b)
      fin_cases s <;> norm_num [baseW, Fin.sum_univ_three]
    · show (0 : ℝ) ≤ baseW true s 0 - baseW false s 0
      fin_cases s <;> norm_num [baseW]
  exact ⟨hC, hC.not_justified (mkT_transfers baseW) (mkT_zero_feasible baseW true), mk3u_badMinority⟩

/-- **The transfers premise is needed for the every-chooser form of `Costlier`.** In Lex.Insolvency's model TN the
costlier law costs the group one unit in every state, yet both laws are justified (a cautious chooser prefers the
costlier law, which equalizes), and the transfers premise fails. -/
theorem costlier_transfers_needed : Costlier cTN Finset.univ false true (fun _ => 1) ∧ cTN.Justified false ∧
    cTN.Justified true ∧ ¬ Transfers cTN Finset.univ ∧ BadMinority cTN := by
  obtain ⟨-, hJ, hJt, hT, hB⟩ := transfers_needed
  refine ⟨⟨fun _ b hb => absurd (Finset.mem_univ b) hb, fun s => ?_, fun _ => zero_le_one, ⟨0, one_pos⟩⟩,
    hJ, hJt, hT, hB⟩
  show ∑ b, wTN false s b + 1 ≤ ∑ b, wTN true s b
  simp [wTN, Fin.sum_univ_three]
  norm_num

end Models

/-! ## Names moved to the core (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias Saving := Contract.Saving
@[deprecated (since := "2026-12-11")] alias Saving.paretoBetter := Contract.Saving.paretoBetter
@[deprecated (since := "2026-12-11")] alias Saving.superior := Contract.Saving.superior
@[deprecated (since := "2026-12-11")] alias Saving.not_justified := Contract.Saving.not_justified
@[deprecated (since := "2026-12-11")] alias Costlier := Contract.Costlier
@[deprecated (since := "2026-12-11")] alias Costlier.waste := Contract.Costlier.waste
@[deprecated (since := "2026-12-11")] alias Costlier.not_justified := Contract.Costlier.not_justified
@[deprecated (since := "2026-12-11")] alias Costlier.not_superior := Contract.Costlier.not_superior

end Lex.CommercialFinance
