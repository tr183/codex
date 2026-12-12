/-
Lex.TaxAdmin: the administration of taxes, derived from the veil. It uses the
canonical names (`Contract.Ledger`, `Contract.Excess`, `Worlds.pers`, `Worlds.mk3`). Imports Lex.Sanctions (it brings Lex.CriminalGeneral, Lex.Criminal, Lex.Lineages, Lex.DueProcess,
Lex.Proportionality and Lex.Worlds) and Lex.Speech (core). Lex.TaxBases is cited, not imported: nothing
of it is used in a proof.

"Every chooser" means every increasing concave valuation (Rawls and Harsanyi at once); where a result holds for fewer
choosers it says so. "Clean" means hypotheses on real numbers with no veil. Every model is a `Contract` over three
persons of any kinds but animals (`Worlds.mk3`), one bad actor per state, so bad actors are a minority
(G3) and kind is never the ground of a result.

Articles 007.26, 007.27, 007.28, 007.29, 007.31, 007.32; with 007.30 (b) (amnesties; Lex.Transitions may cite
section 7 here).

WHAT IS DERIVED
1. Evasion (007.28 (a), (b); Allingham and Sandmo 1972; Becker 1968). A taxpayer with income `y` evades `e`: if not
   detected it keeps `τ e`; if detected (chance `p`) it pays the tax and a penalty `θ τ e`.
   - Risk-neutral: evasion gains `τ e (1 - p (1 + θ))` (`gain_neutral`); it pays exactly when `p (1 + θ) < 1`
     (`evasion_pays_iff`). The deterring payment on detection is the evaded tax over the chance of detection, the h/p
     rule (`deters_iff_hp`); the least deterring penalty `1/p - 1` falls as `p` rises (`least_penalty_anti`); with the
     penalty bounded (R4: means, marginal deterrence) the chance of detection has a floor (`audit_floor`).
   - Every increasing welfare: more audits never make more evasion attractive (`more_audits_less_evasion`, decreasing
     differences in `p`). Every increasing concave welfare: a higher penalty rate never does either
     (`higher_penalty_less_evasion`). These are Allingham and Sandmo's comparative statics, in monotone form.
2. Third-party reporting and withholding (007.26 (a); Kleven et al. 2011).
   - With the penalty bounded, income only the taxpayer reports is evaded when audits are rare
     (`selfReported_evaded`), while income a third party reports is deterred at any penalty (`thirdParty_deters`).
   - Collusion between a withholding agent and its payees fails in large firms: with each of `n` employees reporting
     with chance `ρ`, detection `1 - (1 - ρ)^n` rises with `n` (`collusion_detection_mono`) and tends to one
     (`collusion_detection_tendsto`).
   - Veil (every chooser): of two regimes with the same conduct and receipts, the one with the lower enforcement
     burden is superior and the other is not justified (`cheaper_enforcement_superior`, `costlier_not_justified`;
     Lex.Sanctions' `Excess`). Consistent: `thirdParty_model`.
   - Withholding changes the timing, not the tax (`withholding_final_same`).
3. Tax data are personal data (007.26 (b), 007.31). Exposing a return beyond its subject's control where it protects
   nobody is not justified (every chooser; `exposure_not_justified`, from Lex.Speech). Publication: secrecy is superior
   where publication raises no compliance (`secrecy_model`); where it raises compliance on average the choosers split
   (`publication_split_model`), and the cascade's freedom step weighs (Lex.Speech's `privacy_weighed_iff`): the
   compliance gain against the exposure. Anonymised and aggregate data carry no exposure and pass whenever they inform
   (`publication_test_iff` with `X = 0`), and a class presumption with a case-by-case exception gives the same result as the
   case-by-case test record by record (`case_by_case_uniform`): this squares tax secrecy with deciding record by record.
4. Audits (007.27). Selection by lot or by a risk score fixed in advance, not by the auditor: where a bad auditor's
   choice harms its target and lot costs no being more, lot is superior (every chooser; `Discretion.superior`,
   `discretion_not_justified`; G2 makes the auditor bad in some state). Consistent: `audit_lot_model`; the clause "lot
   costs no more" is needed: `audit_cost_needed`. Random audits measure the tax gap without bias, risk-selected audits
   overstate it exactly when the score is informative (`risk_overstates`, `risk_bias_zero_iff`). Never by kind
   (`audit_by_kind_misjudges`).
5. Voluntary disclosure (007.28 (c); Kaplow and Shavell 1994). The derived payment is the expected sanction
   `p (1 + θ) τ e` (`disclosure`). Under deterrence it is at least the tax (`disclosure_ge_tax`); it equals the tax
   exactly when the penalty deters exactly, `p (1 + θ) = 1` (`disclosure_eq_tax_iff`), otherwise it carries a surcharge
   `(p (1 + θ) - 1) τ e` (`surcharge_eq`). Disclosure after detection would undo deterrence (`late_disclosure_pays`);
   disclosure after a signal of detection at the unconditional price lowers it (`signal_lowers_cost`): hence the bar
   from the first notice of an audit. An exemption at the tax alone (AO 371) deters less than the derived payment
   (`exemption_deters_less`). Veil: `disclosure_superior` (every chooser; Lex.Sanctions' `selfReport_superior`).
6. Whistleblowers (007.28 (d); 005.25 (c)). A reward for an insider's report raises detection
   (`insider_detection`, `insider_lowers_penalty`); a false report is unprofitable exactly when the reward times the
   court's error is at most the expected perjury sanction (`false_report_unprofitable_iff`). Veil: where the falsely
   accused are compensated, the reward is superior (every chooser; `whistle_compensated_model`); without compensation
   the choosers split (`whistle_uncompensated_split`). Squared with the rule of no bounties to enforcers: the reward goes to an informant, never to an
   enforcer, on verification by an independent court, capped by the false-report bound.
7. Avoidance (007.29; Weisbach 2002; Kaplow 1992). Specific rules leak: with cheap substitutes beyond every bound, no
   finite list of specific rules stops avoidance (`no_finite_list_suffices`); the cost of rules per form eventually
   exceeds a standard's (`standard_eventually_cheaper`). A general anti-avoidance rule deters every form once the
   chance a court disregards the arrangement is high enough (`gaar_deters_iff`). Veil: where the uncertainty cost is
   below the avoidance it deters in the spread sense, the GAAR is superior (every chooser; `gaar_model`); where it is
   above the deadweight but avoidance is regressive, the choosers split (`gaar_split_model`). The standard is applied by
   a court, not the tax office alone: concurrence cuts the chance of abuse to `p q` (`concurrence_cuts`).
8. Amnesties (007.30 (b); Kydland and Prescott 1977). An anticipated amnesty lowers the expected cost of evasion
   (`amnesty_cost_anti`) and, at exact deterrence, makes evasion pay (`anticipated_amnesty_pays`). Veil: the bar is
   superior where the amnesty is anticipated (every chooser; `amnesty_bar_model`); a credible one-off amnesty that
   changes no conduct is superior to none (`oneoff_amnesty_model`): anticipation is needed. Standing disclosure at the
   expected sanction is not an amnesty (`disclosure_not_amnesty`).
9. Limitation (007.32). With the value of a late assessment falling and its cost (evidence decays, errors rise)
   rising, the ages at which assessment pays form an initial segment (`assessment_pays_earlier`); the period for
   evasion is at least that for honest error (`period_mono`); a clock from the act lets concealment defeat the
   sanction (`act_clock_concealment`), a clock from discovery keeps it up to the long-stop (`discovery_clock_keeps`).
10. Honest error: a penalty on an error that changes no conduct is an excess burden and not justified (every chooser;
   `honest_error_penalty_not_justified`).

PREMISES (each needed and consistent where stated). `Discretion` (consistent: `audit_lot_model`;
the cost clause needed: `audit_cost_needed`); Lex.Sanctions' `Excess` (consistent: `thirdParty_model`); Lex.Speech's
`Exposure` (consistent and needed in Lex.Speech); compensation of the falsely accused (needed:
`whistle_uncompensated_split`); the spread condition for the GAAR (needed: `gaar_split_model`); anticipation of the
amnesty (needed: `oneoff_amnesty_model`). Clean results state their hypotheses inline.

NOT DERIVABLE, AND THE SUGGESTED RANK
- The numbers (penalty rates, the share of random audits, the limitation periods and long-stop, the reward rate):
  DEFAULTs within the derived forms.
- Publication of returns where it raises compliance on average: the choosers split; the cascade's freedom step weighs
  (an empirical test); secrecy is the DEFAULT until the gain is shown.
- The GAAR where its uncertainty cost exceeds the deadweight of avoidance: the choosers split; the GAAR with binding
  advance rulings is the code's DEFAULT (rulings lower the uncertainty cost).
- No new priority rule. No rule above the veil is added.
-/
import Lex.Sanctions
import Lex.Speech

open Finset Filter

namespace Lex.TaxAdmin

open Contract (superior_irrefl not_superior_of_lt superior_of_paretoBetter Ledger)
open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff)

/-! ## 1. Evasion: Allingham and Sandmo; the h/p rule (007.28 (a), (b)) -/

section Evasion

/-- Disposable income if the evasion is not detected: income `y`, tax rate `τ`, evaded income `e` (the taxpayer keeps
the evaded tax `τ e`). -/
noncomputable def yN (y τ e : ℝ) : ℝ := y - τ * y + τ * e

/-- Disposable income if the evasion is detected: the evaded tax is collected and a penalty `θ τ e` on top. -/
noncomputable def yC (y τ θ e : ℝ) : ℝ := y - τ * y - θ * τ * e

/-- The taxpayer's expected welfare `u` from evading `e`, detected with chance `p`. -/
noncomputable def eu (u : ℝ → ℝ) (p y τ θ e : ℝ) : ℝ := (1 - p) * u (yN y τ e) + p * u (yC y τ θ e)

/-- **The risk-neutral gain from evasion** is `τ e (1 - p (1 + θ))`: the evaded tax kept when undetected, less the tax
and the penalty paid when detected. -/
theorem gain_neutral (p y τ θ e : ℝ) : eu id p y τ θ e - eu id p y τ θ 0 = τ * e * (1 - p * (1 + θ)) := by
  unfold eu yN yC; simp only [id]; ring

/-- **When evasion pays (risk-neutral; Allingham and Sandmo 1972).** For a positive tax on positive evaded income,
evasion pays exactly when `p (1 + θ) < 1`: the chance of detection times what detection costs per unit of evaded tax
is below one. -/
theorem evasion_pays_iff {p y τ θ e : ℝ} (hτ : 0 < τ) (he : 0 < e) :
    eu id p y τ θ 0 < eu id p y τ θ e ↔ p * (1 + θ) < 1 := by
  have h := gain_neutral p y τ θ e
  have hτe : 0 < τ * e := mul_pos hτ he
  constructor
  · intro hlt
    by_contra hc
    have : τ * e * (1 - p * (1 + θ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτe.le (by linarith)
    linarith
  · intro hlt
    have : 0 < τ * e * (1 - p * (1 + θ)) := mul_pos hτe (by linarith)
    linarith

/-- **The h/p rule (Becker 1968).** For `p > 0`, the payment on detection deters a risk-neutral evader exactly when it is
at least the evaded tax over the chance of detection: `p (1 + θ) τ e ≥ τ e ↔ (1 + θ) τ e ≥ τ e / p`. -/
theorem deters_iff_hp {p θ h : ℝ} (hp : 0 < p) : h ≤ p * ((1 + θ) * h) ↔ h / p ≤ (1 + θ) * h := by
  rw [div_le_iff₀ hp]; constructor <;> intro hh <;> linarith

/-- **The least deterring penalty rate `1/p - 1` falls as the chance of detection rises.** -/
theorem least_penalty_anti {p p' : ℝ} (hp : 0 < p) (hpp : p ≤ p') : 1 / p' - 1 ≤ 1 / p - 1 := by
  have := one_div_le_one_div_of_le hp hpp
  linarith

/-- **With the penalty bounded, the chance of detection has a floor.** If the penalty rate is at most `θmax` (bounded
by the offender's means and by marginal deterrence, R4) and the penalty deters (`p (1 + θ) ≥ 1`), then
`p ≥ 1 / (1 + θmax)`. -/
theorem audit_floor {p θ θmax : ℝ} (hp : 0 ≤ p) (hθ : θ ≤ θmax) (hθ0 : 0 ≤ θ) (hd : 1 ≤ p * (1 + θ)) :
    1 / (1 + θmax) ≤ p := by
  have h1 : 0 < 1 + θmax := by linarith
  rw [div_le_iff₀ h1]
  nlinarith

/-- **More audits never make more evasion attractive** (every increasing welfare `u`; decreasing differences in `p`).
For evasion `e ≤ e'`, the gain from evading `e'` rather than `e` falls as the chance of detection rises. So if, at a
chance `p`, the taxpayer does not prefer `e'` to `e`, it does not at any higher chance: the evasion it chooses is
monotone decreasing in the audit chance (Allingham and Sandmo's comparative statics in monotone form). -/
theorem more_audits_less_evasion {u : ℝ → ℝ} (hu : Monotone u) {p p' y τ θ e e' : ℝ} (hτ : 0 ≤ τ) (hθ : 0 ≤ θ)
    (hee : e ≤ e') (hpp : p ≤ p') :
    eu u p' y τ θ e' - eu u p' y τ θ e ≤ eu u p y τ θ e' - eu u p y τ θ e := by
  have hA : u (yN y τ e) ≤ u (yN y τ e') := hu (by unfold yN; nlinarith)
  have hB : u (yC y τ θ e') ≤ u (yC y τ θ e) := hu (by unfold yC; nlinarith [mul_nonneg hθ hτ])
  have key : 0 ≤ (p' - p) * ((u (yN y τ e') - u (yN y τ e)) - (u (yC y τ θ e') - u (yC y τ θ e))) :=
    mul_nonneg (by linarith) (by linarith)
  unfold eu
  nlinarith [key]

/-- **A higher penalty never makes more evasion attractive** (every increasing concave welfare `u`). For evasion
`0 ≤ e ≤ e'` and penalty rates `0 ≤ θ ≤ θ'`, the gain from evading `e'` rather than `e` is no larger under `θ'`.
The proof: detection takes more under `θ'` from the larger evasion, and concavity makes the lower incomes count more. -/
theorem higher_penalty_less_evasion {u : ℝ → ℝ} (hu : Chooser u) {p y τ θ θ' e e' : ℝ} (hp : 0 ≤ p) (hτ : 0 ≤ τ)
    (hθ : 0 ≤ θ) (hθθ : θ ≤ θ') (he : 0 ≤ e) (hee : e ≤ e') :
    eu u p y τ θ' e' - eu u p y τ θ' e ≤ eu u p y τ θ e' - eu u p y τ θ e := by
  have hτe' : 0 ≤ τ * e' := mul_nonneg hτ (he.trans hee)
  have h1 : yC y τ θ' e' ≤ yC y τ θ e' := by
    unfold yC; nlinarith [mul_nonneg (sub_nonneg.2 hθθ) hτe']
  have hd : 0 ≤ yC y τ θ e - yC y τ θ e' := by
    unfold yC; nlinarith [mul_nonneg (mul_nonneg hθ hτ) (sub_nonneg.2 hee)]
  have hinc := Contract.chooser_incr hu (a := yC y τ θ' e') (b := yC y τ θ' e' + (yC y τ θ e - yC y τ θ e'))
    (c := yC y τ θ e') (d := yC y τ θ e) h1 (by linarith) (by ring)
  have hmono : u (yC y τ θ' e' + (yC y τ θ e - yC y τ θ e')) ≤ u (yC y τ θ' e) := by
    apply hu.1
    unfold yC
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hθθ) hτ) (sub_nonneg.2 hee)]
  have key : u (yC y τ θ' e') - u (yC y τ θ' e) ≤ u (yC y τ θ e') - u (yC y τ θ e) := by linarith
  have hk := mul_le_mul_of_nonneg_left key hp
  unfold eu
  nlinarith [hk]

end Evasion

/-! ## 2. Third-party reporting and withholding (007.26 (a)) -/

section ThirdParty

/-- **Income a third party reports is deterred at any penalty** (Kleven et al. 2011): detection is certain (`q = 1`),
so `q (1 + θ) ≥ 1` for every `θ ≥ 0`. -/
theorem thirdParty_deters {θ : ℝ} (hθ : 0 ≤ θ) : (1 : ℝ) ≤ 1 * (1 + θ) := by linarith

/-- **Income only the taxpayer reports is evaded when audits are rare** (Kleven et al. 2011). With the penalty rate
bounded by `θmax` and the audit chance below `1 / (1 + θmax)`, evasion pays for a risk-neutral taxpayer
(`evasion_pays_iff`): the same penalty that deters on reported income fails on self-reported income. -/
theorem selfReported_evaded {p θ θmax : ℝ} (hp : 0 ≤ p) (hθ : θ ≤ θmax) (hlow : p < 1 / (1 + θmax))
    (hθm : 0 ≤ θmax) : p * (1 + θ) < 1 := by
  have h1 : 0 < 1 + θmax := by linarith
  rw [lt_div_iff₀ h1] at hlow
  nlinarith

/-- **Collusion fails in large firms** (Kleven, Kreiner and Saez 2016). If each of `n` employees would report a
collusive under-withholding with chance `ρ ∈ [0, 1]`, independently, the chance of detection `1 - (1 - ρ)^n` rises
with the size of the firm. -/
theorem collusion_detection_mono {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (n : ℕ) :
    1 - (1 - ρ) ^ n ≤ 1 - (1 - ρ) ^ (n + 1) := by
  have : (1 - ρ) ^ (n + 1) ≤ (1 - ρ) ^ n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (by linarith) n) (by linarith)
  linarith

/-- **In a large firm detection of collusion is near certain**: for `ρ ∈ (0, 1]`, `1 - (1 - ρ)^n → 1`. -/
theorem collusion_detection_tendsto {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) :
    Tendsto (fun n : ℕ => 1 - (1 - ρ) ^ n) atTop (nhds 1) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - ρ) (by linarith)).const_sub 1
  simpa using this

/-- **Withholding changes the timing, not the tax.** What is withheld, `w`, plus the settlement at assessment, `T - w`
(a refund if negative), is the tax `T`, whatever `w`. -/
theorem withholding_final_same (T w : ℝ) : w + (T - w) = T := by ring

variable {W : World} {C : Contract W}

/-- **The least costly enforcement (every chooser weakly, the utilitarian strictly).** Read `lA` as enforcement by
audits of self-reported income and `l3` as third-party reporting and withholding: the same conduct (the same
compliance), the same receipts, and `lA` imposes a further burden `extra ≥ 0` (audit costs, compliance costs), positive
somewhere. Then `l3` is superior (Lex.Sanctions' `Excess`). -/
theorem cheaper_enforcement_superior (L : Ledger C) {l3 lA : C.Law} {extra : C.State → W.Being → ℝ}
    (h : Contract.Excess L l3 lA extra) (hpos : ∃ s b, 0 < extra s b) : C.Superior l3 lA :=
  h.superior hpos

/-- **The costlier regime is not justified (every chooser)** where the cheaper one is feasible. -/
theorem costlier_not_justified (L : Ledger C) {l3 lA : C.Law} {extra : C.State → W.Being → ℝ}
    (h : Contract.Excess L l3 lA extra) (hl : l3 ∈ C.feasible) (hpos : ∃ s b, 0 < extra s b) : ¬ C.Justified lA :=
  h.not_justified hl hpos

/-- **Honest error is not penalized (every chooser).** A penalty on an error the taxpayer did not choose changes no
conduct and pays no one more: it is an excess burden (`Excess`), and the law with it is not justified where the law
without it (tax and interest only) is feasible. -/
theorem honest_error_penalty_not_justified (L : Ledger C) {lI lP : C.Law} {pen : C.State → W.Being → ℝ}
    (h : Contract.Excess L lI lP pen) (hl : lI ∈ C.feasible) (hpos : ∃ s b, 0 < pen s b) : ¬ C.Justified lP :=
  h.not_justified hl hpos

end ThirdParty

/-! ## 3. Tax data and publication (007.26 (b), 007.31) -/

section Secrecy

variable {W : World} {C : Contract W}

/-- **Tax data are personal data (every chooser).** A law that leaves a taxpayer's return in the hands of others beyond
its control (`Exposure`: in every state in which the holder is bad, the taxpayer is worse off), where the exposure
protects no other being directly, is not justified when the law that keeps the return under the taxpayer's control
(used only for assessment) is feasible. -/
theorem exposure_not_justified {lE lS : C.Law} {a d : W.Being} (hf : lS ∈ C.feasible)
    (he : Speech.Exposure C lE lS a d) (hD : Speech.DirectHarmOnly C lE lS d ∅) : ¬ C.Justified lE :=
  Speech.not_justified_exposure hf he hD

/-- **The publication test** (clean): publication without consent passes the privacy bar exactly when the
compliance gain to others exceeds the expected exposure cost. Anonymised and aggregate data carry no exposure cost
(`X = 0`), so they pass whenever they inform (`G > 0`). -/
theorem publication_test_iff {G X : ℝ} : 0 < G - X ↔ X < G := sub_pos

/-- **A class presumption with a case-by-case exception decides each record as the case-by-case test would.** For a
class of records `R`, deciding each record by its own test (disclose when its gain exceeds its exposure cost) keeps
secret exactly the records whose gain is at most their cost; where every record of the class fails the test (no
special facts), the whole class stays secret, which is tax secrecy, reached record by record, not by a class secret. -/
theorem case_by_case_uniform {ι : Type*} (R : Finset ι) (g x : ι → ℝ) (h : ∀ r ∈ R, g r ≤ x r) :
    R.filter (fun r => x r < g r) = ∅ := by
  ext r
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
  exact h r

end Secrecy

/-! ## 4. Audits: by lot and by risk, not by the auditor (007.27) -/

section Audits

variable {W : World} {C : Contract W}

/-- **Premise: discretion.** Under `lD` the auditor `k` chooses whom to audit; under `lR` the selection is by lot or by
a risk score fixed in advance. The target `t` is never worse off under `lR`, and strictly better off in every state in
which the auditor is bad (a bad auditor selects for extortion or harassment); no other being can expect less under
`lR`, by any chooser's lights (lot costs no being more). -/
structure Discretion (C : Contract W) (lD lR : C.Law) (k t : W.Being) : Prop where
  auditor_actor : W.actor k
  target_never_worse : ∀ s, C.welfare lD s t ≤ C.welfare lR s t
  bad_auditor_harms : ∀ s, C.bad s k → C.welfare lD s t < C.welfare lR s t
  others : ∀ φ, Chooser φ → ∀ c, c ≠ t → C.expect φ lD c ≤ C.expect φ lR c

/-- If no other being is worse off under `lR` in any state, no other being can expect less, by any chooser's lights. -/
theorem others_of_le {lD lR : C.Law} {t : W.Being} (h : ∀ s c, c ≠ t → C.welfare lD s c ≤ C.welfare lR s c) :
    ∀ φ, Chooser φ → ∀ c, c ≠ t → C.expect φ lD c ≤ C.expect φ lR c :=
  fun _ hφ c hc => Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h s c hc)) (C.prob_pos s).le

/-- **Selection by lot or score is superior to the auditor's choice (every chooser).** Under `Discretion`, the law that
takes the choice from the auditor is superior: by G2 the auditor is bad in some state (core
`superior_of_bad_harm`). -/
theorem Discretion.superior {lD lR : C.Law} {k t : W.Being} (h : Discretion C lD lR k t) : C.Superior lR lD :=
  Contract.superior_of_bad_harm h.auditor_actor h.target_never_worse h.bad_auditor_harms h.others

/-- **The auditor's choice is not justified (every chooser)** where selection by lot or score is feasible. -/
theorem discretion_not_justified {lD lR : C.Law} {k t : W.Being} (h : Discretion C lD lR k t)
    (hf : lR ∈ C.feasible) : ¬ C.Justified lD :=
  fun hj => hj.2 lR hf h.superior

/-- **Never by kind.** A selection rule by kind (or by any trait fixed in advance) misjudges each actor in some state:
it selects it when it is honest or passes it over when it evades (G2; `DueProcess.provision_misjudges`). Risk scores
rest on conduct (filings, reports), never on kind, substrate or lineage. -/
theorem audit_by_kind_misjudges (κ : Kind) {b : W.Being} (hb : W.actor b) :
    ∃ s, (W.kind b = κ ∧ ¬ C.bad s b) ∨ (¬ W.kind b = κ ∧ C.bad s b) :=
  DueProcess.provision_misjudges (C := C) (fun x => W.kind x = κ) hb

/-- **Risk-selected audits overstate the tax gap.** The population's rate of evasion `m` is the mix
`α mS + (1 - α) mR` of the rate among the high-scored (`mS`, share `α ∈ [0, 1]`) and the rest (`mR`). Where the score is
informative (`mR ≤ mS`) the rate observed in risk-selected audits is at least the population's. A lot samples the
population: its expected rate is `m` itself. -/
theorem risk_overstates {α mS mR : ℝ} (hα1 : α ≤ 1) (hS : mR ≤ mS) : α * mS + (1 - α) * mR ≤ mS := by
  nlinarith

/-- **The bias is zero exactly when every audit is risk-selected or the score is uninformative.** -/
theorem risk_bias_zero_iff {α mS mR : ℝ} : α * mS + (1 - α) * mR = mS ↔ α = 1 ∨ mS = mR := by
  constructor
  · intro h
    have : (1 - α) * (mR - mS) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · rw [h]; ring
    · rw [h]; ring

end Audits

/-! ## 5. Voluntary disclosure (007.28 (c); Kaplow and Shavell 1994) -/

section Disclosure

/-- **The derived disclosure payment**: the expected sanction the evader faced, `p (1 + θ) τ e` (the tax and the
penalty, times the chance of detection), with interest for the time elapsed. -/
noncomputable def disclosure (p θ te : ℝ) : ℝ := p * (1 + θ) * te

/-- **Under deterrence the disclosure payment is at least the tax.** If `p (1 + θ) ≥ 1` and the evaded tax `te ≥ 0`,
the discloser pays at least `te`: disclosure never rewards evasion. -/
theorem disclosure_ge_tax {p θ te : ℝ} (hd : 1 ≤ p * (1 + θ)) (hte : 0 ≤ te) : te ≤ disclosure p θ te := by
  unfold disclosure; nlinarith

/-- **The payment is the tax alone (interest, no penalty: AO 371) exactly when the penalty deters exactly**,
`p (1 + θ) = 1`. -/
theorem disclosure_eq_tax_iff {p θ te : ℝ} (hte : 0 < te) : disclosure p θ te = te ↔ p * (1 + θ) = 1 := by
  unfold disclosure
  constructor
  · intro h
    have : (p * (1 + θ) - 1) * te = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · linarith
  · intro h; rw [h, one_mul]

/-- **Otherwise the payment carries a surcharge** `(p (1 + θ) - 1) τ e` over the tax (compare AO 398a's surcharge). -/
theorem surcharge_eq (p θ te : ℝ) : disclosure p θ te - te = (p * (1 + θ) - 1) * te := by
  unfold disclosure; ring

/-- **Disclosure after detection would undo deterrence.** If an evader could still disclose once detected, it would
pay the disclosure payment only when detected: expected cost `p · disclosure`. At exact deterrence (`p (1 + θ) = 1`)
with `p < 1` and `te > 0`, that is below the tax: evasion pays. Hence disclosure only before detection. -/
theorem late_disclosure_pays {p θ te : ℝ} (hp1 : p < 1) (hexact : p * (1 + θ) = 1) (hte : 0 < te) :
    p * disclosure p θ te < te := by
  unfold disclosure
  rw [hexact, one_mul]
  nlinarith

/-- **Disclosure after a signal of detection, at the unconditional price, lowers the expected cost of evasion.** An
evader who learns with chance `σ` (part of the chance `p` of detection) that detection is coming, and then discloses
at the payment `r`, expects to pay `σ r + (p - σ)(1 + θ) te` instead of `p (1 + θ) te`: less by `σ ((1 + θ) te - r)`.
Hence the bar from the first notice of an audit (AO 371 (2)), when the conditional chance of detection is one. -/
theorem signal_lowers_cost (p σ θ te r : ℝ) :
    σ * r + (p - σ) * ((1 + θ) * te) = p * ((1 + θ) * te) - σ * ((1 + θ) * te - r) := by ring

/-- **An exemption at the tax alone deters less than the derived payment.** For the strategy "evade, and disclose at
the first signal" (signal chance `σ ≥ 0`), the expected cost under an exemption (`r = te`) falls short of that under
the derived payment by `σ (p (1 + θ) - 1) te ≥ 0` when the penalty deters (`p (1 + θ) ≥ 1`). -/
theorem exemption_deters_less {p σ θ te : ℝ} (hσ : 0 ≤ σ) (hd : 1 ≤ p * (1 + θ)) (hte : 0 ≤ te) :
    σ * te + (p - σ) * ((1 + θ) * te) ≤ σ * disclosure p θ te + (p - σ) * ((1 + θ) * te) := by
  have := disclosure_ge_tax hd hte
  nlinarith

variable {W : World} {C : Contract W}

/-- **Voluntary disclosure behind the veil (every chooser weakly, the utilitarian strictly).** If the discloser `o`
bears, in every state, its expected welfare under the law without disclosure (the derived payment: deterrence
unchanged), and every other being is no worse off and some strictly (the audit spared), the law with disclosure is
superior (Lex.Sanctions' `selfReport_superior`, by Jensen). -/
theorem disclosure_superior {lN lV : C.Law} {o : W.Being}
    (ho : ∀ s, C.welfare lV s o = (∑ s' ∈ C.states, C.prob s' * C.welfare lN s' o) / Contract.mass C)
    (hrest : ∀ s b, b ≠ o → C.welfare lN s b ≤ C.welfare lV s b)
    (hgain : ∃ s b, b ≠ o ∧ C.welfare lN s b < C.welfare lV s b) : C.Superior lV lN :=
  Sanctions.selfReport_superior ho hrest hgain

end Disclosure

/-! ## 6. Whistleblowers (007.28 (d); 005.25 (c)) -/

section Whistle

/-- **An insider's report raises detection**: with audits detecting with chance `p` and an insider reporting what they
miss with chance `ρ`, detection is `p + (1 - p) ρ ≥ p`. -/
theorem insider_detection {p ρ : ℝ} (hp : p ≤ 1) (hρ : 0 ≤ ρ) : p ≤ p + (1 - p) * ρ := by nlinarith

/-- **So the least deterring penalty falls** (`least_penalty_anti`). -/
theorem insider_lowers_penalty {p ρ : ℝ} (hp0 : 0 < p) (hp : p ≤ 1) (hρ : 0 ≤ ρ) :
    1 / (p + (1 - p) * ρ) - 1 ≤ 1 / p - 1 :=
  least_penalty_anti hp0 (insider_detection hp hρ)

/-- **A false report is unprofitable exactly when the reward times the court's error is at most the expected perjury
sanction**: `R e ≤ q P`. The reward is paid only on a court's verification, so it is capped by `q P / e`. -/
theorem false_report_unprofitable_iff {R e q P : ℝ} : R * e - q * P ≤ 0 ↔ R * e ≤ q * P := sub_nonpos

end Whistle

/-! ## 7. Avoidance: a general rule against specific rules (007.29; Weisbach 2002; Kaplow 1992) -/

section Avoidance

/-- **Specific rules leak.** Forms of avoidance are numbered; form `n` costs `c n` to use and saves `S`. With the
forms in `F` closed by specific rules, avoidance pays whenever some form outside `F` costs less than it saves. -/
theorem specific_rules_leak {c : ℕ → ℝ} {S : ℝ} (F : Finset ℕ) {n : ℕ} (hn : n ∉ F) (hc : c n < S) :
    ∃ m, m ∉ F ∧ c m < S := ⟨n, hn, hc⟩

/-- **No finite list of specific rules stops avoidance** where cheap substitutes exist beyond every bound (each
loophole closed opens the next): for every finite set of closed forms, some open form still pays. -/
theorem no_finite_list_suffices {c : ℕ → ℝ} {S : ℝ} (hsub : ∀ N, ∃ n, N ≤ n ∧ c n < S) (F : Finset ℕ) :
    ∃ m, m ∉ F ∧ c m < S := by
  obtain ⟨n, hn, hc⟩ := hsub (F.sup id + 1)
  refine ⟨n, fun hF => ?_, hc⟩
  have : n ≤ F.sup id := Finset.le_sup (f := id) hF
  omega

/-- **The cost of rules per form eventually exceeds a standard's** (Kaplow 1992). A specific rule costs `Pr > 0` to
make per form and `ar` per application; a standard costs `Ps` once and `as` per application. For `n` applications,
some number `k` of forms makes the rules costlier. -/
theorem standard_eventually_cheaper {Pr Ps ar as n : ℝ} (hPr : 0 < Pr) :
    ∃ k : ℕ, Ps + n * as < k * Pr + n * ar := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((Ps + n * as - n * ar) / Pr)
  refine ⟨k, ?_⟩
  rw [div_lt_iff₀ hPr] at hk
  linarith

/-- **A general anti-avoidance rule deters every form** exactly when the expected saving after the court disregards
the arrangement (chance `π`) is no more than the cost of each form: `(1 - π) S ≤ c n` for all `n`. -/
theorem gaar_deters_iff {c : ℕ → ℝ} {S π : ℝ} : (∀ n, ¬ c n < (1 - π) * S) ↔ ∀ n, (1 - π) * S ≤ c n :=
  forall_congr' fun _ => not_lt

/-- **Concurrence cuts the chance of abuse** (the standard applied by a court, not the tax office alone). If the office
is bad with chance `p` and the court, independently, with chance `q < 1`, an abusive application needs both: `p q`,
below `p` whenever `p > 0`. -/
theorem concurrence_cuts {p q : ℝ} (hp : 0 < p) (hq : q < 1) : p * q < p := by nlinarith

end Avoidance

/-! ## 8. Amnesties and time inconsistency (007.30 (b); Kydland and Prescott 1977) -/

section Amnesty

/-- The expected cost of evasion when an amnesty letting the evader pay `a te` is anticipated with chance `α`. -/
noncomputable def amnestyCost (α a p θ te : ℝ) : ℝ := α * (a * te) + (1 - α) * (p * (1 + θ) * te)

/-- **An anticipated amnesty lowers the expected cost of evasion** wherever it asks less than the expected sanction
(`a < p (1 + θ)`): the cost falls as the anticipation `α` rises. -/
theorem amnesty_cost_anti {a p θ te α α' : ℝ} (hlt : a < p * (1 + θ)) (hte : 0 ≤ te) (hαα : α ≤ α') :
    amnestyCost α' a p θ te ≤ amnestyCost α a p θ te := by
  unfold amnestyCost
  nlinarith [mul_nonneg (sub_nonneg.2 hαα) (mul_nonneg (sub_nonneg.2 hlt.le) hte)]

/-- **At exact deterrence an anticipated amnesty makes evasion pay.** With `p (1 + θ) = 1`, an amnesty asking `a < 1`
of the evaded tax, anticipated with chance `α > 0`, leaves the expected cost of evading below the tax evaded. -/
theorem anticipated_amnesty_pays {a p θ te α : ℝ} (hexact : p * (1 + θ) = 1) (ha : a < 1) (hα : 0 < α)
    (hte : 0 < te) : amnestyCost α a p θ te < te := by
  unfold amnestyCost
  rw [hexact]
  nlinarith [mul_pos hα (mul_pos (sub_pos.2 ha) hte)]

/-- **Standing disclosure at the expected sanction is not an amnesty**: it asks exactly the expected sanction, so
anticipating it changes nothing (`α` drops out). -/
theorem disclosure_not_amnesty (α p θ te : ℝ) : amnestyCost α (p * (1 + θ)) p θ te = p * (1 + θ) * te := by
  unfold amnestyCost; ring

end Amnesty

/-! ## 9. Limitation of assessment (007.32) -/

section Limitation

/-- **The ages at which assessment pays form an initial segment.** If the value `V` of assessing at age `n` falls and
its cost `K` (decayed evidence, more errors) rises, and assessing at age `n` pays, it pays at every earlier age. So a
limitation period exists. -/
theorem assessment_pays_earlier {V K : ℕ → ℝ} (hV : Antitone V) (hK : Monotone K) {m n : ℕ} (hmn : m ≤ n)
    (h : K n ≤ V n) : K m ≤ V m :=
  (hK hmn).trans (h.trans (hV hmn))

/-- **The period for evasion is at least the period for honest error.** If the value of assessing evasion is at
least that of correcting an honest error at every age (deterrence adds to the correction), every age at which
correcting the error pays is one at which assessing the evasion pays. -/
theorem period_mono {Vev Verr K : ℕ → ℝ} (h : ∀ n, Verr n ≤ Vev n) {n : ℕ} (hn : K n ≤ Verr n) : K n ≤ Vev n :=
  hn.trans (h n)

/-- **A clock from the act lets concealment defeat the sanction.** If the sanction applies only when detection comes
within `L` of the act, an evader whose concealment delays detection to `D > L` bears nothing. -/
theorem act_clock_concealment {L D S : ℝ} (hD : L < D) : (if D ≤ L then S else 0) = 0 := by
  simp [not_le.2 hD]

/-- **A clock from discovery keeps the sanction up to the long-stop.** With the chance `F t` that detection comes by
time `t` rising in `t`, a long-stop `Λ ≥ L` keeps at least the expected sanction a clock of `L` from the act would. -/
theorem discovery_clock_keeps {F : ℝ → ℝ} (hF : Monotone F) {L Λ S : ℝ} (hL : L ≤ Λ) (hS : 0 ≤ S) :
    F L * S ≤ F Λ * S :=
  mul_le_mul_of_nonneg_right (hF hL) hS

end Limitation

/-! ## M. Models: three persons, one bad actor per state (G3)

Every model is a `Contract` over three persons of any kinds but animals (`Worlds.mk3`), one bad actor
per state, so G3 holds (`mk3_badMinority`). Each welfare table is what the clean result named in its docstring gives. -/

section Models

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-! ### Third-party reporting: the excess premise is consistent -/

/-- Welfare in model TP. Third-party reporting (`true`): `(0, 0, 0)`. Audits of self-reported income with the same
compliance (`false`): the audits cost person 0 one: `(-1, 0, 0)`. -/
noncomputable def wTP (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![0, 0, 0] else ![-1, 0, 0]

/-- **The least-cost premise is consistent, with G3 (model TP).** Whatever the kinds of the three persons: the audit
regime is the third-party regime plus an excess burden (the same conduct and receipts); third-party reporting is
superior and justified, the audit regime is not justified. -/
theorem thirdParty_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (L : Ledger C) (l3 lA : C.Law) (extra : C.State → Fin 3 → ℝ),
      BadMinority C ∧ Contract.Excess L l3 lA extra ∧ C.Superior l3 lA ∧ C.Justified l3 ∧ ¬ C.Justified lA := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wTP (fun _ _ _ => ()) (fun _ _ => True)
  let L := Contract.Ledger.trivial C
  have hE : Contract.Excess L true false (fun s b => wTP true s b - wTP false s b) := by
    refine ⟨rfl, fun _ _ => rfl, fun s b => ?_, fun s b => ?_⟩
    · show -wTP false s b = -wTP true s b + (wTP true s b - wTP false s b)
      ring
    · fin_cases b <;> norm_num [wTP]
  have hpos : ∃ s b, 0 < (fun s b => wTP true s b - wTP false s b) s b :=
    ⟨((0 : Fin 3), ()), 0, by norm_num [wTP]⟩
  have hsup : C.Superior true false := cheaper_enforcement_superior L hE hpos
  exact ⟨C, L, true, false, _, mk3_badMinority _ _ _, hE, hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup),
    costlier_not_justified L hE (Set.mem_univ _) hpos⟩

/-! ### Audits: lot against the auditor's choice -/

/-- Welfare in models AU. Person 2 is the auditor, person 1 a taxpayer it may target, person 0 the other taxpayers.
Under the auditor's choice (`false`) a bad auditor (the states where person 2 is bad) extorts the target, who loses
6; otherwise nothing happens. Under selection by lot or score (`true`) no extortion pays; the selection costs
person 0 `c`. -/
noncomputable def wAU (c : ℝ) (l : Bool) (s : Fin 3 × Unit) : Fin 3 → ℝ :=
  if l then ![-c, 0, 0] else (if s.1 = 2 then ![0, -6, 0] else ![0, 0, 0])

/-- **Selection by lot is consistent, with G3 (model AU1).** Whatever the kinds of the three persons, with selection by
lot costing nothing more: `Discretion` holds, lot is superior and justified, the auditor's choice is not justified. -/
theorem audit_lot_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lD lR : C.Law), BadMinority C ∧ Discretion C lD lR 2 1 ∧
      C.Superior lR lD ∧ C.Justified lR ∧ ¬ C.Justified lD := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wAU 0) (fun _ _ _ => ()) (fun _ _ => True)
  have hD : Discretion C false true 2 1 := by
    refine ⟨trivial, fun s => ?_, fun s hs => ?_, others_of_le fun s c hc => ?_⟩
    · show wAU 0 false s 1 ≤ wAU 0 true s 1
      by_cases h : s.1 = 2 <;> simp [wAU, h]
    · have h2 : s.1 = 2 := (show (2 : Fin 3) = s.1 from hs).symm
      show wAU 0 false s 1 < wAU 0 true s 1
      simp [wAU, h2]
    · show wAU 0 false s c ≤ wAU 0 true s c
      fin_cases c
      · by_cases h : s.1 = 2 <;> simp [wAU, h]
      · exact absurd rfl hc
      · by_cases h : s.1 = 2 <;> simp [wAU, h]
  have hsup := hD.superior
  exact ⟨C, false, true, mk3_badMinority _ _ _, hD, hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), discretion_not_justified hD (Set.mem_univ _)⟩

/-- **The clause "lot costs no being more" is needed (model AU2).** With G3 and selection by lot costing person 0
three (above the expected extortion, 6 / 3 = 2), the auditor's choice is justified: the utilitarian strictly prefers it.
Lot is then kept only where its cost is below the expected abuse it prevents. -/
theorem audit_cost_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lD lR : C.Law), BadMinority C ∧ C.Justified lD ∧
      (∀ T, C.value T id lR < C.value T id lD) := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wAU 3) (fun _ _ _ => ()) (fun _ _ => True)
  have hid : ∀ T, C.value T id true < C.value T id false := fun T => by
    rw [mk3_value, mk3_value]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, wAU]
    norm_num
  exact ⟨C, false, true, mk3_badMinority _ _ _,
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hid)), hid⟩

/-! ### Publication of returns -/

/-- Welfare in models PB. Persons 0 and 1 are taxpayers, person 2 a reader. Secrecy (`false`): `(0, 0, 0)`. Under
publication (`true`) a bad reader (states where person 2 is bad) misuses the published returns: each taxpayer loses
`x`; the compliance publication induces gives everyone `g`. -/
noncomputable def wPB (g x : ℝ) (l : Bool) (s : Fin 3 × Unit) : Fin 3 → ℝ :=
  if l then (if s.1 = 2 then ![g - x, g - x, g] else ![g, g, g]) else ![0, 0, 0]

/-- **Secrecy is superior where publication raises no compliance (model PB1, every chooser).** With no compliance
gain and an exposure cost of 1, secrecy is superior and justified, publication is not. -/
theorem secrecy_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lP : C.Law), BadMinority C ∧ C.Superior lS lP ∧
      C.Justified lS ∧ ¬ C.Justified lP := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wPB 0 1) (fun _ _ _ => ()) (fun _ _ => True)
  have hsup : C.Superior false true := by
    refine superior_of_paretoBetter ⟨fun s b => ?_, ⟨((2 : Fin 3), ()), 0, ?_⟩⟩
    · show wPB 0 1 true s b ≤ wPB 0 1 false s b
      fin_cases b <;> by_cases h : s.1 = 2 <;> simp [wPB, h]
    · show wPB 0 1 true ((2 : Fin 3), ()) 0 < wPB 0 1 false ((2 : Fin 3), ()) 0
      norm_num [wPB]
  exact ⟨C, false, true, mk3_badMinority _ _ _, hsup,
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hsup), fun hj => hj.2 false (Set.mem_univ _) hsup⟩

/-- **Where publication raises compliance on average, the choosers split (model PB2).** With a compliance gain of 1
to everyone and an exposure cost of 2 when the reader is bad, both laws are justified: the utilitarian strictly prefers
publication, the chooser `min (·, 0)` strictly prefers secrecy. The veil leaves the question to the cascade's freedom
step, which weighs the compliance gain against the exposure (an empirical test). -/
theorem publication_split_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lP : C.Law), BadMinority C ∧ C.Justified lS ∧ C.Justified lP ∧
      (∀ T, C.value T id lS < C.value T id lP) ∧
      (∀ T, C.value T (fun x => min x 0) lP < C.value T (fun x => min x 0) lS) := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wPB 1 2) (fun _ _ _ => ()) (fun _ _ => True)
  have hid : ∀ T, C.value T id false < C.value T id true := fun T => by
    rw [mk3_value, mk3_value]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, wPB]
    norm_num
  have hmin : ∀ T, C.value T (fun x => min x 0) true < C.value T (fun x => min x 0) false := fun T => by
    rw [mk3_value, mk3_value]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, wPB]
  exact ⟨C, false, true, mk3_badMinority _ _ _,
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min 0) (Filter.Eventually.of_forall hmin)),
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hid)), hid, hmin⟩

/-! ### Whistleblowers -/

/-- Welfare in models WB. Person 0 is the public, person 1 a taxpayer who may be falsely accused, person 2 an insider.
No reward (`false`): `(0, 0, 0)`. With a reward (`true`) the evasion the insider's reports deter raises the public's
welfare by 1; where the insider is bad (states where person 2 is bad) it accuses person 1 falsely, who loses 1 unless
compensated (`comp`), in which case the public pays the compensation. -/
noncomputable def wWB (comp : Bool) (l : Bool) (s : Fin 3 × Unit) : Fin 3 → ℝ :=
  if l then (if s.1 = 2 then (if comp then ![0, 0, 0] else ![1, -1, 0]) else ![1, 0, 0]) else ![0, 0, 0]

/-- **With the falsely accused compensated, the reward is superior (model WB1, every chooser).** The reward is
justified and no reward is not. -/
theorem whistle_compensated_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lR : C.Law), BadMinority C ∧ C.Superior lR lN ∧
      C.Justified lR ∧ ¬ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wWB true) (fun _ _ _ => ()) (fun _ _ => True)
  have hsup : C.Superior true false := by
    refine superior_of_paretoBetter ⟨fun s b => ?_, ⟨((0 : Fin 3), ()), 0, ?_⟩⟩
    · show wWB true false s b ≤ wWB true true s b
      fin_cases b <;> by_cases h : s.1 = 2 <;> simp [wWB, h]
    · show wWB true false ((0 : Fin 3), ()) 0 < wWB true true ((0 : Fin 3), ()) 0
      norm_num [wWB]
  exact ⟨C, false, true, mk3_badMinority _ _ _, hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), fun hj => hj.2 true (Set.mem_univ _) hsup⟩

/-- **Without compensation the choosers split (model WB2): compensation is needed.** Both laws are justified: the
utilitarian strictly prefers the reward (gain 3 against an expected false-accusation cost of 1), the chooser
`min (·, 0)` strictly prefers no reward (the falsely accused bears the loss). -/
theorem whistle_uncompensated_split :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lR : C.Law), BadMinority C ∧ C.Justified lN ∧ C.Justified lR ∧
      (∀ T, C.value T id lN < C.value T id lR) ∧
      (∀ T, C.value T (fun x => min x 0) lR < C.value T (fun x => min x 0) lN) := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wWB false) (fun _ _ _ => ()) (fun _ _ => True)
  have hid : ∀ T, C.value T id false < C.value T id true := fun T => by
    rw [mk3_value, mk3_value]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, wWB]
  have hmin : ∀ T, C.value T (fun x => min x 0) true < C.value T (fun x => min x 0) false := fun T => by
    rw [mk3_value, mk3_value]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, wWB]
  exact ⟨C, false, true, mk3_badMinority _ _ _,
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min 0) (Filter.Eventually.of_forall hmin)),
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hid)), hid, hmin⟩

/-! ### The general anti-avoidance rule -/

/-- Welfare in models GA. Person 0 the other taxpayers, person 1 a taxpayer with a legitimate transaction, person 2 an
avoider. Specific rules only (`false`): the avoider shifts 3 of tax onto the others and spends 1 on planning:
`(-3, 0, 2)`. A general anti-avoidance rule (`true`): no avoidance; the legitimate transactor bears the uncertainty
cost `U`: `(0, -U, 0)`. -/
noncomputable def wGA (U : ℝ) (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![0, -U, 0] else ![-3, 0, 2]

/-- **The GAAR is superior where its uncertainty cost is small (model GA1, every chooser).** With `U = 1/2` (below the
avoidance it deters in the spread sense: `(-3, 2)` is a loss and a spread of `(0, -1/2)`), every chooser weakly prefers
the GAAR and the utilitarian strictly; the GAAR is justified and specific rules alone are not. -/
theorem gaar_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lG : C.Law), BadMinority C ∧ C.Superior lG lS ∧
      C.Justified lG ∧ ¬ C.Justified lS := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wGA (1 / 2)) (fun _ _ _ => ()) (fun _ _ => True)
  have hsup : C.Superior true false := by
    refine ⟨fun φ hφ => Filter.Eventually.of_forall fun T => ?_, id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · rw [mk3_value, mk3_value]
      have hs := Contract.spread_le hφ (a := 0) (b := -1 / 2) (a' := -3) (b' := 2) (by norm_num) (by norm_num)
        (by norm_num)
      simp [wGA]
      linarith
    · rw [mk3_value, mk3_value]
      simp [wGA]
      norm_num
  exact ⟨C, false, true, mk3_badMinority _ _ _, hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), fun hj => hj.2 true (Set.mem_univ _) hsup⟩

/-- **Where the uncertainty cost exceeds the deadweight of avoidance, the choosers split (model GA2): the spread
condition is needed.** With `U = 2`, both regimes are justified: the utilitarian strictly prefers specific rules
(the avoidance wastes 1, the uncertainty 2), the chooser `min (·, -2)` strictly prefers the GAAR (avoidance shifts tax
onto the others, a regressive transfer). -/
theorem gaar_split_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lG : C.Law), BadMinority C ∧ C.Justified lS ∧ C.Justified lG ∧
      (∀ T, C.value T id lG < C.value T id lS) ∧
      (∀ T, C.value T (fun x => min x (-2)) lS < C.value T (fun x => min x (-2)) lG) := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wGA 2) (fun _ _ _ => ()) (fun _ _ => True)
  have hid : ∀ T, C.value T id true < C.value T id false := fun T => by
    rw [mk3_value, mk3_value]
    simp [wGA]
    norm_num
  have hmin : ∀ T, C.value T (fun x => min x (-2)) false < C.value T (fun x => min x (-2)) true := fun T => by
    rw [mk3_value, mk3_value]
    simp [wGA]
    norm_num
  exact ⟨C, false, true, mk3_badMinority _ _ _,
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hid)),
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt (chooser_min (-2)) (Filter.Eventually.of_forall hmin)),
    hid, hmin⟩

/-! ### Amnesties -/

/-- Welfare in models AM. Person 0 the taxpayers who lose revenue to the evasion an anticipated amnesty invites,
person 1 the beneficiaries of the revenue the amnesty recovers, person 2 untouched. A bar on amnesties (`false`):
`(0, 0, 0)`. An amnesty (`true`): `(-d, 1, 0)`, where `d` is the revenue lost to the evasion its anticipation
invites. -/
noncomputable def wAM (d : ℝ) (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![-d, 1, 0] else ![0, 0, 0]

/-- **Where the amnesty is anticipated, the bar is superior (model AM1, every chooser).** With the evasion it invites
costing 3 against a one-off recovery of 1, every chooser weakly prefers the bar (`(-3, 1)` is a loss and a spread of
`(0, 0)`) and the utilitarian strictly; the bar is justified and the amnesty is not. -/
theorem amnesty_bar_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lB lA : C.Law), BadMinority C ∧ C.Superior lB lA ∧
      C.Justified lB ∧ ¬ C.Justified lA := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wAM 3) (fun _ _ _ => ()) (fun _ _ => True)
  have hsup : C.Superior false true := by
    refine ⟨fun φ hφ => Filter.Eventually.of_forall fun T => ?_, id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · rw [mk3_value, mk3_value]
      have hs := Contract.spread_le hφ (a := 0) (b := 0) (a' := -3) (b' := 1) (by norm_num) (by norm_num)
        (by norm_num)
      simp [wAM]
      linarith
    · rw [mk3_value, mk3_value]
      simp [wAM]
  exact ⟨C, false, true, mk3_badMinority _ _ _, hsup,
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hsup), fun hj => hj.2 false (Set.mem_univ _) hsup⟩

/-- **A credible one-off amnesty that changes no conduct is superior to none (model AM2): anticipation is needed.**
With no evasion invited (`d = 0`), the amnesty only recovers revenue; it is superior and justified, and the bar is
not. -/
theorem oneoff_amnesty_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lB lA : C.Law), BadMinority C ∧ C.Superior lA lB ∧
      C.Justified lA ∧ ¬ C.Justified lB := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wAM 0) (fun _ _ _ => ()) (fun _ _ => True)
  have hsup : C.Superior true false := by
    refine superior_of_paretoBetter ⟨fun s b => ?_, ⟨((0 : Fin 3), ()), 1, ?_⟩⟩
    · show wAM 0 false s b ≤ wAM 0 true s b
      fin_cases b <;> norm_num [wAM]
    · show wAM 0 false ((0 : Fin 3), ()) 1 < wAM 0 true ((0 : Fin 3), ()) 1
      norm_num [wAM]
  exact ⟨C, false, true, mk3_badMinority _ _ _, hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), fun hj => hj.2 true (Set.mem_univ _) hsup⟩

end Models

end Lex.TaxAdmin
