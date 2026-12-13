/-
Lex.NationalSecurity: state secrecy and classification, secrets in court and secret courts, military justice,
investment screening and emergency economic powers, derived from the veil. Moved
out: the selection lemma to the core (`Lex.select_optimal`, `select_lt_of_neg`,
`select_lt_of_missing`); `FederalCourts.superior_of_rates` is the core's `Courts.Reform.superior_of_rates`;
`abuse_deterred_iff` is proved by `Policing.abuse_deterred_iff` (`Lex.Policing` imported).

Articles 002.85 (state secrecy and classification), 003.66 (secrets in court; secret courts), 003.67 (military
justice) and 006.74 (investment screening; emergency economic powers).

Imports: `Lex.Checks` (core; `Remedy`, `TwoOffices`), `Lex.DueProcess`
(core; `Sanctions`, `Announced`, `CostOnly`, `nulla_poena`), `Lex.EqualRights` (core; `Premise`, `equalRights`, the
model `Worlds.NonRivalW`) and `Lex.FederalCourts` (the court-reform lemmas are the core's
`Courts.Reform.*`; it brings `Lex.ThreeActors` with the court model `Courts3` (G3) and `Lex.Courts` (`Reform`,
`insulation_superior`)); and `Lex.Policing` (core). Cited, not imported: Lex.AIGovernance (information hazards, AG5; export controls
binding own holders, AG6), Lex.Administration (access to records, `disclosure_superior`; reasons, `reasons_superior`;
liability of the polity, `personal_liability_shortfall`), Lex.Accountability (Const. Art 102: `sunset_optimal`,
`renew_by_other_iff`), Lex.Policing (`warrant_superior`, `warrant_lapses`; imported for
`abuse_deterred_iff`), Lex.Evidence
(`Verdicts.privilege_superior`), Lex.Defence (civilian control), Lex.WarLaw (command responsibility), Lex.Peace
(`targeted_sanctions_superior`, `listing_review_superior`), Lex.TradeII, Lex.Regulation.

Premises: the veil (`Contract.Justified`, the one normative axiom); G (holders of office bad with the same chance, not
identifiable ex ante); G3 in the joint model (`Models.court_model`: three individuals, one bad per state); I
(self-interest). "Every chooser" means every increasing concave valuation (Rawls and Harsanyi at once). "Clean" means
hypotheses on real numbers.

DERIVED.

§1 (002.85) State secrecy and classification.
 (a) An independent declassifier. Read `Checks.Remedy` with the classifying office as the acting office and a
     declassification office of a different holder as the checking one: where it stops more over-classification than
     it costs, with progressive cost, the law with it is superior (`declassifier_superior`, every chooser weakly, the
     utilitarian strictly) and the law without it not justified (`unreviewed_classification_not_justified`). Review of
     a classification by the classifier itself, or by an office under its control, stops nothing and is never superior
     (`self_declassification_void`).
 (b) Over-classification is an agency cost. Items `i` have a hazard value of secrecy `v i` and a value of disclosure
     `d i`; an office that also gains `g i ≥ 0` from hiding its own errors classifies a superset of what the veil
     would (`overclassifies`), and the net value of what it classifies is never more than that of the rule "classify
     exactly where `d i < v i`" (`select_optimal`), strictly less where it classifies one item with `v i < d i`
     (`select_lt_of_neg`).
 (c) A declassification clock. A secret's value decays (`s δᵗ`, `δ < 1`); hiding an error costs `c > 0` a period
     (oversight lost). After some age, keeping the secret never pays again (`secrecy_expires`, `expired_stays`); the
     cumulated value of permanent classification falls below every bound (`permanent_loss_unbounded`). Hence a
     clock with automatic lapse, renewable only by the independent office on reasons (the warrant's lapse, Policing).
 (d) No secret law. A sanction beyond the rules published (announced) before the act is punishment without prior law:
     a justified law imposes none (`no_secret_sanction`, `DueProcess.nulla_poena`, every chooser) and a law with one
     is not justified (`secret_sanction_not_justified`). Secret rules can classify facts (how), never the rule (what
     is forbidden, what an office may do).

§2 (003.66) Secrets in court; secret courts.
 (a) The special advocate. A cleared advocate who sees the secret evidence and argues for the excluded party catches
     a share `rₐ` of the government's wrong claims, where the judge alone, ex parte, catches `r₀ ≤ rₐ`: wrong decisions
     fall from `p (1 − r₀)` to `p (1 − rₐ)` (`advocate_rate_le`); in the veil (`Courts.Reform`, `superior_of_rates`):
     `advocate_superior`, `exparte_not_justified` (every chooser weakly, the utilitarian strictly). Against full
     disclosure the advocate tests as well and leaks less (`advocate_beats_disclosure`); against the ex parte procedure
     it pays exactly where the extra leak costs less than the errors it catches (`advocate_beats_exparte_iff`). The
     least restrictive substitute for disclosure.
 (b) Dismissal on secrecy grounds only with compensation. A meritorious claim lost to secrecy (loss `L` to one of the
     beings) against the same loss spread over all by compensation from general revenue: every chooser weakly prefers
     the spread (`spread_prefers`, Jensen). And compensation screens: an office that pays for what it hides invokes
     secrecy exactly where its value `v` exceeds the claim `L`, the optimal selection (`compensated_invocation`,
     `select_optimal`); an office that pays nothing invokes it for every `v > 0` and loses value wherever `v < L`
     (`select_lt_of_neg`).
 (c) No conviction on evidence the accused's side cannot test. A source wrong with chance `p f` (`p` the chance an
     official is bad, `f` the share of claims a bad official fabricates) yields wrongful convictions at the rate
     `p f (1 − r)`, `r` the testing rate (`wrongRate`). Untested (`r = 0`) the rate is `p f` whatever the evidence's
     apparent weight (`untested_rate`), and the standard of proof `ε` is met iff `p f ≤ ε` (`untested_meets_iff`);
     testing by a cleared defence counsel meets it iff `r ≥ 1 − ε/(p f)` (`tested_meets_iff`).
 (d) Secret courts (surveillance warrants). Their procedure is ex parte by nature: §2(a) applies (a cleared advocate
     before the warrant court; `advocate_superior`). After the measure, notification: an abuse with gain `g` is
     deterred iff `g < ρ P` (`abuse_deterred_iff`, restated from Policing); notification with chance `n` raises the
     detection chance to `ρ₀ + (1 − ρ₀) n d` (`detection`, `detection_mono`), and full notification deters every abuse
     with `g < (ρ₀ + (1 − ρ₀) d) P` that secrecy forever would not (`notification_deters`).

§3 (003.67) Military justice.
 (a) Command influence is a party's control of the judge. A judge under the convening authority (the command) errs at
     `e₀ + β (1 − e₀)` (β the chance the command presses a case it is party to), an independent one at `e₀`: insulation
     is superior where worth its cost (`command_influence_superior`, `Courts.insulation_superior`); the dependent court
     is not justified (`command_court_not_justified`).
 (b) Civil offences of soldiers at home go to the ordinary courts: with command influence `β > 0` and no extra cost of
     the ordinary court, it errs strictly less (`civil_court_at_home`). Courts-martial only where no ordinary court
     reaches (deployment abroad), with K5–K9's independence.
 (c) Service offences only as harms to others: a disciplinary offence whose conduct harms no other being is beaten by
     the law without it (`harmless_offence_not_justified`, Pareto; Criminal R1). Desertion: a sanction set at the harm
     over the detection chance deters exactly the desertions that cost more than they are worth to the deserter
     (`internalized_deters_iff`); desertion in the face of the enemy, which exposes comrades, is a crime by R1.

§4 (006.74) Investment screening; emergency economic powers.
 (a) Screening by capability, not nationality. Blocking exactly the acquisitions whose security harm `h` exceeds their
     gain `g` maximizes the value of the deals allowed (`capability_screen_optimal`); a screen by nationality loses
     strictly where it lets one harmful acquisition pass (a domestic holder of the bottleneck, `screen_lt_of_harmful`)
     or blocks one harmless one (a foreign buyer of a non-critical asset, `screen_lt_of_blocked`). In the veil, under
     Lex.EqualRights' premise: a screen withholding the right to acquire from a being as capable as one it lets acquire
     is not justified (`nationality_screen_not_justified`, every chooser). The screen binds own holders alike (AG6).
 (b) Emergency economic powers are Art 102 emergency powers. Exercised by the executive alone, an emergency is worth
     `(1 − p) G − p H` (G the gain of a genuine emergency, H the harm of a pretext); with renewal after a fraction `θ`
     of its course only by an independently chosen legislature, `p (1 − p)(1 − θ)(H − G)` more (`renewed_sub_solo`):
     renewal by another office pays exactly where `G < H` (`renewal_pays_iff`).
 (c) Asset freezes, not confiscation. A freeze immobilizes the asset as a confiscation would; wrongly imposed (chance
     `q`) it costs the being the use of its asset for the time `t` to review (`ρ t A`), a confiscation the whole `A`
     (`freeze_lt_confiscation`). Listings are reviewed by an independent court (Peace, `listing_review_superior`).

§5 Models (`Models`): each contract premise consistent, G3 where the theorem is about courts.
 - `declassifier_model`: Checks' `TwoOffices` model (H = 4, c = 1/2): the independent declassifier superior.
 - `court_model`: ThreeActors' `Courts3` model (three individuals, one bad per state, G3; rates 1/2 → 1/4, cost 1/8):
   the special advocate (`p = 1, r₀ = 1/2, rₐ = 3/4`) and independent military judges (`e₀ = 1/4, β = 1/3`) superior,
   the ex parte law not justified.
 - `screen_model`: EqualRights' `NonRivalW` world: the premise holds, a screen letting being 0 acquire and not being 1
   is not justified.
 - `clean_consistent`, `needed`: worked numbers for every clean hypothesis, and each premise shown needed (an advocate
   that tests no better gains nothing; renewal with `G ≥ H` loses; a classifier with no private gain selects
   optimally; a clock with `δ = 1` never expires).

PREMISES, each shown needed and consistent: an independent holder of the checking office (`self_declassification_void`;
consistent, `declassifier_model`); worth its cost and progressive (`Checks.Remedy.not_superior_of_lt`); `Announced` and
`CostOnly` (DueProcess; needed and consistent in `ThreeActors.Due3`, cited); a better test by the advocate (`needed`);
the court model's progressive funding (`ThreeActors.Courts3.progressive_needed`, cited); Lex.EqualRights' premise
(`screen_model`); `G < H` for renewal (`needed`); decay `δ < 1` for the clock (`needed`).

NOT DERIVABLE, and the rank suggested (all below the veil; no rule above it is added).
1. The numbers (the clock's length per class, the testing rate an advocate reaches, `G` and `H` per kind of emergency,
   which assets are bottlenecks) are empirical: DEFAULTs set by the legislature, reviewed by the courts.
2. Whether a conviction may rest on evidence only a cleared counsel has tested (the accused not seeing it) is derived
   only where `r ≥ 1 − ε/(p f)`; DEFAULT: the accused's own counsel, cleared, sees it; where that is impossible the
   charge is dropped. No absolute "confrontation" rule is added above the veil.
3. Whether a court-martial may sit for civil offences abroad when a host state's courts could: DEFAULT: the ordinary
   courts of the polity, sitting abroad where needed.

INTUITIVE ABSOLUTES DECIDED AGAINST:
 - An absolute state-secrets privilege (dismissal of the claim, no compensation, the executive's say-so final):
   rejected; a court decides, a cleared advocate tests, and dismissal carries compensation.
 - Permanent classification: rejected; every classification lapses on a clock, renewable only by the independent
   office on reasons.
 - Courts-martial for civil offences in peacetime: rejected; the ordinary courts try them.
 - Screening by nationality: rejected; screening by capability, binding own holders alike.
 - Conversely, an absolute right to see all evidence (no secrecy in court at all) is also not derived: the special
   advocate is preferred where disclosure itself causes the harm.
-/
import Lex.Checks
import Lex.DueProcess
import Lex.EqualRights
import Lex.FederalCourts
import Lex.Policing

open Finset Filter

namespace Lex.NationalSecurity

variable {W : World} {C : Contract W}

/-! ## 0. Tools: the selection lemma is in the core (`Lex.select_optimal`,
`Lex.select_lt_of_neg`, `Lex.select_lt_of_missing`). -/

/-! ## 1. (002.85) State secrecy and classification -/

section Classification

/-- **An independent declassification office is superior where worth its cost** (every chooser weakly, the
utilitarian strictly; `Checks.Remedy.superior`). Read `Checks.Remedy` with the classifying office as the acting office
(a bad holder classifies to hide its errors or its abuse, and the beings acted on lose what disclosure would have
protected) and a declassification office with a different holder as the checking one: where the over-classification
it stops outweighs its cost, and the cost is progressive, the law with it is superior. -/
theorem declassifier_superior {holder : C.Office → W.Being} {l l' : C.Law} (R : Checks.Remedy C holder l l')
    (hp : R.Progressive) (hw : R.Worth) : C.Superior l' l :=
  R.superior hp hw

/-- **Classification no independent office reviews is not justified** (every chooser), where the reviewed law is
feasible and the review is worth its cost with progressive cost. -/
theorem unreviewed_classification_not_justified {holder : C.Office → W.Being} {l l' : C.Law}
    (R : Checks.Remedy C holder l l') (hp : R.Progressive) (hw : R.Worth) (hf : l' ∈ C.feasible) :
    ¬ C.Justified l :=
  fun hj => hj.2 l' hf (R.superior hp hw)

/-- **The classifier reviewing itself reviews nothing** (`Checks.Remedy.same_holder_not_superior`): where the
declassifying office is held by the classifier (or, read with common control, by a being it controls), it is bad
exactly when the classifier is and stops nothing, so the "review" is never superior to none. -/
theorem self_declassification_void {holder : C.Office → W.Being} {l l' : C.Law} (R : Checks.Remedy C holder l l')
    (h : holder R.checking = holder R.acting) : ¬ C.Superior l' l :=
  R.same_holder_not_superior h

/-- **Over-classification** (clean). An office that classifies an item when the hazard value of secrecy `v i` plus its
own gain from hiding errors `g i ≥ 0` exceeds the value of disclosure `d i` classifies every item the veil's rule
("classify iff `d i < v i`") would, and possibly more. -/
theorem overclassifies {ι : Type*} (I : Finset ι) (v d g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) :
    I.filter (fun i => d i < v i) ⊆ I.filter (fun i => d i < v i + g i) := by
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, by linarith [hg i]⟩

/-- **Over-classification wastes value** (clean). Where the self-interested office classifies an item whose
disclosure is worth more than its secrecy (`v i₀ < d i₀ < v i₀ + g i₀`), the net value of what it classifies is
strictly below that of the veil's rule. -/
theorem overclassification_loses {ι : Type*} (I : Finset ι) (v d g : ι → ℝ) {i₀ : ι}
    (hi₀ : i₀ ∈ I) (h₁ : v i₀ < d i₀) (h₂ : d i₀ < v i₀ + g i₀) :
    ∑ i ∈ I.filter (fun i => d i < v i + g i), (v i - d i) <
      ∑ i ∈ I.filter (fun i => 0 < v i - d i), (v i - d i) :=
  select_lt_of_neg I _ (Finset.filter_subset _ _) _ (Finset.mem_filter.2 ⟨hi₀, h₂⟩) (by linarith)

/-- **A secret expires** (clean). If the value of keeping a secret at age `t` is `s δᵗ` (`0 ≤ δ < 1`) and keeping it
costs `c > 0` a period (oversight lost, errors hidden), then from some age on keeping it never pays. -/
theorem secrecy_expires {s δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hc : 0 < c) :
    ∃ T : ℕ, ∀ t ≥ T, s * δ ^ t < c := by
  have h : Tendsto (fun t : ℕ => s * δ ^ t) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).const_mul s
  exact Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds hc))

/-- **An expired secret stays expired** (clean): with `s ≥ 0` and `0 ≤ δ ≤ 1`, once keeping it does not pay it never
pays again. -/
theorem expired_stays {s δ c : ℝ} (hs : 0 ≤ s) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {t t' : ℕ} (htt : t ≤ t')
    (h : s * δ ^ t ≤ c) : s * δ ^ t' ≤ c :=
  le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ0 hδ1 htt) hs) h

/-- A geometric sum with ratio in `[0, 1)` is at most `1 / (1 − δ)`. -/
theorem geom_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (N : ℕ) : ∑ t ∈ range N, δ ^ t ≤ 1 / (1 - δ) := by
  have hpos : 0 < 1 - δ := by linarith
  rw [geom_sum_eq h1.ne N, le_div_iff₀ hpos]
  have hd : δ - 1 ≠ 0 := by linarith
  have e : (δ ^ N - 1) / (δ - 1) * (1 - δ) = 1 - δ ^ N := by
    field_simp
    ring
  rw [e]
  linarith [pow_nonneg h0 N]

/-- **Permanent classification: its cumulated value falls below every bound** (clean). Over `N` periods a secret kept
throughout is worth `∑ (s δᵗ − c)`; with `δ < 1` and `c > 0` this falls below any `M` for `N` large. -/
theorem permanent_loss_unbounded {s δ c : ℝ} (hs : 0 ≤ s) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hc : 0 < c) (M : ℝ) :
    ∃ N : ℕ, ∑ t ∈ range N, (s * δ ^ t - c) < M := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((s / (1 - δ) - M) / c)
  refine ⟨N, ?_⟩
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 : s * ∑ t ∈ range N, δ ^ t ≤ s / (1 - δ) := by
    calc s * ∑ t ∈ range N, δ ^ t ≤ s * (1 / (1 - δ)) := mul_le_mul_of_nonneg_left (geom_le hδ0 hδ1 N) hs
      _ = s / (1 - δ) := by ring
  have h2 : s / (1 - δ) - M < N * c := by
    rw [div_lt_iff₀ hc] at hN
    linarith
  linarith

/-- **No secret law: no sanction beyond the published rules** (every chooser; `DueProcess.nulla_poena`). Read the
announced rules (`ann`) as the rules published: a sanction beyond what they prescribe for the conduct is a sanction
under a secret rule, which deters nothing (premise `Announced`) and only costs the sanctioned (`CostOnly`). A justified
law imposes none. -/
theorem no_secret_sanction {S : DueProcess.Sanctions C} (hA : DueProcess.Announced S) (hC : DueProcess.CostOnly S)
    {l : C.Law} (h : C.Justified l) : ∀ s b, S.sanction l s b ≤ S.prescribed l s b :=
  DueProcess.nulla_poena hA hC h

/-- **A law sanctioning under a secret rule is not justified** (every chooser; `DueProcess.prosp_superior`): the law
that sanctions only under the published rules is feasible and superior. -/
theorem secret_sanction_not_justified {S : DueProcess.Sanctions C} (hA : DueProcess.Announced S)
    (hC : DueProcess.CostOnly S) {l : C.Law} (hr : S.Retroactive l) : ¬ C.Justified l :=
  fun h => h.2 _ (S.prosp_feasible l h.1) (DueProcess.prosp_superior hA hC hr)

end Classification

/-! ## 2. (003.66) Secrets in court; secret courts -/

section Court

/-- **The special advocate lowers the rate of wrong decisions** (clean). The government's claim is wrong with chance
`p`; the judge alone catches a share `r₀` of wrong claims, the cleared advocate `rₐ ≥ r₀`. -/
theorem advocate_rate_le {p r₀ rₐ : ℝ} (hp : 0 ≤ p) (hr : r₀ ≤ rₐ) : p * (1 - rₐ) ≤ p * (1 - r₀) := by
  nlinarith

/-- **The special advocate is superior to the ex parte procedure, where worth its cost** (every chooser weakly, the
utilitarian strictly; `Courts.Reform.superior_of_rates`). A court reform that takes the parties' rate of wrong
decisions from `p (1 − r₀)` (the judge alone hears the government's secret case) to `p (1 − rₐ)` (a cleared advocate
sees the evidence and tests it for the excluded party), at an expected cost below `p (rₐ − r₀)` times the stake, under
progressive funding. -/
theorem advocate_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p r₀ rₐ : ℝ} (hp0 : 0 ≤ p) (hr : r₀ ≤ rₐ)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = p * (1 - r₀) * case b ∧
      Courts.mass C R.wrong' b = p * (1 - rₐ) * case b)
    (hlt : R.burden < p * (rₐ - r₀) * R.stake case) : C.Superior l' l :=
  Courts.Reform.superior_of_rates R hp hc h (advocate_rate_le hp0 hr)
    (by rw [show p * (1 - r₀) - p * (1 - rₐ) = p * (rₐ - r₀) by ring]; exact hlt)

/-- **The ex parte procedure is not justified where an advocate is feasible and worth its cost** (every chooser). -/
theorem exparte_not_justified {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p r₀ rₐ : ℝ} (hp0 : 0 ≤ p) (hr : r₀ ≤ rₐ)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = p * (1 - r₀) * case b ∧
      Courts.mass C R.wrong' b = p * (1 - rₐ) * case b)
    (hlt : R.burden < p * (rₐ - r₀) * R.stake case) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hf (advocate_superior R hp hc hp0 hr h hlt)

/-- The expected cost of a procedure for secret evidence (clean): wrong decisions `p (1 − r)` at stake `L`, plus leaks
with chance `q` at harm `H`. -/
def procCost (p r L q H : ℝ) : ℝ := p * (1 - r) * L + q * H

/-- **The advocate beats full disclosure** (clean): where the advocate tests the evidence as well as the party's own
counsel would (`rₐ = r_d`) and leaks less (`qₐ < q_d`), at a harm `H > 0` of a leak, its expected cost is lower. -/
theorem advocate_beats_disclosure {p r L qa qd H : ℝ} (hq : qa < qd) (hH : 0 < H) :
    procCost p r L qa H < procCost p r L qd H := by
  unfold procCost
  nlinarith

/-- **The advocate against the ex parte procedure** (clean): the advocate (catch rate `rₐ`, leak chance `qₐ`) costs less
than the judge alone (catch rate `r₀`, no leak) exactly when the leaks it adds cost less than the errors it catches. -/
theorem advocate_beats_exparte_iff {p r₀ rₐ L qa H : ℝ} :
    procCost p rₐ L qa H < procCost p r₀ L 0 H ↔ qa * H < p * (rₐ - r₀) * L := by
  unfold procCost
  constructor <;> intro h <;> nlinarith

/-- **Spreading the loss of a dismissed claim: every chooser weakly prefers it** (Jensen). A claim dismissed on
secrecy grounds costs the claimant `L`; behind the veil one is the claimant with chance `θ`. Compensation from general
revenue spreads the loss, `θ L` on each. Every increasing concave chooser values the spread at least as highly. -/
theorem spread_prefers {φ : ℝ → ℝ} (hφ : Chooser φ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (w L : ℝ) :
    θ * φ (w - L) + (1 - θ) * φ w ≤ φ (w - θ * L) := by
  have h := hφ.2.2 (Set.mem_univ (w - L)) (Set.mem_univ w) h0 (sub_nonneg.2 h1) (by ring)
  simp only [smul_eq_mul] at h
  have e : θ * (w - L) + (1 - θ) * w = w - θ * L := by ring
  rwa [e] at h

/-- **Compensation screens the invocations of secrecy** (clean). An office that compensates the claimant invokes
secrecy in a case exactly when the value of secrecy `v i` exceeds the claim `L i`; the invocations it then makes are
the optimal selection, so no other pattern of invocations is worth more (`select_optimal`). -/
theorem compensated_invocation {ι : Type*} (I A : Finset ι) (hA : A ⊆ I) (v L : ι → ℝ) :
    ∑ i ∈ A, (v i - L i) ≤ ∑ i ∈ I.filter (fun i => L i < v i), (v i - L i) := by
  have h := select_optimal I A hA (fun i => v i - L i)
  have e : I.filter (fun i => 0 < v i - L i) = I.filter (fun i => L i < v i) :=
    Finset.filter_congr fun i _ => sub_pos
  rwa [e] at h

/-- The rate of wrongful convictions on evidence from a source wrong with chance `p f`, tested at the rate `r`. -/
def wrongRate (p f r : ℝ) : ℝ := p * f * (1 - r)

/-- **Untested, the rate of wrongful convictions is `p f` whatever the evidence's apparent weight** (clean). -/
theorem untested_rate (p f : ℝ) : wrongRate p f 0 = p * f := by
  unfold wrongRate; ring

/-- **Untested evidence meets the standard of proof only if the source's error rate does** (clean): the rate is at
most `ε` iff `p f ≤ ε`. -/
theorem untested_meets_iff {p f ε : ℝ} : wrongRate p f 0 ≤ ε ↔ p * f ≤ ε := by
  rw [untested_rate]

/-- **Tested evidence meets the standard iff the testing is good enough** (clean): with `p f > 0`, the rate is at most
`ε` iff the testing rate is at least `1 − ε / (p f)`. -/
theorem tested_meets_iff {p f r ε : ℝ} (hpf : 0 < p * f) : wrongRate p f r ≤ ε ↔ 1 - ε / (p * f) ≤ r := by
  unfold wrongRate
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpf]
  constructor <;> intro h <;> nlinarith

/-- **Abuse of a secret power is deterred iff its gain is below the expected sanction** (clean, I): with detection
chance `ρ` and sanction `P`, the abuse pays `g − ρ P`. This is `Policing.abuse_deterred_iff` (its `abusePay g ρ P` is
`g − ρ P`), which proves it (one statement, read here for secret powers). -/
theorem abuse_deterred_iff {g ρ P : ℝ} : g - ρ * P < 0 ↔ g < ρ * P := Policing.abuse_deterred_iff

/-- The chance an abuse is detected when the target is notified with chance `n` after the measure ends and then
detects and proves it with chance `d`, besides the base chance `ρ₀`. -/
def detection (ρ₀ n d : ℝ) : ℝ := ρ₀ + (1 - ρ₀) * n * d

/-- **Notification raises detection** (clean): more notification, no less detection. -/
theorem detection_mono {ρ₀ d n n' : ℝ} (hρ : ρ₀ ≤ 1) (hd : 0 ≤ d) (hn : n ≤ n') :
    detection ρ₀ n d ≤ detection ρ₀ n' d := by
  unfold detection
  have : 0 ≤ 1 - ρ₀ := by linarith
  nlinarith [mul_nonneg this hd]

/-- **Notification deters what permanent secrecy does not** (clean): an abuse with gain `g` that the base detection
leaves undeterred (`ρ₀ P ≤ g`) (not deterred without notification) is deterred under full notification when `g < (ρ₀ + (1 − ρ₀) d) P`. -/
theorem notification_deters {g ρ₀ d P : ℝ} (h0 : ρ₀ * P ≤ g) (h : g < detection ρ₀ 1 d * P) :
    ¬ g - ρ₀ * P < 0 ∧ g - detection ρ₀ 1 d * P < 0 :=
  ⟨fun hn => absurd (abuse_deterred_iff.1 hn) (not_lt.2 h0), abuse_deterred_iff.2 h⟩

end Court

/-! ## 3. (003.67) Military justice -/

section Military

/-- **Independent military judges are superior to judges under the command, where worth the cost** (every chooser
weakly, the utilitarian strictly; `Courts.insulation_superior`). A judge under the convening authority is the command's
agent; where the command is a party pressing a case (chance `β`), the judge decides for it, and the rate of wrong
decisions is `e₀ + β (1 − e₀)` against `e₀` for an independent judge. -/
theorem command_influence_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b)
    (hlt : R.burden < β * (1 - e₀) * R.stake case) : C.Superior l' l :=
  Courts.insulation_superior R hp hc hβ he₀ h hlt

/-- **A military court under the command is not justified** where independent judges are feasible and worth their
cost (every chooser). -/
theorem command_court_not_justified {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b)
    (hlt : R.burden < β * (1 - e₀) * R.stake case) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hf (command_influence_superior R hp hc hβ he₀ h hlt)

/-- **Civil offences at home: the ordinary court errs strictly less** (clean). A court-martial with command influence
`β > 0` errs at `e₀ + β (1 − e₀)`; the ordinary court at `e₀ < 1`. With a stake `L > 0` and an ordinary court costing
no more to run (`K_c ≤ K_m`; at home it exists anyway), its expected cost is strictly lower. -/
theorem civil_court_at_home {e₀ β L Kc Km : ℝ} (hβ : 0 < β) (he₀ : e₀ < 1) (hL : 0 < L) (hK : Kc ≤ Km) :
    e₀ * L + Kc < (e₀ + β * (1 - e₀)) * L + Km := by
  have : 0 < β * (1 - e₀) * L := mul_pos (mul_pos hβ (by linarith)) hL
  nlinarith

/-- **A service offence that protects no one is not justified** (every chooser; Pareto, Criminal R1). If dropping the
offence leaves no being worse off in any state and the would-be sanctioned better off in some, the law with it is not
justified: discipline is punishable only as harm to others. -/
theorem harmless_offence_not_justified {l l' : C.Law} (hf : l' ∈ C.feasible) (h : C.ParetoBetter l' l) :
    ¬ C.Justified l :=
  fun hj => hj.2 l' hf (Contract.superior_of_paretoBetter h)

/-- **Desertion priced at its harm** (clean, I). A sanction `S = h / ρ` (the harm `h` the desertion does to others,
scaled by the chance `ρ > 0` of being caught) deters a deserter whose gain is `g` exactly when `g < h`: the desertions
that cost others more than they are worth to the deserter. -/
theorem internalized_deters_iff {g h ρ : ℝ} (hρ : 0 < ρ) : g < ρ * (h / ρ) ↔ g < h := by
  rw [mul_div_cancel₀ h hρ.ne']

end Military

/-! ## 4. (006.74) Investment screening; emergency economic powers -/

section Screening

/-- **Screening by capability is optimal** (clean). Of a finite set `I` of proposed acquisitions, each with gain `g i`
and security harm `h i` (the harm a bad controller of the asset could do), the deals allowed `A` are worth
`∑_{i ∈ A} (g i − h i)`; allowing exactly those with `h i < g i` is worth at least as much as any other screen. -/
theorem capability_screen_optimal {ι : Type*} (I A : Finset ι) (hA : A ⊆ I) (g h : ι → ℝ) :
    ∑ i ∈ A, (g i - h i) ≤ ∑ i ∈ I.filter (fun i => h i < g i), (g i - h i) := by
  have hs := select_optimal I A hA (fun i => g i - h i)
  have e : I.filter (fun i => 0 < g i - h i) = I.filter (fun i => h i < g i) :=
    Finset.filter_congr fun i _ => sub_pos
  rwa [e] at hs

/-- **A nationality screen that lets one harmful deal pass loses strictly** (clean): for instance a domestic buyer of
a bottleneck whose control by a bad holder harms more than the deal gains. -/
theorem screen_lt_of_harmful {ι : Type*} (I A : Finset ι) (hA : A ⊆ I) (g h : ι → ℝ) {i₀ : ι} (hi₀ : i₀ ∈ A)
    (hh : g i₀ < h i₀) : ∑ i ∈ A, (g i - h i) < ∑ i ∈ I.filter (fun i => 0 < g i - h i), (g i - h i) :=
  select_lt_of_neg I A hA _ hi₀ (by linarith)

/-- **A nationality screen that blocks one harmless deal loses strictly** (clean): for instance a foreign buyer of an
asset that controls no bottleneck. -/
theorem screen_lt_of_blocked {ι : Type*} (I A : Finset ι) (hA : A ⊆ I) (g h : ι → ℝ) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (hout : i₀ ∉ A) (hh : h i₀ < g i₀) :
    ∑ i ∈ A, (g i - h i) < ∑ i ∈ I.filter (fun i => 0 < g i - h i), (g i - h i) :=
  select_lt_of_missing I A hA _ hi₀ hout (by linarith)

/-- **A screen that withholds the right to acquire from a being as capable as one it lets acquire is not justified**
(every chooser; Lex.EqualRights' premise and `EqualRights.equalRights`). Nationality is no capacity: if two beings are
capable of the right `r` (to acquire a class of assets) and the law gives it to one and not the other, the law is not
justified. -/
theorem nationality_screen_not_justified (hp : EqualRights.Premise C) {l : C.Law} {r : W.Right} {b b' : W.Being}
    (hb : W.capable b r) (hb' : W.capable b' r) (hy : C.holds l b r) (hn : ¬ C.holds l b' r) : ¬ C.Justified l :=
  fun hj => hn ((EqualRights.equalRights hj hp r b b' hb hb').1 hy)

/-- The value of an emergency power exercised by the executive alone: a good executive (chance `1 − p`) brings `G`, a
bad one a pretext harm `H`. -/
def solo (p G H : ℝ) : ℝ := (1 - p) * G - p * H

/-- The value with renewal, after a fraction `θ` of the course, only by an independently chosen legislature (bad with
chance `p`): a good legislature renews a genuine emergency and ends a pretext; a bad one does the opposite. -/
def renewed (p θ G H : ℝ) : ℝ := (1 - p) * ((1 - p) * G + p * θ * G) - p * ((1 - p) * θ * H + p * H)

/-- **Renewal by another office adds `p (1 − p)(1 − θ)(H − G)`** (clean). -/
theorem renewed_sub_solo (p θ G H : ℝ) : renewed p θ G H - solo p G H = p * (1 - p) * (1 - θ) * (H - G) := by
  unfold renewed solo; ring

/-- **Renewal by another office pays exactly where a pretext harms more than a genuine emergency gains** (clean;
Const. Art 102(4) for emergency economic powers): with `0 < p < 1` and `θ < 1`. -/
theorem renewal_pays_iff {p θ G H : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hθ : θ < 1) :
    solo p G H < renewed p θ G H ↔ G < H := by
  have hk : 0 < p * (1 - p) * (1 - θ) := mul_pos (mul_pos hp0 (by linarith)) (by linarith)
  have e := renewed_sub_solo p θ G H
  constructor
  · intro h
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hk.le (sub_nonneg.2 hn)]
  · intro h
    nlinarith [mul_pos hk (sub_pos.2 h)]

/-- **A freeze costs the wrongly listed less than a confiscation** (clean). Wrongly listed with chance `q > 0`, a
being with assets `A > 0` loses, under a freeze lifted on review after time `t`, the use `ρ t A` (`0 ≤ ρ t < 1`);
under a confiscation, `A`. -/
theorem freeze_lt_confiscation {q ρ t A : ℝ} (hq : 0 < q) (hA : 0 < A) (h : ρ * t < 1) :
    q * (ρ * t * A) < q * A := by
  have : ρ * t * A < A := by nlinarith
  exact mul_lt_mul_of_pos_left this hq

end Screening

/-! ## 5. Models -/

namespace Models

/-- **The independent declassifier: consistent** (Checks' `TwoOffices` model with `H = 4`, `c = 1/2`, the cost borne
by the taxpayer). Office 0 classifies, office 1, with an independent holder, reviews; the review is progressive and
worth its cost, so the law with it is superior. -/
theorem declassifier_model :
    (Checks.TwoOffices.cm 4 (1 / 2) (by norm_num) (by norm_num) false).Superior (true, false) (false, false) :=
  declassifier_superior (Checks.TwoOffices.rem0 4 (1 / 2) (by norm_num) (by norm_num) false false)
    (Checks.TwoOffices.prog_rem0 (by norm_num) false) ((Checks.TwoOffices.worth_rem0_iff false).2 (by norm_num))

open ThreeActors.Courts3 (CD RD RD_progressive RD_rates RD_burden RD_stake court_badMinority σD σD_nonneg)

/-- **The court theorems are jointly consistent under G3.** In `ThreeActors.Courts3`'s court model (three individuals,
one bad actor per state, each bad with chance `1/3`; the publicly funded reform `1` halves the litigant's rate of wrong
decisions from 1/2 to 1/4 at cost 1/8), the reform receives the verdict of `advocate_superior` (`p = 1`, `r₀ = 1/2`,
`rₐ = 3/4`), of `command_influence_superior` (`e₀ = 1/4`, `β = 1/3`), and the law without it that of
`exparte_not_justified`. -/
theorem court_model :
    BadMinority (CD (1 / 8) (by norm_num) Set.univ) ∧ (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧
      (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧ ¬ (CD (1 / 8) (by norm_num) Set.univ).Justified 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hc : ∀ b ∈ (RD (1 / 8) (by norm_num) Set.univ).parties, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) b :=
    fun _ _ => zero_le_one
  have hr := RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have hb : (RD (1 / 8) (by norm_num) Set.univ).burden = 1 / 8 := RD_burden _ _
  have hs : (RD (1 / 8) (by norm_num) Set.univ).stake (fun _ => 1) = 1 := RD_stake _ _
  refine ⟨court_badMinority 3 Courts.luck4 Courts.luck4_pos (Fin 3) Set.univ (σD (1 / 8)) (σD_nonneg (by norm_num)),
    ?_, ?_, ?_⟩
  · refine advocate_superior (p := 1) (r₀ := 1 / 2) (rₐ := 3 / 4) _ hp hc (by norm_num) (by norm_num)
      (fun b hb' => ?_) (by rw [hb, hs]; norm_num)
    rw [(hr b hb').1, (hr b hb').2]; norm_num
  · refine command_influence_superior (e₀ := 1 / 4) (β := 1 / 3) _ hp hc (by norm_num) (by norm_num)
      (fun b hb' => ?_) (by rw [hb, hs]; norm_num)
    rw [(hr b hb').1, (hr b hb').2]; norm_num
  · refine exparte_not_justified (p := 1) (r₀ := 1 / 2) (rₐ := 3 / 4) _ hp hc (by norm_num) (by norm_num)
      (fun b hb' => ?_) (by rw [hb, hs]; norm_num) (Set.mem_univ _)
    rw [(hr b hb').1, (hr b hb').2]; norm_num

/-- **The capability screen: consistent** (EqualRights' `NonRivalW` world, where Lex.EqualRights' premise holds and
every being is capable of both rights): the law giving the right to acquire to being 0 and not to being 1 is not
justified. -/
theorem screen_model :
    EqualRights.Premise EqualRights.Worlds.NonRivalW.C ∧
      ¬ EqualRights.Worlds.NonRivalW.C.Justified ({0} : Finset EqualRights.Worlds.B) :=
  ⟨EqualRights.Worlds.NonRivalW.premise,
    nationality_screen_not_justified (r := 0) (b := 0) (b' := 1) EqualRights.Worlds.NonRivalW.premise trivial
      trivial (by simp) (by simp)⟩

/-- **The clean hypotheses are consistent** (worked numbers). A secret worth `1·(1/2)ᵗ` against an oversight cost
`1/4` expires (by age 2); the advocate (`rₐ = 3/4`, leak `1/10`, harm 1) beats the ex parte judge (`r₀ = 1/2`) at
stake 1 with `p = 1`; renewal pays with `p = 1/3`, `θ = 1/2`, `G = 1 < H = 2`; a freeze for `ρ t = 1/2` costs half a
confiscation; command influence `β = 1/3` at `e₀ = 1/4` makes the ordinary court strictly better. -/
theorem clean_consistent :
    (1 : ℝ) * (1 / 2) ^ 2 < 1 / 4 + 1 / 8 ∧
      procCost 1 (3 / 4) 1 (1 / 10) 1 < procCost 1 (1 / 2) 1 0 1 ∧
      solo (1 / 3) 1 2 < renewed (1 / 3) (1 / 2) 1 2 ∧
      (1 : ℝ) * ((1 / 2) * 1 * 1) < 1 * 1 ∧
      (1 / 4 : ℝ) * 1 + 0 < (1 / 4 + 1 / 3 * (1 - 1 / 4)) * 1 + 0 := by
  refine ⟨by norm_num, by unfold procCost; norm_num, (renewal_pays_iff (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num), by norm_num, civil_court_at_home (by norm_num) (by norm_num) (by norm_num) le_rfl⟩

/-- **Each clean premise is needed** (worked numbers).
(i) An advocate that tests no better than the judge (`rₐ = r₀`) and leaks at all is worse than the ex parte judge.
(ii) Renewal by another office when `G ≥ H` (`G = H = 1`) adds nothing.
(iii) Without decay (`δ = 1`) a secret of value `1` against a cost `1/2` never expires.
(iv) A classifier with no private gain (`g = 0`) classifies exactly what the veil's rule does. -/
theorem needed :
    procCost 1 (1 / 2) 1 0 1 < procCost 1 (1 / 2) 1 (1 / 10) 1 ∧
      renewed (1 / 3) (1 / 2) 1 1 = solo (1 / 3) 1 1 ∧
      (∀ t : ℕ, ¬ (1 : ℝ) * 1 ^ t < 1 / 2) ∧
      (∀ {ι : Type} (I : Finset ι) (v d : ι → ℝ),
        I.filter (fun i => d i < v i + 0) = I.filter (fun i => d i < v i)) := by
  refine ⟨by unfold procCost; norm_num, by unfold renewed solo; norm_num, fun t => by simp; norm_num,
    fun I v d => by simp⟩

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias select_optimal := Lex.select_optimal
@[deprecated (since := "2026-12-11")] alias select_lt_of_neg := Lex.select_lt_of_neg
@[deprecated (since := "2026-12-11")] alias select_lt_of_missing := Lex.select_lt_of_missing

end Lex.NationalSecurity
