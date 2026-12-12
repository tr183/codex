/-
Lex.Profession: the duties of counsel and the regulation of legal services, AI included.
The model builders `Insurance.Models.*`, `ContractsII.Models.*` are now the core's `Worlds.Kinds.*`, and
`ContractsII.JointCost` is the core's `Contract.JointCost`.

Articles 003.64 (duties of counsel: loyalty and conflicts, confidentiality beyond the testimonial privilege, candour
to the court, fees) and 003.65 (regulation of legal services: entry, unauthorized practice, AI legal services, who
answers for their errors, ownership of law firms, discipline and malpractice).

Imports `Lex.Obligations` (`fiduciary_deterred_iff`, `BothSides`, `MistakenPayment`,
`cheaper_bearer_not_justified`; it brings `Lex.ContractsII`, `Lex.Corporations`, `Lex.Family`, `Lex.Lineages`) and
`Lex.Administration` (`Informed`, `board_restricts`, `licensing_better_iff_harm`,
`uninformed_licensing_iff`; it brings `Lex.Litigation`, whose `contingency_insures` and `ban_not_justified` are cited).
`Lex.Evidence` (`Verdicts.privilege_superior`), `Lex.Torts` (`judgmentProof_more_risk`, `mandatoryInsurance_iff`) and
`Lex.Adjudication` (`ai_bar_not_justified`, `undisclosed_any_weight`) are cited, not restated.

**What is derived** (every chooser unless marked).

1. Loyalty and conflicts (003.64 (a)).
   - `loyalty_deterred_iff` (clean): counsel is an agent with a fiduciary duty; it is deterred from serving its own
     interest at the client's cost exactly when `g ≤ q (1 + f)` (`Obligations.fiduciary_deterred_iff`).
   - `one_counsel_superior`, `one_counsel_not_justified`: one counsel acting for opposed clients is one agent on both
     sides; the rule "only with disclosure and both clients' informed consent, otherwise voidable" is superior (every
     chooser weakly, the cautious chooser strictly), with no premise on common control: one being is always "bad
     together" with itself.
   - `firm_conflict_superior`: lawyers under common control (one firm's controller, or copies of one lineage) count as
     one counsel: imputation of conflicts within the firm. `screen_protects_nothing`: where the two lawyers are never
     bad together (independent: no shared controller, fee or lineage), the rule bites nowhere, so a screen that makes
     them independent suffices.
2. Confidentiality (003.64 (b); Kaplow and Shavell 1989).
   - `nothing_lost_from_unwilling`, `evidence_lost_only_from_willing` (clean): confidentiality loses as evidence only
     what a client would have told counsel without it; from a client who would not, it loses nothing and gains the
     advice. With `Evidence.Verdicts.privilege_superior`, confidentiality about past conduct is derived.
   - Premise `FutureHarm`; `FutureHarm.superior`, `FutureHarm.not_justified`: where a client plans harm to another
     and counsel's disclosure prevents it, the law with an exception for preventing future harm to others is better
     for the victim and worse for no being: the client's loss is its malice, which the veil does not count. Absolute
     confidentiality is rejected (an intuitive absolute is not adopted). Needed: `Models.chill_needed` (if
     the exception chills honest clients' disclosure by more than it prevents, absolute confidentiality is justified).
   - `selfish_counsel_silent` (I1), `duty_discloses_iff`, `least_sanction_iff` (clean): a mere permission to disclose
     moves no self-interested counsel whose disclosure costs it the client; a duty, with an expected sanction at least
     the loss `k`, does.
3. Candour to the court (003.64 (c)). `candour_superior`, `candour_not_justified`: what a client gains through false
   evidence is a gain through a court's error, a windfall the veil does not count (the core's `Windfalls`, directly); the
   duty of candour, which undoes it, is better for the opponent and worse for no being. It prevails over
   confidentiality within the proceeding. Consistent: `Obligations.Models.restitution_model` (the same structure);
   needed: `Obligations.Models.windfall_needed` (if the gain counted, the veil would protect a poorer liar).
4. Fees (003.64 (d)). `contingency_strict`: at the fair share some chooser (the cautious `min (·, 0)`) strictly
   prefers the contingency fee to an hourly fee, with no hypothesis on the claimant's means; with
   `Litigation.contingency_insures` (every chooser weakly) and `Litigation.ban_not_justified`, contingency fees are
   permitted for every claimant, not only for those who could not otherwise sue.
5. Regulation of legal services (003.65).
   - `reserve_not_justified` (`Administration.Informed`): a reserve of activities for licensed lawyers is not
     justified where buyers can use certified information and the uncertified service harms no third party;
     `Models.ai_provider_model` puts an AI provider in the excluded seat (the lawyers' monopoly is not
     adopted). Needed: `Administration.Models.harm_needed` (harm to third parties beyond the buyer's gain justifies
     licensing); `Administration.uninformed_licensing_iff` (buyers who cannot use the information).
   - `reserve_price` (clean): a reserve whose entry is set by incumbents sets the price `(a + c)/2 > c`
     (`Administration.board_restricts`): discipline and admission belong to an office the profession does not control.
   - `verify_pays_iff` (clean): counsel using an AI tool must check its output exactly where checking costs less than
     the expected loss from the errors it would catch.
   - `Models.ai_error_model` (given transfers): the error risk of an AI legal service is on its provider or controller,
     the cheaper avoider, not on the client (`Obligations.cheaper_bearer_not_justified`).
   - Premise `OwnerLiability`; `OwnerLiability.ban_not_justified`: a ban on outside ownership of law firms is not
     justified where owners who direct counsel against a client answer as fiduciaries and that liability deters
     (`loyalty_deterred_iff`). Needed: `Models.pressure_needed` (an outside owner whose pressure is not deterred makes
     the ban justified). Fremdbesitzverbot and ABA 5.4 are not adopted.

**Premises introduced**, each shown consistent in a model in which every axiom of `Lex.Axioms` and G3 hold:
`FutureHarm` (`Models.futureHarm_model`; needed: `Models.chill_needed`), `OwnerLiability`
(`Models.ownership_model`; needed: `Models.pressure_needed`). `BothSides` for one counsel: `Models.one_counsel_model`.

**Not derivable, and the suggested rank** (no rule is added above the veil):
- Whether one counsel may act for opposed parties in the same proceeding with consent: the veil is silent for a good
  counsel; DEFAULT: never in the same proceeding (one being cannot press two opposed claims), consent elsewhere.
- The class of harms that triggers the duty to disclose: derived for harm to others the disclosure prevents; the
  threshold of seriousness and of certainty is a weighing (`Models.chill_needed`): DEFAULT serious harm to the person
  or property of others, reasonably certain.
- The level of the disciplinary sanctions and of the compulsory insurance: the legislature's (step 5).

**Choices made**: PR1 loyalty enforced by disgorgement plus a fine;
PR2 conflicts: one counsel or one firm on both sides only with disclosure and informed consent, never in the same
proceeding, imputed within common control, screens where they create independence; PR3 confidentiality of everything
learned in the representation, privileged in court, except to prevent future harm to others, where disclosure is a
duty, not a permission; PR4 candour to the court prevails over confidentiality within the proceeding; PR5 contingency
fees and funding free for all claimants, with the claimant in control; PR6 no reserved activities: certification,
liability and compulsory insurance; the court may exclude a representative who abuses its process; PR7 the AI
provider or controller answers for its service's errors, a lawyer using AI answers for checking it as for any
assistant; PR8 any owner class, owners who direct counsel liable as fiduciaries; PR9 admission and discipline by an
office independent of the profession.
-/
import Lex.Obligations
import Lex.Administration

open Finset Filter

namespace Lex.Profession

open Contract (not_justified_of_superior superior_of_paretoBetter superior_irrefl)

/-! ## 1. Loyalty and conflicts (003.64 (a)) -/

section Loyalty

/-- **Counsel's duty of loyalty deters self-dealing exactly when the expected sanction covers the gain** (clean). Counsel
is an agent: from a transaction with the client on unfair terms, or any use of the representation for itself, it gains
`g` per unit taken from the client; with the chance `q` that it is found and proven it returns the gain and pays the
fine `f` per unit. Taking nothing is its best choice iff `g ≤ q (1 + f)` (`Obligations.fiduciary_deterred_iff`); so
disgorgement alone (`f = 0`) does not deter where detection is unsure. -/
theorem loyalty_deterred_iff {g q f D : ℝ} (hD : 0 < D) :
    (∀ d, 0 ≤ d → d ≤ D → Corporations.divert g q f d ≤ Corporations.divert g q f 0) ↔ g ≤ q * (1 + f) :=
  Obligations.fiduciary_deterred_iff hD

variable {W : World} {C : Contract W}

/-- **One counsel for opposed clients: disclosure and consent (every chooser weakly, the cautious chooser strictly).**
Premise `Obligations.BothSides` with one counsel `a` in both seats: under `lI` counsel may act for the opposed clients
`x` and `y` without more; under `lC` only with disclosure and both clients' informed consent, otherwise the result is
voidable. A bad counsel can then shift `t` between them. No premise on common control is needed: a being is always
bad together with itself, and G2 gives a state in which counsel is bad. -/
theorem one_counsel_superior {a x y : W.Being} {lI lC : C.Law} {t : C.State → ℝ}
    (h : Obligations.BothSides C a a x y lI lC t) (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (ha : W.actor a) : C.Superior lC lI :=
  h.superior_of_together hxy hch ha fun _ hs => hs

/-- **The contract under the veil rejects letting one counsel act for opposed clients without disclosure and
consent**, where the rule is feasible. -/
theorem one_counsel_not_justified {a x y : W.Being} {lI lC : C.Law} {t : C.State → ℝ}
    (h : Obligations.BothSides C a a x y lI lC t) (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (ha : W.actor a) (hf : lC ∈ C.feasible) : ¬ C.Justified lI :=
  not_justified_of_superior hf (one_counsel_superior h hxy hch ha)

/-- **Imputation within a firm: lawyers under common control count as one counsel** (every chooser weakly, the
cautious chooser strictly). Two lawyers `a₁`, `a₂` of one firm (one controller, in the core's sense `Control.Same`),
or two copies of one lineage, are bad together (`Corporations.LineageControl.same_bad`), so the rule of disclosure and
consent is superior for them as for one counsel (`Obligations.BothSides.control_superior`). -/
theorem firm_conflict_superior {a₁ a₂ x y : W.Being} {lI lC : C.Law} {t : C.State → ℝ}
    (h : Obligations.BothSides C a₁ a₂ x y lI lC t) (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hL : Corporations.LineageControl C) (K : Control C)
    (hown : ∀ s b, C.bad s b ↔ C.bad s (K.owner (.inl b))) (hS : K.Same a₁ a₂) (ha : W.actor a₁) :
    C.Superior lC lI :=
  h.control_superior hxy hch hL K hown hS ha

/-- **A screen suffices where it makes the lawyers independent** (clean reading of `BothSides.no_transfer`). Where the
two lawyers are never bad together (no common controller, no shared fee, no common lineage), the premise forces no
transfer: both clients fare alike under either law. The imputation bites through common control and only through it. -/
theorem screen_protects_nothing {a₁ a₂ x y : W.Being} {lI lC : C.Law} {t : C.State → ℝ}
    (h : Obligations.BothSides C a₁ a₂ x y lI lC t) (hno : ∀ s, ¬ (C.bad s a₁ ∧ C.bad s a₂)) (s : C.State) :
    C.welfare lC s x = C.welfare lI s x ∧ C.welfare lC s y = C.welfare lI s y :=
  h.no_transfer hno s

end Loyalty

/-! ## 2. Confidentiality (003.64 (b)) -/

section ConfidentialityClean

/-- Whether a client tells counsel what it knows: always under confidentiality (`conf = true`); without it only if the
advice `a` is worth at least the expected cost `k` to it of the disclosure being used against it. -/
def Tells (conf : Bool) (a k : ℝ) : Prop := conf = true ∨ k ≤ a

/-- The evidence the court can obtain from counsel: what the client told, `e`, if it told and nothing protects it. -/
noncomputable def evidence (conf : Bool) (a k e : ℝ) : ℝ := if conf = false ∧ k ≤ a then e else 0

/-- The value of the advice the client gets: `a` if it told counsel, otherwise nothing. -/
noncomputable def advice (conf : Bool) (a k : ℝ) : ℝ := if conf = true ∨ k ≤ a then a else 0

/-- **Confidentiality loses nothing from a client who would not tell without it** (clean; Kaplow and Shavell 1989).
If the expected cost of disclosure exceeds the advice (`a < k`), the court obtains nothing from counsel under either
rule, and the client gets the advice (`a ≥ 0`) only under confidentiality. -/
theorem nothing_lost_from_unwilling {a k e : ℝ} (hk : a < k) (ha : 0 ≤ a) :
    evidence false a k e = evidence true a k e ∧ advice false a k ≤ advice true a k := by
  have hn : ¬ k ≤ a := not_le.2 hk
  refine ⟨?_, ?_⟩
  · simp [evidence, hn]
  · simp [advice, hn, ha]

/-- **Confidentiality loses evidence only from a client who would have told anyway** (clean): wherever the two rules
give the court different evidence, the client's advice was worth the cost of disclosure (`k ≤ a`). That case is a
weighing, settled by `Evidence.Verdicts.privilege_superior` (the advice prevents more unpunished harm than the lost
evidence adds). -/
theorem evidence_lost_only_from_willing {a k e : ℝ} (h : evidence false a k e ≠ evidence true a k e) : k ≤ a := by
  by_contra hn
  exact h (by simp [evidence, hn])

end ConfidentialityClean

section FutureHarmVeil

variable {W : World} {C : Contract W}

/-- **Premise: confidentiality and planned harm to others.** Under `lA` confidentiality is absolute; under `lE` counsel
discloses what is needed to prevent a harm the client plans to others. The client's counted welfare is the same under
either law (`client`): what it loses by the disclosure is the gain from harming another, its malice, which the veil
does not count, and the exception leaves honest clients' disclosure unchanged (it covers only planned harm to others).
The victim is no worse off and no other being is (`victim`, `rest`), and in some state in which the client is bad the
disclosure prevents the harm (`prevents`). A Pareto premise with its parts named for this use: it gives the core's
`Contract.ParetoBetter lE lA` (`FutureHarm.paretoBetter`); the core's `Contract.Saving` is the one-being form with a
quantified gain. -/
structure FutureHarm (C : Contract W) (c v : W.Being) (lA lE : C.Law) : Prop where
  client : ∀ s, C.welfare lE s c = C.welfare lA s c
  victim : ∀ s, C.welfare lA s v ≤ C.welfare lE s v
  rest : ∀ s b, b ≠ c → b ≠ v → C.welfare lA s b ≤ C.welfare lE s b
  prevents : ∃ s, C.bad s c ∧ C.welfare lA s v < C.welfare lE s v

variable {c v : W.Being} {lA lE : C.Law}

/-- **The exception for future harm to others is better for some being and worse for none.** -/
theorem FutureHarm.paretoBetter (h : FutureHarm C c v lA lE) : C.ParetoBetter lE lA := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hbc : b = c
    · rw [hbc, h.client]
    · by_cases hbv : b = v
      · rw [hbv]; exact h.victim s
      · exact h.rest s b hbc hbv
  · obtain ⟨s, -, hs⟩ := h.prevents
    exact ⟨s, v, hs⟩

/-- **Confidentiality with an exception for preventing future harm to others is superior to absolute confidentiality
(every chooser, strictly for the utilitarian; no hypothesis on chances).** -/
theorem FutureHarm.superior (h : FutureHarm C c v lA lE) : C.Superior lE lA :=
  superior_of_paretoBetter h.paretoBetter

/-- **The contract under the veil rejects absolute confidentiality** where the exception is feasible and the premise
holds. -/
theorem FutureHarm.not_justified (h : FutureHarm C c v lA lE) (hf : lE ∈ C.feasible) : ¬ C.Justified lA :=
  not_justified_of_superior hf h.superior

/-- **A permission to disclose moves no self-interested counsel** (I1). Where disclosing pays counsel less than silence
(it loses the client, its fee, its reputation with clients), a self-interested counsel stays silent: a permission
without a duty prevents nothing in the states in which counsel is selfish (I2: in some state every actor is). -/
theorem selfish_counsel_silent {l : C.Law} {s : C.State} {k : W.Being} (hk : W.actor k) (hs : C.selfish s k)
    {disclose silent : C.Action} (hlt : C.payoffIf l s k disclose < C.payoffIf l s k silent) :
    C.act l s k ≠ disclose :=
  Contract.act_ne_of_lt hk hs hlt

end FutureHarmVeil

/-- **A duty to disclose moves counsel exactly when the expected sanction covers its loss** (clean). Disclosing costs
counsel `k`; silence costs it the sanction `S` with chance `q`. It discloses iff `k ≤ q S`. -/
theorem duty_discloses_iff {k q S : ℝ} : -(q * S) ≤ -k ↔ k ≤ q * S := by
  constructor <;> intro h <;> linarith

/-- **The least sanction that makes the duty bite is `k / q`** (clean; for a detection chance `q > 0`). -/
theorem least_sanction_iff {k q S : ℝ} (hq : 0 < q) : k ≤ q * S ↔ k / q ≤ S := by
  rw [div_le_iff₀ hq, mul_comm]

/-! ## 3. Candour to the court (003.64 (c)) -/

section Candour

variable {W : World} {C : Contract W}

/-- **The duty of candour is superior (every chooser, strictly; no hypothesis on chances).** Read
`Obligations.MistakenPayment` for false evidence: under `lN` counsel may present evidence it knows to be false, and the
client `cl` gains `t s ≥ 0` from the opponent `opp` through the court's resulting error; under `lK` counsel may not,
and takes remedial measures (correcting the record, disclosing to the court where needed) if false evidence has been
offered. The client's gain came through a court's error, a windfall the veil does not count (the core's
`Windfalls`, applied directly). The duty is better for the opponent and worse for no being. Because
the client's loss from the remedial disclosure is the same windfall, candour prevails over confidentiality within the
proceeding. -/
theorem candour_superior {F : Windfalls C} {opp cl : W.Being} {lN lK : C.Law} {t : C.State → ℝ}
    (h : Obligations.MistakenPayment C F opp cl lN lK t) : C.Superior lK lN :=
  h.superior

/-- **The contract under the veil rejects a law that lets counsel present evidence it knows to be false**, where the
duty of candour is feasible. -/
theorem candour_not_justified {F : Windfalls C} {opp cl : W.Being} {lN lK : C.Law} {t : C.State → ℝ}
    (h : Obligations.MistakenPayment C F opp cl lN lK t) (hf : lK ∈ C.feasible) : ¬ C.Justified lN :=
  h.not_justified hf

end Candour

/-! ## 4. Fees (003.64 (d)) -/

section Fees

/-- **Some chooser strictly prefers a contingency fee, whatever the claimant's means** (the cautious chooser
`min (·, 0)`). A claim worth `x` wins with chance `q ∈ (0, 1)`; counsel's cost is `c > 0`, at most the claim's expected
value; at the fair share `f` (`f q x = c`) the contingency fee gives the claimant `(1 − f) x` or `0`, the hourly fee
`x − c` or `−c`. With `Litigation.contingency_insures` (every chooser weakly), the contingency fee insures every
claimant, including one that could pay counsel in advance: the derived permission is not confined to claimants who
could not otherwise sue. -/
theorem contingency_strict {q x c f : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) (hqx : c ≤ q * x)
    (hf : f * (q * x) = c) :
    ∃ φ, Chooser φ ∧ q * φ (x - c) + (1 - q) * φ (-c) < q * φ ((1 - f) * x) + (1 - q) * φ 0 := by
  have hx : 0 < x := by
    by_contra hn
    push Not at hn
    nlinarith
  have h1 : 0 ≤ x - c := by nlinarith
  have hfx : (1 - f) * x * q = q * x - c := by linear_combination (-1 : ℝ) * hf
  have h2 : 0 ≤ (1 - f) * x := by
    by_contra hn
    push Not at hn
    nlinarith
  refine ⟨fun z => min z 0, chooser_min 0, ?_⟩
  simp only [min_eq_right h1, min_eq_right h2, min_eq_left (by linarith : -c ≤ 0), min_self]
  nlinarith

end Fees

/-! ## 5. Regulation of legal services, AI included (003.65) -/

section Regulation

/-- **A reserve whose entry incumbents control sets the monopoly price** (clean; Leland 1979, Stigler 1971). With demand
`a − b Q` and cost `c`, a board that admits practitioners to maximize the incumbents' joint profit admits
`(a − c)/(2b)` (`Administration.board_restricts`), and the price is then `(a + c)/2`, above the cost. So admission and
discipline belong to an office the profession does not control. -/
theorem reserve_price {a b c : ℝ} (hb : 0 < b) (hac : c < a) :
    a - b * ((a - c) / (2 * b)) = (a + c) / 2 ∧ c < (a + c) / 2 := by
  refine ⟨?_, by linarith⟩
  have : b * ((a - c) / (2 * b)) = (a - c) / 2 := by
    field_simp
  rw [this]
  ring

/-- **Counsel must check an AI tool's output exactly where checking pays** (clean; the Hand rule, `Lex.Torts`). The tool
errs with chance `e`, an error costs the client `L`, a check costs `k` and catches the fraction `r` of the errors. The
check lowers the expected cost iff `k < e r L`. So the duty to verify scales with the tool's disclosed error rate: no
blanket duty to re-do the work, and no excuse for an unchecked tool whose errors are costly. -/
theorem verify_pays_iff {k e r L : ℝ} : k + e * (1 - r) * L < e * L ↔ k < e * r * L := by
  constructor <;> intro h <;> nlinarith

variable {W : World} {C : Contract W}

/-- **A reserve of legal activities for licensed lawyers is not justified in an informed market** (every chooser).
`Administration.Informed`: certification, with liability, leaves every being at least as well off as the reserve and
some better off (a buyer that prefers the uncertified or AI service, a provider the reserve excludes). Then the
reserve is not justified. Needed: harm to third parties beyond the buyer's gain (`Administration.Models.harm_needed`,
`Administration.licensing_better_iff_harm`) or buyers unable to use the information
(`Administration.uninformed_licensing_iff`). -/
theorem reserve_not_justified {lR lC : C.Law} (h : Administration.Informed C lR lC) (hf : lC ∈ C.feasible) :
    ¬ C.Justified lR :=
  h.licensing_not_justified hf

/-- **Premise: outside owners answer as fiduciaries.** Under `lB` only lawyers may own a law firm; under `lO` any class
may, and an owner that directs counsel against a client answers as a fiduciary, with a sanction that deters it
(`loyalty_deterred_iff`). Then no client is worse off under `lO` (`client`), no other being is (`rest`), and some being
is better off (`gain`: capital, scale, a cheaper owner class, `CorporationsII.ownership_efficient_iff`). Like
`FutureHarm`, a Pareto premise with named parts: it gives the core's `Contract.ParetoBetter lO lB`, through which
`OwnerLiability.superior` goes (see also the core's `Saving`). -/
structure OwnerLiability (C : Contract W) (cl : W.Being) (lB lO : C.Law) : Prop where
  client : ∀ s, C.welfare lB s cl ≤ C.welfare lO s cl
  rest : ∀ s b, b ≠ cl → C.welfare lB s b ≤ C.welfare lO s b
  gain : ∃ s b, C.welfare lB s b < C.welfare lO s b

variable {cl : W.Being} {lB lO : C.Law}

/-- **Open ownership with owners' fiduciary liability is superior to the ban** (every chooser, strictly for the
utilitarian). -/
theorem OwnerLiability.superior (h : OwnerLiability C cl lB lO) : C.Superior lO lB := by
  refine superior_of_paretoBetter ⟨fun s b => ?_, h.gain⟩
  by_cases hb : b = cl
  · rw [hb]; exact h.client s
  · exact h.rest s b hb

/-- **The contract under the veil rejects the ban on outside ownership of law firms** where the premise holds. -/
theorem OwnerLiability.ban_not_justified (h : OwnerLiability C cl lB lO) (hf : lO ∈ C.feasible) :
    ¬ C.Justified lB :=
  not_justified_of_superior hf h.superior

end Regulation

/-! ## 6. Models: every axiom of `Lex.Axioms` holds, and G3

Three beings: an individual (`0`, in a body), an AI (`1`, in a robot) and a merged being (`2`, in cyberspace), all
actors and parties; three equally likely states, the being of the same index bad in each
(`Worlds.Kinds.worldK`, `Worlds.Kinds.mkF`, `mkP` with transfers in the pair `{0, 1}`). -/

namespace Models

open Worlds.Kinds (B worldK mkF mkF_badMinority mkF_value mkP mkP_transfers pW)
open Contract (JointCost)

/-! ### Model OC: one counsel for opposed clients -/

/-- Welfare in model OC. The clients are `0` and `1`; their common counsel is the merged being `2`. Where counsel may act
for both without more (`false`) and is bad (the state `2`), the deal moves `1` from client `1` to client `0`. -/
noncomputable def ocW : Bool → Fin 3 → B → ℝ
  | false, s, b => if b = 0 then (if s = 2 then 3 else 2) else if b = 1 then (if s = 2 then 0 else 1) else 0
  | true, _, b => if b = 0 then 2 else if b = 1 then 1 else 0

/-- The shift in model OC. -/
noncomputable def ocT (s : Fin 3) : ℝ := if s = 2 then 1 else 0

/-- **Model OC.** -/
noncomputable abbrev cOC : Contract worldK := mkF Bool Set.univ ocW fun _ _ _ => True

/-- **Model OC: `BothSides` with one counsel is consistent**; disclosure and consent is superior, acting for both
without it is not justified; G3. -/
theorem one_counsel_model :
    Obligations.BothSides cOC 2 2 0 1 false true ocT ∧ cOC.Superior true false ∧ ¬ cOC.Justified false ∧
      BadMinority cOC := by
  have hB : Obligations.BothSides cOC 2 2 0 1 false true ocT := by
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_, fun s hp => ?_,
      fun s hs _ => ?_⟩
    · show ocW true s 0 = ocW false s 0 - ocT s
      fin_cases s <;> norm_num [ocW, ocT]
    · show ocW true s 1 = ocW false s 1 + ocT s
      fin_cases s <;> norm_num [ocW, ocT]
    · unfold ocT; split_ifs <;> norm_num
    · show ocW false s 1 ≤ ocW false s 0 - ocT s
      fin_cases s <;> norm_num [ocW, ocT]
    · show ocW false s b ≤ ocW true s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      norm_num [ocW]
    · have h2 : s = 2 := by
        by_contra hne
        simp [ocT, hne] at hp
      exact ⟨h2, h2⟩
    · have h2 : s = 2 := hs
      subst h2
      show 0 < ocT 2 ∧ ocW false 2 1 + ocT 2 ≤ ocW false 2 0 - ocT 2
      norm_num [ocW, ocT]
  have hs : cOC.Superior true false := one_counsel_superior hB (by decide) rfl trivial
  exact ⟨hB, hs, not_justified_of_superior (Set.mem_univ _) hs, mkF_badMinority⟩

/-! ### Model FH: confidentiality and planned harm -/

/-- Welfare in model FH. The client is the AI `1`; the victim the individual `0`. In the state `1` the client is bad and
plans a harm of `2` to the victim; under absolute confidentiality (`false`) it happens, under the exception (`true`)
counsel's disclosure prevents it. The client's gain from the harm is malice and is not counted. -/
noncomputable def fhW : Bool → Fin 3 → B → ℝ
  | false, s, b => if s = 1 ∧ b = 0 then -2 else 0
  | true, _, _ => 0

/-- **Model FH.** -/
noncomputable abbrev cFH : Contract worldK := mkF Bool Set.univ fhW fun _ _ _ => True

/-- **Model FH: `FutureHarm` is consistent**; the exception is justified, absolute confidentiality is not; G3. -/
theorem futureHarm_model :
    FutureHarm cFH 1 0 false true ∧ ¬ cFH.Justified false ∧ cFH.Justified true ∧ BadMinority cFH := by
  have hF : FutureHarm cFH 1 0 false true := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb1 hb0 => ?_, ⟨1, rfl, ?_⟩⟩
    · show fhW true s 1 = fhW false s 1
      simp [fhW]
    · show fhW false s 0 ≤ fhW true s 0
      fin_cases s <;> norm_num [fhW]
    · show fhW false s b ≤ fhW true s b
      simp [fhW, hb0]
    · show fhW false 1 0 < fhW true 1 0
      norm_num [fhW]
  refine ⟨hF, hF.not_justified (Set.mem_univ _), ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  cases l'
  · exact Contract.not_superior_of_le fun s b => hF.paretoBetter.1 s b
  · exact superior_irrefl _

/-- Welfare in model CH: the exception chills. As in model FH, but under the exception (`true`) the client, when it is
good (states `0` and `2`), no longer tells counsel all it knows and loses advice worth `2`. -/
noncomputable def chW : Bool → Fin 3 → B → ℝ
  | false, s, b => if s = 1 ∧ b = 0 then -2 else 0
  | true, s, b => if s ≠ 1 ∧ b = 1 then -2 else 0

/-- **Model CH.** -/
noncomputable abbrev cCH : Contract worldK := mkF Bool Set.univ chW fun _ _ _ => True

/-- **The premise is needed: an exception that chills honest clients more than it protects.** In model CH (G3) the
exception costs good clients advice worth `4` in all and prevents a harm of `2`: the utilitarian strictly prefers
absolute confidentiality, which is justified. The exception must be narrow enough to leave honest clients' disclosure
unchanged (premise `FutureHarm.client`); its reach is a weighing. -/
theorem chill_needed : ¬ FutureHarm cCH 1 0 false true ∧ cCH.Justified false ∧ BadMinority cCH := by
  refine ⟨fun h => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  · have h0 := h.client 0
    revert h0
    show ¬ chW true 0 1 = chW false 0 1
    norm_num [chW]
  · cases l'
    · exact superior_irrefl _
    · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_)
      rw [mkF_value, mkF_value]
      norm_num [Fin.sum_univ_three, chW]

/-! ### Model AP: an AI provider of legal services -/

/-- Welfare in model AP. The client `0` needs a legal service; the provider `1` is an AI; `2` is a third party. Under a
reserve for licensed lawyers (`false`) the client buys the dearer lawyer's service and the AI may not serve:
`(−1, 0, 0)`. Under certification with liability (`true`) the client buys the certified AI service it prefers, the AI
earns `1/2`: `(−1/2, 1/2, 0)`. -/
noncomputable def apW : Bool → Fin 3 → B → ℝ
  | false, _, b => if b = 0 then -1 else 0
  | true, _, b => if b = 0 then -1 / 2 else if b = 1 then 1 / 2 else 0

/-- **Model AP.** -/
noncomputable abbrev cAP : Contract worldK := mkF Bool Set.univ apW fun _ _ _ => True

/-- **Model AP: an informed market with an AI provider** (`Administration.Informed` consistent with the provider an AI;
the reserve is not justified, certification is; G3). -/
theorem ai_provider_model :
    worldK.kind 1 = .ai ∧ Administration.Informed cAP false true ∧ ¬ cAP.Justified false ∧ cAP.Justified true ∧
      BadMinority cAP := by
  have hI : Administration.Informed cAP false true := by
    refine ⟨fun s b => ?_, ⟨0, 0, ?_⟩⟩
    · show apW false s b ≤ apW true s b
      fin_cases b <;> norm_num [apW]
    · show apW false 0 0 < apW true 0 0
      norm_num [apW]
  refine ⟨rfl, hI, reserve_not_justified hI (Set.mem_univ _), ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mkF_badMinority⟩
  cases l'
  · exact Contract.not_superior_of_le fun s b => hI.no_worse s b
  · exact superior_irrefl _

/-! ### Model AE: who answers for an AI service's errors -/

/-- The base of model AE. The client `0` uses the legal service of the AI provider `1`. If the client bears the risk of
the service's errors (`false`), it must check or insure, at a joint cost `3`; if the provider answers for them
(`true`), it controls the error rate at the joint cost `1`. The common amount is `10`. -/
noncomputable def aeBase : Bool → Fin 3 → B → ℝ
  | false, _, b => if b = 0 then 3 else if b = 1 then 4 else 0
  | true, _, b => if b = 0 then 4 else if b = 1 then 5 else 0

/-- **Model AE: the AI provider, the cheaper avoider, answers for its service's errors** (`JointCost` with transfers
consistent; the rule leaving the errors on the client is not justified; G3). -/
theorem ai_error_model :
    worldK.kind 1 = .ai ∧
      JointCost (mkP aeBase) 0 1 (false, 0) (true, 0) (fun _ => 10) (fun _ => 3) (fun _ => 1) ∧
      ¬ (mkP aeBase).Justified (false, 0) ∧ BadMinority (mkP aeBase) := by
  have hJ : JointCost (mkP aeBase) 0 1 (false, 0) (true, 0) (fun _ => 10) (fun _ => 3) (fun _ => 1) := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_⟩
    · show pW aeBase (false, 0) s 0 + pW aeBase (false, 0) s 1 = 10 - 3
      norm_num [pW, aeBase]
    · show pW aeBase (true, 0) s 0 + pW aeBase (true, 0) s 1 = 10 - 1
      norm_num [pW, aeBase]
    · show pW aeBase (false, 0) s b ≤ pW aeBase (true, 0) s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      norm_num [pW, aeBase]
  exact ⟨rfl, hJ, Obligations.cheaper_bearer_not_justified hJ (by decide) (mkP_transfers aeBase)
    (Set.mem_univ _) (by norm_num) 0, Worlds.Kinds.mk_badMinority⟩

/-! ### Models OW and PR: outside ownership of law firms -/

/-- Welfare in model OW. The client is `0`, the outside owner the AI `1`, counsel the merged being `2`. Under the ban
(`false`) nobody gains; with open ownership and owners' fiduciary liability (`true`) the cheaper owner lowers the
client's price by `1` and earns `1/2`; an owner's pressure on counsel is deterred, so the bad owner (state `1`) takes
nothing. -/
noncomputable def owW : Bool → Fin 3 → B → ℝ
  | false, _, _ => 0
  | true, _, b => if b = 0 then 1 else if b = 1 then 1 / 2 else 0

/-- **Model OW.** -/
noncomputable abbrev cOW : Contract worldK := mkF Bool Set.univ owW fun _ _ _ => True

/-- **Model OW: `OwnerLiability` is consistent**; the ban is not justified, open ownership is; G3. -/
theorem ownership_model :
    OwnerLiability cOW 0 false true ∧ ¬ cOW.Justified false ∧ cOW.Justified true ∧ BadMinority cOW := by
  have hO : OwnerLiability cOW 0 false true := by
    refine ⟨fun s => ?_, fun s b _ => ?_, ⟨0, 0, ?_⟩⟩
    · show owW false s 0 ≤ owW true s 0
      norm_num [owW]
    · show owW false s b ≤ owW true s b
      fin_cases b <;> norm_num [owW]
    · show owW false 0 0 < owW true 0 0
      norm_num [owW]
  refine ⟨hO, hO.ban_not_justified (Set.mem_univ _), ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  cases l'
  · refine Contract.not_superior_of_le fun s b => ?_
    show owW false s b ≤ owW true s b
    fin_cases b <;> norm_num [owW]
  · exact superior_irrefl _

/-- Welfare in model PR. As in model OW, but the owner's pressure is not deterred: in the state `1` the bad owner has
counsel act against the client, who ends at `−4` instead of `1` (the owner's gain from it is malice, not
counted). -/
noncomputable def prW : Bool → Fin 3 → B → ℝ
  | false, _, _ => 0
  | true, s, b => if b = 0 then (if s = 1 then -4 else 1) else if b = 1 then 1 / 2 else 0

/-- **Model PR.** -/
noncomputable abbrev cPR : Contract worldK := mkF Bool Set.univ prW fun _ _ _ => True

/-- **The premise is needed: an outside owner whose pressure is not deterred.** In model PR (G3) the client is worse
off under open ownership in the state in which the owner is bad, and the utilitarian strictly prefers the ban, which
is justified. Open ownership rests on the owners' fiduciary liability, enforced so that it deters. -/
theorem pressure_needed : ¬ OwnerLiability cPR 0 false true ∧ cPR.Justified false ∧ BadMinority cPR := by
  refine ⟨fun h => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  · have h1 := h.client 1
    revert h1
    show ¬ prW false 1 0 ≤ prW true 1 0
    norm_num [prW]
  · cases l'
    · exact superior_irrefl _
    · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_)
      rw [mkF_value, mkF_value]
      norm_num [Fin.sum_univ_three, prW]

end Models

end Lex.Profession
