/-
Lex.Associations: private associations and union representation. Moved to other modules:
the review algebra (`noReview`, `withReview`, `review_worth_iff`, `review_value_mono_exit`, `cheap_exit_review_idle`,
`sole_gate_review_iff`) moved to `Courts.*` beside the Mathews test, `Polities.ExitCap` is `Contract.ExitCap`,
`Employment.Surplus` and `not_justified_of_lower_surplus` are `Contract.Surplus` and
`Contract.Transfers.not_justified_of_surplus`, and `CorporationsIII.disinterested_adopts_iff` is
`Corporations.disinterested_adopts_iff`. Articles 004.94 (private associations: common-interest
communities and homeowners' associations, clubs, the internal affairs of unions, sports federations) and 006.75 (union
recognition, exclusive representation, the duty of fair representation, union democracy).

Imports `Lex.Employment`, `Lex.CorporationsIII` (which brings
`Lex.CorporationsII`) and `Lex.Polities` (with its chain `Lex.Organs` and
`Lex.Elections`), and the core module `Lex.Courts` (the
Mathews test and the review algebra). Not imported, cited and restated where needed: `Lex.PropertyII`
(servitudes and the dead hand), `Lex.Antitrust` (essential facilities), `Lex.Regulation` (Mathews), `Lex.Litigation`
(arbitration with repeat players).

Premises: the veil (`Contract.Justified`, the one normative axiom); G (G2, and G3 in every model: three actors, one
bad per state, `Worlds.Kinds.mkF_badMinority`); I1 (incentives); the adopted premises that malice and disapproval are not
counted (`Disapproval`), that redistribution corrects the missing insurance before birth (`Transfers`), and
the priority rules above the veil (no hard paternalism; no enforced irreversible surrender). Every result holds for every
chooser (every increasing concave `φ`) unless it says otherwise. "Given transfers" means under `Contract.Transfers`.

**Derived.**
* (1) **Clubs: entry and exclusion (Buchanan 1965).** Admitting an entrant who values the club at `v`, into a club of
  `n` members each bearing congestion `c` from it, changes the total by `v - c n` (`entrySurplus`); an entry fee shared
  among the members makes the entrant and every member weakly gain exactly when that is non-negative
  (`fee_admits_iff`, `entry_split`). Forced admission of an entrant who costs more than it gains is rejected
  (`forcedAdmission_not_justified`, every chooser given transfers). Exclusion whose only cost to the members avoided is
  their disapproval of the being's kind or self-regarding conduct is rejected (`exclusionByDisapproval_not_justified`,
  every chooser; disapproval is not harm, as adopted). Where the members' interest in choosing their company is
  real (`g`), a duty to admit gains `min V e - g`: the excluded being's loss is capped by its cost `e` of the next-best
  association (`admitDuty_iff`); so a duty to admit is derived for an association that is the sole gate to a good
  (`bottleneck_admit_iff`: `e ≥ V`) and rejected where substitutes are close (`substitute_no_duty`). Behind the veil:
  `noDuty_not_justified`, `duty_not_justified` (every chooser, given transfers). The dividing line is the
  association's power over the excluded being, not "public" against "private".
* (2) **Exit, voice and review (Hirschman 1970).** The right to resign is superior wherever a bad board imposes more
  than the cost of leaving (`resign_superior`, `noResignation_not_justified`, from `Contract.ExitCap`). Review of an
  association's decision (internal appeal, then a court) at cost `h`, catching a share `r` of bad decisions made with
  chance `q`, is worth it iff `h < q r min L e` (`review_worth_iff`), and its value rises with the exit cost
  (`review_value_mono_exit`): deference where exit is cheap (`cheap_exit_review_idle`), full review where the
  association is the only gate (`sole_gate_review_iff`). Behind the veil: `noReview_not_justified`,
  `review_not_justified`. Expulsion: a hearing is owed iff `h < (e₀ - e₁) V` (`expelHearing_iff`, Mathews restated
  from `Courts.mathews_iff`); `summaryExpulsion_not_justified`.
* (3) **Common-interest communities.** An amendment that changes every unit's value in proportion to its allocated
  interest passes under any quota below unanimity iff it raises the total (`uniform_amendment_iff`, from
  `Corporations.disinterested_adopts_iff`, not re-derived). A non-uniform amendment can pass every quota below
  unanimity while lowering the total (`quota_takes`, `nonuniform_majority_waste`): so non-uniform amendments need the
  consent of the units they burden; `nonuniform_not_justified` (given transfers). An amendment restricting
  self-regarding use within a unit, whose only gain to the others is relief of disapproval, is rejected
  (`useRestriction_not_justified`). Votes by allocated interest (`votes_by_stake_best`, from
  `Elections.stake_majority_best`). Covenants that outlive their purpose: `PropertyII.perpetual_not_justified` (cited).
* (4) **Unions.** Recognition by a majority ballot of the bargaining unit (`votes_by_stake_best` with the unit as the
  electorate). Closed shops rejected (`closedShop_not_justified`, from `Employment.membership_not_justified`; a fee for
  the cost of bargaining stays, Article M46(3)). The duty of fair representation: an exclusive representative's terms
  that move value from a minority to the majority at a net loss are rejected (`unfairTerms_not_justified`, given
  transfers); arbitrary or bad-faith handling that helps no one is rejected (`arbitrary_not_justified`, every
  chooser); the cautious chooser rejects any term leaving the minority below the floor the duty keeps
  (`dfr_floor`). Union democracy as review where exit is the job itself (`sole_gate_review_iff`).
* (5) **Sports federations.** A federation that profits from its own competition and decides on rival competitions
  refuses some that raise the sport's value (`fed_refuses_value`), and is aligned iff it has no such stake
  (`fed_aligned_iff`): authorization criteria are set in advance and applied by, or reviewable before, a body without
  the stake (`vetoByStake_not_justified`, given transfers). Doping is a positional race (`doping_race`, from
  `Employment.rat_race`); a ban is Pareto-better (`dopingRace_not_justified`) and is not hard paternalism
  (`dopingBan_stands`). Eligibility and discipline: review as in (2), the federation being the sole gate.

**Models** (section 6; every axiom of `Lex.Axioms` holds, G3 in each): MA (exclusion by disapproval rejected), MA2 (a
real loss: both laws justified; the disapproval premise needed), MX (no right to resign rejected), MX2 (exit dearer
than any loss: the premise of a low exit cost needed), MU (the duty of fair representation with transfers: unfair terms
rejected under every transfer scheme, the duty justified), MU2 (without transfers both laws justified: the transfers
premise needed).

**Not derivable here**: which interests in choosing one's company are real rather than disapproval (choice D1);
the merits of a particular eligibility rule (an empirical question for the review the module derives); the quota of a
union-recognition ballot beyond a majority of those voting (left to `Lex.Elections`). No rule above the veil is
proposed.

**Choices made**: D1 the line between disapproval and a real interest
in company; D2 a duty to admit only for associations that are the sole gate to a good; D3 non-uniform amendments need
the consent of those burdened; D4 exclusive representation kept, with the duty of fair representation and fees for
bargaining from non-members, public sector included; D5 one federation per sport allowed, with criteria in advance and
review by a body without the stake.
-/
import Lex.Employment
import Lex.CorporationsIII
import Lex.Polities
import Lex.Courts

open Finset

namespace Lex.Associations

/-! ## 1. Clubs: entry, fees and exclusion (004.94; Buchanan 1965) -/

section Clubs

/-- **The surplus of admitting an entrant.** The entrant values membership at `v`; each of the `n` members bears the
congestion `c` the entrant adds. Total change: `v - c n`. -/
def entrySurplus (v c n : ℝ) : ℝ := v - c * n

/-- **An entry fee shared among the members splits the entry surplus** (clean). The entrant pays `f`, each of the `n`
members receives `f / n` and bears `c`: the gains add up to `v - c n` whatever the fee. -/
theorem entry_split {v c n f : ℝ} (hn : 0 < n) : (v - f) + n * (f / n - c) = entrySurplus v c n := by
  have h : n * (f / n) = f := by field_simp
  unfold entrySurplus
  rw [mul_sub, h]
  ring

/-- **A fee admits exactly the efficient entrants** (clean). Some fee leaves both the entrant and every member no
worse off iff the entrant's value covers the congestion it adds (`c n ≤ v`). Admission by price is the club's own
efficient rule; no law of admission is needed for it. -/
theorem fee_admits_iff {v c n : ℝ} (hn : 0 < n) : (∃ f, 0 ≤ v - f ∧ 0 ≤ f / n - c) ↔ c * n ≤ v := by
  constructor
  · rintro ⟨f, h1, h2⟩
    have h3 : c ≤ f / n := by linarith
    have h4 : c * n ≤ f := (le_div_iff₀ hn).1 h3
    linarith
  · intro h
    refine ⟨c * n, by linarith, ?_⟩
    rw [mul_div_assoc, div_self hn.ne', mul_one, sub_self]

/-- **Forced admission of a costly entrant wastes** (clean). Where the entrant gains less than the congestion it adds,
admitting it lowers the total. -/
theorem forced_entry_waste {v c n : ℝ} (h : v < c * n) : entrySurplus v c n < 0 := by
  unfold entrySurplus
  linarith

/-- **Refusing an efficient entrant wastes** (clean). Where the entrant gains more than the congestion it adds,
refusing it at every fee loses `v - c n > 0`. -/
theorem refusal_waste {v c n : ℝ} (h : c * n < v) : 0 < entrySurplus v c n := by
  unfold entrySurplus
  linarith

/-- **A duty to admit, against the members' interest in choosing their company** (clean). A being refused by an
association loses its value `V` of membership, but no more than its cost `e` of the next-best association: `min V e`.
The members lose their real interest `g` in choosing their company (not disapproval, which is not counted). A duty to
admit raises the total iff `g < min V e`. -/
theorem admitDuty_iff {g V e : ℝ} : 0 < min V e - g ↔ g < min V e := sub_pos

/-- **The sole gate: the duty to admit turns on the members' interest against the full value** (clean). Where no
substitute exists (`V ≤ e`: the association is the only way to the good, a bottleneck), a duty to admit raises the
total iff the members' real interest is below the being's whole value of membership. -/
theorem bottleneck_admit_iff {g V e : ℝ} (he : V ≤ e) : 0 < min V e - g ↔ g < V := by
  rw [min_eq_left he]
  exact sub_pos

/-- **Close substitutes: no duty to admit** (clean). Where the next-best association costs the refused being no more
than the members' real interest in choosing their company (`e ≤ g`), a duty to admit does not raise the total. -/
theorem substitute_no_duty {g V e : ℝ} (he : e ≤ g) : min V e - g ≤ 0 := by
  have := min_le_right V e
  linarith

end Clubs

section ClubsVeil

variable {W : World} {C : Contract W}

/-- **Exclusion by disapproval is rejected (every chooser; disapproval is not harm, as adopted).** Under `lX` an
association may refuse (or expel) the being `b` because of its kind, substrate, lineage or self-regarding conduct;
under `lF` it may not. Where what the members lose from `b`'s membership is only their disapproval, `b` is no worse
off under `lF` and better off in some state, and `lF` is feasible, `lX` is not justified. This holds for clubs,
common-interest communities, unions and federations alike: their freedom of association does not extend to turning
disapproval into exclusion. -/
theorem exclusionByDisapproval_not_justified (D : Disapproval C) {lX lF : C.Law} {b : W.Being}
    (hF : lF ∈ C.feasible) (honly : D.Only lX lF b) (hb : ∀ s, C.welfare lX s b ≤ C.welfare lF s b)
    (hgain : ∃ s, C.welfare lX s b < C.welfare lF s b) : ¬ C.Justified lX :=
  Employment.disapproval_not_justified D hF honly hb hgain

/-- **Forced admission of a costly entrant is rejected (every chooser, given transfers).** Under `lA` the association
must admit an entrant who values membership at `v` and adds congestion `c` to each of its `n` members; under `lE` it may
refuse. Where `v < c n` the law forcing admission has the lower surplus and is not justified. -/
theorem forcedAdmission_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lA lE : C.Law}
    {v c n x0 : ℝ} (hT : Contract.Transfers C G) (hlE : lE ∈ C.feasible)
    (hA : Contract.Surplus C G k0 lA (x0 + entrySurplus v c n)) (hE : Contract.Surplus C G k0 lE x0)
    (hout : ∀ s b, b ∉ G → C.welfare lA s b ≤ C.welfare lE s b) (hw : v < c * n) : ¬ C.Justified lA :=
  Contract.Transfers.not_justified_of_surplus hT hlE hA hE hout (by linarith [forced_entry_waste hw])

/-- **No duty to admit, at a sole gate, is rejected (every chooser, given transfers).** Under `lN` an association may
refuse at will; under `lD` it must admit at a fee covering the entrant's cost, unless it shows a real interest
outweighing the refused being's loss. Where the refused being's loss `min V e` (its value of membership, capped by the
cost of the next-best association) exceeds the members' real interest `g`, `lN` is not justified. With a bottleneck
(`V ≤ e`) the condition is `g < V` (`bottleneck_admit_iff`). -/
theorem noDuty_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lN lD : C.Law}
    {g V e x0 : ℝ} (hT : Contract.Transfers C G) (hlD : lD ∈ C.feasible)
    (hN : Contract.Surplus C G k0 lN x0) (hD : Contract.Surplus C G k0 lD (x0 + (min V e - g)))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lD s b) (hlt : g < min V e) : ¬ C.Justified lN :=
  Contract.Transfers.not_justified_of_surplus hT hlD hN hD hout (by linarith [admitDuty_iff.2 hlt])

/-- **A duty to admit is rejected where substitutes are close (every chooser, given transfers).** In the setting of
`noDuty_not_justified`, where the members' real interest in choosing their company exceeds the refused being's loss
(`min V e < g`: a close substitute, a small association whose good is the members' relationships), the duty to admit is
not justified. -/
theorem duty_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lN lD : C.Law}
    {g V e x0 : ℝ} (hT : Contract.Transfers C G) (hlN : lN ∈ C.feasible)
    (hN : Contract.Surplus C G k0 lN x0) (hD : Contract.Surplus C G k0 lD (x0 + (min V e - g)))
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lN s b) (hlt : min V e < g) : ¬ C.Justified lD :=
  Contract.Transfers.not_justified_of_surplus hT hlN hD hN hout (by linarith)

end ClubsVeil

/-! ## 2. Exit, voice and review (004.94; Hirschman 1970) -/

section Review

/-! The review algebra of this section (`noReview`, `withReview`, `review_worth_iff`, `review_value_mono_exit`,
`cheap_exit_review_idle`, `sole_gate_review_iff`) moved to the core, beside the Mathews test
(`Courts.*`). -/

/-- **A hearing before expulsion** (clean; `Courts.mathews_iff`, read for expulsion). Expulsion destroys the
member's value `V` of membership. A hearing at cost `h` that lowers the rate of wrong expulsions from `e₀` to `e₁` is
worth it iff `h < (e₀ - e₁) V`. -/
theorem expelHearing_iff (e₀ e₁ V h : ℝ) : e₁ * V + h < e₀ * V ↔ h < (e₀ - e₁) * V := by
  have := Courts.mathews_iff e₀ e₁ V h
  unfold Courts.mathewsLoss at this
  rwa [add_zero] at this

end Review

section ReviewVeil

variable {W : World} {C : Contract W}

/-- **The right to resign is superior wherever a bad board imposes more than the cost of leaving** (every chooser
weakly, the utilitarian strictly; G2; `Contract.ExitCap.hirschman` read for associations). If the board of an
association is held by the actor `g`, and whenever `g` is bad it imposes on every member a loss above the cost of
leaving, the law with the right to resign is superior to the law without it. -/
theorem resign_superior {lN lE : C.Law} {R : Finset W.Being} {e : ℝ} {base loss : C.State → W.Being → ℝ}
    (h : Contract.ExitCap C lN lE R e base loss) {g : W.Being} (hg : W.actor g) (hR : R.Nonempty)
    (hbad : ∀ s, C.bad s g → ∀ r ∈ R, e < loss s r) : C.Superior lE lN :=
  h.hirschman hg hR hbad

/-- **No right to resign is rejected** (every chooser): where the right to resign is feasible and some loss an
association imposes exceeds the cost of leaving, the law barring resignation (or making it conditional on the board's
consent, or on a penalty above the dues owed to the date of leaving) is not justified. -/
theorem noResignation_not_justified {lN lE : C.Law} {R : Finset W.Being} {e : ℝ}
    {base loss : C.State → W.Being → ℝ} (h : Contract.ExitCap C lN lE R e base loss) (hE : lE ∈ C.feasible)
    (hgap : ∃ s, ∃ r ∈ R, e < loss s r) : ¬ C.Justified lN :=
  h.not_justified hE hgap

/-- **Unreviewable association decisions are rejected where review is worth it (every chooser, given transfers).**
Under `lD` courts defer entirely to the association's decisions; under `lR` they are reviewable. Where
`h < q r min L e`, `lD` is not justified. -/
theorem noReview_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lD lR : C.Law}
    {q r L e h x0 : ℝ} (hT : Contract.Transfers C G) (hlR : lR ∈ C.feasible)
    (hD : Contract.Surplus C G k0 lD (x0 - Courts.noReview q L e))
    (hR : Contract.Surplus C G k0 lR (x0 - Courts.withReview q r L e h))
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lR s b) (hlt : h < q * r * min L e) :
    ¬ C.Justified lD :=
  Contract.Transfers.not_justified_of_surplus hT hlR hD hR hout (by linarith [(Courts.review_worth_iff q r L e h).2 hlt])

/-- **Review is rejected where exit is cheap (every chooser, given transfers).** In the setting of
`noReview_not_justified`, where review costs more than it prevents (`q r min L e < h`), the law of review is not
justified: deference to associations one can leave cheaply. -/
theorem review_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lD lR : C.Law}
    {q r L e h x0 : ℝ} (hT : Contract.Transfers C G) (hlD : lD ∈ C.feasible)
    (hD : Contract.Surplus C G k0 lD (x0 - Courts.noReview q L e))
    (hR : Contract.Surplus C G k0 lR (x0 - Courts.withReview q r L e h))
    (hout : ∀ s b, b ∉ G → C.welfare lR s b ≤ C.welfare lD s b) (hlt : q * r * min L e < h) :
    ¬ C.Justified lR := by
  refine Contract.Transfers.not_justified_of_surplus hT hlD hR hD hout ?_
  have hx : Courts.withReview q r L e h = Courts.noReview q L e - q * r * min L e + h := by
    unfold Courts.withReview Courts.noReview
    ring
  linarith

/-- **Expulsion without a hearing is rejected where the hearing is worth it (every chooser, given transfers).** Under
`lS` an association may expel summarily (wrong expulsions at rate `e₀`); under `lH` only after notice of specific
charges and a hearing (rate `e₁`, cost `h`). Where `h < (e₀ - e₁) V`, `lS` is not justified. -/
theorem summaryExpulsion_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lS lH : C.Law} {e₀ e₁ V h x0 : ℝ} (hT : Contract.Transfers C G) (hlH : lH ∈ C.feasible)
    (hS : Contract.Surplus C G k0 lS (x0 - e₀ * V)) (hH : Contract.Surplus C G k0 lH (x0 - (e₁ * V + h)))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lH s b) (hlt : h < (e₀ - e₁) * V) : ¬ C.Justified lS :=
  Contract.Transfers.not_justified_of_surplus hT hlH hS hH hout (by linarith [(expelHearing_iff e₀ e₁ V h).2 hlt])

end ReviewVeil

/-! ## 3. Common-interest communities: amendments, use restrictions, votes (004.94) -/

section Amendments

/-- **Uniform amendments: any quota below unanimity adopts exactly those that raise the total** (clean; from
`Corporations.disinterested_adopts_iff`, not re-derived). Units `J` with positive votes `x` (their allocated
interests) and positive shares `θ` of an amendment's effect `Δ` (an amendment changing every unit's value in proportion
to its interest: a uniform assessment, a rule for the common elements); it passes when the votes of the units it gains
exceed the share `q ∈ [0, 1)` of all votes. It passes iff `Δ > 0`. -/
theorem uniform_amendment_iff {κ : Type*} {J : Finset κ} (hJ : J.Nonempty) {x θ : κ → ℝ}
    (hx : ∀ i ∈ J, 0 < x i) (hθ : ∀ i ∈ J, 0 < θ i) {q Δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    q * ∑ i ∈ J, x i < ∑ i ∈ J.filter (fun i => 0 < θ i * Δ), x i ↔ 0 < Δ :=
  Corporations.disinterested_adopts_iff hJ hx hθ hq0 hq1

/-- **Every quota below unanimity can be met by a taking** (clean). For every quota `q < 1` there is a community of
`n ≥ 2` equal units in which all units but one together exceed the quota: an amendment that gains each of them a
little and costs the last unit much passes. -/
theorem quota_takes {q : ℝ} (hq : q < 1) : ∃ n : ℕ, 2 ≤ n ∧ q * n < n - 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (1 / (1 - q)))
  have h1 : 1 / (1 - q) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have h2 : (2 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  refine ⟨n, by exact_mod_cast h2.le, ?_⟩
  have h3 : 1 < n * (1 - q) := (div_lt_iff₀ (sub_pos.2 hq)).1 h1
  nlinarith

/-- **A non-uniform amendment passed by such a quota lowers the total** (clean). In the community of `quota_takes`,
the `n - 1` units gaining `a > 0` each pass an amendment costing the last unit `b > (n - 1) a`; the total falls. -/
theorem nonuniform_majority_waste {n a b q : ℝ} (hq : q * n < n - 1) (hb : (n - 1) * a < b) :
    q * n < n - 1 ∧ (n - 1) * a - b < 0 :=
  ⟨hq, by linarith⟩

end Amendments

section AmendmentsVeil

variable {W : World} {C : Contract W}

/-- **Non-uniform amendments without the consent of those burdened are rejected (every chooser, given transfers).**
Under `lQ` a quota of units may adopt an amendment burdening some units more than their allocated interest (total
change `x0 + Δ`, with `Δ < 0`); under `lC` such an amendment needs the consent of the units it burdens (which they give
only when compensated, so it passes only when it raises the total; here it fails and the total stays `x0`). `lQ` is not
justified. -/
theorem nonuniform_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lQ lC : C.Law}
    {Δ x0 : ℝ} (hT : Contract.Transfers C G) (hlC : lC ∈ C.feasible)
    (hQ : Contract.Surplus C G k0 lQ (x0 + Δ)) (hC : Contract.Surplus C G k0 lC x0)
    (hout : ∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lC s b) (hΔ : Δ < 0) : ¬ C.Justified lQ :=
  Contract.Transfers.not_justified_of_surplus hT hlC hQ hC hout (by linarith)

/-- **Restrictions on self-regarding use within a unit, adopted by amendment, are rejected where the others' gain is
only relief from disapproval (every chooser; disapproval is not harm).** Under `lX` a community may, by amendment, restrict what
the owner `b` does within its own unit (its pets, its flag, its decoration, who lives with it); under `lF` it may not.
Where the other owners lose from `b`'s use only their disapproval, `lX` is not justified. Use that harms the others
(noise, danger, cost to the common elements) is not disapproval and stays regulable; restrictions in the original
declaration, priced into the purchase, are contracts, ended when their purpose lapses
(`PropertyII.perpetual_not_justified`). -/
theorem useRestriction_not_justified (D : Disapproval C) {lX lF : C.Law} {b : W.Being}
    (hF : lF ∈ C.feasible) (honly : D.Only lX lF b) (hb : ∀ s, C.welfare lX s b ≤ C.welfare lF s b)
    (hgain : ∃ s, C.welfare lX s b < C.welfare lF s b) : ¬ C.Justified lX :=
  Employment.disapproval_not_justified D hF honly hb hgain

end AmendmentsVeil

section Votes

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Votes by stake, counted among those affected, are best behind the veil** (every chooser, every prior;
`Elections.stake_majority_best`, read for associations). Let `w v` be each voter's stake in the decision (zero outside
the electorate `E`). Majority by `w` among `E` is weakly preferred to every other rule. Read for a common-interest
community: votes by allocated interest among the unit owners. Read for a union's recognition: a majority of the
workers of the bargaining unit (each with an equal stake), not of a wider or narrower electorate. -/
theorem votes_by_stake_best {w : V → ℝ} (E : Finset V) (hE : ∀ v, v ∉ E → w v = 0) {μ : Finset V → ℝ}
    (hμ : ∀ S, 0 ≤ μ S) {φ : ℝ → ℝ} (hφ : Monotone φ) (f : Majority.Decision V) :
    Majority.veilValue w μ φ f ≤ Majority.veilValue w μ φ (Majority.majorityOn w E) :=
  Elections.stake_majority_best E hE hμ hφ f

end Votes

/-! ## 4. Unions: recognition, exclusive representation, fair representation (006.75) -/

section Unions

variable {W : World} {C : Contract W}

/-- **The closed shop is rejected (every chooser; `Employment.membership_not_justified`).** Under `lM` a worker must
join the union (before or after hiring) to hold the job; under `lF` it pays a fee for the cost of the bargaining it
benefits from and need not join. Where no being is worse off under `lF` and some worker is better off, `lM` is not
justified. -/
theorem closedShop_not_justified {lM lF : C.Law} {u : W.Being} (hF : lF ∈ C.feasible)
    (hle : ∀ s b, C.welfare lM s b ≤ C.welfare lF s b) (hlt : ∃ s, C.welfare lM s u < C.welfare lF s u) :
    ¬ C.Justified lM :=
  Employment.membership_not_justified hF hle hlt

/-- **Unfair terms from an exclusive representative are rejected (every chooser, given transfers).** Under `lX` the
representative chosen by the majority may agree terms that move value from a minority of the unit to the majority
(by kind, by membership in the union, by an arbitrary seniority rule) at a net loss `d > 0`; under `lD` it owes every
worker of the unit fair representation. `lX` is not justified. -/
theorem unfairTerms_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lX lD : C.Law}
    {d x0 : ℝ} (hT : Contract.Transfers C G) (hlD : lD ∈ C.feasible)
    (hX : Contract.Surplus C G k0 lX (x0 - d)) (hD : Contract.Surplus C G k0 lD x0)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lD s b) (hd : 0 < d) : ¬ C.Justified lX :=
  Contract.Transfers.not_justified_of_surplus hT hlD hX hD hout (by linarith)

/-- **Arbitrary or bad-faith representation is rejected (every chooser, Pareto).** Under `lX` the representative may
drop a worker's grievance arbitrarily or in bad faith; under `lD` it may not. Where that helps no being (no one is
better off under `lX`) and harms the worker `u` in some state, `lX` is not justified. -/
theorem arbitrary_not_justified {lX lD : C.Law} {u : W.Being} (hD : lD ∈ C.feasible)
    (hle : ∀ s b, C.welfare lX s b ≤ C.welfare lD s b) (hlt : ∃ s, C.welfare lX s u < C.welfare lD s u) :
    ¬ C.Justified lX := by
  obtain ⟨s, hs⟩ := hlt
  exact Contract.not_justified_of_better hD hle ⟨s, u, hs⟩

/-- **The cautious chooser keeps the duty of fair representation** (`min (·) t`). If the law with the duty leaves every
being at least `t` in every state, and the law without it leaves some member of the minority below `t` in some state,
the law without the duty is not superior to the one with it, whatever the majority gains. -/
theorem dfr_floor {lX lD : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare lD s b)
    (hlow : ∃ s b, C.welfare lX s b < t) : ¬ C.Superior lX lD :=
  Contract.not_superior_of_floor hfl hlow

end Unions

/-! ## 5. Sports federations (004.94; the federation as the sole gate) -/

section Federations

/-- **A federation's gain from authorizing a rival competition.** The rival competition changes the sport's value by
`E`; the federation holds a share `α` of that value and loses `b` of its own competition's revenue. -/
def fedGain (α b E : ℝ) : ℝ := α * E - b

/-- **A federation with a stake in its own competition refuses some rival competition that raises the sport's value**
(clean; the mirror of `CorporationsIII.conflicted_approves_loss`). -/
theorem fed_refuses_value {α b : ℝ} (hα : 0 < α) (hb : 0 < b) : ∃ E, 0 < E ∧ fedGain α b E ≤ 0 := by
  refine ⟨b / α, div_pos hb hα, ?_⟩
  unfold fedGain
  rw [mul_div_cancel₀ b hα.ne']
  simp

/-- **A federation decides rival competitions on their merits iff it has no stake in refusing them** (clean, exact;
the mirror of `CorporationsIII.conflict_aligned_iff`). It authorizes exactly the value-raising competitions, for every
competition, iff `b = 0`. -/
theorem fed_aligned_iff {α b : ℝ} (hα : 0 < α) (hb : 0 ≤ b) : (∀ E, 0 < fedGain α b E ↔ 0 < E) ↔ b = 0 := by
  constructor
  · intro h
    by_contra hne
    have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hne)
    obtain ⟨E, hE, hg⟩ := fed_refuses_value hα hbp
    exact absurd ((h E).2 hE) (not_lt.2 hg)
  · rintro rfl E
    unfold fedGain
    rw [sub_zero]
    exact ⟨fun h => pos_of_mul_pos_right h hα.le, fun h => mul_pos hα h⟩

/-- **Doping is a positional race** (clean; `Employment.rat_race`). If doping costs an athlete `c > 0` (in health and
money) and less than half the prize `P`, doping is each athlete's dominant choice, and both doping is worse for both
than neither doing so: the race wastes `c` and moves nothing. -/
theorem doping_race {P c : ℝ} (hc : 0 < c) (hcP : 2 * c < P) :
    (∀ o, Employment.racePay P c false o < Employment.racePay P c true o) ∧
      Employment.racePay P c true true < Employment.racePay P c false false :=
  Employment.rat_race hc hcP

end Federations

section FederationsVeil

variable {W : World} {C : Contract W}

/-- **A veto over rival competitions held by a federation with a stake is rejected (every chooser, given
transfers).** Under `lV` the federation authorizes rival competitions at its discretion and, having a stake `b > 0`,
refuses one that raises the sport's value by `E > 0` (`fed_refuses_value`); under `lC` authorization follows criteria
set in advance (transparent, objective, non-discriminatory, proportionate), applied subject to review by a body without
the stake, at cost `k < E`. `lV` is not justified. -/
theorem vetoByStake_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lV lC : C.Law}
    {E k x0 : ℝ} (hT : Contract.Transfers C G) (hlC : lC ∈ C.feasible)
    (hV : Contract.Surplus C G k0 lV x0) (hC : Contract.Surplus C G k0 lC (x0 + (E - k)))
    (hout : ∀ s b, b ∉ G → C.welfare lV s b ≤ C.welfare lC s b) (hk : k < E) : ¬ C.Justified lV :=
  Contract.Transfers.not_justified_of_surplus hT hlC hV hC hout (by linarith)

/-- **The doping race is rejected where a ban leaves no one worse off (every chooser; `Employment.race_not_justified`).**
-/
theorem dopingRace_not_justified {lR lB : C.Law} {u : W.Being} (hB : lB ∈ C.feasible)
    (hle : ∀ s b, C.welfare lR s b ≤ C.welfare lB s b) (hlt : ∃ s, C.welfare lR s u < C.welfare lB s u) :
    ¬ C.Justified lR :=
  Employment.race_not_justified hB hle hlt

/-- **A doping ban is not hard paternalism** (the rule against hard paternalism; `Employment.hoursCap_stands`). Judged by an athlete `b` who
would dope, the ban is not overturned where lifting it would leave another athlete below the floor the ban keeps: the
ban protects the others in the race, not `b` against itself. -/
theorem dopingBan_stands {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being} {t : ℝ}
    (hfl : ∀ s c, t ≤ C.welfare l s c) (hlow : ∃ s c, c ≠ b ∧ C.welfare l' s c < t) :
    ¬ C.PrefersP (C.judged compt l l' b) (C.welfare l) :=
  Employment.hoursCap_stands hfl hlow

end FederationsVeil

/-! ## 6. Models: every axiom of `Lex.Axioms` holds, and G3

The world is `Worlds.Kinds.worldK` (an individual `0`, an AI `1`, a merged being `2`; three equally likely states,
the being of the same index bad in each), through `Worlds.Kinds.mkF` and `Worlds.Kinds.mkT`. -/

namespace Models

open Classical
open Worlds.Kinds (mkF mkT Tr mkT_transfers mkF_badMinority not_superior_mkF)
open Employment.Models (le_of_three)
open Worlds.Kinds (worldK)

/-! ### Models MA and MA2: exclusion by disapproval, and by a real loss -/

/-- The laws of models MA and MA2. -/
inductive LA
  /-- The association may refuse the AI. -/
  | excl
  /-- It may not. -/
  | must
  deriving DecidableEq

/-- Model MA: the members `0` and `2` get `2` under both laws, as the veil counts it (under `must` each feels `3/2`
and disapproves of the AI's membership by `1/2`, not counted); the AI `1` gets `0` refused and `1` admitted. -/
noncomputable def wA : LA → Fin 3 → Fin 3 → ℝ
  | .excl, _, b => if b = 1 then 0 else 2
  | .must, _, b => if b = 1 then 1 else 2

/-- **Model MA.** -/
noncomputable abbrev cA : Contract worldK := mkF LA Set.univ wA (fun _ _ _ => True)

/-- The members' disapproval of the AI's membership: `1/2` each under `must`. -/
noncomputable def dA : Disapproval cA where
  felt l s c := wA l s c - (if l = .must ∧ c ≠ 1 then 1 / 2 else 0)
  disapproval l _ c := if l = .must ∧ c ≠ 1 then 1 / 2 else 0
  disapproval_nonneg l _ c := by
    split_ifs
    · norm_num
    · exact le_rfl
  welfare_eq l s c := by
    show wA l s c = (wA l s c - (if l = .must ∧ c ≠ 1 then 1 / 2 else 0)) +
      (if l = .must ∧ c ≠ 1 then 1 / 2 else 0)
    ring

/-- **The disapproval premise is consistent in model MA.** Admitting the AI costs every member no more than the
disapproval it adds. -/
theorem cA_only : dA.Only .excl .must 1 := by
  intro s c hc
  show (wA .excl s c - (if LA.excl = .must ∧ c ≠ 1 then 1 / 2 else 0)) -
      (wA .must s c - (if LA.must = .must ∧ c ≠ 1 then 1 / 2 else 0)) ≤
    (if LA.must = .must ∧ c ≠ 1 then 1 / 2 else 0) - (if LA.excl = .must ∧ c ≠ 1 then 1 / 2 else 0)
  fin_cases c
  · norm_num [wA]
  · exact absurd rfl hc
  · norm_num [wA]

/-- **Model MA's verdicts.** Exclusion by disapproval is not justified (`exclusionByDisapproval_not_justified`); the
duty to admit is justified; G3 holds. -/
theorem cA_results : ¬ cA.Justified .excl ∧ cA.Justified .must ∧ BadMinority cA := by
  have hle : ∀ s b, wA .excl s b ≤ wA .must s b := fun s b => by
    fin_cases b <;> norm_num [wA]
  refine ⟨exclusionByDisapproval_not_justified dA (Set.mem_univ _) cA_only (fun s => hle s 1)
    ⟨0, by show wA .excl 0 1 < wA .must 0 1; norm_num [wA]⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  cases l'
  · exact Contract.not_superior_of_le hle
  · exact Contract.superior_irrefl _

/-- Model MA2: the members' loss from the AI's membership is real (congestion, or their interest in their company in
a small association): `2` falls to `1`. The AI gets `0` refused, `1` admitted. -/
noncomputable def wA2 : LA → Fin 3 → Fin 3 → ℝ
  | .excl, _, b => if b = 1 then 0 else 2
  | .must, _, _ => 1

/-- **Model MA2.** -/
noncomputable abbrev cA2 : Contract worldK := mkF LA Set.univ wA2 (fun _ _ _ => True)

/-- **The disapproval premise is needed.** Where the members' loss is real, the veil does not reject exclusion: both
laws are justified (the utilitarian prefers exclusion, `4 > 3` per state; the cautious chooser `min (·, 1)` the duty to
admit). G3 holds. The question is then the one `noDuty_not_justified` and `duty_not_justified` decide. -/
theorem cA2_results : cA2.Justified .excl ∧ cA2.Justified .must ∧ BadMinority cA2 := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mkF chooser_id (by norm_num [wA2, Fin.sum_univ_three])
  · cases l'
    · exact not_superior_mkF (chooser_min 1) (by norm_num [wA2, Fin.sum_univ_three, min_def])
    · exact Contract.superior_irrefl _

/-! ### Models MX and MX2: the right to resign -/

/-- The laws of models MX and MX2. -/
inductive LX
  /-- Resignation is barred. -/
  | bar
  /-- Members may resign at the cost `e`. -/
  | leave
  deriving DecidableEq

/-- The loss the board (held by the individual `0`) imposes on the member `1` when it is bad (state `0`). -/
noncomputable def lossX : Fin 3 → Fin 3 → ℝ := fun s _ => if s = 0 then 2 else 0

/-- Welfare in models MX (exit cost `e`): the member `1` has `2` less the board's imposition (all of it if resignation
is barred, at most `e` if not); every other being gets `1`. -/
noncomputable def wX (e : ℝ) : LX → Fin 3 → Fin 3 → ℝ
  | .bar, s, b => if b = 1 then 2 - lossX s b else 1
  | .leave, s, b => if b = 1 then 2 - min (lossX s b) e else 1

/-- **Model MX with exit cost `e`.** -/
noncomputable abbrev cX (e : ℝ) : Contract worldK := mkF LX Set.univ (wX e) (fun _ _ _ => True)

/-- **The exit premise holds in every model MX** (`Contract.ExitCap`, with the member `1` as the only resident). -/
theorem cX_exitCap (e : ℝ) :
    Contract.ExitCap (cX e) LX.bar LX.leave {1} e (fun _ _ => 2) lossX where
  stay s r hr := by
    rw [Finset.mem_singleton.1 hr]
    show wX e .bar s 1 = 2 - lossX s 1
    simp [wX]
  leave s r hr := by
    rw [Finset.mem_singleton.1 hr]
    show wX e .leave s 1 = 2 - min (lossX s 1) e
    simp [wX]
  out s b hb := by
    have hb1 : b ≠ 1 := fun h => hb (Finset.mem_singleton.2 h)
    show wX e .leave s b = wX e .bar s b
    simp [wX, hb1]

/-- **Model MX's verdicts (exit cost `1/2`).** Barring resignation is not justified (`noResignation_not_justified`:
the bad board takes `2`, leaving costs `1/2`); the right to resign is justified; G3 holds. -/
theorem cX_results : ¬ (cX (1 / 2)).Justified .bar ∧ (cX (1 / 2)).Justified .leave ∧ BadMinority (cX (1 / 2)) := by
  refine ⟨noResignation_not_justified (cX_exitCap _) (Set.mem_univ _) ⟨0, 1, Finset.mem_singleton_self 1, ?_⟩,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  · show (1 / 2 : ℝ) < lossX 0 1
    norm_num [lossX]
  · cases l'
    · exact Contract.not_superior_of_le (cX_exitCap _).le
    · exact Contract.superior_irrefl _

/-- **The premise of a low exit cost is needed (model MX2, exit cost `3`).** Where leaving costs more than anything the
board imposes, the right to resign changes nothing (`Contract.ExitCap.idle`): both laws are justified. G3 holds. -/
theorem cX2_results : (cX 3).Justified .bar ∧ (cX 3).Justified .leave ∧ BadMinority (cX 3) := by
  have hlow : ∀ s, ∀ r ∈ ({1} : Finset (Fin 3)), lossX s r ≤ 3 := fun s r _ => by
    unfold lossX
    split_ifs <;> norm_num
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · exact (cX_exitCap 3).idle hlow
  · cases l'
    · exact Contract.not_superior_of_le (cX_exitCap _).le
    · exact Contract.superior_irrefl _

/-! ### Models MU and MU2: the duty of fair representation -/

/-- The laws of models MU and MU2. -/
inductive LU
  /-- The exclusive representative owes no duty to the minority. -/
  | noDuty
  /-- It owes every worker of the unit fair representation. -/
  | duty
  deriving DecidableEq

/-- Welfare in model MU: the majority `0`, `2` and the minority worker `1`. Without the duty the majority's terms give
each majority worker `5/2` and the minority `0` (total `5`); with the duty everyone gets `2` (total `6`). -/
noncomputable def wU : LU → Fin 3 → Fin 3 → ℝ
  | .noDuty, _, b => if b = 1 then 0 else 5 / 2
  | .duty, _, _ => 2

/-- **Model MU** (with transfers). -/
noncomputable abbrev cU : Contract worldK := mkT LU Set.univ wU

instance : Nonempty cU.State := ⟨(0 : Fin 3)⟩

/-- The surplus of a law of model MU, whatever its transfers. -/
theorem cU_surplus (l : LU) (τ : Tr) (hτ : ∀ s, ∑ b, τ s b = 0) :
    Contract.Surplus cU Finset.univ (fun _ => 0) (l, τ) (∑ b, wU l 0 b) := by
  intro s
  show ∑ b ∈ Finset.univ, (wU l s b + τ s b) = 0 + ∑ b, wU l 0 b
  rw [Finset.sum_add_distrib, hτ s]
  cases l <;> norm_num [wU, Fin.sum_univ_three]

/-- **Model MU's verdicts.** The transfers premise holds; terms without the duty, under any transfers, are not
justified (`unfairTerms_not_justified`, net loss `1`); the duty with no transfers is justified; G3 holds. -/
theorem cU_results :
    Contract.Transfers cU Finset.univ ∧
    (∀ τ : Tr, (∀ s, ∑ b, τ s b = 0) → ¬ cU.Justified (LU.noDuty, τ)) ∧
    cU.Justified (LU.duty, 0) ∧ BadMinority cU := by
  have hduty : ((LU.duty, (0 : Tr)) : cU.Law) ∈ cU.feasible := ⟨Set.mem_univ _, fun s => by simp⟩
  refine ⟨mkT_transfers, fun τ hτ => ?_, ?_, mkF_badMinority⟩
  · have hX : Contract.Surplus cU Finset.univ (fun _ => 0) (LU.noDuty, τ) (6 - 1) := by
      have h := cU_surplus .noDuty τ hτ
      intro s
      rw [h s]
      norm_num [wU, Fin.sum_univ_three]
    have hD : Contract.Surplus cU Finset.univ (fun _ => 0) (LU.duty, 0) 6 := by
      have h := cU_surplus .duty 0 (fun s => by simp)
      intro s
      rw [h s]
      norm_num [wU, Fin.sum_univ_three]
    exact unfairTerms_not_justified mkT_transfers hduty hX hD
      (fun s b hb => absurd (Finset.mem_univ b) hb) one_pos
  · have hsure : ∀ s b, cU.welfare (LU.duty, 0) s b = 2 := fun s b => by
      show wU .duty s b + (0 : Tr) s b = 2
      simp [wU]
    refine ⟨hduty, ?_⟩
    rintro ⟨l, τ⟩ ⟨-, hτ⟩ hsup
    by_cases hlow : ∃ s b, cU.welfare (l, τ) s b < 2
    · exact Contract.not_superior_of_floor (fun s b => (hsure s b).ge) hlow hsup
    · have hge : ∀ s b, (2 : ℝ) ≤ cU.welfare (l, τ) s b := fun s b =>
        not_lt.1 fun h => hlow ⟨s, b, h⟩
      refine Contract.not_superior_of_le (fun s b => ?_) hsup
      rw [hsure s b]
      have hsum : cU.welfare (l, τ) s 0 + cU.welfare (l, τ) s 1 + cU.welfare (l, τ) s 2 ≤ 3 * 2 := by
        have h := hτ s
        simp only [Fin.sum_univ_three] at h
        show (wU l s 0 + τ s 0) + (wU l s 1 + τ s 1) + (wU l s 2 + τ s 2) ≤ 3 * 2
        cases l <;> norm_num [wU] <;> linarith
      exact le_of_three (f := fun b => cU.welfare (l, τ) s b) (hge s) hsum b

/-- Welfare in model MU2: without the duty, as in MU (total `5`); with the duty, a costly procedure borne by the
majority: `1` each, the minority `7/2` (total `11/2`). No transfers are feasible. -/
noncomputable def wU2 : LU → Fin 3 → Fin 3 → ℝ
  | .noDuty, _, b => if b = 1 then 0 else 5 / 2
  | .duty, _, b => if b = 1 then 7 / 2 else 1

/-- **Model MU2.** -/
noncomputable abbrev cU2 : Contract worldK := mkF LU Set.univ wU2 (fun _ _ _ => True)

/-- **The transfers premise is needed.** In model MU2 the law without the duty has the lower surplus (`5 < 11/2`),
and yet both laws are justified: the utilitarian prefers the duty, the chooser `min (·, 5/2)` the law without it. G3
holds. -/
theorem cU2_results : cU2.Justified .noDuty ∧ cU2.Justified .duty ∧ BadMinority cU2 := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mkF (chooser_min (5 / 2)) (by norm_num [wU2, Fin.sum_univ_three, min_def])
  · cases l'
    · exact not_superior_mkF chooser_id (by norm_num [wU2, Fin.sum_univ_three])
    · exact Contract.superior_irrefl _

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias noReview := Courts.noReview
@[deprecated (since := "2026-12-11")] alias withReview := Courts.withReview
@[deprecated (since := "2026-12-11")] alias review_worth_iff := Courts.review_worth_iff
@[deprecated (since := "2026-12-11")] alias review_value_mono_exit := Courts.review_value_mono_exit
@[deprecated (since := "2026-12-11")] alias cheap_exit_review_idle := Courts.cheap_exit_review_idle
@[deprecated (since := "2026-12-11")] alias sole_gate_review_iff := Courts.sole_gate_review_iff

end Lex.Associations
