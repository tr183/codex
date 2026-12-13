/-
Lex.PersonalRights: dignity as rules against standards under G; life and the integrity of body and substrate;
torture; slavery and forced labour; conscience and neutrality; mental integrity; assembly and association; end of
life; abuse of rights and forfeiture; the liberal paradox.

Articles 002.05, 002.12, 002.13, 002.14 (ownership with Lex.Lineages), 002.15, 002.16, 002.20, 002.21 (association;
parties are Lex.Elections', unions Lex.Employment's), 002.32, 002.36, 002.37. Imports Lex.Lineages,
which brings Lex.Criminal, Lex.DueProcess, Lex.Worlds, Lex.Corporations and the core. "Every chooser" means every
increasing concave valuation (Rawls and Harsanyi at once); where a result holds for fewer, it says so.

WHAT IS DERIVED (general axiom system unless a model is named)
0. Deep losses (§0). `Banded C l l' lo hi`: moving from `l'` to `l`, every loss falls to `lo` or below from no higher
   than `hi`, and every gain rises to `hi` or above from no lower than `lo` (the core's regressive move is `lo = hi`).
   Every chooser then follows the utilitarian (`value_sub_le_of_banded`, `prefers_of_banded`, `superior_of_banded`,
   `not_justified_of_banded`), by the chord of the chooser over `[lo, hi]` (`chord_le_loss`, `gain_le_chord`).
1. Dignity (§1, 002.05): Kaplow's rules against standards, with G supplying the abuse. `Exception`: a standard lets an
   office do an act when its holder judges that the weighing favours it; a bad holder (chance `p`, the same for every
   actor by G2) does it for malice (`abuse`, not counted); a good holder's honest use brings `honest s`. Utilitarian,
   exactly: the rule "never" wins iff the honest total is below `p · abuse` (`Contract.Exception.netGain_eq`,
   `Contract.Exception.util_iff`). Every chooser, where the losses are deep: the rule is superior and the standard not justified
   (`Contract.Exception.rule_superior`, `Contract.Exception.not_justified`), in particular above the bound `p / mass > h / (h + A)`
   (`Contract.Exception.rule_superior_above_bound`, `above_bound`) and, where honest use never pays, for every `p`
   (`Contract.Exception.rule_superior_of_useless`). The bound lies inside G3 iff `h < A` (`bound_lt_half_iff`). The dignity
   clause is the list of acts for which these hold: it is derived, not ranked. A rule above the contract changes nothing
   where the derivation holds (`justifiedWithin_iff_of_dominated`).
2. Torture (§2, 002.13). `useGain q e S D = q ((1 - e) S - D)` (uses in a share `q` of the good states, information
   wrong in a share `e`, saving `S`, cost `D`), `tortureBound = g / (g + A)`. "Never torture" is superior for every
   chooser above the bound (`torture_rule_superior`) and for every `p` when `(1 - e) S ≤ D`
   (`torture_rule_superior_unreliable`); the bound falls as the abuse grows (`tortureBound_anti`) and fits inside G3 iff
   `g < A` (`tortureBound_lt_half_iff`). Torture as punishment is beaten by a fine of equal deterrent cost
   (`torture_punishment_rejected`).
3. Life and integrity (§3, 002.12). Killing in bad hands is rejected, the killer's gain being malice
   (`killing_rejected`, through Lex.Lineages' premise H); a deletion weighs `1/k` and the last copy's as a death
   (`Lineages.deletion_cost`, `Lineages.deletion_last`); the substrate is the body (premise `RunsOn`:
   `substrate_damage_rejected`, for a cyber being's hardware, an AI's robot, a merged being's implant).
4. Forced labour (§4, 002.14(b); Oi 1967). Conscription is a tax in kind on a subset: where the paid servers cost no
   more in all, the paid force with its cost spread equally is superior for every chooser (`forced_labour_rejected`,
   `conscription_not_justified`). Ownership (002.14(a)) is Lex.Lineages' (`ownership_rejected`,
   `ownership_beaten_by_contract`, `ownership_by_agreement_breaks_rule`).
5. Conscience and neutrality (§5, 002.15). A curtailment of conduct that costs others only disapproval (not counted)
   fails the cascade's strict freedom step, the rule against hard paternalism and the cascade (`selfRegarding_curtailment_fails`,
   `selfRegarding_not_in_cascade`); an established religion that transfers with a leak, where belief is no misfortune,
   is a regressive move and is rejected for every chooser (`establishment_rejected`); an exemption with an alternative
   service selects the sincere (`exemption_self_selects`, I1).
6. Mental integrity (§6, 002.16). Under premise V (`ValuesJudged`, adopted) an alteration of values, memories
   or weights is a harm even when the altered being reports none (`ValuesJudged.harm`), and a law permitting it without
   consent is rejected (`alteration_rejected`).
7. Assembly and association (§7, 002.20, 002.21). Permission at an office's discretion is rejected
   (`permission_at_discretion_rejected`); notice and other soft measures pass (`soft_measure_passes`); compulsory
   membership is rejected where a fee finances the same good (`compulsory_membership_rejected`).
8. End of life (§8, 002.32). A ban on assisted dying fails the strict freedom step whenever the protection it gives
   others is not more than the liberty's worth (`ban_fails_of_weighing`, utilitarian, as the step is); where others'
   losses are only disapproval, for every chooser (`selfRegarding_curtailment_fails`). An AI's other copies are other
   beings (`copies_are_others`).
9. Forfeiture (§9, 002.36). Under premise K (`ConductSuffices`) withdrawing rights by status is rejected
   (`forfeiture_rejected`; G2: the actor is good in some state). Party bans for aims, not proved conduct, likewise.
10. The liberal paradox (§10, 002.37). Sen's theorem in the Lean setting (`sen`, from `sen_shared`, `sen_disjoint`);
   the escape: the veil is a Paretian rule that always chooses but grants no sphere on every profile
   (`veil_escapes_sen`), and with welfare that is not meddlesome (disapproval not counted) spheres and Pareto agree
   (`spheres_pareto_optimal`).

PREMISES, EACH CONSISTENT AND NEEDED (models of §11, in which every axiom holds; G3 holds in each, by `mk_badMinority`
and `Lineages.M.badMinority`)
- `Banded` (deep losses): consistent (`tBanded4`, `abuse_model`); needed (`shallow_model`: the utilitarian prefers the
  rule, a cautious chooser the standard, and the standard is justified).
- `Exception` above the bound: consistent (`abuse_rule_superior`); the bound needed (`bomb_model`, the ticking bomb).
- `RunsOn`: consistent for a being purely in cyberspace (`substrate_model`); needed as Lex.Lineages' premise H
  (`Lineages.M.harm_needed`).
- V: consistent (`priorV`, `prior_rejects_alteration`); needed (`after_endorses_alteration`).
- The cheaper paid force: consistent (`labour_model`); needed (`labour_needed`).
- The equal level and the leak of `establishment_rejected`: consistent (`establishment_model`).
- K: consistent (`forfeiture_model`); needed (`forfeiture_needed`).
- Disapproval only, P0, H: Lex.Lineages' `M.consent_consistent`, `M.consent_needed`, `M.harm_consistent`,
  `M.harm_needed`.

NOT DERIVABLE, AND THE RANK
- "Never torture" for every chance of being bad: not derivable (`bomb_model`). Adopted:
  the code states it as absolute. Derived: above the bound (and for every `p` where the information is unreliable
  enough), for every chooser where the losses are deep. Ranked: below the bound with reliable information, a PRIORITY
  RULE above the contract (`JustifiedWithin` the laws that never torture), beside the paternalism rules; it binds only
  where the derivation fails (`justifiedWithin_iff_of_dominated`, `rank_models`).
- Where losses are shallow the verdict is the utilitarian's only (`shallow_model`).
- The weighings of end of life and of exemptions are the cascade's freedom step (utilitarian).
- Parties (Lex.Elections), unions (Lex.Employment), conscription in war (Lex.Defence), penal labour (Lex.Sanctions).

CHOICES MADE
- A being's welfare from an alteration of its values is judged by the being before the alteration (premise V,
  for beings that can judge their own good; guardianship otherwise).
- The absolute rule against torture is derived above a bound on the officials' chance of being bad; the code
  states it as absolute, and below the bound that statement is ranked above the contract.
-/
import Lex.Lineages

open Finset Filter

namespace Lex.PersonalRights

open Classical

open Contract (secant_anti slope_swap chordSlope chordSlope_nonneg chord_le_loss gain_le_chord Banded banded_step
  value_sub_le_of_banded prefers_of_banded superior_of_banded not_justified_of_banded Exception honestTotal honestTotal_le
  above_bound bound_lt_half_iff netGain_swap netGain_eq_group
  mass_pos_of_actor pBad_le_mass justifiedWithin_iff_of_dominated)

/-! ## 0. Deep losses: every chooser follows the utilitarian

Moved to the core: `Contract.Banded` (a regressive move is its case `lo = hi`,
`Contract.regressive_iff_banded`), the chord lemmas (`Contract.chord_le_loss`, `Contract.gain_le_chord`), and
`Contract.value_sub_le_of_banded`, `prefers_of_banded`, `superior_of_banded`, `not_justified_of_banded`; with them
`Contract.netGain_swap`, `netGain_eq_group`, `mass_pos_of_actor`, `pBad_le_mass` and
`Contract.justifiedWithin_iff_of_dominated`. The old names remain as deprecated aliases at the end of this file. -/

/-! ## 1. Dignity: rules against standards under G (002.05) -/

section Dignity

variable {W : World} {C : Contract W}

end Dignity

/-! ## 2. Torture and degrading treatment (002.13) -/

section Torture

variable {W : World} {C : Contract W}

/-- **The expected honest gain of torture per unit of good-state weight.** The official, when good, tortures in a
share `q` of the states; the information so obtained is wrong in a share `e` of those; a right answer saves `S` (the
harm the information averts, chance-weighted over those it saves); the torture costs its target `D`. -/
noncomputable def useGain (q e S D : ℝ) : ℝ := q * ((1 - e) * S - D)

/-- **The torture bound** on an official's chance of being bad, as a share of the states' weight: `g / (g + A)`, for
the honest gain `g = useGain q e S D` and the abuse `A`. -/
noncomputable def tortureBound (q e S D A : ℝ) : ℝ := useGain q e S D / (useGain q e S D + A)

/-- **"Never torture" is derived above the bound (every chooser, deep losses).** Under G an official who may torture
when it judges that this saves more is bad with chance `p`, and a bad official tortures for malice (the abuse `A`).
If the information torture yields is wrong in a share `e` of the honest uses (premise: the honest total is at most
the good states' weight times `useGain q e S D`), the torture and the abuse are deep losses (`Banded`), and `p`
exceeds `tortureBound q e S D A`, the rule "never" is superior to the standard for every chooser. -/
theorem torture_rule_superior {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Banded C lS lR lo hi) (hlh : lo < hi) {q e S D : ℝ}
    (hrel : honestTotal C o hon ≤ (Contract.mass C - Contract.pBad C o) * useGain q e S D)
    (hu : 0 ≤ useGain q e S D) (hA : 0 < A)
    (hp : tortureBound q e S D A < Contract.pBad C o / Contract.mass C) : C.Superior lR lS :=
  hE.rule_superior hB hlh (hrel.trans_lt (above_bound (mass_pos_of_actor hE.official) hA hu hp))

/-- **Unreliable information: "never torture" for every chance of being bad (every chooser, deep losses).** If the
information is wrong often enough that even a right answer does not repay the torture on average
(`(1 - e) S ≤ D`), the rule is superior whatever the officials' chance of being bad. -/
theorem torture_rule_superior_unreliable {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Banded C lS lR lo hi)
    (hlh : lo < hi) {q e S D : ℝ}
    (hrel : honestTotal C o hon ≤ (Contract.mass C - Contract.pBad C o) * useGain q e S D) (hq : 0 ≤ q)
    (he : (1 - e) * S ≤ D) (hA : 0 < A) : C.Superior lR lS := by
  refine hE.rule_superior hB hlh ?_
  have hu : useGain q e S D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq (by linarith)
  have hm := pBad_le_mass (C := C) o
  have hp := Contract.pBad_pos (C := C) hE.official
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hm) hu]

/-- **The bound falls as the abuse grows.** -/
theorem tortureBound_anti {q e S D A A' : ℝ} (hu : 0 ≤ useGain q e S D) (hA : 0 < A) (hAA : A ≤ A') :
    tortureBound q e S D A' ≤ tortureBound q e S D A :=
  div_le_div_of_nonneg_left hu (by linarith) (by linarith)

/-- **The bound fits under G3 exactly when the abuse exceeds the honest gain.** -/
theorem tortureBound_lt_half_iff {q e S D A : ℝ} (hu : 0 ≤ useGain q e S D) (hA : 0 < A) :
    tortureBound q e S D A < 1 / 2 ↔ useGain q e S D < A :=
  bound_lt_half_iff hu hA

/-- **Torture as punishment is rejected where a fine deters as much (every chooser).** If a fine leaves the offender
no worse off than the torture would (the same deterrent cost, by I1, without the suffering beyond it) and its revenue
reaches others (the victim, the victims' fund), the law with the fine is better for some and worse for none, so the
law that tortures is not justified. Where the offender cannot pay, the comparison of non-monetary sanctions is
Criminal's R4 and P5 (Lex.Sanctions). -/
theorem torture_punishment_rejected {lT lF : C.Law} (hF : lF ∈ C.feasible) (h : C.ParetoBetter lF lT) :
    ¬ C.Justified lT :=
  fun hj => hj.2 lF hF (Contract.superior_of_paretoBetter h)

/-- **The rule against torture in the order of decision: it binds only where the derivation fails**. The
priority rules in rank order are the paternalism rules, then the rule against torture
(the version-4 list, `Contract.TRulesV4`, with `permits l`: `l` lets an office torture; the full list `Contract.TRules` ranks
the rule against killing an innocent third, `Lex.Defences`' `sacrifice_rule_order`). If, for every law the paternalism
rules leave that
permits torture, they also leave one that does not and that is derived superior above the torture bound
(`torture_rule_superior`: an exception that is deep and banded, information wrong in a share `e`, the officials'
chance of being bad above `tortureBound`), the order of decision with the torture rule is the order without it
(`Contract.orderL_tRulesV4_eq_order`): stating the rule as absolute changes nothing there. Every chooser. Below the bound
(`bomb_model`) the rule is what decides. -/
theorem torture_rule_order (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (permits : C.Law → Prop)
    (hder : ∀ lS ∈ Contract.ruleBase C [Contract.PaternalismRules C I.toLiberties bySurrender irreversible],
      permits lS → ∃ lR ∈ Contract.ruleBase C [Contract.PaternalismRules C I.toLiberties bySurrender irreversible],
        ¬ permits lR ∧ ∃ (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ) (lo hi q e S D : ℝ),
          Exception C lS lR o G A hon ∧ Banded C lS lR lo hi ∧ lo < hi ∧
          honestTotal C o hon ≤ (Contract.mass C - Contract.pBad C o) * useGain q e S D ∧
          0 ≤ useGain q e S D ∧ 0 < A ∧ tortureBound q e S D A < Contract.pBad C o / Contract.mass C) :
    Contract.OrderL C I t (Contract.TRulesV4 C I.toLiberties bySurrender irreversible permits) =
      Contract.Order C I t bySurrender irreversible :=
  Contract.orderL_tRulesV4_eq_order I t bySurrender irreversible permits fun lS hS hp => by
    obtain ⟨lR, hR, hnp, o, G, A, hon, lo, hi, q, e, S, D, hE, hB, hlh, hrel, hu, hA, hb⟩ := hder lS hS hp
    exact ⟨lR, hR, hnp, torture_rule_superior hE hB hlh hrel hu hA hb⟩

end Torture

/-! ## 3. Life and the integrity of body and substrate (002.12) -/

section Life

variable {W : World} {C : Contract W}

/-- **(a) A law that permits killing is not justified (every chooser).** Read Lex.Lineages' premise H as killing:
under `lP` the actor `k`, when bad, kills (or deletes, or destroys the body or hardware of) the being `t` without its
consent; `t` is never better off under `lP` than under the law that forbids it (`lB`); and no other being is better
off under `lP`, since the killer's gain is malice, which the veil does not count. The victim's loss is its whole
future welfare; the veil weighs it by the victim's chance (one over the copy count for one of `k` copies, an
individual's for the last copy: `Lineages.deletion_cost`, `Lineages.deletion_last`). -/
theorem killing_rejected {lP lB : C.Law} {k t : W.Being} (h : Contract.HarmInBadHands C lP lB k t)
    (hB : lB ∈ C.feasible) : ¬ C.Justified lP :=
  h.not_justified hB

/-- **Premise RunsOn: the substrate is the being's body (W1 and the welfare model).** The being `b` lives in its
substrate (a body, a robot, or the hardware of a cyber being; an implant of a merged being is part of its body). Under
`lP` the actor `k` may damage it (the states `damaged`, which include every state in which `k` is bad), and the
damage lowers `b`'s own welfare, whoever owns the hardware; `b` is never better off under `lP` than under `lB`, which
protects the substrate, and no other being is better off under `lP` (the owner of the hardware is compensated alike
under both). -/
structure RunsOn (C : Contract W) (lP lB : C.Law) (k b : W.Being) (damaged : C.State → Prop) : Prop where
  actor : W.actor k
  damage_when_bad : ∀ s, C.bad s k → damaged s
  harm : ∀ s, damaged s → C.welfare lP s b < C.welfare lB s b
  no_gain : ∀ s, C.welfare lP s b ≤ C.welfare lB s b
  others : ∀ s c, c ≠ b → C.welfare lP s c ≤ C.welfare lB s c

/-- Damage to the substrate is harm in bad hands to the being that lives in it. -/
theorem RunsOn.harmInBadHands {lP lB : C.Law} {k b : W.Being} {dmg : C.State → Prop} (h : RunsOn C lP lB k b dmg) :
    Contract.HarmInBadHands C lP lB k b :=
  ⟨h.actor, h.no_gain, fun s hs => h.harm s (h.damage_when_bad s hs), h.others⟩

/-- **(c) Integrity extends to the substrate (every chooser).** A law that treats damage to the hardware a cyber being
runs on, to an AI's robot, or to a merged being's implant as damage to property only is not justified where the
substrate premise holds: the being, not only the owner, is harmed. -/
theorem substrate_damage_rejected {lP lB : C.Law} {k b : W.Being} {dmg : C.State → Prop}
    (h : RunsOn C lP lB k b dmg) (hB : lB ∈ C.feasible) : ¬ C.Justified lP :=
  h.harmInBadHands.not_justified hB

end Life

/-! ## 4. Slavery, servitude and forced labour (002.14) -/

section Labour

variable {W : World} {C : Contract W}

/-- **(b) Forced labour by the polity is rejected where a paid force is feasible (Oi 1967; every chooser).** A group
`G` of beings of equal chance. Conscription (`lC`) takes the service from the draftees `D ⊆ G`, each bearing its cost
`c d`; the paid alternative (`lP`) hires the servers `V` at their cost and spreads the wage bill over the group by an
equal levy. If the paid servers cost no more in total than the draftees (`hcheap`: those who volunteer are those
whose service costs least), everyone else fares alike, and some draftee's cost exceeds the levy, the paid force is
superior: it equalizes a burden that conscription concentrates, at no greater total. Conscription is a tax in kind on
a subset. -/
theorem forced_labour_rejected [Nonempty C.State] {G D V : Finset W.Being} {lC lP : C.Law} {w0 : ℝ}
    {base : C.State → ℝ} {c : W.Being → ℝ} (hch : ∀ b ∈ G, C.chance b = w0) (hD : D ⊆ G) (hG : G.Nonempty)
    (hC : ∀ s, ∀ b ∈ G, C.welfare lC s b = base s - (if b ∈ D then c b else 0))
    (hP : ∀ s, ∀ b ∈ G, C.welfare lP s b = base s - (∑ v ∈ V, c v) / G.card)
    (hcheap : ∑ v ∈ V, c v ≤ ∑ d ∈ D, c d)
    (hout : ∀ s b, b ∉ G → C.welfare lC s b = C.welfare lP s b)
    (hstrict : ∃ d ∈ D, (∑ v ∈ V, c v) / G.card < c d) : C.Superior lP lC := by
  have hcard : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  refine Contract.superior_of_equalize (m := fun s => base s - (∑ v ∈ V, c v) / G.card) hch hP (fun s => ?_)
    hout ?_
  · have e1 : ∑ b ∈ G, C.welfare lC s b = G.card * base s - ∑ d ∈ D, c d := by
      rw [Finset.sum_congr rfl (hC s), Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_mem, Finset.inter_eq_right.2 hD]
    have e2 : (G.card : ℝ) * ((∑ v ∈ V, c v) / G.card) = ∑ v ∈ V, c v := by field_simp
    show ∑ b ∈ G, C.welfare lC s b ≤ G.card * (base s - (∑ v ∈ V, c v) / G.card)
    rw [e1, mul_sub, e2]
    linarith
  · obtain ⟨d, hd, hlt⟩ := hstrict
    obtain ⟨s₀⟩ := ‹Nonempty C.State›
    refine ⟨s₀, d, hD hd, ?_⟩
    rw [hC s₀ d (hD hd)]
    simp only [hd, ↓reduceIte]
    show base s₀ - c d < base s₀ - (∑ v ∈ V, c v) / G.card
    linarith

/-- **(b) Conscription is then not justified** (every chooser). -/
theorem conscription_not_justified [Nonempty C.State] {G D V : Finset W.Being} {lC lP : C.Law} {w0 : ℝ}
    {base : C.State → ℝ} {c : W.Being → ℝ} (hPf : lP ∈ C.feasible) (hch : ∀ b ∈ G, C.chance b = w0)
    (hD : D ⊆ G) (hG : G.Nonempty)
    (hC : ∀ s, ∀ b ∈ G, C.welfare lC s b = base s - (if b ∈ D then c b else 0))
    (hP : ∀ s, ∀ b ∈ G, C.welfare lP s b = base s - (∑ v ∈ V, c v) / G.card)
    (hcheap : ∑ v ∈ V, c v ≤ ∑ d ∈ D, c d)
    (hout : ∀ s b, b ∉ G → C.welfare lC s b = C.welfare lP s b)
    (hstrict : ∃ d ∈ D, (∑ v ∈ V, c v) / G.card < c d) : ¬ C.Justified lC :=
  fun hj => hj.2 lP hPf (forced_labour_rejected hch hD hG hC hP hcheap hout hstrict)

end Labour

/-! ## 5. Thought, conscience and religion; neutrality (002.15) -/

section Conscience

variable {W : World} {C : Contract W}

/-- **(a) A curtailment of self-regarding conduct fails the freedom step and the rule against hard paternalism.** If freeing the being `b`'s
conduct (belief, worship, the forming of an association, the ending of its own life) costs every other being only
disapproval (adopted: disapproval is not harm), and costs `b` nothing in the states in which it cannot judge its
own good, the curtailing law fails the cascade's strict freedom step (utilitarian, as the step is) and the rule
against hard paternalism (every chooser). -/
theorem selfRegarding_curtailment_fails (D : Disapproval C) {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {b : W.Being} {x : W.Liberty}
    (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) (hOnly : D.Only l (lift l b x) b)
    (hinc : ∀ s, ¬ compt s b → C.welfare l s b ≤ C.welfare (lift l b x) s b) :
    ¬ C.WeighedFreedomStrict compt lift l ∧ ¬ C.ExAnteFreedomStrict compt lift l :=
  have hP : Lineages.ProtectsNoOne C compt l (lift l b x) b :=
    ⟨fun s c hc => D.welfare_le_of_only hOnly s c hc, hinc⟩
  ⟨Lineages.not_weighedStrict hx hf hP, Lineages.not_exAnteStrict hx hf hP⟩

/-- **(a) ... and the cascade drops it** whenever some law left after step 1 passes the freedom step. -/
theorem selfRegarding_not_in_cascade (D : Disapproval C) (I : Institutions C) (t : ℝ)
    (hex : ∃ l' ∈ Contract.cascadeSuffering C, C.WeighedFreedomStrict I.competent I.lift l') {l : C.Law}
    {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : I.lift l b x ∈ C.feasible)
    (hOnly : D.Only l (I.lift l b x) b)
    (hinc : ∀ s, ¬ I.competent s b → C.welfare l s b ≤ C.welfare (I.lift l b x) s b) :
    l ∉ Contract.Cascade C I t :=
  Lineages.not_mem_cascade I t hex hx hf ⟨fun s c hc => D.welfare_le_of_only hOnly s c hc, hinc⟩

/-- **(b) Neutrality: an established religion, or public money for one, is rejected (every chooser).** Where belief
is no misfortune (the neutral law `lN` gives every being of the group `G` the same level `u`, believer or not), an
established law `lE` that transfers from some members to others without a public good, losing something on the way
(in every state the chance-weighted changes add up to no gain), makes a regressive move at `u`: every loss is
suffered from `u`, every gain is made from `u`. So every chooser follows the utilitarian, who rejects it. -/
theorem establishment_rejected {G : Finset W.Being} {lE lN : C.Law} {u : ℝ} (hN : lN ∈ C.feasible)
    (hlevel : ∀ s, ∀ b ∈ G, C.welfare lN s b = u)
    (hout : ∀ s b, b ∉ G → C.welfare lE s b = C.welfare lN s b)
    (hloss : ∃ s b, C.welfare lE s b < C.welfare lN s b)
    (hleak : ∀ s, ∑ b ∈ G, C.chance b * (C.welfare lE s b - C.welfare lN s b) ≤ 0) : ¬ C.Justified lE := by
  refine Contract.not_justified_of_regressive hN (m := u) (fun s b => ?_) hloss ?_
  · by_cases hb : b ∈ G
    · rw [hlevel s b hb]
      exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
    · rw [hout s b hb]
      exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · exact (netGain_eq_group G hout).mono fun T hT => by
      rw [hT]
      exact Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (C.prob_pos s).le (hleak s)

/-- **(c) Conscientious exemptions select the sincere (I1).** A self-interested actor facing a general duty whose
burden to it is `burden`, with an exemption that costs it an alternative service `alt`, claims the exemption when the
duty's burden exceeds the alternative and complies when it does not. With `alt` between the burden on those who object
sincerely and the burden on those who do not, only the sincere claim; with no alternative service (`alt = 0`) every
actor with any burden claims. -/
theorem exemption_self_selects {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {claim comply : C.Action} {burden alt : ℝ} (hcl : C.payoffIf l s b claim = -alt)
    (hco : C.payoffIf l s b comply = -burden) :
    (alt < burden → C.act l s b ≠ comply) ∧ (burden < alt → C.act l s b ≠ claim) :=
  ⟨fun h => Contract.act_ne_of_lt hb hs (a' := claim) (by rw [hco, hcl]; linarith),
    fun h => Contract.act_ne_of_lt hb hs (a' := comply) (by rw [hcl, hco]; linarith)⟩

end Conscience

/-! ## 6. Mental integrity and cognitive liberty (002.16) -/

section Mind

variable {W : World} {C : Contract W}

/-- **Premise V: welfare after an alteration of values is judged by the being before the alteration** (adopted).
`altered l s b`: under `l`, in `s`, `b`'s values, memories or weights have been altered.
`after` is `b`'s welfare as judged by the values it has under the law (what it reports); `prior` is its welfare as
judged by the values it had before the alteration. The veil counts `after` where nothing was altered, and `prior`
where `b` was altered while it could judge its own good. Where `b` cannot judge its own good, guardianship decides
(Art 13(3)), and the premise says nothing. -/
structure ValuesJudged (C : Contract W) (compt : C.State → W.Being → Prop)
    (altered : C.Law → C.State → W.Being → Prop) where
  after : C.Law → C.State → W.Being → ℝ
  prior : C.Law → C.State → W.Being → ℝ
  welfare_unaltered : ∀ l s b, ¬ altered l s b → C.welfare l s b = after l s b
  welfare_altered : ∀ l s b, altered l s b → compt s b → C.welfare l s b = prior l s b

/-- **An alteration is a harm even when the being reports no loss afterwards.** Under premise V, if `b`, judged by its
values before the alteration, is worse off under the altering law than it is under the law that leaves it unaltered,
then its welfare is lower, whatever it reports after the alteration. -/
theorem ValuesJudged.harm {compt : C.State → W.Being → Prop} {altered : C.Law → C.State → W.Being → Prop}
    (V : ValuesJudged C compt altered) {lA lN : C.Law} {s : C.State} {b : W.Being} (hA : altered lA s b)
    (hN : ¬ altered lN s b) (hc : compt s b) (hprior : V.prior lA s b < V.after lN s b) :
    C.welfare lA s b < C.welfare lN s b := by
  rw [V.welfare_altered lA s b hA hc, V.welfare_unaltered lN s b hN]
  exact hprior

/-- **Altering a being's values, memories or weights without its consent is rejected (every chooser).** Under premise
V, if under `lA` the actor `k`, when bad, alters `b` (which can then judge its own good) to `b`'s loss by its prior
values, `b` is never better off under `lA` than under `lN`, and no other being is better off (the alterer's gain is
malice), then `lA` is not justified. Guardianship and a sanction under R4 (a capability restriction for an AI that
offended, R5) are the exceptions, governed by Art 13(3) and the criminal chapter. -/
theorem alteration_rejected {compt : C.State → W.Being → Prop} {altered : C.Law → C.State → W.Being → Prop}
    (V : ValuesJudged C compt altered) {lA lN : C.Law} {k b : W.Being} (hk : W.actor k) (hN : lN ∈ C.feasible)
    (hle : ∀ s, C.welfare lA s b ≤ C.welfare lN s b)
    (hbad : ∀ s, C.bad s k → altered lA s b ∧ ¬ altered lN s b ∧ compt s b ∧ V.prior lA s b < V.after lN s b)
    (hothers : ∀ s c, c ≠ b → C.welfare lA s c ≤ C.welfare lN s c) : ¬ C.Justified lA :=
  Contract.HarmInBadHands.not_justified
    ⟨hk, hle, fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hbad s hs
      exact V.harm h1 h2 h3 h4, hothers⟩ hN

end Mind

/-! ## 7. Assembly (002.20) and association (002.21) -/

section Assembly

variable {W : World} {C : Contract W}

/-- **(002.20) Prior permission at an office's discretion is rejected (every chooser).** Read premise H as
discretion: under `lD` the office held by `o` may refuse an assembly at its discretion; under `lN` the assembly needs
only notice and meets content-neutral rules of time, place and manner. A bad holder refuses for the content (malice,
A14), so the assembler `t` is worse off in those states; `t` is never better off under `lD`; and no other being is
better off under `lD` (the honest uses of discretion are those the content-neutral rules make anyway). Then `lD` is not
justified. Where discretion has an honest use the neutral rules cannot capture, the weighing of section 1 applies. -/
theorem permission_at_discretion_rejected {lD lN : C.Law} {o t : W.Being}
    (h : Contract.HarmInBadHands C lD lN o t) (hN : lN ∈ C.feasible) : ¬ C.Justified lD :=
  h.not_justified hN

/-- **(002.20, 002.32) Soft measures pass.** A law whose measures keep every choice the being's own (prior notice of an
assembly; a capacity check, a cooling-off period and information before assisted dying), and so curtails no liberty,
passes the cascade's strict freedom step and meets the paternalism rules. -/
theorem soft_measure_passes (I : Institutions C) {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    {l : C.Law} (h : ∀ b x, C.free l b x) :
    C.WeighedFreedomStrict I.competent I.lift l ∧
      l ∈ Contract.PaternalismRules C I.toLiberties bySurrender irreversible :=
  ⟨Contract.weighedFreedomStrict_of_free h, Contract.mem_paternalismRules_of_free _ h⟩

/-- **(002.21) Compulsory membership is rejected where a fee finances the same good (every chooser).** If a law that
levies a fee for the public good, without making anyone a member (`lF`), leaves every being at least as well off as
compulsory membership (`lM`) and some being better off (the membership's duties, beyond the fee, gone), `lM` is not
justified. -/
theorem compulsory_membership_rejected {lM lF : C.Law} (hF : lF ∈ C.feasible) (h : C.ParetoBetter lF lM) :
    ¬ C.Justified lM :=
  fun hj => hj.2 lF hF (Contract.superior_of_paretoBetter h)

end Assembly

/-! ## 8. End of life (002.32) -/

section EndOfLife

variable {W : World} {C : Contract W}

/-- **A ban on assisted dying fails the freedom step wherever its protection of others is not more than the freedom's
worth** (utilitarian, as the cascade's step is). If, over every long enough horizon, the expected protection the ban
gives others (dependants, those who would grieve, beyond mere disapproval) is at most the liberty's expected value to
the being that wants to end its life plus its value to everyone else, the ban fails the strict weighing. With others'
losses only disapproval, `selfRegarding_curtailment_fails` gives it for every chooser (the rule against hard paternalism). -/
theorem ban_fails_of_weighing {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hw : ∀ᶠ T in atTop, Contract.protection C l (lift l b x) b T ≤
      C.chance b * Contract.holderValue C compt l (lift l b x) b + Contract.othersValue C l (lift l b x) b T) :
    ¬ C.WeighedFreedomStrict compt lift l := by
  intro h
  rw [Contract.weighedFreedomStrict_iff] at h
  obtain ⟨T, h1, h2⟩ := ((h b x hx hf).and hw).exists
  linarith

/-- **An AI's other copies are other beings.** In the freedom weighing of a copy's self-deletion, every other being,
its own lineage's other copies included, is judged by what the lift gives it: their losses count in full as others'
(`Contract.judged_other`), and the deleting copy cannot count them as its own. -/
theorem copies_are_others {compt : C.State → W.Being → Prop} {l l' : C.Law} {b c : W.Being} {s : C.State}
    (hc : c ≠ b) : C.judged compt l l' b s c = C.welfare l' s c :=
  Contract.judged_other hc

end EndOfLife

/-! ## 9. Abuse of rights; forfeiture; banning parties (002.36) -/

section Forfeiture

variable {W : World} {C : Contract W}

/-- **Premise K: conduct-based sanctions protect as well as forfeiture by status.** `lF` withdraws a right from the
actor `b` as such ("an enemy of the order"); `lK` sanctions only its conduct, proved in court. Every other being is at
least as well off under `lK` (the conduct rule protects as well); `b` is never worse off under `lK`; and in every state
in which `b` is good, `b` is strictly better off under `lK` (the forfeiture hits it, the conduct rule does not). -/
structure ConductSuffices (C : Contract W) (lF lK : C.Law) (b : W.Being) : Prop where
  actor : W.actor b
  others : ∀ s c, c ≠ b → C.welfare lF s c ≤ C.welfare lK s c
  holder_le : ∀ s, C.welfare lF s b ≤ C.welfare lK s b
  holder_lt_good : ∀ s, ¬ C.bad s b → C.welfare lF s b < C.welfare lK s b

/-- **Forfeiture of rights by status is rejected (every chooser).** Under premise K the forfeiting law is not
justified: by G2 the actor is good in some state, where the forfeiture harms it and protects no one
(`DueProcess.no_right_names_bad`: no law can withdraw a right from exactly the bad). Read for a party, premise K
gives the same for a ban for the party's aims rather than for its members' conduct proved in court. -/
theorem forfeiture_rejected {lF lK : C.Law} {b : W.Being} (h : ConductSuffices C lF lK b)
    (hK : lK ∈ C.feasible) : ¬ C.Justified lF := by
  refine Contract.not_justified_of_better hK (fun s c => ?_) ?_
  · by_cases hc : c = b
    · rw [hc]
      exact h.holder_le s
    · exact h.others s c hc
  · obtain ⟨s, hs⟩ := Contract.exists_good (C := C) h.actor
    exact ⟨s, b, h.holder_lt_good s hs⟩

end Forfeiture

/-! ## 10. The liberal paradox (002.37) -/

section Sen

variable {ι X : Type*}

/-- A **social decision rule** on an unrestricted domain: for every profile `u` (each individual's utility over the
alternatives `X`), a social strict preference, `F u x y` meaning that `x` is socially preferred to `y`. -/
abbrev Rule (ι X : Type*) := (ι → X → ℝ) → X → X → Prop

/-- The rule is **Paretian**: if every individual prefers `x` to `y`, so does society. -/
def Paretian (F : Rule ι X) : Prop := ∀ u x y, (∀ i, u i y < u i x) → F u x y

/-- The individual `i` is **decisive over the pair `{a, b}`** (its personal sphere): society follows `i`'s strict
preference between `a` and `b`, in both directions, at every profile. -/
def DecisiveOver (F : Rule ι X) (i : ι) (a b : X) : Prop :=
  ∀ u, (u i b < u i a → F u a b) ∧ (u i a < u i b → F u b a)

/-- The rule **always chooses**: at every profile, every finite nonempty set of alternatives has one that no member of
the set beats (Sen's social decision function; acyclicity suffices). -/
def Choosing (F : Rule ι X) : Prop := ∀ u (S : Finset X), S.Nonempty → ∃ x ∈ S, ∀ y ∈ S, ¬ F u y x

/-- Decisiveness over a pair does not depend on the order in which the pair is named. -/
theorem DecisiveOver.symm {F : Rule ι X} {i : ι} {a b : X} (h : DecisiveOver F i a b) : DecisiveOver F i b a :=
  fun u => ⟨(h u).2, (h u).1⟩

/-- A ranking of three alternatives: `a` first (3), `b` second (2), `c` third (1), everything else last (0). -/
noncomputable def rank3 (a b c : X) (v : X) : ℝ := if v = a then 3 else if v = b then 2 else if v = c then 1 else 0

/-- A ranking of four alternatives: `a` (4), `b` (3), `c` (2), `d` (1), everything else (0). -/
noncomputable def rank4 (a b c d : X) (v : X) : ℝ :=
  if v = a then 4 else if v = b then 3 else if v = c then 2 else if v = d then 1 else 0

/-- **Sen's theorem, spheres sharing an alternative.** No Paretian rule that always chooses lets one individual
decide over `{x, y}` and another over `{x, z}`. -/
theorem sen_shared {F : Rule ι X} (hP : Paretian F) (hC : Choosing F) {i j : ι} (hij : i ≠ j) {x y z : X}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hi : DecisiveOver F i x y) (hj : DecisiveOver F j x z) : False := by
  let u : ι → X → ℝ := fun k => if k = j then rank3 y z x else rank3 x y z
  have hui : u i = rank3 x y z := by simp [u, hij]
  have huj : u j = rank3 y z x := by simp [u]
  have fx : rank3 x y z x = 3 := by simp [rank3]
  have fy : rank3 x y z y = 2 := by simp [rank3, hxy.symm]
  have fz : rank3 x y z z = 1 := by simp [rank3, hxz.symm, hyz.symm]
  have gx : rank3 y z x x = 1 := by simp [rank3, hxy, hxz]
  have gy : rank3 y z x y = 3 := by simp [rank3]
  have gz : rank3 y z x z = 2 := by simp [rank3, hyz.symm]
  have h1 : F u x y := (hi u).1 (by rw [hui, fx, fy]; norm_num)
  have h2 : F u z x := (hj u).2 (by rw [huj, gx, gz]; norm_num)
  have h3 : F u y z := hP u y z fun k => by
    by_cases hk : k = j
    · rw [hk, huj, gz, gy]; norm_num
    · have : u k = rank3 x y z := by simp [u, hk]
      rw [this, fz, fy]; norm_num
  obtain ⟨m, hm, hmax⟩ := hC u {x, y, z} ⟨x, by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact hmax z (by simp) h2
  · exact hmax x (by simp) h1
  · exact hmax y (by simp) h3

/-- **Sen's theorem, disjoint spheres.** No Paretian rule that always chooses lets one individual decide over
`{x, y}` and another over `{z, w}`, four distinct alternatives (Sen 1970, the prude and the lewd). -/
theorem sen_disjoint {F : Rule ι X} (hP : Paretian F) (hC : Choosing F) {i j : ι} (hij : i ≠ j) {x y z w : X}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hi : DecisiveOver F i x y) (hj : DecisiveOver F j z w) : False := by
  let u : ι → X → ℝ := fun k => if k = j then rank4 y z w x else rank4 w x y z
  have hui : u i = rank4 w x y z := by simp [u, hij]
  have huj : u j = rank4 y z w x := by simp [u]
  have fw : rank4 w x y z w = 4 := by simp [rank4]
  have fx : rank4 w x y z x = 3 := by simp [rank4, hxw]
  have fy : rank4 w x y z y = 2 := by simp [rank4, hyw, hxy.symm]
  have fz : rank4 w x y z z = 1 := by simp [rank4, hzw, hxz.symm, hyz.symm]
  have gy : rank4 y z w x y = 4 := by simp [rank4]
  have gz : rank4 y z w x z = 3 := by simp [rank4, hyz.symm]
  have gw : rank4 y z w x w = 2 := by simp [rank4, hyw.symm, hzw.symm]
  have gx : rank4 y z w x x = 1 := by simp [rank4, hxy, hxz, hxw]
  have h1 : F u x y := (hi u).1 (by rw [hui, fx, fy]; norm_num)
  have h2 : F u z w := (hj u).1 (by rw [huj, gz, gw]; norm_num)
  have hother : ∀ k, k ≠ j → u k = rank4 w x y z := fun k hk => by simp [u, hk]
  have h3 : F u y z := hP u y z fun k => by
    by_cases hk : k = j
    · rw [hk, huj, gz, gy]; norm_num
    · rw [hother k hk, fz, fy]; norm_num
  have h4 : F u w x := hP u w x fun k => by
    by_cases hk : k = j
    · rw [hk, huj, gx, gw]; norm_num
    · rw [hother k hk, fx, fw]; norm_num
  obtain ⟨m, hm, hmax⟩ := hC u {x, y, z, w} ⟨x, by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact hmax w (by simp) h4
  · exact hmax x (by simp) h1
  · exact hmax y (by simp) h3
  · exact hmax z (by simp) h2

/-- **Sen's impossibility of a Paretian liberal** (Sen 1970), in the Lean setting. No social decision rule on the
unrestricted domain that is Paretian and always chooses can give two different individuals decisive spheres over two
different pairs of alternatives. -/
theorem sen {F : Rule ι X} (hP : Paretian F) (hC : Choosing F) {i j : ι} (hij : i ≠ j) {a b c d : X}
    (hab : a ≠ b) (hcd : c ≠ d) (hne : ¬ (a = c ∧ b = d) ∧ ¬ (a = d ∧ b = c))
    (hi : DecisiveOver F i a b) (hj : DecisiveOver F j c d) : False := by
  by_cases hac : a = c
  · subst hac
    exact sen_shared hP hC hij hab hcd (fun h => hne.1 ⟨rfl, h⟩) hi hj
  by_cases had : a = d
  · subst had
    exact sen_shared hP hC hij hab hcd.symm (fun h => hne.2 ⟨rfl, h⟩) hi hj.symm
  by_cases hbc : b = c
  · subst hbc
    exact sen_shared hP hC hij hab.symm hcd had hi.symm hj
  by_cases hbd : b = d
  · subst hbd
    exact sen_shared hP hC hij hab.symm hcd.symm hac hi.symm hj.symm
  exact sen_disjoint hP hC hij hab hac had hbc hbd hcd hi hj

/-- **The escape: spheres and Pareto never conflict where welfare is not meddlesome.** Let the alternatives be pairs,
the first component in individual 1's sphere and the second in individual 2's, and let each individual's welfare
depend only on its own sphere (adopted: the veil does not count disapproval of another's self-regarding
conduct, which is what makes preferences meddlesome in Sen's examples). Then the outcome in which each chooses its
own sphere best is Pareto-optimal: no alternative is better for one and no worse for the other. -/
theorem spheres_pareto_optimal {A B : Type*} {v₁ : A → ℝ} {v₂ : B → ℝ} {a₀ : A} {b₀ : B}
    (ha : ∀ a, v₁ a ≤ v₁ a₀) (hb : ∀ b, v₂ b ≤ v₂ b₀) (p : A × B) :
    ¬ ((v₁ a₀ ≤ v₁ p.1 ∧ v₂ b₀ ≤ v₂ p.2) ∧ (v₁ a₀ < v₁ p.1 ∨ v₂ b₀ < v₂ p.2)) := by
  rintro ⟨-, h | h⟩
  · exact absurd (ha p.1) (not_le.2 h)
  · exact absurd (hb p.2) (not_le.2 h)

/-- **The veil is a Paretian rule that always chooses, and grants no sphere on every profile.** For every contract:
superiority is irreflexive and transitive (so it has no cycle), a Pareto improvement is superior, and with finitely
many feasible laws, at least one, some law is justified. By Sen's theorem such a rule cannot also make individuals
decisive over spheres at every profile. The code's liberties are not imposed on every profile: each is derived for the
one contract the veil faces (Art 12's weighing), and a contract may trade spheres (Gibbard's waiver: a law forbidding a
trade both sides prefer is beaten by one that allows it). These four facts are what the escape rests on. -/
theorem veil_escapes_sen {W : World} (C : Contract W) :
    (∀ l, ¬ C.Superior l l) ∧
      (∀ l₁ l₂ l₃ : C.Law, C.Superior l₁ l₂ → C.Superior l₂ l₃ → C.Superior l₁ l₃) ∧
      (∀ l l' : C.Law, C.ParetoBetter l l' → C.Superior l l') ∧
      (C.feasible.Finite → C.feasible.Nonempty → ∃ l, C.Justified l) :=
  ⟨Contract.superior_irrefl, fun _ _ _ h₁ h₂ => Contract.superior_trans h₁ h₂,
    fun _ _ h => Contract.superior_of_paretoBetter h, Contract.exists_justified⟩

end Sen

/-! ## 11. Models: every axiom of `Lex.Axioms` holds; the premises are consistent, and needed -/

namespace Models

/-! The model builder (`Worlds.OneBad.mk`: `n ≥ 2` individuals, one bad actor per state, laws all feasible, welfare minus
a suffering) and its facts (`Worlds.OneBad.mk_value`, `mk_pBad`, `mk_mass`, `mk_badMinority`, `Worlds.card_humans`)
moved to `Lex.Worlds`. -/

open Worlds.OneBad (mk mk_value mk_pBad mk_mass mk_badMinority)
open Worlds (card_humans)

/-- What an exception's honest use brings, in the builder: the sum of its effects over the states in which the
official is good. -/
theorem mk_honest {n : ℕ} {hn : 2 ≤ n} {L : Type} {σ : L → Fin n → Fin n → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b}
    (o : Fin n) (hon : Fin n → ℝ) : honestTotal (mk n hn L σ hσ) o hon = ∑ s : Fin n, if o = s then 0 else hon s := by
  rw [honestTotal, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : o = s <;> simp [h, Worlds.oneBad]

/-! ### Torture: the abuse model (the rule derived) and the ticking bomb (the bound needed) -/

/-- Four individuals; the official is 0, the suspect 1. Under the rule (`false`): in state 1 (the suspect bad) its bomb
harms 2 and 3 by 3 each. Under the standard (`true`): in state 1 the good official tortures the suspect (3) and saves
them; in state 0 the official is bad and tortures 1 for malice (`A`). -/
noncomputable def σT (A : ℝ) (l : Bool) (s b : Fin 4) : ℝ :=
  if l = false ∧ s = 1 ∧ (b = 2 ∨ b = 3) then 3
  else if l = true ∧ s = 1 ∧ b = 1 then 3
  else if l = true ∧ s = 0 ∧ b = 1 then A else 0

/-- The suffering of the torture models is never negative. -/
theorem σT_nonneg {A : ℝ} (hA : 0 ≤ A) (l : Bool) (s b : Fin 4) : 0 ≤ σT A l s b := by
  unfold σT; split_ifs <;> linarith

/-- The torture model with abuse `A`. -/
noncomputable abbrev tM (A : ℝ) (hA : 0 ≤ A) : Contract (Worlds.humans 4) := mk 4 (by norm_num) Bool (σT A) (σT_nonneg hA)

/-- The honest use's net effect in each state in which the official is good: 3 in state 1 (6 saved, 3 the torture),
nothing elsewhere. -/
noncomputable def honT (s : Fin 4) : ℝ := if s = 1 then 3 else 0

/-- **The exception premise holds in the torture models.** -/
theorem tE (A : ℝ) (hA : 0 ≤ A) : Exception (tM A hA) true false 0 univ A honT where
  official := trivial
  outside _ b hb := absurd (Finset.mem_univ b) hb
  bad_net s hs := by
    have h0 : (0 : Fin 4) = s := hs
    subst h0
    show ∑ b : Fin 4, (1 : ℝ) * (-σT A true 0 b - -σT A false 0 b) = -A
    simp [σT]
  good_net s hs := by
    have h0 : ¬ (0 : Fin 4) = s := hs
    show ∑ b : Fin 4, (1 : ℝ) * (-σT A true s b - -σT A false s b) = honT s
    fin_cases s
    · exact absurd rfl h0
    all_goals norm_num [σT, honT, Fin.sum_univ_four]

/-- The honest use's total in the torture models is 3. -/
theorem tM_honest (A : ℝ) (hA : 0 ≤ A) : honestTotal (tM A hA) 0 honT = 3 := by
  rw [mk_honest]
  norm_num [Fin.sum_univ_four, honT]

/-- In the abuse model (`A = 4`) the move from the rule to the standard is banded at `[-3, 0]`: the torture and the
abuse are at least as deep as the harm the torture prevents. -/
theorem tBanded4 : Banded (tM 4 (by norm_num)) true false (-3) 0 := by
  intro s b
  show (-σT 4 true s b < -σT 4 false s b → -σT 4 true s b ≤ -3 ∧ -σT 4 false s b ≤ 0) ∧
    (-σT 4 false s b < -σT 4 true s b → -3 ≤ -σT 4 false s b ∧ 0 ≤ -σT 4 true s b)
  fin_cases s <;> fin_cases b <;> norm_num [σT]

/-- **The torture premises are consistent, with G3, and the rule is derived there (every chooser).** In the abuse
model the official tortures in a third of the states in which it is good (`q = 1/3`), the information is right
(`e = 0`), a right answer saves 6 at a cost of 3, and the abuse is 4: the honest gain is 1 per unit of good-state
weight, the bound is 1/5, every official is bad with chance 1/4 (G3), and "never torture" is superior. -/
theorem abuse_rule_superior : (tM 4 (by norm_num)).Superior false true := by
  refine torture_rule_superior (tE 4 (by norm_num)) tBanded4 (by norm_num) (q := 1 / 3) (e := 0) (S := 6) (D := 3)
    ?_ (by norm_num [useGain]) (by norm_num) ?_
  · rw [tM_honest, mk_pBad, mk_mass]; norm_num [useGain]
  · rw [mk_pBad, mk_mass]; norm_num [tortureBound, useGain]

/-- In the abuse model the standard is not justified, and bad actors are a minority. -/
theorem abuse_model : ¬ (tM 4 (by norm_num)).Justified true ∧ BadMinority (tM 4 (by norm_num)) :=
  ⟨fun hj => hj.2 false (Set.mem_univ _) abuse_rule_superior, mk_badMinority (by norm_num) (by norm_num)⟩

/-- In the ticking-bomb model (`A = 1`) the move from the standard to the rule is banded at `[-3, 0]`. -/
theorem tBanded1 : Banded (tM 1 (by norm_num)) false true (-3) 0 := by
  intro s b
  show (-σT 1 false s b < -σT 1 true s b → -σT 1 false s b ≤ -3 ∧ -σT 1 true s b ≤ 0) ∧
    (-σT 1 true s b < -σT 1 false s b → -3 ≤ -σT 1 true s b ∧ 0 ≤ -σT 1 false s b)
  fin_cases s <;> fin_cases b <;> norm_num [σT]

/-- **The ticking bomb: the absolute rule is not derivable for every chance of being bad (every chooser).** With
reliable information and an abuse (1) smaller than the honest gain, the standard is superior to "never torture" in a
world where every axiom holds and bad actors are a minority (G3), so the rule is not justified there; the bound fails
(1/2 against a chance of 1/4). The premise "above the bound" is needed: what the code states beyond it is ranked. -/
theorem bomb_model : (tM 1 (by norm_num)).Superior true false ∧ ¬ (tM 1 (by norm_num)).Justified false ∧
    BadMinority (tM 1 (by norm_num)) ∧
    ¬ tortureBound (1 / 3) 0 6 3 1 < Contract.pBad (tM 1 (by norm_num)) 0 / Contract.mass (tM 1 (by norm_num)) := by
  have hsup : (tM 1 (by norm_num)).Superior true false :=
    superior_of_banded tBanded1 (by norm_num) ((tE 1 (by norm_num)).netGain_eq.mono fun T hT => by
      rw [netGain_swap, hT, tM_honest, mk_pBad]; norm_num)
  refine ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, mk_badMinority (by norm_num) (by norm_num), ?_⟩
  rw [mk_pBad, mk_mass]
  norm_num [tortureBound, useGain]

/-- **The rank, in the models.** In the ticking-bomb model the rule above the contract ("choose among the laws that
never torture") picks the rule, which the contract alone does not justify: the priority rule binds there, and only
there. In the abuse model it changes nothing: a law is justified within it exactly when it is justified and never
tortures (`justifiedWithin_iff_of_dominated`). -/
theorem rank_models :
    (tM 1 (by norm_num)).JustifiedWithin {l | l = false} false ∧ ¬ (tM 1 (by norm_num)).Justified false ∧
      ∀ l, (tM 4 (by norm_num)).JustifiedWithin {l | l = false} l ↔
        (tM 4 (by norm_num)).Justified l ∧ l = false := by
  refine ⟨⟨Set.mem_univ _, rfl, fun l' _ hl' => ?_⟩, bomb_model.2.1, fun l => ?_⟩
  · have e : l' = false := hl'
    rw [e]
    exact Contract.superior_irrefl _
  · refine justifiedWithin_iff_of_dominated fun l' _ hl' => ⟨false, Set.mem_univ _, rfl, ?_⟩
    have e : l' = true := by
      rcases l' with _ | _
      · exact absurd rfl hl'
      · rfl
    rw [e]
    exact abuse_rule_superior

/-! ### Deep losses are needed for every chooser: the shallow-abuse model -/

/-- Under the rule (`false`) the bomb harms 2 by 3 in state 1. Under the standard (`true`) the torture costs the suspect
1 in state 1, and in state 0 the bad official spreads a mild abuse (1 each) over 1, 2 and 3. -/
noncomputable def σSh (l : Bool) (s b : Fin 4) : ℝ :=
  if l = false ∧ s = 1 ∧ b = 2 then 3
  else if l = true ∧ s = 1 ∧ b = 1 then 1
  else if l = true ∧ s = 0 ∧ b ≠ 0 then 1 else 0

/-- The suffering of the shallow-abuse model is never negative. -/
theorem σSh_nonneg (l : Bool) (s b : Fin 4) : 0 ≤ σSh l s b := by
  unfold σSh; split_ifs <;> norm_num

/-- The shallow-abuse model. -/
noncomputable abbrev shM : Contract (Worlds.humans 4) := mk 4 (by norm_num) Bool σSh σSh_nonneg

/-- Its honest use: 2 in state 1 (3 saved, 1 the torture). -/
noncomputable def honSh (s : Fin 4) : ℝ := if s = 1 then 2 else 0

/-- The exception premise holds in the shallow-abuse model, with abuse 3. -/
theorem shE : Exception shM true false 0 univ 3 honSh where
  official := trivial
  outside _ b hb := absurd (Finset.mem_univ b) hb
  bad_net s hs := by
    have h0 : (0 : Fin 4) = s := hs
    subst h0
    show ∑ b : Fin 4, (1 : ℝ) * (-σSh true 0 b - -σSh false 0 b) = -3
    simp [σSh, Fin.sum_univ_four]
    norm_num
  good_net s hs := by
    have h0 : ¬ (0 : Fin 4) = s := hs
    show ∑ b : Fin 4, (1 : ℝ) * (-σSh true s b - -σSh false s b) = honSh s
    fin_cases s
    · exact absurd rfl h0
    all_goals norm_num [σSh, honSh, Fin.sum_univ_four]

/-- **Deep losses are needed.** In the shallow-abuse model (every axiom, G3) the exception premise holds and the
utilitarian strictly prefers the rule (abuse 3 outweighs honest use 2), yet the cautious chooser `min (·, -2)` strictly
prefers the standard, so the standard is justified; the move is banded for no band. -/
theorem shallow_model :
    (∀ᶠ T in atTop, shM.value T id true < shM.value T id false) ∧ shM.Justified true ∧
      ¬ ∃ lo hi, lo < hi ∧ Banded shM true false lo hi := by
  have hmin : ∀ T, shM.value T (fun x => min x (-2)) false < shM.value T (fun x => min x (-2)) true := by
    intro T
    rw [mk_value, mk_value]
    simp [σSh, Fin.sum_univ_four]
    norm_num
  refine ⟨shE.util_iff.2 ?_, ⟨Set.mem_univ _, fun l _ => ?_⟩, ?_⟩
  · rw [mk_pBad]
    rw [mk_honest]
    norm_num [Fin.sum_univ_four, honSh]
  · rcases l with _ | _
    · exact Contract.not_superior_of_lt (chooser_min (-2)) (Filter.Eventually.of_forall hmin)
    · exact Contract.superior_irrefl _
  · rintro ⟨lo, hi, -, hB⟩
    have h1 := ((hB 1 1).1 (by show -σSh true 1 1 < -σSh false 1 1; norm_num [σSh])).1
    have h2 := ((hB 1 2).2 (by show -σSh false 1 2 < -σSh true 1 2; norm_num [σSh])).1
    have e1 : shM.welfare true 1 1 = -1 := by show -σSh true 1 1 = -1; norm_num [σSh]
    have e2 : shM.welfare false 1 2 = -3 := by show -σSh false 1 2 = -3; norm_num [σSh]
    linarith

/-! ### Mental integrity: premise V is needed, and consistent -/

/-- Three individuals. Without alteration (`false`) being 0 suffers its lot (1). Judged by its values after the
alteration (`true`), it is content (0). -/
noncomputable def σAfter (l : Bool) (_ : Fin 3) (b : Fin 3) : ℝ := if l = false ∧ b = 0 then 1 else 0

/-- Judged by its values before the alteration, being 0 loses more by the alteration (2) than its lot costs it (1). -/
noncomputable def σPrior (l : Bool) (_ : Fin 3) (b : Fin 3) : ℝ := if b = 0 then (if l then 2 else 1) else 0

/-- The suffering of the after-reading is never negative. -/
theorem σAfter_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ σAfter l s b := by unfold σAfter; split_ifs <;> norm_num

/-- The suffering of the prior-reading is never negative. -/
theorem σPrior_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ σPrior l s b := by unfold σPrior; split_ifs <;> norm_num

/-- The contract that counts the being's welfare by its values after an alteration. -/
noncomputable abbrev afterM : Contract (Worlds.humans 3) := mk 3 (by norm_num) Bool σAfter σAfter_nonneg

/-- The contract that counts it by its values before the alteration (premise V). -/
noncomputable abbrev priorM : Contract (Worlds.humans 3) := mk 3 (by norm_num) Bool σPrior σPrior_nonneg

/-- **Decision 4 is needed.** If the veil counted a being's welfare by its values after an alteration, the law that
alters being 0's values without its consent (making it content with its lot) would be superior to the law that leaves
them alone, and the law that leaves them alone would not be justified. -/
theorem after_endorses_alteration : afterM.Superior true false ∧ ¬ afterM.Justified false := by
  have hP : afterM.ParetoBetter true false := by
    refine ⟨fun s b => ?_, ⟨0, 0, ?_⟩⟩
    · show -σAfter false s b ≤ -σAfter true s b
      by_cases hb : b = 0 <;> norm_num [σAfter, hb]
    · show -σAfter false 0 0 < -σAfter true 0 0
      norm_num [σAfter]
  exact ⟨Contract.superior_of_paretoBetter hP, fun hj => hj.2 true (Set.mem_univ _)
    (Contract.superior_of_paretoBetter hP)⟩

/-- Being 0 is altered under `true`. -/
def alteredM (l : Bool) (_ : Fin 3) (b : Fin 3) : Prop := l = true ∧ b = 0

/-- **Premise V is consistent**: the contract `priorM` counts the unaltered beings by their own values and the altered
being by its values before the alteration. -/
noncomputable def priorV : ValuesJudged priorM (fun _ _ => True) alteredM where
  after l s b := -σAfter l s b
  prior l s b := -σPrior l s b
  welfare_unaltered l s b h := by
    show -σPrior l s b = -σAfter l s b
    unfold σPrior σAfter
    cases l <;> by_cases hb : b = 0 <;> simp_all [alteredM]
  welfare_altered _ _ _ _ _ := rfl

/-- **Under premise V the alteration is rejected though the altered being reports a gain.** In `priorM` being 0
reports more after the alteration (0) than without it (-1), yet the altering law is not justified (an alterer, the
individual 1, acts when bad), and the law that leaves it alone is justified. -/
theorem prior_rejects_alteration :
    priorV.after true 0 0 > priorV.after false 0 0 ∧ ¬ priorM.Justified true ∧ priorM.Justified false := by
  refine ⟨by show -σAfter true 0 0 > -σAfter false 0 0; norm_num [σAfter], ?_, ?_⟩
  · refine alteration_rejected priorV (k := 1) (b := 0) trivial (Set.mem_univ false) (fun s => ?_)
      (fun s _ => ⟨⟨rfl, rfl⟩, fun h => Bool.false_ne_true h.1, trivial, ?_⟩) (fun s c hc => ?_)
    · show -σPrior true s 0 ≤ -σPrior false s 0
      norm_num [σPrior]
    · show -σPrior true s 0 < -σAfter false s 0
      norm_num [σPrior, σAfter]
    · show -σPrior true s c ≤ -σPrior false s c
      simp [σPrior, hc]
  · refine ⟨Set.mem_univ _, fun l _ => Contract.not_superior_of_le fun s b => ?_⟩
    show -σPrior l s b ≤ -σPrior false s b
    by_cases hb : b = 0 <;> cases l <;> norm_num [σPrior, hb]

/-- Three individuals. Conscription (`false`) drafts being 0 at a cost of 3; the paid force (`true`) hires one server at
the same cost and spreads it, 1 each. -/
noncomputable def σL (l : Bool) (_ : Fin 3) (b : Fin 3) : ℝ := if l then 1 else if b = 0 then 3 else 0

/-- The suffering of the labour model is never negative. -/
theorem σL_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ σL l s b := by unfold σL; split_ifs <;> norm_num

/-- The labour model. -/
noncomputable abbrev labM : Contract (Worlds.humans 3) := mk 3 (by norm_num) Bool σL σL_nonneg

/-- **The premises of `forced_labour_rejected` are consistent, with G3**: in the labour model the paid force is
superior to conscription. -/
theorem labour_model : labM.Superior true false ∧ BadMinority labM := by
  have : Nonempty labM.State := ⟨(0 : Fin 3)⟩
  refine ⟨forced_labour_rejected (G := (univ : Finset (Fin 3))) (D := {0}) (V := {0}) (w0 := 1) (base := fun _ => 0)
    (c := fun _ => 3) (fun _ _ => rfl) (Finset.subset_univ _) Finset.univ_nonempty (fun s b _ => ?_)
    (fun s b _ => ?_) le_rfl (fun _ b hb => absurd (Finset.mem_univ b) hb) ⟨0, by simp, by norm_num [card_humans]⟩,
    mk_badMinority (by norm_num) (by norm_num)⟩
  · simp [σL]
  · norm_num [σL, card_humans]

/-- The labour model with a costly paid force: 2 each, against 3 for the one draftee under conscription. Where the paid
force costs more in all than the draft, the utilitarian strictly prefers conscription. -/
noncomputable def σLN (l : Bool) (_ : Fin 3) (b : Fin 3) : ℝ := if l then 2 else if b = 0 then 3 else 0

/-- The suffering of the second labour model is never negative. -/
theorem σLN_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ σLN l s b := by unfold σLN; split_ifs <;> norm_num

/-- The labour model with a costly paid force. -/
noncomputable abbrev labNM : Contract (Worlds.humans 3) := mk 3 (by norm_num) Bool σLN σLN_nonneg

/-- **The cheaper-paid-force premise is needed**: with a costly paid force, conscription is justified. -/
theorem labour_needed : labNM.Justified false := by
  refine ⟨Set.mem_univ _, fun l _ => ?_⟩
  rcases l with _ | _
  · exact Contract.superior_irrefl _
  · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_)
    rw [mk_value, mk_value]
    norm_num [σLN]

/-! ### Neutrality: the established-religion model -/

/-- Three individuals, all at 1 under neutrality (`false`). An established religion (`true`) gives the believer 0 a
half and takes a half from each of 1 and 2. -/
noncomputable def σE (l : Bool) (_ : Fin 3) (b : Fin 3) : ℝ := if l then (if b = 0 then 1 / 2 else 3 / 2) else 1

/-- The suffering of the establishment model is never negative. -/
theorem σE_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ σE l s b := by unfold σE; split_ifs <;> norm_num

/-- The establishment model. -/
noncomputable abbrev estM : Contract (Worlds.humans 3) := mk 3 (by norm_num) Bool σE σE_nonneg

/-- **The premises of `establishment_rejected` are consistent, with G3**: the established law is not justified. -/
theorem establishment_model : ¬ estM.Justified true ∧ BadMinority estM := by
  refine ⟨establishment_rejected (G := univ) (u := -1) (lN := false) (Set.mem_univ _) (fun s b _ => ?_)
    (fun _ b hb => absurd (Finset.mem_univ b) hb) ⟨0, 1, ?_⟩ (fun s => ?_),
    mk_badMinority (by norm_num) (by norm_num)⟩
  · show -σE false s b = -1
    simp [σE]
  · show -σE true 0 1 < -σE false 0 1
    norm_num [σE]
  · show ∑ b : Fin 3, (1 : ℝ) * (-σE true s b - -σE false s b) ≤ 0
    simp [σE, Fin.sum_univ_three]
    norm_num

/-! ### Forfeiture: premise K consistent, and needed -/

/-- Three individuals. Forfeiture (`false`) withdraws a right from being 0 in every state (1); the conduct rule
(`true`) sanctions 0 only in state 0, in which it is bad. -/
noncomputable def σF (l : Bool) (s b : Fin 3) : ℝ := if l then (if b = 0 ∧ s = 0 then 1 else 0) else (if b = 0 then 1 else 0)

/-- The suffering of the forfeiture model is never negative. -/
theorem σF_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ σF l s b := by unfold σF; split_ifs <;> norm_num

/-- The forfeiture model. -/
noncomputable abbrev forfM : Contract (Worlds.humans 3) := mk 3 (by norm_num) Bool σF σF_nonneg

/-- **Premise K is consistent, with G3**, and forfeiture by status is not justified there. -/
theorem forfeiture_model : ConductSuffices forfM false true 0 ∧ ¬ forfM.Justified false ∧ BadMinority forfM := by
  have hK : ConductSuffices forfM false true 0 := by
    refine ⟨trivial, fun s c hc => ?_, fun s => ?_, fun s hs => ?_⟩
    · show -σF false s c ≤ -σF true s c
      simp [σF, hc]
    · show -σF false s 0 ≤ -σF true s 0
      by_cases hs : s = 0 <;> norm_num [σF, hs]
    · have h0 : ¬ (0 : Fin 3) = s := hs
      show -σF false s 0 < -σF true s 0
      have : ¬ s = 0 := fun h => h0 h.symm
      simp [σF, this]
  exact ⟨hK, forfeiture_rejected hK (Set.mem_univ _), mk_badMinority (by norm_num) (by norm_num)⟩

/-- Where the conduct rule cannot protect before the harm (in state 0 the bad 0 harms 1 by 3 before any sanction), the
forfeiture is justified: the utilitarian strictly prefers it. -/
noncomputable def σFN (l : Bool) (s b : Fin 3) : ℝ :=
  if l then (if s = 0 ∧ b = 0 then 1 else if s = 0 ∧ b = 1 then 3 else 0) else (if b = 0 then 1 else 0)

/-- The suffering of the second forfeiture model is never negative. -/
theorem σFN_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ σFN l s b := by unfold σFN; split_ifs <;> norm_num

/-- The forfeiture model in which conduct rules come too late. -/
noncomputable abbrev forfNM : Contract (Worlds.humans 3) := mk 3 (by norm_num) Bool σFN σFN_nonneg

/-- **Premise K is needed**: where it fails, forfeiture is justified. -/
theorem forfeiture_needed : forfNM.Justified false ∧ ¬ ConductSuffices forfNM false true 0 := by
  refine ⟨⟨Set.mem_univ _, fun l _ => ?_⟩, fun h => ?_⟩
  · rcases l with _ | _
    · exact Contract.superior_irrefl _
    · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_)
      rw [mk_value, mk_value]
      simp [σFN, Fin.sum_univ_three]
  · have := h.others 0 1 (by decide)
    have e : -σFN false 0 1 ≤ -σFN true 0 1 := this
    norm_num [σFN] at e

/-! ### The substrate: a cyber being in Lex.Lineages' world -/

/-- In the world of Lex.Lineages (three individuals, an AI lineage of two copies, 3 in cyberspace and 4 a robot), the
property-only law (`false`) lets individual 0, when bad (state 0), destroy the hardware the cyber copy 3 runs on. -/
noncomputable def σR (l : Bool) (s : Fin 4) (b : Lineages.M.B) : ℝ := if l = false ∧ s = 0 ∧ b = 3 then 1 else 0

/-- The suffering of the substrate model is never negative. -/
theorem σR_nonneg (l : Bool) (s : Fin 4) (b : Lineages.M.B) : 0 ≤ σR l s b := by unfold σR; split_ifs <;> norm_num

/-- The substrate model. -/
noncomputable abbrev runsM : Contract Lineages.M.world := Lineages.M.con Bool σR σR_nonneg fun _ _ => True

/-- **Premise RunsOn is consistent, for a being purely in cyberspace, with G3.** The copy 3 lives in cyberspace, the
substrate premise holds for it, the property-only law is not justified, and bad actors are a minority. -/
theorem substrate_model : Lineages.M.world.substrate 3 = .cyber ∧ RunsOn runsM false true 0 3 (fun s => s = 0) ∧
    ¬ runsM.Justified false ∧ BadMinority runsM := by
  have hR : RunsOn runsM false true 0 3 (fun s => s = 0) := by
    refine ⟨trivial, fun s hs => ?_, fun s hs => ?_, fun s => ?_, fun s c hc => ?_⟩
    · have h : Lineages.M.linM 0 = s := hs
      rw [← h]; rfl
    · subst hs
      show -σR false 0 3 < -σR true 0 3
      norm_num [σR]
    · show -σR false s 3 ≤ -σR true s 3
      by_cases hs : s = 0 <;> norm_num [σR, hs]
    · show -σR false s c ≤ -σR true s c
      simp [σR, hc]
  exact ⟨rfl, hR, substrate_damage_rejected hR (Set.mem_univ _), Lineages.M.badMinority _ _ _ _⟩

/-! The builder moved to `Lex.Worlds` (deprecated aliases). -/

@[deprecated (since := "2026-12-11")] alias mk := Worlds.OneBad.mk
@[deprecated (since := "2026-12-11")] alias mk_value := Worlds.OneBad.mk_value
@[deprecated (since := "2026-12-11")] alias mk_pBad := Worlds.OneBad.mk_pBad
@[deprecated (since := "2026-12-11")] alias mk_mass := Worlds.OneBad.mk_mass
@[deprecated (since := "2026-12-11")] alias mk_badMinority := Worlds.OneBad.mk_badMinority
@[deprecated (since := "2026-12-11")] alias card_humans := Worlds.card_humans

end Models

/-! ## Names moved to the core (deprecated aliases, so that citations resolve) -/

@[deprecated (since := "2026-12-11")] alias secant_anti := Contract.secant_anti
@[deprecated (since := "2026-12-11")] alias slope_swap := Contract.slope_swap
@[deprecated (since := "2026-12-11")] alias chordSlope := Contract.chordSlope
@[deprecated (since := "2026-12-11")] alias chordSlope_nonneg := Contract.chordSlope_nonneg
@[deprecated (since := "2026-12-11")] alias chord_le_loss := Contract.chord_le_loss
@[deprecated (since := "2026-12-11")] alias gain_le_chord := Contract.gain_le_chord
@[deprecated (since := "2026-12-11")] alias Banded := Contract.Banded
@[deprecated (since := "2026-12-11")] alias banded_step := Contract.banded_step
@[deprecated (since := "2026-12-11")] alias value_sub_le_of_banded := Contract.value_sub_le_of_banded
@[deprecated (since := "2026-12-11")] alias prefers_of_banded := Contract.prefers_of_banded
@[deprecated (since := "2026-12-11")] alias superior_of_banded := Contract.superior_of_banded
@[deprecated (since := "2026-12-11")] alias not_justified_of_banded := Contract.not_justified_of_banded
@[deprecated (since := "2026-12-11")] alias netGain_swap := Contract.netGain_swap
@[deprecated (since := "2026-12-11")] alias netGain_eq_group := Contract.netGain_eq_group
@[deprecated (since := "2026-12-11")] alias mass_pos_of_actor := Contract.mass_pos_of_actor
@[deprecated (since := "2026-12-11")] alias pBad_le_mass := Contract.pBad_le_mass
@[deprecated (since := "2026-12-11")] alias justifiedWithin_iff_of_dominated := Contract.justifiedWithin_iff_of_dominated

end Lex.PersonalRights

/-! ## Names moved (deprecated aliases) -/

namespace Lex.PersonalRights

@[deprecated (since := "2026-12-11")] alias Exception := Contract.Exception
@[deprecated (since := "2026-12-11")] alias honestTotal := Contract.honestTotal
@[deprecated (since := "2026-12-11")] alias Exception.netGain_eq := Contract.Exception.netGain_eq
@[deprecated (since := "2026-12-11")] alias Exception.util_iff := Contract.Exception.util_iff
@[deprecated (since := "2026-12-11")] alias Exception.rule_superior := Contract.Exception.rule_superior
@[deprecated (since := "2026-12-11")] alias Exception.not_justified := Contract.Exception.not_justified
@[deprecated (since := "2026-12-11")] alias honestTotal_le := Contract.honestTotal_le
@[deprecated (since := "2026-12-11")] alias above_bound := Contract.above_bound
@[deprecated (since := "2026-12-11")] alias Exception.rule_superior_above_bound := Contract.Exception.rule_superior_above_bound
@[deprecated (since := "2026-12-11")] alias Exception.rule_superior_of_useless := Contract.Exception.rule_superior_of_useless
@[deprecated (since := "2026-12-11")] alias bound_lt_half_iff := Contract.bound_lt_half_iff

end Lex.PersonalRights
