/-
Lex.Bottlenecks: control of dangerous capabilities at bottlenecks. Chapter 5 (laws against market failures and
dangerous capabilities).

The paper "Enforcement at Bottlenecks under a Veil of Ignorance" (2026) derived the enforcement of AI safety at bottlenecks (advanced chips, large-scale compute) under a veil
of ignorance. This module derives that architecture from Lex's own premises: the veil (later generations included);
G (any actor may be bad, every actor with the same chance, indistinguishable ex ante, so a law cannot single out the
bad actors in advance); I (self-interest); the judgment-proof result of `Lex.Torts`; premises A and F of
`Lex.Catastrophe` (adopted for armed force and large-scale computation) and the per-share form of its T⁺; and
the freedom and paternalism rules (a curtailment must pass the cascade's ex ante weighing). It imports `Lex.Axioms`,
`Lex.Concentration` (premise X, `Exposure`, and its bridge `Exposure.value_eq`), `Lex.Catastrophe` (premises X′, A and
F, and its generational tools: section 4) and `Lex.Torts` (the judgment-proof result: section 2). What it uses from
`Lex.Checks` is restated (section 5): arithmetic forms of its results, not theorems there, so it is not imported.

**The model.** A capability gives honest users value; a bad actor (G) would misuse it for its malice (which the veil
does not count) at a harm `H` to others. A law either leaves the capability free and sanctions misuse after the fact
(liability), or controls it before use (licensing or verification at the points every use passes), or prohibits it.
Each such law gives every position a two-outcome lottery under an exposure (premise X: every position is equally
exposed to a misuse). Section 1 proves that the veil of `Lex.Axioms` ranks such laws exactly as choosers rank their
lotteries, also when the two laws have different exposures (`superior_iff₂`, `strict_iff₂`, `prefers_iff₂`). So every
result about lotteries below is a result about `Contract.Superior` and `Contract.Justified`.

**Derived.** Every increasing concave chooser (Rawls and Harsanyi at once) unless marked.

(a) Ex post liability against ex ante control.
* Deterrence (I, G). Liability takes at most `θ A` from a misuser (assets `A`, chance of collection `θ`), so no
  damages deter malice above `θ A` (`undeterred`, `deters_iff`). In the axioms a self-interested actor so placed does
  not abstain (`undeterred_acts`, from I1). Under premise M (malice at most the harm), liability deters every possible
  bad actor iff `H ≤ θ A`, that is iff the expected harm of a misuse is at most the expected recovery
  (`deters_all_iff`). After an irreversible catastrophe nothing is recovered (`unrecoverable`); over long horizons the
  harm the veil counts from it exceeds any recoverable sum (`catastrophe_exceeds`, premise F).
  `Lex.Torts.judgmentProof_more_risk` is imported.
* Ordinary capabilities (liability deters): liability is superior to control, and control is not justified
  (`ordinary_liability_superior`, `ordinary_control_rejected`; Pareto).
* Dangerous capabilities (liability cannot deter), one-shot hazard. Perfect control at cost `c`: if `c < p H` control
  is superior and liability not justified; if `c > H` control is not justified; in between the veil is silent, both
  are justified (`perfect_control`). Exactly: every chooser prefers control iff liability cannot deter and `c ≤ p H`
  (`boundary_iff`, `boundary`): **the boundary is where the expected harm exceeds what liability can recover, and
  control is then chosen when it costs less than the expected harm it prevents.** Leaky control (slip chance `p' < p`)
  with progressive cost is superior when `(1 - p') c < (p - p') H` (`leaky_control_superior`). With regressive cost
  the maximin chooser objects (`regressive_maximin_objects`); the result is then the utilitarian's only
  (`regressive_util_iff`).
* Recurring irreversible catastrophe (A, F): control is superior at any cost below the harm, `c < H`, however small
  the chance per generation (`control_superior_longrun`). Without A or F the one-shot threshold `c < p H` returns
  (`reversible_not_superior`).

(b) Why at bottlenecks.
* Generality (G): no provision fixed ex ante picks out the bad actors (`no_targeting`); a control that reaches every
  bad actor in every state reaches every actor (`general_of_reaches_bad`); every exemption leaks, with the same
  positive chance whoever is exempt (`exemption_leaks`).
* Cost and leaks: control at a bottleneck of `k ≤ n` points costs less than at the `n` users (`bottleneck_cheaper`)
  and, with the same budget and technology and no way around it, lets less misuse slip (`bottleneck_leaks_less`).
  Behind the veil the cheaper, less leaky control is superior (`bottleneck_superior`, from `superior_of_fosd`).
* Independent verifiers (`Lex.Checks` restated): a second verifier prevents `(p - q) H`; `p (1 - p) H` for an
  independently chosen holder, nothing for the same holder (`check_gain_indep`, `check_same_holder`,
  `check_gain_anti`). Behind the veil the law with two independent verifiers is superior when
  `(1 - π p²) c < π p (1 - p) H` (`verifier_superior`, progressive cost), and a check by the same holder is waste
  (`same_holder_superior`). At a bottleneck verification is worth it for more harms than at the users
  (`bottleneck_verifies_more`, `bottleneck_verifies_strictly_more`).
* The bottleneck must not itself be one holder (T⁺, per-share form: harm grows faster than the share): splitting it
  among more independent operators lowers the expected harm from bad operators (`split_operators`).

(c) Freedom and proportionality.
* Where verification detects every misuse at a cost below the capability's value, it is better than prohibition for
  every position, and prohibition is neither efficient nor justified (`verification_paretoBetter`,
  `prohibition_unnecessary`): P2's least restrictive means.
* Leaky verification beats prohibition for every chooser when a slipped misuse is no worse than losing the capability
  (`verification_every_chooser`). Otherwise the maximin chooser prefers prohibition (`prohibition_maximin`), and with
  only the two laws both are justified (`verification_prohibition_open`). The utilitarian prefers verification iff it
  detects misuse with chance at least `1 - (V - c) / (π H)` (`detects_enough_iff`).
* The cascade settles the open case. Its freedom step (step 2, after step 1, protection from suffering) is
  the ex ante weighing in its strict form, "in doubt, freedom" (`Contract.WeighedFreedomStrict`: a curtailment stands
  only if the protection of others strictly exceeds the freedom's value). A prohibition whose lift is verification
  fails it as soon as the utilitarian weakly prefers verification (`prohibition_fails_weighing_strict`; when it
  strictly prefers it, the prohibition fails the weak weighing too, `prohibition_fails_weighing`), and is then not in
  the cascade's admissible set whenever some law left by step 1 passes the freedom step (`not_mem_cascade`,
  `not_mem_cascade_strict`, `prohibition_out_of_cascade`, and at a tie `prohibition_out_of_cascade_of_le`). An
  ordinary control fails the freedom step in the same way (`ordinary_control_fails_weighing`,
  `ordinary_control_fails_weighing_strict`).
* A control superior to its absence is a proportionate measure in P2's derived form (`measure_kept`); an ordinary
  control is not (`measure_rejected`).

(d) Kind-blind.
* Exempting one actor and controlling another is worth exactly the same to every chooser as the reverse, whatever
  their kinds (`kind_rules_alike`, `kind_rules_not_superior`; G2's equal chance).
* The capability rule (control every holder of the capability) is superior to a kind rule when control is worth it,
  `c < p H` (`capability_rule_superior`). For the utilitarian a kind rule is never strictly better than both the
  capability rule and no control, under any correlation between actors (`kind_rule_util`). The best control set is
  drawn by capability alone (`best_by_capability`).

**Premises introduced** (each a hypothesis or a structure).
* X, `Lex.Concentration.Exposure` (reused, not new): every position equally exposed to a misuse. Holds in every model.
* M, malice at most the harm (`m ≤ H`, a hypothesis of `deters_all_iff`). Needed (`malice_bound_needed`).
* Progressive cost of leaky control: its cost is not also charged to the victims of a slipped misuse (the outcome
  `v - H`, not `v - c - H`, in `leaky_control_superior`, `verifier_superior` and section 6). Consistent (model P);
  needed for every chooser (model R: every other hypothesis holds, and liability stays justified).
* X′, A, F (`Lex.Catastrophe.Hazard`, `Lex.Catastrophe.Accumulates`, `Lex.Contract.Continues`, imported).
  Consistent (model E); A needed (model ER), F needed (model E1).
* T⁺ per-share (`h x / x` increasing; `split_operators`). Consistent (`quadratic_harm_tplus`); needed
  (`linear_harm_split`).
* Cost conditions (`c < p H`, `c < H`) are needed: model A at `c = 3/4` (both laws justified).

**Models** (section 8; every axiom of `Lex.Axioms` holds in each, with an individual and an AI in cyberspace in every
generation, each actor bad with chance one half): A (perfect control, cheap and dear), P and R (leaky control,
progressive and regressive cost), V (verification against prohibition), D (kind-blind), E, ER, E1 (generations).

**Not derivable, for every chooser.**
1. The middle bands, where the veil is silent: perfect control with `p H < c < H` (model A, dear); leaky control with
   regressive cost (model R); leaky verification against prohibition when a slipped misuse is worse than the loss of
   the capability (model V). In each, the cascade decides by its freedom step, the utilitarian weighing in its strict
   form (`prohibition_out_of_cascade_of_le`, `ordinary_control_fails_weighing_strict`): the freer law unless the
   expected protection strictly outweighs the freedom (a tie goes to freedom).
2. A kind rule against no control for non-utilitarian choosers (only `kind_rule_util`, utilitarian). Kind still can
   never be the ground: the mirror rule is always worth the same (`kind_rules_alike`).
3. How many operators a bottleneck should have, where they hold the capability: fewer points control more cheaply
   (`bottleneck_cheaper`), more operators concentrate less (`split_operators`); the number is the cap of
   `Lex.Concentration` and `Lex.Catastrophe` for the computational domain (its cautious end under A, F, T⁺).

**Suggested priority rule.** None above the veil. Below it, the existing cascade suffices; as a tie-break within it
(step 4, equal rights), controls attach to capabilities, never to kinds of being, and among justified controls prefer
verification of use at a bottleneck, by an independently chosen holder, to prohibition or to control of users. Reason:
each is what the derivations select wherever the veil decides (`verification_paretoBetter`, `bottleneck_superior`,
`verifier_superior`, `capability_rule_superior`), and it never overrides the veil.
-/
import Lex.Axioms
import Lex.Concentration
import Lex.Catastrophe
import Lex.Torts

open Finset

namespace Lex.Bottlenecks

open Concentration (lv)
open Contract (Continues)
open Catastrophe (Hazard Accumulates genW genW_nonneg sum_by_gen mass_genW)

/-! ## 1. Lotteries, and the bridge to the veil for laws with two outcomes -/

/-- A sure outcome is its own lottery. -/
theorem lv_same (φ : ℝ → ℝ) (p x : ℝ) : lv φ p x x = φ x := by
  unfold Concentration.lv; ring

/-- **Jensen for two outcomes.** A chooser values a lottery (`g` with chance `1 - p`, `w` with chance `p`) at most at
the value of any sure outcome `x` no lower than its mean. -/
theorem lv_le_sure {φ : ℝ → ℝ} (hφ : Chooser φ) {p g w x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : (1 - p) * g + p * w ≤ x) : lv φ p g w ≤ φ x := by
  have key := hφ.2.2 (Set.mem_univ g) (Set.mem_univ w) (sub_nonneg.2 hp1) hp0 (by ring)
  simp only [smul_eq_mul] at key
  unfold Concentration.lv
  exact key.trans (hφ.1 hx)

/-- **A smaller chance of the bad outcome is better** for every chooser who values the good outcome at least as much
as the bad one. -/
theorem lv_anti_p {φ : ℝ → ℝ} {p p' g w : ℝ} (hpp : p ≤ p') (hwg : φ w ≤ φ g) : lv φ p' g w ≤ lv φ p g w := by
  unfold Concentration.lv
  nlinarith [mul_nonneg (sub_nonneg.2 hpp) (sub_nonneg.2 hwg)]

/-- **The safer lottery, with different chances (every chooser).** If a lottery's two outcomes `a` and `b` (chances
`1 - p'` and `p'`) both lie between the bad and the good outcome (`u ≤ a, b ≤ v`) of another (chances `1 - p`, `p`),
and its mean is no lower, every chooser weakly prefers it. (A concave chooser lies above its chord.) -/
theorem lv_le_of_within₂ {φ : ℝ → ℝ} (hφ : Chooser φ) {p p' u v a b : ℝ} (hq0 : 0 ≤ p') (hq1 : p' ≤ 1) (ha : u ≤ a) (ha' : a ≤ v) (hb : u ≤ b) (hb' : b ≤ v)
    (hm : (1 - p) * v + p * u ≤ (1 - p') * a + p' * b) : lv φ p v u ≤ lv φ p' a b := by
  unfold Concentration.lv
  rcases eq_or_lt_of_le (ha.trans ha') with h | h
  · have h1 : a = u := le_antisymm (by rw [h]; exact ha') ha
    have h2 : b = u := le_antisymm (by rw [h]; exact hb') hb
    rw [h1, h2, ← h]
    linarith
  · have hd : 0 < v - u := sub_pos.2 h
    have ca := Contract.chord hφ.2 ha ha'
    have cb := Contract.chord hφ.2 hb hb'
    have hgm : φ u ≤ φ v := hφ.1 h.le
    have key : (v - u) * ((1 - p) * φ v + p * φ u) ≤ (v - u) * ((1 - p') * φ a + p' * φ b) := by
      nlinarith [mul_le_mul_of_nonneg_left ca (sub_nonneg.2 hq1), mul_le_mul_of_nonneg_left cb hq0,
        mul_nonneg (sub_nonneg.2 hgm) (sub_nonneg.2 hm)]
    exact le_of_mul_le_mul_left key hd

/-- **Jensen, weighted.** With weights `M - P` and `P` (`0 ≤ P ≤ M`, `M > 0`), a chooser values the outcomes `g` and
`w` at most at `M` times the value of a sure outcome `x` whose weight `M` times it is at least their weighted sum. -/
theorem weighted_le_sure {φ : ℝ → ℝ} (hφ : Chooser φ) {P M g w x : ℝ} (hP : 0 ≤ P) (hPM : P ≤ M) (hM : 0 < M)
    (hx : (M - P) * g + P * w ≤ M * x) : (M - P) * φ g + P * φ w ≤ M * φ x := by
  have hp0 : 0 ≤ P / M := div_nonneg hP hM.le
  have hp1 : P / M ≤ 1 := (div_le_one hM).2 hPM
  have hmean : (1 - P / M) * g + P / M * w ≤ x := by
    have e : (1 - P / M) * g + P / M * w = ((M - P) * g + P * w) / M := by field_simp
    rw [e, div_le_iff₀ hM]
    linarith
  have h := lv_le_sure hφ hp0 hp1 hmean
  unfold Concentration.lv at h
  have e : (M - P) * φ g + P * φ w = M * ((1 - P / M) * φ g + P / M * φ w) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h hM.le

section Bridge

variable {W : World} {C : Contract W}

/-- A law that gives every position `x` in every state gives the sure lottery `(x, x)` under any exposure. -/
theorem gives_sure (E : Concentration.Exposure C) {l : C.Law} {x : ℝ} (h : ∀ s b, C.welfare l s b = x) :
    E.Gives l x x :=
  fun s b => by rw [h s b, ite_self]

/-- A law gives `g`, or `w` where the exposure strikes, if its welfare does so state by state. -/
theorem gives_of (E : Concentration.Exposure C) {l : C.Law} {g w : ℝ}
    (h1 : ∀ s b, E.exposed s b → C.welfare l s b = w) (h0 : ∀ s b, ¬ E.exposed s b → C.welfare l s b = g) :
    E.Gives l g w := by
  intro s b
  by_cases hs : E.exposed s b
  · rw [ite_eq_left hs]; exact h1 s b hs
  · rw [ite_eq_right hs]; exact h0 s b hs

/-- **The bridge, for two exposures.** Let `l` give every position `g`, or `w` when it is exposed under `E`, and `l'`
give `g'`, or `w'` when exposed under `E'` (premise X of `Lex.Concentration` for each: every position has the same
chance of exposure). Every chooser behind the veil weakly prefers `l` to `l'` iff it weakly prefers `l`'s lottery. -/
theorem prefers_iff₂ (E E' : Concentration.Exposure C) {l l' : C.Law} {g w g' w' : ℝ} (hl : E.Gives l g w)
    (hl' : E'.Gives l' g' w') : C.Prefers l l' ↔ ∀ φ, Chooser φ → lv φ E'.p g' w' ≤ lv φ E.p g w := by
  constructor
  · intro h φ hφ
    obtain ⟨T, hT, hpos⟩ := ((h.apply φ hφ).and E.eventually_weight_pos).exists
    rw [E'.value_eq hl', E.value_eq hl] at hT
    exact le_of_mul_le_mul_left hT hpos
  · intro h
    exact Filter.Eventually.of_forall fun T φ hφ => by
      rw [E'.value_eq hl', E.value_eq hl]
      exact mul_le_mul_of_nonneg_left (h φ hφ) (Concentration.weight_nonneg C T)

/-- **The bridge, strictly.** A chooser strictly prefers `l` over every long enough horizon iff it strictly prefers
`l`'s lottery. -/
theorem strict_iff₂ (E E' : Concentration.Exposure C) {l l' : C.Law} {g w g' w' : ℝ} (hl : E.Gives l g w)
    (hl' : E'.Gives l' g' w') (φ : ℝ → ℝ) :
    (∀ᶠ T in Filter.atTop, C.value T φ l' < C.value T φ l) ↔ lv φ E'.p g' w' < lv φ E.p g w := by
  constructor
  · intro h
    obtain ⟨T, hT⟩ := h.exists
    rw [E'.value_eq hl', E.value_eq hl] at hT
    exact lt_of_mul_lt_mul_left hT (Concentration.weight_nonneg C T)
  · intro h
    filter_upwards [E.eventually_weight_pos] with T hT
    rw [E'.value_eq hl', E.value_eq hl]
    exact mul_lt_mul_of_pos_left h hT

/-- **Superiority under the veil is superiority of the lotteries**, for laws with two outcomes under two exposures. -/
theorem superior_iff₂ (E E' : Concentration.Exposure C) {l l' : C.Law} {g w g' w' : ℝ} (hl : E.Gives l g w)
    (hl' : E'.Gives l' g' w') :
    C.Superior l l' ↔ (∀ φ, Chooser φ → lv φ E'.p g' w' ≤ lv φ E.p g w) ∧
      ∃ φ, Chooser φ ∧ lv φ E'.p g' w' < lv φ E.p g w := by
  unfold Contract.Superior
  rw [prefers_iff₂ E E' hl hl']
  constructor
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨h1, φ, hφ, (strict_iff₂ E E' hl hl' φ).1 h2⟩
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨h1, φ, hφ, (strict_iff₂ E E' hl hl' φ).2 h2⟩

/-- If some chooser strictly prefers `l'`'s lottery to `l`'s, then `l` is not superior to `l'`. -/
theorem not_superior_of_lv_lt (E E' : Concentration.Exposure C) {l l' : C.Law} {g w g' w' : ℝ}
    (hl : E.Gives l g w) (hl' : E'.Gives l' g' w') {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : lv φ E.p g w < lv φ E'.p g' w') : ¬ C.Superior l l' := fun hs =>
  absurd (((superior_iff₂ E E' hl hl').1 hs).1 φ hφ) (not_le.2 h)

/-- **The veil's value of a common outcome.** If under `l` every being's welfare in a state is the same, `f s`, the
law's value to the chooser `φ` over the horizon `T` is the total chance of the horizon's positions times the expected
value of `f`. -/
theorem value_common {l : C.Law} {f : C.State → ℝ} (h : ∀ s b, C.welfare l s b = f s) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l = (∑ b ∈ W.upto T, C.chance b) * ∑ s ∈ C.states, C.prob s * φ (f s) := by
  unfold Contract.value
  simp only [h]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

end Bridge

/-! ## 2. Deterrence by liability (premises I and G; the judgment-proof result of `Lex.Torts`, imported) -/

/-- **What liability can take from a misuser**, in expectation: damages `D`, capped by its assets `A`, collected with
chance `θ` (the chance that the misuser is found, sued and the judgment enforced). -/
def recover (θ D A : ℝ) : ℝ := θ * min D A

/-- Liability never takes more than `θ` times the misuser's assets, whatever the damages. -/
theorem recover_le {θ D A : ℝ} (hθ : 0 ≤ θ) : recover θ D A ≤ θ * A :=
  mul_le_mul_of_nonneg_left (min_le_right D A) hθ

/-- **(a) No damages deter malice above what liability can recover.** A bad actor whose gain from misuse (its malice
`m`, which the veil does not count) exceeds `θ A` gains more from misuse than any damages `D` take from it. -/
theorem undeterred {θ A m : ℝ} (hθ : 0 ≤ θ) (hm : θ * A < m) (D : ℝ) : recover θ D A < m :=
  (recover_le hθ).trans_lt hm

/-- **(a) Deterrence by liability, exactly.** Some damages deter a bad actor with malice `m` iff `m ≤ θ A`. -/
theorem deters_iff {θ A m : ℝ} (hθ : 0 ≤ θ) : (∃ D, m ≤ recover θ D A) ↔ m ≤ θ * A :=
  ⟨fun ⟨_, h⟩ => h.trans (recover_le hθ), fun h => ⟨A, by rw [recover, min_self]; exact h⟩⟩

/-- **(a) The boundary of liability.** Under premise M (a bad actor's malice is at most the harm it does, `m ≤ H`),
some damages deter every possible bad actor iff the harm is at most what liability can recover, `H ≤ θ A`: the
expected harm `π H` of a misuse is at most the expected recovery `π θ A`. Above it, a bad actor with malice in
`(θ A, H]` is not deterred by any damages. -/
theorem deters_all_iff {θ A H : ℝ} (hθ : 0 ≤ θ) (hH : 0 ≤ H) :
    (∃ D, ∀ m, 0 ≤ m → m ≤ H → m ≤ recover θ D A) ↔ H ≤ θ * A := by
  constructor
  · rintro ⟨D, h⟩
    exact (h H hH le_rfl).trans (recover_le hθ)
  · intro h
    exact ⟨A, fun m _ hm => by rw [recover, min_self]; exact hm.trans h⟩

/-- **(a) After an irreversible catastrophe nothing is recovered.** If no sanction can be collected (`θ = 0`: the
misuser, the court or the assets are gone), no damages deter any bad actor with positive malice. -/
theorem unrecoverable {m : ℝ} (hm : 0 < m) (D A : ℝ) : recover 0 D A < m := by
  rw [recover, zero_mul]; exact hm

/-- **Premise M is needed for the boundary.** Without it (malice above the harm), liability that can recover the whole
harm (`H ≤ θ A`) still fails to deter a bad actor whose malice exceeds the harm: here `θ = A = H = 1`, malice `2`, and
no damages deter it. -/
theorem malice_bound_needed :
    ∃ θ A H m : ℝ, 0 ≤ θ ∧ 0 ≤ H ∧ H ≤ θ * A ∧ H < m ∧ ∀ D, recover θ D A < m :=
  ⟨1, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    fun D => undeterred (by norm_num) (by norm_num) D⟩

/-! **A judgment-proof injurer is under-deterred** (`Lex.Torts.judgmentProof_more_risk`, imported; this module first
restated it with `Lex.Minimizes`, `Lex.Torts.socialCost` and `Lex.Torts.cappedCost`): if its assets are below the
harm (`A < h`), the care it chooses leaves at least the chance of harm that efficient care
(`Lex.Torts.EfficientCare`) leaves. -/

section Incentives

variable {W : World} {C : Contract W}

/-- **(a) In the axioms (I1): an undeterred actor does not abstain.** If an actor follows its self-interest in the
state `s`, and under the liability law `l` misuse pays it its malice `m` less what liability recovers, more than
abstaining, then whenever `m > θ A` it does not abstain, whatever the damages `D`. -/
theorem undeterred_acts {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {misuse abstain : C.Action} {θ D A m : ℝ}
    (hpay : C.payoffIf l s b misuse = C.payoffIf l s b abstain + (m - recover θ D A))
    (hθ : 0 ≤ θ) (hm : θ * A < m) : C.act l s b ≠ abstain := by
  intro hact
  have h1 := C.self_interest l s b hb hs misuse
  rw [hact, hpay] at h1
  have := undeterred hθ hm D
  linarith

end Incentives

/-! ## 3. (a) Ex post liability against ex ante control, behind the veil -/

section Liability

variable {W : World} {C : Contract W}

/-- **(a) Ordinary capabilities: liability, not control (every chooser).** Where liability deters misuse, every
position keeps `v` in every state under it; an ex ante control gives no position more and costs some position
something. Liability is then superior: every chooser weakly prefers it and the utilitarian strictly. -/
theorem ordinary_liability_superior {lL lX : C.Law} {v : ℝ} (hL : ∀ s b, C.welfare lL s b = v)
    (hX : ∀ s b, C.welfare lX s b ≤ v) (hc : ∃ s b, C.welfare lX s b < v) : C.Superior lL lX := by
  refine Contract.superior_of_paretoBetter ⟨fun s b => (hX s b).trans (hL s b).ge, ?_⟩
  obtain ⟨s, b, h⟩ := hc
  exact ⟨s, b, by rw [hL s b]; exact h⟩

/-- **(a) The veil rejects ex ante control of an ordinary capability** when liability is feasible. -/
theorem ordinary_control_rejected {lL lX : C.Law} {v : ℝ} (hL : ∀ s b, C.welfare lL s b = v)
    (hX : ∀ s b, C.welfare lX s b ≤ v) (hc : ∃ s b, C.welfare lX s b < v) (hLf : lL ∈ C.feasible) :
    ¬ C.Justified lX :=
  fun hJ => hJ.2 lL hLf (ordinary_liability_superior hL hX hc)

/-- **(a) Dangerous capabilities: where the veil puts the line (perfect control).** Under liability that cannot deter
(`lL`), every position gets `v`, or `v - H` when a bad actor's undeterred misuse strikes it (chance `p`, premise X).
A control that stops every misuse at a cost `c ≥ 0` to every position gives `v - c` for sure (`lX`). Then:
1. if `c < p H` (the control costs less than the expected harm), control is superior (every chooser weakly, the
   utilitarian strictly) and liability is not justified;
2. if `c > H`, control is not justified;
3. in between (`p H < c < H`), with only these two laws feasible, both are justified: the utilitarian prefers
   liability, the maximin chooser control. -/
theorem perfect_control (E : Concentration.Exposure C) {lL lX : C.Law} {v H c : ℝ}
    (hL : E.Gives lL v (v - H)) (hX : ∀ s b, C.welfare lX s b = v - c) (hLf : lL ∈ C.feasible)
    (hXf : lX ∈ C.feasible) (hH : 0 ≤ H) (hc : 0 ≤ c) :
    (c < E.p * H → C.Superior lX lL ∧ ¬ C.Justified lL) ∧ (H < c → ¬ C.Justified lX) ∧
    ((∀ l ∈ C.feasible, l = lL ∨ l = lX) → 0 < E.p → E.p * H < c → c < H →
      C.Justified lL ∧ C.Justified lX) := by
  have hX' := gives_sure E hX
  obtain ⟨hp0, hp1⟩ := E.p_mem
  have hpH : E.p * H ≤ H := by nlinarith
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_, fun only hp h1 h2 => ?_⟩
  · rw [superior_iff₂ E E hX' hL]
    refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · rw [lv_same]
      exact lv_le_sure hφ hp0 hp1 (by nlinarith)
    · simp only [Concentration.lv, id]
      nlinarith
  · exact E.not_justified_riskier hL hX' hXf (by linarith) (by linarith) le_rfl (by nlinarith)
  · exact E.not_justified_dominated hL hX' hLf (by linarith) (by linarith)
      (by simp only [Concentration.lv, id]; nlinarith)
  · exact E.justified_both hL hX' hLf hXf only hp le_rfl (by linarith)
      (by simp only [Concentration.lv, id]; nlinarith)

/-- **(a) The boundary, for every chooser.** A bad actor with malice `m` faces liability that recovers at most `θ A`
(section 2): if `m ≤ θ A` it is deterred and every position gets `v`; otherwise its misuse strikes a position with
chance `p`, which then gets `v - H`. A control that costs `c > 0` and stops every misuse gives `v - c`. Every chooser
weakly prefers the control iff liability cannot deter (`θ A < m`) and the control costs no more than the expected
harm (`c ≤ p H`). -/
theorem boundary_iff {p v H c θ A m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c) :
    (∀ φ, Chooser φ → lv φ p v (if m ≤ θ * A then v else v - H) ≤ φ (v - c)) ↔
      (θ * A < m ∧ c ≤ p * H) := by
  constructor
  · intro h
    have hid := h id chooser_id
    by_cases hm : m ≤ θ * A
    · rw [ite_eq_left hm] at hid
      simp only [Concentration.lv, id] at hid
      exfalso
      nlinarith
    · rw [ite_eq_right hm] at hid
      simp only [Concentration.lv, id] at hid
      exact ⟨not_le.1 hm, by nlinarith⟩
  · rintro ⟨hm, hcp⟩ φ hφ
    rw [ite_eq_right (not_le.2 hm)]
    exact lv_le_sure hφ hp0 hp1 (by nlinarith)

/-- **(a) The boundary, behind the veil.** With the outcomes of `boundary_iff` (premise X for the exposure to an
undeterred misuse), every chooser behind the veil weakly prefers the control law to the liability law iff liability
cannot deter (`θ A < m`) and the control costs no more than the expected harm (`c ≤ p H`). -/
theorem boundary (E : Concentration.Exposure C) {lL lX : C.Law} {v H c θ A m : ℝ}
    (hL : E.Gives lL v (if m ≤ θ * A then v else v - H)) (hX : ∀ s b, C.welfare lX s b = v - c) (hc : 0 < c) :
    C.Prefers lX lL ↔ (θ * A < m ∧ c ≤ E.p * H) := by
  rw [prefers_iff₂ E E (gives_sure E hX) hL]
  simp only [lv_same]
  exact boundary_iff E.p_mem.1 E.p_mem.2 hc

/-- **(a) Leaky control with progressive cost (every chooser).** Liability that cannot deter gives `v`, or `v - H`
when exposed (chance `p`). A control that lets a misuse slip with the smaller chance `p'` costs `c` (`0 ≤ c ≤ H`) to
the positions it protects, and nothing more to those a slipped misuse harms (progressive cost: a failure of the
control is not also charged to its victims). If the control's expected cost is below the expected harm it prevents,
`(1 - p') c < (p - p') H`, the control is superior: every chooser weakly prefers it, the utilitarian strictly. -/
theorem leaky_control_superior (E E' : Concentration.Exposure C) {lL lX : C.Law} {v H c : ℝ}
    (hL : E.Gives lL v (v - H)) (hX : E'.Gives lX (v - c) (v - H)) (hc0 : 0 ≤ c) (hcH : c ≤ H)
    (hm : (1 - E'.p) * c < (E.p - E'.p) * H) : C.Superior lX lL := by
  obtain ⟨hp0, hp1⟩ := E.p_mem
  obtain ⟨hq0, hq1⟩ := E'.p_mem
  rw [superior_iff₂ E' E hX hL]
  refine ⟨fun φ hφ => lv_le_of_within₂ hφ hq0 hq1 (by linarith) (by linarith) le_rfl (by linarith)
    (by nlinarith), id, chooser_id, ?_⟩
  simp only [Concentration.lv, id]
  nlinarith

/-- **(a) With regressive cost, the maximin chooser objects.** If a leaky control's cost `c > 0` falls also on the
positions a slipped misuse harms (`v - c - H`), the chooser `min (·, v - H)` strictly prefers liability, however much
harm the control prevents: the control law is not superior. Without progressive cost the derivation holds for the
utilitarian only (`regressive_util_iff`). -/
theorem regressive_maximin_objects (E E' : Concentration.Exposure C) {lL lX : C.Law} {v H c : ℝ}
    (hL : E.Gives lL v (v - H)) (hX : E'.Gives lX (v - c) (v - c - H)) (hH : 0 ≤ H) (hc : 0 < c)
    (hp' : 0 < E'.p) : ¬ C.Superior lX lL := by
  refine not_superior_of_lv_lt E' E hX hL (chooser_min (v - H)) ?_
  obtain ⟨hq0, hq1⟩ := E'.p_mem
  show (1 - E'.p) * min (v - c) (v - H) + E'.p * min (v - c - H) (v - H) <
    (1 - E.p) * min v (v - H) + E.p * min (v - H) (v - H)
  rw [min_eq_right (by linarith : v - H ≤ v), min_self, min_eq_left (by linarith : v - c - H ≤ v - H)]
  have h4 := mul_le_mul_of_nonneg_left (min_le_right (v - c) (v - H)) (sub_nonneg.2 hq1)
  nlinarith [mul_pos hp' hc]

/-- **(a) Regressive cost, for the utilitarian.** The utilitarian strictly prefers a leaky control whose cost `c`
falls on every position to liability iff `c < (p - p') H`. -/
theorem regressive_util_iff {p p' v H c : ℝ} :
    lv id p v (v - H) < lv id p' (v - c) (v - c - H) ↔ c < (p - p') * H := by
  simp only [Concentration.lv, id]
  constructor <;> intro h <;> nlinarith

end Liability

/-! ## 4. Irreversible catastrophe over generations (premises A and F of `Lex.Catastrophe`, imported)

The generational tools and premises are `Lex.Catastrophe`'s (this module first restated them): the weights of a
horizon's positions (`Catastrophe.mass`), of those living before any catastrophe (`Catastrophe.safe`) and after one
(`Catastrophe.exposed`), with `Catastrophe.safe_add_exposed` and `Catastrophe.safe_nonneg`; the safe weight becoming
negligible (`Catastrophe.safe_small`); the long-run ranking (`Catastrophe.eventually_prefers`,
`Catastrophe.eventually_strict`); the generations' weights behind the veil (`Catastrophe.genW`,
`Catastrophe.sum_by_gen`, `Catastrophe.mass_genW`); and premises X′, A and F (`Catastrophe.Hazard`,
`Catastrophe.Accumulates`, `Contract.Continues`). The states' total weight is the core's `Contract.mass`. -/

section Generations

/-- **Lotteries add up** (`Lex.Catastrophe.sum_lv`, stated for `Lex.Concentration.lv`, the lottery value this module
uses; `Lex.Catastrophe.lv` is the same function). -/
theorem sum_lv {ι : Type*} (P : Finset ι) (w q : ι → ℝ) (φ : ℝ → ℝ) (g v : ℝ) :
    ∑ i ∈ P, w i * lv φ (q i) g v = (∑ i ∈ P, w i * (1 - q i)) * φ g + (∑ i ∈ P, w i * q i) * φ v :=
  Catastrophe.sum_lv P w q φ g v

end Generations

section GenBridge

variable {W : World} {C : Contract W}

/-- **A being's value of a law with a catastrophe** (as `Lex.Catastrophe.CatLaws.being_value`, there for cap laws,
here for any law). If `b` gets `w` in the states where it lives after a catastrophe and `g` in the others, its
expectation to `φ` is the states' weight times the lottery at its generation's chance. -/
theorem being_value_after (Z : Hazard C) {l : C.Law} {b : W.Being} {g w : ℝ}
    (h : ∀ s, C.welfare l s b = if Z.after s b then w else g) (φ : ℝ → ℝ) :
    ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) = Contract.mass C * lv φ (Z.q (W.gen b)) g w := by
  have hsplit := Finset.sum_filter_add_sum_filter_not C.states (fun s => Z.after s b = true)
    (fun s => C.prob s * φ (C.welfare l s b))
  have hsplit' := Finset.sum_filter_add_sum_filter_not C.states (fun s => Z.after s b = true) C.prob
  have h1 : ∑ s ∈ C.states.filter (fun s => Z.after s b = true), C.prob s * φ (C.welfare l s b) =
      (∑ s ∈ C.states.filter (fun s => Z.after s b = true), C.prob s) * φ w := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [h s, ite_eq_left (Finset.mem_filter.1 hs).2]
  have h2 : ∑ s ∈ C.states.filter (fun s => ¬ Z.after s b = true), C.prob s * φ (C.welfare l s b) =
      (∑ s ∈ C.states.filter (fun s => ¬ Z.after s b = true), C.prob s) * φ g := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [h s, ite_eq_right (Finset.mem_filter.1 hs).2]
  have hu := Z.uniform b
  have hnot : ∑ s ∈ C.states.filter (fun s => ¬ Z.after s b = true), C.prob s =
      (1 - Z.q (W.gen b)) * Contract.mass C := by
    unfold Contract.mass
    linarith
  rw [← hsplit, h1, h2, hu, hnot]
  unfold Concentration.lv Contract.mass
  ring

/-- **The veil's value of a law with a catastrophe, over generations.** Over the horizon `T`, a law that gives `w`
after a catastrophe and `g` before is worth the states' weight times the safe weight times `φ g` plus the exposed
weight times `φ w`, the generations weighted by the chance of their beings. -/
theorem value_after (Z : Hazard C) {l : C.Law} {g w : ℝ}
    (h : ∀ s b, C.welfare l s b = if Z.after s b then w else g) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l = Contract.mass C *
      (Catastrophe.safe (genW C) Z.q T * φ g + Catastrophe.exposed (genW C) Z.q T * φ w) := by
  unfold Contract.value
  rw [Finset.sum_comm]
  have hs := sum_by_gen C (fun n => lv φ (Z.q n) g w) T
  calc ∑ b ∈ W.upto T, ∑ s ∈ C.states, C.prob s * C.chance b * φ (C.welfare l s b)
      = ∑ b ∈ W.upto T, Contract.mass C * (C.chance b * lv φ (Z.q (W.gen b)) g w) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        calc ∑ s ∈ C.states, C.prob s * C.chance b * φ (C.welfare l s b)
            = C.chance b * ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ => by ring
          _ = _ := by rw [being_value_after Z (fun s => h s b) φ]; ring
    _ = Contract.mass C * ∑ n ∈ range (T + 1), genW C n * lv φ (Z.q n) g w := by
        rw [← Finset.mul_sum, hs]
    _ = _ := by rw [sum_lv]; rfl

/-- **The veil's value when every position has the same chance** (as `Lex.Catastrophe.CatLaws.value_const`). -/
theorem value_after_const (Z : Hazard C) {p : ℝ} (hR : ∀ b, Z.q (W.gen b) = p) {l : C.Law} {g w : ℝ}
    (h : ∀ s b, C.welfare l s b = if Z.after s b then w else g) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l = Contract.mass C * (∑ b ∈ W.upto T, C.chance b) * lv φ p g w := by
  unfold Contract.value
  rw [Finset.sum_comm]
  calc ∑ b ∈ W.upto T, ∑ s ∈ C.states, C.prob s * C.chance b * φ (C.welfare l s b)
      = ∑ b ∈ W.upto T, Contract.mass C * C.chance b * lv φ p g w := by
        refine Finset.sum_congr rfl fun b _ => ?_
        calc ∑ s ∈ C.states, C.prob s * C.chance b * φ (C.welfare l s b)
            = C.chance b * ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ => by ring
          _ = _ := by rw [being_value_after Z (fun s => h s b) φ, hR b]; ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- **(a) An irreversible catastrophe is judgment-proof (premise F).** If a catastrophe costs every later position at
least `h > 0` and the future continues, the harm the veil counts exceeds any amount `R` that liability could recover,
over every long enough horizon. -/
theorem catastrophe_exceeds (hF : Continues C) {h : ℝ} (hh : 0 < h) (R : ℝ) :
    ∀ᶠ T in Filter.atTop, R < h * ∑ b ∈ W.upto T, C.chance b := by
  filter_upwards [hF.eventually_gt_atTop (R / h)] with T hT
  rw [div_lt_iff₀ hh] at hT
  linarith

/-- **(a) A recurring irreversible catastrophe: control at any cost below the harm (premises A and F; every
chooser).** Let liability, which cannot deter, leave every position `v` before a catastrophe and `v - H` after one,
under a hazard that recurs every generation and is irreversible (A) in a future that continues (F); and let an ex
ante control that prevents the catastrophe cost every position `c`, with `0 ≤ c < H`. The control is superior: every
chooser weakly, and the utilitarian strictly, prefers it over every long enough horizon, **however small the chance
`p` per generation**. (Compare `perfect_control`, where a one-shot hazard needs `c < p H`.) -/
theorem control_superior_longrun (Z : Hazard C) {p : ℝ} (hA : Accumulates Z p) (hF : Continues C)
    {lL lX : C.Law} {v H c : ℝ} (hL : ∀ s b, C.welfare lL s b = if Z.after s b then v - H else v)
    (hX : ∀ s b, C.welfare lX s b = v - c) (hc0 : 0 ≤ c) (hcH : c < H) : C.Superior lX lL := by
  have hX' : ∀ s b, C.welfare lX s b = if Z.after s b then v - c else v - c := fun s b => by
    rw [hX, ite_self]
  have hW : Filter.Tendsto (Catastrophe.mass (genW C)) Filter.atTop Filter.atTop := by
    have e : Catastrophe.mass (genW C) = fun T => ∑ b ∈ W.upto T, C.chance b := funext (mass_genW C)
    rw [e]; exact hF
  have hs : 0 < Contract.mass C := Z.stateMass_pos
  have hq1 : ∀ n, Z.q n ≤ 1 := fun n => (Z.q_mem n).2
  have hsmall : ∀ ε > 0, ∀ᶠ T in Filter.atTop,
      Catastrophe.safe (genW C) Z.q T ≤ ε * Catastrophe.mass (genW C) T :=
    fun ε hε => Catastrophe.safe_small (genW_nonneg C) hW hA.p_pos hA.p_le hA.bound hε
  refine ⟨?_, id, chooser_id, ?_⟩
  · filter_upwards [Catastrophe.eventually_prefers_uniform (Catastrophe.safe_add_exposed _ _)
      (Catastrophe.safe_add_exposed _ _) (Catastrophe.safe_nonneg (genW_nonneg C) hq1)
      (Catastrophe.safe_nonneg (genW_nonneg C) hq1) hsmall (by linarith : v - H ≤ v) (le_refl (v - c))
      (by linarith : v - H < v - c)] with T hT φ hφ
    rw [value_after Z hL, value_after Z hX']
    exact mul_le_mul_of_nonneg_left (hT φ hφ) hs.le
  · filter_upwards [Catastrophe.eventually_strict monotone_id (Catastrophe.safe_add_exposed _ _)
      (Catastrophe.safe_add_exposed _ _) (Catastrophe.safe_nonneg (genW_nonneg C) hq1) hsmall
      (hW.eventually_gt_atTop 0) (by linarith : v - H ≤ v)
      (le_refl (v - c)) (by simp only [id]; linarith : id (v - H) < id (v - c))] with T hT
    rw [value_after Z hL, value_after Z hX']
    exact mul_lt_mul_of_pos_left hT hs

/-- **Without A or F the one-shot threshold returns.** If every position lives after a catastrophe with the same
chance `p` (reversible harm, a hazard that cannot recur, or a single generation), a control that costs more than the
expected harm (`p H < c`) is not superior to liability: the utilitarian prefers liability over every long horizon. -/
theorem reversible_not_superior (Z : Hazard C) {p : ℝ} (hR : ∀ b, Z.q (W.gen b) = p) {lL lX : C.Law}
    {v H c : ℝ} (hL : ∀ s b, C.welfare lL s b = if Z.after s b then v - H else v)
    (hX : ∀ s b, C.welfare lX s b = v - c) (hc : p * H < c) : ¬ C.Superior lX lL := by
  have hX' : ∀ s b, C.welfare lX s b = if Z.after s b then v - c else v - c := fun s b => by
    rw [hX, ite_self]
  rintro ⟨hpref, -⟩
  obtain ⟨s⟩ := Z.inhabited
  obtain ⟨b₀, -⟩ := C.some_bad s
  obtain ⟨T, hT, hT0⟩ := ((hpref.apply id chooser_id).and (Filter.eventually_ge_atTop (W.gen b₀))).exists
  rw [value_after_const Z hR hL, value_after_const Z hR hX'] at hT
  have hw : 0 < ∑ b ∈ W.upto T, C.chance b :=
    Finset.sum_pos (fun b _ => C.chance_pos b) ⟨b₀, W.mem_upto.2 hT0⟩
  have hpos : 0 < Contract.mass C * ∑ b ∈ W.upto T, C.chance b := mul_pos Z.stateMass_pos hw
  have := le_of_mul_le_mul_left hT hpos
  simp only [Concentration.lv, id] at this
  nlinarith

end GenBridge

/-! ## 5. (b) Why at bottlenecks: generality, cost, leaks, and independent verifiers -/

section Generality

variable {W : World} {C : Contract W}

/-- **(b) Laws cannot target bad actors (G).** No provision fixed ex ante (a predicate on beings, as every provision
of a law is) says of an actor exactly whether it is bad, in every state. -/
theorem no_targeting (ctrl : W.Being → Prop) {b : W.Being} (hb : W.actor b) : ¬ ∀ s, (ctrl b ↔ C.bad s b) := by
  intro h
  obtain ⟨⟨s₁, h₁⟩, ⟨s₂, h₂⟩⟩ := C.bad_possible b hb
  exact h₂ ((h s₂).1 ((h s₁).2 h₁))

/-- **(b) Generality (G).** A control fixed ex ante that reaches every bad actor, in every state, reaches every
actor: since any actor may be the bad one, a control on bad actors must be a control on all. -/
theorem general_of_reaches_bad {ctrl : W.Being → Prop} (h : ∀ s b, C.bad s b → ctrl b) {b : W.Being}
    (hb : W.actor b) : ctrl b := by
  obtain ⟨s, hs⟩ := (C.bad_possible b hb).1
  exact h s b hs

/-- **(b) Every exemption leaks, and leaks alike (G2).** An actor the control does not reach is bad, and so free to
misuse uncontrolled, with a positive chance, the same for every actor. -/
theorem exemption_leaks {x y : W.Being} (hx : W.actor x) (hy : W.actor y) :
    0 < Contract.pBad C x ∧ Contract.pBad C x = Contract.pBad C y :=
  ⟨Contract.pBad_pos hx, C.bad_chance_eq x y hx hy⟩

end Generality

/-- **The chance that a misuse slips past a control at `m` points sharing the budget `B`.** The misuser evades the
control points with chance `e`; otherwise its point fails to detect it, with chance `1 - d (B / m)`, where `d` is the
detection bought by the effort spent at one point. -/
noncomputable def leak (d : ℝ → ℝ) (e B m : ℝ) : ℝ := e + (1 - e) * (1 - d (B / m))

/-- **(b) A bottleneck leaks less.** Control at `k` points that every use must pass (evasion `eB`) and control at the
`n ≥ k` users (evasion `eU ≥ eB`), with the same budget `B` and the same detection technology `d` (increasing, with
values never negative): the bottleneck lets no more misuse slip. -/
theorem bottleneck_leaks_less {d : ℝ → ℝ} (hd : Monotone d) (hd0 : ∀ x, 0 ≤ d x)
    {eB eU B k n : ℝ} (he : eB ≤ eU) (heU : eU ≤ 1) (hB : 0 ≤ B) (hk : 0 < k) (hkn : k ≤ n) :
    leak d eB B k ≤ leak d eU B n := by
  have hdiv : B / n ≤ B / k := div_le_div_of_nonneg_left hB hk hkn
  have h1 := hd hdiv
  have h2 := hd0 (B / n)
  unfold leak
  nlinarith [mul_nonneg (sub_nonneg.2 he) h2, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - eB) (sub_nonneg.2 h1)]

/-- **(b) A bottleneck costs less.** Reaching a given detection at every point costs the same effort `κ > 0` per
point, so control at `k < n` points costs less than control at the `n` users. -/
theorem bottleneck_cheaper {k n κ : ℝ} (hκ : 0 < κ) (hkn : k < n) : k * κ < n * κ :=
  mul_lt_mul_of_pos_right hkn hκ

section BottleneckVeil

variable {W : World} {C : Contract W}

/-- **Dominance behind the veil (every chooser).** A law better in both outcomes and less often in the bad one is
superior when the utilitarian strictly prefers it. -/
theorem superior_of_fosd (E E' : Concentration.Exposure C) {l l' : C.Law} {g w g' w' : ℝ}
    (hl : E.Gives l g w) (hl' : E'.Gives l' g' w') (hg : g' ≤ g) (hw : w' ≤ w) (hwg : w ≤ g)
    (hp : E.p ≤ E'.p) (hu : lv id E'.p g' w' < lv id E.p g w) : C.Superior l l' := by
  rw [superior_iff₂ E E' hl hl']
  exact ⟨fun φ hφ => (Concentration.lv_mono hφ.1 E'.p_mem.1 E'.p_mem.2 hg hw).trans (lv_anti_p hp (hφ.1 hwg)),
    id, chooser_id, hu⟩

/-- **(b) Control at the bottleneck is superior to control at the users (every chooser).** If the bottleneck control
`lB` costs each position no more (`cB ≤ cU`) and lets misuse slip no more often (`pB ≤ pU`) than control at the users
`lU` (as `bottleneck_cheaper` and `bottleneck_leaks_less` give), and is strictly better in one of the two, it is
superior: every chooser weakly prefers it, the utilitarian strictly. -/
theorem bottleneck_superior (EB EU : Concentration.Exposure C) {lB lU : C.Law} {v H cB cU : ℝ}
    (hB : EB.Gives lB (v - cB) (v - cB - H)) (hU : EU.Gives lU (v - cU) (v - cU - H)) (hH : 0 ≤ H)
    (hc : cB ≤ cU) (hp : EB.p ≤ EU.p) (hs : cB < cU ∨ (EB.p < EU.p ∧ 0 < H)) : C.Superior lB lU := by
  refine superior_of_fosd EB EU hB hU (by linarith) (by linarith) (by linarith) hp ?_
  simp only [Concentration.lv, id]
  rcases hs with h | ⟨h, hH'⟩
  · nlinarith [mul_le_mul_of_nonneg_right hp hH]
  · nlinarith [mul_lt_mul_of_pos_right h hH']

end BottleneckVeil

/-- **`Lex.Checks`, restated: what a second verifier prevents.** A second verifier stops a leak by a bad first
verifier unless it too is bad. If the first is bad with chance `p` and both with chance `q`, the harm it prevents is
`(p - q) H`; for independently chosen holders (`q = p²`) this is `p (1 - p) H`, so the check is worth its cost `c`
iff `c < p (1 - p) H` (`Lex.Checks.Remedy.worth_iff_indep`). -/
theorem check_gain_indep (p H : ℝ) : (p - p ^ 2) * H = p * (1 - p) * H := by ring

/-- **`Lex.Checks`, restated: a check by the same holder prevents nothing** (`q = p`). -/
theorem check_same_holder (p H : ℝ) : (p - p) * H = 0 := by ring

/-- **`Lex.Checks`, restated: correlation lowers the gain.** The harm a second verifier prevents falls as the chance
`q` that both are bad rises. -/
theorem check_gain_anti {p q q' H : ℝ} (hH : 0 ≤ H) (hq : q ≤ q') : (p - q') * H ≤ (p - q) * H := by
  nlinarith

/-- **(b) A bottleneck makes verification worth it for more harms.** Verifying at `k ≤ n` points costs `k κ`
against `n κ` at the users, so whenever verifying the users is worth it (`n κ < p (1 - p) H`), so is verifying the
bottleneck. -/
theorem bottleneck_verifies_more {k n κ p H : ℝ} (hκ : 0 ≤ κ) (hkn : k ≤ n) (h : n * κ < p * (1 - p) * H) :
    k * κ < p * (1 - p) * H :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right hkn hκ) h

/-- **(b) Strictly more.** With `k < n`, `κ > 0` and `0 < p < 1`, some harm makes verification at the bottleneck
worth it but verification at the users not. -/
theorem bottleneck_verifies_strictly_more {k n κ p : ℝ} (hκ : 0 < κ) (hkn : k < n) (hp : 0 < p) (hp1 : p < 1) :
    ∃ H, k * κ < p * (1 - p) * H ∧ ¬ n * κ < p * (1 - p) * H := by
  have hq : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have e : p * (1 - p) * (n * κ / (p * (1 - p))) = n * κ := by field_simp
  exact ⟨n * κ / (p * (1 - p)), by rw [e]; exact mul_lt_mul_of_pos_right hkn hκ, by rw [e]; exact lt_irrefl _⟩

/-- **(b) The bottleneck must not be one holder (premise T⁺, in its per-share form).** If the harm a bad operator can
do with a share `x` of the capability grows faster than the share (`h x / x` strictly increasing on `(0, 1]`: the
harm of concentration outgrows its size, as in premise T⁺ of `Lex.Catastrophe`), then splitting the bottleneck among
more independent operators, each bad with chance `p > 0` (G2), lowers the expected harm from bad operators,
`k p h (1/k)`. -/
theorem split_operators {h : ℝ → ℝ} (hT : StrictMonoOn (fun x => h x / x) (Set.Ioc 0 1)) {k k' : ℕ}
    (hk : 0 < k) (hkk : k < k') {p : ℝ} (hp : 0 < p) :
    (k' : ℝ) * (p * h (1 / k')) < k * (p * h (1 / k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlt : (1 : ℝ) / k' < 1 / k := one_div_lt_one_div_of_lt hk0 (by exact_mod_cast hkk)
  have hmem : ∀ m : ℕ, 0 < m → (1 : ℝ) / m ∈ Set.Ioc 0 1 := fun m hm => by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact ⟨div_pos one_pos (by linarith), (div_le_one (by linarith)).2 h1⟩
  have key := hT (hmem k' (hk.trans hkk)) (hmem k hk) hlt
  simp only [one_div, div_inv_eq_mul] at key ⊢
  nlinarith [mul_lt_mul_of_pos_left key hp]

/-- **T⁺ is needed for `split_operators`.** With harm proportional to the share (`h x = a x`), the expected harm from
bad operators, `k p h (1/k) = p a`, does not depend on how many operators share the bottleneck. -/
theorem linear_harm_split (a p : ℝ) {k : ℕ} (hk : 0 < k) : (k : ℝ) * (p * (a * (1 / k))) = p * a := by
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

/-- **T⁺ (per-share form) is consistent**: quadratic harm, `h x = x²`, grows faster than the share. -/
theorem quadratic_harm_tplus : StrictMonoOn (fun x : ℝ => x ^ 2 / x) (Set.Ioc 0 1) := by
  intro a ha b hb hab
  have e : ∀ y : ℝ, 0 < y → y ^ 2 / y = y := fun y hy => by field_simp
  show a ^ 2 / a < b ^ 2 / b
  rw [e a ha.1, e b hb.1]
  exact hab

section VerifierVeil

variable {W : World} {C : Contract W}

/-- **(b) Independent verifiers at the bottleneck, behind the veil (every chooser, progressive cost).** With one
verifier at the bottleneck, a misuse (attempted with chance `π`) slips when the verifier is bad (chance `p`):
exposure `π p`. A second verifier of an independently chosen holder lowers it to `π p²`, at a cost `c` to the
positions it protects. If `(1 - π p²) c < π p (1 - p) H`, the law with two verifiers is superior. -/
theorem verifier_superior (E₁ E₂ : Concentration.Exposure C) {l₁ l₂ : C.Law} {v H c π p : ℝ}
    (h₁ : E₁.Gives l₁ v (v - H)) (h₂ : E₂.Gives l₂ (v - c) (v - H)) (hp₁ : E₁.p = π * p)
    (hp₂ : E₂.p = π * p ^ 2) (hc0 : 0 ≤ c) (hcH : c ≤ H) (hw : (1 - E₂.p) * c < π * (p * (1 - p)) * H) :
    C.Superior l₂ l₁ := by
  refine leaky_control_superior E₁ E₂ h₁ h₂ hc0 hcH ?_
  have : (E₁.p - E₂.p) * H = π * (p * (1 - p)) * H := by rw [hp₁, hp₂]; ring
  linarith

/-- **(b) A second verifier of the same holder is waste (every chooser).** If the second check fails whenever the
first does (same holder, or perfectly correlated: the same exposure chance), a law that adds it at a cost `c > 0`
is beaten by the law without it. -/
theorem same_holder_superior (E₁ E₂ : Concentration.Exposure C) {l₁ l₂ : C.Law} {v H c : ℝ}
    (h₁ : E₁.Gives l₁ v (v - H)) (h₂ : E₂.Gives l₂ (v - c) (v - H)) (hp : E₂.p = E₁.p) (hc : 0 < c)
    (hp1 : E₁.p < 1) : C.Superior l₁ l₂ := by
  rw [superior_iff₂ E₁ E₂ h₁ h₂, hp]
  refine ⟨fun φ hφ => Concentration.lv_mono hφ.1 E₁.p_mem.1 E₁.p_mem.2 (by linarith) le_rfl, id, chooser_id, ?_⟩
  simp only [Concentration.lv, id]
  nlinarith [mul_pos (sub_pos.2 hp1) hc]

end VerifierVeil

/-! ## 6. (c) Freedom and proportionality: verification, not prohibition -/

section Proportion

variable {W : World} {C : Contract W}

/-- **(c) Where verification suffices, it beats prohibition (every position).** A prohibition denies every honest
user the capability's value `V` (`v - V` for every position); verification that detects every misuse costs `c < V`
(`v - c`). Verification is better for every position in every state. -/
theorem verification_paretoBetter {lP lV : C.Law} {v V c : ℝ} (hP : ∀ s b, C.welfare lP s b = v - V)
    (hV : ∀ s b, C.welfare lV s b = v - c) (hc : c < V) (hs : Nonempty C.State) : C.ParetoBetter lV lP := by
  refine ⟨fun s b => by rw [hP, hV]; linarith, ?_⟩
  obtain ⟨s⟩ := hs
  obtain ⟨b, -⟩ := C.some_bad s
  exact ⟨s, b, by rw [hP, hV]; linarith⟩

/-- **(c) Prohibition is then unnecessary (P2's necessity, P6).** With verification feasible, the prohibition is not
efficient, so no justified law prohibits (`Contract.Justified.efficient`). -/
theorem prohibition_unnecessary {lP lV : C.Law} {v V c : ℝ} (hP : ∀ s b, C.welfare lP s b = v - V)
    (hV : ∀ s b, C.welfare lV s b = v - c) (hc : c < V) (hs : Nonempty C.State) (hVf : lV ∈ C.feasible) :
    ¬ C.Efficient lP ∧ ¬ C.Justified lP :=
  ⟨fun h => h ⟨lV, hVf, verification_paretoBetter hP hV hc hs⟩,
    fun hJ => hJ.efficient ⟨lV, hVf, verification_paretoBetter hP hV hc hs⟩⟩

/-- **(c) Leaky verification beats prohibition for every chooser when its worst case is no worse.** If a misuse
slips verification with chance `p` (harm `H`, progressive cost `c` to the others), and neither outcome is below
prohibition's (`c ≤ V`, `H ≤ V`), with expected loss below `V`, verification is superior. -/
theorem verification_every_chooser (E : Concentration.Exposure C) {lP lV : C.Law} {v V H c : ℝ}
    (hP : ∀ s b, C.welfare lP s b = v - V) (hV : E.Gives lV (v - c) (v - H)) (hHV : H ≤ V) (hcV : c ≤ V)
    (hu : (1 - E.p) * c + E.p * H < V) : C.Superior lV lP := by
  rw [superior_iff₂ E E hV (gives_sure E hP)]
  refine ⟨fun φ hφ => Concentration.lv_mono hφ.1 E.p_mem.1 E.p_mem.2 (by linarith) (by linarith), id,
    chooser_id, ?_⟩
  simp only [Concentration.lv, id]
  nlinarith

/-- **(c) When a slipped misuse is worse than losing the capability, the maximin chooser prefers prohibition.** If
`H > V` and a misuse slips with positive chance, the chooser `min (·, v - V)` strictly prefers prohibition: leaky
verification is not superior to it. -/
theorem prohibition_maximin (E : Concentration.Exposure C) {lP lV : C.Law} {v V H c : ℝ}
    (hP : ∀ s b, C.welfare lP s b = v - V) (hV : E.Gives lV (v - c) (v - H)) (hVH : V < H) (hp : 0 < E.p) :
    ¬ C.Superior lV lP := by
  refine not_superior_of_lv_lt E E hV (gives_sure E hP) (chooser_min (v - V)) ?_
  show (1 - E.p) * min (v - c) (v - V) + E.p * min (v - H) (v - V) <
    (1 - E.p) * min (v - V) (v - V) + E.p * min (v - V) (v - V)
  rw [min_self, min_eq_left (by linarith : v - H ≤ v - V)]
  have h4 := mul_le_mul_of_nonneg_left (min_le_right (v - c) (v - V)) (sub_nonneg.2 E.p_mem.2)
  nlinarith [mul_lt_mul_of_pos_left (by linarith : v - H < v - V) hp]

/-- **(c) The veil alone leaves it open.** With only prohibition and leaky verification feasible, `H > V`, a positive
chance of a slip, and an expected loss of verification below `V`, both are justified: the utilitarian blocks
prohibition, the maximin chooser blocks verification. -/
theorem verification_prohibition_open (E : Concentration.Exposure C) {lP lV : C.Law} {v V H c : ℝ}
    (hP : ∀ s b, C.welfare lP s b = v - V) (hV : E.Gives lV (v - c) (v - H)) (hPf : lP ∈ C.feasible)
    (hVf : lV ∈ C.feasible) (only : ∀ l ∈ C.feasible, l = lP ∨ l = lV) (hVH : V < H) (hp : 0 < E.p)
    (hu : (1 - E.p) * c + E.p * H < V) : C.Justified lP ∧ C.Justified lV := by
  have hP' := gives_sure E hP
  constructor
  · refine ⟨hPf, fun l hl hs => ?_⟩
    rcases only l hl with rfl | rfl
    · exact Contract.superior_irrefl _ hs
    · exact prohibition_maximin E hP hV hVH hp hs
  · refine ⟨hVf, fun l hl hs => ?_⟩
    rcases only l hl with rfl | rfl
    · exact not_superior_of_lv_lt E E hP' hV chooser_id (by simp only [Concentration.lv, id]; nlinarith) hs
    · exact Contract.superior_irrefl _ hs

/-- **(c) How much detection is enough (utilitarian).** If misuse is attempted with chance `π` and verification
detects it with chance `δ` (slip chance `π (1 - δ)`), at a per-position cost `c`, the utilitarian weakly prefers
verification to prohibition (value `V` lost) iff `δ ≥ 1 - (V - c) / (π H)`. -/
theorem detects_enough_iff {π δ H V c : ℝ} (hπH : 0 < π * H) :
    c + π * (1 - δ) * H ≤ V ↔ 1 - (V - c) / (π * H) ≤ δ := by
  have e : 1 - (V - c) / (π * H) ≤ δ ↔ (1 - δ) * (π * H) ≤ V - c := by
    rw [← le_div_iff₀ hπH]
    constructor <;> intro h <;> linarith
  rw [e]
  constructor <;> intro h <;> nlinarith

/-- What the restated P7 counts for the freeing law is never less than that law's own welfare. -/
theorem value_le_judged (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) (T : ℕ) :
    C.value T id l' ≤ Contract.valueP C T id (Contract.judged C compt l l' b) := by
  unfold Contract.value Contract.valueP
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left ?_ (Contract.weight_pos s c).le
  unfold Contract.judged
  dsimp only [id]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- **(c) Prohibition fails the ex ante weighing when the weighing favours verification.** Let the prohibition `lP`
curtail the liberty `x` of `b`, and let lifting it give the verification regime (`I.lift lP b x = lV`, feasible). If
the utilitarian strictly prefers `lV` over every long enough horizon (expected protection below the freedom's value),
the prohibition fails the weighing even in its weak form (`WeighedFreedom`), hence also the strict form that is the
cascade's freedom step (`Contract.WeighedFreedomStrict.weighed`; `prohibition_fails_weighing_strict` needs only a weak
preference), even where the veil alone leaves both justified (`verification_prohibition_open`). -/
theorem prohibition_fails_weighing (I : Institutions C) {lP lV : C.Law} {b : W.Being} {x : W.Liberty}
    (hfree : ¬ C.free lP b x) (hlift : I.lift lP b x = lV) (hVf : lV ∈ C.feasible)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id lP < C.value T id lV) :
    ¬ Contract.WeighedFreedom C I.competent I.lift lP := by
  intro hW
  have h := hW b x hfree (by rw [hlift]; exact hVf)
  rw [hlift] at h
  obtain ⟨T, h1, h2⟩ := (h.and hu).exists
  have h3 := value_le_judged I.competent lP lV b T
  linarith

/-- **(c) In the cascade ("in doubt, freedom"), prohibition fails the freedom step as soon as the weighing does not
favour it.** The cascade's freedom step is the strict weighing (`Contract.WeighedFreedomStrict`): a
curtailment stands only if the protection of others strictly exceeds the freedom's value. So, with `lP`, `lV` as in
`prohibition_fails_weighing`, it suffices that the utilitarian weakly prefers verification over every long enough
horizon: at a tie the prohibition fails. -/
theorem prohibition_fails_weighing_strict (I : Institutions C) {lP lV : C.Law} {b : W.Being} {x : W.Liberty}
    (hfree : ¬ C.free lP b x) (hlift : I.lift lP b x = lV) (hVf : lV ∈ C.feasible)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id lP ≤ C.value T id lV) :
    ¬ Contract.WeighedFreedomStrict C I.competent I.lift lP := by
  intro hW
  have h := hW b x hfree (by rw [hlift]; exact hVf)
  rw [hlift] at h
  obtain ⟨T, h1, h2⟩ := (h.and hu).exists
  have h3 := value_le_judged I.competent lP lV b T
  linarith

/-- **(c) A law that fails the freedom step is not kept by the cascade**, whenever some law left by step 1
(protection from suffering, `Contract.cascadeSuffering`) passes it. The cascade's freedom step is the strict
weighing (`Contract.WeighedFreedomStrict`) applied to what step 1 leaves (`Contract.cascade_freedom`). -/
theorem not_mem_cascade_strict (I : Institutions C) (t : ℝ) {l : C.Law}
    (hfail : ¬ Contract.WeighedFreedomStrict C I.competent I.lift l)
    (hpass : ∃ l' ∈ Contract.cascadeSuffering C, Contract.WeighedFreedomStrict C I.competent I.lift l') :
    l ∉ Contract.Cascade C I t :=
  fun hl => hfail (Contract.cascade_freedom hpass hl)

/-- **(c) A law that fails the ex ante weighing, even in its weak form, is not kept by the cascade**, whenever some
law left by step 1 (`Contract.cascadeSuffering`) passes the cascade's freedom step (the strict weighing). A law that
fails the weak weighing fails the strict one too (`Contract.WeighedFreedomStrict.weighed`). -/
theorem not_mem_cascade (I : Institutions C) (t : ℝ) {l : C.Law}
    (hfail : ¬ Contract.WeighedFreedom C I.competent I.lift l)
    (hpass : ∃ l' ∈ Contract.cascadeSuffering C, Contract.WeighedFreedomStrict C I.competent I.lift l') :
    l ∉ Contract.Cascade C I t :=
  not_mem_cascade_strict I t (fun h => hfail h.weighed) hpass

/-- **(c) In doubt, freedom: verification whose expected loss is at most the capability's value keeps prohibition
out of the cascade.** Let prohibition give every position `v - V`, and leaky verification `v - c`, or `v - H` when a
misuse slips past it (premise X, chance `p`, progressive cost). If prohibition curtails the liberty `x` of `b`,
lifting it gives verification, and verification's expected loss is at most the capability's value,
`(1 - p) c + p H ≤ V`, then prohibition is not in the cascade's admissible set, whenever some law left by step 1
passes the freedom step. At a tie the strict weighing of the freedom step goes to freedom. -/
theorem prohibition_out_of_cascade_of_le (E : Concentration.Exposure C) (I : Institutions C) (t : ℝ)
    {lP lV : C.Law} {v V H c : ℝ} (hP : ∀ s b, C.welfare lP s b = v - V) (hV : E.Gives lV (v - c) (v - H))
    {b : W.Being} {x : W.Liberty} (hfree : ¬ C.free lP b x) (hlift : I.lift lP b x = lV) (hVf : lV ∈ C.feasible)
    (hu : (1 - E.p) * c + E.p * H ≤ V)
    (hpass : ∃ l' ∈ Contract.cascadeSuffering C, Contract.WeighedFreedomStrict C I.competent I.lift l') :
    lP ∉ Contract.Cascade C I t :=
  not_mem_cascade_strict I t (prohibition_fails_weighing_strict I hfree hlift hVf
    (Filter.Eventually.of_forall fun T => by
      rw [E.value_eq (gives_sure E hP), E.value_eq hV]
      exact mul_le_mul_of_nonneg_left (by simp only [Concentration.lv, id]; nlinarith)
        (Concentration.weight_nonneg C T))) hpass

/-- **(c) Verification that detects enough keeps prohibition out of the cascade.** Let prohibition give every
position `v - V`, and leaky verification `v - c`, or `v - H` when a misuse slips past it (premise X, chance `p`,
progressive cost). If prohibition curtails the liberty `x` of `b`, lifting it gives verification, and verification's
expected loss is below the capability's value, `(1 - p) c + p H < V` (detection above the threshold of
`detects_enough_iff`), then prohibition is not in the cascade's admissible set, whenever some law left by step 1
(`Contract.cascadeSuffering`) passes the freedom step (the strict weighing). This holds even where the veil alone
leaves both justified (`verification_prohibition_open`). -/
theorem prohibition_out_of_cascade (E : Concentration.Exposure C) (I : Institutions C) (t : ℝ) {lP lV : C.Law}
    {v V H c : ℝ} (hP : ∀ s b, C.welfare lP s b = v - V) (hV : E.Gives lV (v - c) (v - H)) {b : W.Being}
    {x : W.Liberty} (hfree : ¬ C.free lP b x) (hlift : I.lift lP b x = lV) (hVf : lV ∈ C.feasible)
    (hu : (1 - E.p) * c + E.p * H < V)
    (hpass : ∃ l' ∈ Contract.cascadeSuffering C, Contract.WeighedFreedomStrict C I.competent I.lift l') :
    lP ∉ Contract.Cascade C I t :=
  prohibition_out_of_cascade_of_le E I t hP hV hfree hlift hVf hu.le hpass

/-- **(c) An ordinary control fails the ex ante weighing.** If the control `lX` curtails the liberty `x` of `b`,
lifting it gives liability (`I.lift lX b x = lL`, feasible), and the utilitarian strictly prefers liability over every
long horizon (as where liability deters, `ordinary_liability_superior`), the control fails the ex ante weighing even in
its weak form: the expected protection is below the value of the freedom. -/
theorem ordinary_control_fails_weighing (I : Institutions C) {lX lL : C.Law} {b : W.Being} {x : W.Liberty}
    (hfree : ¬ C.free lX b x) (hlift : I.lift lX b x = lL) (hLf : lL ∈ C.feasible)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id lX < C.value T id lL) :
    ¬ Contract.WeighedFreedom C I.competent I.lift lX :=
  prohibition_fails_weighing I hfree hlift hLf hu

/-- **(c) An ordinary control fails the cascade's freedom step ("in doubt, freedom").** As
`ordinary_control_fails_weighing`, for the strict weighing (`Contract.WeighedFreedomStrict`): it suffices
that the utilitarian weakly prefers liability over every long enough horizon. -/
theorem ordinary_control_fails_weighing_strict (I : Institutions C) {lX lL : C.Law} {b : W.Being} {x : W.Liberty}
    (hfree : ¬ C.free lX b x) (hlift : I.lift lX b x = lL) (hLf : lL ∈ C.feasible)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id lX ≤ C.value T id lL) :
    ¬ Contract.WeighedFreedomStrict C I.competent I.lift lX :=
  prohibition_fails_weighing_strict I hfree hlift hLf hu

/-- **(c) The control is a proportionate measure where it protects (P2, derived form).** If the law `l` carries the
control `m` and is superior to the law without it (liability, `C.without l m`), as in `perfect_control`,
`leaky_control_superior` or `control_superior_longrun`, the control is suitable and not rejected. -/
theorem measure_kept {l : C.Law} {m : C.Measure} (h : C.Superior l (C.without l m)) :
    Contract.Suitable C l m ∧ Contract.NotRejected C l m := by
  refine ⟨?_, Contract.superior_asymm h⟩
  by_contra hns
  exact Contract.not_superior_of_le (fun s b => not_lt.1 fun hlt => hns ⟨s, b, hlt⟩) h

/-- **(c) An ordinary control is rejected as a measure.** If the law without the control (liability) is superior, as
in `ordinary_liability_superior`, the control fails P2's derived form. -/
theorem measure_rejected {l : C.Law} {m : C.Measure} (h : C.Superior (C.without l m) l) :
    ¬ Contract.NotRejected C l m :=
  fun hn => hn h

end Proportion

/-! ## 7. (d) Kind-blind: the control applies to the capability, never to the kind of being -/

section KindBlind

variable {W : World} {C : Contract W}

open Classical in
/-- **(d) Kind is no ground (every chooser; G2).** Let `lx` leave the actor `x`'s use of the capability to liability
and control the actor `y`'s, and `ly` the reverse (say `x` an individual and `y` an AI). Whatever their kinds, every
chooser values the two laws alike over every horizon: the leak each exemption leaves turns only on whether the exempt
actor is bad, which has the same chance for every actor. -/
theorem kind_rules_alike {x y : W.Being} (hx : W.actor x) (hy : W.actor y) {lx ly : C.Law} {g H : ℝ}
    (hlx : ∀ s b, C.welfare lx s b = if C.bad s x then g - H else g)
    (hly : ∀ s b, C.welfare ly s b = if C.bad s y then g - H else g) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ lx = C.value T φ ly := by
  rw [value_common hlx, value_common hly]
  congr 1
  simp only [apply_ite φ]
  exact Contract.same_chance hx hy _ _

open Classical in
/-- **(d) Neither kind rule is superior to the other.** -/
theorem kind_rules_not_superior {x y : W.Being} (hx : W.actor x) (hy : W.actor y) {lx ly : C.Law} {g H : ℝ}
    (hlx : ∀ s b, C.welfare lx s b = if C.bad s x then g - H else g)
    (hly : ∀ s b, C.welfare ly s b = if C.bad s y then g - H else g) : ¬ C.Superior lx ly := by
  rintro ⟨-, φ, -, h⟩
  obtain ⟨T, hT⟩ := h.exists
  rw [kind_rules_alike hx hy hlx hly T φ] at hT
  exact lt_irrefl _ hT

open Classical in
/-- **(d) The capability rule beats the kind rule (every chooser).** Let the kind rule `lK` exempt the actor `x` (its
misuse, if it is bad, costs every position `H`) and the capability rule `lCap` control it too, at a further cost `c`
to every position. If the control is worth it, `c` times the states' weight below `x`'s chance of being bad times
`H` (that is, `c < p H`), the capability rule is superior: every chooser weakly prefers it, the utilitarian
strictly. -/
theorem capability_rule_superior {x : W.Being} (hx : W.actor x) {lK lCap : C.Law} {g H c : ℝ}
    (hK : ∀ s b, C.welfare lK s b = if C.bad s x then g - H else g)
    (hCap : ∀ s b, C.welfare lCap s b = g - c) (hc : c * Contract.mass C < Contract.pBad C x * H) :
    C.Superior lCap lK := by
  unfold Contract.mass at hc
  have hP0 : 0 < Contract.pBad C x := Contract.pBad_pos hx
  have hPM : Contract.pBad C x ≤ ∑ s ∈ C.states, C.prob s :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => (C.prob_pos s).le
  have hM0 : 0 < ∑ s ∈ C.states, C.prob s := lt_of_lt_of_le hP0 hPM
  have hS : ∀ φ : ℝ → ℝ, ∑ s ∈ C.states, C.prob s * φ (if C.bad s x then g - H else g) =
      (∑ s ∈ C.states, C.prob s - Contract.pBad C x) * φ g + Contract.pBad C x * φ (g - H) := by
    intro φ
    simp only [apply_ite φ]
    rw [Contract.sum_ite_bad]
    ring
  have hC : ∀ φ : ℝ → ℝ, ∑ s ∈ C.states, C.prob s * φ (g - c) = (∑ s ∈ C.states, C.prob s) * φ (g - c) := by
    intro φ
    rw [Finset.sum_mul]
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [value_common hK, value_common hCap, hS, hC]
    exact mul_le_mul_of_nonneg_left (weighted_le_sure hφ hP0.le hPM hM0 (by nlinarith))
      (Finset.sum_nonneg fun b _ => (C.chance_pos b).le)
  · filter_upwards [Filter.eventually_ge_atTop (W.gen x)] with T hT
    rw [value_common hK, value_common hCap, hS, hC]
    have hw : 0 < ∑ b ∈ W.upto T, C.chance b :=
      Finset.sum_pos (fun b _ => C.chance_pos b) ⟨x, W.mem_upto.2 hT⟩
    refine mul_lt_mul_of_pos_left ?_ hw
    simp only [id]
    nlinarith

open Classical in
/-- **(d) The kind rule is never the utilitarian's best (any correlation between actors).** Compare the kind rule
`lK` (control `y`, exempt `x`), the capability rule `lCap` (control both, a further cost `c`) and no control `lNone`
(save the cost `c` of controlling `y`; a misuse by `x` or by `y` costs `H`). Over every horizon, twice the kind rule's
utilitarian value is at most the sum of the other two: it is never strictly better than both. -/
theorem kind_rule_util {x y : W.Being} (hx : W.actor x) (hy : W.actor y) {lK lCap lNone : C.Law} {g H c : ℝ}
    (hK : ∀ s b, C.welfare lK s b = if C.bad s x then g - H else g)
    (hCap : ∀ s b, C.welfare lCap s b = g - c)
    (hNone : ∀ s b, C.welfare lNone s b = if C.bad s x ∨ C.bad s y then g + c - H else g + c)
    (hH : 0 ≤ H) (T : ℕ) : 2 * C.value T id lK ≤ C.value T id lCap + C.value T id lNone := by
  rw [value_common hK, value_common hCap, value_common hNone]
  have hw : 0 ≤ ∑ b ∈ W.upto T, C.chance b := Finset.sum_nonneg fun b _ => (C.chance_pos b).le
  have hbound : ∀ s ∈ C.states, C.prob s * (g + c - H * (if C.bad s x then 1 else 0) -
      H * (if C.bad s y then 1 else 0)) ≤
      C.prob s * id (if C.bad s x ∨ C.bad s y then g + c - H else g + c) := by
    intro s _
    refine mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
    simp only [id]
    by_cases h1 : C.bad s x <;> by_cases h2 : C.bad s y <;> simp [h1, h2, hH]
  have hsx := Contract.sum_ite_bad (C := C) x 1 0
  have hsy := Contract.sum_ite_bad (C := C) y 1 0
  have hxy : Contract.pBad C x = Contract.pBad C y := C.bad_chance_eq x y hx hy
  have e1 : ∑ s ∈ C.states, C.prob s * (g + c - H * (if C.bad s x then 1 else 0) -
      H * (if C.bad s y then 1 else 0)) =
      (g + c) * ∑ s ∈ C.states, C.prob s - H * ∑ s ∈ C.states, C.prob s * (if C.bad s x then 1 else 0) -
        H * ∑ s ∈ C.states, C.prob s * (if C.bad s y then 1 else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have e2 : ∑ s ∈ C.states, C.prob s * id (g - c) = (g - c) * ∑ s ∈ C.states, C.prob s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by simp only [id]; ring
  have e3 : ∑ s ∈ C.states, C.prob s * id (if C.bad s x then g - H else g) =
      Contract.pBad C x * (g - H) + (∑ s ∈ C.states, C.prob s - Contract.pBad C x) * g := by
    simp only [id]
    exact Contract.sum_ite_bad x (g - H) g
  have hsum := Finset.sum_le_sum hbound
  rw [e1, hsx, hsy, ← hxy] at hsum
  have key : 2 * ∑ s ∈ C.states, C.prob s * id (if C.bad s x then g - H else g) ≤
      ∑ s ∈ C.states, C.prob s * id (g - c) +
        ∑ s ∈ C.states, C.prob s * id (if C.bad s x ∨ C.bad s y then g + c - H else g + c) := by
    rw [e2, e3]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key hw]

/-- The expected loss from controlling the users `S` among the capability's users `U` (clean model): each controlled
user costs `c u`; each uncontrolled one, bad with the chance `p` that G2 makes the same for every actor, does harm
`h u`. -/
noncomputable def ctrlLoss {ι : Type*} [DecidableEq ι] (U S : Finset ι) (c h : ι → ℝ) (p : ℝ) : ℝ :=
  ∑ u ∈ U, if u ∈ S then c u else p * h u

/-- **(d) The best control set is drawn by capability alone.** Controlling exactly the users for whom control costs
less than the expected harm, `c u < p h u`, is at least as good as any other set, in particular any set drawn by
kind: the best rule depends on each user's capability (its cost and harm) and on `p`, which is the same for every
kind of being. -/
theorem best_by_capability {ι : Type*} [DecidableEq ι] (U S : Finset ι) (c h : ι → ℝ) (p : ℝ) :
    ctrlLoss U (U.filter fun u => c u < p * h u) c h p ≤ ctrlLoss U S c h p := by
  unfold ctrlLoss
  refine Finset.sum_le_sum fun u hu => ?_
  by_cases h1 : c u < p * h u
  · rw [ite_eq_left (Finset.mem_filter.2 ⟨hu, h1⟩)]
    split_ifs <;> linarith
  · rw [ite_eq_right (show u ∉ U.filter (fun u => c u < p * h u) from fun hm => h1 (Finset.mem_filter.1 hm).2)]
    split_ifs <;> linarith

end KindBlind

/-! ## 8. Models: every axiom of `Lex.Axioms` holds; the premises are consistent, and needed -/

namespace Models

/-- **The model worlds.** In each generation `g i` (`i : ι`) an individual `(i, 0)` and an AI living purely in
cyberspace `(i, 1)`, all on Earth and all actors, with one company of all of them. With `ι = Unit` there is one
generation; with `ι = ℕ` and `g = id` the future never ends. -/
abbrev world (ι : Type) [Inhabited ι] (g : ι → ℕ) (hfin : ∀ T, {i | g i ≤ T}.Finite) : World where
  Being := ι × Fin 2
  Entity := Unit
  kind b := if b.2 = 0 then .human else .ai
  substrate b := if b.2 = 0 then .body else .cyber
  place _ := .earth
  gen b := g b.1
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := ι × Fin 2
  lineage b := b
  lives b := by by_cases h : b.2 = 0 <;> simp [h, Kind.Lives]
  entity_backed _ := ⟨(default, 0), Set.mem_univ _⟩
  animal_sentient _ _ := trivial
  animal_not_party b h := by by_cases h' : b.2 = 0 <;> simp [h'] at h
  earth_now _ _ := rfl
  finite_upto T := ((hfin T).prod Set.finite_univ).subset fun _ hb => ⟨hb, Set.mem_univ _⟩
  lineage_kind b b' h := by rw [show b = b' from h]
  finite_lineage L := (Set.finite_singleton L).subset fun _ hb => hb
  lineage_single _ _ h _ := h

/-- The chances of the model's states `(i, e)`: the actors with index `i` are bad (each actor with chance one half,
G2), and `e = 1` (chance `p`) when a bad actor's misuse would strike. -/
noncomputable def prob (p : ℝ) (s : Fin 2 × Fin 2) : ℝ := if s.2 = 1 then p / 2 else (1 - p) / 2

/-- The model's states all have positive chance. -/
theorem prob_pos {p : ℝ} (hp : 0 < p ∧ p < 1) (s : Fin 2 × Fin 2) : 0 < prob p s := by
  unfold prob
  split_ifs <;> linarith [hp.1, hp.2]

/-- The model's chances add up to one. -/
theorem prob_sum (p : ℝ) : ∑ s : Fin 2 × Fin 2, prob p s = 1 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, prob]
  ring

/-- **The model contracts.** The laws are `L`, all feasible; under the law `l` a being of generation `n` gets
`w l s n` in the state `s` (at most 1). Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev contract (ι : Type) [Inhabited ι] [DecidableEq ι] (g : ι → ℕ)
    (hfin : ∀ T, {i | g i ≤ T}.Finite) (L : Type) (p : ℝ) (hp : 0 < p ∧ p < 1)
    (w : L → Fin 2 × Fin 2 → ℕ → ℝ) (hw : ∀ l s n, w l s n ≤ 1) : Contract (world ι g hfin) where
  Law := L
  feasible := Set.univ
  State := Fin 2 × Fin 2
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob := prob p
  prob_pos := prob_pos hp
  bad s b := b.2 = s.1
  bad_actor _ _ _ := trivial
  some_bad s := ⟨(default, s.1), rfl⟩
  some_good s := ⟨(default, s.1 + 1), trivial, (by decide : ∀ i : Fin 2, ¬ (i + 1 = i)) s.1⟩
  bad_possible b _ := ⟨⟨(b.2, 0), rfl⟩, ⟨(b.2 + 1, 0), (by decide : ∀ i : Fin 2, ¬ (i = i + 1)) b.2⟩⟩
  bad_chance_eq b b' _ _ := by
    obtain ⟨n, i⟩ := b
    obtain ⟨n', i'⟩ := b'
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases i <;> fin_cases i' <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, prob]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by
    rw [show ((world ι g hfin).finite_lineage L).toFinset = {L} by ext b; simp]
    simp
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower b _ h _ := by exfalso; by_cases h' : b.2 = 0 <;> simp [h'] at h
  welfare l s b := w l s (g b.1)
  suffering l s b := 1 - w l s (g b.1)
  share _ _ _ := 0
  good _ x _ := x + 1
  env _ _ _ _ := 0
  use _ _ _ _ := 0
  regen _ x := x
  suffering_nonneg l s b := by linarith [hw l s (g b.1)]
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := by ring
  good_mono_share _ _ := fun _ _ h => by simpa using h
  good_mono_env _ _ := fun _ _ _ => le_rfl
  use_nonneg _ _ _ _ := le_rfl
  env_nonneg _ _ _ _ := le_rfl
  env_step _ _ _ _ := by ring
  regen_mono _ := fun _ _ h => h
  share_nonneg _ _ _ := le_rfl
  budget _ _ _ _ _ _ := by simp
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := w l s (g b.1)
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by
    rw [Finset.sum_filter]
    simp only [↓reduceIte]
    have : 0 < ∑ s : Fin 2 × Fin 2, prob p s := Finset.sum_pos (fun s _ => prob_pos hp s) Finset.univ_nonempty
    linarith
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ h _ := h
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := False
  needs _ _ := ∅
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := subset_rfl

/-- **An exposure of a model contract** (premise X): the event `ev` of the state alone, with chance `pe`, strikes
every being alike. -/
noncomputable def expo {ι : Type} [Inhabited ι] [DecidableEq ι] {g : ι → ℕ} {hfin : ∀ T, {i | g i ≤ T}.Finite}
    {L : Type} {p : ℝ} {hp : 0 < p ∧ p < 1} {w : L → Fin 2 × Fin 2 → ℕ → ℝ} {hw : ∀ l s n, w l s n ≤ 1}
    (ev : Fin 2 × Fin 2 → Prop) [DecidablePred ev] (pe : ℝ) (hpe : ∑ s ∈ Finset.univ.filter ev, prob p s = pe) :
    Concentration.Exposure (contract ι g hfin L p hp w hw) where
  exposed s _ := ev s
  p := pe
  uniform _ := by
    have h1 : ∑ s ∈ (Finset.univ : Finset (Fin 2 × Fin 2)), prob p s = 1 := prob_sum p
    show _ = pe * ∑ s ∈ (Finset.univ : Finset (Fin 2 × Fin 2)), prob p s
    rw [h1, mul_one]
    convert hpe
  inhabited := ⟨(0, 0)⟩

/-- The event "a misuse strikes" (`e = 1`) has chance one half. -/
theorem chance_strike : ∑ s ∈ Finset.univ.filter (fun s : Fin 2 × Fin 2 => s.2 = 1), prob (1 / 2) s = 1 / 2 := by
  rw [Finset.sum_filter]
  simp [Fintype.sum_prod_type, prob]
  norm_num

/-- The event "a misuse strikes and slips past the control" (`e = 1`, `i = 0`) has chance one quarter. -/
theorem chance_slip :
    ∑ s ∈ Finset.univ.filter (fun s : Fin 2 × Fin 2 => s.2 = 1 ∧ s.1 = 0), prob (1 / 2) s = 1 / 4 := by
  rw [Finset.sum_filter]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, prob]
  norm_num

/-- The chance one half lies in `(0, 1)`. -/
theorem half_mem : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := ⟨by norm_num, by norm_num⟩

/-- One generation. -/
theorem finU : ∀ T, {i : Unit | (fun _ => 0) i ≤ T}.Finite := fun _ => Set.toFinite _

/-! ### Model A: a dangerous capability, liability against perfect control -/

/-- Model A's laws: liability (`true`) gives every being 1, or 0 when a bad actor's undeterred misuse strikes (chance
one half); perfect control (`false`) gives `1 - c` for sure. -/
noncomputable def wA (c : ℝ) (l : Bool) (s : Fin 2 × Fin 2) (_ : ℕ) : ℝ :=
  if l then (if s.2 = 1 then 0 else 1) else 1 - c

/-- Model A's welfare is at most 1, as the model contracts require. -/
theorem wA_le {c : ℝ} (hc : 0 ≤ c) (l : Bool) (s : Fin 2 × Fin 2) (n : ℕ) : wA c l s n ≤ 1 := by
  unfold wA; split_ifs <;> linarith

/-- Model A's contract. -/
noncomputable abbrev CA (c : ℝ) (hc : 0 ≤ c) :=
  contract Unit (fun _ => 0) finU Bool (1 / 2) half_mem (wA c) (wA_le hc)

/-- Model A's exposure to an undeterred misuse: chance one half. -/
noncomputable abbrev EA (c : ℝ) (hc : 0 ≤ c) : Concentration.Exposure (CA c hc) :=
  expo (fun s => s.2 = 1) (1 / 2) chance_strike

/-- Under liability in model A every being gets 1, or 0 when an undeterred misuse strikes. -/
theorem gives_A (c : ℝ) (hc : 0 ≤ c) : (EA c hc).Gives true 1 (1 - 1) :=
  gives_of _ (fun s _ hs => by
      have h : s.2 = 1 := hs
      show wA c true s 0 = 1 - 1
      simp [wA, h])
    (fun s _ hs => by
      have h : ¬ s.2 = 1 := hs
      show wA c true s 0 = 1
      simp [wA, h])

/-- Under perfect control in model A every being gets `1 - c` for sure. -/
theorem control_A (c : ℝ) (hc : 0 ≤ c) : ∀ s b, (CA c hc).welfare false s b = 1 - c := fun s _ => by
  show wA c false s 0 = 1 - c
  simp [wA]

/-- **Model A, a cheap control (consistency of (a)).** In a world of `Lex.Axioms` with an individual and an AI, a
misuse that liability cannot deter strikes with chance one half and costs 1; perfect control costs `1/4 < p H = 1/2`.
Control is superior to liability and justified; liability is not justified. -/
theorem modelA_cheap :
    (CA (1 / 4) (by norm_num)).Superior false true ∧ ¬ (CA (1 / 4) (by norm_num)).Justified true ∧
      (CA (1 / 4) (by norm_num)).Justified false := by
  have h := (perfect_control (EA (1 / 4) (by norm_num)) (gives_A _ _) (control_A _ _) (Set.mem_univ _)
    (Set.mem_univ _) (by norm_num) (by norm_num)).1 (by show (1 : ℝ) / 4 < 1 / 2 * 1; norm_num)
  refine ⟨h.1, h.2, Set.mem_univ _, fun l _ hs => ?_⟩
  cases l
  · exact Contract.superior_irrefl _ hs
  · exact Contract.superior_asymm h.1 hs

/-- **Model A, a dear control: the veil is silent (the cost condition is needed).** With the control costing
`3/4`, between `p H = 1/2` and `H = 1`, both liability and control are justified: the utilitarian prefers liability,
the maximin chooser control. -/
theorem modelA_dear :
    (CA (3 / 4) (by norm_num)).Justified true ∧ (CA (3 / 4) (by norm_num)).Justified false :=
  (perfect_control (EA (3 / 4) (by norm_num)) (gives_A _ _) (control_A _ _) (Set.mem_univ _)
    (Set.mem_univ _) (by norm_num) (by norm_num)).2.2 (fun l _ => by cases l <;> simp)
    (by show (0 : ℝ) < 1 / 2; norm_num) (by show (1 : ℝ) / 2 * 1 < 3 / 4; norm_num) (by norm_num)

/-! ### Models P and R: leaky control, with progressive and with regressive cost -/

/-- Laws: liability (`true`) as in model A; leaky control (`false`) lets a misuse slip with chance one quarter
(`e = 1` and `i = 0`) and costs `1/8`: to the protected only (`prog = true`) or to everyone (`prog = false`). -/
noncomputable def wL (prog : Bool) (l : Bool) (s : Fin 2 × Fin 2) (_ : ℕ) : ℝ :=
  if l then (if s.2 = 1 then 0 else 1)
  else if s.2 = 1 ∧ s.1 = 0 then (if prog then 0 else -(1 / 8)) else 1 - 1 / 8

/-- Models P and R: welfare is at most 1. -/
theorem wL_le (prog l : Bool) (s : Fin 2 × Fin 2) (n : ℕ) : wL prog l s n ≤ 1 := by
  unfold wL; split_ifs <;> norm_num

/-- The contract of models P (`prog = true`) and R (`prog = false`). -/
noncomputable abbrev CL (prog : Bool) := contract Unit (fun _ => 0) finU Bool (1 / 2) half_mem (wL prog) (wL_le prog)

/-- Exposure to an undeterred misuse under liability: chance one half. -/
noncomputable abbrev EL1 (prog : Bool) : Concentration.Exposure (CL prog) := expo (fun s => s.2 = 1) (1 / 2) chance_strike

/-- Exposure to a misuse that slips past the control: chance one quarter. -/
noncomputable abbrev EL2 (prog : Bool) : Concentration.Exposure (CL prog) :=
  expo (fun s => s.2 = 1 ∧ s.1 = 0) (1 / 4) chance_slip

/-- Under liability in models P and R every being gets 1, or 0 when an undeterred misuse strikes. -/
theorem gives_L1 (prog : Bool) : (EL1 prog).Gives true 1 (1 - 1) :=
  gives_of _ (fun s _ hs => by
      have h : s.2 = 1 := hs
      show wL prog true s 0 = 1 - 1
      simp [wL, h])
    (fun s _ hs => by
      have h : ¬ s.2 = 1 := hs
      show wL prog true s 0 = 1
      simp [wL, h])

/-- **Model P (consistency of progressive cost).** A leaky control (slip chance `1/4`, against `1/2` under
liability) costing `1/8` to the protected only: `(1 - 1/4) · 1/8 < (1/2 - 1/4) · 1`, so control is superior and
justified, and liability is not justified. -/
theorem modelP :
    (CL true).Superior false true ∧ ¬ (CL true).Justified true ∧ (CL true).Justified false := by
  have hX : (EL2 true).Gives false (1 - 1 / 8) (1 - 1) :=
    gives_of _ (fun s _ hs => by
        have h : s.2 = 1 ∧ s.1 = 0 := hs
        show wL true false s 0 = 1 - 1
        simp [wL, h])
      (fun s _ hs => by
        have h : ¬ (s.2 = 1 ∧ s.1 = 0) := hs
        show wL true false s 0 = 1 - 1 / 8
        simp only [wL, Bool.false_eq_true, ↓reduceIte, ite_eq_right h])
  have hs : (CL true).Superior false true :=
    leaky_control_superior (EL1 true) (EL2 true) (gives_L1 true) hX (by norm_num) (by norm_num)
      (by show (1 - (1 : ℝ) / 4) * (1 / 8) < (1 / 2 - 1 / 4) * 1; norm_num)
  refine ⟨hs, fun hJ => hJ.2 false (Set.mem_univ _) hs, Set.mem_univ _, fun l _ h => ?_⟩
  cases l
  · exact Contract.superior_irrefl _ h
  · exact Contract.superior_asymm hs h

/-- **Model R (progressive cost is needed).** The same control with its cost `1/8` charged also to the victims of a
slipped misuse. Every other hypothesis of `leaky_control_superior` holds (the utilitarian gain is the same), yet
liability is justified: the maximin chooser objects (`regressive_maximin_objects`). Control is justified too. -/
theorem modelR :
    (1 - (1 : ℝ) / 4) * (1 / 8) < (1 / 2 - 1 / 4) * 1 ∧ (CL false).Justified true ∧ (CL false).Justified false := by
  have hX : (EL2 false).Gives false (1 - 1 / 8) (1 - 1 / 8 - 1) :=
    gives_of _ (fun s _ hs => by
        have h : s.2 = 1 ∧ s.1 = 0 := hs
        show wL false false s 0 = 1 - 1 / 8 - 1
        simp [wL, h])
      (fun s _ hs => by
        have h : ¬ (s.2 = 1 ∧ s.1 = 0) := hs
        show wL false false s 0 = 1 - 1 / 8
        simp only [wL, Bool.false_eq_true, ↓reduceIte, ite_eq_right h])
  have hno := regressive_maximin_objects (EL1 false) (EL2 false) (gives_L1 false) hX (by norm_num) (by norm_num)
    (by show (0 : ℝ) < 1 / 4; norm_num)
  refine ⟨by norm_num, ⟨Set.mem_univ _, fun l _ h => ?_⟩, ⟨Set.mem_univ _, fun l _ h => ?_⟩⟩
  · cases l
    · exact hno h
    · exact Contract.superior_irrefl _ h
  · cases l
    · exact Contract.superior_irrefl _ h
    · exact not_superior_of_lv_lt (EL1 false) (EL2 false) (gives_L1 false) hX chooser_id
        (by show lv id (1 / 2) 1 (1 - 1) < lv id (1 / 4) (1 - 1 / 8) (1 - 1 / 8 - 1)
            simp only [Concentration.lv, id]; norm_num) h

/-! ### Model V: verification against prohibition -/

/-- Laws: prohibition (`true`) costs every honest user the capability's value `1/2`; leaky verification (`false`)
lets a misuse (harm 1) slip with chance one quarter and costs `1/8` to the protected. -/
noncomputable def wV (l : Bool) (s : Fin 2 × Fin 2) (_ : ℕ) : ℝ :=
  if l then 1 - 1 / 2 else if s.2 = 1 ∧ s.1 = 0 then 0 else 1 - 1 / 8

/-- Model V: welfare is at most 1. -/
theorem wV_le (l : Bool) (s : Fin 2 × Fin 2) (n : ℕ) : wV l s n ≤ 1 := by
  unfold wV; split_ifs <;> norm_num

/-- Model V's contract. -/
noncomputable abbrev CV := contract Unit (fun _ => 0) finU Bool (1 / 2) half_mem wV wV_le

/-- **Model V (verification against prohibition: the veil is silent where a slip is worse than the loss).** A slipped
misuse (harm 1) is worse than losing the capability (`1/2`), and verification's expected loss
(`3/4 · 1/8 + 1/4 = 11/32`) is below `1/2`. Both prohibition and verification are justified: the maximin chooser
blocks verification, the utilitarian blocks prohibition. The cascade's freedom step then decides
(`prohibition_fails_weighing_strict`, `prohibition_out_of_cascade`). -/
theorem modelV : CV.Justified true ∧ CV.Justified false := by
  have hV : (expo (fun s => s.2 = 1 ∧ s.1 = 0) (1 / 4) chance_slip : Concentration.Exposure CV).Gives false
      (1 - 1 / 8) (1 - 1) :=
    gives_of _ (fun s _ hs => by
        have h : s.2 = 1 ∧ s.1 = 0 := hs
        show wV false s 0 = 1 - 1
        simp [wV, h])
      (fun s _ hs => by
        have h : ¬ (s.2 = 1 ∧ s.1 = 0) := hs
        show wV false s 0 = 1 - 1 / 8
        simp only [wV, Bool.false_eq_true, ↓reduceIte, ite_eq_right h])
  exact verification_prohibition_open _ (fun s _ => by show wV true s 0 = 1 - 1 / 2; simp [wV]) hV
    (Set.mem_univ _) (Set.mem_univ _) (fun l _ => by cases l <;> simp) (by norm_num)
    (by show (0 : ℝ) < 1 / 4; norm_num) (by show (1 - (1 : ℝ) / 4) * (1 / 8) + 1 / 4 * 1 < 1 / 2; norm_num)

/-! ### Model D: kind-blind control -/

/-- Laws: `0` exempts the individual `x = ((), 0)` (bad in the states `i = 0`) and controls the AI; `1` exempts the AI
`y = ((), 1)` (bad when `i = 1`) and controls the individual; `2` controls both, at a further cost `1/4`. An exempt
bad actor's misuse costs every being 1. -/
noncomputable def wD (l : Fin 3) (s : Fin 2 × Fin 2) (_ : ℕ) : ℝ :=
  if l = 0 then (if s.1 = 0 then 0 else 1) else if l = 1 then (if s.1 = 1 then 0 else 1) else 1 - 1 / 4

/-- Model D: welfare is at most 1. -/
theorem wD_le (l : Fin 3) (s : Fin 2 × Fin 2) (n : ℕ) : wD l s n ≤ 1 := by
  unfold wD; split_ifs <;> norm_num

/-- Model D's contract. -/
noncomputable abbrev CD := contract Unit (fun _ => 0) finU (Fin 3) (1 / 2) half_mem wD wD_le

/-- The individual of model D. -/
abbrev xD : (world Unit (fun _ => 0) finU).Being := ((), 0)

/-- The AI of model D. -/
abbrev yD : (world Unit (fun _ => 0) finU).Being := ((), 1)

/-- Model D's kind rules give 0 when the exempt actor is bad, 1 otherwise (the `if` decided classically, as in
`capability_rule_superior`). -/
theorem wD_kind (j : Fin 2) (l : Fin 3) (hl : l = 0 ∧ j = 0 ∨ l = 1 ∧ j = 1) :
    ∀ s b, CD.welfare l s b = @ite ℝ (CD.bad s ((), j)) (Classical.propDecidable _) (1 - 1) 1 := by
  intro s b
  show wD l s 0 = _
  have hb : CD.bad s ((), j) ↔ s.1 = j := ⟨fun h => h.symm, fun h => h.symm⟩
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases h : s.1 = 0
    · rw [ite_eq_left (hb.2 h)]; simp [wD, h]
    · rw [ite_eq_right (fun h' => h (hb.1 h'))]; simp [wD, h]
  · by_cases h : s.1 = 1
    · rw [ite_eq_left (hb.2 h)]; simp [wD, h]
    · rw [ite_eq_right (fun h' => h (hb.1 h'))]; simp [wD, h]

open Classical in
/-- **Model D (kind-blind).** An individual and an AI hold the same dangerous capability. Exempting the individual
and controlling the AI, or the reverse, is worth the same to every chooser (`kind_rules_alike`); controlling both
(`c = 1/4 < p H = 1/2`) is superior to either kind rule, so neither kind rule is justified, and the capability rule
is. -/
theorem modelD : ((world Unit (fun _ => 0) finU).kind xD = Kind.human ∧
      (world Unit (fun _ => 0) finU).kind yD = Kind.ai) ∧ (∀ T φ, CD.value T φ 0 = CD.value T φ 1) ∧
    CD.Superior 2 0 ∧ CD.Superior 2 1 ∧ ¬ CD.Justified 0 ∧ ¬ CD.Justified 1 ∧ CD.Justified 2 := by
  have h0 := wD_kind 0 0 (Or.inl ⟨rfl, rfl⟩)
  have h1 := wD_kind 1 1 (Or.inr ⟨rfl, rfl⟩)
  have h2 : ∀ s b, CD.welfare 2 s b = 1 - 1 / 4 := fun s _ => by show wD 2 s 0 = _; simp [wD]
  have hpb : ∀ j : Fin 2, (1 / 4 : ℝ) * Contract.mass CD < Contract.pBad CD ((), j) * 1 := by
    intro j
    unfold Contract.mass Contract.pBad
    rw [Finset.sum_filter]
    fin_cases j <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, prob] <;> norm_num
  have s0 := capability_rule_superior (C := CD) (x := ((), 0)) trivial h0 h2 (hpb 0)
  have s1 := capability_rule_superior (C := CD) (x := ((), 1)) trivial h1 h2 (hpb 1)
  refine ⟨⟨rfl, rfl⟩, fun T φ => kind_rules_alike trivial trivial h0 h1 T φ, s0, s1,
    fun hJ => hJ.2 2 (Set.mem_univ _) s0, fun hJ => hJ.2 2 (Set.mem_univ _) s1, Set.mem_univ _, fun l _ h => ?_⟩
  fin_cases l
  · exact Contract.superior_asymm s0 h
  · exact Contract.superior_asymm s1 h
  · exact Contract.superior_irrefl _ h

/-! ### Models E, ER and E1: a catastrophe over generations (premises A and F) -/

/-- The endless world: generation `n` for every `n`. -/
theorem finN : ∀ T, {i : ℕ | id i ≤ T}.Finite := fun T => Set.finite_le_nat T

/-- Irreversible exposure: a being of generation `n ≥ 1` always lives after a catastrophe (the hazard recurs and has
struck by then); generation 0 does when the present misuse strikes (`e = 1`). -/
def aftI (s : Fin 2 × Fin 2) (n : ℕ) : Bool := decide (s.2 = 1) || decide (1 ≤ n)

/-- Reversible exposure (or a hazard that strikes once): every generation lives after a catastrophe exactly when the
present misuse strikes. -/
def aftR (s : Fin 2 × Fin 2) (_ : ℕ) : Bool := decide (s.2 = 1)

/-- The chance of irreversible exposure: one half in generation 0, then 1. -/
noncomputable def qI (n : ℕ) : ℝ := if n = 0 then 1 / 2 else 1

/-- Laws: liability (`true`) gives 1 before a catastrophe and 0 after; control (`false`) gives `1/4` for sure (cost
`3/4`, more than the one-generation expected harm `1/2`, less than the harm 1). -/
noncomputable def wE (aft : Fin 2 × Fin 2 → ℕ → Bool) (l : Bool) (s : Fin 2 × Fin 2) (n : ℕ) : ℝ :=
  if l then (if aft s n then 0 else 1) else 1 / 4

/-- Models E, ER, E1: welfare is at most 1. -/
theorem wE_le (aft : Fin 2 × Fin 2 → ℕ → Bool) (l : Bool) (s : Fin 2 × Fin 2) (n : ℕ) : wE aft l s n ≤ 1 := by
  unfold wE; split_ifs <;> norm_num

/-- The hazard of a generational model (premise X′). -/
noncomputable def hz (ι : Type) [Inhabited ι] [DecidableEq ι] (g : ι → ℕ) (hfin : ∀ T, {i | g i ≤ T}.Finite)
    (aft : Fin 2 × Fin 2 → ℕ → Bool) (qf : ℕ → ℝ) (hqf : ∀ n, 0 ≤ qf n ∧ qf n ≤ 1)
    (huni : ∀ n, ∑ s ∈ Finset.univ.filter (fun s => aft s n), prob (1 / 2) s = qf n) :
    Hazard (contract ι g hfin Bool (1 / 2) half_mem (wE aft) (wE_le aft)) where
  after s b := aft s (g b.1)
  q := qf
  uniform b := by
    show ∑ s ∈ Finset.univ.filter (fun s => aft s (g b.1)), prob (1 / 2) s =
      qf (g b.1) * ∑ s : Fin 2 × Fin 2, prob (1 / 2) s
    rw [huni, prob_sum, mul_one]
  q_mem := hqf
  inhabited := ⟨(0, 0)⟩

/-- The chances of irreversible exposure are chances. -/
theorem qI_mem (n : ℕ) : 0 ≤ qI n ∧ qI n ≤ 1 := by
  unfold qI; split_ifs <;> norm_num

/-- Irreversible exposure has chance `qI`. -/
theorem huniI (n : ℕ) : ∑ s ∈ Finset.univ.filter (fun s => aftI s n), prob (1 / 2) s = qI n := by
  rw [Finset.sum_filter]
  cases n with
  | zero => simp [aftI, qI, Fintype.sum_prod_type, prob]; norm_num
  | succ k => simp [aftI, qI, Fintype.sum_prod_type, prob]; norm_num

/-- Reversible exposure has chance one half in every generation. -/
theorem huniR (n : ℕ) : ∑ s ∈ Finset.univ.filter (fun s => aftR s n), prob (1 / 2) s = (fun _ => 1 / 2) n := by
  rw [Finset.sum_filter]
  simp [aftR, Fintype.sum_prod_type, prob]
  norm_num

/-- Model E: the endless world with irreversible exposure. -/
noncomputable abbrev CE := contract ℕ id finN Bool (1 / 2) half_mem (wE aftI) (wE_le aftI)

/-- Model E's hazard. -/
noncomputable abbrev ZE : Hazard CE := hz ℕ id finN aftI qI qI_mem huniI

/-- Model ER: the endless world with reversible exposure. -/
noncomputable abbrev CER := contract ℕ id finN Bool (1 / 2) half_mem (wE aftR) (wE_le aftR)

/-- Model ER's hazard. -/
noncomputable abbrev ZER : Hazard CER :=
  hz ℕ id finN aftR (fun _ => 1 / 2) (fun _ => ⟨by norm_num, by norm_num⟩) huniR

/-- Model E1: one generation with the same exposure as model E. -/
noncomputable abbrev CE1 := contract Unit (fun _ => 0) finU Bool (1 / 2) half_mem (wE aftI) (wE_le aftI)

/-- Model E1's hazard. -/
noncomputable abbrev ZE1 : Hazard CE1 := hz Unit (fun _ => 0) finU aftI qI qI_mem huniI

/-- In the endless world every generation has weight 2 (two beings of chance 1). -/
theorem genW_endless (aft : Fin 2 × Fin 2 → ℕ → Bool) (n : ℕ) :
    genW (contract ℕ id finN Bool (1 / 2) half_mem (wE aft) (wE_le aft)) n = 2 := by
  unfold genW
  have e : ((world ℕ id finN).upto n).filter (fun b => (world ℕ id finN).gen b = n) = {(n, 0), (n, 1)} := by
    ext ⟨k, i⟩
    simp only [Finset.mem_filter, World.upto, Set.Finite.mem_toFinset, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    show (k ≤ n ∧ k = n) ↔ (k = n ∧ i = 0) ∨ (k = n ∧ i = 1)
    fin_cases i <;> simp <;> omega
  rw [e, Finset.sum_pair (by simp)]
  norm_num

/-- In the endless world the future continues (premise F). -/
theorem continues_endless (aft : Fin 2 × Fin 2 → ℕ → Bool) :
    Continues (contract ℕ id finN Bool (1 / 2) half_mem (wE aft) (wE_le aft)) := by
  unfold Continues
  have hle : ∀ T : ℕ, (T : ℝ) ≤ ∑ b ∈ (world ℕ id finN).upto T,
      (contract ℕ id finN Bool (1 / 2) half_mem (wE aft) (wE_le aft)).chance b := by
    intro T
    rw [← mass_genW, Catastrophe.mass]
    simp only [genW_endless]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    linarith
  exact Filter.tendsto_atTop_mono hle tendsto_natCast_atTop_atTop

/-- Premise A holds for irreversible exposure, with chance one half. -/
theorem accumulates_qI {W : World} {C : Contract W} (Z : Hazard C) (hZ : Z.q = qI) : Accumulates Z (1 / 2) := by
  refine ⟨by norm_num, by norm_num, fun n => ?_⟩
  rw [hZ]
  unfold qI
  split_ifs with h
  · subst h; norm_num
  · rw [sub_self]; positivity

/-- Under liability in the generational models a being gets 1 before a catastrophe and 0 after one. -/
theorem liability_E {aft : Fin 2 × Fin 2 → ℕ → Bool} {ι : Type} [Inhabited ι] [DecidableEq ι] {g : ι → ℕ}
    {hfin : ∀ T, {i | g i ≤ T}.Finite} {qf : ℕ → ℝ} {hqf : ∀ n, 0 ≤ qf n ∧ qf n ≤ 1}
    {huni : ∀ n, ∑ s ∈ Finset.univ.filter (fun s => aft s n), prob (1 / 2) s = qf n} :
    ∀ s b, (contract ι g hfin Bool (1 / 2) half_mem (wE aft) (wE_le aft)).welfare true s b =
      if (hz ι g hfin aft qf hqf huni).after s b then 1 - 1 else 1 := by
  intro s b
  show wE aft true s (g b.1) = if aft s (g b.1) then 1 - 1 else 1
  simp [wE]

/-- Under control in the generational models every being gets `1 - 3/4` for sure. -/
theorem control_E {aft : Fin 2 × Fin 2 → ℕ → Bool} {ι : Type} [Inhabited ι] [DecidableEq ι] {g : ι → ℕ}
    {hfin : ∀ T, {i | g i ≤ T}.Finite} :
    ∀ s b, (contract ι g hfin Bool (1 / 2) half_mem (wE aft) (wE_le aft)).welfare false s b = 1 - 3 / 4 := by
  intro s b
  show wE aft false s (g b.1) = _
  simp [wE]; norm_num

/-- **Model E (consistency of A and F, and the long-run result).** In an endless world of `Lex.Axioms` with a
recurring irreversible hazard (A, chance one half) and a continuing future (F), a control costing `3/4`, more than the
one-generation expected harm `1/2` but less than the harm 1, is superior to liability, and justified; liability is not
justified. -/
theorem modelE : Accumulates ZE (1 / 2) ∧ Continues CE ∧ CE.Superior false true ∧ ¬ CE.Justified true ∧
    CE.Justified false := by
  have hA : Accumulates ZE (1 / 2) := accumulates_qI ZE rfl
  have hF : Continues CE := continues_endless aftI
  have hs : CE.Superior false true :=
    control_superior_longrun ZE hA hF liability_E control_E (by norm_num) (by norm_num)
  refine ⟨hA, hF, hs, fun hJ => hJ.2 false (Set.mem_univ _) hs, Set.mem_univ _, fun l _ h => ?_⟩
  cases l
  · exact Contract.superior_irrefl _ h
  · exact Contract.superior_asymm hs h

/-- **Model ER (premise A is needed).** The same endless world with reversible exposure (every generation exposed
with chance one half): F holds, A fails for every `p`, and the control at `3/4` is not superior to liability, which is
justified. -/
theorem modelER : Continues CER ∧ (¬ ∃ p, Accumulates ZER p) ∧ ¬ CER.Superior false true ∧ CER.Justified true := by
  have hno : ¬ CER.Superior false true :=
    reversible_not_superior ZER (p := 1 / 2) (fun _ => rfl) liability_E control_E (by norm_num)
  refine ⟨continues_endless aftR, ?_, hno, Set.mem_univ _, fun l _ h => ?_⟩
  · rintro ⟨p, hA⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      (show 1 - p < 1 by linarith [hA.p_pos])
    have h1 := hA.bound n
    have h2 : (1 - p) ^ (n + 1) ≤ (1 - p) ^ n :=
      pow_le_pow_of_le_one (by linarith [hA.p_le]) (by linarith [hA.p_pos]) (Nat.le_succ n)
    have h3 : ZER.q n = 1 / 2 := rfl
    rw [h3] at h1
    linarith
  · cases l
    · exact hno h
    · exact Contract.superior_irrefl _ h

/-- **Model E1 (premise F is needed).** One generation with model E's exposure: A holds, F fails, and the control at
`3/4` is not superior to liability, which is justified. -/
theorem modelE1 : Accumulates ZE1 (1 / 2) ∧ ¬ Continues CE1 ∧ ¬ CE1.Superior false true ∧ CE1.Justified true := by
  have hno : ¬ CE1.Superior false true :=
    reversible_not_superior ZE1 (p := 1 / 2) (fun _ => rfl) liability_E control_E (by norm_num)
  refine ⟨accumulates_qI ZE1 rfl, fun hF => ?_, hno, Set.mem_univ _, fun l _ h => ?_⟩
  · have hu : ∀ T, (world Unit (fun _ => 0) finU).upto T = Finset.univ := fun T =>
      Finset.eq_univ_of_forall fun _ => (World.mem_upto _).2 (Nat.zero_le T)
    obtain ⟨T, hT⟩ := (hF.eventually_gt_atTop 2).exists
    rw [hu T] at hT
    simp at hT
  · cases l
    · exact hno h
    · exact Contract.superior_irrefl _ h

end Models

end Lex.Bottlenecks
