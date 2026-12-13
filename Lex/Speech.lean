/-
Lex.Speech: freedom of expression and information, and privacy, derived from the veil.
Constitutional chapter, rights catalog.

Premises: the veil (`Contract.Justified`), G (every actor, censors included, bad with the same chance, and nobody can
tell ex ante who is bad: `bad_possible`, `bad_chance_eq`), and I (self-interest; a bad actor's gains from harming
others are malice, which the veil does not count). "Every chooser" means every increasing concave valuation (Rawls
and Harsanyi at once); where a result holds for fewer choosers it says so.

What is derived.

(a) **Blackwell's theorem, finite version** (§1; pure mathematics, no premise). For every decision problem (finite
states, a prior, finite actions, any utility), acting on an experiment is worth at least as much as acting on any
garbling of it (a stochastic matrix applied to its signals): `blackwell`. It holds for every utility, so for every
decision-maker whatever its attitude to risk (`blackwell_chooser`). Strictly in some decision problem: a garbling that
pools two signals with no common best action strictly lowers the value (`blackwell_strict`); and whenever it pools two
signals that support different beliefs about some state, a bet on that state at a price between the two beliefs is
such a problem (`exists_bet_strict`); full suppression of a truthful report is the simplest case (`silence_strict`).
Censorship as a garbling:
- suppression is a garbling of "the claim, published with the censor's verdict", whatever the censor knows and
  whether it is honest or not, so labelling and counter-speech beat suppression for every listener
  (`labelling_beats_suppression`);
- a censor who knows nothing the listeners do not (a fallible censor whose verdict depends on the claim and on its own
  errors, chance `e`), suppressing whatever it judges false, garbles the claim itself: every listener is weakly worse
  off than with no censorship (`fallible_censor`).

(b) **A fallible or bad censor** (§2, in the core's vocabulary). Premises `InterestedCensor` (the censor `k` is an
actor; in every state in which it is bad it suppresses truths that hurt it, and its target is strictly worse off)
and `DirectHarmOnly D` (lifting the suppression leaves everyone except the target and the beings `D` the speech harms
directly able to expect at least as much, by every chooser's lights; for listeners this is Blackwell's theorem, and
`listener_expects_no_less` derives it for a listener who acts on what survives the censor).
- every chooser: with no direct harm, the law without censorship is superior (`censorship_superior`); strictness
  comes from G2: the censor is bad in some state;
- every chooser, **the boundary**: a justified law suppresses speech only where the suppression protects a specific
  being in `D` from direct harm (incitement, fraud, defamation, private data): `speech_boundary`;
- utilitarian, **the bar**: with `HolderCost` (the target loses at least `v` whenever the censor is bad, chance `p`,
  the same for every actor by G2, or errs, chance `e`), a curtailment passes the ex ante weighing only if the
  expected protection of others is at least `chance · v · (p + e)` plus the speech's value to everyone else
  (`censor_bar`), and the cascade's freedom step (the strict weighing) only if it strictly exceeds it
  (`censor_bar_strict`); with no direct harm it passes neither (`not_weighed_of_harmless`,
  `not_weighedStrict_of_harmless`).
- the decider: an independent court, restricting only directly harmful speech, beats the interested censor for every
  chooser, whatever the harm (`Models.court_superior_censor`), since a check by a holder with a stake prevents nothing
  (Lex.Checks). The standard of proof by which the court decides is Lex.DueProcess's (a threshold on the posterior
  chance of the facts, `t* = c₁/(c₁+c₂)`, raised by risk aversion where a wrong restriction is the more severe loss);
  appeals and independence are Lex.Courts's. This module cites them and does not import them.

(c) **Privacy** (§3). Premise `Exposure` (a bad holder of a being's personal information harms it). Every chooser: a
law that gives the being control of its information is superior to one that exposes it, where the exposure protects
nobody else directly (`privacy_superior`); a justified law exposes a being's information beyond its control only to
protect a specific other being directly (`privacy_boundary`). The subject's expected loss is at least `p · H`
(`expWelfare_gap`), so an exception passes the weighing only if the protection is at least `chance · H · p`
(`disclosure_bar`; strictly more at the cascade's step, `disclosure_bar_strict`), decided like (b).

(d) **Tie to the core** (§4). Speech, information and the control of one's information are liberties (`free`;
vocabulary `Expression`). The ex ante weighing (`WeighedFreedom`, weak form) is, exactly, "the expected protection of
others is at least the liberty's expected value to its holder plus its expected value to everyone else (for speech:
speaker and listeners)": `Contract.weighing_identity`, `Contract.weighedFreedom_iff`, `weighedSpeech_iff`
(utilitarian, as the cascade's step is). The cascade's freedom step (step 2, after step 1, protection from
suffering) is the strict form, "in doubt, freedom" (`Contract.WeighedFreedomStrict`): a curtailment stands only if the
protection strictly exceeds that value (`Contract.weighedFreedomStrict_iff`). Whenever the freedom step binds (some law
left by step 1 passes the strict weighing), every law the cascade admits passes it (`cascade_weighs_strict`) and clears
the bar of (b) strictly (`cascade_censor_bar_strict`; the weak bar, `cascade_censor_bar`).

Models (§5), each satisfying every axiom of `Lex.Axioms` (built with `Lex.Freedom.Small.mk`): the regime world
(speaker 0, censor 1, a third party 2 whom the speech may harm directly; free speech, an interested censor, an
independent court), with the every-chooser ranking `court_prefers_iff` (court over free speech iff the harm is at
least the chance-weighted value of the speech), `court_superior_free`, `free_superior_court` (harmless speech),
`free_superior_censor`, the range the veil leaves (`range_justified`), the weighings `weighed_court_iff`,
`weighed_censor_iff` (weak) and `weighedStrict_court_iff`, `weighedStrict_censor_iff` (the cascade's strict step), and
the freedom step choosing free speech inside that range (`range_freedom_step`, `range_freedom_step_strict`); and the
privacy world (`privacy_consistent`, `privacy_exception`, `privacy_weighed_iff`, `privacy_weighedStrict_iff`).

Premises needed and consistent.
- `InterestedCensor`: needed (`interest_needed`: a costless curtailment is a tie, justified); consistent
  (`speech_premises_consistent`).
- `DirectHarmOnly ∅`: needed (`direct_harm_needed`: a justified law with an interested censor suppresses speech that
  harms a third party); consistent (`speech_premises_consistent`).
- `Exposure`: needed (`exposure_needed`: a harmless holding is a tie, justified); with `DirectHarmOnly ∅`
  consistent (`privacy_consistent`); `DirectHarmOnly ∅` needed for privacy too (`privacy_exception`).
- `HolderCost`: consistent in the regime world (`regime_holderCost`).

Not derivable, and the priority rules.
- A costless curtailment of speech (no interested censor, no error, nothing lost) is a tie: neither the veil nor the
  weak weighing rejects it (`interest_needed`). The rule below the veil that settles it is the cascade's freedom step
  in its strict form (`Contract.WeighedFreedomStrict`, "in doubt, freedom"), which rejects the costless
  curtailment (`Models.interest_strict`; for privacy, `Models.exposure_strict`). Reason: it never overrides the veil.
  (`Contract.FreestJustified`, the freest justified law, is a different rule, not the strict form of the weighing.)
- Listeners: `DirectHarmOnly` asks that listeners can expect no less by every chooser's lights. Blackwell gives this
  for a listener who decides by that chooser's valuation (`blackwell_chooser`); for listeners who maximize expected
  welfare it is the utilitarian chooser's result. A risk-averse chooser may prefer a listener less informed (more
  information can lead to riskier choices). Listeners who cannot weigh a source (fraud, manipulation) are not covered
  by Blackwell: they belong in `D`, the directly harmed.
- Which harms are "direct" (`D`) is a classification the legislature makes within the weighing; the module derives
  that only harm to beings in `D` can justify a restriction, and the bar it must clear.
- Where the veil admits both free speech and a court's restriction (harm between 0 and the speech's chance-weighted
  value), the cascade's freedom step chooses free speech (`range_justified`, `range_freedom_step`,
  `range_freedom_step_strict`).
- Not proved: the converse of Blackwell's theorem (if no decision problem prefers `P` to `Q`, then `Q` is a garbling
  of `P`).

The weighing's tools (`max_sub_max`, `valueP_id_eq`, `holderValue`, `protection`, `othersValue`, `weighing_identity`,
`weighedFreedom_iff`) and `superior_of_bad_harm` are in the core (namespace `Lex.Contract`). The cascade results are
stated for the cascade with step 1 first and a strict step 2: `cascade_weighs` and `cascade_censor_bar` assume that
some law left by step 1 passes the strict weighing (`Contract.cascadeSuffering`), with strict corollaries.
-/
import Lex.Freedom

open Finset

namespace Lex.Speech

open Contract (superior_of_bad_harm holderValue protection othersValue weighing_identity weighedFreedom_iff
  weighedFreedomStrict_iff)

/-! ## 1. Blackwell's theorem (the value of information), finite version -/

section Blackwell

variable {Θ X Y Z V A : Type*}

/-- A **stochastic matrix**: nonnegative entries, every row summing to one. An experiment is a stochastic matrix from
states to signals; a garbling is a stochastic matrix from signals to signals. -/
def Stochastic [Fintype Y] (M : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ M x y) ∧ ∀ x, ∑ y, M x y = 1

/-- The **garbling** of the experiment `P` by `M`: the signal `x` is drawn by `P`, then replaced by `y` with chance
`M x y`. Censorship, noise and pooling of messages are garblings. -/
noncomputable def garble [Fintype X] (P : Θ → X → ℝ) (M : X → Y → ℝ) : Θ → Y → ℝ :=
  fun θ y => ∑ x, P θ x * M x y

/-- Two garblings in a row: first `M`, then `N`. -/
noncomputable def kcomp [Fintype Y] (M : X → Y → ℝ) (N : Y → Z → ℝ) : X → Z → ℝ :=
  fun x z => ∑ y, M x y * N y z

/-- A garbling of a garbling is a garbling (by the composed matrix). -/
theorem garble_garble [Fintype X] [Fintype Y] (P : Θ → X → ℝ) (M : X → Y → ℝ) (N : Y → Z → ℝ) :
    garble (garble P M) N = garble P (kcomp M N) := by
  funext θ z
  unfold garble kcomp
  calc ∑ y, (∑ x, P θ x * M x y) * N y z = ∑ y, ∑ x, P θ x * (M x y * N y z) :=
        Finset.sum_congr rfl fun y _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x, ∑ y, P θ x * (M x y * N y z) := Finset.sum_comm
    _ = ∑ x, P θ x * ∑ y, M x y * N y z := Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]

/-- The composition of stochastic matrices is stochastic. -/
theorem Stochastic.kcomp [Fintype Y] [Fintype Z] {M : X → Y → ℝ} {N : Y → Z → ℝ} (hM : Stochastic M)
    (hN : Stochastic N) : Stochastic (kcomp M N) := by
  refine ⟨fun x z => Finset.sum_nonneg fun y _ => mul_nonneg (hM.1 x y) (hN.1 y z), fun x => ?_⟩
  unfold Lex.Speech.kcomp
  rw [Finset.sum_comm]
  calc ∑ y, ∑ z, M x y * N y z = ∑ y, M x y * ∑ z, N y z :=
        Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    _ = ∑ y, M x y := Finset.sum_congr rfl fun y _ => by rw [hN.2 y, mul_one]
    _ = 1 := hM.2 x

/-- A deterministic garbling: the signal `x` is replaced by `g x`. -/
noncomputable def det [DecidableEq Y] (g : X → Y) : X → Y → ℝ :=
  fun x y => if g x = y then 1 else 0

/-- A deterministic garbling is stochastic. -/
theorem stochastic_det [Fintype Y] [DecidableEq Y] (g : X → Y) : Stochastic (det g) := by
  refine ⟨fun x y => by unfold det; split_ifs <;> norm_num, fun x => ?_⟩
  unfold det
  rw [Finset.sum_ite_eq]
  simp

/-- What the action `a` taken on the signal `x` contributes to the expected utility: `∑ θ, π θ P(x|θ) u(a, θ)`
(the prior-weighted utility of `a` on the event that the signal is `x`). -/
noncomputable def gain [Fintype Θ] (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) (a : A) (x : X) : ℝ :=
  ∑ θ, π θ * P θ x * u a θ

/-- The expected utility of acting on the experiment `P` by the decision rule `σ` (signal ↦ action). -/
noncomputable def payoff [Fintype Θ] [Fintype X] (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) (σ : X → A) : ℝ :=
  ∑ θ, ∑ x, π θ * P θ x * u (σ x) θ

/-- The best contribution on the signal `x`: the best action's `gain`. -/
noncomputable def best [Fintype Θ] [Fintype A] [Nonempty A] (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ)
    (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a => gain π u P a x

/-- **The value of the experiment `P`** in the decision problem `(π, u)`: what the best decision rule earns
(`payoff_le_value`, `exists_optimal`). -/
noncomputable def value [Fintype Θ] [Fintype X] [Fintype A] [Nonempty A] (π : Θ → ℝ) (u : A → Θ → ℝ)
    (P : Θ → X → ℝ) : ℝ :=
  ∑ x, best π u P x

/-- The expected utility of a rule is the sum over signals of what its actions contribute. -/
theorem payoff_eq [Fintype Θ] [Fintype X] {π : Θ → ℝ} {u : A → Θ → ℝ} {P : Θ → X → ℝ} (σ : X → A) :
    payoff π u P σ = ∑ x, gain π u P (σ x) x := by
  unfold payoff gain
  exact Finset.sum_comm

/-- No action contributes more than the best action. -/
theorem gain_le_best [Fintype Θ] [Fintype A] [Nonempty A] {π : Θ → ℝ} {u : A → Θ → ℝ} {P : Θ → X → ℝ}
    (a : A) (x : X) : gain π u P a x ≤ best π u P x :=
  Finset.le_sup' (fun a => gain π u P a x) (Finset.mem_univ a)

/-- No decision rule earns more than the value. -/
theorem payoff_le_value [Fintype Θ] [Fintype X] [Fintype A] [Nonempty A] {π : Θ → ℝ} {u : A → Θ → ℝ}
    {P : Θ → X → ℝ} (σ : X → A) : payoff π u P σ ≤ value π u P := by
  rw [payoff_eq]
  exact Finset.sum_le_sum fun x _ => gain_le_best _ _

/-- Some decision rule earns exactly the value: the value is the best rule's expected utility. -/
theorem exists_optimal [Fintype Θ] [Fintype X] [Fintype A] [Nonempty A] {π : Θ → ℝ} {u : A → Θ → ℝ}
    {P : Θ → X → ℝ} : ∃ σ : X → A, payoff π u P σ = value π u P := by
  choose σ hσ using fun x => Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := A))
    (fun a => gain π u P a x)
  refine ⟨σ, ?_⟩
  rw [payoff_eq]
  exact Finset.sum_congr rfl fun x _ => (hσ x).2.symm

/-- Under a garbling, an action's contribution on a garbled signal is the `M`-weighted sum of its contributions on
the original signals. -/
theorem gain_garble [Fintype Θ] [Fintype X] {π : Θ → ℝ} {u : A → Θ → ℝ} {P : Θ → X → ℝ} (M : X → Y → ℝ)
    (a : A) (y : Y) : gain π u (garble P M) a y = ∑ x, M x y * gain π u P a x := by
  unfold gain garble
  calc ∑ θ, π θ * (∑ x, P θ x * M x y) * u a θ = ∑ θ, ∑ x, M x y * (π θ * P θ x * u a θ) :=
        Finset.sum_congr rfl fun θ _ => by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x, ∑ θ, M x y * (π θ * P θ x * u a θ) := Finset.sum_comm
    _ = ∑ x, M x y * ∑ θ, π θ * P θ x * u a θ := Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]

/-- On a garbled signal, the best action contributes at most the `M`-weighted best contributions. -/
theorem best_garble_le [Fintype Θ] [Fintype X] [Fintype Y] [Fintype A] [Nonempty A] {π : Θ → ℝ}
    {u : A → Θ → ℝ} {P : Θ → X → ℝ} {M : X → Y → ℝ} (hM : Stochastic M) (y : Y) :
    best π u (garble P M) y ≤ ∑ x, M x y * best π u P x := by
  unfold best
  refine Finset.sup'_le _ _ fun a _ => ?_
  show gain π u (garble P M) a y ≤ _
  rw [gain_garble]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (gain_le_best a x) (hM.1 x y)

/-- **Blackwell's theorem (the value of information), finite version.** For every decision problem (finite states,
any prior `π`, finite actions, any utility `u`) and every experiment `P`, acting on `P` is worth at least as much as
acting on any garbling of it. Censorship is a garbling of the information available to everyone, so it never raises
what a decision-maker can expect. No condition on `π` or `P` is needed; the garbling must be stochastic. -/
theorem blackwell [Fintype Θ] [Fintype X] [Fintype Y] [Fintype A] [Nonempty A] {π : Θ → ℝ} {u : A → Θ → ℝ}
    {P : Θ → X → ℝ} {M : X → Y → ℝ} (hM : Stochastic M) : value π u (garble P M) ≤ value π u P := by
  show ∑ y, best π u (garble P M) y ≤ ∑ x, best π u P x
  calc ∑ y, best π u (garble P M) y ≤ ∑ y, ∑ x, M x y * best π u P x :=
        Finset.sum_le_sum fun y _ => best_garble_le hM y
    _ = ∑ x, ∑ y, M x y * best π u P x := Finset.sum_comm
    _ = ∑ x, best π u P x := Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hM.2 x, one_mul]

/-- **Every decision-maker, whatever its attitude to risk.** Blackwell's theorem for the utility `φ ∘ u`: a
decision-maker who values outcomes by any `φ` (a chooser of the veil among them) and acts on the information to
maximize the expected `φ`-value can expect no less from an experiment than from any garbling of it. -/
theorem blackwell_chooser [Fintype Θ] [Fintype X] [Fintype Y] [Fintype A] [Nonempty A] {π : Θ → ℝ}
    {u : A → Θ → ℝ} {P : Θ → X → ℝ} (φ : ℝ → ℝ) {M : X → Y → ℝ} (hM : Stochastic M) :
    value π (fun a θ => φ (u a θ)) (garble P M) ≤ value π (fun a θ => φ (u a θ)) P :=
  blackwell hM

/-- **Censorship weakly harms every decision-maker**: for every prior, every utility and every garbling, the
garbled experiment is worth no more. (The universally quantified form of `blackwell`.) -/
theorem censorship_weakly_harms [Fintype Θ] [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]
    (P : Θ → X → ℝ) {M : X → Y → ℝ} (hM : Stochastic M) :
    ∀ (π : Θ → ℝ) (u : A → Θ → ℝ), value π u (garble P M) ≤ value π u P :=
  fun _ _ => blackwell hM

/-- **Blackwell, strictly.** A garbling that pools two signals `x₁`, `x₂` into the same `y` (each with positive
chance), where no action is best on both, strictly lowers the value: on `y` the decision-maker can no longer act as
each signal calls for. -/
theorem blackwell_strict [Fintype Θ] [Fintype X] [Fintype Y] [Fintype A] [Nonempty A] {π : Θ → ℝ}
    {u : A → Θ → ℝ} {P : Θ → X → ℝ} {M : X → Y → ℝ} (hM : Stochastic M) {y : Y} {x₁ x₂ : X}
    (h₁ : 0 < M x₁ y) (h₂ : 0 < M x₂ y)
    (hno : ∀ a, gain π u P a x₁ < best π u P x₁ ∨ gain π u P a x₂ < best π u P x₂) :
    value π u (garble P M) < value π u P := by
  have hy : best π u (garble P M) y < ∑ x, M x y * best π u P x := by
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := A))
      (fun a => gain π u (garble P M) a y)
    rw [show best π u (garble P M) y = gain π u (garble P M) a y from ha, gain_garble]
    rcases hno a with h | h
    · exact Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (gain_le_best a x) (hM.1 x y))
        ⟨x₁, Finset.mem_univ _, mul_lt_mul_of_pos_left h h₁⟩
    · exact Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (gain_le_best a x) (hM.1 x y))
        ⟨x₂, Finset.mem_univ _, mul_lt_mul_of_pos_left h h₂⟩
  show ∑ y, best π u (garble P M) y < ∑ x, best π u P x
  calc ∑ y', best π u (garble P M) y' < ∑ y', ∑ x, M x y' * best π u P x :=
        Finset.sum_lt_sum (fun y' _ => best_garble_le hM y') ⟨y, Finset.mem_univ _, hy⟩
    _ = ∑ x, ∑ y', M x y' * best π u P x := Finset.sum_comm
    _ = ∑ x, best π u P x := Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hM.2 x, one_mul]

/-- **The bet on the state `θ₀` at the price `c`**: action `true` pays `1 - c` if the state is `θ₀` and `-c`
otherwise; action `false` pays nothing. -/
def bet [DecidableEq Θ] (θ₀ : Θ) (c : ℝ) : Bool → Θ → ℝ
  | true, θ => (if θ = θ₀ then 1 else 0) - c
  | false, _ => 0

/-- The chance of the signal `x`, `∑ θ, π θ P(x|θ)`. -/
noncomputable def marg [Fintype Θ] (π : Θ → ℝ) (P : Θ → X → ℝ) (x : X) : ℝ :=
  ∑ θ, π θ * P θ x

/-- Betting on `θ₀` after the signal `x` contributes the prior-weighted chance of `θ₀` and `x`, less the price times
the chance of `x`. -/
theorem gain_bet_true [Fintype Θ] [DecidableEq Θ] (π : Θ → ℝ) (P : Θ → X → ℝ) (θ₀ : Θ) (c : ℝ) (x : X) :
    gain π (bet θ₀ c) P true x = π θ₀ * P θ₀ x - c * marg π P x := by
  show ∑ θ, π θ * P θ x * ((if θ = θ₀ then 1 else 0) - c) = π θ₀ * P θ₀ x - c * ∑ θ, π θ * P θ x
  have e : ∀ θ, π θ * P θ x * ((if θ = θ₀ then 1 else 0) - c) =
      (if θ = θ₀ then π θ * P θ x else 0) - c * (π θ * P θ x) := fun θ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl fun θ _ => e θ, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mul_sum]
  simp

/-- Not betting contributes nothing. -/
theorem gain_bet_false [Fintype Θ] [DecidableEq Θ] (π : Θ → ℝ) (P : Θ → X → ℝ) (θ₀ : Θ) (c : ℝ) (x : X) :
    gain π (bet θ₀ c) P false x = 0 := by
  simp [gain, bet]

/-- **Some decision problem is strictly harmed** (the strict half of the claim). If a garbling pools two signals
`x₁`, `x₂` (each with positive chance) that support different beliefs about some state `θ₀` (after `x₁` it is more
likely than after `x₂`: `P(θ₀|x₂) < P(θ₀|x₁)`, written without division), then the bet on `θ₀` at a price between the
two beliefs is worth strictly less on the garbled experiment. -/
theorem exists_bet_strict [Fintype Θ] [Fintype X] [Fintype Y] [DecidableEq Θ] (π : Θ → ℝ) (P : Θ → X → ℝ)
    {M : X → Y → ℝ} (hM : Stochastic M) {y : Y} {x₁ x₂ : X} (h₁ : 0 < M x₁ y) (h₂ : 0 < M x₂ y)
    (hq₁ : 0 < marg π P x₁) (hq₂ : 0 < marg π P x₂) (θ₀ : Θ)
    (hpost : π θ₀ * P θ₀ x₂ * marg π P x₁ < π θ₀ * P θ₀ x₁ * marg π P x₂) :
    ∃ c, value π (bet θ₀ c) (garble P M) < value π (bet θ₀ c) P := by
  set r₁ := π θ₀ * P θ₀ x₁
  set r₂ := π θ₀ * P θ₀ x₂
  set Q₁ := marg π P x₁
  set Q₂ := marg π P x₂
  have hp : r₂ / Q₂ < r₁ / Q₁ := by
    rw [div_lt_div_iff₀ hq₂ hq₁]
    linarith
  set c := (r₁ / Q₁ + r₂ / Q₂) / 2 with hc
  have e₁ : r₁ - c * Q₁ = Q₁ * (r₁ / Q₁ - c) := by field_simp
  have e₂ : r₂ - c * Q₂ = Q₂ * (r₂ / Q₂ - c) := by field_simp
  have hg₁ : 0 < r₁ - c * Q₁ := by rw [e₁]; exact mul_pos hq₁ (by rw [hc]; linarith)
  have hg₂ : r₂ - c * Q₂ < 0 := by rw [e₂]; exact mul_neg_of_pos_of_neg hq₂ (by rw [hc]; linarith)
  refine ⟨c, blackwell_strict hM h₁ h₂ fun a => ?_⟩
  cases a
  · left
    rw [gain_bet_false]
    calc (0 : ℝ) < r₁ - c * Q₁ := hg₁
      _ = gain π (bet θ₀ c) P true x₁ := (gain_bet_true π P θ₀ c x₁).symm
      _ ≤ best π (bet θ₀ c) P x₁ := gain_le_best true x₁
  · right
    calc gain π (bet θ₀ c) P true x₂ = r₂ - c * Q₂ := gain_bet_true π P θ₀ c x₂
      _ < 0 := hg₂
      _ = gain π (bet θ₀ c) P false x₂ := (gain_bet_false π P θ₀ c x₂).symm
      _ ≤ best π (bet θ₀ c) P x₂ := gain_le_best false x₂

/-- The truthful report of a binary state. -/
noncomputable def truthful : Bool → Bool → ℝ := fun θ x => if x = θ then 1 else 0

/-- Full suppression: every report is replaced by silence. -/
noncomputable def silence : Bool → Unit → ℝ := fun _ _ => 1

/-- **Full suppression of a truthful report strictly harms** a decision-maker who bets on the state, under an even
prior. -/
theorem silence_strict :
    ∃ c, value (fun _ => (1 / 2 : ℝ)) (bet true c) (garble truthful silence) <
      value (fun _ => (1 / 2 : ℝ)) (bet true c) truthful := by
  have hS : Stochastic silence := ⟨fun _ _ => zero_le_one, fun _ => by simp [silence]⟩
  refine exists_bet_strict _ _ hS (y := ()) (x₁ := true) (x₂ := false) one_pos one_pos ?_ ?_ true ?_
  · simp [marg, truthful]
  · simp [marg, truthful]
  · simp [marg, truthful]

/-- What the listener receives when a censor suppresses: the claim if it is kept, silence (`none`) if it is
suppressed. `keep x v`: the censor keeps the claim `x` given its verdict `v`. -/
def censored (keep : X → V → Bool) : X × V → Option X :=
  fun xv => if keep xv.1 xv.2 then some xv.1 else none

/-- **Labelling and counter-speech beat suppression (every decision-maker).** Let `Pj` be any experiment yielding a
claim together with a censor's verdict on it (honest or not, informed or not, fallible or not). Suppressing by the
verdict is a garbling of publishing the claim with the verdict, so every listener, in every decision problem,
weakly prefers the labelled channel. -/
theorem labelling_beats_suppression [Fintype Θ] [Fintype X] [Fintype V] [DecidableEq X] (π : Θ → ℝ)
    (u : Bool → Θ → ℝ) (Pj : Θ → X × V → ℝ) (keep : X → V → Bool) :
    value π u (garble Pj (det (censored keep))) ≤ value π u Pj :=
  blackwell (stochastic_det _)

/-- The claim with a verdict drawn from it: the verdict `v` on the claim `x` comes with chance `R x v`. -/
noncomputable def withVerdict (P : Θ → X → ℝ) (R : X → V → ℝ) : Θ → X × V → ℝ :=
  fun θ xv => P θ xv.1 * R xv.1 xv.2

/-- The kernel that attaches a verdict to a claim. -/
noncomputable def verdictK [DecidableEq X] (R : X → V → ℝ) : X → X × V → ℝ :=
  fun x xv => if x = xv.1 then R x xv.2 else 0

/-- Attaching a verdict drawn from the claim alone is a garbling of the claim. -/
theorem withVerdict_eq [Fintype X] [DecidableEq X] (P : Θ → X → ℝ) (R : X → V → ℝ) :
    withVerdict P R = garble P (verdictK R) := by
  funext θ xv
  unfold withVerdict garble verdictK
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

/-- The verdict kernel is stochastic when the verdicts are. -/
theorem Stochastic.verdictK [Fintype X] [Fintype V] [DecidableEq X] {R : X → V → ℝ} (hR : Stochastic R) :
    Stochastic (verdictK R) := by
  refine ⟨fun x xv => by unfold Lex.Speech.verdictK; split_ifs <;> simp [hR.1], fun x => ?_⟩
  unfold Lex.Speech.verdictK
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq]
  simp [hR.2 x]

/-- **A fallible censor who knows no more than the listeners (every decision-maker).** If the censor's verdict
depends only on the claim and on the censor's own errors (it judges a claim false with chance `R x false`, erring
with some chance `e`), then suppressing what it judges false (or anything else, by any rule) is a garbling of the
uncensored claim: every listener, in every decision problem, can expect no more than without the censor. -/
theorem fallible_censor [Fintype Θ] [Fintype X] [Fintype V] [DecidableEq X] (π : Θ → ℝ) (u : Bool → Θ → ℝ)
    (P : Θ → X → ℝ) {R : X → V → ℝ} (hR : Stochastic R) (keep : X → V → Bool) :
    value π u (garble (withVerdict P R) (det (censored keep))) ≤ value π u P := by
  rw [withVerdict_eq, garble_garble]
  exact blackwell (hR.verdictK.kcomp (stochastic_det _))

end Blackwell

/-! ## 2. A fallible or bad censor, in the core's vocabulary -/

section Censor

variable {W : World} {C : Contract W}

/- **A bad holder's harm decides (every chooser)**: `Contract.superior_of_bad_harm`, in the core. -/

/-- **Premise: an interested censor.** Under `l` the actor `k` decides which claims are suppressed; `l'` is the same
law without the suppression. `t` is the censor's target: the speaker whose truths are suppressed, a listener denied
them, or a being whom those truths would protect from the censor. The target is never worse off for the claims being
free, and in every state in which `k` is bad it suppresses truths that hurt it, and the target is strictly worse off.
What `k` gains by the suppression is a gain from harming others (malice), which the veil does not count. -/
structure InterestedCensor (C : Contract W) (l l' : C.Law) (k t : W.Being) : Prop where
  censor_actor : W.actor k
  never_worse : ∀ s, C.welfare l s t ≤ C.welfare l' s t
  bad_suppresses : ∀ s, C.bad s k → C.welfare l s t < C.welfare l' s t

/-- **Premise: the speech harms directly only the beings in `D`.** Lifting the suppression (`l` to `l'`) leaves every
being other than the target `t` and the beings in `D` able to expect at least as much, by every chooser's lights. For
listeners this is Blackwell's theorem (§1): suppression garbles what they can learn, and a decision-maker never expects
less from more information (`blackwell_chooser`, `fallible_censor`, `labelling_beats_suppression`). `D` collects the
beings the speech harms directly: those it incites others against, defrauds, defames, or whose private data it
discloses. -/
def DirectHarmOnly (C : Contract W) (l l' : C.Law) (t : W.Being) (D : Set W.Being) : Prop :=
  ∀ φ, Chooser φ → ∀ c, c ≠ t → c ∉ D → C.expect φ l c ≤ C.expect φ l' c

/-- **Listeners can expect no less from uncensored information** (the bridge from §1 to `DirectHarmOnly`). Let the
being `c` act on what it hears: under the lift `l'` it hears `sig s` in the state `s`; under the censorship `l` it hears
only `cen (sig s)` (what survives the censor is a function of what would have been said); its welfare is the utility
`u` of the action its decision rule picks. If under `l'` its rule is best for the valuation `φ` among all rules that
act on `sig`, then by `φ`'s lights it can expect no less under `l'` than under `l`. This is Blackwell's argument for an
experiment the state determines (the core's welfare is a function of the state). It holds for every chooser `φ` for
which the listener's rule is best: so for every chooser when listeners decide by the chooser's own valuation, and for
the utilitarian chooser when they maximize expected welfare. -/
theorem listener_expects_no_less {X Y A : Type*} {l l' : C.Law} {c : W.Being} {φ : ℝ → ℝ} (sig : C.State → X)
    (cen : X → Y) (u : A → C.State → ℝ) (σ : Y → A) (σ' : X → A)
    (hl : ∀ s, C.welfare l s c = u (σ (cen (sig s))) s) (hl' : ∀ s, C.welfare l' s c = u (σ' (sig s)) s)
    (hbest : ∀ τ : X → A, ∑ s ∈ C.states, C.prob s * φ (u (τ (sig s)) s) ≤
      ∑ s ∈ C.states, C.prob s * φ (u (σ' (sig s)) s)) :
    C.expect φ l c ≤ C.expect φ l' c := by
  unfold Contract.expect
  simp only [hl, hl']
  exact hbest (σ ∘ cen)

/-- **Censorship without direct harm is rejected (every chooser).** If an interested censor suppresses speech that
harms nobody directly, the law without the censorship is superior: every chooser weakly prefers it and the utilitarian
strictly, because the censor is bad in some state (G2) and then suppresses truths. A censor who never errs is no
exception: G makes it bad with the same chance as anyone. -/
theorem censorship_superior {l l' : C.Law} {k t : W.Being} (hc : InterestedCensor C l l' k t)
    (hD : DirectHarmOnly C l l' t ∅) : C.Superior l' l :=
  superior_of_bad_harm hc.censor_actor hc.never_worse hc.bad_suppresses
    fun φ hφ c hct => hD φ hφ c hct (Set.notMem_empty c)

/-- **The boundary of free speech (every chooser).** A justified law suppresses speech, through an interested censor,
only where the suppression protects a specific being from direct harm: if the law without the suppression is
feasible, some being of `D` (the beings the speech harms directly), other than the target, can expect strictly less
without the suppression by some chooser's lights. -/
theorem speech_boundary {l l' : C.Law} {k t : W.Being} {D : Set W.Being} (h : C.Justified l)
    (hf : l' ∈ C.feasible) (hc : InterestedCensor C l l' k t) (hD : DirectHarmOnly C l l' t D) :
    ∃ c ∈ D, c ≠ t ∧ ∃ φ, Chooser φ ∧ C.expect φ l' c < C.expect φ l c := by
  by_contra hn
  refine h.2 l' hf (superior_of_bad_harm hc.censor_actor hc.never_worse hc.bad_suppresses
    fun φ hφ c hct => ?_)
  by_cases hcD : c ∈ D
  · exact not_lt.1 fun hlt => hn ⟨c, hcD, hct, φ, hφ, hlt⟩
  · exact hD φ hφ c hct hcD

/-- **No justified law keeps an interested censorship of harmless speech (every chooser).** -/
theorem not_justified_censorship {l l' : C.Law} {k t : W.Being} (hf : l' ∈ C.feasible)
    (hc : InterestedCensor C l l' k t) (hD : DirectHarmOnly C l l' t ∅) : ¬ C.Justified l :=
  fun h => h.2 l' hf (censorship_superior hc hD)

open Classical in
/-- The chance that the censor `k`, being good, errs (`err s`): it judges a true claim false. -/
noncomputable def errChance (C : Contract W) (k : W.Being) (err : C.State → Prop) : ℝ :=
  ∑ s ∈ C.states with err s ∧ ¬ C.bad s k, C.prob s

theorem errChance_nonneg (k : W.Being) (err : C.State → Prop) : 0 ≤ errChance C k err :=
  Finset.sum_nonneg fun s _ => (C.prob_pos s).le

/-- **Premise: what a holder of power over a being costs it** (quantitative). Under `l` the actor `k` holds power over
what concerns `b` (as a censor over `b`'s speech, or as a holder of `b`'s personal information); `l'` lifts it. `b` is
never better off under `l`, and loses at least `v` in every state in which `k` is bad and in every state in which `k`,
good, errs (`err s`). -/
structure HolderCost (C : Contract W) (l l' : C.Law) (b k : W.Being) (err : C.State → Prop) (v : ℝ) : Prop where
  holder_actor : W.actor k
  never_gains : ∀ s, C.welfare l s b ≤ C.welfare l' s b
  bad_cost : ∀ s, C.bad s k → C.welfare l s b + v ≤ C.welfare l' s b
  err_cost : ∀ s, err s → C.welfare l s b + v ≤ C.welfare l' s b

/-- A holder that costs its target a positive amount whenever it is bad is an interested censor. -/
theorem HolderCost.interested {l l' : C.Law} {b k : W.Being} {err : C.State → Prop} {v : ℝ}
    (hc : HolderCost C l l' b k err v) (hv : 0 < v) : InterestedCensor C l l' k b :=
  ⟨hc.holder_actor, hc.never_gains, fun s hs => by linarith [hc.bad_cost s hs]⟩

/-- **The censor's expected cost (G2).** Under `HolderCost`, the target can expect at least `v · (p + e)` more without
the censor, where `p = pBad C k` is the chance that the censor is bad (the same for every actor, `C.bad_chance_eq`)
and `e = errChance C k err` the chance that it errs while good. -/
theorem expWelfare_gap {l l' : C.Law} {b k : W.Being} {err : C.State → Prop} {v : ℝ}
    (hc : HolderCost C l l' b k err v) :
    v * (Contract.pBad C k + errChance C k err) ≤ C.expWelfare l' b - C.expWelfare l b := by
  classical
  have e1 : Contract.pBad C k = ∑ s ∈ C.states, if C.bad s k then C.prob s else 0 := by
    unfold Contract.pBad; rw [Finset.sum_filter]
  have e2 : errChance C k err = ∑ s ∈ C.states, if err s ∧ ¬ C.bad s k then C.prob s else 0 := by
    unfold errChance; rw [Finset.sum_filter]
  have e3 : C.expWelfare l' b - C.expWelfare l b =
      ∑ s ∈ C.states, C.prob s * (C.welfare l' s b - C.welfare l s b) := by
    unfold Contract.expWelfare
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e1, e2, e3, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have hp := C.prob_pos s
  by_cases hb : C.bad s k
  · have := hc.bad_cost s hb
    simp only [hb, ite_true, not_true_eq_false, and_false, ite_false, add_zero]
    nlinarith
  · by_cases he : err s
    · have := hc.err_cost s he
      simp only [hb, ite_false, he, not_false_eq_true, and_self, ite_true, zero_add]
      nlinarith
    · have := hc.never_gains s
      simp only [hb, ite_false, he, false_and, add_zero, mul_zero]
      nlinarith

/-- **Every actor's chance of being bad is the same (G2)**: the censor is as likely to be bad as anyone. -/
theorem pBad_censor_eq {k a : W.Being} (hk : W.actor k) (ha : W.actor a) :
    Contract.pBad C k = Contract.pBad C a :=
  C.bad_chance_eq k a hk ha

end Censor

/-! ## 3. Privacy -/

section Privacy

variable {W : World} {C : Contract W}

/-- **Premise: exposure.** Under `l` the actor `a` holds the personal information of `d` beyond `d`'s control; `l'` is
the law that gives `d` control of it (`d` discloses what it consents to). Information about a being in the hands of a
bad actor lowers its welfare: in every state in which `a` is bad, `d` is strictly worse off under `l`. With control,
`d` is never worse off: it can consent to any disclosure that serves it. -/
structure Exposure (C : Contract W) (l l' : C.Law) (a d : W.Being) : Prop where
  holder_actor : W.actor a
  subject_never_worse : ∀ s, C.welfare l s d ≤ C.welfare l' s d
  bad_holder_harms : ∀ s, C.bad s a → C.welfare l s d < C.welfare l' s d

/-- **Exposure lowers the subject's expected welfare (G).** Under `Exposure`, the subject can expect strictly more
with control: the holder is bad in some state (G2). -/
theorem exposure_costs {l l' : C.Law} {a d : W.Being} (he : Exposure C l l' a d) :
    C.expWelfare l d < C.expWelfare l' d := by
  obtain ⟨s₀, hs₀⟩ := (C.bad_possible a he.holder_actor).1
  exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (he.subject_never_worse s) (C.prob_pos s).le)
    ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left (he.bad_holder_harms s₀ hs₀) (C.prob_pos s₀)⟩

/-- **The right to control one's personal information (every chooser).** If the exposure protects nobody else
directly (every being other than the subject can expect at least as much with the subject's control, by every
chooser's lights; the holder's gains from misuse are malice and do not count), the law with control is superior to
the law with exposure. -/
theorem privacy_superior {l l' : C.Law} {a d : W.Being} (he : Exposure C l l' a d)
    (hD : DirectHarmOnly C l l' d ∅) : C.Superior l' l :=
  superior_of_bad_harm he.holder_actor he.subject_never_worse he.bad_holder_harms
    fun φ hφ c hcd => hD φ hφ c hcd (Set.notMem_empty c)

/-- **The exceptions to privacy (every chooser).** A justified law exposes a being's personal information beyond its
control only where the disclosure protects a specific other being directly: if the law with control is feasible, some
being of `D` other than the subject can expect strictly less under control by some chooser's lights. -/
theorem privacy_boundary {l l' : C.Law} {a d : W.Being} {D : Set W.Being} (h : C.Justified l)
    (hf : l' ∈ C.feasible) (he : Exposure C l l' a d) (hD : DirectHarmOnly C l l' d D) :
    ∃ c ∈ D, c ≠ d ∧ ∃ φ, Chooser φ ∧ C.expect φ l' c < C.expect φ l c :=
  speech_boundary h hf ⟨he.holder_actor, he.subject_never_worse, he.bad_holder_harms⟩ hD

/-- **No justified law exposes personal information that protects nobody (every chooser).** -/
theorem not_justified_exposure {l l' : C.Law} {a d : W.Being} (hf : l' ∈ C.feasible) (he : Exposure C l l' a d)
    (hD : DirectHarmOnly C l l' d ∅) : ¬ C.Justified l :=
  fun h => h.2 l' hf (privacy_superior he hD)

end Privacy

/-! ## 4. Speech and information as liberties; the cascade's freedom step -/

section Weighing

variable {W : World} {C : Contract W}

/-- **Expression and information as liberties** (vocabulary, no axioms): which liberties are speech (to express and
impart claims), which are information (to seek and receive it), and which are the control of one's own personal
information. -/
structure Expression (W : World) where
  speech : W.Liberty → Prop
  information : W.Liberty → Prop
  privacy : W.Liberty → Prop

/- The weighing's terms and identity are in the core (namespace `Lex.Contract`): `holderValue` (what lifting a curtailment is worth to its holder, floored where it can judge its own
good), `protection` (the expected protection of others), `othersValue` (the liberty's expected value to everyone
else; for speech, the listeners), `max_sub_max`, `valueP_id_eq`, `weighing_identity` (the lift's gain is holder's value
plus others' value less protection) and `weighedFreedom_iff` (the weak weighing, exactly); the core adds the strict form
`WeighedFreedomStrict` with `weighedFreedomStrict_iff`, the cascade's step 1. -/

/-- **The weighing for speech and information** (weak form): every curtailment of a speech or information liberty
passes the ex ante weighing (the lift does not raise the utilitarian value). -/
def WeighedSpeech (C : Contract W) (E : Expression W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) : Prop :=
  ∀ b x, (E.speech x ∨ E.information x) → ¬ C.free l b x → lift l b x ∈ C.feasible →
    ∀ᶠ T in Filter.atTop, C.valueP T id (C.judged compt l (lift l b x) b) ≤ C.value T id l

/-- The weighing covers speech and information. -/
theorem WeighedFreedom.speech {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} (E : Expression W) (h : C.WeighedFreedom compt lift l) : WeighedSpeech C E compt lift l :=
  fun b x _ => h b x

/-- The cascade's freedom step (the strict weighing) covers speech and information: a law passing it passes
the weighing for every speech and information liberty. -/
theorem WeighedFreedomStrict.speech {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} (E : Expression W)
    (h : C.WeighedFreedomStrict compt lift l) : WeighedSpeech C E compt lift l :=
  WeighedFreedom.speech E h.weighed

/-- **(d) Curtailing speech passes the weighing only when the expected protection of others is at least the
speech's expected value to speaker and listeners (utilitarian).** -/
theorem weighedSpeech_iff (E : Expression W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) :
    WeighedSpeech C E compt lift l ↔ ∀ b x, (E.speech x ∨ E.information x) → ¬ C.free l b x →
      lift l b x ∈ C.feasible → ∀ᶠ T in Filter.atTop, C.chance b * holderValue C compt l (lift l b x) b +
        othersValue C l (lift l b x) b T ≤ protection C l (lift l b x) b T := by
  refine forall_congr' fun b => forall_congr' fun x => forall_congr' fun _ => ?_
  constructor
  · intro h hcur hf
    filter_upwards [h hcur hf, Filter.eventually_ge_atTop (W.gen b)] with T hT hTb
    have := weighing_identity compt l (lift l b x) b hTb
    linarith
  · intro h hcur hf
    filter_upwards [h hcur hf, Filter.eventually_ge_atTop (W.gen b)] with T hT hTb
    have := weighing_identity compt l (lift l b x) b hTb
    linarith

/-- The holder's value, as the weighing counts it, is at least its plain gain in expected welfare. -/
theorem expWelfare_sub_le_holderValue (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) :
    C.expWelfare l' b - C.expWelfare l b ≤ holderValue C compt l l' b := by
  unfold Contract.expWelfare Contract.holderValue
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun s _ => by
    have := Freedom.le_judged (C := C) (compt := compt) (l := l) (l' := l') (b := b) s b
    nlinarith [C.prob_pos s]

/-- **The bar a censorship must clear (utilitarian; G2).** If a law passes the ex ante weighing (weak form) and
curtails a liberty of `b` that an actor `k` enforces at a cost of at least `v` to `b` whenever `k` is bad (chance `p`,
the same for every actor) or errs (chance `e`), then over every long enough horizon the expected protection of others
is at least `chance b · v · (p + e)` plus the liberty's value to everyone else (for speech: the listeners). The
cascade's freedom step asks for strictly more (`censor_bar_strict`). -/
theorem censor_bar {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law}
    {b : W.Being} {x : W.Liberty} {k : W.Being} {err : C.State → Prop} {v : ℝ}
    (hw : C.WeighedFreedom compt lift l) (hcur : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hc : HolderCost C l (lift l b x) b k err v) :
    ∀ᶠ T in Filter.atTop, C.chance b * (v * (Contract.pBad C k + errChance C k err)) +
      othersValue C l (lift l b x) b T ≤ protection C l (lift l b x) b T := by
  have h := (weighedFreedom_iff compt lift l).1 hw b x hcur hf
  have hv := (expWelfare_gap hc).trans (expWelfare_sub_le_holderValue compt l (lift l b x) b)
  exact h.mono fun T hT => by
    have := mul_le_mul_of_nonneg_left hv (C.chance_pos b).le
    linarith

/-- **The bar, strict form: the cascade's freedom step (utilitarian; G2; "in doubt, freedom").** If a law
passes the strict weighing (`WeighedFreedomStrict`) and curtails a liberty of `b` that an actor `k` enforces at a cost
of at least `v` to `b` whenever `k` is bad (chance `p`) or errs (chance `e`), then over every long enough horizon the
expected protection of others strictly exceeds `chance b · v · (p + e)` plus the liberty's value to everyone else. -/
theorem censor_bar_strict {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} {k : W.Being} {err : C.State → Prop} {v : ℝ}
    (hw : C.WeighedFreedomStrict compt lift l) (hcur : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hc : HolderCost C l (lift l b x) b k err v) :
    ∀ᶠ T in Filter.atTop, C.chance b * (v * (Contract.pBad C k + errChance C k err)) +
      othersValue C l (lift l b x) b T < protection C l (lift l b x) b T := by
  have h := (weighedFreedomStrict_iff compt lift l).1 hw b x hcur hf
  have hv := (expWelfare_gap hc).trans (expWelfare_sub_le_holderValue compt l (lift l b x) b)
  exact h.mono fun T hT => by
    have := mul_le_mul_of_nonneg_left hv (C.chance_pos b).le
    linarith

/-- **The same bar for an exception to privacy (utilitarian; G2).** A disclosure of `d`'s personal information to a
holder `a` without `d`'s consent (a curtailment of `d`'s control) passes the weighing (weak form) only if the expected
protection of others is at least `chance d · H · (p + e)`, where `H` is what a bad holder (chance `p`) or a breach
(chance `e`) costs `d`. -/
theorem disclosure_bar {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law}
    {d : W.Being} {x : W.Liberty} {a : W.Being} {err : C.State → Prop} {H : ℝ}
    (hw : C.WeighedFreedom compt lift l) (hcur : ¬ C.free l d x) (hf : lift l d x ∈ C.feasible)
    (hc : HolderCost C l (lift l d x) d a err H) :
    ∀ᶠ T in Filter.atTop, C.chance d * (H * (Contract.pBad C a + errChance C a err)) +
      othersValue C l (lift l d x) d T ≤ protection C l (lift l d x) d T :=
  censor_bar hw hcur hf hc

/-- **The disclosure bar, strict form (utilitarian; G2; the cascade's freedom step).** A disclosure of `d`'s
personal information to a holder `a` without `d`'s consent passes the strict weighing only if the expected protection
of others strictly exceeds `chance d · H · (p + e)`. -/
theorem disclosure_bar_strict {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {d : W.Being} {x : W.Liberty} {a : W.Being} {err : C.State → Prop} {H : ℝ}
    (hw : C.WeighedFreedomStrict compt lift l) (hcur : ¬ C.free l d x) (hf : lift l d x ∈ C.feasible)
    (hc : HolderCost C l (lift l d x) d a err H) :
    ∀ᶠ T in Filter.atTop, C.chance d * (H * (Contract.pBad C a + errChance C a err)) +
      othersValue C l (lift l d x) d T < protection C l (lift l d x) d T :=
  censor_bar_strict hw hcur hf hc

/-- **Harmless speech is never curtailed by the weighing (utilitarian).** If an interested censor's curtailment of
`b`'s liberty costs `b` at least `v > 0` whenever the censor is bad, and nobody else can expect more under it (no
direct harm is prevented), the law fails the weighing, even in its weak form. -/
theorem not_weighed_of_harmless {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} {k : W.Being} {err : C.State → Prop} {v : ℝ}
    (hcur : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) (hc : HolderCost C l (lift l b x) b k err v)
    (hv : 0 < v) (hharm : ∀ c, c ≠ b → C.expWelfare l c ≤ C.expWelfare (lift l b x) c) :
    ¬ C.WeighedFreedom compt lift l := by
  intro hw
  classical
  obtain ⟨T, hT⟩ := (censor_bar hw hcur hf hc).exists
  have hp : protection C l (lift l b x) b T = 0 := Finset.sum_eq_zero fun c hc' => by
    rw [max_eq_right (by linarith [hharm c (Finset.ne_of_mem_erase hc')]), mul_zero]
  have ho : 0 ≤ othersValue C l (lift l b x) b T :=
    Finset.sum_nonneg fun c _ => mul_nonneg (C.chance_pos c).le (le_max_right _ _)
  have hpos : 0 < C.chance b * (v * (Contract.pBad C k + errChance C k err)) :=
    mul_pos (C.chance_pos b) (mul_pos hv (add_pos_of_pos_of_nonneg (Contract.pBad_pos hc.holder_actor)
      (errChance_nonneg k err)))
  linarith

/-- **Harmless speech is never curtailed by the cascade's freedom step (utilitarian).** Under the hypotheses
of `not_weighed_of_harmless` the law fails the strict weighing (`WeighedFreedomStrict`) too. -/
theorem not_weighedStrict_of_harmless {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {b : W.Being} {x : W.Liberty} {k : W.Being}
    {err : C.State → Prop} {v : ℝ} (hcur : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hc : HolderCost C l (lift l b x) b k err v) (hv : 0 < v)
    (hharm : ∀ c, c ≠ b → C.expWelfare l c ≤ C.expWelfare (lift l b x) c) :
    ¬ C.WeighedFreedomStrict compt lift l :=
  fun hw => not_weighed_of_harmless hcur hf hc hv hharm hw.weighed

/-- **The cascade's freedom step binds every admitted law (weak form)** (the freedom step is step 2, after
step 1, protection from suffering, and weighs in the strict form). If some law left by step 1 passes the strict
weighing, every law the cascade admits passes the weighing. -/
theorem cascade_weighs {I : Institutions C} {t : ℝ}
    (hstep : ∃ l ∈ C.cascadeSuffering, C.WeighedFreedomStrict I.competent I.lift l) {l : C.Law}
    (hl : l ∈ C.Cascade I t) : C.WeighedFreedom I.competent I.lift l :=
  (Contract.cascade_freedom hstep hl).weighed

/-- **The cascade's freedom step binds every admitted law, strict form** ("in doubt, freedom"). If some law
left by step 1 passes the strict weighing, every law the cascade admits passes it. -/
theorem cascade_weighs_strict {I : Institutions C} {t : ℝ}
    (hstep : ∃ l ∈ C.cascadeSuffering, C.WeighedFreedomStrict I.competent I.lift l) {l : C.Law}
    (hl : l ∈ C.Cascade I t) : C.WeighedFreedomStrict I.competent I.lift l :=
  Contract.cascade_freedom hstep hl

/-- **Every law the cascade admits clears the censor's bar** (utilitarian; G2), whenever the freedom step binds:
whenever some law left by step 1 passes the strict weighing. -/
theorem cascade_censor_bar {I : Institutions C} {t : ℝ}
    (hstep : ∃ l ∈ C.cascadeSuffering, C.WeighedFreedomStrict I.competent I.lift l) {l : C.Law}
    (hl : l ∈ C.Cascade I t) {b : W.Being} {x : W.Liberty} {k : W.Being} {err : C.State → Prop} {v : ℝ}
    (hcur : ¬ C.free l b x) (hf : I.lift l b x ∈ C.feasible) (hc : HolderCost C l (I.lift l b x) b k err v) :
    ∀ᶠ T in Filter.atTop, C.chance b * (v * (Contract.pBad C k + errChance C k err)) +
      othersValue C l (I.lift l b x) b T ≤ protection C l (I.lift l b x) b T :=
  censor_bar (cascade_weighs hstep hl) hcur hf hc

/-- **Every law the cascade admits clears the censor's bar strictly** (utilitarian; G2; "in doubt, freedom"),
whenever the freedom step binds: the expected protection of others strictly exceeds `chance b · v · (p + e)` plus the
liberty's value to everyone else. -/
theorem cascade_censor_bar_strict {I : Institutions C} {t : ℝ}
    (hstep : ∃ l ∈ C.cascadeSuffering, C.WeighedFreedomStrict I.competent I.lift l) {l : C.Law}
    (hl : l ∈ C.Cascade I t) {b : W.Being} {x : W.Liberty} {k : W.Being} {err : C.State → Prop} {v : ℝ}
    (hcur : ¬ C.free l b x) (hf : I.lift l b x ∈ C.feasible) (hc : HolderCost C l (I.lift l b x) b k err v) :
    ∀ᶠ T in Filter.atTop, C.chance b * (v * (Contract.pBad C k + errChance C k err)) +
      othersValue C l (I.lift l b x) b T < protection C l (I.lift l b x) b T :=
  censor_bar_strict (cascade_weighs_strict hstep hl) hcur hf hc

end Weighing

/-! ## 5. Models: the regime world and the privacy world

Built with `Lex.Freedom.Small.mk`, so every axiom of `Lex.Axioms` holds in each: individuals 0 and 1 act, the dolphin 2
does not; four equally likely states; in the states `(0, _)` individual 0 is the bad actor, in the states `(1, _)`
individual 1 (each with the same chance, G2); chances (standing) 2, 2 and 1. -/

namespace Models

open Lex.Freedom.Small

/-- **A concave trade-off.** For every chooser, when `2 g ≤ H`, two positions losing `g` from `1 + g` weigh no more
than one position gaining `H` from `-H`: `2 φ(1 + g) + φ(-H) ≤ 2 φ(1) + φ(0)`. -/
theorem concave_trade {φ : ℝ → ℝ} (hφ : Chooser φ) {g H : ℝ} (hg : 0 ≤ g) (hgH : 2 * g ≤ H) :
    2 * φ (1 + g) + φ (-H) ≤ 2 * φ 1 + φ 0 := by
  rcases hg.eq_or_lt with rfl | hg
  · have : φ (-H) ≤ φ 0 := hφ.1 (by linarith)
    simp only [add_zero]
    linarith
  · have hH : 0 < H := by linarith
    have s1 := hφ.2.slope_anti_adjacent (Set.mem_univ (-H)) (Set.mem_univ (1 : ℝ)) (show -H < 0 by linarith)
      (show (0 : ℝ) < 1 by norm_num)
    have s2 := hφ.2.slope_anti_adjacent (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 + g)) (show (0 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) < 1 + g by linarith)
    have hm : 0 ≤ φ 1 - φ 0 := sub_nonneg.2 (hφ.1 (by norm_num))
    simp only [sub_zero, div_one, zero_sub, neg_neg, add_sub_cancel_left] at s1 s2
    rw [le_div_iff₀ hH] at s1
    rw [div_le_iff₀ hg] at s2
    nlinarith [mul_nonneg hm (sub_nonneg.2 hgH)]

/-! ### The regime world: free speech, an interested censor, an independent court -/

/-- Three regimes for the speech of individual 0: free speech; an interested censor (individual 1), who suppresses
the harmful part of the speech and, in the states in which it is bad, also the speaker's truths about itself; and an
independent court, which suppresses only the harmful part. -/
inductive Regime
  | free
  | censor
  | court
  deriving DecidableEq

/-- **The regime world's welfare table.** The speaker 0 gets 1 from its truths and `g` from a part of its speech that
harms the dolphin 2 directly by `H` (incitement against it, say). Individual 1 gets 0 whatever the regime: what it
gains by suppressing truths about itself is malice, which the veil does not count. -/
noncomputable def regimeW (g H : ℝ) : Regime → S4 → B3 → ℝ
  | .free, _, b => if b = 0 then 1 + g else if b = 1 then 0 else -H
  | .censor, s, b => if b = 0 then (if s.1 = 1 then 0 else 1) else 0
  | .court, _, b => if b = 0 then 1 else 0

/-- The speaker's liberty (to say the harmful part) is free only under free speech. -/
def regimeFree : Regime → B3 → Unit → Prop := fun l b _ => l = .free ∨ b ≠ 0

/-- The lift of every curtailment is free speech. -/
def regimeLift : Regime → B3 → Unit → Regime := fun _ _ _ => .free

/-- The regime world with the feasible regimes `feas`. -/
noncomputable abbrev regimeM (feas : Set Regime) (g H : ℝ) : Contract world3 :=
  mk Regime feas (regimeW g H) regimeFree

theorem V3_free (φ : ℝ → ℝ) (g H : ℝ) : V3 φ (regimeW g H .free) = 4 * (2 * φ (1 + g) + 2 * φ 0 + φ (-H)) := by
  simp [V3, regimeW]; ring

theorem V3_censor (φ : ℝ → ℝ) (g H : ℝ) : V3 φ (regimeW g H .censor) = 4 * φ 1 + 16 * φ 0 := by
  simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, regimeW]; ring

theorem V3_court (φ : ℝ → ℝ) (g H : ℝ) : V3 φ (regimeW g H .court) = 8 * φ 1 + 12 * φ 0 := by
  simp [V3, regimeW]; ring

/-- In the states in which individual 1 is bad, the first coordinate is 1. -/
theorem bad_one {s : S4} (hs : bad3 s 1) : s.1 = 1 := by
  rcases hs with ⟨-, h⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · exact h

/-- **The censor is interested** (against the court): it costs the speaker its truths whenever it is bad. -/
theorem regime_interested (feas : Set Regime) (g H : ℝ) :
    InterestedCensor (regimeM feas g H) .censor .court 1 0 where
  censor_actor := by decide
  never_worse s := by
    show regimeW g H .censor s 0 ≤ regimeW g H .court s 0
    simp only [regimeW]
    split_ifs <;> norm_num
  bad_suppresses s hs := by
    show regimeW g H .censor s 0 < regimeW g H .court s 0
    simp [regimeW, bad_one hs]

/-- **The quantitative premise holds in the regime world**: the censor costs the speaker 1 whenever it is bad. -/
theorem regime_holderCost (feas : Set Regime) (g H : ℝ) :
    HolderCost (regimeM feas g H) .censor .court 0 1 (fun _ => False) 1 where
  holder_actor := by decide
  never_gains := (regime_interested feas g H).never_worse
  bad_cost s hs := by
    show regimeW g H .censor s 0 + 1 ≤ regimeW g H .court s 0
    simp [regimeW, bad_one hs]
  err_cost _ h := h.elim

/-- Between the censor and the court, nobody but the speaker is affected. -/
theorem regime_others (feas : Set Regime) (g H : ℝ) :
    DirectHarmOnly (regimeM feas g H) .censor .court 0 ∅ := by
  intro φ _ c hc _
  refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
  show (1 : ℝ) * φ (regimeW g H .censor s c) = 1 * φ (regimeW g H .court s c)
  simp [regimeW, hc]

/-- **An independent court beats an interested censor (every chooser), whatever the harm.** Restricting the same
harmful speech, the court is superior: the censor, bad in some state (G2), also suppresses truths about itself. -/
theorem court_superior_censor (feas : Set Regime) (g H : ℝ) :
    (regimeM feas g H).Superior .court .censor :=
  censorship_superior (regime_interested feas g H) (regime_others feas g H)

/-- **An interested censor is never justified** where an independent court is feasible (every chooser). -/
theorem censor_not_justified {feas : Set Regime} (h : Regime.court ∈ feas) (g H : ℝ) :
    ¬ (regimeM feas g H).Justified .censor :=
  not_justified_censorship h (regime_interested feas g H) (regime_others feas g H)

/-- With no direct harm (`H = 0`) the censor is interested against free speech too. -/
theorem harmless_interested (feas : Set Regime) {g : ℝ} (hg : 0 ≤ g) :
    InterestedCensor (regimeM feas g 0) .censor .free 1 0 where
  censor_actor := by decide
  never_worse s := by
    show regimeW g 0 .censor s 0 ≤ regimeW g 0 .free s 0
    simp only [regimeW]
    split_ifs <;> linarith
  bad_suppresses s hs := by
    show regimeW g 0 .censor s 0 < regimeW g 0 .free s 0
    simp only [regimeW, bad_one hs, ite_true]
    linarith

/-- With no direct harm, free speech harms nobody else. -/
theorem harmless_others (feas : Set Regime) (g : ℝ) : DirectHarmOnly (regimeM feas g 0) .censor .free 0 ∅ := by
  intro φ _ c hc _
  refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
  show (1 : ℝ) * φ (regimeW g 0 .censor s c) = 1 * φ (regimeW g 0 .free s c)
  by_cases h1 : c = 1
  · subst h1; simp [regimeW]
  · simp [regimeW, hc, h1]

/-- **Free speech beats the interested censor of harmless speech (every chooser)** (`censorship_superior` in the
model). -/
theorem free_superior_censor (feas : Set Regime) {g : ℝ} (hg : 0 ≤ g) :
    (regimeM feas g 0).Superior .free .censor :=
  censorship_superior (harmless_interested feas hg) (harmless_others feas g)

/-- **Free speech beats even the court where the speech harms nobody (every chooser).** -/
theorem free_superior_court (feas : Set Regime) {g : ℝ} (hg : 0 < g) :
    (regimeM feas g 0).Superior .free .court := by
  refine Contract.superior_of_paretoBetter ⟨fun s b => ?_, ((0 : Fin 2), (0 : Fin 2)), (0 : B3), ?_⟩
  · show regimeW g 0 .court s b ≤ regimeW g 0 .free s b
    by_cases h0 : b = 0
    · subst h0; simp [regimeW]; linarith
    · by_cases h1 : b = 1
      · subst h1; simp [regimeW]
      · simp [regimeW, h0, h1]
  · show regimeW g 0 .court ((0 : Fin 2), (0 : Fin 2)) 0 < regimeW g 0 .free ((0 : Fin 2), (0 : Fin 2)) 0
    simp [regimeW, hg]

/-- **Where the line falls, for every chooser.** Every chooser weakly prefers the court's restriction of the harmful
speech to free speech if and only if the harm `H` is at least `2 g`: the speech's value `g` to the speaker, weighted
by the speaker's chance (2) against the victim's (1). -/
theorem court_prefers_iff (feas : Set Regime) {g H : ℝ} (hg : 0 ≤ g) :
    (regimeM feas g H).Prefers .court .free ↔ 2 * g ≤ H := by
  constructor
  · intro h
    obtain ⟨T, hT⟩ := (h.apply id chooser_id).exists
    rw [value_mk, value_mk, V3_free, V3_court] at hT
    simp only [id] at hT
    linarith
  · intro h
    exact prefers_mk fun φ hφ => by
      rw [V3_free, V3_court]
      have := concave_trade hφ hg h
      linarith

/-- **The court's restriction is superior to free speech when the harm exceeds the weighted value (every chooser
weakly, the utilitarian strictly).** -/
theorem court_superior_free (feas : Set Regime) {g H : ℝ} (hg : 0 ≤ g) (h : 2 * g < H) :
    (regimeM feas g H).Superior .court .free := by
  refine ⟨(court_prefers_iff feas hg).2 h.le, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
  rw [value_mk, value_mk, V3_free, V3_court]
  simp only [id]
  linarith

/-- **The veil leaves a range (every chooser).** When the harm is positive but below the weighted value
(`0 < H < 2 g`), both free speech and the court's restriction are justified: the utilitarian prefers free speech,
the maximin chooser the restriction. The censor is not. -/
theorem range_justified {g H : ℝ} (hH : 0 < H) (h : H < 2 * g) :
    (regimeM Set.univ g H).Justified .free ∧ (regimeM Set.univ g H).Justified .court ∧
      ¬ (regimeM Set.univ g H).Justified .censor := by
  have hg : 0 ≤ g := by linarith
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    censor_not_justified (Set.mem_univ _) g H⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · refine not_superior_mk ⟨id, chooser_id, ?_⟩
      rw [V3_free, V3_censor]
      simp only [id]
      linarith
    · refine not_superior_mk ⟨id, chooser_id, ?_⟩
      rw [V3_free, V3_court]
      simp only [id]
      linarith
  · cases l'
    · refine not_superior_mk ⟨fun x => min x 0, chooser_min 0, ?_⟩
      rw [V3_free, V3_court]
      have e1 : min (1 + g) (0 : ℝ) = 0 := min_eq_right (by linarith)
      have e2 : min (-H) (0 : ℝ) = -H := min_eq_left (by linarith)
      have e3 : min (1 : ℝ) 0 = 0 := min_eq_right (by norm_num)
      simp only [e1, e2, e3, min_self]
      linarith
    · exact Contract.superior_asymm (court_superior_censor Set.univ g H)
    · exact Contract.superior_irrefl _

/-- **The weighing on the court (weak form; utilitarian, as the cascade's step is).** The court's restriction passes the
ex ante weighing if and only if the harm is at least the speech's weighted value, `2 g ≤ H`. The cascade's freedom step
(strict form) asks `2 g < H` (`weighedStrict_court_iff`). -/
theorem weighed_court_iff {g H : ℝ} (hg : 0 ≤ g) :
    (regimeM Set.univ g H).WeighedFreedom capAll regimeLift .court ↔ 2 * g ≤ H := by
  have hj : (regimeM Set.univ g H).judged capAll .court .free 0 = regimeW g H .free :=
    Freedom.judged_eq_of_le fun s _ => by
      show regimeW g H .court s 0 ≤ regimeW g H .free s 0
      simp only [regimeW, ite_true]
      linarith
  constructor
  · intro h
    obtain ⟨T, hT⟩ := (h 0 () (by show ¬ regimeFree .court 0 (); simp [regimeFree]) (Set.mem_univ _)).exists
    rw [show regimeLift .court 0 () = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_court] at hT
    simp only [id] at hT
    linarith
  · intro h b x hcur _
    have hb : b = 0 := by
      by_contra hb
      exact hcur (Or.inr hb)
    subst hb
    refine Filter.Eventually.of_forall fun T => ?_
    rw [show regimeLift .court 0 x = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_court]
    simp only [id]
    linarith


/-- **The cascade's freedom step on the court (utilitarian; strict form, "in doubt, freedom").** The court's
restriction passes the strict weighing if and only if the harm strictly exceeds the speech's weighted value,
`2 g < H`. -/
theorem weighedStrict_court_iff {g H : ℝ} (hg : 0 ≤ g) :
    (regimeM Set.univ g H).WeighedFreedomStrict capAll regimeLift .court ↔ 2 * g < H := by
  have hj : (regimeM Set.univ g H).judged capAll .court .free 0 = regimeW g H .free :=
    Freedom.judged_eq_of_le fun s _ => by
      show regimeW g H .court s 0 ≤ regimeW g H .free s 0
      simp only [regimeW, ite_true]
      linarith
  constructor
  · intro h
    obtain ⟨T, hT⟩ := (h 0 () (by show ¬ regimeFree .court 0 (); simp [regimeFree]) (Set.mem_univ _)).exists
    rw [show regimeLift .court 0 () = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_court] at hT
    simp only [id] at hT
    linarith
  · intro h b x hcur _
    have hb : b = 0 := by
      by_contra hb
      exact hcur (Or.inr hb)
    subst hb
    refine Filter.Eventually.of_forall fun T => ?_
    rw [show regimeLift .court 0 x = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_court]
    simp only [id]
    linarith

/-- **The weighing on the interested censor (weak form; utilitarian).** The censor passes the weighing if and only if
the harm is at least `1 + 2 g`: the speech's weighted value `2 g` plus what the censor costs the speaker when it is bad
(the speaker's chance 2 × the censor's chance of being bad, one half, × the truths' worth 1). This is `censor_bar` in
the model; the cascade's freedom step asks `1 + 2 g < H` (`weighedStrict_censor_iff`). -/
theorem weighed_censor_iff {g H : ℝ} (hg : 0 ≤ g) :
    (regimeM Set.univ g H).WeighedFreedom capAll regimeLift .censor ↔ 1 + 2 * g ≤ H := by
  have hj : (regimeM Set.univ g H).judged capAll .censor .free 0 = regimeW g H .free :=
    Freedom.judged_eq_of_le fun s _ => by
      show regimeW g H .censor s 0 ≤ regimeW g H .free s 0
      simp only [regimeW]
      split_ifs <;> linarith
  constructor
  · intro h
    obtain ⟨T, hT⟩ := (h 0 () (by show ¬ regimeFree .censor 0 (); simp [regimeFree]) (Set.mem_univ _)).exists
    rw [show regimeLift .censor 0 () = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_censor] at hT
    simp only [id] at hT
    linarith
  · intro h b x hcur _
    have hb : b = 0 := by
      by_contra hb
      exact hcur (Or.inr hb)
    subst hb
    refine Filter.Eventually.of_forall fun T => ?_
    rw [show regimeLift .censor 0 x = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_censor]
    simp only [id]
    linarith

/-- **The cascade's freedom step on the interested censor (utilitarian; strict form).** The censor passes the
strict weighing if and only if the harm strictly exceeds `1 + 2 g`. This is `censor_bar_strict` in the model. -/
theorem weighedStrict_censor_iff {g H : ℝ} (hg : 0 ≤ g) :
    (regimeM Set.univ g H).WeighedFreedomStrict capAll regimeLift .censor ↔ 1 + 2 * g < H := by
  have hj : (regimeM Set.univ g H).judged capAll .censor .free 0 = regimeW g H .free :=
    Freedom.judged_eq_of_le fun s _ => by
      show regimeW g H .censor s 0 ≤ regimeW g H .free s 0
      simp only [regimeW]
      split_ifs <;> linarith
  constructor
  · intro h
    obtain ⟨T, hT⟩ := (h 0 () (by show ¬ regimeFree .censor 0 (); simp [regimeFree]) (Set.mem_univ _)).exists
    rw [show regimeLift .censor 0 () = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_censor] at hT
    simp only [id] at hT
    linarith
  · intro h b x hcur _
    have hb : b = 0 := by
      by_contra hb
      exact hcur (Or.inr hb)
    subst hb
    refine Filter.Eventually.of_forall fun T => ?_
    rw [show regimeLift .censor 0 x = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_censor]
    simp only [id]
    linarith

/-- **In the range the veil leaves, the weighing chooses free speech (weak form).** With `0 < H < 2 g`, free speech is
justified and passes the weighing (it curtails nothing), while the court's restriction, also justified, fails it. -/
theorem range_freedom_step {g H : ℝ} (hH : 0 < H) (h : H < 2 * g) :
    (regimeM Set.univ g H).Justified .free ∧
      (regimeM Set.univ g H).WeighedFreedom capAll regimeLift .free ∧
      (regimeM Set.univ g H).Justified .court ∧
      ¬ (regimeM Set.univ g H).WeighedFreedom capAll regimeLift .court := by
  have hg : 0 ≤ g := by linarith
  obtain ⟨hf, hc, -⟩ := range_justified hH h
  refine ⟨hf, fun b x hx => absurd (Or.inl rfl) hx, hc, fun hw => ?_⟩
  have := (weighed_court_iff hg).1 hw
  linarith

/-- **In the range the veil leaves, the cascade's freedom step (strict form) chooses free speech.** With
`0 < H < 2 g`, free speech is justified and passes the strict weighing (it curtails nothing), while the court's
restriction, also justified, fails it. -/
theorem range_freedom_step_strict {g H : ℝ} (hH : 0 < H) (h : H < 2 * g) :
    (regimeM Set.univ g H).Justified .free ∧
      (regimeM Set.univ g H).WeighedFreedomStrict capAll regimeLift .free ∧
      (regimeM Set.univ g H).Justified .court ∧
      ¬ (regimeM Set.univ g H).WeighedFreedomStrict capAll regimeLift .court := by
  obtain ⟨hf, -, hc, hn⟩ := range_freedom_step hH h
  exact ⟨hf, Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl, hc, fun hs => hn hs.weighed⟩

/-- **`InterestedCensor` and `DirectHarmOnly ∅` are consistent**: in the regime world with no direct harm both hold
(the censor against free speech), and free speech is justified. -/
theorem speech_premises_consistent {g : ℝ} (hg : 0 ≤ g) :
    InterestedCensor (regimeM Set.univ g 0) .censor .free 1 0 ∧
      DirectHarmOnly (regimeM Set.univ g 0) .censor .free 0 ∅ ∧
      HolderCost (regimeM Set.univ g 0) .censor .court 0 1 (fun _ => False) 1 ∧
      (regimeM Set.univ g 0).Justified .free := by
  refine ⟨harmless_interested _ hg, harmless_others _ g, regime_holderCost _ g 0,
    Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩
  show regimeW g 0 l' s b ≤ regimeW g 0 .free s b
  by_cases h0 : b = 0
  · subst h0
    cases l' <;> simp only [regimeW] <;> split_ifs <;> linarith
  · by_cases h1 : b = 1
    · subst h1
      cases l' <;> simp [regimeW]
    · cases l' <;> simp [regimeW, h0, h1]

/-- **`DirectHarmOnly ∅` is needed.** With free speech and the interested censor the only feasible regimes, the
speech worth nothing to its speaker beyond its truths (`g = 0`) and harming the dolphin by 2: the censorship is
justified (the maximin chooser prefers it), it curtails the speaker's liberty, and the censor is interested. The veil
alone does not free speech that harms a third party directly; by `speech_boundary` the dolphin is the being it
protects. -/
theorem direct_harm_needed :
    (regimeM {.free, .censor} 0 2).Justified .censor ∧ ¬ (regimeM {.free, .censor} 0 2).free .censor 0 () ∧
      InterestedCensor (regimeM {.free, .censor} 0 2) .censor .free 1 0 := by
  refine ⟨⟨Or.inr rfl, fun l' hl' => ?_⟩, by show ¬ regimeFree .censor 0 (); simp [regimeFree], ?_⟩
  · rcases hl' with rfl | rfl
    · refine not_superior_mk ⟨fun x => min x 0, chooser_min 0, ?_⟩
      rw [V3_free, V3_censor]
      norm_num
    · exact Contract.superior_irrefl _
  · refine ⟨by decide, fun s => ?_, fun s hs => ?_⟩
    · show regimeW 0 2 .censor s 0 ≤ regimeW 0 2 .free s 0
      simp only [regimeW]
      split_ifs <;> norm_num
    · show regimeW 0 2 .censor s 0 < regimeW 0 2 .free s 0
      simp [regimeW, bad_one hs]

/-- **`InterestedCensor` is needed.** With free speech and the court the only feasible regimes, and speech worth
nothing beyond its truths and harming nobody (`g = H = 0`), the court's restriction is justified and curtails the
speaker's liberty, nobody is harmed directly, and no actor is an interested censor of it: a costless curtailment is a
tie, which neither the veil nor the weak weighing rejects. The cascade's freedom step in its strict form
(`WeighedFreedomStrict`, "in doubt, freedom") settles it: the curtailment fails it (`interest_strict`). -/
theorem interest_needed :
    (regimeM {.free, .court} 0 0).Justified .court ∧ ¬ (regimeM {.free, .court} 0 0).free .court 0 () ∧
      DirectHarmOnly (regimeM {.free, .court} 0 0) .court .free 0 ∅ ∧
      ∀ k, ¬ InterestedCensor (regimeM {.free, .court} 0 0) .court .free k 0 := by
  have heq : ∀ s c, regimeW 0 0 .free s c = regimeW 0 0 .court s c := fun s c => by
    by_cases h0 : c = 0
    · subst h0; simp [regimeW]
    · by_cases h1 : c = 1
      · subst h1; simp [regimeW]
      · simp [regimeW, h0, h1]
  refine ⟨⟨Or.inr rfl, fun l' hl' => ?_⟩, by show ¬ regimeFree .court 0 (); simp [regimeFree], ?_, ?_⟩
  · rcases hl' with rfl | rfl
    · exact Contract.not_superior_of_le fun s b => (heq s b).le
    · exact Contract.superior_irrefl _
  · intro φ _ c _ _
    exact le_of_eq (Finset.sum_congr rfl fun s _ => by
      show (1 : ℝ) * φ (regimeW 0 0 .court s c) = 1 * φ (regimeW 0 0 .free s c)
      rw [heq])
  · intro k hk
    obtain ⟨s, hs⟩ := ((regimeM {.free, .court} 0 0).bad_possible k hk.censor_actor).1
    have := hk.bad_suppresses s hs
    change regimeW 0 0 .court s 0 < regimeW 0 0 .free s 0 at this
    rw [heq] at this
    exact lt_irrefl _ this

/-- **"In doubt, freedom" settles the costless curtailment.** In the world of `interest_needed`, the court's
costless restriction passes the weak weighing (a tie: lifting it raises no value) but fails the cascade's freedom step,
the strict weighing (`WeighedFreedomStrict`): a curtailment stands only if the protection of others strictly exceeds
the freedom's value, and here both are nothing. -/
theorem interest_strict :
    (regimeM {.free, .court} 0 0).WeighedFreedom capAll regimeLift .court ∧
      ¬ (regimeM {.free, .court} 0 0).WeighedFreedomStrict capAll regimeLift .court := by
  have hj : (regimeM {.free, .court} 0 0).judged capAll .court .free 0 = regimeW 0 0 .free :=
    Freedom.judged_eq_of_le fun s _ => by
      show regimeW 0 0 .court s 0 ≤ regimeW 0 0 .free s 0
      simp [regimeW]
  refine ⟨fun b x hcur _ => ?_, fun h => ?_⟩
  · have hb : b = 0 := by
      by_contra hb
      exact hcur (Or.inr hb)
    subst hb
    refine Filter.Eventually.of_forall fun T => ?_
    rw [show regimeLift .court 0 x = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_court]
    simp only [id]
    linarith
  · obtain ⟨T, hT⟩ := (h 0 () (by show ¬ regimeFree .court 0 (); simp [regimeFree]) (Or.inl rfl)).exists
    rw [show regimeLift .court 0 () = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_court] at hT
    simp only [id] at hT
    linarith

/-! ### The privacy world: control or exposure of individual 0's personal information -/

/-- **The privacy world's welfare table.** Under control (`true`) individual 0 discloses nothing it does not consent
to; under exposure (`false`) individual 1 holds 0's data and, in the states in which it is bad, harms 0 by `H`. The
disclosure protects the dolphin from a harm `D` (a public-health or court use, say); without it the dolphin bears
`D`. -/
noncomputable def privW (H D : ℝ) : Bool → S4 → B3 → ℝ
  | true, _, b => if b = 0 then 1 else if b = 1 then 0 else -D
  | false, s, b => if b = 0 then (if s.1 = 1 then 1 - H else 1) else 0

/-- The privacy world: individual 0's control of its information is its liberty, free under `true`. -/
noncomputable abbrev privM (H D : ℝ) : Contract world3 := mk Bool Set.univ (privW H D) (freeR 0)

theorem V3_control (φ : ℝ → ℝ) (H D : ℝ) : V3 φ (privW H D true) = 4 * (2 * φ 1 + 2 * φ 0 + φ (-D)) := by
  simp [V3, privW]; ring

theorem V3_exposure (φ : ℝ → ℝ) (H D : ℝ) :
    V3 φ (privW H D false) = 4 * φ 1 + 4 * φ (1 - H) + 12 * φ 0 := by
  simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, privW]; ring

/-- **Exposure holds in the privacy world**: a bad holder harms the subject. -/
theorem priv_exposure {H : ℝ} (hH : 0 < H) (D : ℝ) : Exposure (privM H D) false true 1 0 where
  holder_actor := by decide
  subject_never_worse s := by
    show privW H D false s 0 ≤ privW H D true s 0
    simp only [privW]
    split_ifs <;> linarith
  bad_holder_harms s hs := by
    show privW H D false s 0 < privW H D true s 0
    simp only [privW, bad_one hs, ite_true]
    linarith

/-- **`Exposure` and `DirectHarmOnly ∅` are consistent; the right to control holds (every chooser).** With no
protective use (`D = 0`), control is justified and exposure is not. -/
theorem privacy_consistent {H : ℝ} (hH : 0 < H) :
    Exposure (privM H 0) false true 1 0 ∧ DirectHarmOnly (privM H 0) false true 0 ∅ ∧
      (privM H 0).Justified true ∧ ¬ (privM H 0).Justified false := by
  have hD : DirectHarmOnly (privM H 0) false true 0 ∅ := by
    intro φ _ c hc _
    refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
    show (1 : ℝ) * φ (privW H 0 false s c) = 1 * φ (privW H 0 true s c)
    by_cases h1 : c = 1
    · subst h1; simp [privW]
    · simp [privW, hc, h1]
  refine ⟨priv_exposure hH 0, hD, justified_bool true (Contract.not_superior_of_le fun s b => ?_),
    not_justified_exposure (Set.mem_univ _) (priv_exposure hH 0) hD⟩
  show privW H 0 false s b ≤ privW H 0 true s b
  by_cases h0 : b = 0
  · subst h0
    simp only [privW]
    split_ifs <;> linarith
  · by_cases h1 : b = 1
    · subst h1; simp [privW]
    · simp [privW, h0, h1]

/-- **`DirectHarmOnly ∅` is needed for privacy: the exceptions.** Where the disclosure protects the dolphin from a
harm as large as what the bad holder costs the subject (`H = D = 1`), exposure is justified (the maximin chooser
prefers it) although a bad holder harms the subject. -/
theorem privacy_exception : (privM 1 1).Justified false ∧ Exposure (privM 1 1) false true 1 0 := by
  refine ⟨justified_bool false (not_superior_mk ⟨fun x => min x 0, chooser_min 0, ?_⟩), priv_exposure one_pos 1⟩
  show V3 (fun x => min x 0) (privW 1 1 true) < V3 (fun x => min x 0) (privW 1 1 false)
  rw [V3_control, V3_exposure]
  norm_num

/-- **The exception's weighing (weak form; utilitarian).** A disclosure without consent passes the weighing if and only
if the protection it gives (`D`, to the dolphin, of chance 1) is at least what the subject expects to lose (`H` with
chance one half, weighted by the subject's chance 2): `H ≤ D`. This is `disclosure_bar` in the model; the cascade's
freedom step asks `H < D` (`privacy_weighedStrict_iff`). -/
theorem privacy_weighed_iff {H D : ℝ} (hH : 0 ≤ H) :
    (privM H D).WeighedFreedom capAll liftB false ↔ H ≤ D := by
  have hj : (privM H D).judged capAll false true 0 = privW H D true :=
    Freedom.judged_eq_of_le fun s _ => by
      show privW H D false s 0 ≤ privW H D true s 0
      simp only [privW]
      split_ifs <;> linarith
  constructor
  · intro h
    obtain ⟨T, hT⟩ := (h 0 () (freeR_false 0) (Set.mem_univ _)).exists
    rw [show liftB false 0 () = true from rfl, hj, valueP_mk, value_mk, V3_control, V3_exposure] at hT
    simp only [id] at hT
    linarith
  · intro h b x hcur _
    obtain ⟨-, rfl⟩ := freeR_not (x := x) hcur
    refine Filter.Eventually.of_forall fun T => ?_
    rw [show liftB false 0 x = true from rfl, hj, valueP_mk, value_mk, V3_control, V3_exposure]
    simp only [id]
    linarith

/-- **The exception at the cascade's freedom step (utilitarian; strict form, "in doubt, freedom").** A
disclosure without consent passes the strict weighing if and only if the protection it gives strictly exceeds what the
subject expects to lose: `H < D`. This is `disclosure_bar_strict` in the model. -/
theorem privacy_weighedStrict_iff {H D : ℝ} (hH : 0 ≤ H) :
    (privM H D).WeighedFreedomStrict capAll liftB false ↔ H < D := by
  have hj : (privM H D).judged capAll false true 0 = privW H D true :=
    Freedom.judged_eq_of_le fun s _ => by
      show privW H D false s 0 ≤ privW H D true s 0
      simp only [privW]
      split_ifs <;> linarith
  constructor
  · intro h
    obtain ⟨T, hT⟩ := (h 0 () (freeR_false 0) (Set.mem_univ _)).exists
    rw [show liftB false 0 () = true from rfl, hj, valueP_mk, value_mk, V3_control, V3_exposure] at hT
    simp only [id] at hT
    linarith
  · intro h b x hcur _
    obtain ⟨-, rfl⟩ := freeR_not (x := x) hcur
    refine Filter.Eventually.of_forall fun T => ?_
    rw [show liftB false 0 x = true from rfl, hj, valueP_mk, value_mk, V3_control, V3_exposure]
    simp only [id]
    linarith

/-- **`Exposure` is needed.** Where a holder of the subject's information cannot harm it (`H = 0`) and the disclosure
protects nobody (`D = 0`), exposure is justified (a tie), it curtails the subject's control, and no actor's holding
harms the subject: the veil alone does not give the right to control. The cascade's freedom step in its strict form
("in doubt, freedom") settles it: exposure fails it (`exposure_strict`). -/
theorem exposure_needed :
    (privM 0 0).Justified false ∧ ¬ (privM 0 0).free false 0 () ∧ ∀ a, ¬ Exposure (privM 0 0) false true a 0 := by
  have heq : ∀ s c, privW 0 0 true s c = privW 0 0 false s c := fun s c => by
    by_cases h0 : c = 0
    · subst h0; simp [privW]
    · by_cases h1 : c = 1
      · subst h1; simp [privW]
      · simp [privW, h0, h1]
  refine ⟨justified_bool false (Contract.not_superior_of_le fun s b => (heq s b).le), freeR_false 0,
    fun a ha => ?_⟩
  obtain ⟨s, hs⟩ := ((privM 0 0).bad_possible a ha.holder_actor).1
  have := ha.bad_holder_harms s hs
  change privW 0 0 false s 0 < privW 0 0 true s 0 at this
  rw [heq] at this
  exact lt_irrefl _ this

/-- **"In doubt, freedom" keeps the subject's control.** In the world of `exposure_needed` (`H = D = 0`),
exposure passes the weak weighing (a tie) but fails the cascade's freedom step, the strict weighing. -/
theorem exposure_strict :
    (privM 0 0).WeighedFreedom capAll liftB false ∧ ¬ (privM 0 0).WeighedFreedomStrict capAll liftB false :=
  ⟨(privacy_weighed_iff le_rfl).2 le_rfl, fun h => lt_irrefl (0 : ℝ) ((privacy_weighedStrict_iff le_rfl).1 h)⟩

end Models

/-! ## Disapproval is no direct harm (from `Lex.EducationII`) -/

section DisapprovalHarm

variable {W : World} {C : Contract W}

/-- **Disapproval is no direct harm** (every chooser): if lifting a restriction of the speaker `t`'s speech costs
every other being only disapproval, the speech harms nobody directly (`DirectHarmOnly` with no one in `D`). -/
theorem directHarmOnly_of_only (D : Disapproval C) {l l' : C.Law} {t : W.Being} (h : D.Only l l' t) :
    DirectHarmOnly C l l' t ∅ :=
  fun _ hφ c hc _ => Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (hφ.1 (D.welfare_le_of_only h s c hc)) (C.prob_pos s).le

end DisapprovalHarm

end Lex.Speech
