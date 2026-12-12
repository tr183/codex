/-
Lex.Freedom: P7 (freedom) restated as an ex ante weighing and derived from the veil; paternalism as the
code settles it.

P7: maximize freedom of beings to the extent a curtailment is not required to protect others. It is restated here as
an ex ante weighing. The rules adopted on paternalism: no hard
paternalism over competent beings; competence judged by capacity, not kind; guardianship where a being cannot judge
its own good; soft measures that keep the choice the being's own are allowed; contracts surrendering liberty are not
enforced, and non-enforcement is not coercion; restricting manipulation by others is protection, not paternalism;
addiction or a passing loss of capacity is treated as guardianship while it lasts, with support rather than bans.
The rule on surrender is narrow: only an irreversible surrender of liberty, or an irreversible binding
of one's future self, goes unenforced; a reversible commitment (exit with damages) may be enforced.

What is derived (every chooser unless said otherwise).
- (a) The core's `MaxFreedom` is too weak once there are bad actors. `maxFreedom_of_misuse`: if every liberty can be
  misused by a bad holder to cost somebody else anything at all (`MisuseRisk`), `MaxFreedom` holds of every law,
  including one that curtails every liberty. `Small.maxFreedom_too_weak`: for every `ε ∈ (0, 1]`, a world meeting all
  axioms in which it permits curtailing a liberty worth 8 to its holder to protect another being by `4 ε`
  (`Small.misuse_stakes`), a curtailment every chooser rejects and the restated P7 forbids.
- (b) P7 restated (`ExAnteFreedom compt lift l`): a curtailment of a liberty `x` of a being `b` stands only if the
  law that lifts it (`lift l b x`: `x` freed for `b`, every other liberty kept), with `b`'s own welfare counted as no
  lower than under the curtailment in every state in which `b` can judge its own good (`judged`), is not superior
  behind the veil. Why this form:
  * an ex ante weighing by the veil's own choosers, so negligible protection cannot justify a curtailment
    (`Small.maxFreedom_too_weak`); for a utilitarian it weighs the freedom's expected value against the expected
    protection of others (`utilitarian_weighing`);
  * no hard paternalism: a curtailment that protects nobody else breaks it (`not_exAnteFreedom_of_selfRegarding`);
    only the holder's own losses are discounted, protection of others counts in full (`Contract.judged_other`);
  * the floor is state by state: with an ex ante floor, risk-averse choosers could curtail a liberty for its holder's
    own sake (`Small.risk_rule`, `Small.risk_choosers`); Harsanyi choosers never would (`utilitarian_prefers_lift`);
  * it compares with the lift, not with every law that frees `x`: the literal reading counts an expropriation of the
    holder bundled with the freedom as costless (`Small.bundle`);
  * for a being without capacity (in a state) it is the veil's own verdict: guardianship (`guardianship`,
    `judged_of_not_capable`);
  * it is never weaker than the veil's verdict on the lift (`ExAnteFreedom.not_superior_lift`).
- (c) `exAnteFreedom_of_justified`: every justified law satisfies it, under `Sovereign` (a being never worse off,
  in a state in which it has capacity, for having a liberty). `never_worse_of_decline` derives `Sovereign` from I1
  and G where the being is a good, self-interested actor that can decline.
- (d) Paternalism, as adopted:
  * no hard paternalism over beings with capacity: derived where `Sovereign` holds; otherwise the rule (below);
  * competence by capacity, not kind (`ByCapacity`): every theorem here holds for every competence predicate;
  * (1) guardianship: `guardianship`, `Small.guardianship_dolphin` (the core's P7 forbids the veil's curtailment
    there; the restated P7 does not);
  * (2) soft measures curtail nothing, so P7 never forbids them (`freedom_of_free`); the veil prefers a soft measure
    to a ban iff it costs less than the liberty is worth (`Small.soft_superior_ban_iff`), and to doing nothing iff
    it costs no more than the harm it prevents (`Small.soft_superior_nothing_iff`); `Small.soft_only`;
  * (3) non-enforcement of a contract surrendering liberty curtails nothing (`freedom_of_free`); in
    `Small.servitude` the veil alone allows both, the restated P7 voids enforcement;
  * (4) restricting manipulation by others is protection: `Small.manipulation`;
  * (5) a passing loss of capacity: `judged_of_not_capable`, `Small.passing_incapacity`, `Small.selfHarm_passing`.
- (e) `Small.selfHarm_independent`: without `Sovereign` the veil curtails a self-harming liberty that the restated
  P7 (for a being counted as having capacity) protects; so the premise is needed.

Premises introduced: `IsLift` (vocabulary: the lift), `Sovereign` (needed: `Small.selfHarm_independent`; consistent:
`Small.misuse_premises`, `Small.tie_sovereign`), `SovereignExAnte` (weaker; not enough for every chooser:
`Small.risk_rule`), `MisuseRisk` (consistent: `Small.misuse_risk`), and a competence predicate `compt`.

Not derivable, and the priority rules.
- The strict restated P7, "in a tie, freedom" (`ExAnteFreedomStrict`), is not derivable from V and sovereignty
  (`Small.tie_not_strict`). This module first proposed a tie-break BELOW the veil: take a justified law with no freer
  justified law (`FreestJustified`, the freest justified law). It always exists with finitely many laws
  (`exists_freestJustified`) and then meets `ExAnteFreedomStrict` (`FreestJustified.exAnteFreedomStrict`); it never
  overrides the veil. the cascade took instead, as its freedom step below the veil, the ex ante weighing in
  its strict form (`Contract.WeighedFreedomStrict`, "in doubt, freedom": a curtailment stands only if the protection of
  others strictly exceeds the freedom's value). `FreestJustified` is not that strict form: as a filter it would also
  drop curtailments whose protection strictly exceeds the freedom's value. `ExAnteFreedomStrict` is the rule against
  hard paternalism (next item).
- No hard paternalism where sovereignty fails for a being with capacity (risk, commitment): a rule ABOVE the veil,
  `JustifiedWithin {l | ExAnteFreedomStrict …}`; it always leaves a choice (`exists_justifiedWithin_freedom`); in the
  risk world it chooses within the veil's verdict (`Small.risk_rule`).
- Contracts surrendering liberty irreversibly are not enforced: a rule above the veil
  (`Contract.NoSurrenderEnforced`: only an irreversible surrender goes unenforced; a reversible commitment may
  be enforced); in `Small.servitude`, where the servant cannot leave at any price (`Small.servIrreversible`), the
  restated P7 already gives it.
- Support rather than bans while capacity is lost: derived where a soft measure costs less than the liberty is worth
  (`Small.soft_superior_ban_iff`); elsewhere it is a rule of the code.
- Competence by capacity, not kind: a rule of the code (`ByCapacity`).

The small worlds (`Small`) each satisfy every axiom of `Lex.Axioms` by construction (`Small.mk`).

`valueP`, `PrefersP`, `SuperiorP`, `judged`, `IsLift`, `ExAnteFreedom`,
`ExAnteFreedomStrict` and `FreestJustified` are the core's (namespace `Lex.Contract`), as are `superior_irrefl` and
`superior_trans`. The core's `Liberties` supplies
the lift and the competence predicate (`Institutions.lift`, `Institutions.competent`).

Also the core's: `judged_other`, `value_id_eq`, `chooser_incr` and `superiorP_of_le` (`Contract.judged_other`, ...), and
`Contract.NoSurrenderEnforced`, the rule on surrender with its "irreversible" (`Small.servitude` states it with
`Small.servIrreversible`).
-/
import Lex.Axioms

open Finset

namespace Lex.Freedom

open Contract (valueP PrefersP SuperiorP judged IsLift ExAnteFreedom ExAnteFreedomStrict FreestJustified
  superior_irrefl superior_trans judged_other value_id_eq chooser_incr NoSurrenderEnforced superiorP_of_le)

/-! ## 1. Welfare profiles behind the veil

`valueP`, `PrefersP` and `SuperiorP` (what a welfare profile is worth behind the veil, and the veil's order on
profiles) are the core's (`Contract.valueP`, `Contract.PrefersP`, `Contract.SuperiorP`). -/

section General

variable {W : World} (C : Contract W)

/-! ## 2. The restated P7

`judged`, `IsLift`, `ExAnteFreedom`, `ExAnteFreedomStrict` and `FreestJustified` are the core's
(`Contract.judged`, ...; `Contract.FreestJustified` is the tie-break toward freedom). -/

/-- The literal reading over *every* feasible law that frees `x` and keeps all other liberties (not only the lift).
It is shown below (`Small.bundle`) to be the wrong form: it counts an expropriation of `b` bundled with the freedom as
costless. -/
def ExAnteFreedomAny (compt : C.State → W.Being → Prop) (l : C.Law) : Prop :=
  ∀ b x, ¬ C.free l b x → ∀ l' ∈ C.feasible, C.free l' b x → (∀ c y, C.free l c y → C.free l' c y) →
    ¬ SuperiorP C (judged C compt l l' b) (C.welfare l)

/-- **Premise (sovereignty).** A being that can judge its own good is never worse off, in any state in which it can,
for having a liberty: it can decline to use it, and its merely having the liberty does not turn others against it.
(`never_worse_of_decline` derives this from the incentives premise I1 in the states where the being is a good,
self-interested actor that can decline.) -/
structure Sovereign (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) : Prop where
  never_worse : ∀ l b x s, l ∈ C.feasible → ¬ C.free l b x → lift l b x ∈ C.feasible → compt s b →
    C.welfare l s b ≤ C.welfare (lift l b x) s b

/-- **The weaker, ex ante form of sovereignty.** A being with capacity throughout has, for having a liberty, an
expected welfare no lower. -/
def SovereignExAnte (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) : Prop :=
  ∀ l b x, l ∈ C.feasible → ¬ C.free l b x → lift l b x ∈ C.feasible → (∀ s, compt s b) →
    C.expWelfare l b ≤ C.expWelfare (lift l b x) b

/-- **Misuse risk (premise G at its broadest).** Wherever a law curtails a liberty, every feasible law that frees it
(keeping all other liberties) lets its holder, in some state where the holder is a bad actor, make some other being
worse off, by however little. -/
def MisuseRisk : Prop :=
  ∀ l b x, ¬ C.free l b x → ∀ l' ∈ C.feasible, C.free l' b x → (∀ c y, C.free l c y → C.free l' c y) →
    ∃ s, C.bad s b ∧ ∃ b', b' ≠ b ∧ C.welfare l' s b' < C.welfare l s b'

/-- **The rule: competence by capacity, not kind.** Whether a being can judge its own good in a state depends only
on its capacity there (measured the same way for humans, AIs and merged beings): beings of equal capacity are equally
competent. Every theorem in this module holds for every competence predicate, so for every one that meets this test. -/
def ByCapacity {Cap : Type*} (cap : C.State → W.Being → Cap) (compt : C.State → W.Being → Prop) : Prop :=
  ∀ s b b', cap s b = cap s b' → (compt s b ↔ compt s b')

/- **The rule on surrendered liberty** is the core's `Contract.NoSurrenderEnforced C bySurrender irreversible l`: no
liberty is curtailed by enforcing a being's own IRREVERSIBLE surrender of it; a reversible
commitment (exit with damages) may be enforced. The stronger form (no enforced surrender at all)
implies it (`Contract.noSurrenderEnforced_of_none`). -/

variable {C} {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}

/-! ## 3. Lemmas about profiles -/

/-- `Superior` between laws is `SuperiorP` between their welfare profiles. -/
theorem superior_iff {l l' : C.Law} : C.Superior l l' ↔ SuperiorP C (C.welfare l) (C.welfare l') := Iff.rfl

/-- `Prefers` between laws is `PrefersP` between their welfare profiles. -/
theorem prefers_iff {l l' : C.Law} : C.Prefers l l' ↔ PrefersP C (C.welfare l) (C.welfare l') := Iff.rfl

/-- A profile no lower for anyone anywhere is worth no less to any chooser. -/
theorem valueP_mono {w v : C.State → W.Being → ℝ} (h : ∀ s b, w s b ≤ v s b) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (T : ℕ) : valueP C T φ w ≤ valueP C T φ v :=
  Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hφ.1 (h s b)) (Contract.weight_pos s b).le

/-- Raising a superior profile keeps it superior. -/
theorem SuperiorP.mono {w v w' : C.State → W.Being → ℝ} (hs : SuperiorP C w w') (h : ∀ s b, w s b ≤ v s b) :
    SuperiorP C v w' := by
  refine ⟨fun φ hφ => (hs.1 φ hφ).mono fun T hT => hT.trans (valueP_mono h hφ T), ?_⟩
  obtain ⟨φ, hφ, hev⟩ := hs.2
  exact ⟨φ, hφ, hev.mono fun T hT => hT.trans_le (valueP_mono h hφ T)⟩

/-- A profile no lower for anyone anywhere is weakly preferred by every chooser. -/
theorem prefersP_of_le {w w' : C.State → W.Being → ℝ} (h : ∀ s b, w' s b ≤ w s b) : PrefersP C w w' :=
  fun _ hφ => Filter.Eventually.of_forall fun T => valueP_mono h hφ T

/- **Pareto for profiles** (a profile better for some being in some state and worse for none is superior):
`Contract.superiorP_of_le`. -/

/-- The judged profile is never below the freeing law's own profile. -/
theorem le_judged {l l' : C.Law} {b : W.Being} (s : C.State) (c : W.Being) :
    C.welfare l' s c ≤ judged C compt l l' b s c := by
  unfold judged
  split_ifs
  exacts [le_max_left _ _, le_rfl]

/-- Where `b` can judge its own good, its judged welfare is never below its welfare under the curtailment. -/
theorem self_le_judged {l l' : C.Law} {b : W.Being} {s : C.State} (h : compt s b) :
    C.welfare l s b ≤ judged C compt l l' b s b := by
  unfold judged
  split_ifs with h'
  · exact le_max_right _ _
  · exact absurd ⟨rfl, h⟩ h'

/- **Protection of others counts in full** (`Contract.judged_other`, in the core): the floor
touches only the holder of the liberty; every other being is judged by what the freeing law gives it. -/

/-- **While a being lacks capacity, the veil decides directly.** In a state where `b` cannot judge its own good
(a passing loss of capacity, an addiction while it lasts), its welfare is judged as it is. -/
theorem judged_of_not_capable {l l' : C.Law} {b c : W.Being} {s : C.State} (h : ¬ compt s b) :
    judged C compt l l' b s c = C.welfare l' s c := by
  unfold judged
  split_ifs with h'
  · exact absurd h'.2 h
  · rfl

/-- If the freeing law is no worse for `b` wherever `b` can judge its own good, the floor changes nothing. -/
theorem judged_eq_of_le {l l' : C.Law} {b : W.Being}
    (h : ∀ s, compt s b → C.welfare l s b ≤ C.welfare l' s b) : judged C compt l l' b = C.welfare l' := by
  funext s c
  unfold judged
  split_ifs with hc
  · obtain ⟨rfl, hc⟩ := hc
    exact max_eq_left (h s hc)
  · rfl

/-! ## 4. The derivation (task (c)) and what the restated P7 says (task (b)) -/

/-- **P7 restated, derived from V under sovereignty (every chooser).** Every law the contract under the veil does
not reject satisfies the restated P7, provided a being that can judge its own good is never worse off for having a
liberty. -/
theorem exAnteFreedom_of_justified (hS : Sovereign C compt lift) {l : C.Law} (h : C.Justified l) :
    ExAnteFreedom C compt lift l := by
  intro b x hx hf hsup
  rw [judged_eq_of_le fun s hs => hS.never_worse l b x s h.1 hx hf hs] at hsup
  exact h.2 _ hf hsup

/-- **Guardianship (every chooser, no premise).** For a being that cannot judge its own good in any state (an
animal, a child, an impaired being, possibly an immature AI), the restated P7's clause is the veil's own verdict on
the lift, and every justified law meets it. -/
theorem guardianship {l : C.Law} (h : C.Justified l) {b : W.Being} {x : W.Liberty} (hb : ∀ s, ¬ compt s b)
    (hf : lift l b x ∈ C.feasible) : ¬ SuperiorP C (judged C compt l (lift l b x) b) (C.welfare l) := by
  rw [judged_eq_of_le fun s hs => absurd hs (hb s)]
  exact h.2 _ hf

/-- **No hard paternalism (every chooser).** A curtailment of a liberty of a being with capacity that protects
nobody else (no other being is worse off under the lift in any state) breaks the restated P7, whenever the liberty is
of some use to its holder in some state, however much the holder may lose by it elsewhere. -/
theorem not_exAnteFreedom_of_selfRegarding {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b)
    (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c)
    (hgain : ∃ s, C.welfare l s b < C.welfare (lift l b x) s b) : ¬ ExAnteFreedom C compt lift l := by
  intro h
  refine h b x hx hf (superiorP_of_le (fun s c => ?_) ?_)
  · by_cases hc : c = b
    · subst hc
      exact self_le_judged (hb s)
    · exact (hothers s c hc).trans (le_judged s c)
  · obtain ⟨s, hs⟩ := hgain
    exact ⟨s, b, hs.trans_le (le_judged s b)⟩

/-- **The restated P7 is never weaker than the veil's verdict on the lift.** A law meeting it is not rejected in
favour of the law that lifts any of its curtailments. -/
theorem ExAnteFreedom.not_superior_lift {l : C.Law} (h : ExAnteFreedom C compt lift l) {b : W.Being}
    {x : W.Liberty} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) : ¬ C.Superior (lift l b x) l :=
  fun hs => h b x hx hf (SuperiorP.mono hs fun s c => le_judged s c)

/-- The strict form implies the restated P7. -/
theorem ExAnteFreedomStrict.exAnteFreedom {l : C.Law} (h : ExAnteFreedomStrict C compt lift l) :
    ExAnteFreedom C compt lift l :=
  fun b x hx hf hs => h b x hx hf hs.1

/-- **The strict form contains the core's test.** Under it, a curtailment of a liberty of a being with capacity
protects somebody else: under the lift some other being is worse off in some state. -/
theorem ExAnteFreedomStrict.protects {l : C.Law} (h : ExAnteFreedomStrict C compt lift l) {b : W.Being}
    {x : W.Liberty} (hb : ∀ s, compt s b) (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) :
    ∃ s c, c ≠ b ∧ C.welfare (lift l b x) s c < C.welfare l s c := by
  by_contra hn
  simp only [not_exists, not_and, not_lt] at hn
  refine h b x hx hf (prefersP_of_le fun s c => ?_)
  by_cases hc : c = b
  · subst hc
    exact self_le_judged (hb s)
  · exact (hn s c hc).trans (le_judged s c)

/-- A law that curtails nothing (whatever soft measures it carries: information, cooling-off periods, defaults with
opt-out, a capacity check before an irreversible step) satisfies the restated P7 in both forms and the core's P7.
Soft measures keep the liberty, so they are not curtailments and P7 never forbids them; whether to adopt one is the
veil's question. The same holds of non-enforcement of a contract surrendering a liberty: the being keeps it. -/
theorem freedom_of_free {l : C.Law} (h : ∀ b x, C.free l b x) :
    ExAnteFreedomStrict C compt lift l ∧ ExAnteFreedom C compt lift l ∧ C.MaxFreedom l :=
  ⟨fun b x hx => absurd (h b x) hx, fun b x hx => absurd (h b x) hx, fun b x hx => absurd (h b x) hx⟩

/-! ## 5. Sovereignty from incentives; the utilitarian weighing -/

/-- **Declining, derived from I1 and G.** A good, self-interested actor that, under the freeing law, could act as it
does under the curtailment and get its welfare there ("it can decline to use the liberty") is no worse off for the
liberty. In states where it is bad (it may hurt itself for malice) or not self-interested, sovereignty is a further
premise. -/
theorem never_worse_of_decline {l l' : C.Law} {s : C.State} {b : W.Being} (ha : W.actor b)
    (hsel : C.selfish s b) (hgood : ¬ C.bad s b) (hdec : C.payoffIf l' s b (C.act l s b) = C.welfare l s b) :
    C.welfare l s b ≤ C.welfare l' s b := by
  have h1 := C.self_interest l' s b ha hsel (C.act l s b)
  rwa [hdec, C.payoff_act, C.malice_good l' s b hgood, add_zero] at h1

/-- State-by-state sovereignty implies the ex ante form. -/
theorem Sovereign.exAnte (hS : Sovereign C compt lift) : SovereignExAnte C compt lift :=
  fun l b x hl hx hf hb => Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (hS.never_worse l b x s hl hx hf (hb s)) (C.prob_pos s).le

/- A utilitarian chooser's value of a law is the chance-weighted sum of expected welfare: `Contract.value_id_eq`,
in the core. -/

open Classical in
/-- **The ex ante weighing, for a utilitarian chooser.** What a freeing law `l'` gains over the curtailment `l` is
the freedom's expected value to its holder `b` less the expected protection the curtailment gives everybody else. The
core's P7 asks only whether the protection term is positive somewhere; the restated P7 weighs the two. -/
theorem utilitarian_weighing (l l' : C.Law) (b : W.Being) {T : ℕ} (hT : W.gen b ≤ T) :
    C.value T id l' - C.value T id l =
      C.chance b * (C.expWelfare l' b - C.expWelfare l b) -
        ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c) := by
  rw [value_id_eq, value_id_eq, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (W.mem_upto.2 hT)]
  have : ∑ c ∈ (W.upto T).erase b, (C.chance c * C.expWelfare l' c - C.chance c * C.expWelfare l c) =
      - ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [this]
  ring

/-- **Harsanyi choosers are never hard paternalists (utilitarian choosers only).** If a being with capacity
judges ex ante that a liberty does not lower its expected welfare, and its use harms nobody else, a utilitarian
chooser weakly prefers the freedom over every horizon. Maximin-type choosers can strictly prefer the curtailment
(`Small.risk_choosers`): their risk aversion overrides the holder's own judgment, which is why the restated P7 needs
sovereignty state by state. -/
theorem utilitarian_prefers_lift (hS : SovereignExAnte C compt lift) {l : C.Law} {b : W.Being} {x : W.Liberty}
    (hl : l ∈ C.feasible) (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) (hb : ∀ s, compt s b)
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c) (T : ℕ) :
    C.value T id l ≤ C.value T id (lift l b x) := by
  rw [value_id_eq, value_id_eq]
  refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos c).le
  by_cases hc : c = b
  · subst hc
    exact hS l c x hl hx hf hb
  · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hothers s c hc) (C.prob_pos s).le

/-! ## 6. The core's P7 is too weak under G (task (a), general part) -/

/-- **Under misuse risk the core's P7 constrains nothing.** If every liberty could be misused by a bad holder to
cost somebody else something in some state, however little, then `MaxFreedom` holds of every law, including one that
curtails every liberty. -/
theorem maxFreedom_of_misuse (h : MisuseRisk C) (l : C.Law) : C.MaxFreedom l := by
  intro b x hx l' hl' hf hk
  obtain ⟨s, -, b', hb', hlt⟩ := h l b x hx l' hl' hf hk
  exact ⟨s, b', hb', hlt⟩

/-! ## 7. The tie-break toward freedom, and the priority rules -/

/-- A feasible law weakly preferred by every chooser to a justified law is itself justified. -/
theorem justified_of_prefers {l l' : C.Law} (h : C.Justified l) (hf : l' ∈ C.feasible) (hp : C.Prefers l' l) :
    C.Justified l' := by
  refine ⟨hf, fun l'' hl'' hs => h.2 l'' hl'' ⟨fun φ hφ => ?_, ?_⟩⟩
  · exact ((hs.1 φ hφ).and (hp φ hφ)).mono fun T hT => hT.2.trans hT.1
  · obtain ⟨φ, hφ, hev⟩ := hs.2
    exact ⟨φ, hφ, (hev.and (hp φ hφ)).mono fun T hT => hT.2.trans_lt hT.1⟩

/-- **The freest justified law meets the strict restated P7 (every chooser).** Under sovereignty, a justified law with
no freer justified law (`FreestJustified`) satisfies `ExAnteFreedomStrict`: no curtailment survives a tie.
(`FreestJustified` is the freest justified law, not a strict form of anything; the strict form of the cascade's
weighing is `Contract.WeighedFreedomStrict`.) -/
theorem FreestJustified.exAnteFreedomStrict (hL : IsLift C lift) (hS : Sovereign C compt lift) {l : C.Law}
    (h : FreestJustified C l) : ExAnteFreedomStrict C compt lift l := by
  intro b x hx hf hp
  rw [judged_eq_of_le fun s hs => hS.never_worse l b x s h.1.1 hx hf hs] at hp
  exact hx (h.2 _ (justified_of_prefers h.1 hf hp) (hL.keeps l b x) b x (hL.frees l b x))

/-- **The tie-break is always available.** With finitely many laws, if any law is justified, some justified law has
no freer justified law. -/
theorem exists_freestJustified [Finite C.Law] (h : ∃ l, C.Justified l) : ∃ l, FreestJustified C l := by
  obtain ⟨l, hl⟩ := Set.Finite.exists_maximalFor (fun l : C.Law => {p : W.Being × W.Liberty | C.free l p.1 p.2})
    {l | C.Justified l} (Set.toFinite _) h
  refine ⟨l, hl.1, fun l' hl' hk c y hy => ?_⟩
  have hle : {p : W.Being × W.Liberty | C.free l p.1 p.2} ≤ {p : W.Being × W.Liberty | C.free l' p.1 p.2} := by
    intro p hp
    exact hk p.1 p.2 hp
  have h2 := hl.2 hl' hle
  have hmem : (c, y) ∈ {p : W.Being × W.Liberty | C.free l' p.1 p.2} := hy
  exact h2 hmem

/-- **A priority rule above the veil is never empty-handed.** With finitely many laws, if some feasible law meets the
rule `S`, the contract has a choice within it (`JustifiedWithin S`). -/
theorem exists_justifiedWithin [Finite C.Law] (S : Set C.Law) (hS : ∃ l ∈ C.feasible, l ∈ S) :
    ∃ l, C.JustifiedWithin S l := by
  have : IsTrans C.Law C.Superior := ⟨fun _ _ _ => superior_trans⟩
  have : Std.Irrefl C.Superior := ⟨superior_irrefl⟩
  obtain ⟨l, hl, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl C.Superior).has_min
    {l | l ∈ C.feasible ∧ l ∈ S} (by obtain ⟨l, h1, h2⟩ := hS; exact ⟨l, h1, h2⟩)
  exact ⟨l, hl.1, hl.2, fun l' h1 h2 => hmin l' ⟨h1, h2⟩⟩

/-- **The rule "no hard paternalism" is consistent with the veil.** With finitely many laws and a feasible law that
curtails nothing, the contract has a choice among the laws meeting the strict restated P7 (so the restated P7 too). -/
theorem exists_justifiedWithin_freedom [Finite C.Law] (hfree : ∃ l ∈ C.feasible, ∀ b x, C.free l b x) :
    ∃ l, C.JustifiedWithin {l | ExAnteFreedomStrict C compt lift l} l := by
  obtain ⟨l, hl, hall⟩ := hfree
  exact exists_justifiedWithin _ ⟨l, hl, (freedom_of_free (compt := compt) (lift := lift) hall).1⟩

end General

/-! ## 8. Small worlds: a builder

Every model below has three beings (0 and 1 individuals who act, 2 a dolphin that neither acts nor makes the
contract), four equally likely states (the first coordinate says which individual is the bad actor, so G holds with
chance one half each; the second is an independent fact used where a liberty serves its holder in some states and
harms it in others), and a set of laws given by a welfare table. Every axiom of `Lex.Axioms` holds in each. -/

namespace Small

/-- Three beings: 0 and 1 individuals who act; 2 a dolphin. -/
abbrev B3 := Fin 3

/-- Four states: (which individual is bad, an independent fact). -/
abbrev S4 := Fin 2 × Fin 2

/-- The kinds: two individuals and a dolphin. -/
def kind3 : B3 → Kind := ![.human, .human, .animal]

/-- The world of the small models: all on Earth, generation 0, in a body; the dolphin is not an actor or a party. -/
abbrev world3 : World where
  Being := B3
  Entity := Empty
  kind := kind3
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party b := b ≠ 2
  actor b := b ≠ 2
  members e := e.elim
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B3
  lineage b := b
  lives := fun b => by fin_cases b <;> simp [kind3, Kind.Lives]
  entity_backed := fun e => e.elim
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun b hb => by fin_cases b <;> simp_all [kind3]
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

/-- In states `(0, _)` individual 0 is the bad actor, in states `(1, _)` individual 1. -/
def bad3 (s : S4) (b : B3) : Prop := (s.1 = 0 ∧ b = 0) ∨ (s.1 = 1 ∧ b = 1)

instance (s : S4) (b : B3) : Decidable (bad3 s b) := by unfold bad3; infer_instance

/-- Chances (and standing): 2 for each individual, 1 for the dolphin. -/
noncomputable def chance3 (b : B3) : ℝ := if b = 2 then 1 else 2

/-- The contract of a small world with laws `L`, feasible laws `feas`, welfare table `w` and liberties `fr`.
Welfare is resources less suffering: the positive part of `w` is the being's share, the negative part its
suffering. -/
noncomputable abbrev mk (L : Type) (feas : Set L) (w : L → S4 → B3 → ℝ) (fr : L → B3 → Unit → Prop) :
    Contract world3 where
  Law := L
  feasible := feas
  State := S4
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := bad3
  bad_actor := fun s b h => by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  some_bad := by decide
  some_good := by decide
  bad_possible := by decide
  bad_chance_eq := fun b b' hb hb' => by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp_all [bad3] <;> decide
  chance := chance3
  chance_pos := fun b => by unfold chance3; split_ifs <;> norm_num
  standing := chance3
  standing_split := fun L => by simp
  copies_equal := fun b b' h => by rw [show b = b' from h]
  persons_equal := fun b b' hb hb' => by fin_cases b <;> fin_cases b' <;> simp_all [kind3, chance3]
  animal_lower := fun b b' hb hb' => by fin_cases b <;> fin_cases b' <;> simp_all [kind3, chance3]
  welfare l s b := w l s b
  suffering l s b := max (-(w l s b)) 0
  share l s b := max (w l s b) 0
  good _ x _ := x
  env l s _ _ := ∑ c : B3, max (w l s c) 0
  use l s _ _ := ∑ c : B3, max (w l s c) 0
  regen _ x := 2 * x
  suffering_nonneg := fun _ _ _ => le_max_right _ _
  suffering_sentient := fun _ _ _ h => (h trivial).elim
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun l s b => (max_zero_sub_eq_self (w l s b)).symm
  good_mono_share := fun _ _ _ _ h => h
  good_mono_env := fun _ _ _ _ _ => le_rfl
  use_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_step := fun _ _ _ _ => by ring
  regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
  share_nonneg := fun _ _ _ => le_max_right _ _
  budget := fun _ _ _ _ g _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ g) fun _ _ _ => le_max_right _ _
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := w l s b
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun _ _ _ => (add_zero _).symm
  selfish _ _ := True
  self_interest := fun _ _ _ _ _ _ => le_rfl
  mostly_selfish := fun _ _ => by simp
  holds _ _ _ := True
  free := fr
  Measure := Empty
  inForce _ _ := False
  without _ m := m.elim
  without_feasible := fun _ m _ _ => m.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := ∅
  power _ _ _ _ := 0
  power_nonneg := fun _ _ _ _ => le_rfl
  power_total := fun _ _ _ _ => by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope := fun _ _ h => h.elim
  smaller_irrefl := fun _ h => h
  able_scope := fun _ _ _ => subset_rfl

variable {L : Type} {feas : Set L} {w : L → S4 → B3 → ℝ} {fr : L → B3 → Unit → Prop}

/-- In a small world a being's expected welfare is the sum of its welfare over the four states. -/
theorem expWelfare_mk (l : L) (b : B3) : (mk L feas w fr).expWelfare l b = ∑ s : S4, w l s b := by
  show ∑ s ∈ (Finset.univ : Finset S4), (1 : ℝ) * w l s b = _
  simp

/-- Every horizon covers all three beings. -/
theorem upto3 (T : ℕ) : world3.upto T = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => world3.mem_upto.2 (Nat.zero_le T)

/-- A profile's value in a small world, the same over every horizon. -/
noncomputable def V3 (φ : ℝ → ℝ) (v : S4 → B3 → ℝ) : ℝ :=
  ∑ s : S4, (2 * φ (v s 0) + 2 * φ (v s 1) + φ (v s 2))

/-- In a small world a profile's value over any horizon is `V3`. -/
theorem valueP_mk (T : ℕ) (φ : ℝ → ℝ) (v : S4 → B3 → ℝ) : valueP (mk L feas w fr) T φ v = V3 φ v := by
  show ∑ s ∈ (Finset.univ : Finset S4), ∑ b ∈ world3.upto T, (1 : ℝ) * chance3 b * φ (v s b) = V3 φ v
  rw [upto3]
  unfold V3
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Fin.sum_univ_three, chance3]

/-- In a small world a law's value over any horizon is `V3` of its welfare table. -/
theorem value_mk (T : ℕ) (φ : ℝ → ℝ) (l : L) : (mk L feas w fr).value T φ l = V3 φ (w l) :=
  valueP_mk T φ (w l)

/-- Superiority in a small world, checked on `V3`. -/
theorem superiorP_mk {v v' : S4 → B3 → ℝ} (hle : ∀ φ, Chooser φ → V3 φ v' ≤ V3 φ v)
    (hlt : ∃ φ, Chooser φ ∧ V3 φ v' < V3 φ v) : SuperiorP (mk L feas w fr) v v' := by
  refine ⟨fun φ hφ => Filter.Eventually.of_forall fun T => ?_, ?_⟩
  · rw [valueP_mk, valueP_mk]
    exact hle φ hφ
  · obtain ⟨φ, hφ, h⟩ := hlt
    exact ⟨φ, hφ, Filter.Eventually.of_forall fun T => by rw [valueP_mk, valueP_mk]; exact h⟩

/-- A law is superior in a small world if every chooser weakly prefers it on `V3` and some chooser strictly. -/
theorem superior_mk {l l' : L} (hle : ∀ φ, Chooser φ → V3 φ (w l') ≤ V3 φ (w l))
    (hlt : ∃ φ, Chooser φ ∧ V3 φ (w l') < V3 φ (w l)) : (mk L feas w fr).Superior l l' :=
  superiorP_mk hle hlt

/-- Every chooser weakly prefers a law in a small world if it does on `V3`. -/
theorem prefers_mk {l l' : L} (h : ∀ φ, Chooser φ → V3 φ (w l') ≤ V3 φ (w l)) :
    (mk L feas w fr).Prefers l l' :=
  fun φ hφ => Filter.Eventually.of_forall fun T => by rw [value_mk, value_mk]; exact h φ hφ

/-- If some chooser strictly prefers `l'`, then `l` is not superior to it. -/
theorem not_superiorP_mk {v v' : S4 → B3 → ℝ} (h : ∃ φ, Chooser φ ∧ V3 φ v < V3 φ v') :
    ¬ SuperiorP (mk L feas w fr) v v' := by
  rintro ⟨hp, -⟩
  obtain ⟨φ, hφ, hlt⟩ := h
  obtain ⟨T, hT⟩ := (hp φ hφ).exists
  rw [valueP_mk, valueP_mk] at hT
  linarith

/-- If some chooser strictly prefers `l'`, the law `l` is not superior to it. -/
theorem not_superior_mk {l l' : L} (h : ∃ φ, Chooser φ ∧ V3 φ (w l) < V3 φ (w l')) :
    ¬ (mk L feas w fr).Superior l l' :=
  not_superiorP_mk h

/-- If no chooser strictly prefers `l` to `l'` on `V3`, then `l` is not superior to `l'`. -/
theorem not_superior_mk_of_le {l l' : L} (h : ∀ φ, Chooser φ → V3 φ (w l) ≤ V3 φ (w l')) :
    ¬ (mk L feas w fr).Superior l l' := by
  rintro ⟨-, φ, hφ, hev⟩
  obtain ⟨T, hT⟩ := hev.exists
  rw [value_mk, value_mk] at hT
  linarith [h φ hφ]

/- **Concavity: increments shrink** (`Contract.chooser_incr`, in the core): for every
chooser, the gain from `c` to `d` is at most the gain from `a` to `b` when the steps are equal and `a ≤ c`. -/

/-- Everyone has capacity in every state. -/
def capAll : S4 → B3 → Prop := fun _ _ => True

/-- The individuals have capacity; the dolphin does not. -/
def capPersons : S4 → B3 → Prop := fun _ b => b ≠ 2

/-! ### Two-law worlds: the liberty of one being, curtailed (`false`) or free (`true`) -/

/-- `who`'s liberty is free under `true` and curtailed under `false`; every other liberty is free. -/
def freeR (who : B3) (l : Bool) (b : B3) (_ : Unit) : Prop := l = true ∨ b ≠ who

/-- In the two-law worlds the lift is the law `true`. -/
def liftB (_ : Bool) (_ : B3) (_ : Unit) : Bool := true

/-- In a two-law world only `who`'s liberty, and only under `false`, is curtailed. -/
theorem freeR_not {who b : B3} {l : Bool} {x : Unit} (h : ¬ freeR who l b x) : l = false ∧ b = who := by
  simp only [freeR, not_or, not_not] at h
  exact ⟨by simpa using h.1, h.2⟩

/-- Under `false`, `who`'s liberty is curtailed. -/
theorem freeR_false (who : B3) : ¬ freeR who false who () := by simp [freeR]

/-- In a two-law world `true` is the lift of every curtailment. -/
theorem isLift_R (who : B3) (w : Bool → S4 → B3 → ℝ) : IsLift (mk Bool Set.univ w (freeR who)) liftB :=
  ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩

/-- Sovereignty holds in a two-law world if `who` is no worse off under `true` wherever it has capacity. -/
theorem sovereign_R {who : B3} {w : Bool → S4 → B3 → ℝ} {compt : S4 → B3 → Prop}
    (h : ∀ s, compt s who → w false s who ≤ w true s who) :
    Sovereign (mk Bool Set.univ w (freeR who)) compt liftB :=
  ⟨fun l b x s _ hx _ hc => by
    obtain ⟨rfl, rfl⟩ := freeR_not (x := x) hx
    exact h s hc⟩

/-- In a two-law world a law is justified if the other law is not superior to it. -/
theorem justified_bool {who : B3} {w : Bool → S4 → B3 → ℝ} (l : Bool)
    (h : ¬ (mk Bool Set.univ w (freeR who)).Superior (!l) l) : (mk Bool Set.univ w (freeR who)).Justified l := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l <;> cases l'
  exacts [superior_irrefl _, h, h, superior_irrefl _]

/-! ### (a) The core's P7 under G: a bad actor's negligible misuse -/

/-- **The misuse world.** Individual 0 holds a liberty worth 1 to it in every state. In the states where 0 is the
bad actor (chance one half, G) it misuses the liberty to cost individual 1 an amount `ε`, however small. -/
noncomputable def misuseW (ε : ℝ) (l : Bool) (s : S4) (b : B3) : ℝ :=
  if b = 0 then (if l then 1 else 0) else if b = 1 then (if l ∧ s.1 = 0 then 1 - ε else 1) else 0

noncomputable abbrev misuseM (ε : ℝ) : Contract world3 := mk Bool Set.univ (misuseW ε) (freeR 0)

/-- **(a) The core's P7 permits the curtailment, for every `ε > 0`.** -/
theorem misuse_maxFreedom {ε : ℝ} (hε : 0 < ε) : (misuseM ε).MaxFreedom false := by
  intro b x hx l' _ hf _
  obtain ⟨-, rfl⟩ := freeR_not (x := x) hx
  have hf' : freeR 0 l' 0 x := hf
  have : l' = true := by simpa [freeR] using hf'
  subst this
  refine ⟨((0 : Fin 2), (0 : Fin 2)), 1, by decide, ?_⟩
  show misuseW ε true ((0 : Fin 2), (0 : Fin 2)) 1 < misuseW ε false ((0 : Fin 2), (0 : Fin 2)) 1
  simp [misuseW, hε]

/-- **(a) The misuse world meets premise G at its broadest: every liberty can be misused.** -/
theorem misuse_risk {ε : ℝ} (hε : 0 < ε) : MisuseRisk (misuseM ε) := by
  intro l b x hx l' _ hf _
  obtain ⟨rfl, rfl⟩ := freeR_not (x := x) hx
  have hf' : freeR 0 l' 0 x := hf
  have : l' = true := by simpa [freeR] using hf'
  subst this
  refine ⟨((0 : Fin 2), (0 : Fin 2)), Or.inl ⟨rfl, rfl⟩, 1, by decide, ?_⟩
  show misuseW ε true ((0 : Fin 2), (0 : Fin 2)) 1 < misuseW ε false ((0 : Fin 2), (0 : Fin 2)) 1
  simp [misuseW, hε]

/-- **(a) Every chooser rejects that curtailment** (only monotonicity is used: the freedom's value to its holder
exceeds the misuse cost in every comparison). -/
theorem misuse_superior {ε : ℝ} (h1 : ε ≤ 1) : (misuseM ε).Superior true false := by
  refine superior_mk (fun φ hφ => ?_) ⟨id, chooser_id, ?_⟩
  · have a := hφ.1 (show (0 : ℝ) ≤ 1 by norm_num)
    have b := hφ.1 (show (0 : ℝ) ≤ 1 - ε by linarith)
    simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, misuseW]
    linarith
  · simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, misuseW]
    linarith

/-- The free law is justified in the misuse world; the curtailing law is not. -/
theorem misuse_justified {ε : ℝ} (h1 : ε ≤ 1) :
    (misuseM ε).Justified true ∧ ¬ (misuseM ε).Justified false := by
  refine ⟨justified_bool true (not_superior_mk ⟨id, chooser_id, ?_⟩), fun h =>
    h.2 true (Set.mem_univ _) (misuse_superior h1)⟩
  simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, misuseW]
  linarith

/-- **(a)+(b) The restated P7 forbids the curtailment the core's P7 permits** (whatever the competence predicate). -/
theorem misuse_not_exAnteFreedom {ε : ℝ} (h1 : ε ≤ 1) (compt : S4 → B3 → Prop) :
    ¬ ExAnteFreedom (misuseM ε) compt liftB false :=
  fun h => ExAnteFreedom.not_superior_lift h (b := 0) (x := ()) (freeR_false 0) (Set.mem_univ _)
    (misuse_superior h1)

/-- **(a) The stakes.** The freedom is worth 8 to its holder (chance-weighted expected welfare); the protection the
curtailment gives individual 1 is `4 ε`, and the dolphin is unaffected. As `ε → 0` the protection vanishes while the
core's P7 still permits the curtailment (`misuse_maxFreedom`). -/
theorem misuse_stakes (ε : ℝ) :
    (misuseM ε).chance 0 * ((misuseM ε).expWelfare true 0 - (misuseM ε).expWelfare false 0) = 8 ∧
    (misuseM ε).chance 1 * ((misuseM ε).expWelfare false 1 - (misuseM ε).expWelfare true 1) = 4 * ε ∧
    (misuseM ε).expWelfare false 2 = (misuseM ε).expWelfare true 2 := by
  simp only [expWelfare_mk]
  refine ⟨?_, ?_, ?_⟩
  · show chance3 0 * _ = _
    simp [misuseW, chance3]
    norm_num
  · show chance3 1 * _ = _
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, misuseW, chance3]
    ring
  · simp [misuseW]

/-- **(a) The headline.** For every `ε` in `(0, 1]` there is a world in which every axiom holds and every liberty can
be misused (premise G at its broadest), where the core's P7 permits a curtailment that every chooser behind the veil
rejects and the restated P7 forbids. The curtailment protects another being by `4 ε` against a freedom worth 8
(`misuse_stakes`). -/
theorem maxFreedom_too_weak {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    MisuseRisk (misuseM ε) ∧ (misuseM ε).MaxFreedom false ∧ (misuseM ε).Superior true false ∧
    ¬ (misuseM ε).Justified false ∧ ¬ ExAnteFreedom (misuseM ε) capAll liftB false ∧
    ExAnteFreedom (misuseM ε) capAll liftB true :=
  ⟨misuse_risk h0, misuse_maxFreedom h0, misuse_superior h1, (misuse_justified h1).2,
    misuse_not_exAnteFreedom h1 _,
    (freedom_of_free (C := misuseM ε) (compt := capAll) (lift := liftB) fun _ _ => Or.inl rfl).2.1⟩

/-- Sovereignty and the lift hold in the misuse world, for any competence predicate (consistency of the premises). -/
theorem misuse_premises (ε : ℝ) (compt : S4 → B3 → Prop) :
    Sovereign (misuseM ε) compt liftB ∧ IsLift (misuseM ε) liftB :=
  ⟨sovereign_R fun s _ => by simp [misuseW], isLift_R 0 _⟩

/-! ### Ties: the strict restated P7 is not derived; the freest justified law meets it -/

/-- **The tie world.** Individual 0's liberty gives it exactly what it costs individual 1, in every state. -/
noncomputable def tieW (l : Bool) (_ : S4) (b : B3) : ℝ :=
  if b = 0 then (if l then 1 else 0) else if b = 1 then (if l then 0 else 1) else 0

noncomputable abbrev tieM : Contract world3 := mk Bool Set.univ tieW (freeR 0)

/-- In the tie world every chooser values both laws the same. -/
theorem tie_V3 (φ : ℝ → ℝ) (l : Bool) : V3 φ (tieW l) = 4 * (2 * φ 1 + 2 * φ 0 + φ 0) := by
  cases l <;> simp [V3, tieW] <;> ring

/-- In the tie world both laws are justified. -/
theorem tie_justified (l : Bool) : tieM.Justified l :=
  justified_bool l (not_superior_mk_of_le fun φ _ => by rw [tie_V3, tie_V3])

/-- Sovereignty holds in the tie world. -/
theorem tie_sovereign (compt : S4 → B3 → Prop) : Sovereign tieM compt liftB :=
  sovereign_R fun s _ => by simp [tieW]

/-- **The strict form is not derivable from V and sovereignty.** The curtailing law is justified, sovereignty
holds, and still every chooser weakly prefers the freedom (they tie). -/
theorem tie_not_strict : tieM.Justified false ∧ Sovereign tieM capAll liftB ∧
    ¬ ExAnteFreedomStrict tieM capAll liftB false := by
  refine ⟨tie_justified false, tie_sovereign _, fun h => h 0 () (freeR_false 0) (Set.mem_univ _) ?_⟩
  rw [judged_eq_of_le fun s _ => by show tieW false s 0 ≤ tieW true s 0; simp [tieW]]
  exact prefers_mk (l := true) (l' := false) fun φ _ => by rw [tie_V3, tie_V3]

/-- **The freest justified law settles it.** The free law is the freest justified law (`FreestJustified`), and it
meets the strict restated P7 (`ExAnteFreedomStrict`); the non-strict restated P7 holds of both laws (derived). -/
theorem tie_freest : FreestJustified tieM true ∧ ExAnteFreedomStrict tieM capAll liftB true ∧
    ExAnteFreedom tieM capAll liftB false :=
  ⟨⟨tie_justified true, fun _ _ _ _ _ _ => Or.inl rfl⟩,
    (freedom_of_free (C := tieM) fun _ _ => Or.inl rfl).1,
    exAnteFreedom_of_justified (tie_sovereign _) (tie_justified false)⟩

/-! ### (e), (1) and risk: a liberty that serves its holder in some states and harms it in others -/

/-- **The risky-liberty worlds.** Being `who` gets `gG` from its liberty in the states `(_, 0)` and `gH` in the
states `(_, 1)`, and `cur` under the curtailment; everybody else gets 4 whatever the law. -/
noncomputable def riskyW (who : B3) (gG gH cur : ℝ) (l : Bool) (s : S4) (b : B3) : ℝ :=
  if b = who then (if l then (if s.2 = 0 then gG else gH) else cur) else 4

noncomputable abbrev riskyM (who : B3) (gG gH cur : ℝ) : Contract world3 :=
  mk Bool Set.univ (riskyW who gG gH cur) (freeR who)

/-- With gains 4 and 0 against 3 under the curtailment, every chooser prefers the curtailment. -/
theorem risky_superior (who : B3) : (riskyM who 4 0 3).Superior false true := by
  refine superior_mk (fun φ hφ => ?_) ⟨id, chooser_id, ?_⟩
  · have k := chooser_incr hφ (a := 0) (b := 2) (c := 2) (d := 4) (by norm_num) (by norm_num) (by norm_num)
    have m := hφ.1 (show (2 : ℝ) ≤ 3 by norm_num)
    fin_cases who <;> simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, riskyW] <;> linarith
  · fin_cases who <;> simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, riskyW] <;> norm_num

/-- In the self-harm worlds the curtailment is the only justified law. -/
theorem risky_justified (who : B3) :
    (riskyM who 4 0 3).Justified false ∧ ¬ (riskyM who 4 0 3).Justified true :=
  ⟨justified_bool false fun h => superior_irrefl _ (superior_trans h (risky_superior who)),
    fun h => h.2 false (Set.mem_univ _) (risky_superior who)⟩

/-- In a risky-liberty world, nobody but the holder is affected by the liberty. -/
theorem risky_others {who : B3} {gG gH cur : ℝ} (s : S4) (c : B3) (hc : c ≠ who) :
    (riskyM who gG gH cur).welfare false s c ≤ (riskyM who gG gH cur).welfare (liftB false who ()) s c := by
  show riskyW who gG gH cur false s c ≤ riskyW who gG gH cur true s c
  simp [riskyW, hc]

/-- **(e) Independence: the restated P7 is not derivable from V without sovereignty.** A self-harming liberty of an
individual (it gains 1 in half the states and loses 3 in the other half): every chooser behind the veil curtails
it (the curtailment is the only justified law), but if the individual is counted as having capacity, the restated
P7 forbids that curtailment; and sovereignty fails. -/
theorem selfHarm_independent :
    (riskyM 0 4 0 3).Justified false ∧ ¬ (riskyM 0 4 0 3).Justified true ∧
    ¬ ExAnteFreedom (riskyM 0 4 0 3) capAll liftB false ∧ ¬ Sovereign (riskyM 0 4 0 3) capAll liftB := by
  refine ⟨(risky_justified 0).1, (risky_justified 0).2, ?_, ?_⟩
  · refine not_exAnteFreedom_of_selfRegarding (b := 0) (x := ()) (fun _ => trivial) (freeR_false 0)
      (Set.mem_univ _) (fun s c hc => risky_others s c hc) ⟨((0 : Fin 2), (0 : Fin 2)), ?_⟩
    show riskyW 0 4 0 3 false ((0 : Fin 2), (0 : Fin 2)) 0 < riskyW 0 4 0 3 true ((0 : Fin 2), (0 : Fin 2)) 0
    norm_num [riskyW]
  · intro h
    have : riskyW 0 4 0 3 false ((0 : Fin 2), (1 : Fin 2)) 0 ≤ riskyW 0 4 0 3 true ((0 : Fin 2), (1 : Fin 2)) 0 :=
      h.never_worse false 0 () ((0 : Fin 2), (1 : Fin 2)) (Set.mem_univ _) (freeR_false 0) (Set.mem_univ _) trivial
    norm_num [riskyW] at this

/-- **(1) Guardianship.** The same liberty held by the dolphin, which cannot judge its own good: the veil curtails
it, and the restated P7 holds of the curtailment (derived), while the core's P7 forbids it (no other being is
protected), and so would the restated P7 if the dolphin were counted as having capacity. -/
theorem guardianship_dolphin :
    (riskyM 2 4 0 3).Justified false ∧ ExAnteFreedom (riskyM 2 4 0 3) capPersons liftB false ∧
    ¬ (riskyM 2 4 0 3).MaxFreedom false ∧ ¬ ExAnteFreedom (riskyM 2 4 0 3) capAll liftB false := by
  refine ⟨(risky_justified 2).1, exAnteFreedom_of_justified (sovereign_R fun s hs => absurd rfl hs)
    (risky_justified 2).1, ?_, ?_⟩
  · intro h
    obtain ⟨s, b', hb', hlt⟩ := h 2 () (freeR_false 2) true (Set.mem_univ _) (Or.inl rfl)
      (fun _ _ _ => Or.inl rfl)
    exact absurd hlt (not_lt.2 (risky_others s b' hb'))
  · refine not_exAnteFreedom_of_selfRegarding (b := 2) (x := ()) (fun _ => trivial) (freeR_false 2)
      (Set.mem_univ _) (fun s c hc => risky_others s c hc) ⟨((0 : Fin 2), (0 : Fin 2)), ?_⟩
    show riskyW 2 4 0 3 false ((0 : Fin 2), (0 : Fin 2)) 2 < riskyW 2 4 0 3 true ((0 : Fin 2), (0 : Fin 2)) 2
    norm_num [riskyW]

/-- **Risk: ex ante sovereignty is not enough for every chooser.** An individual's liberty gives it 4 or 1 (expected
2.5) against 2 under the curtailment. The utilitarian strictly prefers the liberty; the chooser `min (·) 2` strictly
prefers the curtailment. -/
theorem risk_choosers :
    V3 id (riskyW 0 4 1 2 false) < V3 id (riskyW 0 4 1 2 true) ∧
    V3 (fun x => min x 2) (riskyW 0 4 1 2 true) < V3 (fun x => min x 2) (riskyW 0 4 1 2 false) := by
  constructor <;> norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, riskyW]

/-- **Risk, continued.** Both laws are justified; the individual is never worse off ex ante for the liberty, but is
worse off in some state; the restated P7 forbids the curtailment. The rule "no hard paternalism" then chooses the
liberty within the veil's verdict (`JustifiedWithin`), so here the rule and the veil do not conflict. -/
theorem risk_rule :
    (riskyM 0 4 1 2).Justified false ∧ (riskyM 0 4 1 2).Justified true ∧
    SovereignExAnte (riskyM 0 4 1 2) capAll liftB ∧ ¬ Sovereign (riskyM 0 4 1 2) capAll liftB ∧
    ¬ ExAnteFreedom (riskyM 0 4 1 2) capAll liftB false ∧
    (riskyM 0 4 1 2).JustifiedWithin {l | ExAnteFreedom (riskyM 0 4 1 2) capAll liftB l} true ∧
    ¬ (riskyM 0 4 1 2).JustifiedWithin {l | ExAnteFreedom (riskyM 0 4 1 2) capAll liftB l} false := by
  have hf : (riskyM 0 4 1 2).Justified false :=
    justified_bool false (not_superior_mk ⟨fun x => min x 2, chooser_min 2, risk_choosers.2⟩)
  have ht : (riskyM 0 4 1 2).Justified true :=
    justified_bool true (not_superior_mk ⟨id, chooser_id, risk_choosers.1⟩)
  have hnot : ¬ ExAnteFreedom (riskyM 0 4 1 2) capAll liftB false := by
    refine not_exAnteFreedom_of_selfRegarding (b := 0) (x := ()) (fun _ => trivial) (freeR_false 0)
      (Set.mem_univ _) (fun s c hc => risky_others s c hc) ⟨((0 : Fin 2), (0 : Fin 2)), ?_⟩
    show riskyW 0 4 1 2 false ((0 : Fin 2), (0 : Fin 2)) 0 < riskyW 0 4 1 2 true ((0 : Fin 2), (0 : Fin 2)) 0
    norm_num [riskyW]
  refine ⟨hf, ht, ?_, ?_, hnot, ⟨Set.mem_univ _, (freedom_of_free fun _ _ => Or.inl rfl).2.1,
    fun l' _ _ => ht.2 l' (Set.mem_univ _)⟩, fun h => hnot h.2.1⟩
  · intro l b x _ hx _ _
    obtain ⟨rfl, rfl⟩ := freeR_not (x := x) hx
    rw [expWelfare_mk, expWelfare_mk]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, riskyW, liftB]
  · intro h
    have : riskyW 0 4 1 2 false ((0 : Fin 2), (1 : Fin 2)) 0 ≤ riskyW 0 4 1 2 true ((0 : Fin 2), (1 : Fin 2)) 0 :=
      h.never_worse false 0 () ((0 : Fin 2), (1 : Fin 2)) (Set.mem_univ _) (freeR_false 0) (Set.mem_univ _) trivial
    norm_num [riskyW] at this

/-! ### (2) and (5): soft measures, and support rather than bans during a passing loss of capacity -/

/-- Three policies toward a liberty of individual 0: leave it alone, a soft measure that keeps it (information, a
cooling-off period, an opt-out default, a capacity check before an irreversible step), or a ban. -/
inductive Policy
  | nothing
  | soft
  | ban
  deriving DecidableEq

/-- **The soft-measure worlds.** In the states `(_, 0)` individual 0 uses the liberty with judgment and gains `g`;
in the states `(_, 1)` it acts on an impulse (an addiction, a passing loss of capacity) and loses `h`. The soft
measure costs it `k` when it acts with judgment and stops the impulsive harm; the ban keeps it at 5. -/
noncomputable def softW (g k h : ℝ) : Policy → S4 → B3 → ℝ
  | .nothing, s, b => if b = 0 then (if s.2 = 0 then 5 + g else 5 - h) else 4
  | .soft, s, b => if b = 0 then (if s.2 = 0 then 5 + g - k else 5) else 4
  | .ban, _, b => if b = 0 then 5 else 4

/-- Only the ban curtails the liberty. -/
def softFree : Policy → B3 → Unit → Prop
  | .ban, b, _ => b ≠ 0
  | _, _, _ => True

/-- The lift of the ban is leaving the liberty alone. -/
def softLift : Policy → B3 → Unit → Policy
  | .ban, _, _ => .nothing
  | p, _, _ => p

noncomputable abbrev softM (g k h : ℝ) : Contract world3 := mk Policy Set.univ (softW g k h) softFree

/-- Individual 0 lacks capacity in the impulsive states, while they last. -/
def capG : S4 → B3 → Prop := fun s b => b ≠ 0 ∨ s.2 = 0

/-- Leaving the liberty alone is the lift of the ban. -/
theorem softLift_isLift (g k h : ℝ) : IsLift (softM g k h) softLift :=
  ⟨fun l b x => by cases l <;> trivial, fun l b x c y _ => by cases l <;> trivial⟩

/-- The chooser `min (·) 5` strictly prefers the soft measure to leaving the liberty alone. -/
theorem soft_min {g k h : ℝ} (hk0 : 0 ≤ k) (hkg : k ≤ g) (hh : 0 < h) :
    V3 (fun x => min x 5) (softW g k h .nothing) < V3 (fun x => min x 5) (softW g k h .soft) := by
  have e1 : min (5 + g) (5 : ℝ) = 5 := min_eq_right (by linarith)
  have e2 : min (5 - h) (5 : ℝ) = 5 - h := min_eq_left (by linarith)
  have e3 : min (5 + g - k) (5 : ℝ) = 5 := min_eq_right (by linarith)
  simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, softW, e1, e2, e3]
  linarith

/-- **When the veil prefers the soft measure to a ban (every chooser):** exactly when it costs the being less than
the liberty is worth to it when used with judgment (`k < g`). -/
theorem soft_superior_ban_iff {g k h : ℝ} : (softM g k h).Superior .soft .ban ↔ k < g := by
  constructor
  · intro hs
    by_contra hlt
    refine not_superior_mk_of_le (fun φ hφ => ?_) hs
    have m := hφ.1 (show 5 + g - k ≤ (5 : ℝ) by linarith)
    simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, softW]
    linarith
  · intro hk
    refine superior_mk (fun φ hφ => ?_) ⟨id, chooser_id, ?_⟩
    · have m := hφ.1 (show (5 : ℝ) ≤ 5 + g - k by linarith)
      simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, softW]
      linarith
    · simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, softW]
      linarith

/-- **When the veil prefers the soft measure to doing nothing (every chooser):** exactly when it costs no more than
the harm it prevents (`k ≤ h`; the two kinds of state are equally likely). -/
theorem soft_superior_nothing_iff {g k h : ℝ} (hk0 : 0 ≤ k) (hkg : k ≤ g) (hh : 0 < h) :
    (softM g k h).Superior .soft .nothing ↔ k ≤ h := by
  constructor
  · intro hs
    by_contra hlt
    refine not_superior_mk ⟨id, chooser_id, ?_⟩ hs
    simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, softW]
    linarith
  · intro hkh
    refine superior_mk (fun φ hφ => ?_) ⟨fun x => min x 5, chooser_min 5, soft_min hk0 hkg hh⟩
    have k1 := chooser_incr hφ (a := 5 - h) (b := 5 - h + k) (c := 5 + g - k) (d := 5 + g)
      (by linarith) (by linarith) (by ring)
    have m := hφ.1 (show 5 - h + k ≤ (5 : ℝ) by linarith)
    simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, softW]
    linarith

/-- **(2) The veil prefers support to both extremes.** If the soft measure costs less than the liberty is worth and
no more than the harm it prevents, it is the only justified policy; and P7 (in both forms) never forbids it, since it
curtails nothing. -/
theorem soft_only {g k h : ℝ} (hk0 : 0 ≤ k) (hk : k < g) (hkh : k ≤ h) (hh : 0 < h)
    (compt : S4 → B3 → Prop) :
    (softM g k h).Justified .soft ∧ ¬ (softM g k h).Justified .nothing ∧ ¬ (softM g k h).Justified .ban ∧
    ExAnteFreedomStrict (softM g k h) compt softLift .soft := by
  have hsn := (soft_superior_nothing_iff hk0 hk.le hh).2 hkh
  have hsb := (soft_superior_ban_iff (g := g) (k := k) (h := h)).2 hk
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, fun hj => hj.2 _ (Set.mem_univ _) hsn,
    fun hj => hj.2 _ (Set.mem_univ _) hsb, (freedom_of_free fun b x => ?_).1⟩
  · cases l'
    · exact not_superior_mk ⟨fun x => min x 5, chooser_min 5, soft_min hk0 hk.le hh⟩
    · exact superior_irrefl _
    · exact fun hs => superior_irrefl _ (superior_trans hs hsb)
  · show softFree .soft b x
    trivial

/-- **(5) A passing loss of capacity: guardianship while it lasts, support rather than bans.** If the impulsive
harm outweighs the liberty's worth (`g < h`) and individual 0 lacks capacity in the impulsive states, the restated
P7 does not forbid the ban (the veil decides directly while capacity is lost); yet with full capacity it would
(no hard paternalism); and the veil itself rejects the ban whenever a soft measure costs less than the liberty is
worth (`soft_superior_ban_iff`). -/
theorem passing_incapacity {g k h : ℝ} (hg : 0 < g) (hgh : g < h) :
    ExAnteFreedom (softM g k h) capG softLift .ban ∧ ¬ ExAnteFreedom (softM g k h) capAll softLift .ban := by
  have hx : ¬ (softM g k h).free .ban 0 () := fun h' => h' rfl
  constructor
  · intro b x hb hf
    have hb0 : b = 0 := by
      by_contra hne
      exact hb hne
    subst hb0
    rw [judged_eq_of_le fun s hs => ?_]
    · refine not_superior_mk ⟨id, chooser_id, ?_⟩
      simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, softW, softLift]
      linarith
    · show softW g k h .ban s 0 ≤ softW g k h (softLift .ban 0 x) s 0
      have hs2 : s.2 = 0 := by simpa [capG] using hs
      simp [softW, softLift, hs2]
      linarith
  · refine not_exAnteFreedom_of_selfRegarding (b := 0) (x := ()) (fun _ => trivial) hx (Set.mem_univ _)
      (fun s c hc => ?_) ⟨((0 : Fin 2), (0 : Fin 2)), ?_⟩
    · show softW g k h .ban s c ≤ softW g k h .nothing s c
      simp [softW, hc]
    · show softW g k h .ban ((0 : Fin 2), (0 : Fin 2)) 0 < softW g k h .nothing ((0 : Fin 2), (0 : Fin 2)) 0
      simp [softW]
      linarith

/-- **(5) and (1): capacity lost where the liberty harms.** If individual 0 lacks capacity exactly in the states in
which its self-harming liberty harms it (an addiction, a passing loss of capacity), sovereignty holds where it has
capacity, and the restated P7 holds of the veil's curtailment (derived, every chooser): while capacity is lost, the
veil decides directly. -/
theorem selfHarm_passing :
    Sovereign (riskyM 0 4 0 3) capG liftB ∧ ExAnteFreedom (riskyM 0 4 0 3) capG liftB false := by
  have hS : Sovereign (riskyM 0 4 0 3) capG liftB := sovereign_R fun s hs => by
    have hs2 : s.2 = 0 := by simpa [capG] using hs
    norm_num [riskyW, hs2]
  exact ⟨hS, exAnteFreedom_of_justified hS (risky_justified 0).1⟩

/-! ### (3) Contracts surrendering liberty -/

/-- **The servitude world.** Individual 0 (the servant) may sign away its liberty to leave individual 1 (the
master). Under `false` the law enforces the contract: the servant gains (8) while the master is good, and is abused
(0) when the master is the bad actor, unable to leave; the master gains 5. Under `true` (`void`) such contracts are
not enforced: everyone gets 4. -/
noncomputable def servW (l : Bool) (s : S4) (b : B3) : ℝ :=
  if b = 0 then (if l then 4 else if s.1 = 1 then 0 else 8) else if b = 1 then (if l then 4 else 5) else 4

noncomputable abbrev servM : Contract world3 := mk Bool Set.univ servW (freeR 0)

/-- The enforcing law curtails the servant's liberty because it enforces the servant's own agreement. -/
def servSurrender (l : Bool) (b : B3) (_ : Unit) : Prop := l = false ∧ b = 0

/-- The enforced surrender cannot be undone: under enforcement the servant cannot leave the master at any price
(compelled performance, no exit with damages), so it is an irreversible surrender in the sense of the rule
(`Contract.NoSurrenderEnforced`). -/
def servIrreversible (l : Bool) (b : B3) (_ : Unit) : Prop := l = false ∧ b = 0

/-- A lower bound for how the restated P7 judges non-enforcement against enforcement. -/
noncomputable def servV (s : S4) (c : B3) : ℝ := if c = 0 then (if s.1 = 1 then 4 else 8) else 4

/-- **(3) The veil alone does not decide; the restated P7 voids enforcement.** Both laws are justified (the
utilitarian prefers enforcement, `min (·) 4` prefers non-enforcement). Enforcement breaks the restated P7 for every
chooser: the servant's own gain from binding itself is not counted against its freedom, and the master's gain does
not outweigh the servant's protection from a bad master. Non-enforcement curtails nothing, so P7 (both forms, and
the core's) holds of it: it is not coercion. It is the freest justified law, and the rule (no enforced irreversible
surrender, `Contract.NoSurrenderEnforced`: the servant cannot leave at any price, `servIrreversible`) selects it within
the veil's verdict. Sovereignty fails here: the liberty to leave costs the servant the gains of binding itself. -/
theorem servitude :
    servM.Justified true ∧ servM.Justified false ∧ ¬ ExAnteFreedom servM capAll liftB false ∧
    (ExAnteFreedomStrict servM capAll liftB true ∧ servM.MaxFreedom true) ∧ FreestJustified servM true ∧
    servM.JustifiedWithin {l | NoSurrenderEnforced servM servSurrender servIrreversible l} true ∧
    false ∉ {l | NoSurrenderEnforced servM servSurrender servIrreversible l} ∧ ¬ Sovereign servM capAll liftB := by
  have hT : servM.Justified true := justified_bool true (not_superior_mk ⟨fun x => min x 4, chooser_min 4, by
    norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, servW]⟩)
  have hF : servM.Justified false := justified_bool false (not_superior_mk ⟨id, chooser_id, by
    norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, servW]⟩)
  have hfree : ∀ b x, servM.free true b x := fun _ _ => Or.inl rfl
  refine ⟨hT, hF, ?_, ⟨(freedom_of_free hfree).1, (freedom_of_free (compt := capAll) (lift := liftB) hfree).2.2⟩,
    ⟨hT, fun _ _ _ _ _ _ => Or.inl rfl⟩, ⟨Set.mem_univ _, fun b x hx => absurd (hfree b x) hx,
    fun l' _ _ => hT.2 l' (Set.mem_univ _)⟩, fun h => h 0 () (freeR_false 0) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩, ?_⟩
  · intro h
    have hs : SuperiorP servM servV (servW false) := by
      refine superiorP_mk (fun φ hφ => ?_) ⟨id, chooser_id, ?_⟩
      · have k0 := chooser_incr hφ (a := 0) (b := 1) (c := 4) (d := 5) (by norm_num) (by norm_num) (by norm_num)
        have k1 := chooser_incr hφ (a := 1) (b := 2) (c := 4) (d := 5) (by norm_num) (by norm_num) (by norm_num)
        have k2 := chooser_incr hφ (a := 2) (b := 3) (c := 4) (d := 5) (by norm_num) (by norm_num) (by norm_num)
        have k3 := chooser_incr hφ (a := 3) (b := 4) (c := 4) (d := 5) (by norm_num) (by norm_num) (by norm_num)
        have m := hφ.1 (show (4 : ℝ) ≤ 5 by norm_num)
        simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, servW, servV]
        linarith
      · norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, servW, servV]
    refine h 0 () (freeR_false 0) (Set.mem_univ _) (SuperiorP.mono hs fun s c => ?_)
    by_cases hc : c = 0
    · subst hc
      by_cases hs1 : s.1 = 1
      · have e : servV s 0 = servW true s 0 := by simp [servV, servW, hs1]
        rw [e]
        exact le_judged (C := servM) (compt := capAll) (l := false) (l' := liftB false 0 ()) (b := 0) s 0
      · have e : servV s 0 = servW false s 0 := by simp [servV, servW, hs1]
        rw [e]
        exact self_le_judged (C := servM) (compt := capAll) (l := false) (l' := liftB false 0 ()) (b := 0)
          (s := s) trivial
    · have e : servV s c = servW true s c := by fin_cases c <;> simp_all [servV, servW]
      rw [e]
      exact le_judged (C := servM) (compt := capAll) (l := false) (l' := liftB false 0 ()) (b := 0) s c
  · intro h
    have : servW false ((0 : Fin 2), (0 : Fin 2)) 0 ≤ servW true ((0 : Fin 2), (0 : Fin 2)) 0 :=
      h.never_worse false 0 () ((0 : Fin 2), (0 : Fin 2)) (Set.mem_univ _) (freeR_false 0) (Set.mem_univ _) trivial
    norm_num [servW] at this

/-! ### (4) Manipulation by others -/

/-- Three laws on a service that individual 1 runs for individual 0: allow manipulative design, restrict it (a
curtailment of individual 1's liberty), or bar individual 0 from the service "for its own protection" (a curtailment
of individual 0's liberty). -/
inductive Manip
  | allow
  | restrict
  | bar
  deriving DecidableEq

/-- When individual 1 is the bad actor it manipulates individual 0 (0 falls from 6 to 1); restricting manipulation
costs individual 1 a little (6 to 5); barring individual 0 costs both. -/
noncomputable def manipW : Manip → S4 → B3 → ℝ
  | .allow, s, b => if b = 0 then (if s.1 = 1 then 1 else 6) else if b = 1 then 6 else 4
  | .restrict, _, b => if b = 0 then 6 else if b = 1 then 5 else 4
  | .bar, _, b => if b = 0 then 3 else 4

def manipFree : Manip → B3 → Unit → Prop
  | .restrict, b, _ => b ≠ 1
  | .bar, b, _ => b ≠ 0
  | .allow, _, _ => True

def manipLift : Manip → B3 → Unit → Manip
  | .restrict, b, _ => if b = 1 then .allow else .restrict
  | .bar, b, _ => if b = 0 then .allow else .bar
  | .allow, _, _ => .allow

noncomputable abbrev manipM : Contract world3 := mk Manip Set.univ manipW manipFree

/-- `manipLift` frees one liberty and keeps all others. -/
theorem manipLift_isLift : IsLift manipM manipLift := by
  refine ⟨fun l b x => ?_, fun l b x c y hc => ?_⟩
  · cases l
    · trivial
    · show manipFree (if b = 1 then Manip.allow else Manip.restrict) b x
      split_ifs with hb
      · trivial
      · exact hb
    · show manipFree (if b = 0 then Manip.allow else Manip.bar) b x
      split_ifs with hb
      · trivial
      · exact hb
  · cases l
    · trivial
    · show manipFree (if b = 1 then Manip.allow else Manip.restrict) c y
      split_ifs
      · trivial
      · exact hc
    · show manipFree (if b = 0 then Manip.allow else Manip.bar) c y
      split_ifs
      · trivial
      · exact hc

/-- Every chooser prefers restricting manipulation to allowing it. -/
theorem manip_restrict_allow : manipM.Superior .restrict .allow := by
  refine superior_mk (fun φ hφ => ?_) ⟨id, chooser_id, ?_⟩
  · have k := chooser_incr hφ (a := 1) (b := 2) (c := 5) (d := 6) (by norm_num) (by norm_num) (by norm_num)
    have m := hφ.1 (show (2 : ℝ) ≤ 5 by norm_num)
    simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, manipW]
    linarith
  · norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, manipW]

/-- Every chooser prefers restricting the manipulator to barring the target. -/
theorem manip_restrict_bar : manipM.Superior .restrict .bar := by
  refine superior_mk (fun φ hφ => ?_) ⟨id, chooser_id, ?_⟩
  · have m1 := hφ.1 (show (3 : ℝ) ≤ 6 by norm_num)
    have m2 := hφ.1 (show (4 : ℝ) ≤ 5 by norm_num)
    simp [V3, manipW]
    linarith
  · norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, manipW]

/-- Restricting manipulation is justified. -/
theorem manip_justified : manipM.Justified .restrict :=
  ⟨Set.mem_univ _, fun l' _ => by
    cases l'
    · exact fun hs => superior_irrefl _ (superior_trans hs manip_restrict_allow)
    · exact superior_irrefl _
    · exact fun hs => superior_irrefl _ (superior_trans hs manip_restrict_bar)⟩

/-- **(4) Restricting manipulation by others is protection, not paternalism.** The restriction of the manipulator
is the only justified law; it satisfies the restated P7 and the core's P7 (it protects another being). Barring the
target instead, "for its own protection", breaks the restated P7: it is hard paternalism toward a being with
capacity, when the protection can be had by restricting the manipulator. -/
theorem manipulation :
    manipM.Justified .restrict ∧ ¬ manipM.Justified .allow ∧ ¬ manipM.Justified .bar ∧
    ExAnteFreedom manipM capAll manipLift .restrict ∧ manipM.MaxFreedom .restrict ∧
    ¬ ExAnteFreedom manipM capAll manipLift .bar := by
  refine ⟨manip_justified, fun h => h.2 _ (Set.mem_univ _) manip_restrict_allow,
    fun h => h.2 _ (Set.mem_univ _) manip_restrict_bar, ?_, ?_, ?_⟩
  · intro b x hx hf
    have hb : b = 1 := by
      by_contra hne
      exact hx hne
    subst hb
    rw [judged_eq_of_le fun s _ => by
      show manipW .restrict s 1 ≤ manipW (manipLift .restrict 1 x) s 1
      norm_num [manipW, manipLift]]
    exact manip_justified.2 _ hf
  · intro b x hx l' _ hf hk
    have hb : b = 1 := by
      by_contra hne
      exact hx hne
    subst hb
    cases l'
    · refine ⟨((1 : Fin 2), (0 : Fin 2)), 0, by decide, ?_⟩
      show manipW .allow ((1 : Fin 2), (0 : Fin 2)) 0 < manipW .restrict ((1 : Fin 2), (0 : Fin 2)) 0
      norm_num [manipW]
    · exact absurd rfl hf
    · exact absurd (hk 0 () (show (0 : Fin 3) ≠ 1 by decide)) (fun h => h rfl)
  · refine not_exAnteFreedom_of_selfRegarding (b := 0) (x := ()) (fun _ => trivial) (fun h => h rfl)
      (Set.mem_univ _) (fun s c hc => ?_) ⟨((0 : Fin 2), (0 : Fin 2)), ?_⟩
    · show manipW .bar s c ≤ manipW (manipLift .bar 0 ()) s c
      fin_cases c
      · exact absurd rfl hc
      · norm_num [manipW, manipLift]
      · norm_num [manipW, manipLift]
    · show manipW .bar ((0 : Fin 2), (0 : Fin 2)) 0 < manipW (manipLift .bar 0 ()) ((0 : Fin 2), (0 : Fin 2)) 0
      norm_num [manipW, manipLift]

/-! ### Why the restated P7 uses the lift: bundled expropriation -/

/-- Three laws: `curb` curtails individual 0's liberty; `expro` frees it but expropriates individual 0 in favour of
individual 1; `bare` would free it and change nothing else, but is not feasible. -/
inductive Bund
  | curb
  | expro
  | bare
  deriving DecidableEq

noncomputable def bundW : Bund → S4 → B3 → ℝ
  | .curb, _, b => if b = 2 then 4 else 2
  | .expro, _, b => if b = 0 then 1 else if b = 1 then 3 else 4
  | .bare, _, b => if b = 0 then 3 else if b = 1 then 2 else 4

def bundFree : Bund → B3 → Unit → Prop
  | .curb, b, _ => b ≠ 0
  | _, _, _ => True

def bundLift : Bund → B3 → Unit → Bund
  | .curb, b, _ => if b = 0 then .bare else .curb
  | l, _, _ => l

noncomputable abbrev bundM : Contract world3 := mk Bund {l | l ≠ .bare} bundW bundFree

/-- **The literal reading ("every feasible law that frees x") is the wrong form.** The curtailing law is justified,
the lift and sovereignty hold, and the restated P7 holds (derived); but the reading over every freeing law fails:
with the holder's welfare floored, the bundled expropriation looks costless and so "superior". -/
theorem bundle :
    bundM.Justified .curb ∧ IsLift bundM bundLift ∧ Sovereign bundM capAll bundLift ∧
    ExAnteFreedom bundM capAll bundLift .curb ∧ ¬ ExAnteFreedomAny bundM capAll .curb := by
  have hJ : bundM.Justified .curb := by
    refine ⟨fun h => Bund.noConfusion h, fun l' hl' => ?_⟩
    cases l'
    · exact superior_irrefl _
    · exact not_superior_mk ⟨fun x => min x 2, chooser_min 2, by
        norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, bundW]⟩
    · exact absurd rfl hl'
  have hS : Sovereign bundM capAll bundLift := by
    refine ⟨fun l b x s _ hx hf _ => ?_⟩
    cases l
    · have hb : b = 0 := by
        by_contra hne
        exact hx hne
      subst hb
      exact absurd (by simp [bundLift]) hf
    · exact absurd trivial hx
    · exact absurd trivial hx
  refine ⟨hJ, ⟨fun l b x => ?_, fun l b x c y hc => ?_⟩, hS, exAnteFreedom_of_justified hS hJ, ?_⟩
  · cases l
    · show bundFree (if b = 0 then Bund.bare else Bund.curb) b x
      split_ifs with hb
      · trivial
      · exact hb
    · trivial
    · trivial
  · cases l
    · show bundFree (if b = 0 then Bund.bare else Bund.curb) c y
      split_ifs
      · trivial
      · exact hc
    · trivial
    · trivial
  · intro h
    refine h 0 () (fun h' => h' rfl) .expro (fun h' => Bund.noConfusion h') trivial (fun _ _ _ => trivial) ?_
    have hs : SuperiorP bundM (fun s c => if c = 0 then bundW .curb s c else bundW .expro s c) (bundW .curb) := by
      refine superiorP_of_le (fun s c => ?_) ⟨((0 : Fin 2), (0 : Fin 2)), 1, ?_⟩
      · fin_cases c <;> norm_num [bundW]
      · norm_num [bundW]
    refine SuperiorP.mono hs fun s c => ?_
    by_cases hc : c = 0
    · subst hc
      simp only [ite_true]
      exact self_le_judged (C := bundM) (compt := capAll) (l := .curb) (l' := .expro) (b := 0) (s := s) trivial
    · simp only [hc, ite_false]
      exact le_judged (C := bundM) (compt := capAll) (l := .curb) (l' := .expro) (b := 0) s c

end Small

end Lex.Freedom
