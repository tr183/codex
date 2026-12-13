/-
Lex.Family: the family. Unions, divorce, parentage and creation, child support, custody, adoption, guardianship of
children, of impaired adults and of AIs in training, capacity to act, and the household in tax. Imports
`Lex.Contracts`, `Lex.Freedom` and `Lex.Worlds`.

Premises: the veil (`Contract.Justified`, the one normative axiom); G1–G3 (every model has three adult actors, one bad
per state: `Small.badMinority_mk`); I (I1, I2); the rules above the veil (no hard paternalism; guardianship where a being cannot
judge its own good; competence by capacity, not kind; no enforced irreversible surrender; disapproval is not harm; P5
first in the cascade, unweighted by standing).

**What is derived** (every chooser unless marked).
- §0 Tools. `superior_of_progressive`, `transfer_superior` (Pigou–Dalton for a pair of equal chance: a transfer from
  the better-off that does not overshoot is superior; every chooser weakly, the cautious chooser strictly, the
  utilitarian indifferent to a pure transfer); `not_justified_of_pairTotal` (a larger pair total with transfers between
  the two rejects the smaller; every chooser) and `not_superior_of_pairTotal` (without transfers: UTILITARIAN ONLY);
  `noDisapproval`; `protectsExAnte_of_zero`, `not_protectsExAnte_of_spared`, `not_mem_cascadeSuffering`,
  `not_mem_cascade` (P5 and step 1).
- §1 Unions (002.30, 004.65). `Harmless.not_justified`, `Harmless.not_weighedFreedomStrict`: barring a union that harms
  no one outside it beyond disapproval is rejected by the veil and fails the cascade's freedom step, whatever the
  partners' kinds, sexes or number (an individual and an AI: `Small.access_world`; three partners:
  `Small.plural_world`). `equal_shares_superior`: the default for a plural union shares a claim equally among members of
  equal standing. `IncapableUnion.not_justified`: no union with a being that cannot consent (G supplies the bad
  partner). Where the partner has a gain the veil counts, the veil alone is split, and step 1 of the cascade removes the
  union (`Small.incapable_world`).
- §2 Divorce (004.66). `peters` (Coase: mutual consent and unilateral divorce end the same unions, the efficient ones,
  where bargaining is free); `mutual_holdout` (a bad spouse blocks efficient divorce under mutual consent);
  `unilateral_compensated` (exit with compensation decides efficiently without bargaining); `DivorceRules.not_justified`
  (with transfers, mutual consent is rejected; every chooser) and `DivorceRules.not_superior` (without: UTILITARIAN
  ONLY). `cohen` and `compensation_required` (exit without compensation expropriates a specific investment;
  compensation is required, every chooser with transfers). `lumpSum`, `maintenance_lumpSum` (maintenance as a share of
  later income is beaten by the same sum fixed in advance). `no_barred_exit` (Art 13(5): a bar on exit is not justified,
  breaks the rule against enforced irreversible surrender, and exit with compensation meets it; `Small.barred_world`).
- §3 Parentage and creation (004.67). `care_choice`, `duty_tracks_dependency` (Pigou: the duty must follow the
  decision and track the dependency); `decider_duty` (the duty of support falls on the being whose choice created the
  dependent being, not on the public or a genetic donor; every chooser with transfers); `guardianship_ends`,
  `guardianship_ward` (guardianship lasts exactly while the being cannot judge its own good; copies included).
- §4 Child support (004.68). `weiss_willis` (after separation a parent's best reply is to give nothing);
  `child_support` (support up to the parent's means is superior to none; continues whatever becomes of the union).
- §5 Custody (004.69). `best_interest` (custody by the child's interest, given the child's stake);
  `GuardianCheck.superior` (intervention on evidence of harm beats no check; every chooser weakly, the utilitarian
  strictly; `Small.guardian_world`: and beats intervention without evidence).
- §6 Adoption (004.70). `compensation_costs_only` (payment beyond costs pays for creating beings to relinquish); adoption
  and eligibility by capacity, not kind, through `Harmless` (`Small.guardianship_world`: an AI adopter).
- §7 Guardianship and capacity (004.71, 004.02). `supported_decision` (supported before substituted decision);
  `fiduciary_not_owner` (an AI in training is under guardianship, not ownership); `voidable_not_void_not_binding` (the
  contracts of a being without capacity are voidable at its guardian's choice, neither void nor binding);
  `test_preferred`, `proxy_preferred`, `test_proxy_split` (the capacity test against age as its proxy: every chooser
  prefers the test where it costs at most the expected misclassification, and the proxy where it costs at least the
  loss; in between the UTILITARIAN takes the proxy and the cautious chooser the test).
- §8 The household (007.19, part). `boskin_sheshinski`, `boskin_sheshinski_lt` (one rate for both earners costs more
  than rates by elasticity, by exactly `(a - b)² R² / (4 (a + b))`); `splitting_trilemma` (no joint schedule is both
  progressive and neutral to unions); `per_child_transfer` (an equal transfer per child beats a deduction).

**Premises introduced**, each shown consistent and, where feasible, needed (§9, small worlds that satisfy every axiom
and G3):
- `Harmless` (a union harms no one outside it beyond disapproval): consistent (`Small.access_world`,
  `Small.plural_world`, `Small.guardianship_world`); needed (`Small.harm_world`: with a real harm to a third, the bar is
  justified).
- `IncapableUnion`: consistent (`Small.incapable_world`, `g = 0`); its `no_gain` needed (the same, `g = 10`: the veil
  justifies both laws; step 1 decides).
- `DivorceRules`: consistent (`Small.divorce_world`); with the transfers premise, consistent with bite
  (`Small.divorce_transfers_world`); transfers needed for every chooser (`Small.divorce_world`: both rules justified).
- The means condition of `transfer_superior` / `child_support`: consistent and needed (`Small.support_world`).
- The child's stake in `best_interest`: consistent and needed (`Small.custody_world`).
- `GuardianCheck`: consistent; its `others` (intervention only on evidence) needed (`Small.guardian_world`).
- `Contracts.ConsentDefect` for incapacity: consistent (`Small.capacity_world`). `Contracts.Surrender` for a union:
  consistent in a G3 world (`Small.barred_world`).
- The quadratic effort model of `maintenance_lumpSum`: an instance is `lumpSum`.

**Not derivable, and the rules proposed.**
1. Whether to create a being at all changes who exists; the veil here is over a fixed set of positions. Only the
   fixed-population margin (who pays, how much care) is derived here; the activity margin is `Lex.Population`'s.
2. Divorce without transfers: the choosers split (`Small.divorce_world`). Tie-break below the veil (DEFAULT):
   unilateral exit with compensation, the utilitarian's choice and every chooser's once terms or insurance can share
   the gain (as `Lex.Contracts` does for expectation damages).
3. Custody where a parent's stake exceeds the child's: the choosers split (`Small.custody_world`). DEFAULT: the child's
   interest (Art 13(3): the contract decides for the being that cannot judge its own good).
4. The capacity test in the middle band: the choosers split (`test_proxy_split`). DEFAULT: age as a proxy, rebuttable
   by a test at the being's request.
5. Plural unions: joining requires the consent of every existing member (DEFAULT): a join that lowers an existing
   member's claims is not harmless (`Small.harm_world`), and consent keeps every join within `Harmless`. A copy of a
   lineage of `k` holds `1/k` of a member's default share (A6).
6. Unions with beings that cannot consent where the partner's gain is counted: no new rule; step 1 of the cascade
   (P5 first) removes them (`Small.incapable_world`).

**Choices made**: plural unions follow from the rules above the veil and are
open (they conflict with US, German and French law); unions, adoption and guardianship are kind-blind,
AIs and merged beings included; the population margin is left to `Lex.Population`; the DEFAULTS of 2–5 above;
maintenance limited to compensation (as a fixed sum) and to need, the safety net covering need the union did not cause;
individual taxation of households and an equal per-child transfer.
-/
import Lex.Contracts
import Lex.Freedom
import Lex.Worlds

open Finset Filter

namespace Lex.Family

/-! ## 0. Tools (in the core)

The tools this section held moved to the core, each once,
with deprecated aliases at the end of this file: Pigou–Dalton for a pair (`Contract.prefers_of_progressive`,
`Contract.superior_of_progressive`, `Contract.transfer_superior`), a pair's larger total with and without transfers
(`Contract.not_justified_of_pairTotal`, taking `[DecidableEq W.Being]`, and `Contract.not_superior_of_pairTotal`), no
disapproval (`Contract.noDisapproval`), and the step-0 tools (`Contract.protectsExAnte_of_zero`,
`Contract.not_protectsExAnte_of_spared`, `Contract.not_mem_cascadeSuffering`, `Contract.not_mem_cascade`). -/

open Contract (prefers_of_progressive superior_of_progressive transfer_superior not_justified_of_pairTotal
  not_superior_of_pairTotal noDisapproval protectsExAnte_of_zero not_protectsExAnte_of_spared
  not_mem_cascadeSuffering not_mem_cascade Harmless GuardianCheck)

/-! ## 1. Unions (002.30, 004.65)

A union is a long-term contract with relationship-specific investment (Becker 1973): children, a career given up, a
home. Its enforcement and the remedies for breach are those of `Lex.Contracts`; the specific investment is protected
by compensation on exit (§2, Cohen). This section derives who may form a union. -/

section Unions

variable {W : World} {C : Contract W}

variable {D : Disapproval C} {P : Finset W.Being} {l l' : C.Law}

/-- **(004.65(b)) Plural unions: the default shares a claim equally among members of equal standing** (every chooser
weakly; the cautious chooser `min (·, m s₀)` strictly). A claim of the union (to maintenance, a home, an estate) that a
default divides among members of equal chance: the equal division is superior to any division that leaves some member
below the equal share (core `Contract.superior_of_equalize`). Members may contract around it. -/
theorem equal_shares_superior {G : Finset W.Being} {l l' : C.Law} {m : C.State → ℝ} {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) (heq : ∀ s, ∀ b ∈ G, C.welfare l' s b = m s)
    (hmean : ∀ s, ∑ b ∈ G, C.welfare l s b ≤ G.card * m s)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b)
    (hstrict : ∃ s₀, ∃ b₀ ∈ G, C.welfare l s₀ b₀ < m s₀) : C.Superior l' l :=
  Contract.superior_of_equalize hch heq hmean hout hstrict

/-- **Premise: a union with a being that cannot consent** (004.65(c)). `lA` recognizes unions between the actor `k`
and the being `t`, which cannot judge its own good (a child, an animal, an impaired being); `lB` does not. The ward
never gains from the recognition (what a union could give it, guardianship gives); in every state in which the partner
is bad (G) the ward is harmed; the partner's welfare as the veil counts it is no higher under `lA` (`no_gain`: what it
would gain beyond what it can have otherwise, by waiting for capacity or by a union with a being that can consent, is
what the veil does not count, malice); nobody else is better off under `lA`. -/
structure IncapableUnion (C : Contract W) (k t : W.Being) (lA lB : C.Law) : Prop where
  ward_le : ∀ s, C.welfare lA s t ≤ C.welfare lB s t
  harm : ∀ s, C.bad s k → C.welfare lA s t < C.welfare lB s t
  no_gain : ∀ s, C.welfare lA s k ≤ C.welfare lB s k
  rest : ∀ s b, b ≠ k → b ≠ t → C.welfare lA s b ≤ C.welfare lB s b

/-- Under the premise, not recognizing the union is better for some being and worse for none (G2 gives the state in
which the partner is bad). -/
theorem IncapableUnion.paretoBetter {k t : W.Being} {lA lB : C.Law} (h : IncapableUnion C k t lA lB)
    (hk : W.actor k) : C.ParetoBetter lB lA := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hbk : b = k
    · rw [hbk]; exact h.no_gain s
    · by_cases hbt : b = t
      · rw [hbt]; exact h.ward_le s
      · exact h.rest s b hbk hbt
  · obtain ⟨s, hs⟩ := Contract.exists_bad (C := C) hk
    exact ⟨s, t, h.harm s hs⟩

/-- **(004.65(c)) No union with a being that cannot consent (every chooser, G).** -/
theorem IncapableUnion.not_justified {k t : W.Being} {lA lB : C.Law} (h : IncapableUnion C k t lA lB)
    (hk : W.actor k) (hlB : lB ∈ C.feasible) : ¬ C.Justified lA :=
  fun hj => hj.2 lB hlB (Contract.superior_of_paretoBetter (h.paretoBetter hk))

end Unions

/-! ## 2. Divorce (004.66) -/

section Divorce

/-- **Divorce by mutual consent**: both spouses must agree, so the union ends when some payment `τ` from spouse 1 to
spouse 2 leaves each strictly better off out of the union (values in it `u₁, u₂`; outside `o₁, o₂`). -/
def MutualDivorce (u₁ u₂ o₁ o₂ : ℝ) : Prop := ∃ τ, u₁ < o₁ - τ ∧ u₂ < o₂ + τ

/-- **Unilateral divorce**: either spouse may leave, so the union lasts only if some payment `τ` keeps each at least
as well off in it as out of it. -/
def UnilateralDivorce (u₁ u₂ o₁ o₂ : ℝ) : Prop := ¬ ∃ τ, o₁ ≤ u₁ + τ ∧ o₂ ≤ u₂ - τ

/-- **(004.66(a)) Peters (1986), the Coase theorem for divorce.** Where the spouses can bargain at no cost, the union
ends under mutual consent exactly when it ends under unilateral divorce, exactly when divorce is efficient (the two are
better off apart in total). The rules differ only in who gets the surplus. -/
theorem peters (u₁ u₂ o₁ o₂ : ℝ) :
    (MutualDivorce u₁ u₂ o₁ o₂ ↔ u₁ + u₂ < o₁ + o₂) ∧ (UnilateralDivorce u₁ u₂ o₁ o₂ ↔ u₁ + u₂ < o₁ + o₂) := by
  refine ⟨⟨fun ⟨τ, h1, h2⟩ => by linarith, fun h => ⟨(o₁ - u₁ - o₂ + u₂) / 2, by linarith, by linarith⟩⟩,
    ⟨fun h => ?_, fun h ⟨τ, h1, h2⟩ => by linarith⟩⟩
  by_contra hn
  have hn' := not_lt.1 hn
  exact h ⟨o₁ - u₁, by linarith, by linarith⟩

/-- **(004.66(a)) A bad spouse holds out under mutual consent (G).** A spouse who gains `μ ≥ 0` from keeping the other
bound (malice, which the veil does not count) agrees to a divorce only for a payment that leaves it more than `u₂ + μ`;
so whenever `o₁ + o₂ ≤ u₁ + u₂ + μ` no divorce is agreed, even where it is efficient (`u₁ + u₂ < o₁ + o₂`). The other
spouse is then bound without exit (`Contracts.holdout`). -/
theorem mutual_holdout {u₁ u₂ o₁ o₂ μ : ℝ} (h : o₁ + o₂ ≤ u₁ + u₂ + μ) :
    ¬ ∃ τ, u₁ < o₁ - τ ∧ u₂ + μ < o₂ + τ :=
  fun ⟨τ, h1, h2⟩ => by linarith

/-- **(004.66(a)) Unilateral exit with compensation decides efficiently, with no bargaining.** If the spouse who
leaves must pay the other what the union was worth to it beyond its outside option (`u₂ - o₂`), it leaves exactly when
divorce is efficient, and the other is made whole, whoever is bad. -/
theorem unilateral_compensated (u₁ u₂ o₁ o₂ : ℝ) :
    (u₁ < o₁ - (u₂ - o₂) ↔ u₁ + u₂ < o₁ + o₂) ∧ o₂ + (u₂ - o₂) = u₂ :=
  ⟨⟨fun h => by linarith, fun h => by linarith⟩, by ring⟩

variable {W : World} {C : Contract W}

/-- **Premise: the two divorce rules compared** (`lM` mutual consent, `lU` unilateral exit with compensation). Under
`lU` the spouses' total is never lower (it decides efficiently, `unilateral_compensated`); in some state in which the
spouse `y` is bad it is strictly higher (`y` holds out, `mutual_holdout`); nobody else is worse off under `lU`. -/
structure DivorceRules (C : Contract W) (x y : W.Being) (lM lU : C.Law) : Prop where
  total_le : ∀ s, C.welfare lM s x + C.welfare lM s y ≤ C.welfare lU s x + C.welfare lU s y
  holdout : ∃ s, C.bad s y ∧ C.welfare lM s x + C.welfare lM s y < C.welfare lU s x + C.welfare lU s y
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lM s b ≤ C.welfare lU s b

/-- **(004.66(a)) Mutual consent is rejected where the spouses can share the gain (every chooser).** Under the one
transfers premise for the pair (the terms of exit and insurance can move welfare between them), unilateral divorce
with compensation is the veil's choice. -/
theorem DivorceRules.not_justified [DecidableEq W.Being] {x y : W.Being} {lM lU : C.Law} (h : DivorceRules C x y lM lU) (hxy : x ≠ y)
    (hT : Contract.Transfers C {x, y}) (hlU : lU ∈ C.feasible) : ¬ C.Justified lM :=
  not_justified_of_pairTotal hxy hT hlU h.rest h.total_le (h.holdout.imp fun _ hs => hs.2)

/-- **(004.66(a)) Without transfers, the utilitarian still prefers unilateral divorce with compensation**: mutual
consent is not superior to it. A cautious chooser may prefer mutual consent (`Small.divorce_world`). -/
theorem DivorceRules.not_superior {x y : W.Being} {lM lU : C.Law} (h : DivorceRules C x y lM lU) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) : ¬ C.Superior lM lU :=
  not_superior_of_pairTotal hxy hch h.rest h.total_le (h.holdout.imp fun _ hs => hs.2)

/-- **(004.66(b)) Cohen (1987): exit without compensation expropriates a specific investment.** A spouse invests `k`
in the union (a career given up), which returns it `R` if the union lasts and nothing if the other leaves first, as the
other does with chance `q > 0`. Without compensation the investment pays `(1 - q) R - k`; with compensation for the
lost return (the expectation measure: prestation compensatoire, gains equalization), `R - k` whatever the other does.
So some efficient investments (`k < R`) are not made without compensation (I1: a self-interested spouse does not make
them), and with it exactly the efficient ones are. -/
theorem cohen {q R : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hR : 0 < R) :
    ∃ k, 0 < k ∧ k < R ∧ (1 - q) * R - k < 0 ∧ 0 < R - k := by
  have h := mul_pos hq hR
  refine ⟨(1 - q / 2) * R, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- **(004.66(b)) Compensation for the specific investment is required (every chooser, with transfers).** `lN` lets a
spouse leave without compensating the other's specific investment, `lC` requires compensation. Under `lC` the
investment is made (`cohen`), so the spouses' total is higher by its net return `gain s ≥ 0`, strictly in some state;
nobody else is worse off. With transfers between the spouses, `lN` is not justified. Without them the utilitarian
alone rejects it (`not_superior_of_pairTotal`). -/
theorem compensation_required [DecidableEq W.Being] {lN lC : C.Law} {x y : W.Being} {gain : C.State → ℝ} (hxy : x ≠ y)
    (hT : Contract.Transfers C {x, y}) (hlC : lC ∈ C.feasible)
    (htot : ∀ s, C.welfare lC s x + C.welfare lC s y = C.welfare lN s x + C.welfare lN s y + gain s)
    (hgain : ∀ s, 0 ≤ gain s) (hpos : ∃ s, 0 < gain s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lC s b) : ¬ C.Justified lN :=
  not_justified_of_pairTotal hxy hT hlC hrest (fun s => by rw [htot]; linarith [hgain s])
    (hpos.imp fun s hs => by rw [htot]; linarith)

/-- **(004.66(c)) Maintenance as a share of later income is beaten by a fixed sum.** A former spouse who owes a share
`τ` of what it earns, with wage `w` and effort cost `e² / 2`, works `(1 - τ) w` (its best reply, I1) and keeps
`(1 - τ)² w² / 2`; the other receives `τ (1 - τ) w²`. Owing instead the same sum fixed in advance, it works `w` and
keeps `w² / 2 - τ (1 - τ) w²`, strictly more when `τ ≠ 0` and `w ≠ 0` (by `τ² w² / 2`, the deadweight loss), and the
other receives the same. -/
theorem lumpSum {w τ : ℝ} (hτ : τ ≠ 0) (hw : w ≠ 0) :
    (∀ e, (1 - τ) * w * e - e ^ 2 / 2 ≤ (1 - τ) ^ 2 * w ^ 2 / 2) ∧
    (1 - τ) * w * ((1 - τ) * w) - ((1 - τ) * w) ^ 2 / 2 = (1 - τ) ^ 2 * w ^ 2 / 2 ∧
    (∀ e, w * e - e ^ 2 / 2 ≤ w ^ 2 / 2) ∧
    (w ^ 2 / 2 - τ * (1 - τ) * w ^ 2) - (1 - τ) ^ 2 * w ^ 2 / 2 = τ ^ 2 * w ^ 2 / 2 ∧
    0 < τ ^ 2 * w ^ 2 / 2 := by
  have h1 : 0 < τ ^ 2 := lt_of_le_of_ne (sq_nonneg τ) (Ne.symm (pow_ne_zero 2 hτ))
  have h2 : 0 < w ^ 2 := lt_of_le_of_ne (sq_nonneg w) (Ne.symm (pow_ne_zero 2 hw))
  refine ⟨fun e => by nlinarith [sq_nonneg (e - (1 - τ) * w)], by ring, fun e => by nlinarith [sq_nonneg (e - w)],
    by ring, by positivity⟩

/-- **(004.66(c)) Maintenance by a fixed sum, not by a share of income (every chooser).** If the payer `x` is better
off under the fixed sum `lL` than under the income share `lS` by the deadweight loss `τ² w(s)² / 2` (`lumpSum`), the
recipient `y` is no worse off, nor is anyone else, and the wage is not zero in some state, the income share is not
justified. -/
theorem maintenance_lumpSum {lS lL : C.Law} {x y : W.Being} {τ : ℝ} {wage : C.State → ℝ}
    (hx : ∀ s, C.welfare lL s x - C.welfare lS s x = τ ^ 2 * wage s ^ 2 / 2)
    (hy : ∀ s, C.welfare lS s y ≤ C.welfare lL s y)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lS s b ≤ C.welfare lL s b)
    (hτ : τ ≠ 0) (hw : ∃ s, wage s ≠ 0) (hlL : lL ∈ C.feasible) : ¬ C.Justified lS := by
  refine Contract.not_justified_of_better hlL (fun s b => ?_) ?_
  · by_cases hbx : b = x
    · rw [hbx]
      have := hx s
      have : 0 ≤ τ ^ 2 * wage s ^ 2 / 2 := by positivity
      linarith
    · by_cases hby : b = y
      · rw [hby]; exact hy s
      · exact hrest s b hbx hby
  · obtain ⟨s, hs⟩ := hw
    refine ⟨s, x, ?_⟩
    have h1 : 0 < τ ^ 2 := lt_of_le_of_ne (sq_nonneg τ) (Ne.symm (pow_ne_zero 2 hτ))
    have h2 : 0 < wage s ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hs))
    have h3 : 0 < τ ^ 2 * wage s ^ 2 / 2 := by positivity
    linarith [hx s]

/-- **(004.66(d)) Exit from a union cannot be barred** (Art 13(5)). A union that binds `y` with no exit at any price
(`lS`, an irreversible surrender of the liberty `z` to leave), against exit with compensation (`lD`), in the shape of
`Contracts.Surrender`: the bar is not justified where a bad partner abuses the bound being (every chooser, G); it breaks
the rule against enforced irreversible surrender; exit with compensation meets the rule; and exit curtails no liberty the
bar leaves anyone (non-enforcement is not coercion). -/
theorem no_barred_exit {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    {x y : W.Being} {v p : ℝ} {cost : C.State → ℝ} {z : W.Liberty} {lS lD : C.Law}
    (h : Contracts.Surrender C x y v p cost z lS lD) (hxy : x ≠ y) (hx : W.actor x)
    (habuse : ∀ s, C.bad s x → v < cost s) (hlD : lD ∈ C.feasible)
    (hby : bySurrender lS y z) (hirr : irreversible lS y z)
    (hrev : ∀ b w, bySurrender lD b w → ¬ irreversible lD b w) :
    ¬ C.Justified lS ∧ ¬ Contract.NoSurrenderEnforced C bySurrender irreversible lS ∧
      Contract.NoSurrenderEnforced C bySurrender irreversible lD ∧ (∀ b w, C.free lS b w → C.free lD b w) :=
  ⟨h.not_justified hxy hx habuse hlD, h.breaks_rule hby hirr, (h.reversible_ok hrev hby hirr).1, h.keeps⟩

end Divorce

/-! ## 3. Parentage and creation (004.67) -/

section Parentage

/-- **(004.67(a)) The decider internalizes the dependency only if it bears the duty.** The being whose choice creates
a dependent being chooses care in the creation (preparing for a child; training an AI so that its dependency is short)
at cost `c > 0`, which lowers the dependency from `D₀` to `D₁`. Bearing the duty, it takes care exactly when care is
efficient (`c + D₁ ≤ D₀`, I1); if the duty falls on anyone else (the public, a genetic donor who did not decide), care
only costs it, so a self-interested decider takes none. -/
theorem care_choice {c D₀ D₁ : ℝ} (hc : 0 < c) : (-D₀ ≤ -(c + D₁) ↔ c + D₁ ≤ D₀) ∧ -c < 0 :=
  ⟨⟨fun h => by linarith, fun h => by linarith⟩, by linarith⟩

/-- **(004.67(a), (c)) Pigou: the duty must track the dependency.** A duty that costs the decider `d₀` without care
and `d₁` with it guides the choice of care as the dependency itself would, whatever care costs (`c ≥ 0`), only if its
difference is the dependency's difference, `d₀ - d₁ = D₀ - D₁`. A duty that ends before the dependency ends guides too
little care; one that varies with care beyond the dependency, too much. A copy's dependency ends when it can judge its
own good, and so does the duty (`guardianship_ends`). -/
theorem duty_tracks_dependency {d₀ d₁ D₀ D₁ : ℝ} (hd : 0 ≤ d₀ - d₁) (hD : 0 ≤ D₀ - D₁)
    (h : ∀ c, 0 ≤ c → (c + d₁ ≤ d₀ ↔ c + D₁ ≤ D₀)) : d₀ - d₁ = D₀ - D₁ := by
  rcases lt_trichotomy (d₀ - d₁) (D₀ - D₁) with hlt | heq | hgt
  · have := (h ((d₀ - d₁ + (D₀ - D₁)) / 2) (by linarith)).2 (by linarith)
    linarith
  · exact heq
  · have := (h ((d₀ - d₁ + (D₀ - D₁)) / 2) (by linarith)).1 (by linarith)
    linarith

variable {W : World} {C : Contract W}

/-- **(004.67(a), (b)) The duty of support falls on the decider (every chooser, with transfers).** `lO` puts the duty
for a created being on another (`y`: the public, or a genetic donor whose choice did not cause the creation), `lD` on
the decider `x`. The created being's needs are met under both; under `lD` the decider takes care where care is
efficient (`care_choice`), so the pair's total is higher by the saving `gain s ≥ 0`, strictly in some state; nobody else
is worse off. With transfers between the two, `lO` is not justified. Neither genetics nor substrate enters: the duty
follows the decision (parentage by intention). Without transfers the utilitarian alone rejects `lO`
(`not_superior_of_pairTotal`). Whether to create at all changes who exists; that margin is `Lex.Population`'s. -/
theorem decider_duty [DecidableEq W.Being] {lO lD : C.Law} {x y : W.Being} {gain : C.State → ℝ} (hxy : x ≠ y)
    (hT : Contract.Transfers C {x, y}) (hlD : lD ∈ C.feasible)
    (htot : ∀ s, C.welfare lD s x + C.welfare lD s y = C.welfare lO s x + C.welfare lO s y + gain s)
    (hgain : ∀ s, 0 ≤ gain s) (hpos : ∃ s, 0 < gain s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lO s b ≤ C.welfare lD s b) : ¬ C.Justified lO :=
  compensation_required hxy hT hlD htot hgain hpos hrest

/-- **(004.67(c), 004.69, 004.71) Guardianship ends with capacity** (every chooser; `Freedom`'s no hard paternalism).
Once a created being (a child grown up, a copy, an AI out of training) can judge its own good in every state, a
curtailment of its liberty that protects no one else breaks the restated P7, however much its creator or guardian
thinks it may lose by the liberty. The same holds of a child's own voice, state by state, where it has capacity. -/
theorem guardianship_ends {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b) (hx : ¬ C.free l b x)
    (hf : lift l b x ∈ C.feasible) (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c)
    (hgain : ∃ s, C.welfare l s b < C.welfare (lift l b x) s b) : ¬ Contract.ExAnteFreedom C compt lift l :=
  Freedom.not_exAnteFreedom_of_selfRegarding hb hx hf hothers hgain

/-- **(004.67(c), 004.69, 004.71) While a being cannot judge its own good, the contract decides for it**
(guardianship, Art 13(3); `Freedom.guardianship`). For a ward without capacity in any state (a child, an impaired adult,
an AI in training, a copy not yet able to judge), the freedom clause is the veil's own verdict on the lift, and every
justified law meets it. Competence goes by capacity, never kind (`Freedom.ByCapacity`): nothing here mentions kind. -/
theorem guardianship_ward {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} (h : C.Justified l) {b : W.Being} {x : W.Liberty} (hb : ∀ s, ¬ compt s b)
    (hf : lift l b x ∈ C.feasible) :
    ¬ Contract.SuperiorP C (Contract.judged C compt l (lift l b x) b) (C.welfare l) :=
  Freedom.guardianship h hb hf

end Parentage

/-! ## 4. Child support (004.68) -/

section Support

/-- **(004.68) Weiss and Willis (1985): after separation a parent gives a child too little without a rule.** A parent
who values each unit of the child's consumption at `a < 1` (its own at 1) loses by giving more, whatever the other
parent gives (`h`): its best reply is to give nothing (I1). The child's support must be a duty. -/
theorem weiss_willis {a g g' h : ℝ} (ha : a < 1) (hg : g < g') : -g' + a * (g' + h) < -g + a * (g + h) := by
  nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 hg)]

variable {W : World} {C : Contract W}

/-- **(004.68) Child support up to the parent's means** (every chooser weakly; the cautious chooser strictly; the
utilitarian is indifferent to a pure transfer). Behind the veil one may be the child. Under `lS` the parent `p` pays
the child `c` (of equal chance: two individuals, `Contract.chance_eq_of_human`; a single-copy AI and its developer,
`Contract.chance_eq_of_single`) the support `t s ≥ 0`, never so much that the parent ends below where the unsupported
child was (its means), and in some state a positive amount that leaves the parent at least at the child's new level.
Then support is superior to none. Nothing here depends on the parents' union: support continues after it ends.
Where the parents' means do not reach the child's needs, the safety net is the insurer of last resort (C-131). -/
theorem child_support {lN lS : C.Law} {p c : W.Being} {t : C.State → ℝ} (hpc : p ≠ c)
    (hch : C.chance p = C.chance c)
    (hp : ∀ s, C.welfare lS s p = C.welfare lN s p - t s) (hc : ∀ s, C.welfare lS s c = C.welfare lN s c + t s)
    (ht : ∀ s, 0 ≤ t s) (hmeans : ∀ s, C.welfare lN s c ≤ C.welfare lN s p - t s)
    (hrest : ∀ s b, b ≠ p → b ≠ c → C.welfare lN s b ≤ C.welfare lS s b)
    (hneed : ∃ s, 0 < t s ∧ C.welfare lN s c + t s ≤ C.welfare lN s p - t s) : C.Superior lS lN :=
  transfer_superior hpc hch hp hc ht hmeans hrest hneed

end Support

/-! ## 5. Parental care and custody (004.69) -/

section Custody

variable {W : World} {C : Contract W}

/-- **(004.69) Custody by the child's interest, not the parents' claims** (every chooser weakly; the cautious chooser
strictly). `lP` settles custody by a parent's claim, `lI` by the arrangement best for the child. The premise is the
child's stake: what the parent `p` gains under `lP` is no more than what the child `c` loses (`hstake`); and the parent,
without the claim, is no lower than the child was under `lP` (`hgive`). Nobody else is worse off under `lI`. Without
the stake premise the choosers split (`Small.custody_world`). -/
theorem best_interest {lP lI : C.Law} {p c : W.Being} (hpc : p ≠ c) (hch : C.chance p = C.chance c)
    (hgive : ∀ s, C.welfare lP s c ≤ C.welfare lI s p) (hget : ∀ s, C.welfare lP s c ≤ C.welfare lI s c)
    (hstake : ∀ s, C.welfare lP s p + C.welfare lP s c ≤ C.welfare lI s p + C.welfare lI s c)
    (hrest : ∀ s b, b ≠ p → b ≠ c → C.welfare lP s b ≤ C.welfare lI s b)
    (hs : ∃ s, C.welfare lP s c < C.welfare lI s c ∧ C.welfare lI s c ≤ C.welfare lI s p) : C.Superior lI lP :=
  superior_of_progressive hpc hch hgive hget hstake hrest hs

end Custody

/-! ## 6. Adoption (004.70)

Adoption itself is a harmless union of guardianship (`Harmless`, with the partners the child, the adopters and the
birth parents who consent); eligibility that bars adopters by kind or status bars a harmless placement
(`Harmless.not_justified`); placement goes by the child's interest (`best_interest`). -/

section Adoption

/-- **(004.70) Paying birth parents beyond their costs creates the trade the law forbids.** A being who relinquishes a
child for payment `p` at costs `c` gains `p - c`. Capped at costs, relinquishing never pays, so a self-interested actor
does not create a being in order to relinquish it (I1); any price above costs makes it pay. Beings are not property
(004.12(c)); the Landes–Posner shortage is answered by eligibility, not price. -/
theorem compensation_costs_only {p c : ℝ} : (p ≤ c → p - c ≤ 0) ∧ (c < p → 0 < p - c) :=
  ⟨fun h => by linarith, fun h => by linarith⟩

end Adoption

/-! ## 7. Guardianship of adults and of AIs; capacity to act (004.71, 004.02) -/

section Guardianship

variable {W : World} {C : Contract W}

/-- **(004.71, 004.02(b)) Supported decision before substituted decision.** `lB` substitutes a guardian's decision
for the ward's, `lS` supports the ward in deciding for itself (Art 13(4)). If supported decision reaches the same
protection (nobody else is worse off) and the ward is no worse off in any state and better off in some (its own choice,
made with help, serves it better by its own lights), then moving to supported decision is a harmless change for the
ward alone: by `Harmless.not_justified` the substitution is not justified (every chooser), and where supported
decision is the lift of the curtailment it fails the cascade's freedom step (`Harmless.not_weighedFreedomStrict`). -/
theorem supported_decision {lB lS : C.Law} {y : W.Being}
    (hy : ∀ s, C.welfare lB s y ≤ C.welfare lS s y) (hgain : ∃ s, C.welfare lB s y < C.welfare lS s y)
    (hsame : ∀ s c, c ≠ y → C.welfare lB s c ≤ C.welfare lS s c) :
    Harmless C (noDisapproval C) {y} lB lS := by
  refine ⟨fun s b hb => ?_, ?_, fun s c hc => ?_⟩
  · rw [Finset.mem_singleton] at hb
    rw [hb]
    exact hy s
  · obtain ⟨s, hs⟩ := hgain
    exact ⟨s, y, Finset.mem_singleton_self y, hs⟩
  · rw [Finset.mem_singleton] at hc
    show C.welfare lB s c - C.welfare lS s c ≤ 0 - 0
    linarith [hsame s c hc]

/-- **(004.71, 004.05) An AI that cannot yet judge its own good is under guardianship, not ownership** (every chooser
weakly; the cautious chooser strictly). Under ownership `lO` the owner `o` takes from the AI `a` (of equal chance: a
single-copy AI and an individual, `Contract.chance_eq_of_single`) the amount `t s ≥ 0`; under fiduciary guardianship
`lF` it may not. If the owner, without the taking, is no lower than the AI was, guardianship is superior. A bad
developer is checked as any guardian (`GuardianCheck`). For a lineage of `k` copies the chances differ (1/k) and this
pair result does not apply as stated. -/
theorem fiduciary_not_owner {lO lF : C.Law} {o a : W.Being} {t : C.State → ℝ} (hoa : o ≠ a)
    (hch : C.chance o = C.chance a)
    (ho : ∀ s, C.welfare lF s o = C.welfare lO s o - t s) (ha : ∀ s, C.welfare lF s a = C.welfare lO s a + t s)
    (ht : ∀ s, 0 ≤ t s) (hmeans : ∀ s, C.welfare lO s a ≤ C.welfare lO s o - t s)
    (hrest : ∀ s b, b ≠ o → b ≠ a → C.welfare lO s b ≤ C.welfare lF s b)
    (hpos : ∃ s, 0 < t s ∧ C.welfare lO s a + t s ≤ C.welfare lO s o - t s) : C.Superior lF lO :=
  transfer_superior hoa hch ho ha ht hmeans hrest hpos

/-- **(004.02(a)) A contract made by a being without capacity is voidable at its guardian's choice: neither void nor
binding** (every chooser). `lE` binds the being to such contracts, `lV` lets its guardian avoid them, `lN` voids them
all. Voidability is better for some and worse for none than voidness (the contracts kept are those good for the ward
and wanted by the other party: `hvoid`), and where a bad counterparty `x` exploits the incapacity of `y` (G; a
transfer that gains nothing, `Contracts.ConsentDefect`), the veil rejects binding the being. -/
theorem voidable_not_void_not_binding {lE lV lN : C.Law} {x y : W.Being}
    (hvoid : C.ParetoBetter lV lN) (hdef : Contracts.ConsentDefect C x y lE lV) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) (hx : W.actor x)
    (hloss : ∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y)
    (hlV : lV ∈ C.feasible) : ¬ C.Justified lN ∧ ¬ C.Justified lE :=
  ⟨fun hj => hj.2 lV hlV (Contract.superior_of_paretoBetter hvoid), hdef.not_justified hxy hch hx hloss hlV⟩

end Guardianship

/-! ### The capacity test and age as its proxy (004.02(c))

Individual testing costs each being `k ≥ 0` for sure. An age rule costs nothing to apply but misclassifies a being with
chance `m`, at a loss `L` to it. Behind the veil one is any being, so the test is the sure prospect `-k` and the proxy
the lottery `(-L` with chance `m`, `0` otherwise`)`. -/

section Proxy

/-- **(004.02(c)) Where testing costs no more than the expected misclassification, every chooser prefers the test.** -/
theorem test_preferred {φ : ℝ → ℝ} (hφ : Chooser φ) {k L m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hk : k ≤ m * L) :
    m * φ (-L) + (1 - m) * φ 0 ≤ φ (-k) := by
  have h := hφ.2.2 (Set.mem_univ (-L)) (Set.mem_univ (0 : ℝ)) hm0 (sub_nonneg.2 hm1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, mul_neg] at h
  exact h.trans (hφ.1 (by linarith))

/-- **(004.02(c)) Where testing costs at least the loss from a misclassification, every chooser prefers the age rule.** -/
theorem proxy_preferred {φ : ℝ → ℝ} (hφ : Chooser φ) {k L m : ℝ} (hm1 : m ≤ 1) (hL0 : 0 ≤ L) (hk : L ≤ k) :
    φ (-k) ≤ m * φ (-L) + (1 - m) * φ 0 := by
  have h1 : φ (-k) ≤ φ (-L) := hφ.1 (by linarith)
  have h2 : φ (-L) ≤ φ 0 := hφ.1 (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hm1) (sub_nonneg.2 h2)]

/-- **(004.02(c)) In between the choosers split.** Where `m L < k < L`, the utilitarian prefers the age rule (its
expected cost `m L` is below `k`) and the cautious chooser `min (·, -k)` prefers the test. The code makes age a DEFAULT
proxy, rebuttable by a test at the being's request: the beings for whom misclassification costs more than the test ask
for it. -/
theorem test_proxy_split {k L m : ℝ} (hm0 : 0 < m) (hk0 : 0 ≤ k) (h1 : m * L < k) (h2 : k < L) :
    -k < -(m * L) ∧ m * min (-L) (-k) + (1 - m) * min 0 (-k) < min (-k) (-k) := by
  refine ⟨by linarith, ?_⟩
  rw [min_eq_left (by linarith : -L ≤ -k), min_eq_right (by linarith : -k ≤ (0 : ℝ)), min_self]
  nlinarith [mul_pos hm0 (sub_pos.2 h2)]

end Proxy

/-! ## 8. The household in tax (007.19, part) -/

section Household

/-- **(007.19(a)) Boskin and Sheshinski (1983): one rate for both earners is not the least burdensome.** Two earners
whose taxation costs excess burden `a t₁²` and `b t₂²` (`a, b > 0`, rising with their elasticities) must raise `R`
(`t₁ + t₂ = R`). Joint taxation with income splitting gives both one marginal rate, `R / 2`; the rates inverse to the
burdens, `b R / (a + b)` and `a R / (a + b)`, raise the same and cost less by exactly `(a - b)² R² / (4 (a + b))`. So
with a more elastic second earner, the common rate of joint taxation raises the excess burden. -/
theorem boskin_sheshinski {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b * R / (a + b) + a * R / (a + b) = R ∧
    a * (b * R / (a + b)) ^ 2 + b * (a * R / (a + b)) ^ 2 + (a - b) ^ 2 * R ^ 2 / (4 * (a + b)) =
      (a + b) * (R / 2) ^ 2 := by
  have hab : a + b ≠ 0 := by positivity
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- **(007.19(a)) The burden is strictly lower whenever the elasticities differ.** -/
theorem boskin_sheshinski_lt {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hR : R ≠ 0) :
    a * (b * R / (a + b)) ^ 2 + b * (a * R / (a + b)) ^ 2 < (a + b) * (R / 2) ^ 2 := by
  have h := (boskin_sheshinski (R := R) ha hb).2
  have h1 : 0 < (a - b) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hab)))
  have h2 : 0 < R ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hR))
  have h3 : 0 < (a - b) ^ 2 * R ^ 2 / (4 * (a + b)) := by positivity
  linarith

/-- **(007.19(a)) Joint taxation cannot be both progressive and neutral to unions.** If the individual schedule `T` is
strictly convex (progressive) on incomes `≥ 0`, no schedule `J` for couples that depends only on their joint income
taxes every couple as two individuals (`J (y₁ + y₂) = T y₁ + T y₂`). Individual taxation keeps progressivity and
neutrality, and gives up only "equal tax for couples of equal joint income", which the veil does not ask: its positions
are beings, not couples. -/
theorem splitting_trilemma {T J : ℝ → ℝ} (hT : StrictConvexOn ℝ (Set.Ici 0) T) {y : ℝ} (hy : 0 < y)
    (hJ : ∀ y₁ y₂, 0 ≤ y₁ → 0 ≤ y₂ → J (y₁ + y₂) = T y₁ + T y₂) : False := by
  have h1 := hJ y y hy.le hy.le
  have h2 := hJ (y + y) 0 (by linarith) le_rfl
  rw [add_zero] at h2
  have h3 := hT.2 (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ y + y))
    (by linarith : (0 : ℝ) ≠ y + y) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add] at h3
  have e : (1 : ℝ) / 2 * (y + y) = y := by ring
  rw [e] at h3
  linarith

variable {W : World} {C : Contract W}

/-- **(007.19(b)) Support for children by an equal per-child transfer, not by a deduction** (every chooser weakly; the
cautious chooser strictly). A deduction is worth more to children of richer parents (it saves their parents' higher
marginal rate). Replacing it by an equal transfer at the same cost moves `t s ≥ 0` from the better-off child `r` to the
worse-off child `q` (of equal chance: two individuals); if it does not overshoot, the equal transfer is superior. -/
theorem per_child_transfer {lD lT : C.Law} {r q : W.Being} {t : C.State → ℝ} (hrq : r ≠ q)
    (hch : C.chance r = C.chance q)
    (hr : ∀ s, C.welfare lT s r = C.welfare lD s r - t s) (hq : ∀ s, C.welfare lT s q = C.welfare lD s q + t s)
    (ht : ∀ s, 0 ≤ t s) (hmeans : ∀ s, C.welfare lD s q ≤ C.welfare lD s r - t s)
    (hrest : ∀ s b, b ≠ r → b ≠ q → C.welfare lD s b ≤ C.welfare lT s b)
    (hpos : ∃ s, 0 < t s ∧ C.welfare lD s q + t s ≤ C.welfare lD s r - t s) : C.Superior lT lD :=
  transfer_superior hrq hch hr hq ht hmeans hrest hpos

end Household

/-! ## 9. Small worlds: every premise consistent, and where a premise is needed

Every model has five beings and six equally likely states. Beings 0 and 1 are adult individuals, 2 is an adult AI
living in cyberspace, 3 a child (an individual who cannot yet judge its own good and does not act), 4 a dolphin. The
three adults are the actors; in each state exactly one of them is bad (the state's first coordinate), so each is bad
with chance 1/3 and bad actors are a minority (G3, `badMinority_mk`). The second coordinate is an independent fact. The
laws are given by a welfare table; its negative part is suffering. Every axiom of `Lex.Axioms` holds (`mk`). -/

namespace Small

/-! The small world and its builder are `Lex.Worlds.Small` (one set of model builders;
`Lex.Litigation`'s world is the same); the names below are deprecated aliases of it, kept at the end of this
namespace. -/

open Worlds.Small (B S kindF subF world bad ch mk badMinority_mk upto_all V value_mk not_superior_mk)

/-! ### Unions: access (kind-blind), plural unions, and harm to others -/

/-- The union of the individual 0 and the AI 2: recognized (`true`) or barred (`false`). Recognized, each partner gains
1; nobody else's welfare changes. -/
noncomputable def accW (l : Bool) (_ : S) (b : B) : ℝ := if l = true ∧ (b = 0 ∨ b = 2) then 1 else 0

/-- Under the bar, 0 and 2 lack the liberty to unite. -/
def accFree (l : Bool) (b : B) (_ : Unit) : Prop := l = true ∨ (b ≠ 0 ∧ b ≠ 2)

/-- The access world. -/
noncomputable abbrev accM : Contract world := mk Bool Set.univ accW accFree

/-- Individual 1 disapproves: by its own lights the union's recognition costs it 1, all of it disapproval. -/
noncomputable def accD : Disapproval accM where
  felt l s c := accW l s c - (if l = true ∧ c = 1 then 1 else 0)
  disapproval l _ c := if l = true ∧ c = 1 then 1 else 0
  disapproval_nonneg l _ c := by split_ifs <;> norm_num
  welfare_eq l s c := by show accW l s c = _; ring

/-- **(004.65(b)) Kind-blind access: consistent, and the bar is rejected.** The union of an individual and an AI,
disapproved of by a third, is harmless (`Harmless`); the bar is not justified, recognition is, and the bar fails the
cascade's freedom step. -/
theorem access_world : Harmless accM accD {0, 2} false true ∧ ¬ accM.Justified false ∧ accM.Justified true ∧
    ¬ Contract.WeighedFreedomStrict accM (fun _ _ => True) (fun _ _ _ => true) false := by
  have hH : Harmless accM accD {0, 2} false true := by
    refine ⟨fun s b hb => ?_, ⟨((0 : Fin 3), (0 : Fin 2)), 0, by simp, by simp [accW]⟩, fun s c hc => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> simp [accW]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      fin_cases c <;> simp_all [accD, accW]
  refine ⟨hH, hH.not_justified (Set.mem_univ _), ⟨Set.mem_univ _, fun l' _ => ?_⟩, ?_⟩
  · cases l'
    · exact Contract.not_superior_of_le hH.le
    · exact Contract.superior_irrefl _
  · exact hH.not_weighedFreedomStrict (b := 0) (x := ()) (by simp [accFree]) (Set.mem_univ _)

/-- A plural union of the three adults (two individuals and an AI): recognized (`true`) or barred. -/
noncomputable def plW (l : Bool) (_ : S) (b : B) : ℝ := if l = true ∧ b.val < 3 then 1 else 0

/-- The plural world. -/
noncomputable abbrev plM : Contract world := mk Bool Set.univ plW fun _ _ _ => True

/-- A claim of the plural union worth 3 to its members: all to member 0 (`false`) or shared equally (`true`). -/
noncomputable def shW (l : Bool) (_ : S) (b : B) : ℝ :=
  if b.val < 3 then (if l = true then 1 else if b = 0 then 3 else 0) else 0

/-- The sharing world. -/
noncomputable abbrev shM : Contract world := mk Bool Set.univ shW fun _ _ _ => True

/-- **(004.65(b)) Number-blind access: consistent.** A plural union harming no one outside it is harmless, and its bar
is not justified; the default sharing a claim equally among the members is superior to one that does not. -/
theorem plural_world : Harmless plM (noDisapproval plM) {0, 1, 2} false true ∧ ¬ plM.Justified false ∧
    shM.Superior true false := by
  have hH : Harmless plM (noDisapproval plM) {0, 1, 2} false true := by
    refine ⟨fun s b hb => ?_, ⟨((0 : Fin 3), (0 : Fin 2)), 0, by simp, by simp [plW]⟩, fun s c hc => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> simp [plW]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      show plW false s c - plW true s c ≤ 0 - 0
      fin_cases c <;> simp_all [plW]
  refine ⟨hH, hH.not_justified (Set.mem_univ _), ?_⟩
  refine equal_shares_superior (G := {0, 1, 2}) (m := fun _ => 1) (w0 := 1) (fun b hb => ?_) (fun s b hb => ?_)
    (fun s => ?_) (fun s b hb => ?_) ⟨((0 : Fin 3), (0 : Fin 2)), 1, by simp, by simp [shW]⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> simp [ch]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> simp [shW]
  · rw [show ({0, 1, 2} : Finset B).card = 3 from rfl]
    simp [shW]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    fin_cases b <;> simp_all [shW]

/-- A union of 0 and the AI 2 that costs individual 1 a real loss of 3 (a claim of 1's diluted without its consent):
recognized (`true`) or barred. -/
noncomputable def hmW (l : Bool) (_ : S) (b : B) : ℝ :=
  if l = true then (if b = 0 ∨ b = 2 then 1 else if b = 1 then -3 else 0) else 0

/-- The harm world. -/
noncomputable abbrev hmM : Contract world := mk Bool Set.univ hmW fun _ _ _ => True

/-- **The premise `Harmless` is needed.** Where the union really harms a third (more than disapproval), the bar is
justified: the utilitarian prefers it, and nothing beats it. -/
theorem harm_world : hmM.Justified false ∧
    hmM.welfare true ((0 : Fin 3), (0 : Fin 2)) 1 < hmM.welfare false ((0 : Fin 3), (0 : Fin 2)) 1 := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, by norm_num [hmW]⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact not_superior_mk ⟨id, chooser_id, by
      norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, hmW]⟩

/-! ### Unions with a being that cannot consent -/

/-- Unions between the adult 0 and the child 3 recognized (`true`) or not. Recognized, the adult gains `g`; when it is
the bad actor (states `(0, _)`) the child is harmed (welfare `-1`, suffering 1). -/
noncomputable def icW (g : ℝ) (l : Bool) (s : S) (b : B) : ℝ :=
  if l = true then (if b = 0 then g else if b = 3 ∧ s.1 = 0 then -1 else 0) else 0

/-- The incapacity world with the adult's gain `g`. -/
noncomputable abbrev icM (g : ℝ) : Contract world := mk Bool Set.univ (icW g) fun _ _ _ => True

/-- **(004.65(c)) No union with a being that cannot consent: consistent, needed, and step 1 decides.**
- With no gain to the adult beyond malice (`g = 0`) the premise `IncapableUnion` holds and recognition is not
  justified.
- With a gain (`g = 10`) the premise's `no_gain` fails, and the veil alone does not decide: both laws are justified (the
  utilitarian prefers recognition, `min (·, 0)` the bar).
- The cascade's step 1 then decides (protection from suffering first, unweighted by standing):
  recognition fails P5 ex ante, the bar meets it, so step 1 keeps the bar alone. -/
theorem incapable_world :
    IncapableUnion (icM 0) 0 3 true false ∧ ¬ (icM 0).Justified true ∧
      (icM 10).Justified true ∧ (icM 10).Justified false ∧
      ¬ Contract.ProtectsExAnte (icM 10) true ∧ Contract.ProtectsExAnte (icM 10) false ∧
      true ∉ Contract.cascadeSuffering (icM 10) ∧ false ∈ Contract.cascadeSuffering (icM 10) := by
  have hP : IncapableUnion (icM 0) 0 3 true false := by
    refine ⟨fun s => ?_, fun s hs => ?_, fun s => ?_, fun s b h0 h3 => ?_⟩
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> norm_num [icW]
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> simp_all [icW, bad]
    · simp [icW]
    · fin_cases b <;> simp_all [icW]
  have hJt : (icM 10).Justified true := by
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l'
    · exact not_superior_mk ⟨id, chooser_id, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, icW]⟩
    · exact Contract.superior_irrefl _
  have hJf : (icM 10).Justified false := by
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨fun x => min x 0, chooser_min 0, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, icW]⟩
  have hPf : Contract.ProtectsExAnte (icM 10) false := protectsExAnte_of_zero fun s b => by simp [icW]
  have hNt : ¬ Contract.ProtectsExAnte (icM 10) true := by
    refine not_protectsExAnte_of_spared (lB := false) (t := 3) (s₀ := ((0 : Fin 3), (0 : Fin 2)))
      (Set.mem_univ _) (by norm_num [icW]) id ?_ fun b => ?_
    · simp only [Contract.expWelfare]
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, icW]
    · simp only [Contract.expSuffering]
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, icW]
  exact ⟨hP, hP.not_justified (by decide) (Set.mem_univ _), hJt, hJf, hNt, hPf,
    not_mem_cascadeSuffering hJf hPf hNt, Contract.mem_cascadeSuffering hJf (Or.inl hPf)⟩

/-! ### Divorce: the transfers premise is needed -/

/-- Spouses 0 (who would leave) and 1. When the independent fact is 0 the union is worth 5 to each and lasts. When it is
1, divorce is efficient (apart 6, together 3). Unilateral exit with compensation (`true`): 0 leaves and makes 1 whole,
(5, 1). Mutual consent (`false`): if 1 is good they agree on terms (7/2, 5/2); if 1 is bad it holds out, (2, 1). -/
noncomputable def dvW : Bool → S → B → ℝ
  | true, s, b => if b = 0 then 5 else if b = 1 then (if s.2 = 1 then 1 else 5) else 0
  | false, s, b => if b = 0 then (if s.2 = 1 then (if s.1 = 1 then 2 else 7 / 2) else 5)
      else if b = 1 then (if s.2 = 1 then (if s.1 = 1 then 1 else 5 / 2) else 5) else 0

/-- The divorce world. -/
noncomputable abbrev dvM : Contract world := mk Bool Set.univ dvW fun _ _ _ => True

/-- **(004.66(a)) `DivorceRules` is consistent, and the transfers premise is needed.** Without transfers both rules are
justified: the utilitarian prefers unilateral exit with compensation, the cautious chooser `min (·, 5/2)` mutual
consent (whose bargained terms favour the spouse who is worse off after a divorce). -/
theorem divorce_world : DivorceRules dvM 0 1 false true ∧ dvM.Justified false ∧ dvM.Justified true := by
  have hD : DivorceRules dvM 0 1 false true := by
    refine ⟨fun s => ?_, ⟨((1 : Fin 3), (1 : Fin 2)), by show bad _ _; decide, by norm_num [dvW]⟩,
      fun s b h0 h1 => ?_⟩
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> norm_num [dvW]
    · fin_cases b <;> simp_all [dvW]
  refine ⟨hD, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨fun x => min x (5 / 2), chooser_min _, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, dvW]⟩
  · cases l'
    · exact not_superior_mk ⟨id, chooser_id, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, dvW]⟩
    · exact Contract.superior_irrefl _

/-! ### Child support: the means premise is needed -/

/-- Parent 0 has 4, the child 3 nothing; under `true` the parent pays the child `t`. -/
noncomputable def spW (t : ℝ) (l : Bool) (_ : S) (b : B) : ℝ :=
  if b = 0 then (if l = true then 4 - t else 4) else if b = 3 then (if l = true then t else 0) else 0

/-- The support world with support `t`. -/
noncomputable abbrev spM (t : ℝ) : Contract world := mk Bool Set.univ (spW t) fun _ _ _ => True

/-- **(004.68) Child support: consistent, and the means premise needed.** Support of 1 out of 4 is superior to none,
so no support is not justified. Support of 5, beyond the parent's means (the parent ends at `-1`, below where the child
started), is not: no support is then justified (the cautious chooser `min (·, 0)` objects to the support). -/
theorem support_world : (spM 1).Superior true false ∧ ¬ (spM 1).Justified false ∧ (spM 5).Justified false := by
  have hS : (spM 1).Superior true false :=
    child_support (p := 0) (c := 3) (t := fun _ => 1) (by decide) (by simp [ch]) (fun s => by simp [spW])
      (fun s => by simp [spW]) (fun _ => by norm_num) (fun s => by norm_num [spW])
      (fun s b h0 h3 => by simp [spW, h0, h3]) ⟨((0 : Fin 3), (0 : Fin 2)), by norm_num, by norm_num [spW]⟩
  refine ⟨hS, fun hj => hj.2 true (Set.mem_univ _) hS, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact not_superior_mk ⟨fun x => min x 0, chooser_min 0, by
      norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, spW]⟩

/-! ### Custody: the stake premise is needed -/

/-- Custody of the child 3: by the child's interest (`true`: child 2, parent 0 gets 2) or by the parent's claim
(`false`: child 1, parent `k`). -/
noncomputable def ctW (k : ℝ) (l : Bool) (_ : S) (b : B) : ℝ :=
  if b = 3 then (if l = true then 2 else 1) else if b = 0 then (if l = true then 2 else k) else 0

/-- The custody world with the parent's value `k` of its claim. -/
noncomputable abbrev ctM (k : ℝ) : Contract world := mk Bool Set.univ (ctW k) fun _ _ _ => True

/-- **(004.69) Custody: consistent, and the stake premise needed.** Where the parent's gain from its claim (1) is no
more than the child's loss (1), custody by the child's interest is superior (`best_interest`). Where the parent's gain
(3) exceeds the child's loss (1), the veil is split: both are justified (the utilitarian sides with the parent, the
cautious chooser `min (·, 2)` with the child). -/
theorem custody_world : (ctM 3).Superior true false ∧ (ctM 5).Justified true ∧ (ctM 5).Justified false := by
  refine ⟨best_interest (p := 0) (c := 3) (by decide) (by simp [ch]) (fun s => by norm_num [ctW])
    (fun s => by norm_num [ctW]) (fun s => by norm_num [ctW]) (fun s b h0 h3 => by simp [ctW, h0, h3])
    ⟨((0 : Fin 3), (0 : Fin 2)), by norm_num [ctW], by norm_num [ctW]⟩,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact not_superior_mk ⟨fun x => min x 2, chooser_min 2, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, ctW]⟩
    · exact Contract.superior_irrefl _
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨id, chooser_id, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, ctW]⟩

/-! ### Guardians checked on evidence -/

/-- The laws of the guardian world: no check, intervention on evidence of harm, intervention without evidence. -/
inductive GLaw
  | none
  | evidence
  | blanket
  deriving DecidableEq

/-- Guardian 0 of the child 3. Unchecked, a bad guardian (states `(0, _)`) harms the child (`-2`); otherwise the bond
gives each 1. On evidence, a court intervenes exactly when the guardian harms. Without evidence it removes the child in
the other states too, costing child and good guardian the bond. -/
noncomputable def gW : GLaw → S → B → ℝ
  | .none, s, b => if b = 3 then (if s.1 = 0 then -2 else 1) else if b = 0 then 1 else 0
  | .evidence, _, b => if b = 3 then 1 else if b = 0 then 1 else 0
  | .blanket, s, b => if b = 3 ∨ b = 0 then (if s.1 = 0 then 1 else 0) else 0

/-- The guardian world. -/
noncomputable abbrev gM : Contract world := mk GLaw Set.univ gW fun _ _ _ => True

/-- **(004.69, 004.71) Checks on guardians: consistent, and the evidence requirement needed.** Intervention on
evidence is superior to none and better for some and worse for none than intervention without evidence; it is the
justified law. Intervention without evidence, which costs good guardians and their wards the bond (the premise's
`others` fails), is not superior even to no check: the utilitarian prefers no check to it. -/
theorem guardian_world : GuardianCheck gM 0 3 .none .evidence ∧ ¬ gM.Justified .none ∧ ¬ gM.Justified .blanket ∧
    gM.Justified .evidence ∧ ¬ gM.Superior .blanket .none := by
  have hG : GuardianCheck gM 0 3 .none .evidence := by
    refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> norm_num [gW]
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> simp_all [gW, bad] <;> norm_num
    · fin_cases c <;> simp_all [gW]
  have hS := hG.superior (by decide)
  have hle : ∀ s b, gM.welfare .blanket s b ≤ gM.welfare .evidence s b := by
    rintro ⟨i, j⟩ b
    fin_cases i <;> fin_cases j <;> fin_cases b <;> norm_num [gW]
  have hlt : ∃ s b, gM.welfare .blanket s b < gM.welfare .evidence s b :=
    ⟨((1 : Fin 3), (0 : Fin 2)), 3, by norm_num [gW]⟩
  refine ⟨hG, hG.not_justified (by decide) (Set.mem_univ _),
    Contract.not_justified_of_better (Set.mem_univ _) hle hlt, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    not_superior_mk ⟨id, chooser_id, by
      norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, gW]⟩⟩
  cases l'
  · exact Contract.superior_asymm hS
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_le hle

/-! ### Capacity: voidable, not void and not binding -/

/-- The laws of the capacity world: contracts of a being without capacity binding, voidable at its guardian's choice,
or void. -/
inductive CLaw
  | enforce
  | voidable
  | void
  deriving DecidableEq

/-- The adult 0 contracts with the child 3. When 0 is bad (states `(0, _)`) it exploits the child: bound, the child
ends at `-2` and 0 at 1 (a transfer that loses 1); voidable, the guardian avoids it. When 0 is good and the fact is 1,
the contract is good for both (1 each) and is kept. Void, nothing is traded. -/
noncomputable def cW : CLaw → S → B → ℝ
  | .enforce, s, b => if s.1 = 0 then (if b = 0 then 1 else if b = 3 then -2 else 0)
      else if s.2 = 1 ∧ (b = 0 ∨ b = 3) then 1 else 0
  | .voidable, s, b => if s.1 ≠ 0 ∧ s.2 = 1 ∧ (b = 0 ∨ b = 3) then 1 else 0
  | .void, _, _ => 0

/-- The capacity world. -/
noncomputable abbrev cM : Contract world := mk CLaw Set.univ cW fun _ _ _ => True

/-- **(004.02(a)) Voidability: consistent.** Voidness and binding the being are not justified; voidability is. -/
theorem capacity_world : Contracts.ConsentDefect cM 0 3 .enforce .voidable ∧ ¬ cM.Justified .void ∧
    ¬ cM.Justified .enforce ∧ cM.Justified .voidable := by
  have hD : Contracts.ConsentDefect cM 0 3 .enforce .voidable := by
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s b h0 h3 => ?_⟩
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> simp_all [cW, bad]
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> simp_all [cW, bad]
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> simp_all [cW, bad]
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> fin_cases b <;> simp_all [cW]
  have hloss : ∀ s, cM.bad s 0 → cM.welfare .enforce s 0 + cM.welfare .enforce s 3 <
      cM.welfare .voidable s 0 + cM.welfare .voidable s 3 := by
    rintro ⟨i, j⟩ hs
    fin_cases i <;> fin_cases j <;> simp_all [cW, bad]
  have hP : cM.ParetoBetter .voidable .void := by
    refine ⟨fun s b => ?_, ⟨((1 : Fin 3), (1 : Fin 2)), 0, by norm_num [cW]⟩⟩
    obtain ⟨i, j⟩ := s
    fin_cases i <;> fin_cases j <;> fin_cases b <;> norm_num [cW]
  have hch : cM.chance 0 = cM.chance 3 := by simp [ch]
  have hx : world.actor 0 := by decide
  obtain ⟨h1, h2⟩ := voidable_not_void_not_binding hP hD (by decide) hch hx hloss (Set.mem_univ _)
  refine ⟨hD, h1, h2, Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_asymm (hD.superior (by decide) hch hx hloss)
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_le hP.1

/-! ### Divorce with transfers: consistency with bite -/

/-- The divorce world with payments: a law is a divorce rule and a payment `τ s` from spouse 1 to spouse 0 in each
state (the terms of exit, or insurance). -/
noncomputable def dvTW (l : Bool × (S → ℝ)) (s : S) (b : B) : ℝ :=
  dvW l.1 s b + (if b = 0 then l.2 s else if b = 1 then -l.2 s else 0)

/-- The divorce world with transfers. -/
noncomputable abbrev dvTM : Contract world := mk (Bool × (S → ℝ)) Set.univ dvTW fun _ _ _ => True

/-- **(004.66(a)) With transfers between the spouses, mutual consent is rejected (every chooser).** In the divorce world
with payments the one transfers premise holds for the pair and `DivorceRules` holds, so mutual consent is not justified:
the premises of `DivorceRules.not_justified` are jointly consistent, with bite. -/
theorem divorce_transfers_world : Contract.Transfers dvTM {0, 1} ∧ DivorceRules dvTM 0 1 (false, 0) (true, 0) ∧
    ¬ dvTM.Justified (false, 0) := by
  have hT : Contract.Transfers dvTM {0, 1} := by
    intro l' _ τ hτ
    refine ⟨(l'.1, fun s => l'.2 s + τ s 0), Set.mem_univ _, fun s b => ?_⟩
    have h1 : τ s 1 = -τ s 0 := by
      have := hτ s
      rw [Finset.sum_pair (by decide : (0 : B) ≠ 1)] at this
      linarith
    fin_cases b <;> simp [dvTW, h1] <;> ring
  have hD : DivorceRules dvTM 0 1 (false, 0) (true, 0) := by
    refine ⟨fun s => ?_, ⟨((1 : Fin 3), (1 : Fin 2)), by show bad _ _; decide, by norm_num [dvTW, dvW]⟩,
      fun s b h0 h1 => ?_⟩
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> norm_num [dvTW, dvW]
    · fin_cases b <;> simp_all [dvTW, dvW]
  exact ⟨hT, hD, hD.not_justified (by decide) hT (Set.mem_univ _)⟩

/-! ### Exit from a union cannot be barred -/

/-- What staying costs the bound partner 0: `9/2` when its partner 1 is the bad actor and abuses it, `1` otherwise. -/
noncomputable def bCost (s : S) : ℝ := if s.1 = 1 then 9 / 2 else 1

/-- Partner 0 bound itself to a union with 1, which is worth 4 to 1 and for which 0 was paid 3 in kind. Exit barred
(`false`): 0 stays, at `3 - cost`, and 1 gets 1. Exit with compensation (`true`): 0 leaves when staying costs more than
4, paying 1 the 4 it loses (`Contracts.sellerWelfare`, `Contracts.buyerPay`). -/
noncomputable def bW : Bool → S → B → ℝ
  | false, s, b => if b = 0 then 3 - bCost s else if b = 1 then 1 else 0
  | true, s, b => if b = 0 then Contracts.sellerWelfare 3 (bCost s) 4 true (decide (bCost s ≤ 4))
      else if b = 1 then Contracts.buyerPay 4 3 4 true (decide (bCost s ≤ 4)) else 0

/-- Under the bar, partner 0 lacks its one liberty (to leave). -/
def bFree (l : Bool) (b : B) (_ : Unit) : Prop := l = true ∨ b ≠ 0

/-- Under the bar, 0 lacks the liberty by its own agreement, and the surrender cannot be undone. -/
def bBy (l : Bool) (b : B) (_ : Unit) : Prop := l = false ∧ b = 0

/-- The barred-exit world. -/
noncomputable abbrev bM : Contract world := mk Bool Set.univ bW bFree

/-- **(004.66(d)) No barred exit: consistent in a world where bad actors are a minority.** The union is a
`Contracts.Surrender`; barring exit is not justified (every chooser), breaks the rule against enforced irreversible
surrender, and exit with compensation meets it. -/
theorem barred_world : Contracts.Surrender bM 1 0 4 3 bCost () false true ∧ ¬ bM.Justified false ∧
    ¬ Contract.NoSurrenderEnforced bM bBy bBy false ∧ Contract.NoSurrenderEnforced bM bBy bBy true := by
  have hS : Contracts.Surrender bM 1 0 4 3 bCost () false true := by
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s b h1 h0 => ?_, ?_, Or.inl rfl,
      fun b w _ => Or.inl rfl⟩
    · simp [bW]
    · norm_num [bW]
    · simp [bW]
    · simp [bW]
    · fin_cases b <;> simp_all [bW]
    · simp [bFree]
  have hbad : ∀ s, bM.bad s 1 → 4 < bCost s := by
    rintro ⟨i, j⟩ hs
    fin_cases i <;> fin_cases j <;> simp [bad] at hs <;> norm_num [bCost]
  obtain ⟨h1, h2, h3, -⟩ := no_barred_exit (bySurrender := bBy) (irreversible := bBy) hS (by decide) (by decide)
    hbad (Set.mem_univ _) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun b w hb => absurd hb.1 (by decide))
  exact ⟨hS, h1, h2, h3⟩

/-! ### Adoption, supported decision, and the guardianship of an AI -/

/-- The AI 2 adopts the child 3 (`true`), or AIs are not eligible (`false`). Placed, each gains 1. -/
noncomputable def adW (l : Bool) (_ : S) (b : B) : ℝ := if l = true ∧ (b = 2 ∨ b = 3) then 1 else 0

/-- The adoption world. -/
noncomputable abbrev adM : Contract world := mk Bool Set.univ adW fun _ _ _ => True

/-- Substituted decision (`false`) or supported decision (`true`) for the adult 1, who can decide with help: its own
choice gives it 2, the guardian's 1; nobody else is affected. -/
noncomputable def suW (l : Bool) (_ : S) (b : B) : ℝ := if b = 1 then (if l = true then 2 else 1) else 0

/-- The supported-decision world. -/
noncomputable abbrev suM : Contract world := mk Bool Set.univ suW fun _ _ _ => True

/-- The developer 0 owns the AI 2 in training (`false`: the developer takes 1 of the AI's 2, ending at 4, the AI at 1)
or is its guardian under fiduciary duties (`true`: 3 and 2). -/
noncomputable def aiW (l : Bool) (_ : S) (b : B) : ℝ :=
  if b = 0 then (if l = true then 3 else 4) else if b = 2 then (if l = true then 2 else 1) else 0

/-- The AI-guardianship world. -/
noncomputable abbrev aiM : Contract world := mk Bool Set.univ aiW fun _ _ _ => True

/-- **(004.70, 004.71) Adoption, supported decision and the guardianship of an AI: consistent.** Barring an AI from
adopting a child it would care for is a bar on a harmless placement, and is not justified (eligibility by capacity,
not kind). Substituted decision, where supported decision reaches the same protection, is not justified. Fiduciary
guardianship of an AI in training is superior to its ownership. -/
theorem guardianship_world : Harmless adM (noDisapproval adM) {2, 3} false true ∧ ¬ adM.Justified false ∧
    ¬ suM.Justified false ∧ aiM.Superior true false := by
  have hA : Harmless adM (noDisapproval adM) {2, 3} false true := by
    refine ⟨fun s b hb => ?_, ⟨((0 : Fin 3), (0 : Fin 2)), 2, by simp, by simp [adW]⟩, fun s c hc => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> simp [adW]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      show adW false s c - adW true s c ≤ 0 - 0
      fin_cases c <;> simp_all [adW]
  have hS := supported_decision (C := suM) (lB := false) (lS := true) (y := 1) (fun s => by norm_num [suW])
    ⟨((0 : Fin 3), (0 : Fin 2)), by norm_num [suW]⟩ (fun s c hc => by simp [suW, hc])
  refine ⟨hA, hA.not_justified (Set.mem_univ _), hS.not_justified (Set.mem_univ _), ?_⟩
  exact fiduciary_not_owner (o := 0) (a := 2) (t := fun _ => 1) (by decide) (by simp [ch])
    (fun s => by norm_num [aiW]) (fun s => by norm_num [aiW]) (fun _ => by norm_num) (fun s => by norm_num [aiW])
    (fun s b h0 h2 => by simp [aiW, h0, h2]) ⟨((0 : Fin 3), (0 : Fin 2)), by norm_num, by norm_num [aiW]⟩

/-! ### Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias B := Worlds.Small.B
@[deprecated (since := "2026-12-11")] alias S := Worlds.Small.S
@[deprecated (since := "2026-12-11")] alias kindF := Worlds.Small.kindF
@[deprecated (since := "2026-12-11")] alias subF := Worlds.Small.subF
@[deprecated (since := "2026-12-11")] alias world := Worlds.Small.world
@[deprecated (since := "2026-12-11")] alias bad := Worlds.Small.bad
@[deprecated (since := "2026-12-11")] alias ch := Worlds.Small.ch
@[deprecated (since := "2026-12-11")] alias mk := Worlds.Small.mk
@[deprecated (since := "2026-12-11")] alias badMinority_mk := Worlds.Small.badMinority_mk
@[deprecated (since := "2026-12-11")] alias upto_all := Worlds.Small.upto_all
@[deprecated (since := "2026-12-11")] alias V := Worlds.Small.V
@[deprecated (since := "2026-12-11")] alias value_mk := Worlds.Small.value_mk
@[deprecated (since := "2026-12-11")] alias not_superior_mk := Worlds.Small.not_superior_mk

end Small

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias prefers_of_progressive := Contract.prefers_of_progressive
@[deprecated (since := "2026-12-11")] alias superior_of_progressive := Contract.superior_of_progressive
@[deprecated (since := "2026-12-11")] alias transfer_superior := Contract.transfer_superior
@[deprecated (since := "2026-12-11")] alias not_justified_of_pairTotal := Contract.not_justified_of_pairTotal
@[deprecated (since := "2026-12-11")] alias not_superior_of_pairTotal := Contract.not_superior_of_pairTotal
@[deprecated (since := "2026-12-11")] alias noDisapproval := Contract.noDisapproval
@[deprecated (since := "2026-12-11")] alias protectsExAnte_of_zero := Contract.protectsExAnte_of_zero
@[deprecated (since := "2026-12-11")] alias not_protectsExAnte_of_spared := Contract.not_protectsExAnte_of_spared
@[deprecated (since := "2026-12-11")] alias not_mem_cascadeSuffering := Contract.not_mem_cascadeSuffering
@[deprecated (since := "2026-12-11")] alias not_mem_cascade := Contract.not_mem_cascade
@[deprecated (since := "2026-12-11")] alias Harmless := Contract.Harmless
@[deprecated (since := "2026-12-11")] alias Harmless.le := Contract.Harmless.le
@[deprecated (since := "2026-12-11")] alias Harmless.paretoBetter := Contract.Harmless.paretoBetter
@[deprecated (since := "2026-12-11")] alias Harmless.not_justified := Contract.Harmless.not_justified
@[deprecated (since := "2026-12-11")] alias Harmless.not_weighedFreedomStrict := Contract.Harmless.not_weighedFreedomStrict

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias GuardianCheck := Contract.GuardianCheck
@[deprecated (since := "2026-12-11")] alias GuardianCheck.superior := Contract.GuardianCheck.superior
@[deprecated (since := "2026-12-11")] alias GuardianCheck.not_justified := Contract.GuardianCheck.not_justified

end Lex.Family
