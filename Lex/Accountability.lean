/-
Lex.Accountability: how office-holders are held to account: elections, terms, removal, and emergency powers.
Groundwork for the constitutional chapter.

From the one normative axiom (`Contract.Justified`), with premise G (every actor, office-holders included, is bad
with the same chance `p`, and nobody can tell which ex ante) and premise I (actors follow their self-interest), this
module derives four institutions of accountability. Behind the veil one may be the office-holder or one of those it
governs; a bad actor's welfare counts, its malice does not (the core's `malice` and `payoff_act`). "Every chooser"
means every increasing concave valuation (Rawls and Harsanyi at once); where a result holds for fewer, it says so.
It imports `Lex.Axioms` and `Lex.Worlds` (the `humans` world and the model builder `build`, shared with
`Lex.DueProcess`); `gain_loss` and the `delta` tools are the core's. The result of `Lex.Checks` (a check is
worth it iff `p(1-p)H > c`) and of `Lex.DueProcess` (the posterior threshold of a standard of proof) are restated here.

**(a) Retrospective voting (Ferejohn 1986, Barro 1973).**
- In the contract, every chooser. Premise `Retention` (G and I made concrete in an arbitrary contract): an
  office-holder (an actor, self-interested in every state) takes up to `X` from those it governs (`gov`); under
  `elect` it is re-elected iff it takes at most `ρ`, under `life` it keeps the office whatever it does; the office is
  worth `V` to it, a bad holder gains `μ` per unit from the harm itself (malice), each governed being loses `h` per
  unit. Derived: with no re-election to win, the holder takes all, good or bad (`take_life`: the last-period problem,
  which is also the last term under a term limit); under a standard even a bad holder meets, `(1 + μ)(X - ρ) < V`,
  it takes exactly `ρ` (`take_elect`); then elections are superior to appointment for life and life tenure is not
  justified (`Retention.elect_superior`, `Retention.life_not_justified`), when taking is wasteful behind the veil
  (`χ_o < h χ_G`) and the disciplined holder stays at least as well off as those it governs
  (`g₀ - h ρ ≤ w₀ + ρ + V`). A standard nobody meets is worse than none: life tenure is then superior, every chooser
  (`Retention.life_superior_of_weak`).
- In the clean one-term model, the governed's welfare (as asked). The official's best response is to meet the
  standard iff meeting it costs less than the office is worth (`resp`, `resp_best`). For every standard the
  governed's expected loss is at least the smaller of two (`loss_ge`): the strict standard `τ = V` (performance
  terms; take `ρ = X - V`), which the good official meets and the bad one does not (`loss_strict`:
  `X - (1 - p) V`), and the lenient standard `τ = V/(1+μ)`, which both meet (`loss_lenient`: `X - V/(1+μ)`). The
  lenient one is optimal iff `p ≥ μ/(1+μ)` (`lenient_iff`). With no malice (`μ = 0`) both are Ferejohn's `τ = V`
  (`ferejohn`). Elections beat life tenure (where every official takes all, `X`) for the governed by at least
  `V/(1+μ)` per term (`elections_beat_life_loss`).

**(b) Term limits.** In the contract, the last-period problem (`take_life`). In a clean renewal model (utilitarian:
the long-run expected take per term, which is what the governed lose and, when taking is wasteful and the office's
value passes between holders of equal standing, what the utilitarian chooser ranks by; that equivalence is argued
here, not formalized): a bad official needs `m` terms to entrench and then takes all; every final term takes all.
The take per term is `ρ + (X - ρ) · excess` (`termTake_eq`). A limit of `m + 1` terms is optimal when
`p (m + 1) ≥ 1` (`limit_best`, strictly `limit_strict`); otherwise serving out the natural tenure `N` is
(`no_limit_best`, strictly `no_limit_strict`); with `N > m + 1`, the limit beats no limit iff `p > 1/(m + 1)`
(`limit_iff`). The optimal limit is the longest tenure a bad official cannot exploit beyond its final term.

**(c) Removal and recall.** In the contract, every chooser. Premise `Removal`: a removing body sees evidence `ev s`;
the law `law r` removes the holder on the evidence in `r`; removal costs the holder `L` (its welfare counts, guilty
or not); a bad holder left in office harms each governed being by `H`. Derived: removing on `e` gains for the
utilitarian iff the posterior chance of badness exceeds `t* = χ_o L / (χ_G H)` (`Removal.net_eq`,
`Removal.net_pos_iff`: `Lex.DueProcess`'s threshold, here far below a criminal standard because the governed are many
and an office's harm is large); if the governed harmed are no better off than a removed holder (`g ≤ w - L`), every
chooser weakly prefers adding such evidence to the rule (`Removal.add_superior`), a justified rule removes on all of
it (`Removal.justified_removes`), and never removing is not justified (`Removal.keep_not_justified`): a removal
procedure lowers expected harm. Checks on removal (`check_gain`, `check_worth_iff`, restated from `Lex.Checks`): a
second, independent body (accusation by one, trial by another) is worth it iff `p(1-p)·(harm of a wrongful or
malicious removal) > c`.

**(d) Emergency powers.** In a clean model (expected value, utilitarian): powers held for `D` are worth
`A D - K D²/2`, with `A = (1-p) B - p a` (initial use by a good official, `B`, against initial abuse by a bad one,
`a`) and `K = (1-p) β + p α` (the benefit decays at `β`, the abuse grows at `α`). The optimal sunset is
`D* = A/K` (`sunset_optimal`); every other duration, unlimited powers included, is strictly worse
(`sunset_strict`); powers held beyond `2 D*` do net harm (`too_long_harmful`); there should be none at all iff
`p a ≥ (1-p) B` (`sunset_pos_iff`); `D*` falls as `p` rises (`sunset_antitone`). Renewal: a self-interested holder
always renews, so a sunset it can renew itself is none (I); requiring `j` independent concurrences leaves an abusive
renewal the chance `p^(j+1)`, and one more is worth it iff `c < p^(j+1)(1-p)H` (`renew_step`), a condition that
is harder to meet as `j` grows (`renew_marginal_anti`): renewal by another office iff `p(1-p)H > c` (`renew_by_other_iff`,
`Lex.Checks`'s condition), and more independent concurrences (a supermajority of independent bodies) while the
condition holds. Judicial review of each emergency measure is the same check.

**(e) Each premise needed, and consistent.** Models, every axiom of `Lex.Axioms` holding in each:
- consistent: A1 (`A1_consistent`: `Retention` holds, elections are justified and superior, life tenure is not);
  R1 (`R1_consistent`: `Removal` holds, `net true = 17 > 0`, the rule "remove on the incriminating evidence" is
  justified and every justified rule contains it).
- (a) needed: the holder ending no worse off than the governed (A2, `A2_life_justified`: life tenure justified, the
  chooser `min (·) (-15/2)` prefers it; for such offices (a) holds for utilitarian choosers only); taking being
  wasteful (A3, `A3_life_justified`); the incentive condition (A4, `A4_elect_not_justified`). G: with `p = 0` the
  strict standard suffices (`no_bad_strict`), with `μ = 0` there is one standard (`ferejohn`).
- (b) needed: G (`no_bad_no_limit`: with `p = 0`, no limit is strictly best); I (`noI_limit_free`,
  `noI_long_costly`: without the last-period problem a limit of `m` terms costs nothing, and the trade-off is gone).
- (c) needed: G (R2, `R2_keep_justified`: if bad holders do no harm, never removing is justified); `g ≤ w - L` (R3,
  `R3_keep_justified`: the utilitarian gains from removal, the chooser `min (·) (-5)` does not, never removing is
  justified; for such offices (c) holds for utilitarian choosers only).
- (d) needed: G (`no_bad_sunset`: with `p = 0` the sunset is just the end of the emergency's usefulness, `B/β`);
  I (a holder that gave powers up when they stopped helping would need no sunset; `renewLoss` at `j = 0`).
- "No self-interest" cannot be a model of the core: I2 (`mostly_selfish`) makes every actor selfish with chance above
  one half, and `Retention` asks for it in every state. "No bad actors" cannot either (G1, G2); the models use
  harmless bad holders (`H = 0`) instead, as `Lex.Checks` did.

**What is not derivable.** The numbers. The veil fixes the form of each institution (a standard set by what
re-election is worth; a limit at `m + 1` terms or none; a posterior threshold for removal; a sunset `D*`; renewal by
other offices), and each number depends on empirical parameters (`p`, `μ`, `V`, `m`, `B`, `β`, `a`, `α`, `c`) that
the veil does not supply. Nor does it settle (a) and (c) for every chooser where the office-holder would end worse
off than those it governs (A2, R3: there only the utilitarian result holds and both laws are justified), nor (b) and
(d) for every chooser (proved for the utilitarian chooser in clean models).

**Suggested priority rule: below the veil, as a tie-break** (as in `Lex.Checks` and `Lex.DueProcess`). Among
justified laws, prefer the one the utilitarian chooser ranks first: elections over life tenure, the removal threshold
`t*`, the sunset `D*`, the limit `m + 1` when `p (m + 1) > 1`. It never overrides the veil, and it settles exactly
the cases the veil leaves open (A2, R3).

**How each result should appear in the constitution.**
1. Elections: every office with discretion over others is held for a fixed term and renewed only by election, never by
   appointment for life (`Retention.elect_superior`); the holder's performance is reported so that it can be judged;
   the office is worth enough to its holder that meeting the standard pays (`A4`); the standard is `τ = V` where bad
   officials are rare, `τ = V/(1+μ)` where common (`lenient_iff`).
2. Term limits: a limit of `m + 1` terms, where `m` is how long an incumbent needs to entrench, adopted iff
   `p > 1/(m + 1)` (`limit_iff`); otherwise none.
3. Removal: impeachment of officials and recall by the governed, on evidence; the standard of proof is the posterior
   threshold `t* = χ_o L/(χ_G H)`, lower than the criminal one because removal is not punishment
   (`Removal.net_pos_iff`); accusation and judgment by two independent bodies when `p(1-p)·(harm of a wrongful
   removal) > c` (`check_worth_iff`).
4. Emergency powers: declared for at most `D*` and lapsing automatically (`sunset_optimal`); none if
   `p a ≥ (1-p) B`; never renewed by their holder; renewed only by another office, and by further independent
   concurrences while `p^(j+1)(1-p)H > c` (`renew_step`); every emergency measure open to judicial review.
-/
import Lex.Axioms
import Lex.Worlds

open Finset

namespace Lex.Accountability

open Classical

open Contract (gain_loss superior_irrefl not_superior_of_lt superior_asymm delta value_sub_eq_delta
  eventually_value_sub prefers_of_delta superior_of_delta not_superior_of_delta delta_swap)

open Worlds (humans upto_humans fin2_ne_succ fin2_succ_ne build)

/-! ## 1. Tools -/

section Tools

variable {W : World} {C : Contract W}

/-! Moved to the core: `Contract.gain_loss`, `Contract.superior_irrefl`,
`Contract.not_superior_of_lt`, `Contract.superior_asymm`, and the differences between laws that differ on a finite set,
`Contract.delta`, `Contract.value_sub_eq_delta` (was `value_sub_eq`), `Contract.eventually_value_sub`,
`Contract.prefers_of_delta`, `Contract.superior_of_delta`, `Contract.not_superior_of_delta`, `Contract.delta_swap`. -/

/-- `delta` over an office-holder `o` and those it governs, `G`. -/
theorem delta_insert {o : W.Being} {G : Finset W.Being} (ho : o ∉ G) (φ : ℝ → ℝ) (l l' : C.Law) :
    delta C (insert o G) φ l l' = ∑ s ∈ C.states, C.prob s *
      (C.chance o * (φ (C.welfare l s o) - φ (C.welfare l' s o)) +
        ∑ b ∈ G, C.chance b * (φ (C.welfare l s b) - φ (C.welfare l' s b))) := by
  unfold delta
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_insert ho, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun b _ => by ring

/-- A state exists: the holder of an office is an actor, so by G2 it is bad in some state. -/
theorem states_nonempty {o : W.Being} (ho : W.actor o) : C.states.Nonempty := by
  obtain ⟨⟨s, -⟩, -⟩ := C.bad_possible o ho
  exact ⟨s, C.mem_states s⟩

end Tools

/-! ## 2. (a) Retrospective voting -/

/-! ### 2.1 The clean model: one term, a retention standard, two types -/

section Voting

/-- **An official's best response to a retention standard**, with the tie broken toward compliance. The official
takes `t ≤ X` from those it governs (rents, shirking, abuse); it is re-elected iff it takes at most `ρ`, and
re-election is worth `V` to it. Its weight `m` is `1` if it is good and `1 + μ` if it is bad (a bad official also
gains `μ` per unit from the harm itself: its malice). It complies, taking exactly `ρ`, iff complying costs it no more
than re-election is worth, `m (X - ρ) ≤ V`; otherwise it takes all. -/
noncomputable def resp (m X V ρ : ℝ) : ℝ := if m * (X - ρ) ≤ V then ρ else X

/-- **`resp` is a best response** (premise I): no take `t ≤ X` gives the official a higher payoff. -/
theorem resp_best {m X V ρ t : ℝ} (hm : 0 < m) (htX : t ≤ X) :
    m * t + (if t ≤ ρ then V else 0) ≤ m * resp m X V ρ + (if resp m X V ρ ≤ ρ then V else 0) := by
  have k := mul_le_mul_of_nonneg_left htX hm.le
  unfold resp
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> nlinarith

/-- **The governed's expected loss** (per unit of harm) under the standard `ρ`: the official is bad with chance `p`
(premise G: the same chance for every actor, and no way to tell ex ante), and each type responds by `resp`. -/
noncomputable def loss (p μ X V ρ : ℝ) : ℝ := (1 - p) * resp 1 X V ρ + p * resp (1 + μ) X V ρ

/-- **The lenient standard** `ρ_b = X - V/(1+μ)` (in performance terms, demand `τ = V/(1+μ)`): both types meet it,
so the governed lose `ρ_b`. -/
theorem loss_lenient {p μ X V : ℝ} (hμ : 0 ≤ μ) (hV : 0 ≤ V) :
    loss p μ X V (X - V / (1 + μ)) = X - V / (1 + μ) := by
  have h1 : 0 < 1 + μ := by linarith
  have hg : 1 * (X - (X - V / (1 + μ))) ≤ V := by
    rw [one_mul, sub_sub_cancel]
    exact div_le_self hV (by linarith)
  have hb : (1 + μ) * (X - (X - V / (1 + μ))) ≤ V := by
    rw [sub_sub_cancel, mul_div_cancel₀ _ h1.ne']
  unfold loss resp
  rw [ite_eq_left hg, ite_eq_left hb]
  ring

/-- **The strict standard** `ρ_g = X - V` (in performance terms, demand `τ = V`, Ferejohn's): the good official meets
it and the bad one (with `μ > 0`) does not, so the governed lose `(1 - p)(X - V) + p X = X - (1 - p) V`. -/
theorem loss_strict {p μ X V : ℝ} (hμ : 0 < μ) (hV : 0 < V) :
    loss p μ X V (X - V) = X - (1 - p) * V := by
  have hg : 1 * (X - (X - V)) ≤ V := by rw [one_mul, sub_sub_cancel]
  have hb : ¬ (1 + μ) * (X - (X - V)) ≤ V := by
    rw [sub_sub_cancel]
    nlinarith
  unfold loss resp
  rw [ite_eq_left hg, ite_eq_right hb]
  ring

/-- **The governed's optimal standard (Ferejohn 1986 with bad actors).** For every standard `ρ ≤ X`, the governed's
expected loss is at least the smaller of the losses under the strict standard (`X - (1 - p) V`) and the lenient one
(`X - V/(1+μ)`). So one of the two is optimal: demand exactly what re-election is worth to the good official (`τ = V`)
and let the bad one take all and be removed, or demand what it is worth to the bad one (`τ = V/(1+μ)`) and keep
both. -/
theorem loss_ge {p μ X V ρ : ℝ} (hp1 : p ≤ 1) (hμ : 0 ≤ μ) (hV : 0 ≤ V) (hρX : ρ ≤ X) :
    min (X - (1 - p) * V) (X - V / (1 + μ)) ≤ loss p μ X V ρ := by
  have h1 : 0 < 1 + μ := by linarith
  unfold loss resp
  split_ifs with hg hb hb
  · -- both comply
    apply min_le_of_right_le
    have : X - ρ ≤ V / (1 + μ) := by
      rw [le_div_iff₀ h1]
      linarith
    linarith
  · -- only the good official complies
    apply min_le_of_left_le
    nlinarith
  · -- impossible: the bad one complies and the good one does not
    exfalso
    nlinarith
  · -- neither complies
    apply min_le_of_left_le
    nlinarith

/-- **Which standard is optimal.** The governed's loss under the lenient standard, `X - V/(1+μ)`, is at most their
loss under the strict one, `X - (1 - p) V` (`loss_strict`), iff `μ ≤ p (1 + μ)`, i.e. iff the chance that the official is bad is at least `μ/(1+μ)`: when bad officials are common
(or gain little from malice), discipline them all; when they are rare, demand more and let the bad ones go. -/
theorem lenient_iff {p μ X V : ℝ} (hμ : 0 ≤ μ) (hV : 0 < V) :
    X - V / (1 + μ) ≤ X - (1 - p) * V ↔ μ ≤ p * (1 + μ) := by
  have h1 : 0 < 1 + μ := by linarith
  rw [sub_le_sub_iff_left, le_div_iff₀ h1]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- **Elections beat appointment for life, for the governed.** For life (no re-election) every official takes all
(`X`), whatever its type; under the better of the two standards the governed lose at most `X - V/(1+μ)`, strictly
less, as long as re-election is worth something (`V > 0`). -/
theorem elections_beat_life_loss {p μ X V : ℝ} (hμ : 0 ≤ μ) (hV : 0 < V) :
    min (X - (1 - p) * V) (X - V / (1 + μ)) ≤ X - V / (1 + μ) ∧ X - V / (1 + μ) < X := by
  have : 0 < V / (1 + μ) := div_pos hV (by linarith)
  exact ⟨min_le_right _ _, by linarith⟩

/-- **No malice: Ferejohn's simple standard.** If bad officials gain nothing from the harm itself (`μ = 0`), the two
standards coincide: demand exactly what re-election is worth, `τ = V`, and every official meets it. -/
theorem ferejohn {p X V : ℝ} (hV : 0 ≤ V) : loss p 0 X V (X - V) = X - V := by
  have := loss_lenient (p := p) (X := X) le_rfl hV
  simpa using this

/-- **No bad officials: the strict standard suffices** (premise G needed for the trade-off). With `p = 0` the strict
standard is optimal: the loss under any standard is at least `X - V`. -/
theorem no_bad_strict {μ X V ρ : ℝ} (hμ : 0 ≤ μ) (hV : 0 ≤ V) (hρX : ρ ≤ X) : X - V ≤ loss 0 μ X V ρ := by
  have h := loss_ge (p := 0) zero_le_one hμ hV hρX
  have : V / (1 + μ) ≤ V := div_le_self hV (by linarith)
  rw [min_eq_left (by linarith)] at h
  linarith

end Voting

/-! ### 2.2 The contract: elections against appointment for life, for every chooser -/

section Retention

variable {W : World} {C : Contract W}

/-- From a best response against taking all: the official takes all. -/
theorem grab_of_best {m X t c : ℝ} (hm : 0 < m) (htX : t ≤ X) (h : c + m * X ≤ c + m * t) : t = X := by
  have : X ≤ t := le_of_mul_le_mul_left (by linarith) hm
  linarith

/-- From a best response against complying, when complying is worth it: the official complies. -/
theorem comply_of_best {m M X ρ V t : ℝ} (hm : 0 < m) (hmM : m ≤ M) (htX : t ≤ X) (hV : M * (X - ρ) < V)
    (h : m * ρ + V ≤ m * t + (if t ≤ ρ then V else 0)) : t = ρ := by
  split_ifs at h with htρ
  · have : ρ ≤ t := le_of_mul_le_mul_left (by linarith) hm
    linarith
  · exfalso
    have hρX : ρ < X := lt_of_lt_of_le (not_le.1 htρ) htX
    have h1 : m * t ≤ m * X := mul_le_mul_of_nonneg_left htX hm.le
    have h2 : m * (X - ρ) ≤ M * (X - ρ) := mul_le_mul_of_nonneg_right hmM (by linarith)
    nlinarith

/-- From a best response against taking all, when complying is not worth it: the official takes all. -/
theorem defect_of_best {m X ρ V t : ℝ} (hm : 0 < m) (htX : t ≤ X) (hV : V < m * (X - ρ))
    (h : m * X ≤ m * t + (if t ≤ ρ then V else 0)) : t = X := by
  split_ifs at h with htρ
  · exfalso
    have : m * t ≤ m * ρ := mul_le_mul_of_nonneg_left htρ hm.le
    nlinarith
  · exact grab_of_best hm htX (c := 0) (by linarith)

open Classical in
/-- **The premise of (a): an office under retrospective voting** (Ferejohn 1986, Barro 1973), made concrete in an
arbitrary contract. The office-holder is an actor (so by G it may be bad, with the same chance as every actor) that
follows its self-interest in every state (I). It acts on the beings `gov`. Under the law `elect` it is re-elected iff
it takes at most `ρ` from them; under `life` it keeps the office whatever it does (appointment for life, or equally a
last term with no re-election: the last-period problem). An action takes `take l a ≤ X`; complying and taking all are
possible. The holder's payoff (`payoffIf`) is a base `w₀`, plus what it takes, plus a bad holder's malice `μ` per
unit taken, plus the value `V` of keeping the office. Its malice is exactly the malice part, so by the core's
`payoff_act` its welfare is the base, the take and the office (a bad actor's welfare counts, its malice does not).
Each governed being loses `h` per unit taken. Nothing else differs between the two laws. -/
structure Retention (C : Contract W) where
  /-- The office-holder. -/
  holder : W.Being
  holder_actor : W.actor holder
  /-- **I** for the holder: it follows its self-interest in every state. -/
  holder_selfish : ∀ s, C.selfish s holder
  /-- Those it governs. -/
  gov : Finset W.Being
  holder_not_gov : holder ∉ gov
  /-- Re-election iff the holder takes at most `ρ`. -/
  elect : C.Law
  /-- No re-election to win: appointment for life, or a last term. -/
  life : C.Law
  elect_feasible : elect ∈ C.feasible
  life_feasible : life ∈ C.feasible
  /-- What an action takes from the governed under a law. -/
  take : C.Law → C.Action → ℝ
  /-- The most the holder can take. -/
  X : ℝ
  /-- The retention standard: re-elected iff it takes at most `ρ`. -/
  ρ : ℝ
  /-- What keeping the office is worth to the holder. -/
  V : ℝ
  /-- A bad holder's malice per unit taken. -/
  μ : ℝ
  /-- The harm to each governed being per unit taken. -/
  h : ℝ
  /-- The holder's base welfare. -/
  w₀ : ℝ
  /-- Each governed being's base welfare. -/
  g₀ : ℝ
  μ_nonneg : 0 ≤ μ
  h_nonneg : 0 ≤ h
  V_nonneg : 0 ≤ V
  take_le : ∀ l a, take l a ≤ X
  can_comply : ∃ a, take elect a = ρ
  can_grab : ∀ l, ∃ a, take l a = X
  payoff_elect : ∀ s a, C.payoffIf elect s holder a =
    w₀ + (1 + if C.bad s holder then μ else 0) * take elect a + (if take elect a ≤ ρ then V else 0)
  payoff_life : ∀ s a, C.payoffIf life s holder a =
    w₀ + (1 + if C.bad s holder then μ else 0) * take life a + V
  malice_elect : ∀ s, C.malice elect s holder =
    (if C.bad s holder then μ else 0) * take elect (C.act elect s holder)
  malice_life : ∀ s, C.malice life s holder =
    (if C.bad s holder then μ else 0) * take life (C.act life s holder)
  welfare_gov_elect : ∀ s, ∀ b ∈ gov, C.welfare elect s b = g₀ - h * take elect (C.act elect s holder)
  welfare_gov_life : ∀ s, ∀ b ∈ gov, C.welfare life s b = g₀ - h * take life (C.act life s holder)
  welfare_rest : ∀ s b, b ≠ holder → b ∉ gov → C.welfare elect s b = C.welfare life s b

namespace Retention

variable (R : Retention C)

open Classical in
/-- The holder's weight in a state: `1` if good, `1 + μ` if bad. -/
noncomputable def wt (s : C.State) : ℝ := 1 + if C.bad s R.holder then R.μ else 0

/-- The holder's weight is positive. -/
theorem wt_pos (s : C.State) : 0 < R.wt s := by
  unfold wt; split_ifs <;> linarith [R.μ_nonneg]

/-- The holder's weight is at most a bad holder's, `1 + μ`. -/
theorem wt_le (s : C.State) : R.wt s ≤ 1 + R.μ := by
  unfold wt; split_ifs <;> linarith [R.μ_nonneg]

/-- The holder's weight is at least a good holder's, `1`. -/
theorem one_le_wt (s : C.State) : 1 ≤ R.wt s := by
  unfold wt; split_ifs <;> linarith [R.μ_nonneg]

/-- The holder's welfare under elections: base, take, and the office if it is re-elected (its malice left out). -/
theorem welfare_holder_elect_eq (s : C.State) : C.welfare R.elect s R.holder =
    R.w₀ + R.take R.elect (C.act R.elect s R.holder) +
      (if R.take R.elect (C.act R.elect s R.holder) ≤ R.ρ then R.V else 0) := by
  have h1 := C.payoff_act R.elect s R.holder
  rw [R.payoff_elect, R.malice_elect] at h1
  linear_combination -h1

/-- The holder's welfare for life: base, take and office (its malice left out). -/
theorem welfare_holder_life_eq (s : C.State) : C.welfare R.life s R.holder =
    R.w₀ + R.take R.life (C.act R.life s R.holder) + R.V := by
  have h1 := C.payoff_act R.life s R.holder
  rw [R.payoff_life, R.malice_life] at h1
  linear_combination -h1

/-- **The last-period problem** (premise I). With no re-election to win (appointment for life, or the last term a
term limit allows), the self-interested holder takes all, `X`, in every state, good or bad. -/
theorem take_life (s : C.State) : R.take R.life (C.act R.life s R.holder) = R.X := by
  obtain ⟨a, ha⟩ := R.can_grab R.life
  have hI := C.self_interest R.life s R.holder R.holder_actor (R.holder_selfish s) a
  rw [R.payoff_life, R.payoff_life, ha] at hI
  exact grab_of_best (R.wt_pos s) (R.take_le _ _) (c := R.w₀) (by unfold wt; linarith)

/-- **Retrospective voting disciplines** (premise I). If meeting the standard costs even a bad holder less than the
office is worth, `(1 + μ)(X - ρ) < V`, the self-interested holder takes exactly `ρ` in every state, good or bad. -/
theorem take_elect (hV : (1 + R.μ) * (R.X - R.ρ) < R.V) (s : C.State) :
    R.take R.elect (C.act R.elect s R.holder) = R.ρ := by
  obtain ⟨a, ha⟩ := R.can_comply
  have hI := C.self_interest R.elect s R.holder R.holder_actor (R.holder_selfish s) a
  rw [R.payoff_elect, R.payoff_elect, ha] at hI
  simp only [le_refl, ↓reduceIte] at hI
  exact comply_of_best (R.wt_pos s) (R.wt_le s) (R.take_le _ _) hV (by unfold wt; linarith)

/-- **A standard nobody will meet** (premise I). If meeting it costs even a good holder more than the office is
worth, `V < X - ρ`, the self-interested holder takes all in every state. -/
theorem take_elect_grab (hV : R.V < R.X - R.ρ) (s : C.State) :
    R.take R.elect (C.act R.elect s R.holder) = R.X := by
  obtain ⟨a, ha⟩ := R.can_grab R.elect
  have hI := C.self_interest R.elect s R.holder R.holder_actor (R.holder_selfish s) a
  rw [R.payoff_elect, R.payoff_elect, ha] at hI
  have hρX : R.ρ < R.X := by linarith [R.V_nonneg]
  rw [ite_eq_right (not_le.2 hρX)] at hI
  have hV' : R.V < R.wt s * (R.X - R.ρ) := by nlinarith [R.one_le_wt s]
  exact defect_of_best (R.wt_pos s) (R.take_le _ _) hV' (by unfold wt; linarith)

/-- Under elections with a standard every holder meets, the holder's welfare is `w₀ + ρ + V` in every state. -/
theorem welfare_holder_elect (hV : (1 + R.μ) * (R.X - R.ρ) < R.V) (s : C.State) :
    C.welfare R.elect s R.holder = R.w₀ + R.ρ + R.V := by
  rw [R.welfare_holder_elect_eq, R.take_elect hV]
  simp

/-- For life, the holder's welfare is `w₀ + X + V` in every state. -/
theorem welfare_holder_life (s : C.State) : C.welfare R.life s R.holder = R.w₀ + R.X + R.V := by
  rw [R.welfare_holder_life_eq, R.take_life]

/-- Under elections with a standard every holder meets, each governed being's welfare is `g₀ - h ρ`. -/
theorem welfare_gov_elect' (hV : (1 + R.μ) * (R.X - R.ρ) < R.V) (s : C.State) {b : W.Being} (hb : b ∈ R.gov) :
    C.welfare R.elect s b = R.g₀ - R.h * R.ρ := by
  rw [R.welfare_gov_elect s b hb, R.take_elect hV]

/-- For life, each governed being's welfare is `g₀ - h X`. -/
theorem welfare_gov_life' (s : C.State) {b : W.Being} (hb : b ∈ R.gov) :
    C.welfare R.life s b = R.g₀ - R.h * R.X := by
  rw [R.welfare_gov_life s b hb, R.take_life]

/-- The total chance of being one of the governed. -/
noncomputable def χG : ℝ := ∑ b ∈ R.gov, C.chance b

/-- The total chance of being one of the governed is nonnegative. -/
theorem χG_nonneg : 0 ≤ R.χG := Finset.sum_nonneg fun b _ => (C.chance_pos b).le

/-- What elections gain a chooser `φ` over life tenure, per unit of chance of the state: the holder loses
`X - ρ` and the governed gain `h (X - ρ)` each. -/
noncomputable def gainK (φ : ℝ → ℝ) : ℝ :=
  C.chance R.holder * (φ (R.w₀ + R.ρ + R.V) - φ (R.w₀ + R.X + R.V)) +
    R.χG * (φ (R.g₀ - R.h * R.ρ) - φ (R.g₀ - R.h * R.X))

/-- Outside the holder and the governed, elections change nothing. -/
theorem same_outside (s : C.State) (b : W.Being) (hb : b ∉ insert R.holder R.gov) :
    C.welfare R.elect s b = C.welfare R.life s b :=
  R.welfare_rest s b (fun h => hb (h ▸ Finset.mem_insert_self _ _)) (fun h => hb (Finset.mem_insert_of_mem h))

/-- The change of value from life tenure to elections, for any chooser. -/
theorem delta_eq (hV : (1 + R.μ) * (R.X - R.ρ) < R.V) (φ : ℝ → ℝ) :
    delta C (insert R.holder R.gov) φ R.elect R.life = (∑ s ∈ C.states, C.prob s) * R.gainK φ := by
  rw [delta_insert R.holder_not_gov, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [R.welfare_holder_elect hV, R.welfare_holder_life]
  have hg : ∑ b ∈ R.gov, C.chance b * (φ (C.welfare R.elect s b) - φ (C.welfare R.life s b)) =
      ∑ b ∈ R.gov, C.chance b * (φ (R.g₀ - R.h * R.ρ) - φ (R.g₀ - R.h * R.X)) :=
    Finset.sum_congr rfl fun b hb => by rw [R.welfare_gov_elect' hV s hb, R.welfare_gov_life' s hb]
  rw [hg]
  unfold gainK χG
  rw [Finset.sum_mul]

/-- The utilitarian's gain from elections: `(X - ρ)(h χ_G - χ_o)`. -/
theorem gainK_id : R.gainK id = (R.X - R.ρ) * (R.h * R.χG - C.chance R.holder) := by
  unfold gainK
  simp only [id]
  ring

/-- **Every chooser gains from elections**, when taking is wasteful behind the veil (`χ_o ≤ h χ_G`: what the
holder gains is worth no more than what the governed lose) and the disciplined holder stays at least as well off as
the governed (`hprog`). -/
theorem gainK_nonneg (hρX : R.ρ < R.X) (hwaste : C.chance R.holder ≤ R.h * R.χG)
    (hprog : R.g₀ - R.h * R.ρ ≤ R.w₀ + R.ρ + R.V) {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ R.gainK φ := by
  have hd : 0 < R.X - R.ρ := by linarith
  have hh := R.h_nonneg
  have hgain := gain_loss hφ (x := R.g₀ - R.h * R.X) (g := R.h * (R.X - R.ρ)) (y := R.w₀ + R.X + R.V)
    (d := R.X - R.ρ) (mul_nonneg hh hd.le) hd.le (by nlinarith) (by nlinarith)
  have e1 : R.w₀ + R.X + R.V - (R.X - R.ρ) = R.w₀ + R.ρ + R.V := by ring
  have e2 : R.g₀ - R.h * R.X + R.h * (R.X - R.ρ) = R.g₀ - R.h * R.ρ := by ring
  rw [e1, e2] at hgain
  have hΔo : 0 ≤ φ (R.w₀ + R.X + R.V) - φ (R.w₀ + R.ρ + R.V) := sub_nonneg.2 (hφ.1 (by linarith))
  have h1 : R.h * (φ (R.w₀ + R.X + R.V) - φ (R.w₀ + R.ρ + R.V)) ≤
      φ (R.g₀ - R.h * R.ρ) - φ (R.g₀ - R.h * R.X) := by
    refine le_of_mul_le_mul_right ?_ hd
    linarith
  have hχ := R.χG_nonneg
  unfold gainK
  nlinarith [mul_le_mul_of_nonneg_left h1 hχ, mul_nonneg (sub_nonneg.2 hwaste) hΔo]

/-- **(a) Elections are superior to appointment for life, for every chooser** (premises G and I, made concrete in
`Retention`). If the standard is one every holder, good or bad, meets (`(1 + μ)(X - ρ) < V`, with `ρ < X`), taking
is wasteful behind the veil (`χ_o < h χ_G`), and the disciplined holder stays at least as well off as those it
governs (`g₀ - h ρ ≤ w₀ + ρ + V`), then every increasing concave chooser weakly prefers elections, and the
utilitarian strictly. -/
theorem elect_superior (hV : (1 + R.μ) * (R.X - R.ρ) < R.V) (hρX : R.ρ < R.X)
    (hwaste : C.chance R.holder < R.h * R.χG) (hprog : R.g₀ - R.h * R.ρ ≤ R.w₀ + R.ρ + R.V) :
    C.Superior R.elect R.life := by
  have hP : 0 < ∑ s ∈ C.states, C.prob s :=
    Finset.sum_pos (fun s _ => C.prob_pos s) (states_nonempty R.holder_actor)
  refine superior_of_delta _ R.same_outside (fun φ hφ => ?_) ?_
  · rw [R.delta_eq hV]
    exact mul_nonneg hP.le (R.gainK_nonneg hρX hwaste.le hprog hφ)
  · rw [R.delta_eq hV, R.gainK_id]
    exact mul_pos hP (mul_pos (by linarith) (by linarith))

/-- **(a) Appointment for life is not justified** under the same conditions: the contract rejects it. -/
theorem life_not_justified (hV : (1 + R.μ) * (R.X - R.ρ) < R.V) (hρX : R.ρ < R.X)
    (hwaste : C.chance R.holder < R.h * R.χG) (hprog : R.g₀ - R.h * R.ρ ≤ R.w₀ + R.ρ + R.V) :
    ¬ C.Justified R.life :=
  fun hj => hj.2 _ R.elect_feasible (R.elect_superior hV hρX hwaste hprog)

/-- **A standard nobody meets is worse than none** (the incentive condition is needed). If meeting the standard
costs even a good holder more than the office is worth (`V < X - ρ`, with `V > 0`), every holder takes all and is
removed for nothing: life tenure is better for the holder and the same for everyone else, so it is superior for every
chooser, and the elections law is not justified. -/
theorem life_superior_of_weak (hV : R.V < R.X - R.ρ) (hV0 : 0 < R.V) : C.Superior R.life R.elect := by
  have hρX : R.ρ < R.X := by linarith
  apply Contract.superior_of_paretoBetter
  have hhold : ∀ s, C.welfare R.elect s R.holder = R.w₀ + R.X := fun s => by
    rw [R.welfare_holder_elect_eq, R.take_elect_grab hV, ite_eq_right (not_le.2 hρX)]
    ring
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hbo : b = R.holder
    · subst hbo
      rw [hhold, R.welfare_holder_life]
      linarith
    by_cases hbg : b ∈ R.gov
    · rw [R.welfare_gov_elect s b hbg, R.welfare_gov_life' s hbg, R.take_elect_grab hV]
    · rw [R.welfare_rest s b hbo hbg]
  · obtain ⟨s, -⟩ := states_nonempty (C := C) R.holder_actor
    refine ⟨s, R.holder, ?_⟩
    rw [hhold, R.welfare_holder_life]
    linarith

end Retention

end Retention

/-! ## 3. (b) Term limits -/

section TermLimits

/-- **The excess take per term under a limit of `n` terms**, as a share of `X - ρ` (what discipline saves). A
disciplined term takes `ρ`; the last term of a tenure takes all, `X` (the last-period problem, `Retention.take_life`);
a bad official that has served `m` terms has entrenched itself and takes all from then on (`m` is the number of terms
entrenchment takes; good officials never entrench). Each tenure starts with a fresh official, bad with chance `p`
(G). For `n ≤ m + 1` no tenure lasts long enough for entrenchment to matter and the excess is `1/n`; for longer ones
it is `p + (1 - p (m + 1))/n`. -/
noncomputable def excess (p : ℝ) (m n : ℕ) : ℝ :=
  if n ≤ m + 1 then 1 / (n : ℝ) else p + (1 - p * ((m : ℝ) + 1)) / n

/-- **The long-run expected take per term under a limit of `n` terms** (renewal: the expected take over a tenure
divided by its length). A good official takes `ρ` in its first `n - 1` terms and `X` in its last; a bad one takes `ρ`
until it has entrenched (after `m` terms) and `X` after, its last term included. -/
noncomputable def termTake (p ρ X : ℝ) (m n : ℕ) : ℝ :=
  ((1 - p) * (((n : ℝ) - 1) * ρ + X) +
    p * (if n ≤ m + 1 then ((n : ℝ) - 1) * ρ + X else (m : ℝ) * ρ + ((n : ℝ) - m) * X)) / n

/-- The take per term is the disciplined take plus `X - ρ` times the excess. -/
theorem termTake_eq {p ρ X : ℝ} {m n : ℕ} (hn : 1 ≤ n) :
    termTake p ρ X m n = ρ + (X - ρ) * excess p m n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold termTake excess
  split_ifs <;> field_simp <;> ring

/-- The excess at `m + 1` terms is `1/(m + 1)`. -/
theorem excess_top (p : ℝ) (m : ℕ) : excess p m (m + 1) = 1 / ((m : ℝ) + 1) := by
  unfold excess
  rw [ite_eq_left le_rfl]
  push_cast
  ring

/-- For tenures of at least `m + 1` terms, the excess is `p + (1 - p (m + 1))/n`. -/
theorem excess_ge {p : ℝ} {m n : ℕ} (h : m + 1 ≤ n) : excess p m n = p + (1 - p * ((m : ℝ) + 1)) / n := by
  unfold excess
  split_ifs with h'
  · have e : n = m + 1 := le_antisymm h' h
    subst e
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · rfl

/-- The excess for a tenure of at least `m + 1` terms, compared with the excess at `m + 1`. -/
theorem excess_sub_top {p : ℝ} {m n : ℕ} (h : m + 1 ≤ n) :
    excess p m n - excess p m (m + 1) =
      (p * ((m : ℝ) + 1) - 1) * ((n : ℝ) - ((m : ℝ) + 1)) / ((n : ℝ) * ((m : ℝ) + 1)) := by
  rw [excess_ge h, excess_top]
  have hM : (0 : ℝ) < m + 1 := by positivity
  have hn : ((m : ℝ) + 1) ≤ n := by exact_mod_cast h
  have h1 : (n : ℝ) ≠ 0 := by linarith
  have h2 : (m : ℝ) + 1 ≠ 0 := hM.ne'
  field_simp
  ring

/-- **(b) When bad officials are common enough, limit tenure to `m + 1` terms.** If `p (m + 1) ≥ 1`, i.e. the chance
that an official is bad is at least `1/(m + 1)`, no limit gives a lower take per term than `m + 1` terms: the longest
tenure a bad official cannot exploit beyond its final, undisciplined term. -/
theorem limit_best {p : ℝ} {m n : ℕ} (hq : 1 ≤ p * ((m : ℝ) + 1)) (hn : 1 ≤ n) :
    excess p m (m + 1) ≤ excess p m n := by
  have hM : (0 : ℝ) < m + 1 := by positivity
  rcases le_or_gt n (m + 1) with h | h
  · rw [excess_top]
    unfold excess
    rw [ite_eq_left h]
    exact one_div_le_one_div_of_le (Nat.cast_pos.2 (by omega)) (by exact_mod_cast h)
  · have k := excess_sub_top (p := p) h.le
    have hn' : ((m : ℝ) + 1) < n := by exact_mod_cast h
    have : 0 ≤ (p * ((m : ℝ) + 1) - 1) * ((n : ℝ) - ((m : ℝ) + 1)) / ((n : ℝ) * ((m : ℝ) + 1)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) hM.le)
    linarith

/-- **(b) Strictly:** if `p (m + 1) > 1`, every other tenure length gives a strictly higher take per term. -/
theorem limit_strict {p : ℝ} {m n : ℕ} (hq : 1 < p * ((m : ℝ) + 1)) (hn : 1 ≤ n) (hne : n ≠ m + 1) :
    excess p m (m + 1) < excess p m n := by
  have hM : (0 : ℝ) < m + 1 := by positivity
  rcases lt_or_gt_of_ne hne with h | h
  · rw [excess_top]
    unfold excess
    rw [ite_eq_left h.le]
    exact one_div_lt_one_div_of_lt (Nat.cast_pos.2 (by omega)) (by exact_mod_cast h)
  · have k := excess_sub_top (p := p) h.le
    have hn' : ((m : ℝ) + 1) < n := by exact_mod_cast h
    have : 0 < (p * ((m : ℝ) + 1) - 1) * ((n : ℝ) - ((m : ℝ) + 1)) / ((n : ℝ) * ((m : ℝ) + 1)) :=
      div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) hM)
    linarith

/-- **(b) When bad officials are rare, no limit.** If `p (m + 1) ≤ 1` and officials would naturally serve at most
`N ≥ m + 1` terms, serving them out (no limit) gives the lowest take per term: the cost of an earlier last period
outweighs the entrenchment it prevents. -/
theorem no_limit_best {p : ℝ} {m n N : ℕ} (hq : p * ((m : ℝ) + 1) ≤ 1) (hN : m + 1 ≤ N) (hn : 1 ≤ n)
    (hnN : n ≤ N) : excess p m N ≤ excess p m n := by
  have hM : (0 : ℝ) < m + 1 := by positivity
  have hN' : ((m : ℝ) + 1) ≤ N := by exact_mod_cast hN
  have kN := excess_sub_top (p := p) hN
  have hNtop : 0 ≤ (1 - p * ((m : ℝ) + 1)) * ((N : ℝ) - ((m : ℝ) + 1)) / ((N : ℝ) * ((m : ℝ) + 1)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) hM.le)
  rcases le_or_gt n (m + 1) with h | h
  · have k3 : excess p m (m + 1) ≤ excess p m n := by
      rw [excess_top]
      unfold excess
      rw [ite_eq_left h]
      exact one_div_le_one_div_of_le (Nat.cast_pos.2 (by omega)) (by exact_mod_cast h)
    have e : (p * ((m : ℝ) + 1) - 1) * ((N : ℝ) - ((m : ℝ) + 1)) / ((N : ℝ) * ((m : ℝ) + 1)) =
        - ((1 - p * ((m : ℝ) + 1)) * ((N : ℝ) - ((m : ℝ) + 1)) / ((N : ℝ) * ((m : ℝ) + 1))) := by ring
    linarith
  · rw [excess_ge hN, excess_ge h.le]
    have hn' : ((m : ℝ) + 1) < n := by exact_mod_cast h
    have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
    have : (1 - p * ((m : ℝ) + 1)) / N ≤ (1 - p * ((m : ℝ) + 1)) / n :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) hnN'
    linarith

/-- **(b) Strictly:** if `p (m + 1) < 1`, every shorter limit gives a strictly higher take per term. -/
theorem no_limit_strict {p : ℝ} {m n N : ℕ} (hq : p * ((m : ℝ) + 1) < 1) (hN : m + 1 ≤ N) (hn : 1 ≤ n)
    (hnN : n < N) : excess p m N < excess p m n := by
  have hM : (0 : ℝ) < m + 1 := by positivity
  have hN' : ((m : ℝ) + 1) ≤ N := by exact_mod_cast hN
  have kN := excess_sub_top (p := p) hN
  have e : (p * ((m : ℝ) + 1) - 1) * ((N : ℝ) - ((m : ℝ) + 1)) / ((N : ℝ) * ((m : ℝ) + 1)) =
      - ((1 - p * ((m : ℝ) + 1)) * ((N : ℝ) - ((m : ℝ) + 1)) / ((N : ℝ) * ((m : ℝ) + 1))) := by ring
  rcases lt_trichotomy n (m + 1) with h | h | h
  · have hNtop : 0 ≤ (1 - p * ((m : ℝ) + 1)) * ((N : ℝ) - ((m : ℝ) + 1)) / ((N : ℝ) * ((m : ℝ) + 1)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) hM.le)
    have k3 : excess p m (m + 1) < excess p m n := by
      rw [excess_top]
      unfold excess
      rw [ite_eq_left h.le]
      exact one_div_lt_one_div_of_lt (Nat.cast_pos.2 (by omega)) (by exact_mod_cast h)
    linarith
  · subst h
    have hNM : ((m : ℝ) + 1) < N := by exact_mod_cast hnN
    have hNtop : 0 < (1 - p * ((m : ℝ) + 1)) * ((N : ℝ) - ((m : ℝ) + 1)) / ((N : ℝ) * ((m : ℝ) + 1)) :=
      div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) hM)
    linarith
  · rw [excess_ge hN, excess_ge h.le]
    have hn' : ((m : ℝ) + 1) < n := by exact_mod_cast h
    have hnN' : (n : ℝ) < N := by exact_mod_cast hnN
    have : (1 - p * ((m : ℝ) + 1)) / N < (1 - p * ((m : ℝ) + 1)) / n :=
      div_lt_div_of_pos_left (by linarith) (by linarith) hnN'
    linarith

/-- **(b) When the veil prefers a limit.** With natural tenures longer than `m + 1` terms, the limit of `m + 1` terms
gives a strictly lower take per term than no limit iff `p (m + 1) > 1`: the chance that an official is bad exceeds
one over the number of terms it needs to entrench, plus one. -/
theorem limit_iff {p : ℝ} {m N : ℕ} (hN : m + 1 < N) :
    excess p m (m + 1) < excess p m N ↔ 1 < p * ((m : ℝ) + 1) := by
  have hM : (0 : ℝ) < m + 1 := by positivity
  have hN' : ((m : ℝ) + 1) < N := by exact_mod_cast hN
  have k := excess_sub_top (p := p) hN.le
  have hD : (0 : ℝ) < (N : ℝ) * ((m : ℝ) + 1) := mul_pos (by linarith) hM
  constructor
  · intro h
    by_contra hq
    have hq : p * ((m : ℝ) + 1) ≤ 1 := not_lt.1 hq
    have : (p * ((m : ℝ) + 1) - 1) * ((N : ℝ) - ((m : ℝ) + 1)) / ((N : ℝ) * ((m : ℝ) + 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hD.le
    linarith
  · intro hq
    have : 0 < (p * ((m : ℝ) + 1) - 1) * ((N : ℝ) - ((m : ℝ) + 1)) / ((N : ℝ) * ((m : ℝ) + 1)) :=
      div_pos (mul_pos (by linarith) (by linarith)) hD
    linarith

/-- **The excess take per term without premise I in the final term**: if officials did not slack in their last term
(no last-period problem), a tenure of `n` terms would cost only what entrenched bad officials take, from term `m + 1`
on, as a share of `X - ρ`. -/
noncomputable def excessNoI (p : ℝ) (m n : ℕ) : ℝ := if n ≤ m then 0 else p * ((n : ℝ) - m) / n

/-- **(e) Premise I is needed for the trade-off in (b).** Without the last-period problem a limit of at most `m`
terms costs nothing: no excess at all. -/
theorem noI_limit_free (p : ℝ) {m n : ℕ} (hn : n ≤ m) : excessNoI p m n = 0 := by
  unfold excessNoI
  rw [ite_eq_left hn]

/-- **(e)** Without the last-period problem, any tenure longer than `m` terms costs something whenever bad officials
exist (`p > 0`): the simple rule "limit tenure to `m` terms" suffices, with nothing to trade off. -/
theorem noI_long_costly {p : ℝ} {m n : ℕ} (hp : 0 < p) (hn : m < n) : 0 < excessNoI p m n := by
  unfold excessNoI
  rw [ite_eq_right (by omega)]
  have h1 : (m : ℝ) < n := by exact_mod_cast hn
  exact div_pos (mul_pos hp (by linarith)) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])

/-- **(e) No bad officials, no term limit** (premise G needed). With `p = 0`, serving out the natural tenure gives a
strictly lower take per term than any shorter limit. -/
theorem no_bad_no_limit {m n N : ℕ} (hN : m + 1 ≤ N) (hn : 1 ≤ n) (hnN : n < N) :
    excess 0 m N < excess 0 m n :=
  no_limit_strict (by simp) hN hn hnN

end TermLimits

/-! ## 4. (c) Removal and recall -/

/-- **The value of a check** (the result of `Lex.Checks`, restated here, not imported). An act of an official bad
with chance `p` does the harm `H`, unless an office whose holder is independently bad with the same chance stops it:
the check lowers the expected harm from `p H` to `p² H`, a gain of `p (1 - p) H`. -/
theorem check_gain (p H : ℝ) : p * H - p * p * H = p * (1 - p) * H := by ring

/-- **A check is worth it iff `p (1 - p) H > c`** (`Lex.Checks`, restated): the expected harm with the check, plus
its cost, is below the expected harm without it exactly then. -/
theorem check_worth_iff (p H c : ℝ) : p * p * H + c < p * H ↔ c < p * (1 - p) * H := by
  rw [← check_gain]
  constructor <;> intro h <;> linarith

section Removal

variable {W : World} {C : Contract W}

/-- **The premise of (c): removal on evidence**, in an arbitrary contract. The office-holder is an actor (so by G it
may be bad); before the end of its term the removing body sees evidence `ev s` (from a set `E`), and the law
`law r` removes it exactly on the evidence in `r` (the standard of proof). Removal costs the holder `L` (its office),
guilty or not: a bad actor's welfare counts. A bad holder left in office does the harm `H` to each governed being; a
good one does none. Nothing else depends on the rule. This is the model of `Lex.DueProcess` (b), restated for
removal from office rather than punishment. -/
structure Removal (C : Contract W) (E : Type) [DecidableEq E] where
  holder : W.Being
  holder_actor : W.actor holder
  gov : Finset W.Being
  holder_not_gov : holder ∉ gov
  /-- The evidence the removing body sees. -/
  ev : C.State → E
  /-- The law that removes the holder on the evidence in `r`. -/
  law : Finset E → C.Law
  law_feasible : ∀ r, law r ∈ C.feasible
  /-- The holder's welfare in office. -/
  w : ℝ
  /-- Each governed being's welfare when not harmed. -/
  g : ℝ
  /-- What removal costs the holder. -/
  L : ℝ
  /-- The harm a bad holder left in office does to each governed being. -/
  H : ℝ
  L_pos : 0 < L
  H_nonneg : 0 ≤ H
  welfare_holder : ∀ r s, C.welfare (law r) s holder = w - if ev s ∈ r then L else 0
  welfare_gov : ∀ r s, ∀ b ∈ gov, C.welfare (law r) s b = g - if C.bad s holder ∧ ev s ∉ r then H else 0
  welfare_rest : ∀ r r' s b, b ≠ holder → b ∉ gov → C.welfare (law r) s b = C.welfare (law r') s b

namespace Removal

variable {E : Type} [DecidableEq E] (R : Removal C E)

/-- The total chance of being one of the governed. -/
noncomputable def χG : ℝ := ∑ b ∈ R.gov, C.chance b

/-- The total chance of being one of the governed is nonnegative. -/
theorem χG_nonneg : 0 ≤ R.χG := Finset.sum_nonneg fun b _ => (C.chance_pos b).le

/-- What removing on the evidence `e` (as well) changes for a chooser `φ` in the state `s`: where `e` is seen, the
holder loses its office, and if it is bad the governed are spared the harm. -/
noncomputable def contrib (φ : ℝ → ℝ) (e : E) (s : C.State) : ℝ :=
  if R.ev s = e then C.chance R.holder * (φ (R.w - R.L) - φ R.w) +
    (if C.bad s R.holder then R.χG * (φ R.g - φ (R.g - R.H)) else 0) else 0

/-- **The utilitarian gain of removing on the evidence `e`.** -/
noncomputable def net (e : E) : ℝ := ∑ s ∈ C.states, C.prob s * R.contrib id e s

/-- The chance that the holder is bad and the evidence is `e`. -/
noncomputable def pB (e : E) : ℝ :=
  ∑ s ∈ C.states.filter (fun s => C.bad s R.holder ∧ R.ev s = e), C.prob s

/-- The chance that the holder is good and the evidence is `e`. -/
noncomputable def pG (e : E) : ℝ :=
  ∑ s ∈ C.states.filter (fun s => ¬ C.bad s R.holder ∧ R.ev s = e), C.prob s

/-- **The gain of removing on `e`**: `pB (χ_G H - χ_o L) - pG χ_o L`. Removing a bad holder spares the governed `H`
but costs the holder `L` (its welfare counts); removing a good one costs it `L` for nothing. -/
theorem net_eq (e : E) :
    R.net e = R.pB e * (R.χG * R.H - C.chance R.holder * R.L) - R.pG e * (C.chance R.holder * R.L) := by
  unfold net pB pG contrib
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : R.ev s = e
  · by_cases hb : C.bad s R.holder
    · rw [ite_eq_left hs, ite_eq_left hb, ite_eq_left ⟨hb, hs⟩, ite_eq_right (fun h => h.1 hb)]
      simp only [id]
      ring
    · rw [ite_eq_left hs, ite_eq_right hb, ite_eq_right (fun h => hb h.1), ite_eq_left ⟨hb, hs⟩]
      simp only [id]
      ring
  · rw [ite_eq_right hs, ite_eq_right (fun h => hs h.2), ite_eq_right (fun h => hs h.2)]
    ring

/-- **(c) The standard of proof for removal** (`Lex.DueProcess`'s threshold, restated). Removing on `e` gains for the
utilitarian iff the posterior chance that the holder is bad exceeds `t* = χ_o L / (χ_G H)`: the holder's stake times
its loss, over the governed's stake times the harm. Because the governed are many and the harm an office can do is
large, `t*` is far below a criminal standard: removal from office is not punishment. -/
theorem net_pos_iff (e : E) (hp : 0 < R.pB e + R.pG e) (hH : 0 < R.χG * R.H) :
    0 < R.net e ↔ C.chance R.holder * R.L / (R.χG * R.H) < R.pB e / (R.pB e + R.pG e) := by
  rw [R.net_eq, div_lt_div_iff₀ hH hp]
  constructor <;> intro h <;> linarith

/-- Removing on `e` as well changes the value for a chooser by the sum of `contrib`. -/
theorem delta_add {e : E} {r : Finset E} (he : e ∉ r) (φ : ℝ → ℝ) :
    delta C (insert R.holder R.gov) φ (R.law (insert e r)) (R.law r) =
      ∑ s ∈ C.states, C.prob s * R.contrib φ e s := by
  rw [delta_insert R.holder_not_gov]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  have hg : ∑ b ∈ R.gov, C.chance b * (φ (C.welfare (R.law (insert e r)) s b) - φ (C.welfare (R.law r) s b)) =
      R.χG * (φ (R.g - if C.bad s R.holder ∧ R.ev s ∉ insert e r then R.H else 0) -
        φ (R.g - if C.bad s R.holder ∧ R.ev s ∉ r then R.H else 0)) := by
    unfold χG
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b hb => by rw [R.welfare_gov _ s b hb, R.welfare_gov _ s b hb]
  rw [hg, R.welfare_holder, R.welfare_holder]
  unfold contrib
  by_cases hs : R.ev s = e
  · by_cases hb : C.bad s R.holder
    · simp [hs, he, hb]
    · simp [hs, he, hb]
  · have h1 : R.ev s ∈ insert e r ↔ R.ev s ∈ r := by simp [Finset.mem_insert, hs]
    simp [hs, h1]

/-- **Every chooser's gain is at least a positive multiple of the utilitarian's**, state by state, when the governed
harmed by an unremoved bad holder are no better off than a removed holder (`g ≤ w - L`). -/
theorem contrib_ge (hprog : R.g ≤ R.w - R.L) {φ : ℝ → ℝ} (hφ : Chooser φ) (e : E) (s : C.State) :
    (φ R.w - φ (R.w - R.L)) / R.L * R.contrib id e s ≤ R.contrib φ e s := by
  have hL := R.L_pos
  have hL0 : R.L ≠ 0 := hL.ne'
  have hH := R.H_nonneg
  have hχ := R.χG_nonneg
  have hgl := gain_loss hφ (x := R.g - R.H) (g := R.H) (y := R.w) (d := R.L) hH hL.le (by linarith)
    (by linarith)
  rw [sub_add_cancel] at hgl
  unfold contrib
  split_ifs with hs hb
  · have k : (φ R.w - φ (R.w - R.L)) / R.L * R.H ≤ φ R.g - φ (R.g - R.H) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL]
      linarith
    have e1 : (φ R.w - φ (R.w - R.L)) / R.L *
        (C.chance R.holder * (id (R.w - R.L) - id R.w) + R.χG * (id R.g - id (R.g - R.H))) =
        C.chance R.holder * (φ (R.w - R.L) - φ R.w) + R.χG * ((φ R.w - φ (R.w - R.L)) / R.L * R.H) := by
      simp only [id]
      field_simp
      ring
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_left k hχ]
  · have e1 : (φ R.w - φ (R.w - R.L)) / R.L * (C.chance R.holder * (id (R.w - R.L) - id R.w) + 0) =
        C.chance R.holder * (φ (R.w - R.L) - φ R.w) := by
      simp only [id]
      field_simp
      ring
    rw [e1]
    linarith
  · simp

/-- Summed over the states: every chooser's gain from removing on `e` is at least a positive multiple of the
utilitarian's. -/
theorem delta_add_ge (hprog : R.g ≤ R.w - R.L) {φ : ℝ → ℝ} (hφ : Chooser φ) {e : E} {r : Finset E}
    (he : e ∉ r) :
    (φ R.w - φ (R.w - R.L)) / R.L * delta C (insert R.holder R.gov) id (R.law (insert e r)) (R.law r) ≤
      delta C (insert R.holder R.gov) φ (R.law (insert e r)) (R.law r) := by
  rw [R.delta_add he, R.delta_add he, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (R.contrib_ge hprog hφ e s) (C.prob_pos s).le

/-- Outside the holder and the governed, a removal rule changes nothing. -/
theorem same_outside (r r' : Finset E) (s : C.State) (b : W.Being) (hb : b ∉ insert R.holder R.gov) :
    C.welfare (R.law r) s b = C.welfare (R.law r') s b :=
  R.welfare_rest r r' s b (fun h => hb (h ▸ Finset.mem_insert_self _ _)) (fun h => hb (Finset.mem_insert_of_mem h))

/-- **(c) Removing on evidence where the utilitarian gains is superior, for every chooser.** If the governed harmed
by an unremoved bad holder are no better off than a removed holder (`g ≤ w - L`), then adding to a removal rule any
evidence `e` on which removal gains for the utilitarian (`net e > 0`: the posterior chance of badness exceeds `t*`)
gives a law that every chooser weakly prefers and the utilitarian strictly. -/
theorem add_superior (hprog : R.g ≤ R.w - R.L) {e : E} {r : Finset E} (he : e ∉ r) (hnet : 0 < R.net e) :
    C.Superior (R.law (insert e r)) (R.law r) := by
  refine superior_of_delta _ (R.same_outside _ _) (fun φ hφ => ?_) ?_
  · have h1 := R.delta_add_ge hprog hφ he
    have hΔ : 0 ≤ (φ R.w - φ (R.w - R.L)) / R.L :=
      div_nonneg (sub_nonneg.2 (hφ.1 (by linarith [R.L_pos]))) R.L_pos.le
    have h2 : 0 ≤ (φ R.w - φ (R.w - R.L)) / R.L *
        delta C (insert R.holder R.gov) id (R.law (insert e r)) (R.law r) := by
      rw [R.delta_add he]
      exact mul_nonneg hΔ hnet.le
    linarith
  · rw [R.delta_add he]
    exact hnet

/-- **(c) A justified removal rule removes wherever the evidence clears `t*`.** Under the same premise, every
justified law of the family removes the holder on every evidence `e` with `net e > 0`. Every chooser. -/
theorem justified_removes (hprog : R.g ≤ R.w - R.L) {r : Finset E} (hj : C.Justified (R.law r)) {e : E}
    (hnet : 0 < R.net e) : e ∈ r := by
  by_contra he
  exact hj.2 _ (R.law_feasible _) (R.add_superior hprog he hnet)

/-- **(c) A procedure for removal lowers expected harm and is required.** If some evidence clears `t*`, never removing
(`r = ∅`: no impeachment, no recall) is not justified. Every chooser, under the premise `g ≤ w - L`. -/
theorem keep_not_justified (hprog : R.g ≤ R.w - R.L) {e : E} (hnet : 0 < R.net e) :
    ¬ C.Justified (R.law ∅) :=
  fun hj => Finset.notMem_empty e (R.justified_removes hprog hj hnet)

/-- **(e) If bad holders do no harm, removal only costs** (premise G needed). With `H = 0`, no removal rule is
better for any being than never removing. -/
theorem harmless_le (hH : R.H = 0) (r : Finset E) (s : C.State) (b : W.Being) :
    C.welfare (R.law r) s b ≤ C.welfare (R.law ∅) s b := by
  by_cases hbo : b = R.holder
  · subst hbo
    rw [R.welfare_holder, R.welfare_holder, ite_eq_right (Finset.notMem_empty _)]
    split_ifs <;> linarith [R.L_pos]
  by_cases hbg : b ∈ R.gov
  · rw [R.welfare_gov _ s b hbg, R.welfare_gov _ s b hbg, hH]
    simp
  · rw [R.welfare_rest r ∅ s b hbo hbg]

end Removal

end Removal

/-! ## 5. (d) Emergency powers -/

section Emergency

/-- **The net value rate of emergency powers at the start**: a good official (chance `1 - p`) uses them for the
emergency, worth `B` at first; a bad one (chance `p`, premise G) abuses them, harming `a` at first. -/
noncomputable def emA (p B a : ℝ) : ℝ := (1 - p) * B - p * a

/-- **How fast that rate falls**: the emergency's benefit decays at rate `β` (it is met, or it passes), and a bad
official's harm grows at rate `α` (it entrenches). -/
noncomputable def emK (p β α : ℝ) : ℝ := (1 - p) * β + p * α

/-- **The expected net value of emergency powers held for the duration `D`**: the integral of the net rate
`A - K t` over `[0, D]`. -/
noncomputable def emValue (A K D : ℝ) : ℝ := A * D - K * D ^ 2 / 2

/-- The value of a duration is the optimum less a square. -/
theorem emValue_eq {A K : ℝ} (hK : K ≠ 0) (D : ℝ) :
    emValue A K D = emValue A K (A / K) - K / 2 * (D - A / K) ^ 2 := by
  unfold emValue
  field_simp
  ring

/-- **(d) The optimal sunset is `D* = A/K`**: `((1 - p) B - p a) / ((1 - p) β + p α)`. No duration gives more. -/
theorem sunset_optimal {A K : ℝ} (hK : 0 < K) (D : ℝ) : emValue A K D ≤ emValue A K (A / K) := by
  rw [emValue_eq hK.ne' D]
  nlinarith [sq_nonneg (D - A / K)]

/-- **(d) Every other duration is strictly worse**, unlimited powers (held until a horizon `D ≠ D*`) included. -/
theorem sunset_strict {A K D : ℝ} (hK : 0 < K) (hD : D ≠ A / K) : emValue A K D < emValue A K (A / K) := by
  rw [emValue_eq hK.ne' D]
  have : 0 < (D - A / K) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hD)))
  nlinarith

/-- **(d) Powers held for more than twice the optimal sunset do net harm**: their expected value is negative. A
self-interested holder does not give power up (premise I), so without a sunset its powers last until something ends
them. -/
theorem too_long_harmful {A K D : ℝ} (hK : 0 < K) (hD0 : 0 < D) (hD : 2 * A / K < D) : emValue A K D < 0 := by
  have h2 : 2 * A < D * K := (div_lt_iff₀ hK).1 hD
  unfold emValue
  nlinarith

/-- `K > 0` whenever the benefit decays and the harm grows and `0 ≤ p ≤ 1`. -/
theorem emK_pos {p β α : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 < β) (hα : 0 < α) : 0 < emK p β α := by
  unfold emK
  rcases lt_or_ge p 1 with h | h
  · nlinarith [mul_pos (sub_pos.2 h) hβ, mul_nonneg hp0 hα.le]
  · have : p = 1 := le_antisymm hp1 h
    subst this
    linarith

/-- **(d) Emergency powers at all iff `p a < (1 - p) B`**: the expected abuse at the start must be below the
expected use. -/
theorem sunset_pos_iff {p B a K : ℝ} (hK : 0 < K) : 0 < emA p B a / K ↔ p * a < (1 - p) * B := by
  rw [lt_div_iff₀ hK, zero_mul]
  unfold emA
  constructor <;> intro h <;> linarith

/-- **(d) The more likely bad officials are, the shorter the sunset.** The optimal duration falls as `p` rises. -/
theorem sunset_antitone {p p' B a β α : ℝ} (hB : 0 ≤ B) (ha : 0 ≤ a) (hβ : 0 < β) (hα : 0 < α) (hp : 0 ≤ p)
    (hpp' : p ≤ p') (hp' : p' ≤ 1) : emA p' B a / emK p' β α ≤ emA p B a / emK p β α := by
  rw [div_le_div_iff₀ (emK_pos (hp.trans hpp') hp' hβ hα) (emK_pos hp (hpp'.trans hp') hβ hα)]
  have key : emA p B a * emK p' β α - emA p' B a * emK p β α = (p' - p) * (B * α + a * β) := by
    unfold emA emK
    ring
  have : 0 ≤ (p' - p) * (B * α + a * β) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg hB hα.le) (mul_nonneg ha hβ.le))
  linarith

/-- **(e) No bad officials: the sunset is the end of the emergency** (premise G needed). With `p = 0` the optimal
duration is `B/β`, exactly when the emergency's benefit runs out: a sunset adds nothing a good official would not do
itself, unless it is self-interested (premise I) and keeps power for its own sake. -/
theorem no_bad_sunset (B a β α : ℝ) : emA 0 B a / emK 0 β α = B / β := by
  simp [emA, emK]

/-- **Renewal needing `j` independent concurrences.** A bad holder (chance `p`) seeks an abusive renewal, which does
the harm `H` if it passes; it passes only if every one of `j` independent offices (each bad with chance `p`) concurs;
each concurrence costs `c`. Expected loss: `p^(j+1) H + j c`. Renewal by the holder alone is `j = 0`: a self-interested
holder always renews (I), so a sunset it can renew itself is no sunset. -/
noncomputable def renewLoss (p H c : ℝ) (j : ℕ) : ℝ := p ^ (j + 1) * H + j * c

/-- **(d) One more concurrence is worth it iff `c < p^(j+1) (1 - p) H`.** For `j = 0` this is `Lex.Checks`'s
condition `p (1 - p) H > c`: renewal by another office. Further concurrences (a supermajority of independent
bodies) are worth it while the condition holds. -/
theorem renew_step (p H c : ℝ) (j : ℕ) :
    renewLoss p H c (j + 1) < renewLoss p H c j ↔ c < p ^ (j + 1) * (1 - p) * H := by
  unfold renewLoss
  rw [pow_succ p (j + 1)]
  push_cast
  constructor <;> intro h <;> linarith

/-- **(d) The marginal concurrence is worth less and less**, so the optimal number of concurrences is the largest
`j` with `c < p^j (1 - p) H`. -/
theorem renew_marginal_anti {p H : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hH : 0 ≤ H) (j : ℕ) :
    p ^ (j + 2) * (1 - p) * H ≤ p ^ (j + 1) * (1 - p) * H := by
  have := pow_le_pow_of_le_one hp0 hp1 (show j + 1 ≤ j + 2 by omega)
  have h1 : 0 ≤ (1 - p) * H := mul_nonneg (by linarith) hH
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right this h1

/-- **(d) Renewal by another office, or judicial review of an emergency measure**, is worth it iff
`p (1 - p) H > c`: `renew_step` at `j = 0`. -/
theorem renew_by_other_iff (p H c : ℝ) : renewLoss p H c 1 < renewLoss p H c 0 ↔ c < p * (1 - p) * H := by
  rw [renew_step]
  simp

end Emergency

/-! ## 6. Models: every axiom of `Lex.Axioms` holds in each; they show the premises consistent and needed -/

section Models

/-! The world `humans n` of `n` individuals, `upto_humans`, `fin2_ne_succ`, `fin2_succ_ne` and the model builder
`build` moved to `Lex.Worlds`, unchanged. -/

/-! ### Retention models -/

/-- **Parameters of a retention model.** Two individuals: `0` holds the office, `1` is governed; in state `s` the
individual `s` is the bad actor (so the holder is bad with chance 1/2, and so is the governed one: G). The laws are
`true` (elections with standard `ρ`) and `false` (appointment for life); the holder's actions are `true` (comply, take
`ρ`) and `false` (take all, `X`). -/
structure RP where
  w₀ : ℝ
  g₀ : ℝ
  X : ℝ
  ρ : ℝ
  V : ℝ
  μ : ℝ
  h : ℝ
  ρ_nonneg : 0 ≤ ρ
  ρ_lt : ρ < X
  V_nonneg : 0 ≤ V
  μ_nonneg : 0 ≤ μ
  h_nonneg : 0 ≤ h
  top : w₀ + X + V ≤ 0
  g₀_nonpos : g₀ ≤ 0

namespace RP

variable (P : RP)

/-- What an action takes. -/
noncomputable def tk (a : Bool) : ℝ := if a then P.ρ else P.X

/-- The holder's weight in state `s`: bad in state `0`. -/
noncomputable def wt (s : Fin 2) : ℝ := 1 + if s = 0 then P.μ else 0

/-- The holder's best response: under elections it complies iff complying is worth the office. -/
noncomputable def act (l : Bool) (s : Fin 2) : Bool :=
  if l = true ∧ P.wt s * (P.X - P.ρ) ≤ P.V then true else false

/-- The office value the holder keeps. -/
noncomputable def keep (l a : Bool) : ℝ := if l = true then (if P.tk a ≤ P.ρ then P.V else 0) else P.V

/-- Welfare: the holder's base, take and office; the governed's base less the harm. -/
noncomputable def wel (l : Bool) (s b : Fin 2) : ℝ :=
  if b = 0 then P.w₀ + P.tk (P.act l s) + P.keep l (P.act l s) else P.g₀ - P.h * P.tk (P.act l s)

/-- Payoffs: the holder's include its malice in the bad state; the governed's do not depend on actions. -/
noncomputable def pay (l : Bool) (s b : Fin 2) (a : Bool) : ℝ :=
  if b = 0 then P.w₀ + P.wt s * P.tk a + P.keep l a else P.wel l s b

/-- Malice: the bad holder's gain from the harm itself. -/
noncomputable def mal (l : Bool) (s b : Fin 2) : ℝ :=
  if b = 0 then (if s = 0 then P.μ else 0) * P.tk (P.act l s) else 0

/-- Complying takes `ρ`. -/
theorem tk_true : P.tk true = P.ρ := by simp [tk]

/-- Taking all takes `X`. -/
theorem tk_false : P.tk false = P.X := by simp [tk]

/-- No action takes more than `X`. -/
theorem tk_le (a : Bool) : P.tk a ≤ P.X := by
  cases a
  · rw [tk_false]
  · rw [tk_true]; exact P.ρ_lt.le

/-- Every action takes something nonnegative. -/
theorem tk_nonneg (a : Bool) : 0 ≤ P.tk a := by
  cases a
  · rw [tk_false]; linarith [P.ρ_lt, P.ρ_nonneg]
  · rw [tk_true]; exact P.ρ_nonneg

/-- The holder's weight is positive. -/
theorem wt_pos (s : Fin 2) : 0 < P.wt s := by
  unfold wt; split_ifs <;> linarith [P.μ_nonneg]

/-- A complying holder keeps its office under either law. -/
theorem keep_true (l : Bool) : P.keep l true = P.V := by
  cases l <;> simp [keep, tk]

/-- Under elections, a holder that takes all loses its office. -/
theorem keep_false_elect : P.keep true false = 0 := by
  simp [keep, tk, not_le.2 P.ρ_lt]

/-- For life, a holder that takes all keeps its office. -/
theorem keep_false_life : P.keep false false = P.V := by simp [keep]

/-- The office kept is worth at most `V`. -/
theorem keep_le (l a : Bool) : P.keep l a ≤ P.V := by
  unfold keep; split_ifs <;> linarith [P.V_nonneg]

/-- For life, the holder takes all. -/
theorem act_life (s : Fin 2) : P.act false s = false := by simp [act]

/-- Under elections, the holder complies when complying is worth the office. -/
theorem act_elect_pos {s : Fin 2} (hc : P.wt s * (P.X - P.ρ) ≤ P.V) : P.act true s = true := by
  simp [act, hc]

/-- Under elections, the holder takes all when complying is not worth the office. -/
theorem act_elect_neg {s : Fin 2} (hc : ¬ P.wt s * (P.X - P.ρ) ≤ P.V) : P.act true s = false := by
  simp [act, hc]

/-- Welfare in a retention model is never positive, so it is minus a suffering. -/
theorem wel_nonpos (l : Bool) (s b : Fin 2) : P.wel l s b ≤ 0 := by
  unfold wel
  split_ifs
  · linarith [P.tk_le (P.act l s), P.keep_le l (P.act l s), P.top]
  · nlinarith [mul_nonneg P.h_nonneg (P.tk_nonneg (P.act l s)), P.g₀_nonpos]

/-- Malice is never negative (the core's `malice_nonneg`). -/
theorem mal_nonneg (l : Bool) (s b : Fin 2) : 0 ≤ P.mal l s b := by
  unfold mal
  split_ifs
  · exact mul_nonneg P.μ_nonneg (P.tk_nonneg _)
  · simp
  · exact le_rfl

/-- Good actors have no malice (the core's `malice_good`). -/
theorem mal_good (l : Bool) (s b : Fin 2) (h : ¬ s = b) : P.mal l s b = 0 := by
  unfold mal
  split_ifs with hb hs
  · exact absurd (hs.trans hb.symm) h
  · simp
  · rfl

/-- The payoff of what an actor does is its welfare plus its malice (the core's `payoff_act`). -/
theorem pay_act (l : Bool) (s b : Fin 2) : P.pay l s b (P.act l s) = -(-P.wel l s b) + P.mal l s b := by
  unfold pay wel mal wt
  split_ifs <;> ring

/-- Every actor's conduct is a best response (the core's `self_interest`, premise I). -/
theorem best (l : Bool) (s b : Fin 2) (a : Bool) : P.pay l s b a ≤ P.pay l s b (P.act l s) := by
  unfold pay
  split_ifs with hb
  · have hw := P.wt_pos s
    have hρ := P.ρ_lt
    have hV := P.V_nonneg
    cases l
    · rw [P.act_life]
      cases a
      · exact le_rfl
      · rw [P.tk_true, P.tk_false, P.keep_true, P.keep_false_life]
        nlinarith [mul_le_mul_of_nonneg_left hρ.le hw.le]
    · by_cases hc : P.wt s * (P.X - P.ρ) ≤ P.V
      · rw [P.act_elect_pos hc]
        cases a
        · rw [P.tk_true, P.tk_false, P.keep_true, P.keep_false_elect]
          nlinarith
        · exact le_rfl
      · rw [P.act_elect_neg hc]
        cases a
        · exact le_rfl
        · rw [P.tk_true, P.tk_false, P.keep_true, P.keep_false_elect]
          nlinarith
  · exact le_rfl

/-- **The retention model's contract.** Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev contract : Contract (humans 2) :=
  build Bool (Fin 2) Bool (fun _ => 1) (fun _ => one_pos) (fun s b => s = b) (fun s => ⟨s, rfl⟩)
    (fun s => ⟨s + 1, fin2_ne_succ s⟩) (fun b => ⟨⟨b, rfl⟩, b + 1, fin2_succ_ne b⟩)
    (fun b b' => by
      simp only [sum_filter, Fin.sum_univ_two]
      fin_cases b <;> fin_cases b' <;> simp)
    (fun l s b => -P.wel l s b) (fun l s b => neg_nonneg.2 (P.wel_nonpos l s b))
    (fun l s _ => P.act l s) P.pay P.mal P.mal_nonneg P.mal_good P.pay_act (fun l s b a => P.best l s b a)

/-- **The premise `Retention` holds in the retention model.** -/
noncomputable def ret : Retention P.contract where
  holder := 0
  holder_actor := trivial
  holder_selfish _ := trivial
  gov := {1}
  holder_not_gov := by decide
  elect := true
  life := false
  elect_feasible := Set.mem_univ _
  life_feasible := Set.mem_univ _
  take _ a := P.tk a
  X := P.X
  ρ := P.ρ
  V := P.V
  μ := P.μ
  h := P.h
  w₀ := P.w₀
  g₀ := P.g₀
  μ_nonneg := P.μ_nonneg
  h_nonneg := P.h_nonneg
  V_nonneg := P.V_nonneg
  take_le _ a := P.tk_le a
  can_comply := ⟨true, P.tk_true⟩
  can_grab _ := ⟨false, P.tk_false⟩
  payoff_elect s a := by
    show P.pay true s 0 a = _
    by_cases hs : s = 0
    · rw [ite_eq_left (show P.contract.bad s 0 from hs)]
      simp [pay, wt, keep, hs]
    · rw [ite_eq_right (show ¬ P.contract.bad s 0 from hs)]
      simp [pay, wt, keep, hs]
  payoff_life s a := by
    show P.pay false s 0 a = _
    by_cases hs : s = 0
    · rw [ite_eq_left (show P.contract.bad s 0 from hs)]
      simp [pay, wt, keep, hs]
    · rw [ite_eq_right (show ¬ P.contract.bad s 0 from hs)]
      simp [pay, wt, keep, hs]
  malice_elect s := by
    show P.mal true s 0 = _
    by_cases hs : s = 0
    · rw [ite_eq_left (show P.contract.bad s 0 from hs)]
      simp [mal, hs]
    · rw [ite_eq_right (show ¬ P.contract.bad s 0 from hs)]
      simp [mal, hs]
  malice_life s := by
    show P.mal false s 0 = _
    by_cases hs : s = 0
    · rw [ite_eq_left (show P.contract.bad s 0 from hs)]
      simp [mal, hs]
    · rw [ite_eq_right (show ¬ P.contract.bad s 0 from hs)]
      simp [mal, hs]
  welfare_gov_elect s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    show -(-P.wel true s 1) = _
    simp [wel]
  welfare_gov_life s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    show -(-P.wel false s 1) = _
    simp [wel]
  welfare_rest s b h0 h1 := by
    exfalso
    fin_cases b
    · exact h0 rfl
    · exact h1 (Finset.mem_singleton_self _)

/-- In a retention model the governed have total chance 1. -/
theorem ret_χG : P.ret.χG = 1 := by simp [Retention.χG, ret]

/-- In a retention model the states have total weight 2. -/
theorem ret_states : ∑ s ∈ P.contract.states, P.contract.prob s = 2 := by simp

end RP

/-- **Model A1**: holder at base `-4`, governed at `-1`, take `X = 1`, standard `ρ = 0`, office worth `V = 3`, malice
`μ = 1`, harm `h = 2`. Every holder meets the standard (`2 < 3`), taking is wasteful (`1 < 2`), and the disciplined
holder stays as well off as the governed (`-1 ≤ -1`). -/
noncomputable def A1 : RP where
  w₀ := -4
  g₀ := -1
  X := 1
  ρ := 0
  V := 3
  μ := 1
  h := 2
  ρ_nonneg := le_rfl
  ρ_lt := one_pos
  V_nonneg := by norm_num
  μ_nonneg := zero_le_one
  h_nonneg := by norm_num
  top := by norm_num
  g₀_nonpos := by norm_num

/-- **The premise of (a) is consistent.** In model A1 every axiom holds and every hypothesis of
`Retention.elect_superior` holds; so elections are superior to appointment for life, elections are justified, and
appointment for life is not.
Superseded under G3 by `A1_consistent3`. -/
theorem A1_consistent : A1.contract.Superior true false ∧ A1.contract.Justified true ∧
    ¬ A1.contract.Justified false := by
  have hV : (1 + A1.ret.μ) * (A1.ret.X - A1.ret.ρ) < A1.ret.V := by simp [RP.ret, A1]; norm_num
  have hρX : A1.ret.ρ < A1.ret.X := by simp [RP.ret, A1]
  have hw : A1.contract.chance A1.ret.holder < A1.ret.h * A1.ret.χG := by
    rw [A1.ret_χG]; simp [RP.ret, A1]
  have hp : A1.ret.g₀ - A1.ret.h * A1.ret.ρ ≤ A1.ret.w₀ + A1.ret.ρ + A1.ret.V := by simp [RP.ret, A1]; norm_num
  have hs : A1.contract.Superior true false := A1.ret.elect_superior hV hρX hw hp
  refine ⟨hs, ⟨Set.mem_univ _, fun l _ => ?_⟩, A1.ret.life_not_justified hV hρX hw hp⟩
  cases l
  · exact superior_asymm hs
  · exact superior_irrefl _

/-- **Model A2**: as A1 but the holder is poor (`w₀ = -10`) and the governed are not (`g₀ = 0`), with `V = 2`,
`μ = 1/2`. Every holder meets the standard and taking is wasteful, but the disciplined holder ends worse off than the
governed. -/
noncomputable def A2 : RP where
  w₀ := -10
  g₀ := 0
  X := 1
  ρ := 0
  V := 2
  μ := 1 / 2
  h := 2
  ρ_nonneg := le_rfl
  ρ_lt := one_pos
  V_nonneg := by norm_num
  μ_nonneg := by norm_num
  h_nonneg := by norm_num
  top := by norm_num
  g₀_nonpos := le_rfl

/-- **The premise "the holder stays at least as well off as the governed" is needed** for (a) for every chooser. In
model A2 every axiom holds, every other hypothesis of `Retention.elect_superior` holds (the standard is met, taking
is wasteful), the utilitarian prefers elections, yet appointment for life is justified: the chooser
`min (·) (-15/2)` prefers it. For such offices the result holds for utilitarian choosers only.
Superseded under G3 by `A2_life_justified3`. -/
theorem A2_life_justified : (1 + A2.ret.μ) * (A2.ret.X - A2.ret.ρ) < A2.ret.V ∧
    A2.contract.chance A2.ret.holder < A2.ret.h * A2.ret.χG ∧
    ¬ (A2.ret.g₀ - A2.ret.h * A2.ret.ρ ≤ A2.ret.w₀ + A2.ret.ρ + A2.ret.V) ∧
    A2.contract.Justified false := by
  have hV : (1 + A2.ret.μ) * (A2.ret.X - A2.ret.ρ) < A2.ret.V := by simp [RP.ret, A2]; norm_num
  refine ⟨hV, by rw [A2.ret_χG]; simp [RP.ret, A2], by simp [RP.ret, A2]; norm_num,
    Set.mem_univ _, fun l _ => ?_⟩
  cases l
  · exact superior_irrefl _
  · refine not_superior_of_delta (l := A2.ret.life) (l' := A2.ret.elect) _
      (fun s b hb => (A2.ret.same_outside s b hb).symm) (chooser_min (-15 / 2)) ?_
    rw [delta_swap, A2.ret.delta_eq hV, A2.ret_states]
    simp only [Retention.gainK, A2.ret_χG]
    simp [RP.ret, A2]
    norm_num [min_def]

/-- **Model A3**: as A1 but harm per unit taken is only `h = 1/2` (and the governed start at `-2`). Every holder
meets the standard and the disciplined holder stays at least as well off as the governed, but taking is not
wasteful behind the veil (`χ_o = 1 > h χ_G = 1/2`). -/
noncomputable def A3 : RP where
  w₀ := -4
  g₀ := -2
  X := 1
  ρ := 0
  V := 3
  μ := 1
  h := 1 / 2
  ρ_nonneg := le_rfl
  ρ_lt := one_pos
  V_nonneg := by norm_num
  μ_nonneg := zero_le_one
  h_nonneg := by norm_num
  top := by norm_num
  g₀_nonpos := by norm_num

/-- **The premise "taking is wasteful behind the veil" is needed** for (a). In model A3 every axiom holds, every
other hypothesis of `Retention.elect_superior` holds, yet appointment for life is justified: the utilitarian prefers
it.
Superseded under G3 by `A3_life_justified3`. -/
theorem A3_life_justified : (1 + A3.ret.μ) * (A3.ret.X - A3.ret.ρ) < A3.ret.V ∧
    (A3.ret.g₀ - A3.ret.h * A3.ret.ρ ≤ A3.ret.w₀ + A3.ret.ρ + A3.ret.V) ∧
    ¬ (A3.contract.chance A3.ret.holder < A3.ret.h * A3.ret.χG) ∧
    A3.contract.Justified false := by
  have hV : (1 + A3.ret.μ) * (A3.ret.X - A3.ret.ρ) < A3.ret.V := by simp [RP.ret, A3]; norm_num
  refine ⟨hV, by simp [RP.ret, A3]; norm_num, by rw [A3.ret_χG]; simp [RP.ret, A3]; norm_num,
    Set.mem_univ _, fun l _ => ?_⟩
  cases l
  · exact superior_irrefl _
  · refine not_superior_of_delta (l := A3.ret.life) (l' := A3.ret.elect) _
      (fun s b hb => (A3.ret.same_outside s b hb).symm) chooser_id ?_
    rw [delta_swap, A3.ret.delta_eq hV, A3.ret.gainK_id, A3.ret_states, A3.ret_χG]
    simp [RP.ret, A3]
    norm_num

/-- **Model A4**: as A1 but the office is worth only `V = 1/2` (governed at `-3`, holder at `-2`). Taking is
wasteful and the holder stays better off, but no holder meets the standard (`1/2 < 1`). -/
noncomputable def A4 : RP where
  w₀ := -2
  g₀ := -3
  X := 1
  ρ := 0
  V := 1 / 2
  μ := 1
  h := 2
  ρ_nonneg := le_rfl
  ρ_lt := one_pos
  V_nonneg := by norm_num
  μ_nonneg := zero_le_one
  h_nonneg := by norm_num
  top := by norm_num
  g₀_nonpos := by norm_num

/-- **The incentive condition is needed** for (a): a standard no one will meet is worse than none. In model A4 every
axiom holds, taking is wasteful and the holder stays better off, but no holder meets the standard; appointment for
life is then superior to elections, for every chooser, and elections are not justified.
Superseded under G3 by `A4_elect_not_justified3`. -/
theorem A4_elect_not_justified : A4.contract.chance A4.ret.holder < A4.ret.h * A4.ret.χG ∧
    (A4.ret.g₀ - A4.ret.h * A4.ret.ρ ≤ A4.ret.w₀ + A4.ret.ρ + A4.ret.V) ∧
    A4.contract.Superior false true ∧ ¬ A4.contract.Justified true := by
  have hV : A4.ret.V < A4.ret.X - A4.ret.ρ := by simp [RP.ret, A4]; norm_num
  have hV0 : 0 < A4.ret.V := by simp [RP.ret, A4]
  have hs : A4.contract.Superior false true := A4.ret.life_superior_of_weak hV hV0
  exact ⟨by rw [A4.ret_χG]; simp [RP.ret, A4], by simp [RP.ret, A4]; norm_num, hs,
    fun hj => hj.2 false (Set.mem_univ _) hs⟩

/-! ### Removal models -/

/-- **Parameters of a removal model.** Two individuals: `0` holds the office, `1` is governed. A state `(k, e)` says
which of them is bad (`k`) and what evidence the removing body sees (`e`), with chance `q k e` (each is bad with the
same total chance). Every removal rule `Finset E` is a feasible law. -/
structure QP (E : Type) [Fintype E] where
  q : Fin 2 → E → ℝ
  q_pos : ∀ k e, 0 < q k e
  q_sym : ∑ e, q 0 e = ∑ e, q 1 e
  w : ℝ
  g : ℝ
  L : ℝ
  H : ℝ
  L_pos : 0 < L
  H_nonneg : 0 ≤ H
  w_nonpos : w ≤ 0
  g_nonpos : g ≤ 0

namespace QP

variable {E : Type} [Fintype E] [Nonempty E] [DecidableEq E] (Q : QP E)

/-- Welfare: the holder loses `L` when removed; the governed lose `H` when a bad holder stays. -/
noncomputable def wel (r : Finset E) (s : Fin 2 × E) (b : Fin 2) : ℝ :=
  if b = 0 then Q.w - (if s.2 ∈ r then Q.L else 0) else Q.g - (if s.1 = 0 ∧ s.2 ∉ r then Q.H else 0)

omit [Nonempty E] in
theorem wel_nonpos (r : Finset E) (s : Fin 2 × E) (b : Fin 2) : Q.wel r s b ≤ 0 := by
  unfold wel
  have := Q.L_pos
  have := Q.H_nonneg
  have := Q.w_nonpos
  have := Q.g_nonpos
  split_ifs <;> linarith

/-- **The removal model's contract.** Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev contract : Contract (humans 2) :=
  build (Finset E) (Fin 2 × E) Unit (fun s => Q.q s.1 s.2) (fun s => Q.q_pos s.1 s.2) (fun s b => s.1 = b)
    (fun s => ⟨s.1, rfl⟩) (fun s => ⟨s.1 + 1, fin2_ne_succ s.1⟩)
    (fun b => ⟨⟨(b, Classical.arbitrary E), rfl⟩, (b + 1, Classical.arbitrary E), fin2_succ_ne b⟩)
    (fun b b' => by
      simp only [sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases b <;> fin_cases b' <;> simp [Q.q_sym])
    (fun r s b => -Q.wel r s b) (fun r s b => neg_nonneg.2 (Q.wel_nonpos r s b))
    (fun _ _ _ => ()) (fun r s b _ => Q.wel r s b) (fun _ _ _ => 0) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => rfl) (fun r s b => by simp) (fun _ _ _ _ => le_rfl)

/-- **The premise `Removal` holds in the removal model.** -/
noncomputable def rem : Removal Q.contract E where
  holder := 0
  holder_actor := trivial
  gov := {1}
  holder_not_gov := by decide
  ev s := s.2
  law r := r
  law_feasible _ := Set.mem_univ _
  w := Q.w
  g := Q.g
  L := Q.L
  H := Q.H
  L_pos := Q.L_pos
  H_nonneg := Q.H_nonneg
  welfare_holder r s := by
    show -(-Q.wel r s 0) = _
    simp [wel]
  welfare_gov r s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    have e : Q.contract.welfare r s 1 = Q.g - if s.1 = 0 ∧ s.2 ∉ r then Q.H else 0 := by
      show -(-Q.wel r s 1) = _
      simp [wel]
    rw [e]
    split_ifs <;> rfl
  welfare_rest r r' s b h0 h1 := by
    exfalso
    fin_cases b
    · exact h0 rfl
    · exact h1 (Finset.mem_singleton_self _)

/-- In a removal model, the value of a rule to a chooser. -/
theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (r : Finset E) :
    Q.contract.value T φ r = ∑ s : Fin 2 × E, ∑ b : Fin 2, Q.q s.1 s.2 * φ (Q.wel r s b) := by
  simp [Contract.value, upto_humans]

end QP

/-- The chances of model R1: the evidence `true` is nine times as likely when the holder is bad. -/
noncomputable def q1 (k : Fin 2) (e : Bool) : ℝ := if k = 0 then (if e then 9 else 1) else (if e then 1 else 9)

/-- **Model R1**: removal on evidence. The holder is at `0` and loses `L = 1` if removed; the governed are at `-1`
and lose `H = 3` if a bad holder stays. Incriminating evidence (`true`) has posterior chance of badness `9/10`. -/
noncomputable def R1 : QP Bool where
  q := q1
  q_pos k e := by unfold q1; split_ifs <;> norm_num
  q_sym := by simp [q1]; norm_num
  w := 0
  g := -1
  L := 1
  H := 3
  L_pos := one_pos
  H_nonneg := by norm_num
  w_nonpos := le_rfl
  g_nonpos := by norm_num

/-- In model R1, the utilitarian value of a removal rule: `-33` for removing on `true` alone, less for every other rule. -/
theorem R1_wel_sum (r : Finset Bool) :
    ∑ s : Fin 2 × Bool, ∑ b : Fin 2, R1.q s.1 s.2 * R1.wel r s b =
      -20 - (if true ∈ r then 10 else 27) - (if false ∈ r then 10 else 3) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, QP.wel, R1, q1]
  by_cases ht : true ∈ r <;> by_cases hf : false ∈ r <;> simp [ht, hf] <;> norm_num

/-- In model R1, the weight of "bad holder, incriminating evidence" is 9. -/
theorem R1_pB : R1.rem.pB true = 9 := by
  unfold Removal.pB
  rw [Finset.sum_filter]
  simp [QP.rem, R1, q1, Fintype.sum_prod_type]

/-- In model R1, the weight of "good holder, incriminating evidence" is 1. -/
theorem R1_pG : R1.rem.pG true = 1 := by
  unfold Removal.pG
  rw [Finset.sum_filter]
  simp [QP.rem, R1, q1, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- In model R1 the governed have total chance 1. -/
theorem R1_χG : R1.rem.χG = 1 := by simp [Removal.χG, QP.rem]

/-- **The premise of (c) is consistent, and its conclusions are not vacuous.** In model R1 every axiom holds, removal
on the incriminating evidence gains (`net true = 17 > 0`), and the governed harmed are no better off than a removed
holder. So never removing is not justified, every justified rule removes on `true`, and the rule "remove on `true`"
is justified.
Superseded under G3 by `R1_consistent3`. -/
theorem R1_consistent : R1.rem.net true = 17 ∧ R1.rem.g ≤ R1.rem.w - R1.rem.L ∧
    ¬ R1.contract.Justified (∅ : Finset Bool) ∧
    (∀ r : Finset Bool, R1.contract.Justified r → true ∈ r) ∧ R1.contract.Justified ({true} : Finset Bool) := by
  have h17 : R1.rem.net true = 17 := by
    rw [Removal.net_eq, R1_pB, R1_pG, R1_χG]
    simp [QP.rem, R1]
    norm_num
  have hnet : 0 < R1.rem.net true := by rw [h17]; norm_num
  have hprog : R1.rem.g ≤ R1.rem.w - R1.rem.L := by simp [QP.rem, R1]
  refine ⟨h17, hprog, R1.rem.keep_not_justified hprog hnet,
    fun r hj => R1.rem.justified_removes hprog hj hnet, Set.mem_univ _, fun r _ => ?_⟩
  by_cases hr : r = {true}
  · subst hr
    exact superior_irrefl _
  · apply not_superior_of_lt chooser_id
    refine Filter.Eventually.of_forall fun T => ?_
    simp only [QP.value_eq, id, R1_wel_sum]
    by_cases ht : true ∈ r <;> by_cases hf : false ∈ r
    · simp [ht, hf]; norm_num
    · exact absurd (by ext x; cases x <;> simp [ht, hf]) hr
    · simp [ht, hf]; norm_num
    · simp [ht, hf]; norm_num

/-- **Model R2**: bad holders do no harm (`H = 0`); otherwise as a one-evidence version of R1 (holder at `0` losing
`L = 1`, governed at `-1`). -/
noncomputable def R2 : QP Unit where
  q _ _ := 1
  q_pos _ _ := one_pos
  q_sym := rfl
  w := 0
  g := -1
  L := 1
  H := 0
  L_pos := one_pos
  H_nonneg := le_rfl
  w_nonpos := le_rfl
  g_nonpos := by norm_num

/-- **Premise G is needed for (c)**: if bad holders do no harm, removal only costs. In model R2 every axiom holds and
the governed are no better off than a removed holder, yet never removing is justified.
Superseded under G3 by `R2_keep_justified3`. -/
theorem R2_keep_justified : R2.rem.g ≤ R2.rem.w - R2.rem.L ∧ R2.contract.Justified (∅ : Finset Unit) := by
  refine ⟨by simp [QP.rem, R2], Set.mem_univ _, fun r _ => ?_⟩
  exact Contract.not_superior_of_le fun s b => R2.rem.harmless_le rfl r s b

/-- **Model R3**: one kind of evidence; the holder is poor (`w = -5`, losing `L = 1` if removed) and the governed
are not (`g = 0`, losing `H = 3` if a bad holder stays). -/
noncomputable def R3 : QP Unit where
  q _ _ := 1
  q_pos _ _ := one_pos
  q_sym := rfl
  w := -5
  g := 0
  L := 1
  H := 3
  L_pos := one_pos
  H_nonneg := by norm_num
  w_nonpos := by norm_num
  g_nonpos := le_rfl

/-- **The premise `g ≤ w - L` is needed for (c) for every chooser.** In model R3 every axiom holds and removal gains
for the utilitarian (`net () = 1 > 0`), but a removed holder ends worse off than the governed it would harm; never
removing is then justified: the chooser `min (·) (-5)` prefers it. For such offices the result holds for utilitarian
choosers only.
Superseded under G3 by `R3_keep_justified3`. -/
theorem R3_keep_justified : R3.rem.net () = 1 ∧ ¬ (R3.rem.g ≤ R3.rem.w - R3.rem.L) ∧
    R3.contract.Justified (∅ : Finset Unit) := by
  have hB : R3.rem.pB () = 1 := by
    unfold Removal.pB
    rw [Finset.sum_filter]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.univ_unit, Finset.sum_singleton]
    simp [QP.rem, R3]
  have hG : R3.rem.pG () = 1 := by
    unfold Removal.pG
    rw [Finset.sum_filter]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.univ_unit, Finset.sum_singleton]
    simp [QP.rem, R3]
  have hχ : R3.rem.χG = 1 := by simp [Removal.χG, QP.rem]
  have hnet : R3.rem.net () = 1 := by
    rw [Removal.net_eq, hB, hG, hχ]
    simp [QP.rem, R3]
    norm_num
  refine ⟨hnet, by norm_num [QP.rem, R3], Set.mem_univ _, fun r _ => ?_⟩
  rcases Finset.eq_empty_or_nonempty r with h | ⟨u, hu⟩
  · subst h
    exact superior_irrefl _
  · have hr : r = univ := eq_univ_of_forall fun x => by cases x; cases u; exact hu
    subst hr
    apply not_superior_of_lt (chooser_min (-5))
    refine Filter.Eventually.of_forall fun T => ?_
    simp only [QP.value_eq]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, QP.wel, R3]
    norm_num [min_def]

/-! ### G3: the retention and removal models with three individuals

The models above have two individuals, one of them bad in each state, so each is bad with chance one half: G3 (bad
actors a minority, the core's `BadMinority`) fails in them (`BadMinority.not_two`). Here each is restated over
`humans 3` with one bad actor per state (each bad with chance one third): the holder `0`, the governed `1`, and a third
individual `2` whom the office does not touch; G3 holds in each (`RP.badMinority3`, `QP.badMinority3`). The retention
models are built with `Worlds.buildOneBad`, the removal models with `Worlds.build` (their states carry evidence).
Every conclusion is the original's. Only the numbers change where a chance enters: the states weigh 3 in all, not 2
(`RP.ret3_states`), and in the removal models a good holder is twice as likely as a bad one, so the evidence's
distribution given a good holder (`q 1`) is used in both states where the holder is good (`QP.q3`). Model R3 needs a
larger harm (`H = 4` instead of `3`) for removal to gain for the utilitarian (`R3h`): at `H = 3` it only breaks
even with three individuals. -/

namespace RP

variable (P : RP)

/-- The holder's weight in state `s` among three: bad in state `0`. -/
noncomputable def wt3 (s : Fin 3) : ℝ := 1 + if s = 0 then P.μ else 0

/-- The holder's best response among three individuals: under elections it complies iff complying is worth the
office. -/
noncomputable def act3 (l : Bool) (s : Fin 3) : Bool :=
  if l = true ∧ P.wt3 s * (P.X - P.ρ) ≤ P.V then true else false

/-- Welfare with three individuals: the holder's base, take and office; the governed's base less the harm; the third
individual is untouched. -/
noncomputable def wel3 (l : Bool) (s b : Fin 3) : ℝ :=
  if b = 0 then P.w₀ + P.tk (P.act3 l s) + P.keep l (P.act3 l s)
  else if b = 1 then P.g₀ - P.h * P.tk (P.act3 l s) else 0

/-- Payoffs with three individuals: the holder's include its malice in the bad state. -/
noncomputable def pay3 (l : Bool) (s b : Fin 3) (a : Bool) : ℝ :=
  if b = 0 then P.w₀ + P.wt3 s * P.tk a + P.keep l a else P.wel3 l s b

/-- Malice with three individuals: the bad holder's gain from the harm itself. -/
noncomputable def mal3 (l : Bool) (s b : Fin 3) : ℝ :=
  if b = 0 then (if s = 0 then P.μ else 0) * P.tk (P.act3 l s) else 0

theorem wt3_pos (s : Fin 3) : 0 < P.wt3 s := by
  unfold wt3; split_ifs <;> linarith [P.μ_nonneg]

theorem act3_life (s : Fin 3) : P.act3 false s = false := by simp [act3]

theorem act3_elect_pos {s : Fin 3} (hc : P.wt3 s * (P.X - P.ρ) ≤ P.V) : P.act3 true s = true := by
  simp [act3, hc]

theorem act3_elect_neg {s : Fin 3} (hc : ¬ P.wt3 s * (P.X - P.ρ) ≤ P.V) : P.act3 true s = false := by
  simp [act3, hc]

theorem wel3_nonpos (l : Bool) (s b : Fin 3) : P.wel3 l s b ≤ 0 := by
  unfold wel3
  split_ifs
  · linarith [P.tk_le (P.act3 l s), P.keep_le l (P.act3 l s), P.top]
  · nlinarith [mul_nonneg P.h_nonneg (P.tk_nonneg (P.act3 l s)), P.g₀_nonpos]
  · exact le_rfl

theorem mal3_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ P.mal3 l s b := by
  unfold mal3
  split_ifs
  · exact mul_nonneg P.μ_nonneg (P.tk_nonneg _)
  · simp
  · exact le_rfl

theorem mal3_good (l : Bool) (s b : Fin 3) (h : ¬ Worlds.oneBad 3 s b) : P.mal3 l s b = 0 := by
  unfold mal3
  split_ifs with hb hs
  · exact absurd (hb.trans hs.symm) h
  · simp
  · rfl

theorem pay3_act (l : Bool) (s b : Fin 3) : P.pay3 l s b (P.act3 l s) = -(-P.wel3 l s b) + P.mal3 l s b := by
  unfold pay3 wel3 mal3 wt3
  split_ifs <;> ring

theorem best3 (l : Bool) (s b : Fin 3) (a : Bool) : P.pay3 l s b a ≤ P.pay3 l s b (P.act3 l s) := by
  unfold pay3
  split_ifs with hb
  · have hw := P.wt3_pos s
    have hρ := P.ρ_lt
    have hV := P.V_nonneg
    cases l
    · rw [P.act3_life]
      cases a
      · exact le_rfl
      · rw [P.tk_true, P.tk_false, P.keep_true, P.keep_false_life]
        nlinarith [mul_le_mul_of_nonneg_left hρ.le hw.le]
    · by_cases hc : P.wt3 s * (P.X - P.ρ) ≤ P.V
      · rw [P.act3_elect_pos hc]
        cases a
        · rw [P.tk_true, P.tk_false, P.keep_true, P.keep_false_elect]
          nlinarith
        · exact le_rfl
      · rw [P.act3_elect_neg hc]
        cases a
        · exact le_rfl
        · rw [P.tk_true, P.tk_false, P.keep_true, P.keep_false_elect]
          nlinarith
  · exact le_rfl

/-- **The retention model's contract with three individuals** (`Worlds.buildOneBad`). Every axiom of `Lex.Axioms`
holds. -/
noncomputable abbrev contract3 : Contract (humans 3) :=
  Worlds.buildOneBad (n := 3) (by norm_num) Bool Bool (fun l s b => -P.wel3 l s b)
    (fun l s b => neg_nonneg.2 (P.wel3_nonpos l s b)) (fun l s _ => P.act3 l s) P.pay3 P.mal3 P.mal3_nonneg
    P.mal3_good P.pay3_act (fun l s b a => P.best3 l s b a)

/-- **G3 holds in the retention model with three individuals.** -/
theorem badMinority3 : BadMinority P.contract3 :=
  BadMinority.of_unique (by simp) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩

/-- **The premise `Retention` holds in the retention model with three individuals.** -/
noncomputable def ret3 : Retention P.contract3 where
  holder := 0
  holder_actor := trivial
  holder_selfish _ := trivial
  gov := {1}
  holder_not_gov := by decide
  elect := true
  life := false
  elect_feasible := Set.mem_univ _
  life_feasible := Set.mem_univ _
  take _ a := P.tk a
  X := P.X
  ρ := P.ρ
  V := P.V
  μ := P.μ
  h := P.h
  w₀ := P.w₀
  g₀ := P.g₀
  μ_nonneg := P.μ_nonneg
  h_nonneg := P.h_nonneg
  V_nonneg := P.V_nonneg
  take_le _ a := P.tk_le a
  can_comply := ⟨true, P.tk_true⟩
  can_grab _ := ⟨false, P.tk_false⟩
  payoff_elect s a := by
    show P.pay3 true s 0 a = _
    by_cases hs : s = 0
    · rw [ite_eq_left (show P.contract3.bad s 0 from hs.symm)]
      simp [pay3, wt3, keep, hs]
    · rw [ite_eq_right (show ¬ P.contract3.bad s 0 from fun h => hs h.symm)]
      simp [pay3, wt3, keep, hs]
  payoff_life s a := by
    show P.pay3 false s 0 a = _
    by_cases hs : s = 0
    · rw [ite_eq_left (show P.contract3.bad s 0 from hs.symm)]
      simp [pay3, wt3, keep, hs]
    · rw [ite_eq_right (show ¬ P.contract3.bad s 0 from fun h => hs h.symm)]
      simp [pay3, wt3, keep, hs]
  malice_elect s := by
    show P.mal3 true s 0 = _
    by_cases hs : s = 0
    · rw [ite_eq_left (show P.contract3.bad s 0 from hs.symm)]
      simp [mal3, hs]
    · rw [ite_eq_right (show ¬ P.contract3.bad s 0 from fun h => hs h.symm)]
      simp [mal3, hs]
  malice_life s := by
    show P.mal3 false s 0 = _
    by_cases hs : s = 0
    · rw [ite_eq_left (show P.contract3.bad s 0 from hs.symm)]
      simp [mal3, hs]
    · rw [ite_eq_right (show ¬ P.contract3.bad s 0 from fun h => hs h.symm)]
      simp [mal3, hs]
  welfare_gov_elect s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    show -(-P.wel3 true s 1) = _
    simp [wel3]
  welfare_gov_life s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    show -(-P.wel3 false s 1) = _
    simp [wel3]
  welfare_rest s b h0 h1 := by
    fin_cases b
    · exact absurd rfl h0
    · exact absurd (Finset.mem_singleton_self _) h1
    · show -(-P.wel3 true s 2) = -(-P.wel3 false s 2)
      simp [wel3]

theorem ret3_χG : P.ret3.χG = 1 := by simp [Retention.χG, ret3]

/-- With three individuals the states weigh 3 in all. -/
theorem ret3_states : ∑ s ∈ P.contract3.states, P.contract3.prob s = 3 := by simp

end RP

/-- **The premise of (a) is consistent with G3** (model A1 with three individuals): elections are superior to
appointment for life, elections are justified, and appointment for life is not. -/
theorem A1_consistent3 : BadMinority A1.contract3 ∧ A1.contract3.Superior true false ∧
    A1.contract3.Justified true ∧ ¬ A1.contract3.Justified false := by
  have hV : (1 + A1.ret3.μ) * (A1.ret3.X - A1.ret3.ρ) < A1.ret3.V := by simp [RP.ret3, A1]; norm_num
  have hρX : A1.ret3.ρ < A1.ret3.X := by simp [RP.ret3, A1]
  have hw : A1.contract3.chance A1.ret3.holder < A1.ret3.h * A1.ret3.χG := by
    rw [A1.ret3_χG]; simp [RP.ret3, A1]
  have hp : A1.ret3.g₀ - A1.ret3.h * A1.ret3.ρ ≤ A1.ret3.w₀ + A1.ret3.ρ + A1.ret3.V := by
    simp [RP.ret3, A1]; norm_num
  have hs : A1.contract3.Superior true false := A1.ret3.elect_superior hV hρX hw hp
  refine ⟨A1.badMinority3, hs, ⟨Set.mem_univ _, fun l _ => ?_⟩, A1.ret3.life_not_justified hV hρX hw hp⟩
  cases l
  · exact superior_asymm hs
  · exact superior_irrefl _

/-- **The premise "the holder stays at least as well off as the governed" is needed, with G3** (model A2 with three
individuals): every other hypothesis of `Retention.elect_superior` holds, yet appointment for life is justified (the
chooser `min (·) (-15/2)` prefers it). -/
theorem A2_life_justified3 : BadMinority A2.contract3 ∧
    (1 + A2.ret3.μ) * (A2.ret3.X - A2.ret3.ρ) < A2.ret3.V ∧
    A2.contract3.chance A2.ret3.holder < A2.ret3.h * A2.ret3.χG ∧
    ¬ (A2.ret3.g₀ - A2.ret3.h * A2.ret3.ρ ≤ A2.ret3.w₀ + A2.ret3.ρ + A2.ret3.V) ∧
    A2.contract3.Justified false := by
  have hV : (1 + A2.ret3.μ) * (A2.ret3.X - A2.ret3.ρ) < A2.ret3.V := by simp [RP.ret3, A2]; norm_num
  refine ⟨A2.badMinority3, hV, by rw [A2.ret3_χG]; simp [RP.ret3, A2], by simp [RP.ret3, A2]; norm_num,
    Set.mem_univ _, fun l _ => ?_⟩
  cases l
  · exact superior_irrefl _
  · refine not_superior_of_delta (l := A2.ret3.life) (l' := A2.ret3.elect) _
      (fun s b hb => (A2.ret3.same_outside s b hb).symm) (chooser_min (-15 / 2)) ?_
    rw [delta_swap, A2.ret3.delta_eq hV, A2.ret3_states]
    simp only [Retention.gainK, A2.ret3_χG]
    simp [RP.ret3, A2]
    norm_num [min_def]

/-- **The premise "taking is wasteful behind the veil" is needed, with G3** (model A3 with three individuals): every
other hypothesis of `Retention.elect_superior` holds, yet appointment for life is justified (the utilitarian prefers
it). -/
theorem A3_life_justified3 : BadMinority A3.contract3 ∧
    (1 + A3.ret3.μ) * (A3.ret3.X - A3.ret3.ρ) < A3.ret3.V ∧
    (A3.ret3.g₀ - A3.ret3.h * A3.ret3.ρ ≤ A3.ret3.w₀ + A3.ret3.ρ + A3.ret3.V) ∧
    ¬ (A3.contract3.chance A3.ret3.holder < A3.ret3.h * A3.ret3.χG) ∧
    A3.contract3.Justified false := by
  have hV : (1 + A3.ret3.μ) * (A3.ret3.X - A3.ret3.ρ) < A3.ret3.V := by simp [RP.ret3, A3]; norm_num
  refine ⟨A3.badMinority3, hV, by simp [RP.ret3, A3]; norm_num, by rw [A3.ret3_χG]; simp [RP.ret3, A3]; norm_num,
    Set.mem_univ _, fun l _ => ?_⟩
  cases l
  · exact superior_irrefl _
  · refine not_superior_of_delta (l := A3.ret3.life) (l' := A3.ret3.elect) _
      (fun s b hb => (A3.ret3.same_outside s b hb).symm) chooser_id ?_
    rw [delta_swap, A3.ret3.delta_eq hV, A3.ret3.gainK_id, A3.ret3_states, A3.ret3_χG]
    simp [RP.ret3, A3]
    norm_num

/-- **The incentive condition is needed, with G3** (model A4 with three individuals): a standard no one will meet is
worse than none; appointment for life is superior to elections, for every chooser, and elections are not
justified. -/
theorem A4_elect_not_justified3 : BadMinority A4.contract3 ∧
    A4.contract3.chance A4.ret3.holder < A4.ret3.h * A4.ret3.χG ∧
    (A4.ret3.g₀ - A4.ret3.h * A4.ret3.ρ ≤ A4.ret3.w₀ + A4.ret3.ρ + A4.ret3.V) ∧
    A4.contract3.Superior false true ∧ ¬ A4.contract3.Justified true := by
  have hV : A4.ret3.V < A4.ret3.X - A4.ret3.ρ := by simp [RP.ret3, A4]; norm_num
  have hV0 : 0 < A4.ret3.V := by simp [RP.ret3, A4]
  have hs : A4.contract3.Superior false true := A4.ret3.life_superior_of_weak hV hV0
  exact ⟨A4.badMinority3, by rw [A4.ret3_χG]; simp [RP.ret3, A4], by simp [RP.ret3, A4]; norm_num, hs,
    fun hj => hj.2 false (Set.mem_univ _) hs⟩

namespace QP

variable {E : Type} [Fintype E] [Nonempty E] [DecidableEq E] (Q : QP E)

/-- The chance of a state among three individuals: the evidence follows the holder, `q 0` where it is bad (state
`0`), `q 1` where it is good (states `1` and `2`). -/
noncomputable def q3 (k : Fin 3) (e : E) : ℝ := if k = 0 then Q.q 0 e else Q.q 1 e

omit [Nonempty E] [DecidableEq E] in
theorem q3_pos (k : Fin 3) (e : E) : 0 < Q.q3 k e := by
  unfold q3; split_ifs <;> exact Q.q_pos _ e

/-- Welfare among three individuals: the holder loses `L` when removed; the governed lose `H` when a bad holder
stays; the third individual is untouched. -/
noncomputable def wel3 (r : Finset E) (s : Fin 3 × E) (b : Fin 3) : ℝ :=
  if b = 0 then Q.w - (if s.2 ∈ r then Q.L else 0)
  else if b = 1 then Q.g - (if s.1 = 0 ∧ s.2 ∉ r then Q.H else 0) else 0

omit [Nonempty E] in
theorem wel3_nonpos (r : Finset E) (s : Fin 3 × E) (b : Fin 3) : Q.wel3 r s b ≤ 0 := by
  unfold wel3
  have := Q.L_pos
  have := Q.H_nonneg
  have := Q.w_nonpos
  have := Q.g_nonpos
  split_ifs <;> linarith

/-- **The removal model's contract with three individuals** (`Worlds.build`; in state `(k, e)` the individual `k` is
bad and the evidence is `e`). Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev contract3 : Contract (humans 3) :=
  build (Finset E) (Fin 3 × E) Unit (fun s => Q.q3 s.1 s.2) (fun s => Q.q3_pos s.1 s.2) (fun s b => s.1 = b)
    (fun s => ⟨s.1, rfl⟩) (fun s => ⟨s.1 + 1, fun h => Worlds.fin3_succ_ne s.1 h.symm⟩)
    (fun b => ⟨⟨(b, Classical.arbitrary E), rfl⟩, (b + 1, Classical.arbitrary E), Worlds.fin3_succ_ne b⟩)
    (fun b b' => by
      simp only [sum_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
      fin_cases b <;> fin_cases b' <;> simp [q3, Q.q_sym])
    (fun r s b => -Q.wel3 r s b) (fun r s b => neg_nonneg.2 (Q.wel3_nonpos r s b))
    (fun _ _ _ => ()) (fun r s b _ => Q.wel3 r s b) (fun _ _ _ => 0) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => rfl) (fun r s b => by simp) (fun _ _ _ _ => le_rfl)

/-- **G3 holds in the removal model with three individuals.** -/
theorem badMinority3 : BadMinority Q.contract3 :=
  BadMinority.of_unique (by simp) (fun _ => trivial) fun s => ⟨s.1, rfl, fun _ h => h.symm⟩

/-- **The premise `Removal` holds in the removal model with three individuals.** -/
noncomputable def rem3 : Removal Q.contract3 E where
  holder := 0
  holder_actor := trivial
  gov := {1}
  holder_not_gov := by decide
  ev s := s.2
  law r := r
  law_feasible _ := Set.mem_univ _
  w := Q.w
  g := Q.g
  L := Q.L
  H := Q.H
  L_pos := Q.L_pos
  H_nonneg := Q.H_nonneg
  welfare_holder r s := by
    show -(-Q.wel3 r s 0) = _
    simp [wel3]
  welfare_gov r s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    have e : Q.contract3.welfare r s 1 = Q.g - if s.1 = 0 ∧ s.2 ∉ r then Q.H else 0 := by
      show -(-Q.wel3 r s 1) = _
      simp [wel3]
    rw [e]
    split_ifs <;> rfl
  welfare_rest r r' s b h0 h1 := by
    fin_cases b
    · exact absurd rfl h0
    · exact absurd (Finset.mem_singleton_self _) h1
    · show -(-Q.wel3 r s 2) = -(-Q.wel3 r' s 2)
      simp [wel3]

/-- In a removal model with three individuals, the value of a rule to a chooser. -/
theorem value_eq3 (T : ℕ) (φ : ℝ → ℝ) (r : Finset E) :
    Q.contract3.value T φ r = ∑ s : Fin 3 × E, ∑ b : Fin 3, Q.q3 s.1 s.2 * φ (Q.wel3 r s b) := by
  simp [Contract.value, upto_humans]

end QP

/-- In model R1 with three individuals, the utilitarian value of a removal rule: `-44` for removing on `true` alone,
less for every other rule. -/
theorem R1_wel_sum3 (r : Finset Bool) :
    ∑ s : Fin 3 × Bool, ∑ b : Fin 3, R1.q3 s.1 s.2 * R1.wel3 r s b =
      -30 - (if true ∈ r then 11 else 27) - (if false ∈ r then 19 else 3) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, QP.wel3, QP.q3, R1, q1]
  by_cases ht : true ∈ r <;> by_cases hf : false ∈ r <;> simp [ht, hf] <;> norm_num

/-- In model R1 with three individuals, the weight of "bad holder, incriminating evidence" is 9. -/
theorem R1_pB3 : R1.rem3.pB true = 9 := by
  unfold Removal.pB
  rw [Finset.sum_filter]
  simp [QP.rem3, QP.q3, R1, q1, Fintype.sum_prod_type]

/-- In model R1 with three individuals, the weight of "good holder, incriminating evidence" is 2: a good holder is
twice as likely as a bad one. -/
theorem R1_pG3 : R1.rem3.pG true = 2 := by
  unfold Removal.pG
  rw [Finset.sum_filter]
  simp [QP.rem3, QP.q3, R1, q1, Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num

theorem R1_χG3 : R1.rem3.χG = 1 := by simp [Removal.χG, QP.rem3]

/-- **The premise of (c) is consistent with G3, and its conclusions are not vacuous** (model R1 with three
individuals): removal on the incriminating evidence gains (`net true = 16 > 0`), never removing is not justified,
every justified rule removes on `true`, and the rule "remove on `true`" is justified. -/
theorem R1_consistent3 : BadMinority R1.contract3 ∧ R1.rem3.net true = 16 ∧ R1.rem3.g ≤ R1.rem3.w - R1.rem3.L ∧
    ¬ R1.contract3.Justified (∅ : Finset Bool) ∧
    (∀ r : Finset Bool, R1.contract3.Justified r → true ∈ r) ∧ R1.contract3.Justified ({true} : Finset Bool) := by
  have h16 : R1.rem3.net true = 16 := by
    rw [Removal.net_eq, R1_pB3, R1_pG3, R1_χG3]
    simp [QP.rem3, R1]
    norm_num
  have hnet : 0 < R1.rem3.net true := by rw [h16]; norm_num
  have hprog : R1.rem3.g ≤ R1.rem3.w - R1.rem3.L := by simp [QP.rem3, R1]
  refine ⟨R1.badMinority3, h16, hprog, R1.rem3.keep_not_justified hprog hnet,
    fun r hj => R1.rem3.justified_removes hprog hj hnet, Set.mem_univ _, fun r _ => ?_⟩
  by_cases hr : r = {true}
  · subst hr
    exact superior_irrefl _
  · apply not_superior_of_lt chooser_id
    refine Filter.Eventually.of_forall fun T => ?_
    simp only [QP.value_eq3, id, R1_wel_sum3]
    by_cases ht : true ∈ r <;> by_cases hf : false ∈ r
    · simp [ht, hf]; norm_num
    · exact absurd (by ext x; cases x <;> simp [ht, hf]) hr
    · simp [ht, hf]; norm_num
    · simp [ht, hf]; norm_num

/-- **Premise G is needed for (c), with G3** (model R2 with three individuals): if bad holders do no harm, removal
only costs, and never removing is justified. -/
theorem R2_keep_justified3 : BadMinority R2.contract3 ∧ R2.rem3.g ≤ R2.rem3.w - R2.rem3.L ∧
    R2.contract3.Justified (∅ : Finset Unit) := by
  refine ⟨R2.badMinority3, by simp [QP.rem3, R2], Set.mem_univ _, fun r _ => ?_⟩
  exact Contract.not_superior_of_le fun s b => R2.rem3.harmless_le rfl r s b

/-- **Model R3h**: model R3 (one kind of evidence; the holder poor at `w = -5`, losing `L = 1` if removed; the
governed at `g = 0`) with the harm of a bad holder left in office raised from `3` to `4`. With three individuals a good
holder is twice as likely as a bad one, so at `H = 3` removal only breaks even for the utilitarian; at `H = 4` it
gains, as in R3. -/
noncomputable def R3h : QP Unit where
  q _ _ := 1
  q_pos _ _ := one_pos
  q_sym := rfl
  w := -5
  g := 0
  L := 1
  H := 4
  L_pos := one_pos
  H_nonneg := by norm_num
  w_nonpos := by norm_num
  g_nonpos := le_rfl

/-- **The premise `g ≤ w - L` is needed for (c) for every chooser, with G3** (model R3h with three individuals):
removal gains for the utilitarian (`net () = 1 > 0`), but a removed holder ends worse off than the governed it would
harm; never removing is then justified: the chooser `min (·) (-5)` prefers it. -/
theorem R3_keep_justified3 : BadMinority R3h.contract3 ∧ R3h.rem3.net () = 1 ∧
    ¬ (R3h.rem3.g ≤ R3h.rem3.w - R3h.rem3.L) ∧ R3h.contract3.Justified (∅ : Finset Unit) := by
  have hB : R3h.rem3.pB () = 1 := by
    unfold Removal.pB
    rw [Finset.sum_filter]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.univ_unit, Finset.sum_singleton]
    simp [QP.rem3, QP.q3, R3h]
  have hG : R3h.rem3.pG () = 2 := by
    unfold Removal.pG
    rw [Finset.sum_filter]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.univ_unit, Finset.sum_singleton]
    simp [QP.rem3, QP.q3, R3h]
    norm_num
  have hχ : R3h.rem3.χG = 1 := by simp [Removal.χG, QP.rem3]
  have hnet : R3h.rem3.net () = 1 := by
    rw [Removal.net_eq, hB, hG, hχ]
    simp [QP.rem3, R3h]
    norm_num
  refine ⟨R3h.badMinority3, hnet, by norm_num [QP.rem3, R3h], Set.mem_univ _, fun r _ => ?_⟩
  rcases Finset.eq_empty_or_nonempty r with h | ⟨u, hu⟩
  · subst h
    exact superior_irrefl _
  · have hr : r = univ := eq_univ_of_forall fun x => by cases x; cases u; exact hu
    subst hr
    apply not_superior_of_lt (chooser_min (-5))
    refine Filter.Eventually.of_forall fun T => ?_
    simp only [QP.value_eq3]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, QP.wel3, QP.q3, R3h]
    norm_num [min_def]

end Models

end Lex.Accountability
