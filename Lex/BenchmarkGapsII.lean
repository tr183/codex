/-
Lex.BenchmarkGapsII: four questions found by comparing the code with the law-and-economics literature. Imports
`Lex.IPII`, `Lex.Immigration` (with `Lex.Courts`), `Lex.PublicDebt`, `Lex.Tax`, `Lex.Worlds`.

That comparison found four articles resting on a model that leaves out an alternative the literature defends. Each section settles one.
Every chooser means every increasing concave `φ` (Rawls and Harsanyi at once); a result for fewer says so. "Clean"
means a model without the veil. Every model of the veil below has three individuals, one bad actor per state (G3:
`Worlds.Tab3.badMinority_mk3`, `Worlds.mk3_badMinority`).

**1. IP terms for unlike polities (Article I67(1); Grossman and Lai 2004).** Polities `j` differ in market share
`m j` (`∑ m = 1`), innovative capacity `θ j` (their share of the innovators' profits, `∑ θ = 1`) and the deadweight
cost of protection in their market, `m j · e j · x j² / 2` for the term `x j` (`e j` high where demand is elastic,
buyers poor). The world term is `X = ∑ m j x j` (`worldTerm`), the world's benefit `a X − X²/2`; polity `j` gets its
share of the benefit, bears its deadweight cost, pays the profit `p m j x j` and receives `θ j p X` (`polW`); the
polities' welfares add up to the world's (`polW_sum`), in which capacity cancels. (b) **Coordinated terms**: the world
optimum is the profile with `e j x j = a − X` for every `j` (`Opt`; it exists, `optT_opt`): the gap to any other
profile is a sum of squares (`wW_gap`), so it is the unique best (`wW_le`, `wW_lt`). Market size and capacity do not
enter it; each polity's term is inversely proportional to its cost `e j`. (a) **One uniform term** is optimal exactly
where the costs are equal (`equal_costs_uniform`); where two polities' costs differ, every uniform term is strictly
worse than the coordinated profile (`uniform_not_opt`, `uniform_lt`). With costs linear in the term (Lex.IPII's and
Grossman and Lai's own model), the world's welfare depends only on `X` (`linear_tie`): every profile with `X = a − c` is
efficient (`linear_efficient_iff`), non-uniform ones included (`linear_nonuniform`): the uniform term is then only a
tie-break among efficient profiles. (c) **Terms set alone**: polity `j`'s best term solves
`e j x j = m j (a − X) − p (1 − θ j)` (`dev_gain`, `nash_best`): it free-rides (shorter by the share of the benefit
it leaves to others), less so the more it innovates (`nash_capacity`); such a profile is never the optimum where some
polity is not the whole market (`nash_not_opt`). Veil (every chooser, given transfers, I3(3)): a law whose profile is
not the coordinated one is not justified (`profile_not_justified`); so is every uniform term where costs differ
(`uniform_not_justified`) and every profile of terms set alone (`nash_not_justified`). Without transfers the uniform
term can be justified, a cautious chooser in the high-cost polity preferring it while the utilitarian prefers the
coordinated profile (`TermModels.needs_transfers`); consistency with G3: `TermModels.coordinated_model`.
Verdict: "none grants more" is DERIVED only under premise U (equal costs of protection per unit of market); in
general the coordinated non-uniform profile is superior (given transfers), and with linear costs the uniform term is a
TIE-BREAK. I67(1) should read: the terms are set jointly at the level reaching every polity, so that the world term is
the least sufficient over the world market and each polity's term is shorter in proportion as protection costs its
market more; where those costs are alike, the terms are alike.

**2. A lower standard that changes who applies (Article I85(1); Kaplow 2012).** Refugees apply at the rate
`r(G_R)`, others at `n(G_N)`, rising with their chance of a grant (`G_R`, `G_N`); a grant spares a refugee `H` and
costs the others `k`. Granting a further cell of evidence (refugee mass `fR`, other mass `fN`) changes welfare at the
rate `fR (H − k)(r + r' G_R) − fN k (n + n' G_N)` (`welfare_deriv`, by the chain rule), which is
`margE H k εR εN (r fR) (n fN)` with the elasticities of application `εR = r' G_R / r`, `εN = n' G_N / n`
(`marg_eq`). It is positive exactly when the claim's chance of being a refugee exceeds
`thrInd = k (1 + εN) / ((H − k)(1 + εR) + k (1 + εN))` (`marg_pos_iff`). With a fixed pool, or equal elasticities,
`thrInd = k / H` (`thr_fixed`): Lex.Immigration's threshold. It is below one half exactly when
`k (1 + εN) < (H − k)(1 + εR)` (`thr_lt_half_iff`), so whenever `H > 2k` and the standard draws refugees' claims at
least as readily as others' (`εN ≤ εR`, `thr_lt_half`); it rises with `εN` and falls with `εR` (`thr_mono`); with
`H = 3k` and others' claims drawn twice as readily, it is `3/5` (`thr_example`): `H > 2k` is then not enough.
Veil: Lex.Courts' engine with the induced claims counted (`induced_verdict`: every chooser weakly prefers the lower
standard exactly when the wrongful returns it prevents, induced refugees' included, outweigh the wrong grants,
induced ones included; otherwise it is not superior). Premise EP (`εN ≤ εR`) is needed (`AsylumModels.induced_needed`:
`H > 2k`, the claims the lower standard draws make it worse, the balance of probabilities is justified) and consistent
(`AsylumModels.induced_consistent`). Verdict: I85(1)'s threshold stands with the induced claims counted; its "below one
half wherever the harm escaped is more than twice that cost" holds only under EP; I85(1) should add "and the lower
standard does not draw the claims of others more readily than those of refugees; otherwise the chance is
`k (1 + εN) / ((H − k)(1 + εR) + k (1 + εN))`".

**3. Targeted sanctions and lending (Article I11; Bulow and Rogoff 1989; Eaton and Gersovitz 1981).** A
self-interested government repays a debt exactly when it is at most the penalty it bears for default
(`repays_iff`): the debt lenders will extend is that penalty. A collective sanction `S` on the polity reaches the
beings responsible only in their share `α` (`α S`); a targeted one reaches them fully but only up to what can be
taken from them, `M`. Targeted sanctions sustain at least the lending exactly when `α S ≤ M` (premise RE, reach:
`targeted_lends_ge_iff`); to sustain the debt `D` the collective sanction must do the harm `D/α`, the targeted one only
`D` (`targeted_less_harm`). Defaults happen on the path (G: a bad government defaults whatever the incentive), and
then the sanction is imposed. Veil: under RE the targeted sanction gives the responsible the same burden, sustains
the same lending and spares the rest: superior, and the collective sanction is not justified (`targeted_superior_of_reach`;
every chooser weakly, the utilitarian strictly; `PublicDebt.targeted_sanction_superior` with the lending made
explicit). Without RE, where the lending lost is worth more to every being than its burden from the sanction, the
collective sanction is superior (`collective_superior_of_lending`); in between the CHOOSERS SPLIT: the utilitarian
prefers the collective sanction, the cautious chooser the targeted one, both justified (`SanctionModels.split_justified`).
RE is needed (`SanctionModels.lending_needed`) and consistent (`SanctionModels.reach_model`), with G3. Verdict: I11
is DERIVED under RE; without it the choosers split (DEFAULT) or the collective sanction is superior. I11 should read:
(1) sanctions for default fall on the beings responsible; (2) a sanction on the polity's beings as a whole is
admissible only where no sanction on the beings responsible can deter as much, and only as far as the lending it
sustains is worth more to the polity's beings, the later generations included, than the harm it does them when
imposed (DEFAULT).

**4. A subsidy to bequests (Article X8; Farhi and Werning 2010).** A giver of altruism `β > 0` (the weight it
gives its heir's welfare) bearing the cost `b²/(2k)` of building a bequest gives `bq = β (1 − τ) k` under the rate
`τ` (`altruist_best`; I1). The subsidy is financed within the heirs' generation (as Lex.Tax's revenue is paid out
to the heirs), so the heir's gain is the bequest itself. Behind the veil the family's welfare from the bequest is
`famTot = (η + ω β) bq − bq²/(2k)`: `η` the heir's own weight (the veil counts every being: `η = 1`), `ω` whether the
giver's altruism counts (X8's premise: the giver's welfare from giving counts, `ω = 1`). Its unique optimum is the
rate `tauStar = 1 − (η + ω β)/β` (`fam_gap`, `fam_lt`), negative exactly when `β < η + ω β` (`tauStar_neg_iff`): with
`η = ω = 1`, `−1/β` (`tauStar_veil`), a SUBSIDY; counting the heir only through its parent (`η = 0`), zero
(`tauStar_parents_only`: Farhi and Werning's zero is the case the veil excludes); without the giver's altruism,
`1 − 1/β`, a subsidy exactly when `β < 1` (`tauStar_no_altruism`). Veil, given transfers (I3(3)): every rate on the
responsive part other than `tauStar` is not justified (`rate_not_justified`; every chooser), the zero rate included
(`zero_rate_not_justified`). Without transfers: every positive rate is Pareto-dominated by zero
(`positive_rate_pareto`: the giver and the heir both lose); between `tauStar` and zero the giver loses and the heir
gains: the utilitarian takes `tauStar`, a chooser for whom the givers are worse off stays nearer zero
(`BequestModels.needs_transfers`); where the heirs are no better off, every chooser prefers a subsidy
(`BequestModels.poorer_heirs`). In Lex.Tax's own economy (the giver's joy counted from the net gift), every rate
below one is Pareto-beaten by any lower one for identical families (`warmGlow_lower_pareto`,
`warmGlow_not_justified`): the zero lower end is not derived there either, and that economy has no optimum at all
(it counts the subsidy twice: in the giver's joy and in the heir's receipt). Verdict: a negative rate is DERIVED for
the utilitarian and, given transfers, for every chooser (premises AL: altruism of weight `β`, counted; HF: the subsidy
financed within the heirs' generation). X8(2)–(3)'s range for the responsive part should read `[−1/β, min(1,
tauMax)]` (with `[−1/β, 1/2]` where the parts are told apart), `β` estimated by the legislature; given transfers the
rate is `−1/β`.

**Premises introduced.** U (equal costs: `∀ j, e j = e0`), and its negation, in §1 (clean, both shown to bite);
EP (`εN ≤ εR`) in §2, needed and consistent (models, G3); RE (`α S ≤ M`, the burden the targeted sanction can
impose) in §3, needed and consistent (models, G3); AL and HF in §4 (the model's form, `famTot`), with `η` and `ω`
shown to decide the sign (`tauStar_parents_only`, `tauStar_no_altruism`); the core's transfers premise in §§1 and 4,
needed (`TermModels.needs_transfers`, `BequestModels.needs_transfers`) and consistent (`TermModels.coordinated_model`,
`BequestModels.subsidy_model`). No rule above the veil is added.

**Not derivable.** (1) Between efficient profiles of terms with linear costs, the veil does not choose: the uniform
term is a TIE-BREAK. (2) Without RE, the choice between sanctions where the lending gained is worth less than the
harm to some beings: the choosers split (DEFAULT). (3) The bequest rate without transfers: between `−1/β` and zero the
choosers split (DEFAULT within the range). (4) The size of the elasticities `εR`, `εN` and of `β` are empirical: the
legislature estimates them (cascade step 5).

**Choices made.** D1: I67(1) becomes the coordinated
profile (terms inversely proportional to the cost of protection), uniform where costs are alike; "none grants more"
kept only for polities with like costs. D2: I85(1)'s threshold counts the claims the standard draws; the "below one
half" clause is conditioned on EP. D3: I11(1) stays the rule; a new I11(2) admits a collective sanction only where
targeted ones cannot deter as much, and only as far as worth it (DEFAULT). D4: X8's range for the responsive part
starts at `−1/β`: a subsidy to bequests is admissible.
-/

import Lex.IPII
import Lex.Immigration
import Lex.PublicDebt
import Lex.Tax
import Lex.Worlds

open Finset

namespace Lex.BenchmarkGapsII

/-! ## 1. IP terms for unlike polities (Article I67(1)) -/

section Terms

variable {J : Type*} [Fintype J]

/-- **The world term**: each polity's term `x j` weighted by its market share `m j`. -/
def worldTerm (m x : J → ℝ) : ℝ := ∑ j, m j * x j

/-- **A polity's welfare** under the profile of terms `x`: its share `m j` of the world's benefit `a X − X²/2`, less
the deadweight cost of its own term in its own market `m j e j x j² / 2`, less the profit its buyers pay the
innovators `p m j x j`, plus its share `θ j` (its innovative capacity) of the profits the world pays, `θ j p X`. -/
noncomputable def polW (a p : ℝ) (m e θ x : J → ℝ) (j : J) : ℝ :=
  m j * IPII.benefit a (worldTerm m x) - m j * e j * x j ^ 2 / 2 - p * (m j * x j) + θ j * p * worldTerm m x

/-- **The world's welfare** under the profile `x`: the benefit less every market's deadweight cost. -/
noncomputable def wW (a : ℝ) (m e x : J → ℝ) : ℝ :=
  IPII.benefit a (worldTerm m x) - (∑ j, m j * e j * x j ^ 2) / 2

/-- **The polities' welfares add up to the world's** (clean): profits are transfers between polities, so innovative
capacity cancels from the sum. -/
theorem polW_sum {a p : ℝ} {m e θ : J → ℝ} (hm : ∑ j, m j = 1) (hθ : ∑ j, θ j = 1) (x : J → ℝ) :
    ∑ j, polW a p m e θ x j = wW a m e x := by
  unfold polW wW
  set X := worldTerm m x with hX
  have e1 : ∑ j, m j * IPII.benefit a X = IPII.benefit a X := by rw [← Finset.sum_mul, hm, one_mul]
  have e2 : ∑ j, p * (m j * x j) = p * X := by rw [← Finset.mul_sum]; rfl
  have e3 : ∑ j, θ j * p * X = p * X := by rw [← Finset.sum_mul, ← Finset.sum_mul, hθ]; ring
  have e4 : ∑ j, m j * e j * x j ^ 2 / 2 = (∑ j, m j * e j * x j ^ 2) / 2 := by rw [Finset.sum_div]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e2, e3, e4]
  ring

/-- **The coordinated profile** (the world optimum): every polity's term satisfies `e j x j = a − X`. -/
def Opt (a : ℝ) (m e xs : J → ℝ) : Prop := ∀ j, e j * xs j = a - worldTerm m xs

/-- **The gap to the coordinated profile is a sum of squares** (clean): for every profile `x`,
`wW xs − wW x = (X − X*)²/2 + ∑ m j e j (x j − xs j)² / 2`. -/
theorem wW_gap {a : ℝ} {m e xs : J → ℝ} (h : Opt a m e xs) (x : J → ℝ) :
    wW a m e xs - wW a m e x =
      (worldTerm m x - worldTerm m xs) ^ 2 / 2 + (∑ j, m j * e j * (x j - xs j) ^ 2) / 2 := by
  have h1 : ∑ j, m j * e j * x j * xs j = (a - worldTerm m xs) * ∑ j, m j * x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc m j * e j * x j * xs j = m j * x j * (e j * xs j) := by ring
      _ = (a - worldTerm m xs) * (m j * x j) := by rw [h j]; ring
  have h2 : ∑ j, m j * e j * xs j ^ 2 = (a - worldTerm m xs) * ∑ j, m j * xs j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc m j * e j * xs j ^ 2 = m j * xs j * (e j * xs j) := by ring
      _ = (a - worldTerm m xs) * (m j * xs j) := by rw [h j]; ring
  have h1' : ∑ j, m j * e j * x j * xs j = (a - worldTerm m xs) * worldTerm m x := h1
  have h2' : ∑ j, m j * e j * xs j ^ 2 = (a - worldTerm m xs) * worldTerm m xs := h2
  have h3 : ∑ j, m j * e j * (x j - xs j) ^ 2 =
      ∑ j, m j * e j * x j ^ 2 - 2 * ∑ j, m j * e j * x j * xs j + ∑ j, m j * e j * xs j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold wW IPII.benefit
  rw [h3]
  linear_combination h1' - h2'

/-- **The coordinated profile is the world optimum** (clean): no profile gives the world more. -/
theorem wW_le {a : ℝ} {m e xs : J → ℝ} (h : Opt a m e xs) (hme : ∀ j, 0 ≤ m j * e j) (x : J → ℝ) :
    wW a m e x ≤ wW a m e xs := by
  have := wW_gap h x
  have h0 : 0 ≤ ∑ j, m j * e j * (x j - xs j) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hme j) (sq_nonneg _)
  nlinarith [sq_nonneg (worldTerm m x - worldTerm m xs)]

/-- **The coordinated profile is the unique optimum** (clean): where every market bears a positive cost of protection
(`m j e j > 0`), every other profile gives the world strictly less. -/
theorem wW_lt {a : ℝ} {m e xs : J → ℝ} (h : Opt a m e xs) (hme : ∀ j, 0 < m j * e j) {x : J → ℝ} (hne : x ≠ xs) :
    wW a m e x < wW a m e xs := by
  have := wW_gap h x
  obtain ⟨j0, hj0⟩ : ∃ j, x j ≠ xs j := by
    by_contra hc
    push Not at hc
    exact hne (funext hc)
  have h0 : 0 < ∑ j, m j * e j * (x j - xs j) ^ 2 :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hme j).le (sq_nonneg _))
      ⟨j0, Finset.mem_univ _, mul_pos (hme j0)
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hj0))))⟩
  nlinarith [sq_nonneg (worldTerm m x - worldTerm m xs)]

/-- The coordinated terms, explicitly: `x j = a / (e j (1 + ∑ m i / e i))`. -/
noncomputable def optT (a : ℝ) (m e : J → ℝ) (j : J) : ℝ := a / (e j * (1 + ∑ i, m i / e i))

/-- **The coordinated profile exists** (clean): with positive costs and nonnegative shares, `optT` is it; the world
term falls short of `a` by `a / (1 + ∑ m i / e i)`. -/
theorem optT_opt {a : ℝ} {m e : J → ℝ} (he : ∀ j, 0 < e j) (hm : ∀ j, 0 ≤ m j) :
    Opt a m e (optT a m e) ∧ a - worldTerm m (optT a m e) = a / (1 + ∑ i, m i / e i) := by
  set S := ∑ i, m i / e i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => div_nonneg (hm i) (he i).le
  have h1 : (1 + S) ≠ 0 := by linarith
  have hw : worldTerm m (optT a m e) = a / (1 + S) * S := by
    rw [worldTerm, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (he j).ne'
    unfold optT
    rw [← hS]
    field_simp
  have hgap : a - worldTerm m (optT a m e) = a / (1 + S) := by
    rw [hw]; field_simp; ring
  refine ⟨fun j => ?_, hgap⟩
  rw [hgap]
  have := (he j).ne'
  unfold optT
  rw [← hS]
  field_simp

/-- **Premise U: where the costs of protection are alike, the coordinated profile is uniform** (clean). If
`e j = e0` in every polity (and the shares add up to one), the uniform term `a / (1 + e0)` is the coordinated
profile: "none grants more, none grants less" is derived. -/
theorem equal_costs_uniform {a e0 : ℝ} {m e : J → ℝ} (hm : ∑ j, m j = 1) (he : ∀ j, e j = e0) (h1 : 1 + e0 ≠ 0) :
    Opt a m e (fun _ => a / (1 + e0)) := by
  intro j
  have hw : worldTerm m (fun _ => a / (1 + e0)) = a / (1 + e0) := by
    rw [worldTerm, ← Finset.sum_mul, hm, one_mul]
  rw [hw, he j]
  field_simp
  ring

/-- **Where two polities' costs differ, no uniform term is the coordinated profile** (clean): if `e i ≠ e j` and the
world term falls short of `a` at the optimum (as it does for `a ≠ 0`, `optT_opt`), the optimum is not uniform. -/
theorem uniform_not_opt {a : ℝ} {m e xs : J → ℝ} (h : Opt a m e xs) (hgap : a - worldTerm m xs ≠ 0) {i j : J}
    (hij : e i ≠ e j) (u : ℝ) : (fun _ => u) ≠ xs := by
  intro hu
  subst hu
  have hi := h i
  have hj := h j
  simp only at hi hj
  have h0 : (e i - e j) * u = 0 := by linarith
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact hij (sub_eq_zero.1 h0)
  · exact hgap (by rw [← hi, h0, mul_zero])

/-- **Where costs differ, every uniform term is strictly worse for the world** (clean). -/
theorem uniform_lt {a : ℝ} {m e xs : J → ℝ} (h : Opt a m e xs) (hme : ∀ j, 0 < m j * e j)
    (hgap : a - worldTerm m xs ≠ 0) {i j : J} (hij : e i ≠ e j) (u : ℝ) :
    wW a m e (fun _ => u) < wW a m e xs :=
  wW_lt h hme (uniform_not_opt h hgap hij u)

/-- The world's welfare with costs LINEAR in the term (Lex.IPII's model, `IPII.worldWelfare`): the benefit less
`c X`. -/
noncomputable def wWL (a c : ℝ) (m x : J → ℝ) : ℝ := IPII.worldWelfare a c (worldTerm m x)

/-- **With linear costs only the world term counts** (clean): profiles with the same world term give the world the
same welfare. -/
theorem linear_tie {a c : ℝ} {m x y : J → ℝ} (h : worldTerm m x = worldTerm m y) : wWL a c m x = wWL a c m y := by
  rw [wWL, wWL, h]

/-- **With linear costs, efficient exactly when the world term is `a − c`** (clean; `IPII.world_term_unique`):
the efficient profiles are all those whose world term is the least sufficient one. -/
theorem linear_efficient_iff {a c : ℝ} {m : J → ℝ} (hm : ∑ j, m j = 1) (x : J → ℝ) :
    (∀ y, wWL a c m y ≤ wWL a c m x) ↔ worldTerm m x = a - c := by
  have hu : worldTerm m (fun _ => a - c) = a - c := by rw [worldTerm, ← Finset.sum_mul, hm, one_mul]
  constructor
  · intro h
    have h1 := h fun _ => a - c
    rw [wWL, wWL, hu] at h1
    have h2 := IPII.world_term_unique a c (worldTerm m x)
    exact h2.2.1 (le_antisymm h2.1 h1)
  · intro h y
    rw [wWL, wWL, h]
    exact (IPII.world_term_unique a c _).1

/-- **With linear costs, non-uniform profiles are efficient too** (clean): for two polities `i ≠ j` of positive share
and any `t > 0`, lengthening `i`'s term by `t / m i` and shortening `j`'s by `t / m j` keeps the world term, so the
profile is efficient as the uniform one is, and it is not uniform. -/
theorem linear_nonuniform [DecidableEq J] {a c : ℝ} {m : J → ℝ} (hm : ∑ j, m j = 1) {i j : J} (hij : i ≠ j)
    (hi : 0 < m i) (hj : 0 < m j) {t : ℝ} (ht : 0 < t) :
    let x : J → ℝ := fun k => a - c + (if k = i then t / m i else 0) - (if k = j then t / m j else 0)
    (∀ y, wWL a c m y ≤ wWL a c m x) ∧ x i ≠ x j := by
  intro x
  have hx : worldTerm m x = a - c := by
    have e : ∀ k, m k * x k = m k * (a - c) + (if k = i then t else 0) - (if k = j then t else 0) := by
      intro k
      simp only [x]
      by_cases hki : k = i <;> by_cases hkj : k = j
      · exact absurd (hki.symm.trans hkj) hij
      · subst hki; simp [hkj]; field_simp
      · subst hkj; simp [hki]; field_simp
      · simp [hki, hkj]
    rw [worldTerm, Finset.sum_congr rfl fun k _ => e k, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hm]
    simp
  refine ⟨(linear_efficient_iff hm x).2 hx, ?_⟩
  have h1 : 0 < t / m i := div_pos ht hi
  have h2 : 0 < t / m j := div_pos ht hj
  have hxi : x i = a - c + t / m i := by simp [x]; exact fun h => absurd h hij
  have hxj : x j = a - c - t / m j := by simp [x]; exact fun h => absurd h.symm hij
  rw [hxi, hxj]
  intro h
  linarith

/-- A polity's welfare written with the world term `X` and its own term `xj`. -/
noncomputable def polWj (a p mj ej θj X xj : ℝ) : ℝ :=
  mj * IPII.benefit a X - mj * ej * xj ^ 2 / 2 - p * (mj * xj) + θj * p * X

/-- `polW` is `polWj` at the profile's world term. -/
theorem polW_eq (a p : ℝ) (m e θ x : J → ℝ) (j : J) :
    polW a p m e θ x j = polWj a p (m j) (e j) (θ j) (worldTerm m x) (x j) := rfl

/-- **A polity's gain from changing its own term** (clean): moving it from `xj` to `x'` moves the world term by
`mj (x' − xj)`, and the polity's welfare by the first-order term times `mj (x' − xj)` less a square. -/
theorem dev_gain (a p mj ej θj X xj x' : ℝ) :
    polWj a p mj ej θj (X + mj * (x' - xj)) x' - polWj a p mj ej θj X xj =
      mj * (x' - xj) * (mj * (a - X) - ej * xj - p * (1 - θj)) - (mj ^ 3 + mj * ej) * (x' - xj) ^ 2 / 2 := by
  unfold polWj IPII.benefit
  ring

/-- **Terms set alone: each polity's best term** (clean, I1): where `ej xj = mj (a − X) − p (1 − θj)`, no change of
its own term raises the polity's welfare. -/
theorem nash_best {a p mj ej θj X xj : ℝ} (hm : 0 ≤ mj) (he : 0 ≤ ej)
    (hfoc : ej * xj = mj * (a - X) - p * (1 - θj)) (x' : ℝ) :
    polWj a p mj ej θj (X + mj * (x' - xj)) x' ≤ polWj a p mj ej θj X xj := by
  have := dev_gain a p mj ej θj X xj x'
  have hb : mj * (a - X) - ej * xj - p * (1 - θj) = 0 := by linarith
  rw [hb, mul_zero, zero_sub] at this
  have : 0 ≤ (mj ^ 3 + mj * ej) * (x' - xj) ^ 2 / 2 := by positivity
  linarith

/-- **Terms set alone: the more a polity innovates, the longer its term** (clean): at the same world term, of two
polities with the same share and cost, the one with the greater capacity `θ` chooses the longer term (`p > 0`,
`e > 0`). -/
theorem nash_capacity {a p mj ej θi θj X xi xj : ℝ} (hp : 0 < p) (he : 0 < ej)
    (hi : ej * xi = mj * (a - X) - p * (1 - θi)) (hj : ej * xj = mj * (a - X) - p * (1 - θj)) (hθ : θi < θj) :
    xi < xj := by
  have : ej * xi < ej * xj := by rw [hi, hj]; nlinarith
  exact lt_of_mul_lt_mul_left this he.le

/-- **Terms set alone are not the coordinated profile** (clean; Grossman and Lai's free riding): if some polity is
less than the whole market (`m j < 1`), its capacity leaves it a net payer or neutral (`p (1 − θ j) ≥ 0`) and the world
term is short of `a`, a profile in which `j` sets its own best term is not the optimum. -/
theorem nash_not_opt {a p : ℝ} {m e θ x : J → ℝ} {j : J} (hm1 : m j < 1) (hp : 0 ≤ p * (1 - θ j))
    (hgap : 0 < a - worldTerm m x) (hN : e j * x j = m j * (a - worldTerm m x) - p * (1 - θ j)) :
    ¬ Opt a m e x := by
  intro h
  have := h j
  nlinarith [mul_pos (sub_pos.2 hm1) hgap]

variable {W : World} {C : Contract W}

/-- **(I67(1)) A profile of terms other than the coordinated one is rejected (every chooser, given transfers).**
Under the transfers premise (I3(3)) for the beings `G` of the polities, where a law's total is `κ s` plus the world's
welfare under its profile, a law whose profile `x` is not the coordinated profile `xs` is not justified when the law
with `xs` is feasible and leaves no one outside `G` worse off. -/
theorem profile_not_justified [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law} {κ : C.State → ℝ}
    {a : ℝ} {m e x xs : J → ℝ} (hT : Contract.Transfers C G) (hlo : lo ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lx s = κ s + wW a m e x) (ho : ∀ s, Contract.total C G lo s = κ s + wW a m e xs)
    (hopt : Opt a m e xs) (hme : ∀ j, 0 < m j * e j) (hne : x ≠ xs) : ¬ C.Justified lx :=
  Contract.Transfers.not_justified_of_total hT hlo hout hx ho (wW_lt hopt hme hne)

/-- **(I67(1)) Where costs differ, one uniform world term is rejected (every chooser, given transfers).** The case of
`profile_not_justified` for a uniform profile: with two polities whose costs of protection differ, every uniform term
is beaten by the coordinated non-uniform profile. -/
theorem uniform_not_justified [Nonempty C.State] {G : Finset W.Being} {lu lo : C.Law} {κ : C.State → ℝ}
    {a u : ℝ} {m e xs : J → ℝ} (hT : Contract.Transfers C G) (hlo : lo ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lu s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lu s = κ s + wW a m e (fun _ => u))
    (ho : ∀ s, Contract.total C G lo s = κ s + wW a m e xs)
    (hopt : Opt a m e xs) (hme : ∀ j, 0 < m j * e j) (hgap : a - worldTerm m xs ≠ 0) {i j : J} (hij : e i ≠ e j) :
    ¬ C.Justified lu :=
  profile_not_justified hT hlo hout hx ho hopt hme (uniform_not_opt hopt hgap hij u)

/-- **(I67(1)) Terms set alone are rejected (every chooser, given transfers).** A law under which some polity of less
than the whole market sets its own best term (`nash_not_opt`) is not justified when the coordinated profile is
feasible. -/
theorem nash_not_justified [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law} {κ : C.State → ℝ}
    {a p : ℝ} {m e θ x xs : J → ℝ} {j : J} (hT : Contract.Transfers C G) (hlo : lo ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lx s = κ s + wW a m e x) (ho : ∀ s, Contract.total C G lo s = κ s + wW a m e xs)
    (hopt : Opt a m e xs) (hme : ∀ j, 0 < m j * e j) (hm1 : m j < 1) (hp : 0 ≤ p * (1 - θ j))
    (hgap : 0 < a - worldTerm m x) (hN : e j * x j = m j * (a - worldTerm m x) - p * (1 - θ j)) :
    ¬ C.Justified lx :=
  profile_not_justified hT hlo hout hx ho hopt hme fun h => nash_not_opt hm1 hp hgap hN (h ▸ hopt)

end Terms

/-! ### Shared tools for the three-person models -/

section Tools

open Worlds.Tab3

/-- **A two-law verdict in the three-person model** (`Worlds.Tab3.mk3`, G3): if every chooser weakly prefers the
table of `l` and the utilitarian strictly, `l` is superior, justified, and the other law is not. -/
theorem verdict3 {w : Bool → Fin 3 → Fin 3 → ℝ} {hw : ∀ l s b, w l s b ≤ 0} {l : Bool}
    (h : ∀ φ : ℝ → ℝ, Chooser φ →
      ∑ s : Fin 3, ∑ b : Fin 3, φ (w (!l) s b) ≤ ∑ s : Fin 3, ∑ b : Fin 3, φ (w l s b))
    (hid : ∑ s : Fin 3, ∑ b : Fin 3, w (!l) s b < ∑ s : Fin 3, ∑ b : Fin 3, w l s b) :
    (mk3 Bool w hw).Superior l (!l) ∧ (mk3 Bool w hw).Justified l ∧ ¬ (mk3 Bool w hw).Justified (!l) := by
  have hs : (mk3 Bool w hw).Superior l (!l) :=
    ⟨fun φ hφ => Filter.Eventually.of_forall fun T => by rw [value_mk3, value_mk3]; exact h φ hφ,
      id, chooser_id, Filter.Eventually.of_forall fun T => by rw [value_mk3, value_mk3]; exact hid⟩
  exact ⟨hs, justified_bool chooser_id hid, Contract.not_justified_of_superior (Set.mem_univ _) hs⟩

end Tools

/-! ### Models of §1: three persons, one bad per state (G3) -/

namespace TermModels

open Worlds.Trans3

/-- The base of the term model: under one uniform term (`false`) each person gets 2, 2 and 3 (total 7); under the
coordinated non-uniform profile (`true`) person 0, in the polity whose market bears the higher cost of protection and
whose term is now shorter, gets 1, persons 1 and 2, in polities that innovate, 3 and 4 (total 8). -/
noncomputable def baseU (l : Bool) : Fin 3 → ℝ := if l then ![1, 3, 4] else ![2, 2, 3]

/-- **Transfers and unequal costs are consistent with G3, and the uniform term is rejected.** -/
theorem coordinated_model :
    Contract.Transfers (mkT baseU) Finset.univ ∧ BadMinority (mkT baseU) ∧ ¬ (mkT baseU).Justified (false, 0) := by
  have : Nonempty (mkT baseU).State := ⟨((0 : Fin 3), ())⟩
  refine ⟨mkT_transfers baseU, Worlds.mk3_badMinority _ _ _, ?_⟩
  refine Contract.Transfers.not_justified_of_total (G := Finset.univ) (l' := ((true, 0) : TLaw)) (κ := fun _ => 0)
    (x := 7) (y := 8) (mkT_transfers baseU) (Set.mem_univ _) (fun s b hb => absurd (Finset.mem_univ b) hb)
    (fun s => ?_) (fun s => ?_) (by norm_num)
  · show ∑ b ∈ Finset.univ, tw baseU (false, 0) s b = 0 + 7
    simp [tw, baseU, Fin.sum_univ_three]
    norm_num
  · show ∑ b ∈ Finset.univ, tw baseU (true, 0) s b = 0 + 8
    simp [tw, baseU, Fin.sum_univ_three]
    norm_num

/-- The term model without transfers: the two laws only. -/
noncomputable def wU (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := baseU l

/-- The three-person model over a welfare table, without transfers. -/
noncomputable abbrev mkM {L : Type} (w : L → Fin 3 × Unit → Fin 3 → ℝ) : Contract (Worlds.pers 3 kdH hnaH) :=
  Worlds.mk3 (kd := kdH) (hna := hnaH) Unit L Unit w (fun _ _ _ => ()) (fun _ _ => True)

/-- **Transfers are needed.** Without them the uniform term is justified: the cautious chooser `min (·, 2)`, who may
be the being of the high-cost polity, strictly prefers it, although the world gains by the coordinated profile (the
utilitarian prefers that). -/
theorem needs_transfers :
    (mkM wU).Justified false ∧ ∀ T, (mkM wU).value T id false < (mkM wU).value T id true := by
  refine ⟨(Worlds.mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt (chooser_min 2)
      (Filter.Eventually.of_forall fun T => ?_)), fun T => ?_⟩
  · rw [Worlds.mk3_value, Worlds.mk3_value]
    norm_num [wU, baseU, min_def]
  · rw [Worlds.mk3_value, Worlds.mk3_value]
    norm_num [wU, baseU]

end TermModels

/-! ## 2. A lower standard of proof that changes who applies (Article I85(1)) -/

section Asylum

/-- **The grant threshold with induced applications**: `k (1 + εN) / ((H − k)(1 + εR) + k (1 + εN))`, where `εR`
and `εN` are the elasticities with which refugees' and others' applications respond to their chance of a grant. -/
noncomputable def thrInd (H k εR εN : ℝ) : ℝ := k * (1 + εN) / ((H - k) * (1 + εR) + k * (1 + εN))

/-- **The marginal value of granting a further cell of claims**: `qR` refugee claims and `qN` other claims (at the
current pool), each refugee claim worth `H − k` and drawing `εR` more of its kind, each other claim costing `k` and
drawing `εN` more. -/
def margE (H k εR εN qR qN : ℝ) : ℝ := qR * (H - k) * (1 + εR) - qN * k * (1 + εN)

/-- **The marginal value, by the chain rule** (clean). Welfare is `(H − k) r(G_R) G_R − k n(G_N) G_N`: refugees
granted escape `H` and cost `k`, others granted cost `k` (refugees who do not apply, or are returned, bear `H` in every
law, a constant left out). Granting a further cell of evidence, of refugee mass `fR` and other mass `fN` per unit,
changes it at the rate `fR (H − k)(r + r' G_R) − fN k (n + n' G_N)`: the claims the cell decides, and those its
grants draw. -/
theorem welfare_deriv {r n : ℝ → ℝ} {r' n' GR GN fR fN H k : ℝ} (hr : HasDerivAt r r' GR)
    (hn : HasDerivAt n n' GN) :
    HasDerivAt (fun δ : ℝ => (H - k) * (r (GR + δ * fR) * (GR + δ * fR)) - k * (n (GN + δ * fN) * (GN + δ * fN)))
      (fR * (H - k) * (r GR + r' * GR) - fN * k * (n GN + n' * GN)) 0 := by
  have gR : HasDerivAt (fun δ : ℝ => GR + δ * fR) fR 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const fR).const_add GR
  have gN : HasDerivAt (fun δ : ℝ => GN + δ * fN) fN 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const fN).const_add GN
  have hr0 : HasDerivAt r r' (GR + 0 * fR) := by simpa using hr
  have hn0 : HasDerivAt n n' (GN + 0 * fN) := by simpa using hn
  have cR := (hr0.comp (0 : ℝ) gR).mul gR
  have cN := (hn0.comp (0 : ℝ) gN).mul gN
  have := (cR.const_mul (H - k)).sub (cN.const_mul k)
  convert this using 1
  · funext δ
    simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
  · simp only [Function.comp_apply, zero_mul, add_zero]
    ring

/-- **The marginal value in elasticities** (clean): with `r' G_R = εR r` and `n' G_N = εN n`, the rate of
`welfare_deriv` is `margE H k εR εN (r fR) (n fN)`. -/
theorem marg_eq {r n r' n' GR GN fR fN H k εR εN : ℝ} (hR : r' * GR = εR * r) (hN : n' * GN = εN * n) :
    fR * (H - k) * (r + r' * GR) - fN * k * (n + n' * GN) = margE H k εR εN (r * fR) (n * fN) := by
  rw [hR, hN, margE]
  ring

/-- **Grant exactly above `thrInd`** (clean). Where the cell holds claims (`qR + qN > 0`) and the denominator is
positive, granting it raises welfare at the margin exactly when the chance that a claim of the cell is a refugee's,
`qR / (qR + qN)`, exceeds `thrInd`. -/
theorem marg_pos_iff {H k εR εN qR qN : ℝ} (hq : 0 < qR + qN) (hD : 0 < (H - k) * (1 + εR) + k * (1 + εN)) :
    0 < margE H k εR εN qR qN ↔ thrInd H k εR εN < qR / (qR + qN) := by
  rw [thrInd, div_lt_div_iff₀ hD hq, margE]
  constructor <;> intro h <;> nlinarith

/-- **With a fixed pool, or equal elasticities, the threshold is `k / H`** (clean): Lex.Immigration's
`Immigration.grant_iff` is the case `εR = εN`. -/
theorem thr_fixed {H k ε : ℝ} (h1 : 1 + ε ≠ 0) : thrInd H k ε ε = k / H := by
  rw [thrInd]
  have : (H - k) * (1 + ε) + k * (1 + ε) = H * (1 + ε) := by ring
  rw [this, mul_div_mul_right k H h1]

/-- **Below one half exactly when** `k (1 + εN) < (H − k)(1 + εR)` (clean). -/
theorem thr_lt_half_iff {H k εR εN : ℝ} (hD : 0 < (H - k) * (1 + εR) + k * (1 + εN)) :
    thrInd H k εR εN < 1 / 2 ↔ k * (1 + εN) < (H - k) * (1 + εR) := by
  rw [thrInd, div_lt_iff₀ hD]
  constructor <;> intro h <;> linarith

/-- **Premise EP: where the lower standard draws refugees' claims at least as readily as others', the threshold is
below one half whenever `H > 2k`** (clean): I85(1)'s clause holds under EP. -/
theorem thr_lt_half {H k εR εN : ℝ} (hk : 0 ≤ k) (hH : 2 * k < H) (hR : 0 < 1 + εR) (hN : 0 ≤ 1 + εN)
    (hEP : εN ≤ εR) : thrInd H k εR εN < 1 / 2 := by
  have h1 : k * (1 + εN) ≤ k * (1 + εR) := mul_le_mul_of_nonneg_left (by linarith) hk
  have h2 : k * (1 + εR) < (H - k) * (1 + εR) := mul_lt_mul_of_pos_right (by linarith) hR
  have hD : 0 < (H - k) * (1 + εR) + k * (1 + εN) := by nlinarith [mul_nonneg hk hN]
  exact (thr_lt_half_iff hD).2 (by linarith)

/-- **The threshold rises with `εN` and falls with `εR`** (clean): the more readily others' claims respond, the
higher the standard; the more readily refugees' claims respond, the lower. -/
theorem thr_mono {H k εR εR' εN εN' : ℝ} (hk : 0 ≤ k) (hHk : k < H) (hR' : 0 < 1 + εR') (hN : 0 ≤ 1 + εN)
    (hRR : εR' ≤ εR) (hNN : εN ≤ εN') : thrInd H k εR εN ≤ thrInd H k εR' εN' := by
  have hHk' : 0 < H - k := by linarith
  have hD : 0 < (H - k) * (1 + εR) + k * (1 + εN) := by
    nlinarith [mul_pos hHk' (lt_of_lt_of_le hR' (by linarith : 1 + εR' ≤ 1 + εR)), mul_nonneg hk hN]
  have hD' : 0 < (H - k) * (1 + εR') + k * (1 + εN') := by
    nlinarith [mul_pos hHk' hR', mul_nonneg hk (by linarith : (0 : ℝ) ≤ 1 + εN')]
  rw [thrInd, thrInd, div_le_div_iff₀ hD hD']
  have a1 : k * (1 + εN) ≤ k * (1 + εN') := mul_le_mul_of_nonneg_left (by linarith) hk
  have a2 : (H - k) * (1 + εR') ≤ (H - k) * (1 + εR) := mul_le_mul_of_nonneg_left (by linarith) hHk'.le
  nlinarith [mul_nonneg hk hN, mul_le_mul_of_nonneg_left a2 (mul_nonneg hk hN),
    mul_le_mul_of_nonneg_left a1 (mul_nonneg hHk'.le hR'.le)]

/-- **`H > 2k` is not enough without EP** (clean, worked case): with `H = 3`, `k = 1`, refugees' claims not
responding (`εR = 0`) and others' drawn twice over (`εN = 2`), the threshold is `3/5`, above one half. -/
theorem thr_example : 2 * (1 : ℝ) < 3 ∧ thrInd 3 1 0 2 = 3 / 5 ∧ (1 : ℝ) / 2 < thrInd 3 1 0 2 := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> norm_num [thrInd]

variable {W : World} {C : Contract W}

/-- **(I85(1)) The veil with the induced claims counted (every chooser weakly; Lex.Courts' engine).** Read
`Courts.Reform C l l'` as the move from the balance of probabilities (`l`) to the lower standard (`l'`), its parties
the refugee claimants (those the lower standard draws included), its payers the receiving members who bear every wrong
grant (those to the claims the lower standard draws included), progressive (the payers stay above every claimant).
Every chooser weakly prefers the lower standard exactly when its `gain` (wrongful returns prevented) is at least its
`burden`; where the induced wrong grants make the burden exceed the gain, the lower standard is not superior. -/
theorem induced_verdict {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) (hl : R.Lowers) :
    (C.Prefers l' l ↔ R.burden ≤ R.gain) ∧ (R.gain < R.burden → ¬ C.Superior l' l) :=
  ⟨R.prefers_iff hp hl, R.not_superior⟩

end Asylum

/-! ### Models of §2: person 0 a refugee claimant, person 1 a receiving member, person 2 another claimant -/

namespace AsylumModels

open Worlds.Tab3

/-- **EP holds**: the lower standard (`true`) spares the refugee claimant 2 and costs the member 1 (the wrong grants
to the claims it decides and to those it draws). -/
noncomputable def wC (l : Bool) (_s b : Fin 3) : ℝ := if l then ![-1, -2, 0] b else ![-3, -1, 0] b

/-- The table is a welfare table: no value above zero. -/
theorem wC_nonpos (l : Bool) (s b : Fin 3) : wC l s b ≤ 0 := by
  unfold wC; cases l <;> fin_cases b <;> norm_num

/-- **EP is consistent with G3, and the lower standard is superior** (every chooser weakly, the utilitarian
strictly): it is justified and the balance of probabilities is not. -/
theorem induced_consistent :
    (mk3 Bool wC wC_nonpos).Superior true false ∧ (mk3 Bool wC wC_nonpos).Justified true ∧
      ¬ (mk3 Bool wC wC_nonpos).Justified false ∧ BadMinority (mk3 Bool wC wC_nonpos) := by
  refine (fun h => ⟨h.1, h.2.1, h.2.2, badMinority_mk3⟩)
    (verdict3 (w := wC) (hw := wC_nonpos) (l := true) (fun φ hφ => ?_) ?_)
  · simp [wC, Fin.sum_univ_three]
    linarith [hφ.1 (by norm_num : (-3 : ℝ) ≤ -2)]
  · simp [wC, Fin.sum_univ_three]
    norm_num

/-- **EP fails**: the harm escaped is more than twice the cost, but the lower standard draws others' claims far more
readily than refugees': it spares the refugee claimant 1 and costs the member 3. -/
noncomputable def wN (l : Bool) (_s b : Fin 3) : ℝ := if l then ![-1, -4, 0] b else ![-2, -1, 0] b

/-- The table is a welfare table: no value above zero. -/
theorem wN_nonpos (l : Bool) (s b : Fin 3) : wN l s b ≤ 0 := by
  unfold wN; cases l <;> fin_cases b <;> norm_num

/-- **EP is needed**: the balance of probabilities is superior (every chooser weakly, the utilitarian strictly) and
justified, and the lower standard is not. G3 holds. -/
theorem induced_needed :
    (mk3 Bool wN wN_nonpos).Superior false true ∧ (mk3 Bool wN wN_nonpos).Justified false ∧
      ¬ (mk3 Bool wN wN_nonpos).Justified true ∧ BadMinority (mk3 Bool wN wN_nonpos) := by
  refine (fun h => ⟨h.1, h.2.1, h.2.2, badMinority_mk3⟩)
    (verdict3 (w := wN) (hw := wN_nonpos) (l := false) (fun φ hφ => ?_) ?_)
  · simp [wN, Fin.sum_univ_three]
    linarith [hφ.1 (by norm_num : (-4 : ℝ) ≤ -2)]
  · simp [wN, Fin.sum_univ_three]
    norm_num

end AsylumModels

/-! ## 3. Targeted sanctions and lending (Article I11) -/

section Sanctions

/-- **Default as a choice** (clean; Eaton and Gersovitz 1981, I1): a self-interested government compares repaying `D`
with the penalty `P` it bears if it defaults; it repays exactly when `D ≤ P`. Lenders, who lend only what will be
repaid, lend at most `P`. -/
theorem repays_iff {D P : ℝ} : (-P ≤ -D) ↔ D ≤ P := neg_le_neg_iff

/-- **Targeted sanctions sustain at least the lending exactly under premise RE** (clean): every debt a collective
sanction `S` sustains (the responsible bearing their share `α S`) is sustained by a targeted sanction reaching them
up to `M` exactly when `α S ≤ M`. -/
theorem targeted_lends_ge_iff {α S M : ℝ} : (∀ D, D ≤ α * S → D ≤ M) ↔ α * S ≤ M :=
  ⟨fun h => h _ le_rfl, fun h _ hD => hD.trans h⟩

/-- **A targeted sanction deters at less harm** (clean): to sustain the debt `D > 0`, a collective sanction whose
burden reaches the responsible in the share `α < 1` must do the harm `D/α`; a targeted one does `D`. -/
theorem targeted_less_harm {α D : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) : D < D / α := by
  rw [lt_div_iff₀ hα0]
  nlinarith

variable {W : World} {C : Contract W}

open Classical in
/-- **(I11) Under premise RE the targeted sanction is superior (every chooser weakly, the utilitarian strictly).**
Each being gets its base, the value `v b D` of the lending the sanction sustains, `D` the burden borne by the
responsible `R` (what deters the government), and, in the states in which default happens (`dflt`: a bad government
defaults whatever the incentive), loses its burden `bC b ≥ 0` under the collective sanction. Under RE the targeted
sanction imposes the same burden on the responsible and none on the rest: the same lending, the same burden for `R`,
none for the others. Where some being outside `R` bears a positive burden in some state of default, the targeted
sanction is superior and the collective one is not justified. -/
theorem targeted_superior_of_reach {R : Finset W.Being} {lC lT : C.Law} {base : C.State → W.Being → ℝ}
    {v : W.Being → ℝ → ℝ} {dflt : C.State → Prop} {bC : W.Being → ℝ} (hb : ∀ b, 0 ≤ bC b)
    (hC : ∀ s b, C.welfare lC s b = base s b + v b (∑ r ∈ R, bC r) - if dflt s then bC b else 0)
    (hT : ∀ s b, C.welfare lT s b = base s b + v b (∑ r ∈ R, bC r) - if dflt s ∧ b ∈ R then bC b else 0)
    (hinn : ∃ s b, dflt s ∧ b ∉ R ∧ 0 < bC b) (hlT : lT ∈ C.feasible) :
    C.Superior lT lC ∧ ¬ C.Justified lC := by
  have hle : ∀ s b, C.welfare lC s b ≤ C.welfare lT s b := by
    intro s b
    rw [hC, hT]
    by_cases hd : dflt s <;> by_cases hbR : b ∈ R <;> simp [hd, hbR, hb b]
  obtain ⟨s0, b0, hd, hbR, hpos⟩ := hinn
  have hsup := Contract.superior_of_paretoBetter (C := C) ⟨hle, s0, b0, by rw [hC, hT]; simp [hd, hbR, hpos]⟩
  exact ⟨hsup, Contract.not_justified_of_superior hlT hsup⟩

open Classical in
/-- **(I11) Without RE the collective sanction may be superior (every chooser weakly, the utilitarian strictly).**
The collective sanction sustains the lending `DC`, the targeted one only `DT` (what can be taken from the
responsible). If for every being the lending lost is worth more than its burden from the collective sanction
(`v b DT + bC b ≤ v b DC`, strictly for some), the collective sanction is superior and the targeted one is not
justified: I11 is not derived. -/
theorem collective_superior_of_lending [Nonempty C.State] {lC lT : C.Law} {base : C.State → W.Being → ℝ}
    {v : W.Being → ℝ → ℝ} {dflt : C.State → Prop} {bC bT : W.Being → ℝ} {DC DT : ℝ} (hbC : ∀ b, 0 ≤ bC b)
    (hbT : ∀ b, 0 ≤ bT b)
    (hC : ∀ s b, C.welfare lC s b = base s b + v b DC - if dflt s then bC b else 0)
    (hT : ∀ s b, C.welfare lT s b = base s b + v b DT - if dflt s then bT b else 0)
    (hgain : ∀ b, v b DT + bC b ≤ v b DC) (hstrict : ∃ b, v b DT + bC b < v b DC) (hlC : lC ∈ C.feasible) :
    C.Superior lC lT ∧ ¬ C.Justified lT := by
  have hle : ∀ s b, C.welfare lT s b ≤ C.welfare lC s b := by
    intro s b
    rw [hC, hT]
    have := hgain b
    have := hbC b
    have := hbT b
    by_cases hd : dflt s <;> simp only [hd, ite_true, ite_false] <;> linarith
  obtain ⟨b0, hb0⟩ := hstrict
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  have hlt : C.welfare lT s0 b0 < C.welfare lC s0 b0 := by
    rw [hC, hT]
    have := hbC b0
    have := hbT b0
    by_cases hd : dflt s0 <;> simp only [hd, ite_true, ite_false] <;> linarith
  have hsup := Contract.superior_of_paretoBetter (C := C) ⟨hle, s0, b0, hlt⟩
  exact ⟨hsup, Contract.not_justified_of_superior hlC hsup⟩

end Sanctions

/-! ### Models of §3: person 0 the responsible official, persons 1 and 2 the polity's other beings (one of a later
generation); default happens in state 0, the state in which the official is the bad actor (G) -/

namespace SanctionModels

open Worlds.Tab3

/-- **RE holds**: the same lending (each being −1 in the states without default); in default the collective sanction
(`false`) costs every being 1, the targeted one (`true`) only the official. -/
noncomputable def wR (l : Bool) (s b : Fin 3) : ℝ :=
  if l then ![![-2, -1, -1], ![-1, -1, -1], ![-1, -1, -1]] s b
  else ![![-2, -2, -2], ![-1, -1, -1], ![-1, -1, -1]] s b

/-- The table is a welfare table: no value above zero. -/
theorem wR_nonpos (l : Bool) (s b : Fin 3) : wR l s b ≤ 0 := by
  unfold wR; cases l <;> fin_cases s <;> fin_cases b <;> norm_num

/-- **RE is consistent with G3, and the targeted sanction is superior** (better for some, worse for none): it is
justified and the collective sanction is not. -/
theorem reach_model :
    (mk3 Bool wR wR_nonpos).Superior true false ∧ (mk3 Bool wR wR_nonpos).Justified true ∧
      ¬ (mk3 Bool wR wR_nonpos).Justified false ∧ BadMinority (mk3 Bool wR wR_nonpos) := by
  refine (fun h => ⟨h.1, h.2.1, h.2.2, badMinority_mk3⟩)
    (verdict3 (w := wR) (hw := wR_nonpos) (l := true) (fun φ hφ => ?_) ?_)
  · simp [wR, Fin.sum_univ_three]
    linarith [hφ.1 (by norm_num : (-2 : ℝ) ≤ -1)]
  · simp [wR, Fin.sum_univ_three]
    norm_num

/-- **RE fails, and the lending lost outweighs the sanction**: the targeted sanction (`true`) sustains much less
lending (each being −3 without default); in default the collective sanction costs each being 1. -/
noncomputable def wL (l : Bool) (s b : Fin 3) : ℝ :=
  if l then ![![-4, -3, -3], ![-3, -3, -3], ![-3, -3, -3]] s b
  else ![![-2, -2, -2], ![-1, -1, -1], ![-1, -1, -1]] s b

/-- The table is a welfare table: no value above zero. -/
theorem wL_nonpos (l : Bool) (s b : Fin 3) : wL l s b ≤ 0 := by
  unfold wL; cases l <;> fin_cases s <;> fin_cases b <;> norm_num

/-- **RE is needed**: the collective sanction is superior (better for every being in every state) and justified;
the targeted sanction, I11, is not. G3 holds. -/
theorem lending_needed :
    (mk3 Bool wL wL_nonpos).Superior false true ∧ (mk3 Bool wL wL_nonpos).Justified false ∧
      ¬ (mk3 Bool wL wL_nonpos).Justified true ∧ BadMinority (mk3 Bool wL wL_nonpos) := by
  refine (fun h => ⟨h.1, h.2.1, h.2.2, badMinority_mk3⟩)
    (verdict3 (w := wL) (hw := wL_nonpos) (l := false) (fun φ hφ => ?_) ?_)
  · simp [wL, Fin.sum_univ_three]
    linarith [hφ.1 (by norm_num : (-4 : ℝ) ≤ -2), hφ.1 (by norm_num : (-3 : ℝ) ≤ -2),
      hφ.1 (by norm_num : (-3 : ℝ) ≤ -1)]
  · simp [wL, Fin.sum_univ_three]
    norm_num

/-- **RE fails, and the choosers split**: the collective sanction (`false`) sustains more lending (each being −1
without default) but costs every being 3 in default; the targeted one sustains less (−2) and costs only the official
1 in default. -/
noncomputable def wS (l : Bool) (s b : Fin 3) : ℝ :=
  if l then ![![-3, -2, -2], ![-2, -2, -2], ![-2, -2, -2]] s b
  else ![![-4, -4, -4], ![-1, -1, -1], ![-1, -1, -1]] s b

/-- The table is a welfare table: no value above zero. -/
theorem wS_nonpos (l : Bool) (s b : Fin 3) : wS l s b ≤ 0 := by
  unfold wS; cases l <;> fin_cases s <;> fin_cases b <;> norm_num

/-- **The choosers split: both sanctions are justified (a DEFAULT).** The utilitarian strictly prefers the collective
sanction (total −18 against −19), the cautious chooser `min (·, −2)` the targeted one (−19 against −24). G3 holds. -/
theorem split_justified :
    (mk3 Bool wS wS_nonpos).Justified true ∧ (mk3 Bool wS wS_nonpos).Justified false ∧
      BadMinority (mk3 Bool wS wS_nonpos) := by
  refine ⟨justified_bool (chooser_min (-2)) ?_, justified_bool chooser_id ?_, badMinority_mk3⟩
  · simp [wS, Fin.sum_univ_three]
    norm_num
  · simp [wS, Fin.sum_univ_three]
    norm_num

end SanctionModels

/-! ## 4. A subsidy to bequests (Article X8) -/

section Bequests

/-- **The bequest** of a giver of altruism `β` and capacity `k` under the rate `τ`: `β (1 − τ) k`. -/
def bq (β k τ : ℝ) : ℝ := β * (1 - τ) * k

/-- **The giver's choice** (clean, I1; `Tax.giver_best` with altruism `β`): a giver that values its heir's receipt
`(1 − τ) b` at `β` and bears the cost `b²/(2k)` gives `bq β k τ`. -/
theorem altruist_best {β k τ : ℝ} (hk : 0 < k) (b : ℝ) :
    β * (1 - τ) * b - b ^ 2 / (2 * k) ≤ β * (1 - τ) * bq β k τ - bq β k τ ^ 2 / (2 * k) := by
  rw [← sub_nonneg]
  have e : β * (1 - τ) * bq β k τ - bq β k τ ^ 2 / (2 * k) - (β * (1 - τ) * b - b ^ 2 / (2 * k)) =
      (b - bq β k τ) ^ 2 / (2 * k) := by
    unfold bq; field_simp; ring
  rw [e]
  positivity

/-- **The family's welfare from the bequest behind the veil**: the heir's gain `bq` at its own weight `η` (the veil
counts every being: `η = 1`), the giver's altruism `β bq` at the weight `ω` (X8's premise that the giver's welfare
from giving counts: `ω = 1`), less the giver's cost. The subsidy is financed within the heirs' generation, so the heir's
gain is the bequest. -/
noncomputable def famTot (η ω β k τ : ℝ) : ℝ := (η + ω * β) * bq β k τ - bq β k τ ^ 2 / (2 * k)

/-- **The best rate**: `1 − (η + ω β)/β`. -/
noncomputable def tauStar (η ω β : ℝ) : ℝ := 1 - (η + ω * β) / β

/-- At the best rate the bequest is `(η + ω β) k`. -/
theorem bq_tauStar {η ω β k : ℝ} (hβ : β ≠ 0) : bq β k (tauStar η ω β) = (η + ω * β) * k := by
  unfold bq tauStar
  field_simp
  ring

/-- **The gap to the best rate is a square** (clean): `famTot τ* − famTot τ = (bq τ − bq τ*)²/(2k)`. -/
theorem fam_gap {η ω β k : ℝ} (hk : 0 < k) (hβ : β ≠ 0) (τ : ℝ) :
    famTot η ω β k (tauStar η ω β) - famTot η ω β k τ = (bq β k τ - bq β k (tauStar η ω β)) ^ 2 / (2 * k) := by
  unfold famTot
  rw [bq_tauStar hβ]
  field_simp
  ring

/-- **The best rate is the unique best** (clean): every other rate gives the family strictly less. -/
theorem fam_lt {η ω β k τ : ℝ} (hk : 0 < k) (hβ : β ≠ 0) (hτ : τ ≠ tauStar η ω β) :
    famTot η ω β k τ < famTot η ω β k (tauStar η ω β) := by
  have e := fam_gap (η := η) (ω := ω) hk hβ τ
  have hne : bq β k τ - bq β k (tauStar η ω β) ≠ 0 := by
    intro h0
    apply hτ
    have : β * k * (tauStar η ω β - τ) = 0 := by unfold bq at h0; linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (mul_ne_zero hβ hk.ne')
    · linarith
  have : 0 < (bq β k τ - bq β k (tauStar η ω β)) ^ 2 / (2 * k) := by positivity
  linarith

/-- **When the best rate is a subsidy** (clean): `tauStar < 0` exactly when `β < η + ω β`. -/
theorem tauStar_neg_iff {η ω β : ℝ} (hβ : 0 < β) : tauStar η ω β < 0 ↔ β < η + ω * β := by
  rw [tauStar, sub_neg, one_lt_div hβ]

/-- **Behind the veil (`η = ω = 1`) the best rate is the subsidy `−1/β`** (clean; Farhi and Werning 2010). -/
theorem tauStar_veil {β : ℝ} (hβ : 0 < β) : tauStar 1 1 β = -1 / β ∧ tauStar 1 1 β < 0 := by
  refine ⟨?_, (tauStar_neg_iff hβ).2 (by linarith)⟩
  unfold tauStar
  field_simp
  ring

/-- **Counting the heir only through its parent (`η = 0`), the best rate is zero** (clean): the lower end zero of
X8 is the case of later generations that do not count in their own right, which the veil excludes. -/
theorem tauStar_parents_only {β : ℝ} (hβ : β ≠ 0) : tauStar 0 1 β = 0 := by
  unfold tauStar
  field_simp
  ring

/-- **Without the giver's altruism (`ω = 0`), the best rate is `1 − 1/β`** (clean): a subsidy exactly when the giver
weighs its heir's receipt below its own (`β < 1`). -/
theorem tauStar_no_altruism {β : ℝ} (hβ : 0 < β) : tauStar 1 0 β = 1 - 1 / β ∧ (tauStar 1 0 β < 0 ↔ β < 1) := by
  refine ⟨by simp [tauStar], ?_⟩
  rw [tauStar_neg_iff hβ]
  simp

variable {W : World} {C : Contract W}

/-- **(X8) Given transfers, every rate on the responsive part but the best is rejected (every chooser).** Under the
transfers premise (I3(3)) for the beings `G` of the families `ι` (capacities `k i > 0`, one altruism `β > 0`), where the
rate `τ`'s law gives `G` the total `κ s + ∑ famTot`, and the law at `tauStar` is feasible and changes nothing outside
`G`: every rate `τ ≠ tauStar` is not justified. -/
theorem rate_not_justified [Nonempty C.State] {ι : Type*} [Fintype ι] [Nonempty ι] {k : ι → ℝ} (hk : ∀ i, 0 < k i)
    {η ω β : ℝ} (hβ : 0 < β) {G : Finset W.Being} {inhL : ℝ → C.Law} {κ : C.State → ℝ}
    (hT : Contract.Transfers C G) (hf : inhL (tauStar η ω β) ∈ C.feasible)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s + ∑ i, famTot η ω β (k i) τ) {τ : ℝ}
    (hτ : τ ≠ tauStar η ω β) : ¬ C.Justified (inhL τ) :=
  Contract.Transfers.not_justified_of_total hT hf (fun s b hb => (hout _ _ s b hb).le) (htot τ)
    (htot (tauStar η ω β))
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => fam_lt (hk i) hβ.ne' hτ)

/-- **(X8) The zero rate is rejected behind the veil, given transfers (every chooser)**: with `η = ω = 1` the best
rate is `−1/β < 0` (`tauStar_veil`), so zero is not it. -/
theorem zero_rate_not_justified [Nonempty C.State] {ι : Type*} [Fintype ι] [Nonempty ι] {k : ι → ℝ}
    (hk : ∀ i, 0 < k i) {β : ℝ} (hβ : 0 < β) {G : Finset W.Being} {inhL : ℝ → C.Law} {κ : C.State → ℝ}
    (hT : Contract.Transfers C G) (hf : inhL (tauStar 1 1 β) ∈ C.feasible)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s + ∑ i, famTot 1 1 β (k i) τ) :
    ¬ C.Justified (inhL 0) :=
  rate_not_justified hk hβ hT hf hout htot fun h => by linarith [(tauStar_veil hβ).2]

/-- **The giver's own welfare when the heirs finance the subsidy**: its altruism toward the heir's actual gain `bq`
less its cost. -/
noncomputable def giverAct (β k τ : ℝ) : ℝ := β * bq β k τ - bq β k τ ^ 2 / (2 * k)

/-- The giver's welfare is `β² k (1 − τ²)/2`: highest at the zero rate (clean). -/
theorem giverAct_eq {β k τ : ℝ} (hk : 0 < k) : giverAct β k τ = β ^ 2 * k * (1 - τ ^ 2) / 2 := by
  unfold giverAct bq
  field_simp
  ring

/-- **(X8) Without transfers, every positive rate is Pareto-dominated by zero** (clean; every chooser): with
`β, k > 0` and `τ > 0`, both the giver and the heir are strictly better off at the zero rate. -/
theorem positive_rate_pareto {β k τ : ℝ} (hβ : 0 < β) (hk : 0 < k) (hτ : 0 < τ) :
    giverAct β k τ < giverAct β k 0 ∧ bq β k τ < bq β k 0 := by
  rw [giverAct_eq hk, giverAct_eq hk]
  constructor
  · have : 0 < β ^ 2 * k := by positivity
    nlinarith [mul_pos this (pow_pos hτ 2)]
  · unfold bq
    nlinarith [mul_pos (mul_pos hβ hτ) hk]

/-- **Lex.Tax's economy: lower rates are Pareto-better at every rate below one** (clean). With identical families
(`A = Ā`, `k = k̄ > 0`), the giver (`Tax.giverW`, its joy counted from the net gift) and the heir (`Tax.heirE`) are
both strictly better off at any lower rate `τ' < τ < 1`, a subsidy included: zero is not the lower end of the range in
that economy, which has no best rate. -/
theorem warmGlow_lower_pareto {A k τ τ' : ℝ} (hk : 0 < k) (hττ : τ' < τ) (hτ1 : τ < 1) :
    Tax.giverW k τ < Tax.giverW k τ' ∧ Tax.heirE A k A k τ < Tax.heirE A k A k τ' := by
  have e : ∀ t, Tax.heirE A k A k t = A + (1 - t) * k := fun t => by unfold Tax.heirE; ring
  constructor
  · unfold Tax.giverW
    have h1 : (1 - τ) ^ 2 < (1 - τ') ^ 2 := by nlinarith
    have := mul_lt_mul_of_pos_right h1 hk
    linarith
  · rw [e, e]
    nlinarith

/-- **(X8) In Lex.Tax's economy the veil rejects the zero rate where a subsidy is feasible (every chooser, by
Pareto).** As `Tax.inheritance_above_bound_not_justified`, for identical families: the laws `inhL τ` give each giver of
`G` its `Tax.giverW` and each heir its `Tax.heirE` on top of its base; for `τ < 1`, the law at `τ` is not justified when
a law at a lower rate is feasible. -/
theorem warmGlow_not_justified [Nonempty C.State] {G : Finset W.Being} {inhL : ℝ → C.Law} {heir : W.Being → Bool}
    {base : W.Being → ℝ} {A k : ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inhL τ) s b = base b +
      if heir b then Tax.heirE A k A k τ else Tax.giverW k τ)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (hk : 0 < k) (hG : G.Nonempty) {τ τ' : ℝ} (hττ : τ' < τ) (hτ1 : τ < 1) (hf : inhL τ' ∈ C.feasible) :
    ¬ C.Justified (inhL τ) := by
  intro h
  obtain ⟨b0, hb0⟩ := hG
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  have key := warmGlow_lower_pareto (A := A) hk hττ hτ1
  have hlt : ∀ s b, b ∈ G → C.welfare (inhL τ) s b < C.welfare (inhL τ') s b := by
    intro s b hb
    rw [hin τ s b hb, hin τ' s b hb]
    split_ifs
    · linarith [key.2]
    · linarith [key.1]
  refine h.efficient ⟨inhL τ', hf, fun s b => ?_, s0, b0, hlt s0 b0 hb0⟩
  by_cases hb : b ∈ G
  · exact (hlt s b hb).le
  · exact (hout _ _ s b hb).le

end Bequests

/-! ### Models of §4: person 0 a giver, persons 1 and 2 heirs -/

namespace BequestModels

open Worlds.Trans3

/-- The base of the bequest model: under the zero rate (`false`) each person gets 2 (total 6); under the subsidy at
`tauStar` (`true`) the giver, giving more than it would for itself, gets 1, the heirs 2 and 4 (total 7). -/
noncomputable def baseB (l : Bool) : Fin 3 → ℝ := if l then ![1, 2, 4] else ![2, 2, 2]

/-- **Transfers with the bequest economy are consistent with G3, and the zero rate is rejected.** -/
theorem subsidy_model :
    Contract.Transfers (mkT baseB) Finset.univ ∧ BadMinority (mkT baseB) ∧ ¬ (mkT baseB).Justified (false, 0) := by
  have : Nonempty (mkT baseB).State := ⟨((0 : Fin 3), ())⟩
  refine ⟨mkT_transfers baseB, Worlds.mk3_badMinority _ _ _, ?_⟩
  refine Contract.Transfers.not_justified_of_total (G := Finset.univ) (l' := ((true, 0) : TLaw)) (κ := fun _ => 0)
    (x := 6) (y := 7) (mkT_transfers baseB) (Set.mem_univ _) (fun s b hb => absurd (Finset.mem_univ b) hb)
    (fun s => ?_) (fun s => ?_) (by norm_num)
  · show ∑ b ∈ Finset.univ, tw baseB (false, 0) s b = 0 + 6
    simp [tw, baseB, Fin.sum_univ_three]
    norm_num
  · show ∑ b ∈ Finset.univ, tw baseB (true, 0) s b = 0 + 7
    simp [tw, baseB, Fin.sum_univ_three]
    norm_num

/-- The bequest model without transfers: the two laws only. -/
noncomputable def wB (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := baseB l

/-- **Transfers are needed.** Without them the zero rate is justified: the cautious chooser `min (·, 2)`, for whom
the giver (worse off under the subsidy) counts most, strictly prefers it, although the utilitarian prefers the
subsidy. -/
theorem needs_transfers :
    (TermModels.mkM wB).Justified false ∧ ∀ T, (TermModels.mkM wB).value T id false < (TermModels.mkM wB).value T id true := by
  refine ⟨(Worlds.mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt (chooser_min 2)
      (Filter.Eventually.of_forall fun T => ?_)), fun T => ?_⟩
  · rw [Worlds.mk3_value, Worlds.mk3_value]
    norm_num [wB, baseB, min_def]
  · rw [Worlds.mk3_value, Worlds.mk3_value]
    norm_num [wB, baseB]

open Worlds.Tab3 in
/-- **Poorer heirs**: under the zero rate (`false`) the giver has −1 and the heir −3; a small subsidy (`true`) moves
the giver to −3/2 and the heir to −2 (person 2 is unaffected, 0). -/
noncomputable def wP (l : Bool) (_s b : Fin 3) : ℝ := if l then ![-3 / 2, -2, 0] b else ![-1, -3, 0] b

/-- The table is a welfare table: no value above zero. -/
theorem wP_nonpos (l : Bool) (s b : Fin 3) : wP l s b ≤ 0 := by
  unfold wP; cases l <;> fin_cases b <;> norm_num

open Worlds.Tab3 in
/-- **Where heirs are no better off than their givers, every chooser prefers the subsidy, without transfers.** The
heir gains 1, the giver loses 1/2 and stays above the heir: every chooser weakly prefers the subsidy (by concavity,
`Contract.gain_loss`), the utilitarian strictly; the subsidy is justified, the zero rate not. G3 holds. -/
theorem poorer_heirs :
    (mk3 Bool wP wP_nonpos).Superior true false ∧ (mk3 Bool wP wP_nonpos).Justified true ∧
      ¬ (mk3 Bool wP wP_nonpos).Justified false ∧ BadMinority (mk3 Bool wP wP_nonpos) := by
  refine (fun h => ⟨h.1, h.2.1, h.2.2, badMinority_mk3⟩)
    (verdict3 (w := wP) (hw := wP_nonpos) (l := true) (fun φ hφ => ?_) ?_)
  · have hg := Contract.gain_loss hφ (x := -3) (g := 1) (y := -1) (d := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hm := hφ.1 (by norm_num : (-3 / 2 : ℝ) ≤ -1)
    norm_num at hg
    simp [wP, Fin.sum_univ_three]
    nlinarith
  · simp [wP, Fin.sum_univ_three]
    norm_num

end BequestModels

end Lex.BenchmarkGapsII
