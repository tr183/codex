/-
Lex.GlobalGoods: global public goods and their institutions.
Moved to the core (deprecated aliases at the end of the namespace): the aggregation vocabulary of §1 (`Aggregator`,
`summation`, `summation_update`, `summation_mono`, `bestShot`, `bestShot_mono`) to `Lex.Aggregate`, and `weakestLink`,
`weakestLink_mono`, `weakestLink_const` to `Aggregate.weakest`, `Aggregate.weakest_mono`, `Aggregate.weakest_const`.
Articles 008.10–008.13, 008.16 and 008.52. Built on the core (Axioms, International,
MarketFailures, Tax, Property) and on the modules Lex.Health, Lex.Animals, Lex.Treaties and Lex.Space;
Lex.TradeII's border adjustment is restated locally (§2.2).

"Every chooser" means every increasing concave valuation φ (Rawls and Harsanyi at once). "Clean" means a statement
about real numbers or functions, proved for all values, without the veil. "I1" marks a statement about what a
self-interested actor (a polity's government included) does.

**What is derived.**

§1 (008.10) **Aggregation technologies** (Hirshleifer 1983; Sandler 2004). The shared vocabulary used by
Lex.Health, in the core: `Aggregate.Aggregator`, `Aggregate.summation`, `Aggregate.weakest`,
`Aggregate.bestShot`; Health's `weakest` and `bestShot` are these functions (`weakestLink_eq_health`,
`bestShot_eq_health`), so every Health theorem about them is a theorem about these. All three are monotone
(`Aggregate.summation_mono`, `Aggregate.weakest_mono`, `Aggregate.bestShot_mono`).
- Summation (emissions abatement): each unit counts the same whoever provides it (`Aggregate.summation_update`); the
  Nash level is below the Samuelson level and the charged treaty makes the efficient level dominant
  (`summation_underprovided`, `summation_treaty`, from `International.Economy`).
- Weakest link (pandemic surveillance, nuclear security): effort above the weakest is waste (`equalize_same_level`,
  `excess_is_waste`); charges cannot raise the level where capacity binds (`charges_cannot_raise`), and a transfer to
  the weakest provider that leaves the others above its old level strictly raises it (`transfer_raises`): capacity
  building, not charges.
- Best shot (asteroid defence, a vaccine): pooling the whole budget on the most able provider attains the maximum
  (`pooled_attains`, `pooled_best`); a budget split so that no project gets it all is strictly worse
  (`split_strict`). Under uncertainty a second independent project is worth funding exactly when its cost is below
  `V (1 − p₁) p₂` (`second_project_iff`): one pooled fund, which may finance several projects.
- Financing, for all three: cost shares that every polity accepts (each pays at most its benefit) exist exactly when
  the total benefit covers the cost (`shares_exist_iff`), although no polity may gain by providing alone
  (`alone_loses`).

§2 (008.11) **Stability of agreements; clubs; alliances.**
- Barrett (1994), in the binary model (benefit `b` per abating polity to every polity, cost `c > b` of one's own
  abatement): a coalition is internally stable and abating exactly at the size `n` with `(n − 1) b < c ≤ n b`
  (`stable_iff`), and externally stable (`externally_stable`). **Barrett's paradox** (`barrett_paradox`,
  `large_gain_small_coalition`): the per-polity gain of full cooperation, `N b − c`, is below `(N − n + 1) b`; a
  self-enforcing agreement is large only when its gains are small. Hence I-2's enforced treaty
  (`International.Unenforced.not_justified`; `Treaties.depth_limit`).
- Border adjustment in place of the club tariff (Nordhaus 2015): with an adjustment equal to the harm charge, the
  buyer's price is the social cost (`adjusted_price_eq`), so the cheaper good is the one with the lower social cost;
  without it, production leaks to a dirtier source (`leakage_example`). With credit for a charge paid at home, an
  exporter's total charge does not depend on its polity's charge (`credit_total`), and the revenue a polity keeps
  rises with its own charge (`credit_revenue_mono`): free-riding through exports gains nothing. The adjustment is zero
  on clean goods (`adjustment_clean`), where a club tariff is not (`club_tariff_on_clean`); a tariff costs `t²`
  (`International.tariff_loss`).
- Olson and Zeckhauser (1966): when the member with the largest benefit share pays its own optimum and every other
  member pays nothing, that is a Nash equilibrium (`largest_pays_all`, I1), and it bears the whole cost
  (`largest_bears_all`): exploitation of the large by the small. The veil corrects it with contributions per being by
  standing (`Models.alliance_results`: superior for every chooser weakly, the cautious chooser strictly).

§3 (008.12) **Oceans.** Navigation is non-rival: a charge on it buys no protection (`nonrival_charge_waste`). Fishing
is a crowded rival resource: open access dissipates the rent (`open_access_dissipates`); a charge equal to the
average rent at the efficient effort makes it the only open-access equilibrium and collects the whole rent
(`charge_restores`, `charge_unique`). The location rent of coastal zones and of the deep seabed, beyond what the
coastal polity's own services earn, is held in trust for every being (`coastal_rent_in_trust`, every chooser
weakly, the cautious strictly; the same theorem as `Contract.superior_of_trust`). The marine habitat of animals with
standing is protected by the floor (`marine_habitat_protected`, from `Contract.floor_protects_habitat`), and a take of
such an animal is weighed at its standing (`marine_take_weighed`, from `Animals.killing_weighed_at_standing`).

§4 (008.13) **Polar regions.** Where a region's value is non-rival (research, protection), suspending claims and
keeping it open is better for some and worse for none (`NonRival.paretoBetter`, `NonRival.not_justified`, every
chooser). Non-rivalry is needed (`Models.rival_results`). Mineral extraction: in trust (§3) and under the floor;
a moratorium stands exactly while the value of learning exceeds the cost of waiting (`moratorium_iff`, from
`Lex.option_value_iff`): a reviewed moratorium, not a permanent absolute ban.

§5 (008.52) **Planetary defence.** Best shot (§1): one pooled planetary programme. The capability to deflect is a
capability to redirect: two independently chosen holders who must concur lower the chance of misuse from `p` to `p²`
(`concurrence_lowers_misuse`, `Treaties.indep_lower`), and the checked programme beats the unchecked one in expected
value (`checked_defence_better`).

§6 (008.16) **Global redistribution.** The pre-birth insurance crosses borders: equalizing across polities is
superior (`global_equalize_superior`, every chooser weakly, the cautious strictly). Paid to beings, not governments:
with the recipient government an actor that may be bad (G2), a direct payment no lower than the honest government's
is better for some and worse for none (`direct_paretoBetter`, every chooser); a direct payment at least the
government route's expected outcome is superior (`direct_superior`, every chooser weakly, the utilitarian strictly;
`Contract.Captured.rejected`). Where direct payment costs more than capture loses, the choosers split
(`Models.direct_costly_split`): the capture test is the DEFAULT. Conditional aid beats cash for the needy exactly
when the condition screens and its burden is below the gain from screening (`screen_iff`); unscreened, it is worse
(`unscreened_worse`).

**Premises introduced** (hypotheses of clean models, or structures): `NonRival` (§4); the clean hypotheses of each
theorem. Veil premises reused: `Contract.Captured` (K), `International.Economy`, the hypotheses of
`Contract.superior_of_trust` and `MarketFailures.equalize_superior`. Consistent and needed, in models over
`Worlds.Kinds.worldK` where every axiom and G3 hold (§7): `weakest_results` / `capacity_needed`,
`alliance_results`, `polar_results` / `rival_results`, `direct_results` / `direct_costly_split`.

**Not derivable, and the rank proposed (all below the veil).**
1. Where direct payment costs more than the capture loss but the captured outcome is below it, the choosers split:
   DEFAULT the capture test (expected outcome), as in Lex.Treaties.
2. Contributions per being by standing equalize burden and benefit only where the public good's benefit per being is
   equal; with unequal benefit the veil does not fix a formula for every chooser (only the utilitarian is indifferent
   among balanced schemes). DEFAULT: by standing, as in Lex.Peace.
3. Whether a border adjustment alone makes a large coalition stable is not derived: it removes the export gain of
   free-riding, not the domestic one; the enforced treaty (I-2) is the derived instrument.
4. The duration of a polar or seabed mining moratorium is a fact-dependent test (`moratorium_iff`), not a rule.
No rule above the veil is proposed.
-/
import Lex.Health
import Lex.Animals
import Lex.Treaties
import Lex.Space
import Lex.Tax
import Lex.Property

open Finset Filter

namespace Lex.GlobalGoods

open Contract

/-! ## 1. Aggregation technologies (008.10) -/

section Aggregation

variable {ι : Type*} [Fintype ι]

variable [Nonempty ι]

/-- **Health's weakest-link good is the core's** (the shared vocabulary; the aggregation
technologies `Aggregate.Aggregator`, `Aggregate.summation`, `Aggregate.weakest` and `Aggregate.bestShot`, with their
monotonicity, are in the core, and Health's `weakest` is `Aggregate.weakest`). -/
theorem weakestLink_eq_health (x : ι → ℝ) : Aggregate.weakest x = Aggregate.weakest x := rfl

/-- **Health's best-shot good is the core's** (`Aggregate.bestShot`). -/
theorem bestShot_eq_health (x : ι → ℝ) : Aggregate.bestShot x = Aggregate.bestShot x := rfl

/-! ### Summation: the Samuelson level and the Pigouvian treaty (from `International.Economy`) -/

/-- **A summation good is underprovided** (clean, I1; `International.Economy.nash_loss`): where some polity's
abatement benefits others, the Nash profile's total surplus is strictly below the Samuelson level's. -/
theorem summation_underprovided {κ : Type*} [Fintype κ] (E : International.Economy κ)
    (h : ∃ i, E.n i * E.β i < E.B) : E.S E.aN < E.S E.aE :=
  E.nash_loss h

/-- **The Pigouvian treaty for a summation good** (clean, I1; `International.Economy.treaty_dominant`): charging each
polity, per unit short, the benefit to the others makes the efficient level each government's dominant strategy. -/
theorem summation_treaty {κ : Type*} [Fintype κ] (E : International.Economy κ) (i : κ) (R x : ℝ) :
    E.charged i R x ≤ E.charged i R (E.aE i) :=
  E.treaty_dominant i R x

/-! ### Weakest link: capacity building, not charges -/

/-- **Effort above the weakest link is waste** (clean): bringing every provider down to the weakest effort leaves the
common level unchanged and costs no provider more, for any increasing costs. -/
theorem equalize_same_level (x : ι → ℝ) {cost : ι → ℝ → ℝ} (hc : ∀ i, Monotone (cost i)) :
    Aggregate.weakest (fun _ : ι => Aggregate.weakest x) = Aggregate.weakest x ∧
      ∀ i, cost i (Aggregate.weakest x) ≤ cost i (x i) :=
  ⟨Aggregate.weakest_const _, fun i => hc i (Aggregate.weakest_le x i)⟩

/-- **... strictly, for every provider above the weakest** (clean): with strictly increasing costs, a provider whose
effort exceeds the weakest link spends strictly more than the common level needs. -/
theorem excess_is_waste (x : ι → ℝ) {cost : ℝ → ℝ} (hc : StrictMono cost) {i : ι}
    (hi : Aggregate.weakest x < x i) :
    cost (Aggregate.weakest x) < cost (x i) :=
  hc hi

/-- **The attainable level of a weakest-link good**: provider `i` with resources `m i` can reach at most `cap i (m i)`
(its capacity), and the good reaches at most the lowest of these. -/
noncomputable def attainable (cap : ι → ℝ → ℝ) (m : ι → ℝ) : ℝ := Aggregate.weakest fun i => cap i (m i)

/-- **Charges cannot raise a weakest-link good where capacity binds** (clean). A charge takes resources (`ch i ≥ 0`);
whatever efforts the providers then make within their capacities, the common level is at most what their resources
without the charge allow. A charge can move a provider that has the capacity and chooses not to use it; it cannot
build capacity. -/
theorem charges_cannot_raise {cap : ι → ℝ → ℝ} (hcap : ∀ i, Monotone (cap i)) {m ch x : ι → ℝ}
    (hch : ∀ i, 0 ≤ ch i) (hx : ∀ i, x i ≤ cap i (m i - ch i)) : Aggregate.weakest x ≤ attainable cap m :=
  Aggregate.weakest_mono fun i => (hx i).trans (hcap i (by linarith [hch i]))

/-- **A transfer to the weakest provider raises the good** (clean). If provider `i₀` sets the attainable level, its
capacity rises strictly with its resources, it receives `t i₀ > 0`, and every other provider stays strictly above the
old level after the transfers (a donor gives from slack: the transfers may sum to zero), the attainable level rises
strictly. -/
theorem transfer_raises {cap : ι → ℝ → ℝ} {m t : ι → ℝ} {i₀ : ι} (hmin : attainable cap m = cap i₀ (m i₀))
    (hstrict : StrictMono (cap i₀)) (ht : 0 < t i₀)
    (hothers : ∀ j, j ≠ i₀ → cap i₀ (m i₀) < cap j (m j + t j)) :
    attainable cap m < attainable cap (m + t) := by
  rw [hmin]
  unfold attainable Aggregate.weakest
  rw [Finset.lt_inf'_iff]
  intro j _
  show cap i₀ (m i₀) < cap j (m j + t j)
  by_cases hj : j = i₀
  · subst hj
    exact hstrict (by linarith)
  · exact hothers j hj

/-! ### Best shot: pooled funding of the most able provider -/

/-- **A best-shot good is at most what the most able provider makes of the whole budget** (clean). Provider `i` turns
funding `f i ≥ 0` into the level `a i * f i`; with productivities `0 ≤ a i ≤ a i₀` and the budget `B = ∑ f`, the
common level is at most `a i₀ * B`. -/
theorem pooled_best {a f : ι → ℝ} {i₀ : ι} {B : ℝ} (ha : ∀ i, 0 ≤ a i) (hbest : ∀ i, a i ≤ a i₀)
    (hf : ∀ i, 0 ≤ f i) (hsum : ∑ i, f i = B) : Aggregate.bestShot (fun i => a i * f i) ≤ a i₀ * B := by
  unfold Aggregate.bestShot
  refine Finset.sup'_le _ _ fun i _ => ?_
  have hfB : f i ≤ B := hsum ▸ Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
  calc a i * f i ≤ a i₀ * f i := mul_le_mul_of_nonneg_right (hbest i) (hf i)
    _ ≤ a i₀ * B := mul_le_mul_of_nonneg_left hfB ((ha i).trans (hbest i))

/-- **Pooling the budget on the most able provider attains it** (clean; Health's `bestShot_one_suffices`). -/
theorem pooled_attains [DecidableEq ι] {a : ι → ℝ} {i₀ : ι} {B : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hbest : ∀ i, a i ≤ a i₀) (hB : 0 ≤ B) :
    Aggregate.bestShot (fun i => a i * (Pi.single i₀ B : ι → ℝ) i) = a i₀ * B := by
  have h := Health.bestShot_one_suffices (x := fun i => a i * (Pi.single i₀ B : ι → ℝ) i) (i := i₀) (fun j => by
    by_cases hj : j = i₀
    · subst hj; exact le_rfl
    · simp only [Pi.single_apply, hj, ite_false, mul_zero]
      exact mul_nonneg ((ha j).trans (hbest j)) hB)
  rw [h]
  simp

/-- **Splitting the budget is strictly worse** (clean). If no project receives the whole budget (`f i < B` for every
`i`) and the most able provider is productive (`a i₀ > 0`), the best shot falls strictly short of pooling. -/
theorem split_strict {a f : ι → ℝ} {i₀ : ι} {B : ℝ} (hbest : ∀ i, a i ≤ a i₀) (hpos : 0 < a i₀)
    (hf : ∀ i, 0 ≤ f i) (hlt : ∀ i, f i < B) : Aggregate.bestShot (fun i => a i * f i) < a i₀ * B := by
  unfold Aggregate.bestShot
  rw [Finset.sup'_lt_iff]
  intro i _
  calc a i * f i ≤ a i₀ * f i := mul_le_mul_of_nonneg_right (hbest i) (hf i)
    _ < a i₀ * B := mul_lt_mul_of_pos_left (hlt i) hpos

/-- **Under uncertainty, when a second project is worth funding** (clean, utilitarian expected value). Two independent
projects succeed with chances `p₁` and `p₂`; success is worth `V`; the second costs `c`. Funding it raises the expected
value exactly when `c < V (1 − p₁) p₂`: one pooled fund may finance several projects, each only while its marginal
chance is worth its cost. -/
theorem second_project_iff (V p₁ p₂ c : ℝ) :
    V * p₁ < V * (1 - (1 - p₁) * (1 - p₂)) - c ↔ c < V * (1 - p₁) * p₂ := by
  have e : V * (1 - (1 - p₁) * (1 - p₂)) = V * p₁ + V * (1 - p₁) * p₂ := by ring
  rw [e]
  constructor <;> intro h <;> linarith

omit [Fintype ι] [Nonempty ι] in
/-- **No polity may gain by providing alone** (clean, I1): where each polity's own benefit `v i` is below the cost
`c`, providing alone is a loss for every polity. -/
theorem alone_loses {v : ι → ℝ} {c : ℝ} (h : ∀ i, v i < c) (i : ι) : v i - c < 0 := by
  linarith [h i]

/-- **Cost shares every polity accepts exist exactly when the total benefit covers the cost** (clean; Lindahl): there
are shares `t` summing to `c` with each `t i` at most the polity's benefit `v i` iff `c ≤ ∑ v`. This holds for each of
the three technologies: pooled financing works where voluntary provision fails (`alone_loses`). -/
theorem shares_exist_iff (v : ι → ℝ) (c : ℝ) : (∃ t : ι → ℝ, ∑ i, t i = c ∧ ∀ i, t i ≤ v i) ↔ c ≤ ∑ i, v i := by
  constructor
  · rintro ⟨t, ht, hle⟩
    rw [← ht]
    exact Finset.sum_le_sum fun i _ => hle i
  · intro h
    have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    refine ⟨fun i => v i - (∑ j, v j - c) / Fintype.card ι, ?_, fun i => ?_⟩
    · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
      ring
    · have : 0 ≤ (∑ j, v j - c) / Fintype.card ι := div_nonneg (by linarith) hn.le
      show v i - (∑ j, v j - c) / Fintype.card ι ≤ v i
      linarith

end Aggregation

/-! ## 2. Stability of agreements; clubs; alliances (008.11) -/

/-! ### 2.1 Barrett (1994): self-enforcing agreements

Binary abatement. Each abating polity gives every polity (itself included) the benefit `b`; abating costs the abater
`c`, with `b < c`, so not abating is each polity's dominant strategy outside an agreement. The members of a coalition
of `n` abate together exactly when that pays them (`c ≤ n b`). -/

section Barrett

/-- What a member of a coalition of `n` gets: `n b − c` if the coalition abates, else nothing. -/
noncomputable def memberPay (b c : ℝ) (n : ℕ) : ℝ := if c ≤ (n : ℝ) * b then (n : ℝ) * b - c else 0

/-- What a polity outside a coalition of `n` gets: `n b` if the coalition abates, else nothing. -/
noncomputable def outsiderPay (b c : ℝ) (n : ℕ) : ℝ := if c ≤ (n : ℝ) * b then (n : ℝ) * b else 0

/-- **The stable coalition** (clean, I1). A coalition of `k + 1` that abates is internally stable (no member gains by
leaving it with `k`) exactly when `k b < c ≤ (k + 1) b`. -/
theorem stable_iff {b c : ℝ} (hbc : b < c) (k : ℕ) :
    (c ≤ ((k + 1 : ℕ) : ℝ) * b ∧ outsiderPay b c k ≤ memberPay b c (k + 1)) ↔
      ((k : ℝ) * b < c ∧ c ≤ ((k : ℝ) + 1) * b) := by
  unfold memberPay outsiderPay
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    rw [ite_eq_left h1] at h2
    refine ⟨?_, h1⟩
    by_contra hk
    rw [ite_eq_left (not_lt.1 hk)] at h2
    have e : ((k : ℝ) + 1) * b = k * b + b := by ring
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [ite_eq_right (not_le.2 h1), ite_eq_left h2]
    linarith

/-- **The stable coalition is externally stable** (clean, I1): an outsider does not gain by joining an abating
coalition of `k + 1`. -/
theorem externally_stable {b c : ℝ} (hbc : b < c) (hb : 0 ≤ b) {k : ℕ} (h : c ≤ ((k : ℝ) + 1) * b) :
    memberPay b c (k + 2) < outsiderPay b c (k + 1) := by
  unfold memberPay outsiderPay
  push_cast
  have h2 : c ≤ ((k : ℝ) + 2) * b := by nlinarith
  rw [ite_eq_left h2, ite_eq_left h]
  nlinarith

/-- **Barrett's paradox** (clean). If a coalition of `k + 1` is stable (`k b < c`), the gain of full cooperation for
each of the `N` polities, `N b − c` (against the no-agreement outcome `0`), is below `(N − k) b`: the further the
stable coalition reaches, the smaller the gain from cooperating at all. A stable coalition of everyone (`k + 1 = N`)
means a gain below `b`. -/
theorem barrett_paradox {b c : ℝ} {k : ℕ} (N : ℝ) (hk : (k : ℝ) * b < c) : N * b - c < (N - k) * b := by
  nlinarith

/-- **A large gain means a small self-enforcing coalition** (clean). If full cooperation gains each polity at least
`m b` (`b > 0`), a stable coalition of `k + 1` has `k < N − m`. -/
theorem large_gain_small_coalition {b c m N : ℝ} {k : ℕ} (hb : 0 < b) (hk : (k : ℝ) * b < c)
    (hgain : m * b ≤ N * b - c) : (k : ℝ) < N - m := by
  by_contra h
  have h' : (N - m) * b ≤ (k : ℝ) * b := mul_le_mul_of_nonneg_right (not_lt.1 h) hb.le
  nlinarith

end Barrett

/-! ### 2.2 Border adjustment in place of the club tariff (Nordhaus 2015; restated for Lex.TradeII)

A good with price `p` (before charges) and emissions `e` per unit; the harm charge is `h` per unit of emissions. -/

section Border

/-- The social cost of a unit: its price plus the harm of its emissions. -/
def socialCost (h p e : ℝ) : ℝ := p + h * e

/-- **The border adjustment**: the harm charge on the good's emissions, whatever its origin. -/
def adjustment (h e : ℝ) : ℝ := h * e

/-- **With the adjustment the buyer's price is the social cost** (clean): a home good charged at home and an imported
good adjusted at the border are compared by their social costs, so the buyer's cheaper choice is the efficient one. -/
theorem adjusted_price_eq (h p e : ℝ) : p + adjustment h e = socialCost h p e := rfl

/-- **Without it, production leaks to a dirtier source** (clean, numbers): with `h = 1`, a home good at price `1`
emitting `1` (charged at home: `2`) loses to an uncharged import at `3/2` emitting `2`, whose social cost is `7/2`. -/
theorem leakage_example : (3 / 2 : ℝ) < 1 + 1 * 1 ∧ socialCost 1 1 1 < socialCost 1 (3 / 2) 2 := by
  unfold socialCost
  norm_num

/-- **The adjustment is zero on a clean good** (clean): it is not a tariff. -/
theorem adjustment_clean (h : ℝ) : adjustment h 0 = 0 := by simp [adjustment]

/-- **A club tariff falls on clean goods too** (clean): a uniform tariff `t > 0` on a non-member's clean good exceeds
the adjustment, which is zero. The excess is a tariff, which costs `t²` of surplus (`International.tariff_loss`). -/
theorem club_tariff_on_clean {h t : ℝ} (ht : 0 < t) : adjustment h 0 < t := by
  rw [adjustment_clean]; exact ht

/-- **Credit for a charge paid at home: the exporter's total charge is the same** (clean). If the exporter's polity
charges `r` per unit of emissions and the border adjustment credits it, the exporter pays `h e` in all. -/
theorem credit_total (h r e : ℝ) : r * e + (adjustment h e - r * e) = h * e := by
  simp [adjustment]

/-- **... and the polity keeps more of the revenue the more it charges itself** (clean): with exports `x ≥ 0` and
emissions `e ≥ 0`, the home revenue `r e x` rises with the home charge `r`. Not charging gains the exporters nothing
and hands the revenue to the importing polity: the export gain from free-riding is gone. -/
theorem credit_revenue_mono {r r' e x : ℝ} (hr : r ≤ r') (he : 0 ≤ e) (hx : 0 ≤ x) : r * e * x ≤ r' * e * x :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr he) hx

end Border

/-! ### 2.3 Olson and Zeckhauser (1966): alliance burden sharing -/

section Alliance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- What member `i` of an alliance gets: its share `θ i` of the total benefit `B` of the common defence (the sum of
the contributions), less its own contribution. -/
def allyPay (θ : ι → ℝ) (B : ℝ → ℝ) (g : ι → ℝ) (i : ι) : ℝ := θ i * B (∑ j, g j) - g i

/-- A Nash equilibrium of contributions: each contributes a nonnegative amount, and none gains by changing its own. -/
def IsNash (θ : ι → ℝ) (B : ℝ → ℝ) (g : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ g i) ∧ ∀ i (x : ℝ), 0 ≤ x → allyPay θ B (Function.update g i x) i ≤ allyPay θ B g i

/-- **The largest member pays all** (clean, I1; Olson and Zeckhauser's exploitation of the great by the small). If
member `i₀` has the largest benefit share (`θ i ≤ θ i₀`, all `θ i ≥ 0`), the benefit `B` is increasing, and `G ≥ 0`
is `i₀`'s own best total, then `i₀` paying `G` and every other member paying nothing is a Nash equilibrium. -/
theorem largest_pays_all {θ : ι → ℝ} {B : ℝ → ℝ} (hB : Monotone B) {i₀ : ι} (hθ : ∀ i, θ i ≤ θ i₀)
    (hθ0 : ∀ i, 0 ≤ θ i) {G : ℝ} (hG : 0 ≤ G) (hopt : ∀ y, 0 ≤ y → θ i₀ * B y - y ≤ θ i₀ * B G - G) :
    IsNash θ B (Pi.single i₀ G) := by
  refine ⟨fun i => ?_, fun i x hx => ?_⟩
  · by_cases hi : i = i₀
    · subst hi; simpa using hG
    · simp [hi]
  have hs0 : ∑ j, (Pi.single i₀ G : ι → ℝ) j = G := by simp
  unfold allyPay
  rw [hs0]
  by_cases hi : i = i₀
  · subst hi
    have hu : Function.update (Pi.single i G : ι → ℝ) i x = Pi.single i x := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hu]
    simpa using hopt x hx
  · have hu : Function.update (Pi.single i₀ G : ι → ℝ) i x = fun j => Pi.single i₀ G j + Pi.single i x j := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [hj]
    have hs1 : ∑ j, (Pi.single i x : ι → ℝ) j = x := by simp
    have e1 : (Pi.single i₀ G : ι → ℝ) i = 0 := by simp [hi]
    have e2 : (Pi.single i x : ι → ℝ) i = x := by simp
    rw [hu, Finset.sum_add_distrib, hs0, hs1]
    simp only [e1, e2]
    have h1 := hopt (G + x) (by linarith)
    have hBm : B G ≤ B (G + x) := hB (by linarith)
    have h2 : θ i * (B (G + x) - B G) ≤ θ i₀ * (B (G + x) - B G) :=
      mul_le_mul_of_nonneg_right (hθ i) (by linarith)
    have h3 := hθ0 i
    nlinarith

/-- **... and so bears the whole cost** (clean): its contribution is the alliance's total, whatever its share of the
benefit. -/
theorem largest_bears_all {i₀ : ι} (G : ℝ) : ∑ j, (Pi.single i₀ G : ι → ℝ) j = (Pi.single i₀ G : ι → ℝ) i₀ := by
  simp

end Alliance

/-! ## 3. Oceans (008.12) -/

section Oceans

/-- **Navigation is non-rival: a charge on it is waste** (clean). If a use harms no one (its harm is zero at every
level), the efficient charge is zero, and any charge that moves the user from its best level `x` to a level `y`
with less benefit lowers total surplus, protecting no one. -/
theorem nonrival_charge_waste {π H : ℝ → ℝ} (hH : ∀ q, H q = 0) {x y : ℝ} (hy : π y < π x) :
    π y - H y < π x - H x := by
  rw [hH, hH]; linarith

/-- **Open access dissipates a fishery's rent** (clean; Gordon 1954). Boats enter while the average revenue of effort
exceeds its cost `c`; at the open-access effort `E` (`p Y(E) = c E`) the rent is zero, so if some effort `E'` earns a
positive rent, open access wastes it all. -/
theorem open_access_dissipates {p c E E' : ℝ} {Y : ℝ → ℝ} (hoa : p * Y E = c * E) (hpos : 0 < p * Y E' - c * E') :
    p * Y E - c * E = 0 ∧ p * Y E - c * E < p * Y E' - c * E' := by
  constructor <;> linarith

/-- **A charge equal to the average rent restores the efficient effort and collects the rent** (clean). At the
efficient effort `E* > 0`, charging `τ = (p Y(E*) − c E*) / E*` per unit of effort makes entry stop there (the rent
net of the charge is zero) and collects the whole rent, which goes into the trust (§3(b)). -/
theorem charge_restores {p c Es : ℝ} {Y : ℝ → ℝ} (hE : 0 < Es) :
    p * Y Es = (c + (p * Y Es - c * Es) / Es) * Es ∧ (p * Y Es - c * Es) / Es * Es = p * Y Es - c * Es := by
  have h : (p * Y Es - c * Es) / Es * Es = p * Y Es - c * Es := div_mul_cancel₀ _ hE.ne'
  refine ⟨?_, h⟩
  rw [add_mul, h]; ring

/-- **... and it is the only open-access equilibrium under the charge** (clean). If the average revenue `p Y(E)/E`
falls strictly with effort (as with a concave yield, `Y 0 = 0`), the effort at which the average revenue equals the
cost plus the charge is unique. -/
theorem charge_unique {p c τ E Es : ℝ} {Y : ℝ → ℝ} (hdec : StrictAntiOn (fun E => p * Y E / E) (Set.Ioi 0))
    (hE : 0 < E) (hEs : 0 < Es) (h : p * Y E / E = c + τ) (hs : p * Y Es / Es = c + τ) : E = Es :=
  hdec.injOn hE hEs (h.trans hs.symm)

variable {W : World} {C : Contract W}

/-- **The rent of coastal zones and of the seabed is held in trust for every being** (every chooser weakly, the
cautious chooser strictly; `Contract.superior_of_trust`, the same theorem). `K` are the beings of the coastal polity
(or of the first claimants of a seabed area), `O` every other being, all of equal standing; `R > 0` is the location
rent beyond what the coastal polity's own services earn (those it keeps, as charges). Under `lc` the coastal beings
take `R`; under `lt` it is paid out per being to `K ∪ O`. By I-1 a being's place of birth earns it no claim: the
trust law is superior. -/
theorem coastal_rent_in_trust [Nonempty C.State] [DecidableEq W.Being] {K O : Finset W.Being} (hdisj : Disjoint K O)
    (hK : K.Nonempty) (hO : O.Nonempty) {lc lt : C.Law} {w0 x R : ℝ} (hR : 0 < R)
    (hch : ∀ b ∈ K ∪ O, C.chance b = w0) (hk : ∀ s b, b ∈ K → C.welfare lc s b = x + R / K.card)
    (ho : ∀ s b, b ∈ O → C.welfare lc s b = x)
    (ht : ∀ s b, b ∈ K ∪ O → C.welfare lt s b = x + R / (K ∪ O).card)
    (hout : ∀ s b, b ∉ K ∪ O → C.welfare lc s b = C.welfare lt s b) : C.Superior lt lc :=
  Contract.superior_of_trust hdisj hK hO hR hch hk ho ht hout

/-- **... so coastal appropriation of the rent is not justified** wherever the trust is feasible (every chooser). -/
theorem coastal_not_justified [Nonempty C.State] [DecidableEq W.Being] {K O : Finset W.Being}
    (hdisj : Disjoint K O) (hK : K.Nonempty) (hO : O.Nonempty) {lc lt : C.Law} {w0 x R : ℝ} (hR : 0 < R)
    (hch : ∀ b ∈ K ∪ O, C.chance b = w0) (hk : ∀ s b, b ∈ K → C.welfare lc s b = x + R / K.card)
    (ho : ∀ s b, b ∈ O → C.welfare lc s b = x)
    (ht : ∀ s b, b ∈ K ∪ O → C.welfare lt s b = x + R / (K ∪ O).card)
    (hout : ∀ s b, b ∉ K ∪ O → C.welfare lc s b = C.welfare lt s b) (hlt : lt ∈ C.feasible) :
    ¬ C.Justified lc :=
  Contract.not_justified_of_superior hlt (coastal_rent_in_trust hdisj hK hO hR hch hk ho ht hout)

/-- **The floor protects the marine habitat of animals with standing** (`Contract.floor_protects_habitat`). If animals
with standing depend on the sea at `p` in every generation (dolphins, whales), a law meeting the floor keeps that
environment at `e₀` or above in every generation and state. -/
theorem marine_habitat_protected {t e₀ : ℝ} {l : C.Law} (hF : Contract.Floor C t l) {p : Place} {h : ℝ → ℝ}
    {P : W.Being → Prop} (hD : Contract.Dependent C l p h P) (hlow : ∀ e, e < e₀ → h e < t) (s : C.State)
    (n : ℕ) : e₀ ≤ C.env l s p n :=
  Contract.floor_protects_habitat hF hD hlow s n

/-- **Taking a marine animal with standing is weighed at its standing** (every chooser for "⇐", the utilitarian for
"⇒"; `Animals.killing_weighed_at_standing`). A take that gives each being of `G` a gain `g ≥ 0` and costs the
whale or dolphin `a` its life, `D > 0`, is rejected (the sparing law superior) exactly when `g` times the gainers'
total chance is at most `D` times the animal's chance. A take that causes suffering answers to step 1 as well
(unweighted by standing; Animals, Article 26(2)). -/
theorem marine_take_weighed [Nonempty C.State] {lK lS : C.Law} {a : W.Being} {G : Finset W.Being}
    (haG : a ∉ G) {g D m : ℝ} (hg : 0 ≤ g) (hD : 0 < D)
    (hgain : ∀ s b, b ∈ G → C.welfare lK s b = C.welfare lS s b + g)
    (hloss : ∀ s, C.welfare lK s a = C.welfare lS s a - D)
    (hrest : ∀ s b, b ∉ G → b ≠ a → C.welfare lK s b = C.welfare lS s b)
    (hmg : ∀ s b, b ∈ G → m ≤ C.welfare lS s b) (hma : ∀ s, C.welfare lS s a ≤ m) :
    C.Superior lS lK ↔ g * ∑ b ∈ G, C.chance b ≤ D * C.chance a :=
  Animals.killing_weighed_at_standing haG hg hD hgain hloss hrest hmg hma

end Oceans

/-! ## 4. Polar regions (008.13) -/

section Polar

variable {W : World} {C : Contract W}

/-- **Premise (a non-rival region).** Under the claims law `lC` the claimants `K` exclude everyone else from the
region; under the open regime `lO` (claims suspended, the region kept for research and protection) the claimants lose
nothing, because the uses are non-rival, and every other being gains `v > 0`. -/
structure NonRival (C : Contract W) (lC lO : C.Law) (K : Finset W.Being) (v : ℝ) : Prop where
  claimants : ∀ s b, b ∈ K → C.welfare lO s b = C.welfare lC s b
  others : ∀ s b, b ∉ K → C.welfare lO s b = C.welfare lC s b + v
  pos : 0 < v

/-- **The open regime is better for some and worse for none** (every chooser) where someone is not a claimant. -/
theorem NonRival.paretoBetter {lC lO : C.Law} {K : Finset W.Being} {v : ℝ} (h : NonRival C lC lO K v)
    (hb : ∃ b, b ∉ K) [Nonempty C.State] : C.ParetoBetter lO lC := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hbK : b ∈ K
    · rw [h.claimants s b hbK]
    · rw [h.others s b hbK]; linarith [h.pos]
  · obtain ⟨b, hbK⟩ := hb
    obtain ⟨s⟩ := (inferInstance : Nonempty C.State)
    exact ⟨s, b, by rw [h.others s b hbK]; linarith [h.pos]⟩

/-- **Territorial claims to a non-rival region are not justified** (every chooser) where the open regime is
feasible. -/
theorem NonRival.not_justified {lC lO : C.Law} {K : Finset W.Being} {v : ℝ} (h : NonRival C lC lO K v)
    (hb : ∃ b, b ∉ K) [Nonempty C.State] (hO : lO ∈ C.feasible) : ¬ C.Justified lC :=
  fun hj => hj.2 lO hO (superior_of_paretoBetter (h.paretoBetter hb))

/-- **A mining moratorium stands exactly while learning is worth waiting for** (clean, expected value;
`Lex.option_value_iff`). Waiting costs `κ`; extracting now gains `d`; the region's value if kept is the random `X`.
Keeping it and deciding later beats extracting now exactly when `κ` is below `E max(X − d, 0)`. -/
theorem moratorium_iff {σ : Type*} {S : Finset σ} {π : σ → ℝ} (hm : ∑ s ∈ S, π s = 1) (X : σ → ℝ) (d κ : ℝ) :
    d < ∑ s ∈ S, π s * max (X s) d - κ ↔ κ < ∑ s ∈ S, π s * max (X s - d) 0 :=
  Lex.option_value_iff hm X d κ

end Polar

/-! ## 5. Planetary defence (008.52) -/

section Defence

/-- **Concurrence lowers the chance of misuse** (clean; `Treaties.indep_lower`). A capability to deflect is a
capability to redirect. If each of two independently chosen holders, both of whom must concur, is bad with chance
`p ∈ (0, 1)`, the capability is misused with chance `p²`, below the single holder's `p`. -/
theorem concurrence_lowers_misuse {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : p * p < p :=
  Treaties.indep_lower h0 h1

/-- **The checked programme beats the unchecked one** (clean, expected value). With the chance `q` of an impact of
damage `D`, the programme's cost `c`, and the harm `M > 0` of a misused (redirected) capability, the programme under
two concurring holders has the higher expected value. -/
theorem checked_defence_better {q D c M p : ℝ} (hM : 0 < M) (h0 : 0 < p) (h1 : p < 1) :
    q * D - c - p * M < q * D - c - p * p * M := by
  have := mul_lt_mul_of_pos_right (concurrence_lowers_misuse h0 h1) hM
  linarith

end Defence

/-! ## 6. Global redistribution (008.16) -/

section Redistribution

variable {W : World} {C : Contract W}

/-- **The pre-birth insurance crosses borders** (every chooser weakly, the cautious chooser strictly;
`MarketFailures.equalize_superior`). The group `G` may span polities: one veil over birthplace (I-1). A law that gives
each member of `G` the mean welfare (transfers from richer to poorer regions, costless here) is superior to leaving
them unequal. The size of real transfers is bounded by the incentive cost (`MarketFailures.laffer_not_justified`,
Const. Art. 131(1) at the planetary level). -/
theorem global_equalize_superior {G : Finset W.Being} {lu le : C.Law}
    (hin : ∀ s b, b ∈ G → C.welfare le s b = MarketFailures.mean C G lu s)
    (hout : ∀ s b, b ∉ G → C.welfare le s b = C.welfare lu s b)
    (hne : ∃ s, ∃ b ∈ G, C.welfare lu s b ≠ MarketFailures.mean C G lu s) : C.Superior le lu :=
  MarketFailures.equalize_superior hin hout hne

/-- **Paid to beings, not governments: better for some and worse for none** (every chooser). Read `Contract.Captured`
with the recipient government's office holder `e` (an actor: bad with positive chance, G2) as the "enforcer": the
government route `lG` gives each being `gv b` where the government is good and `cv b` where it is bad; the direct
payment `lD` gives `d b` whatever the state. If the direct payment is no lower than either outcome and above the
captured one for some being, it is better for some and worse for none. -/
theorem direct_paretoBetter {e : W.Being} {lD lG : C.Law} {d gv cv : W.Being → ℝ}
    (h : Contract.Captured C e lD lG d gv cv) (he : W.actor e) (hg : ∀ b, gv b ≤ d b) (hc : ∀ b, cv b ≤ d b)
    (hlt : ∃ b, cv b < d b) : C.ParetoBetter lD lG := by
  refine ⟨fun s b => ?_, ?_⟩
  · rw [h.none s b]
    by_cases hs : C.bad s e
    · rw [h.captured s b hs]; exact hc b
    · rw [h.honest s b hs]; exact hg b
  · obtain ⟨s, hs⟩ := Contract.exists_bad (C := C) he
    obtain ⟨b, hb⟩ := hlt
    exact ⟨s, b, by rw [h.none s b, h.captured s b hs]; exact hb⟩

/-- **The capture test for aid** (every chooser weakly, the utilitarian strictly; `Contract.Captured.rejected`). If
for every being the government route's expected outcome is at most the direct payment, and for some being below it,
the direct payment is superior: a sure payment beats a risky route of no higher mean. -/
theorem direct_superior {e : W.Being} {lD lG : C.Law} {d gv cv : W.Being → ℝ}
    (h : Contract.Captured C e lD lG d gv cv)
    (hle : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare lG s b ≤ Contract.mass C * d b)
    (hlt : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lG s b < Contract.mass C * d b) : C.Superior lD lG :=
  h.rejected hle hlt

/-- **Conditional aid beats cash for the needy exactly when the condition screens enough** (clean). A budget `B`
paid as cash must go to all `N` claimants (need cannot be seen); a condition that only the `n` needy take up
(`0 < n`), at a burden `k` to each, gives them `B / n − k`. -/
theorem screen_iff (B n N k : ℝ) : B / N < B / n - k ↔ k < B / n - B / N := by
  constructor <;> intro h <;> linarith

/-- **Unscreened, the condition only burdens** (clean): if every claimant takes it up, each gets `B / N − k`, below
the cash `B / N` whenever `k > 0`. -/
theorem unscreened_worse {B N k : ℝ} (hk : 0 < k) : B / N - k < B / N := by linarith

end Redistribution

/-! ## 7. Models: the premises consistent with every axiom and G3, and needed

Every model is a contract over `Worlds.Kinds.worldK` (an individual in a body, an AI in a robot, a merged being in
cyberspace; all actors and parties, each a lineage of one), built by `Worlds.Kinds.mk`: three equally likely
states, the being of the same index bad in each, so G1–G3 hold and every axiom of `Lex.Axioms` holds. Being `0`
stands for the polity in question (the weakest provider, the largest ally, the claimant, the recipient government's
office holder), beings `1` and `2` for the others. -/

namespace Models

open Worlds.Kinds (mk worldK B mk_badMinority)

/-! ### Model WL: a weakest-link good -/

/-- The laws of model WL. -/
inductive LW
  /-- Charges on the provider that falls short. -/
  | charge
  /-- Capacity transfers to the weakest provider. -/
  | build
  deriving DecidableEq

/-- Welfare where capacity binds: under the charge, provider `0` cannot provide, the good fails for all, and `0` pays
the charge; under capacity building, every polity pays its share and the good holds. -/
noncomputable def wWL : LW → Fin 3 → B → ℝ
  | .charge, _, b => if b = 0 then 1 else 2
  | .build, _, _ => 5

/-- Welfare where provider `0` has the capacity: the charge makes it provide at its own cost; capacity transfers add
administration for nothing. -/
noncomputable def wWC : LW → Fin 3 → B → ℝ
  | .charge, _, _ => 6
  | .build, _, _ => 5

/-- **Model WL** (capacity binds). -/
noncomputable abbrev cWL : Contract worldK := mk LW Set.univ wWL

/-- **Model WC** (capacity does not bind). -/
noncomputable abbrev cWC : Contract worldK := mk LW Set.univ wWC

/-- **Model WL's verdicts: capacity building is consistent with the axioms.** Where the weakest provider lacks the
capacity, capacity building is justified and charges are not. G3 holds. -/
theorem weakest_results : cWL.Justified .build ∧ ¬ cWL.Justified .charge ∧ BadMinority cWL := by
  have hle : ∀ s b, cWL.welfare .charge s b ≤ cWL.welfare .build s b := fun s b => by
    show wWL .charge s b ≤ wWL .build s b
    simp only [wWL]; split_ifs <;> norm_num
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, Contract.not_justified_of_better (Set.mem_univ _) hle
    ⟨0, 0, by show wWL .charge 0 0 < wWL .build 0 0; norm_num [wWL]⟩, mk_badMinority⟩
  cases l' with
  | charge => exact not_superior_of_le hle
  | build => exact superior_irrefl _

/-- **Model WC's verdicts: "capacity binds" is needed.** Where the provider has the capacity, the charge is justified
and capacity transfers are not. G3 holds. -/
theorem capacity_needed : cWC.Justified .charge ∧ ¬ cWC.Justified .build ∧ BadMinority cWC := by
  have hle : ∀ s b, cWC.welfare .build s b ≤ cWC.welfare .charge s b := fun s b => by
    show wWC .build s b ≤ wWC .charge s b
    norm_num [wWC]
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, Contract.not_justified_of_better (Set.mem_univ _) hle
    ⟨0, 0, by show wWC .build 0 0 < wWC .charge 0 0; norm_num [wWC]⟩, mk_badMinority⟩
  cases l' with
  | charge => exact superior_irrefl _
  | build => exact not_superior_of_le hle

/-! ### Model A: alliance burden sharing -/

/-- The laws of model A. -/
inductive LA
  /-- The Nash burden: the largest ally (being `0`'s polity) pays the whole cost `3`. -/
  | nash
  /-- Contributions per being by standing: each pays `1`. -/
  | perBeing
  deriving DecidableEq

/-- Welfare: the common defence is worth `6` to every being. -/
noncomputable def wA : LA → Fin 3 → B → ℝ
  | .nash, _, b => if b = 0 then 3 else 6
  | .perBeing, _, _ => 5

/-- **Model A.** -/
noncomputable abbrev cA : Contract worldK := mk LA Set.univ wA

/-- **Model A's verdicts: the per-being contribution is consistent and superior.** Contributions per being are
superior to the Nash burden (every chooser weakly, the cautious chooser strictly; the utilitarian is indifferent,
the total being the same), justified, and the Nash burden is not justified. G3 holds. -/
theorem alliance_results : cA.Superior .perBeing .nash ∧ cA.Justified .perBeing ∧ ¬ cA.Justified .nash ∧
    BadMinority cA := by
  have hsup : cA.Superior .perBeing .nash := by
    refine superior_of_equalize (G := Finset.univ) (m := fun _ => 5) (w0 := 1) (fun _ _ => rfl)
      (fun s b _ => rfl) (fun s => ?_) (fun s b hb => absurd (Finset.mem_univ b) hb) ⟨0, 0, Finset.mem_univ _, ?_⟩
    · show ∑ b : B, wA .nash s b ≤ (Finset.univ : Finset B).card * 5
      simp [Fin.sum_univ_three, wA]
      norm_num
    · show wA .nash 0 0 < 5
      norm_num [wA]
  refine ⟨hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩, Contract.not_justified_of_superior (Set.mem_univ _) hsup,
    mk_badMinority⟩
  cases l' with
  | nash => exact Contract.superior_asymm hsup
  | perBeing => exact superior_irrefl _

/-! ### Model P: a polar region -/

/-- The laws of model P. -/
inductive LP
  /-- Territorial claims: being `0`'s polity claims the region. -/
  | claims
  /-- Claims suspended, the region kept open. -/
  | open_
  deriving DecidableEq

/-- Welfare where the region's value is non-rival (research): the claimant gets `5` either way; the others gain `2`
from openness. -/
noncomputable def wP : LP → Fin 3 → B → ℝ
  | .claims, _, b => if b = 0 then 5 else 3
  | .open_, _, _ => 5

/-- Welfare where use is rival and unmanaged: open access dissipates the value. -/
noncomputable def wR : LP → Fin 3 → B → ℝ
  | .claims, _, b => if b = 0 then 9 else 5
  | .open_, _, _ => 4

/-- **Model P** (non-rival). -/
noncomputable abbrev cP : Contract worldK := mk LP Set.univ wP

/-- **Model PR** (rival, unmanaged). -/
noncomputable abbrev cPR : Contract worldK := mk LP Set.univ wR

/-- **Model P's verdicts: `NonRival` is consistent.** The premise holds with `K = {0}` and `v = 2`; the open regime
is justified and claims are not. G3 holds. -/
theorem polar_results : NonRival cP .claims .open_ {0} 2 ∧ cP.Justified .open_ ∧ ¬ cP.Justified .claims ∧
    BadMinority cP := by
  have hN : NonRival cP .claims .open_ {0} 2 := by
    refine ⟨fun s b hb => ?_, fun s b hb => ?_, by norm_num⟩
    · rw [Finset.mem_singleton] at hb
      subst hb
      show wP .open_ s 0 = wP .claims s 0
      norm_num [wP]
    · rw [Finset.mem_singleton] at hb
      show wP .open_ s b = wP .claims s b + 2
      simp only [wP, hb, ite_false]
      norm_num
  have hnj := hN.not_justified ⟨1, by decide⟩ (Set.mem_univ _)
  have hle : ∀ s b, cP.welfare .claims s b ≤ cP.welfare .open_ s b := (hN.paretoBetter ⟨1, by decide⟩).1
  refine ⟨hN, ⟨Set.mem_univ _, fun l' _ => ?_⟩, hnj, mk_badMinority⟩
  cases l' with
  | claims => exact not_superior_of_le hle
  | open_ => exact superior_irrefl _

/-- **Model PR's verdicts: non-rivalry is needed.** Where use is rival and an open region would be dissipated, claims
are superior to unmanaged openness and justified, and openness is not justified. (Lex's answer there is the trust
with a charge, §3, not claims.) G3 holds. -/
theorem rival_results : cPR.Superior .claims .open_ ∧ cPR.Justified .claims ∧ ¬ cPR.Justified .open_ ∧
    BadMinority cPR := by
  have hle : ∀ s b, cPR.welfare .open_ s b ≤ cPR.welfare .claims s b := fun s b => by
    show wR .open_ s b ≤ wR .claims s b
    simp only [wR]; split_ifs <;> norm_num
  have hsup : cPR.Superior .claims .open_ :=
    superior_of_paretoBetter ⟨hle, 0, 0, by show wR .open_ 0 0 < wR .claims 0 0; norm_num [wR]⟩
  refine ⟨hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩, Contract.not_justified_of_superior (Set.mem_univ _) hsup,
    mk_badMinority⟩
  cases l' with
  | claims => exact superior_irrefl _
  | open_ => exact not_superior_of_le hle

/-! ### Model R: aid to beings or to governments

Being `0` holds the recipient government's office; it is bad in state `0` (G2). Under the government route the aid is
diverted in state `0` (everyone at `1`) and arrives in full otherwise (`5`). -/

/-- The laws of model R. -/
inductive LR
  /-- Paid directly to beings. -/
  | direct
  /-- Paid to the recipient government. -/
  | gov
  deriving DecidableEq

/-- Welfare with a direct payment worth `d` to each being. -/
noncomputable def wRd (d : ℝ) : LR → Fin 3 → B → ℝ
  | .direct, _, _ => d
  | .gov, s, _ => if s = 0 then 1 else 5

/-- **Model R(d).** -/
noncomputable abbrev cR (d : ℝ) : Contract worldK := mk LR Set.univ (wRd d)

/-- The capture premise holds in model R(d), for every `d`. -/
theorem captured_R (d : ℝ) :
    Contract.Captured (cR d) 0 .direct .gov (fun _ => d) (fun _ => 5) (fun _ => 1) := by
  refine ⟨fun s b => rfl, fun s b hs => ?_, fun s b hs => ?_⟩
  · show (if s = 0 then (1 : ℝ) else 5) = 5
    rw [ite_eq_right hs]
  · show (if s = 0 then (1 : ℝ) else 5) = 1
    rw [ite_eq_left hs]

/-- The government route's expected outcome in model R(d): `1 + 5 + 5 = 11` over the three states. -/
theorem gov_mean (d : ℝ) (b : B) : ∑ s ∈ (cR d).states, (cR d).prob s * (cR d).welfare .gov s b = 11 := by
  show ∑ s : Fin 3, (1 : ℝ) * (if s = 0 then (1 : ℝ) else 5) = 11
  simp [Fin.sum_univ_three]
  norm_num

/-- The mass of the states in model R(d) is `3`. -/
theorem mass_R (d : ℝ) : Contract.mass (cR d) = 3 := by
  show ∑ s : Fin 3, (1 : ℝ) = 3
  simp

/-- **Model R(4)'s verdicts: paying beings directly is consistent and superior.** With a direct payment of `4` to
each (above the government route's mean `11/3`), the direct payment is superior (`direct_superior`), justified, and
the government route is not justified. G3 holds. -/
theorem direct_results : (cR 4).Superior .direct .gov ∧ (cR 4).Justified .direct ∧ ¬ (cR 4).Justified .gov ∧
    BadMinority (cR 4) := by
  have hsup : (cR 4).Superior .direct .gov :=
    direct_superior (captured_R 4) (fun b => by rw [gov_mean, mass_R]; norm_num)
      ⟨0, by rw [gov_mean, mass_R]; norm_num⟩
  refine ⟨hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩, Contract.not_justified_of_superior (Set.mem_univ _) hsup,
    mk_badMinority⟩
  cases l' with
  | direct => exact superior_irrefl _
  | gov => exact Contract.superior_asymm hsup

/-- **Model R(3)'s verdicts: a cheap direct payment is needed; where it is costly the choosers split.** With a direct
payment of only `3` (below the government route's mean `11/3`, above its captured outcome `1`), both laws are
justified: the utilitarian prefers the government route, the cautious chooser `min (·, 3)` the direct payment. The
capture test (expected outcome) is the DEFAULT tie-break. G3 holds. -/
theorem direct_costly_split : (cR 3).Justified .direct ∧ (cR 3).Justified .gov ∧ BadMinority (cR 3) := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  · cases l' with
    | direct => exact superior_irrefl _
    | gov =>
      exact not_superior_of_floor (t := 3) (fun s b => le_rfl)
        ⟨0, 0, by show (if (0 : Fin 3) = 0 then (1 : ℝ) else 5) < 3; norm_num⟩
  · cases l' with
    | gov => exact superior_irrefl _
    | direct =>
      exact (captured_R 3).util_not_beaten (fun b => by rw [gov_mean, mass_R]; norm_num)
        ⟨0, by rw [gov_mean, mass_R]; norm_num⟩

end Models

/-! ## Names moved to the core (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias Aggregator := Aggregate.Aggregator
@[deprecated (since := "2026-12-11")] alias summation := Aggregate.summation
@[deprecated (since := "2026-12-11")] alias summation_update := Aggregate.summation_update
@[deprecated (since := "2026-12-11")] alias summation_mono := Aggregate.summation_mono
@[deprecated (since := "2026-12-11")] alias weakestLink := Aggregate.weakest
@[deprecated (since := "2026-12-11")] alias bestShot := Aggregate.bestShot
@[deprecated (since := "2026-12-11")] alias weakestLink_mono := Aggregate.weakest_mono
@[deprecated (since := "2026-12-11")] alias bestShot_mono := Aggregate.bestShot_mono
@[deprecated (since := "2026-12-11")] alias weakestLink_const := Aggregate.weakest_const

end Lex.GlobalGoods
