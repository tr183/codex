/-
Lex.CounterMarket: counterexamples to the reach of some derived paragraphs of the chapter on market failures.

Every chooser means every increasing concave `φ` (`Chooser`). Each model is a contract over the three-being world of
`Worlds.Gen3` (`econS`: three equally likely states, one bad actor in each, so G3 holds), with welfare tables given
directly. In each, the premises the paragraph names hold, and the paragraph's verdict fails.

**1. A ban where the harm is not known when the charge is set (Article M4(2), M12(2)).** The theorem behind
"a ban is void where the charge is feasible" (`MarketFailures.ban_not_justified`) assumes the charging law gives the
efficient surplus in every state: the charge equals the marginal harm state by state. Where the charge is fixed before
the state is known, at the expected harm, it does better than the ban in two states and worse in the third. Then the
utilitarian prefers the charge, the cautious chooser the ban, and both laws are justified; TU holds, since neither law
gives the group a total at least the other's in every state (`ban_justified`).

**2. A charge at the marginal harm on a producer with market power (Article M12(1), (3)).** A monopolist with inverse
demand `10 - q`, no cost, harm `2` a unit. Under the charge `t` it sells `(10 - t) / 2` (`monopolist_best`). The charge
at the marginal harm (`t = 2`) gives the surplus `24`, no charge `55/2`, and a subsidy of `6` the efficient `32`
(`buchanan_surplus`). The law that charges nothing and moves `8` to the buyer by a lump-sum transfer is better for
both than the law that charges the marginal harm and rebates the revenue (`pigou_not_justified`): the charge "neither
lower nor higher" than the harm is rejected where market power is left uncorrected (Buchanan 1969).

**3. A separated measure with a negative net benefit is not rejected (Article M45(2)).** The measure takes `1` from a
being at `10` and gives `1/2` to a being at `0`: separated by the level `5`, net benefit `-1/2` in every state. The
utilitarian prefers the status quo, the cautious chooser `min (·, 1)` the measure; both are justified
(`separated_negative_both`). `CostBenefit.cba_iff_of_separated` says only that not every chooser prefers the
measure; it does not say the measure is rejected.

**4. Spreading a common shock through costly revenue (Article M55(2)).** In the recession state the exposed worker
loses `6`; spreading the loss over all beings through general revenue costs `3/2` in excess burden. The utilitarian
prefers that the insured bear the shock, the cautious chooser the spreading; both are justified
(`costly_spread_both`). `MarketFailures.equalize_superior` assumes the spreading keeps the mean.

**5. Complementary treatments (Article M96(1)).** Two treatments each cost `1` (threshold `1`); each alone does
nothing, together they give `10`. Neither passes the threshold on its own, so the package of (1) omits both; the
package with both is better for the patient and worse for no one (`threshold_package_not_justified`).
`Health.package_optimal` assumes benefits add up treatment by treatment.

**6. A price cap without transfers (Article M6).** The owner of the monopoly is the worse off: monopoly `2` for the
owner, `4` for the buyer; under the cap `0` and `7` (the total rises from `6` to `7`). Both are justified
(`cap_without_transfers`): the Status of Article M6 needs "given transfers".
-/
import Lex.CostBenefit
import Lex.Worlds

open Finset

namespace Lex.CounterMarket

open Contract
open Worlds.Gen3 (world B3 econS econS_value econS_badMinority)

/-- In a contract `econS` over `Bool` with both laws feasible, two choosers with opposite strict preferences make both
laws justified. -/
theorem both_of_split {w : Bool → Fin 3 → B3 → ℝ} {φ ψ : ℝ → ℝ} (hφ : Chooser φ) (hψ : Chooser ψ)
    (h1 : ∑ s : Fin 3, ∑ b : B3, φ (w true s b) < ∑ s : Fin 3, ∑ b : B3, φ (w false s b))
    (h2 : ∑ s : Fin 3, ∑ b : B3, ψ (w false s b) < ∑ s : Fin 3, ∑ b : B3, ψ (w true s b)) :
    (econS Bool Set.univ w).Justified false ∧ (econS Bool Set.univ w).Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt hφ (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      exact h1
  · cases l'
    · refine not_superior_of_lt hψ (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      exact h2
    · exact superior_irrefl _

/-- Welfare in an `econS` contract is the table. -/
theorem econS_welfare {L : Type} {F : Set L} {w : L → Fin 3 → B3 → ℝ} (l : L) (s : Fin 3) (b : B3) :
    (econS L F w).welfare l s b = w l s b := rfl

/-! ## 1. Ban against a charge fixed before the harm is known (Articles M4(2), M12(2)) -/

section Ban

/-- **The actor's best response to a charge** (clean). Private payoff `2 q - q²/2`; under the charge `t` per unit the
actor's best level is `2 - t`. -/
theorem actor_best (t q : ℝ) : 2 * q - q ^ 2 / 2 - t * q ≤ 2 * (2 - t) - (2 - t) ^ 2 / 2 - t * (2 - t) := by
  nlinarith [sq_nonneg (q - (2 - t))]

/-- **The charge at the expected harm** (clean). The harm per unit is `0` in states 0 and 1 and `3` in state 2 (where
the bad actor is being 2), so the expected harm is `1`. At the charge `1` the actor sets the level `1`, keeps
`2 - 1/2 - 1 = 1/2`, and the revenue `1` goes to the neighbour, who bears the harm: `1` in states 0 and 1, `1 - 3 = -2`
in state 2. Under the ban the level is `0` and everyone gets `0`. -/
theorem charge_entries :
    (2 * (1 : ℝ) - 1 ^ 2 / 2 - 1 * 1 = 1 / 2) ∧ ((1 : ℝ) * 1 - 0 * 1 = 1) ∧ ((1 : ℝ) * 1 - 3 * 1 = -2) ∧
      ((0 + 0 + 3) / 3 : ℝ) = 1 := by
  norm_num

/-- Welfare: law `false` is the ban (`0` for all); law `true` the fixed charge: the actor (0) gets `1/2`, the neighbour
(1) `1` in states 0 and 1 and `-2` in state 2, the official (2) `0`. -/
noncomputable def wBan (l : Bool) (s : Fin 3) (b : B3) : ℝ :=
  if l then (if b = 0 then 1 / 2 else if b = 1 then (if s = 2 then -2 else 1) else 0) else 0

/-- The contract: the ban and the fixed charge, both feasible. -/
noncomputable abbrev banC : Contract world := econS Bool Set.univ wBan

/-- **TU holds in the ban model**: neither law gives the three beings a total at least the other's in every state
(`3/2, 3/2, -3/2` against `0, 0, 0`), so the only comparisons TU must meet are of a law with itself. -/
theorem banC_TU : TU banC Finset.univ := by
  intro l _ l' _ hle
  cases l <;> cases l'
  · exact ⟨false, Set.mem_univ _, fun s b => by simp⟩
  · exfalso
    have h := hle 2
    simp only [Contract.total] at h
    norm_num [Fin.sum_univ_three, wBan] at h
  · exfalso
    have h := hle 0
    simp only [Contract.total] at h
    norm_num [Fin.sum_univ_three, wBan] at h
  · exact ⟨true, Set.mem_univ _, fun s b => by simp⟩

/-- The activity has value: under the charge the group's total is above the ban's in states 0 and 1. -/
theorem charge_has_value : total banC Finset.univ false 0 < total banC Finset.univ true 0 := by
  simp only [Contract.total]
  norm_num [Fin.sum_univ_three, wBan]

/-- **Articles M4(2), M12(2): the ban is justified though the charge is feasible.** The utilitarian strictly prefers
the charge (`3/2` against `0`), the cautious chooser `min (·, 0)` the ban (`-2` against `0`); TU holds and G3 holds. -/
theorem ban_justified :
    banC.Justified false ∧ banC.Justified true ∧ TU banC Finset.univ ∧ BadMinority banC := by
  obtain ⟨h1, h2⟩ := both_of_split (w := wBan) (chooser_min 0) chooser_id
    (by simp only [Fin.sum_univ_three, wBan]; norm_num [min_def])
    (by simp only [Fin.sum_univ_three, wBan, id]; norm_num [min_def])
  exact ⟨h1, h2, banC_TU, econS_badMinority⟩

end Ban

/-! ## 2. The charge at the marginal harm on an uncorrected monopolist (Article M12(1), (3)) -/

section Buchanan

/-- **The monopolist's best response to a charge** (clean). Inverse demand `10 - q`, no cost, charge `t` per unit: the
profit `(10 - q - t) q` is largest at `q = (10 - t)/2`. -/
theorem monopolist_best (t q : ℝ) : (10 - q - t) * q ≤ (10 - (10 - t) / 2 - t) * ((10 - t) / 2) := by
  nlinarith [sq_nonneg (q - (10 - t) / 2)]

/-- The surplus at output `q`: the buyers' value `10 q - q²/2` less the harm `2 q` (no cost). -/
noncomputable def surplusB (q : ℝ) : ℝ := 10 * q - q ^ 2 / 2 - 2 * q

/-- **Buchanan (1969)** (clean). The charge at the marginal harm (`t = 2`, output `4`) gives `24`; no charge (output
`5`) gives `55/2`; the efficient output `8` (a subsidy of `6`) gives `32`, the most of any output. -/
theorem buchanan_surplus :
    surplusB ((10 - 2) / 2) = 24 ∧ surplusB ((10 - 0) / 2) = 55 / 2 ∧ surplusB ((10 - (-6)) / 2) = 32 ∧
      ∀ q, surplusB q ≤ 32 := by
  refine ⟨by norm_num [surplusB], by norm_num [surplusB], by norm_num [surplusB], fun q => ?_⟩
  unfold surplusB
  nlinarith [sq_nonneg (q - 8)]

/-- The entries (clean). Charge `2`: price `6`, profit `(6 - 2)·4 = 16`; the buyer's surplus `4²/2 = 8`, less the harm
`8`, plus the rebated revenue `8`: `8`. No charge: price `5`, profit `25`; the buyer `5²/2 - 10 = 5/2`; with a
lump-sum transfer of `8` from the owner to the buyer, `17` and `21/2`. -/
theorem buchanan_entries :
    ((10 - 4 - 2) * 4 : ℝ) = 16 ∧ ((4 : ℝ) ^ 2 / 2 - 2 * 4 + 2 * 4) = 8 ∧ ((10 - 5 - 0) * 5 - 8 : ℝ) = 17 ∧
      ((5 : ℝ) ^ 2 / 2 - 2 * 5 + 8) = 21 / 2 := by
  norm_num

/-- Welfare: law `false` charges the marginal harm and rebates the revenue to the buyer: owner (0) `16`, buyer and
neighbour (1) `8`; law `true` charges nothing and moves `8` from the owner to the buyer: `17`, `21/2`. -/
noncomputable def wBuch (l : Bool) (_ : Fin 3) (b : B3) : ℝ :=
  if l then ![17, 21 / 2, 0] b else ![16, 8, 0] b

/-- **Article M12(1), (3): the charge at the marginal harm is rejected where market power is left uncorrected.** The
law with no charge and a lump-sum transfer is better for the owner and the buyer in every state and worse for no
one, so the law that charges exactly the marginal harm is not justified (every chooser); G3 holds. -/
theorem pigou_not_justified :
    ¬ (econS Bool Set.univ wBuch).Justified false ∧ BadMinority (econS Bool Set.univ wBuch) := by
  refine ⟨not_justified_of_better (l' := true) (Set.mem_univ _) (fun s b => ?_) ⟨0, 0, ?_⟩, econS_badMinority⟩
  · rw [econS_welfare, econS_welfare]
    fin_cases b <;> norm_num [wBuch]
  · rw [econS_welfare, econS_welfare]
    norm_num [wBuch]

end Buchanan

/-! ## 3. A separated measure with a negative net benefit (Article M45(2)) -/

section Separated

/-- Welfare: the status quo (`false`) gives `0, 10, 5`; the measure (`true`) `1/2, 9, 5` in every state. -/
noncomputable def wSep (l : Bool) (_ : Fin 3) (b : B3) : ℝ :=
  if l then ![1 / 2, 9, 5] b else ![0, 10, 5] b

/-- The move from the status quo to the measure separates every being by the level `5`. -/
theorem sep_separated (b : B3) : Courts.Separated (econS Bool Set.univ wSep) 5 false true b := by
  unfold Courts.Separated
  simp only
  fin_cases b
  · exact Or.inr (Or.inl fun s => by norm_num [wSep])
  · exact Or.inr (Or.inr (Or.inl fun s => by norm_num [wSep]))
  · exact Or.inl fun s => by norm_num [wSep]

/-- **Article M45(2): a separated measure with a negative net benefit (`-1/2`) is not rejected.** The utilitarian
prefers the status quo, the cautious chooser `min (·, 1)` the measure (`5/2` against `2` a state); both laws are
justified; G3 holds. -/
theorem separated_negative_both :
    (∀ b, Courts.Separated (econS Bool Set.univ wSep) 5 false true b) ∧
      (∑ b : B3, wSep true 0 b < ∑ b : B3, wSep false 0 b) ∧
      (econS Bool Set.univ wSep).Justified false ∧ (econS Bool Set.univ wSep).Justified true ∧
      BadMinority (econS Bool Set.univ wSep) := by
  obtain ⟨h1, h2⟩ := both_of_split (w := wSep) chooser_id (chooser_min 1)
    (by simp only [Fin.sum_univ_three, wSep, id]; norm_num [min_def])
    (by simp only [Fin.sum_univ_three, wSep]; norm_num [min_def])
  exact ⟨sep_separated, by simp only [Fin.sum_univ_three, wSep]; norm_num, h1, h2, econS_badMinority⟩

end Separated

/-! ## 4. Spreading a common shock through costly revenue (Article M55(2)) -/

section Spread

/-- Welfare: in state 0 (the recession) the exposed worker (0) loses `6`. Law `false`, the insured bear it: `-3, 3, 3`
in state 0, `3, 3, 3` elsewhere. Law `true`, spread through general revenue with an excess burden `3/2`: `1/2` each in
state 0 (the total `3/2` against `3`), `3, 3, 3` elsewhere. -/
noncomputable def wSpread (l : Bool) (s : Fin 3) (b : B3) : ℝ :=
  if s = 0 then (if l then 1 / 2 else ![-3, 3, 3] b) else 3

/-- **Article M55(2): with costly revenue the choosers split on spreading.** The utilitarian prefers that the
insured bear the shock, the cautious chooser `min (·, 0)` the spreading; both are justified; G3 holds. -/
theorem costly_spread_both :
    (econS Bool Set.univ wSpread).Justified false ∧ (econS Bool Set.univ wSpread).Justified true ∧
      BadMinority (econS Bool Set.univ wSpread) := by
  obtain ⟨h1, h2⟩ := both_of_split (w := wSpread) chooser_id (chooser_min 0)
    (by simp only [Fin.sum_univ_three, wSpread, id]; norm_num [min_def])
    (by simp only [Fin.sum_univ_three, wSpread]; norm_num [min_def])
  exact ⟨h1, h2, econS_badMinority⟩

end Spread

/-! ## 5. Complementary treatments (Article M96(1)) -/

section Package

/-- **Complements** (clean). Each treatment costs `1` at the threshold `1` and alone gives nothing, so neither passes
the test on its own; together they give `10`, a net `8`. -/
theorem complements : (0 : ℝ) - 1 * 1 < 0 ∧ (0 < (10 : ℝ) - 1 * (1 + 1)) := by norm_num

/-- **Substitutes** (clean). Each treatment alone gives `10` at cost `1` and passes; together they give `10`, so
covering both nets `8`, one alone `9`. -/
theorem substitutes : 0 ≤ (10 : ℝ) - 1 * 1 ∧ (10 : ℝ) - 1 * (1 + 1) < 10 - 1 * 1 := by norm_num

/-- Welfare: the patient (0) gets the package's net benefit; law `false` the threshold package (neither treatment:
`0`), law `true` both (`8`). -/
noncomputable def wPack (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l ∧ b = 0 then 8 else 0

/-- **Article M96(1): the threshold package is rejected where treatments complement each other** (every chooser);
G3 holds. -/
theorem threshold_package_not_justified :
    ¬ (econS Bool Set.univ wPack).Justified false ∧ BadMinority (econS Bool Set.univ wPack) := by
  refine ⟨not_justified_of_better (l' := true) (Set.mem_univ _) (fun s b => ?_) ⟨0, 0, ?_⟩, econS_badMinority⟩
  · rw [econS_welfare, econS_welfare]
    fin_cases b <;> norm_num [wPack]
  · rw [econS_welfare, econS_welfare]
    norm_num [wPack]

end Package

/-! ## 6. A price cap without transfers (Article M6) -/

section Cap

/-- Welfare: the owner (0) is the worse off. Monopoly (`false`): owner `2`, buyer (1) `4`; cap (`true`): `0`, `7`. -/
noncomputable def wCap (l : Bool) (_ : Fin 3) (b : B3) : ℝ :=
  if l then ![0, 7, 0] b else ![2, 4, 0] b

/-- **Article M6 needs transfers.** The cap raises the total (`7` against `6`); the utilitarian prefers it, the
cautious chooser `min (·, 1)` the monopoly; both are justified; G3 holds. -/
theorem cap_without_transfers :
    (∑ b : B3, wCap false 0 b < ∑ b : B3, wCap true 0 b) ∧
      (econS Bool Set.univ wCap).Justified false ∧ (econS Bool Set.univ wCap).Justified true ∧
      BadMinority (econS Bool Set.univ wCap) := by
  obtain ⟨h1, h2⟩ := both_of_split (w := wCap) (chooser_min 1) chooser_id
    (by simp only [Fin.sum_univ_three, wCap]; norm_num [min_def])
    (by simp only [Fin.sum_univ_three, wCap, id]; norm_num [min_def])
  exact ⟨by simp only [Fin.sum_univ_three, wCap]; norm_num, h1, h2, econS_badMinority⟩

end Cap

end Lex.CounterMarket
