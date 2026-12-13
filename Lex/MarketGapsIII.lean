/-
Lex.MarketGapsIII: platforms, utilities and state aid, open items of the chapter on market failures. Imports only
verified modules and `Lex.MarketGapsII`.

Every chooser means every increasing concave `φ` (`Chooser`); a result for fewer says so. "Given transfers" means the
core's premise `Contract.Transfers` for the group concerned.

**1. Self-preferencing by a gatekeeper (Article M79(1)(b)).** A platform that also sells on its own platform ranks
its own offer first whenever its margin on it exceeds its commission on a rival's (`selfpref_incentive`), however
much better the rival's offer is. Prices and the commission are transfers among the platform, the rival and the
buyer: the market's surplus is the value of the offer bought less its cost (`selfpref_surplus`, `neutral_surplus`).
So where the rival's offer is the more efficient by more than the cost of a conduct rule (ranking by the criterion the
platform applies to rivals), the law that leaves self-preferencing free is not justified (`selfpref_not_justified`,
every chooser, given transfers, through `MarketFailures.rule_required`). The model `Models.selfpref_results` meets
the hypotheses: the free law is rejected with any transfers, the conduct rule with equal shares is justified
(`MarketGapsII.justified_of_equal_split`), G3 holds.

**2. Incentive regulation: a cap's reset and the regulator's capture (Article M107).** If the regulator may reset the
cap early, taking the saving, with chance `ρ`, the producer invests `k` to save `Δ` a period over a period `T` keeping
the share `σ` exactly when `k ≤ (1 - ρ) σ Δ T` (`invests_with_reset_iff`): discretion over the reset holds up
investment that a committed period would bring forth (`holdup`). Given transfers, a discretionary reset is not
justified where it forgoes an investment whose saving exceeds its cost (`discretion_not_justified`). Capture of the
utility regulator is an instance of the core's regulation premise (`capture_regulation`), with the expected gain
`(P - P_captured) · DWL - c P` (`capture_gain`): Articles M2 and M3 apply to it as to every regulator.

**3. State aid where polities value a producer differently (Article M81).** Two polities bid for a producer whose
profit is `π₁`, `π₂` at their sites and whose presence brings their residents `B₁`, `B₂`; each unit of aid costs `1 + λ`.
The race places the producer where `π + B / (1 + λ)` is larger, the efficient site maximizes `π + B`; they differ
exactly when the difference of profits lies strictly between the two scaled differences of benefits
(`race_misplaces_iff`), which needs costly funds (`race_efficient_of_lumpSum`). Aid set by a level reaching both
polities, within each polity's Pigou cap (`B`) and no more than places the producer, does at least as well as the
race, strictly where funds are costly and the losing polity values the producer (`coordinated_ge_race`). Aid paid at
the full Pigou charge does not: with costly funds it can lose to the race (`full_pigou_can_lose`).
-/
import Lex.MarketGapsII
import Lex.Utilities

open Finset Filter

namespace Lex.MarketGapsIII

open Contract

variable {W : World} {C : Contract W}

/-! ## 1. Self-preferencing by a gatekeeper (Article M79(1)(b)) -/

section SelfPref

/-- **The gatekeeper's incentive.** Ranking its own offer first earns the platform its margin `p₀ - k₀`; ranking the
rival's first earns it the commission `f p₁`. It self-preferences exactly when the margin exceeds the commission,
whatever the offers are worth to the buyer. -/
theorem selfpref_incentive (p₀ k₀ f p₁ : ℝ) : f * p₁ < p₀ - k₀ ↔ 0 < (p₀ - k₀) - f * p₁ := sub_pos.symm

/-- **The surplus under self-preferencing.** The platform's margin plus the buyer's surplus on its own offer is the
offer's value less its cost: the price is a transfer. -/
theorem selfpref_surplus (v₀ k₀ p₀ : ℝ) : (p₀ - k₀) + (v₀ - p₀) = v₀ - k₀ := by ring

/-- **The surplus under neutral ranking.** The platform's commission less the cost `e` of the conduct rule, the
rival's revenue net of the commission and its cost, and the buyer's surplus on the rival's offer add up to the
offer's value less its cost, less `e`. -/
theorem neutral_surplus (v₁ k₁ p₁ f e : ℝ) : (f * p₁ - e) + ((1 - f) * p₁ - k₁) + (v₁ - p₁) = (v₁ - k₁) - e := by ring

/-- **M79(1)(b): self-preferencing is ruled out (every chooser, given transfers).** In a market (the beings of `G`:
the platform's owners, the rival seller, the buyers) where the law `lFree` lets the gatekeeper rank its own offer
(value `v₀`, cost `k₀`) first and the conduct rule `lRule` makes it rank by the criterion it applies to rivals, so that
the rival's offer (value `v₁`, cost `k₁`) is bought at the rule's cost `e`: if the rival's offer is the more efficient
by more than `e`, the free law is not justified. -/
theorem selfpref_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lFree lRule : C.Law}
    {v₀ k₀ v₁ k₁ e : ℝ} (hT : Contract.Transfers C G) (hR : lRule ∈ C.feasible)
    (hF : Contract.Surplus C G k0 lFree (v₀ - k₀)) (hRu : Contract.Surplus C G k0 lRule ((v₁ - k₁) - e))
    (hout : ∀ s b, b ∉ G → C.welfare lFree s b ≤ C.welfare lRule s b) (he : e < (v₁ - k₁) - (v₀ - k₀)) :
    ¬ C.Justified lFree :=
  MarketFailures.rule_required (x := v₁ - k₁) (D := (v₁ - k₁) - (v₀ - k₀)) hT hR
    (by simpa using hF) hRu hout he

end SelfPref

/-! ## 2. Incentive regulation: a cap's reset and the regulator's capture (Article M107) -/

section Reset

/-- **Investment under a reset the regulator may bring forward (hold-up).** If with chance `ρ` the regulator resets
the cap at once after the investment, taking the saving, and otherwise keeps the period `T`, the producer that keeps
the share `σ` of the saving `Δ` a period invests `k` exactly when `k ≤ (1 - ρ) σ Δ T` (`Utilities.Invests` with the
expected share). -/
theorem invests_with_reset_iff {ρ σ Δ T k : ℝ} : Utilities.Invests ((1 - ρ) * σ) Δ T k ↔ k ≤ (1 - ρ) * σ * Δ * T :=
  Iff.rfl

/-- **Discretion over the reset holds up investment.** Where the investment pays under a committed period
(`k ≤ σ Δ T`) but not once the regulator may take the saving early (`(1 - ρ) σ Δ T < k`), the committed period brings
it forth and discretion does not. With `ρ > 0`, `σ Δ T > 0`, such costs `k` exist. -/
theorem holdup {ρ σ Δ T k : ℝ} (hc : k ≤ σ * Δ * T) (hd : (1 - ρ) * σ * Δ * T < k) :
    Utilities.Invests σ Δ T k ∧ ¬ Utilities.Invests ((1 - ρ) * σ) Δ T k :=
  ⟨hc, not_le.2 hd⟩

theorem holdup_exists {ρ σ Δ T : ℝ} (hρ : 0 < ρ) (hpos : 0 < σ * Δ * T) :
    ∃ k, Utilities.Invests σ Δ T k ∧ ¬ Utilities.Invests ((1 - ρ) * σ) Δ T k :=
  ⟨σ * Δ * T, le_rfl, not_le.2 (by nlinarith)⟩

/-- **M107: a discretionary reset is not justified where it forgoes a worthwhile investment (every chooser, given
transfers).** Under the committed period (`lCommit`) the producer invests and the market's beings get the surplus
`x + Δ H - k` (the saving over the horizon `H` less the cost); under discretion (`lDisc`) it does not invest and they
get `x`. If the saving exceeds the cost, the discretionary law is not justified. -/
theorem discretion_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lDisc lCommit : C.Law}
    {x Δ H k : ℝ} (hT : Contract.Transfers C G) (hC : lCommit ∈ C.feasible)
    (hD : Contract.Surplus C G k0 lDisc x) (hCs : Contract.Surplus C G k0 lCommit (x + Δ * H - k))
    (hout : ∀ s b, b ∉ G → C.welfare lDisc s b ≤ C.welfare lCommit s b) (hk : k < Δ * H) :
    ¬ C.Justified lDisc :=
  Contract.Transfers.not_justified_of_surplus hT hC hD hCs hout (by linarith)

open Classical in
/-- **Capture of the utility regulator is an instance of the regulation premise.** Unregulated, each user of `G`
bears the monopoly's deadweight loss `DWL` on top of its base; regulated, it bears the regulator's cost `c` and, in
the states in which the regulator is captured, the deadweight loss as well (a captured regulator sets the monopoly's
cap). Then `Contract.Regulation` holds with `m = -DWL` and `y s = -c - [captured] DWL`, so Articles M2 and M3 apply
(`RegulationMenu.Regulation.incomparable`, `CoreInstances.Regulation.weighedFreedomStrict`). -/
theorem capture_regulation {G : Finset W.Being} {lMono lReg : C.Law} {base : W.Being → ℝ} {DWL c : ℝ}
    {captured : C.State → Prop}
    (hM : ∀ s b, b ∈ G → C.welfare lMono s b = base b - DWL)
    (hR : ∀ s b, b ∈ G → C.welfare lReg s b = base b - c - if captured s then DWL else 0)
    (hout : ∀ s b, b ∉ G → C.welfare lReg s b = C.welfare lMono s b) :
    Contract.Regulation C G lMono lReg base (-DWL) (fun s => -c - if captured s then DWL else 0) where
  market s b hb := by rw [hM s b hb]; ring
  regulated s b hb := by rw [hR s b hb]; ring
  outside := hout

open Classical in
/-- **The capture test for the utility regulator.** Its expected gain per user over the unregulated monopoly is
`(P - P_captured) · DWL - c P`, with `P` the states' weight: it wins in expectation exactly when its cost is below the
deadweight loss it removes times the chance that it is not captured. -/
theorem capture_gain {DWL c : ℝ} {captured : C.State → Prop} :
    ∑ s ∈ C.states, C.prob s * (-c - if captured s then DWL else 0) - (∑ s ∈ C.states, C.prob s) * (-DWL) =
      (mass C - ∑ s ∈ C.states with captured s, C.prob s) * DWL - c * mass C := by
  have h := sum_ite_prop (C := C) captured DWL 0
  have e : ∑ s ∈ C.states, C.prob s * (-c - if captured s then DWL else 0) =
      -(c * mass C) - ∑ s ∈ C.states, C.prob s * (if captured s then DWL else 0) := by
    rw [mass, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e, h, ← mass]
  ring

end Reset

/-! ## 3. State aid where polities value a producer differently (Article M81) -/

section Aid

variable {π₁ π₂ B₁ B₂ lam : ℝ}

/-- **Where the race misplaces the producer.** Site 1 is efficient (`π₁ + B₁ > π₂ + B₂`) and the race, in which each
polity bids up to its residents' benefit over the cost `1 + λ` of a unit of aid, places the producer at site 2
(`π₂ + B₂ / (1 + λ) > π₁ + B₁ / (1 + λ)`) exactly when the profit difference `π₂ - π₁` lies strictly between
`(B₁ - B₂) / (1 + λ)` and `B₁ - B₂`. -/
theorem race_misplaces_iff (hlam : 0 ≤ lam) :
    (π₂ + B₂ < π₁ + B₁ ∧ π₁ + B₁ / (1 + lam) < π₂ + B₂ / (1 + lam)) ↔
      ((B₁ - B₂) / (1 + lam) < π₂ - π₁ ∧ π₂ - π₁ < B₁ - B₂) := by
  have h1 : (0 : ℝ) < 1 + lam := by linarith
  have e : B₁ / (1 + lam) - B₂ / (1 + lam) = (B₁ - B₂) / (1 + lam) := by ring
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h, h'⟩
    exact ⟨by linarith, by linarith⟩

/-- **With costless funds the race does not misplace the producer.** At `λ = 0` the race places the producer where
`π + B` is larger: the efficient site. Its harm is then the transfer to the producer's owners alone
(`Antitrust.race_pure_transfer`). -/
theorem race_efficient_of_lumpSum (h : π₂ + B₂ / (1 + 0) < π₁ + B₁ / (1 + 0)) : π₂ + B₂ < π₁ + B₁ := by
  simpa using h

/-- **The case occurs.** Profits `0` and `4`, benefits `10` and `5`, `λ = 1`: site 1 is efficient (`10 > 9`), the race
places the producer at site 2 (`6.5 > 5`). -/
theorem race_misplaces_example :
    (4 : ℝ) + 5 < 0 + 10 ∧ (0 : ℝ) + 10 / (1 + 1) < 4 + 5 / (1 + 1) := by norm_num

/-- **Aid set at the level reaching both polities, within each polity's Pigou cap, does at least as well as the
race.** Let the race place the producer at the site `r` (`π_l + B_l / (1 + λ) ≤ π_r + B_r / (1 + λ)`, `B ≥ 0`): the
host pays `σ_r = max 0 (π_l + B_l / (1 + λ) - π_r)`, which wastes `λ σ_r`. Aid of `σ_c = max 0 (π_l - π_r)` at
the same site is within the host's Pigou cap (`σ_c ≤ B_r`), places the producer there (`π_l ≤ π_r + σ_c`) and wastes
no more; it wastes strictly less where funds are costly (`λ > 0`), the losing polity values the producer (`B_l > 0`)
and the race's aid is positive. -/
theorem coordinated_ge_race {πr πl Br Bl : ℝ} (hlam : 0 ≤ lam) (hBr : 0 ≤ Br) (hBl : 0 ≤ Bl)
    (hr : πl + Bl / (1 + lam) ≤ πr + Br / (1 + lam)) :
    max 0 (πl - πr) ≤ Br ∧ πl ≤ πr + max 0 (πl - πr) ∧
      πr + Br - lam * max 0 (πl + Bl / (1 + lam) - πr) ≤ πr + Br - lam * max 0 (πl - πr) ∧
      (0 < lam → 0 < Bl → 0 < πl + Bl / (1 + lam) - πr →
        πr + Br - lam * max 0 (πl + Bl / (1 + lam) - πr) < πr + Br - lam * max 0 (πl - πr)) := by
  have h1 : (0 : ℝ) < 1 + lam := by linarith
  have hBl' : 0 ≤ Bl / (1 + lam) := div_nonneg hBl h1.le
  have hBr' : Br / (1 + lam) ≤ Br := div_le_self hBr (by linarith)
  have hmono : max 0 (πl - πr) ≤ max 0 (πl + Bl / (1 + lam) - πr) := max_le_max le_rfl (by linarith)
  refine ⟨max_le hBr (by linarith), by linarith [le_max_right 0 (πl - πr)], ?_, fun hl hB hpos => ?_⟩
  · nlinarith
  · have hBl'' : 0 < Bl / (1 + lam) := div_pos hB h1
    have hlt : max 0 (πl - πr) < max 0 (πl + Bl / (1 + lam) - πr) := by
      rw [max_eq_right hpos.le]
      exact max_lt hpos (by linarith)
    nlinarith

/-- **Aid at the full Pigou charge can lose to the race.** With profits `0` and `4`, benefits `10` and `5`, `λ = 1`:
the race places the producer at site 2 with aid `1` (total `4 + 5 - 1 = 8`); coordinated aid paid at each polity's
full Pigou charge places it at site 1 with aid `10` (total `0 + 10 - 10 = 0`). The cap of Article M81(1) is a ceiling,
not an amount to be paid. -/
theorem full_pigou_can_lose :
    (4 : ℝ) + max 0 ((0 : ℝ) + 10 / (1 + 1) - 4) = 0 + 10 / (1 + 1) + 0 ∧
      (0 : ℝ) + 10 - 1 * 10 < 4 + 5 - 1 * max 0 ((0 : ℝ) + 10 / (1 + 1) - 4) := by
  norm_num

end Aid

/-! ## Models -/

namespace Models

open Classical
open Worlds.Kinds (worldK mkF mkF_badMinority Tr mkT mkT_transfers)

/-- Welfare in the platform model (person `0` the platform's owner, `1` the rival seller, `2` the buyer). Under
self-preferencing (`true`) the buyer takes the platform's own offer (value `5`, cost `2`, price `4`): owner `2`, rival
`0`, buyer `1` (surplus `3`). Under the conduct rule (`false`) it takes the rival's (value `8`, cost `2`, price `4`,
commission `1/4`), the rule costing the platform `1/2`: owner `1/2`, rival `1`, buyer `4` (surplus `11/2`). The
platform self-preferences: its margin `2` exceeds the commission `1`. -/
noncomputable def wP : Bool → Fin 3 → Fin 3 → ℝ
  | true, _, b => if b = 0 then 2 else if b = 1 then 0 else 1
  | false, _, b => if b = 0 then 1 / 2 else if b = 1 then 1 else 4

/-- **The platform model**: laws are a base law with balanced transfers (`Worlds.Kinds.mkT`). -/
noncomputable abbrev cP : Contract worldK := mkT Bool Set.univ wP

instance : Nonempty cP.State := ⟨(0 : Fin 3)⟩

theorem cP_surplus (l : Bool) (τ : Tr) (hτ : ∀ s, ∑ b, τ s b = 0) :
    Contract.Surplus cP univ (fun _ => 0) (l, τ) (if l then 5 - 2 else (8 - 2) - 1 / 2) := by
  intro s
  show ∑ b ∈ univ, (wP l s b + τ s b) = 0 + _
  rw [Finset.sum_add_distrib, hτ s]
  cases l <;> norm_num [wP, Fin.sum_univ_three]

/-- The conduct rule with equal shares (`11/6` each). -/
noncomputable def eqP : Tr := fun s b => 11 / 6 - wP false s b

/-- **M79(1)(b), the model.** The transfers premise holds; the platform self-preferences (margin `2` above
commission `1`); the law leaving self-preferencing free is not justified with any balanced transfers; the conduct
rule with equal shares is justified; G3 holds. -/
theorem selfpref_results :
    Contract.Transfers cP univ ∧ (1 / 4 : ℝ) * 4 < 4 - 2 ∧
      (∀ τ : Tr, (∀ s, ∑ b, τ s b = 0) → ¬ cP.Justified (true, τ)) ∧ cP.Justified (false, eqP) ∧
      BadMinority cP := by
  have hR : ((false, (0 : Tr)) : cP.Law) ∈ cP.feasible := ⟨Set.mem_univ _, fun s => by simp⟩
  refine ⟨mkT_transfers, by norm_num, fun τ hτ => ?_, ?_, mkF_badMinority⟩
  · exact selfpref_not_justified mkT_transfers hR (by simpa using cP_surplus true τ hτ)
      (by simpa using cP_surplus false 0 (fun s => by simp)) (fun s b hb => absurd (mem_univ b) hb)
      (by norm_num)
  · refine MarketGapsII.justified_of_equal_split (G := univ) (m := fun _ => 11 / 6) (w0 := 1)
      ⟨Set.mem_univ _, fun s => ?_⟩ (fun _ _ => rfl) (fun s b _ => ?_) ?_
      (fun _ _ _ b hb => absurd (mem_univ b) hb)
    · show ∑ b, (11 / 6 - wP false s b) = 0
      norm_num [wP, Fin.sum_univ_three]
    · show wP false s b + (11 / 6 - wP false s b) = 11 / 6
      ring
    · rintro ⟨l, τ⟩ ⟨-, hτ⟩ s
      show ∑ b ∈ univ, (wP l s b + τ s b) ≤ ((univ : Finset (Fin 3)).card : ℝ) * (11 / 6)
      rw [Finset.sum_add_distrib, hτ s]
      cases l <;> norm_num [wP, Fin.sum_univ_three]

end Models

end Lex.MarketGapsIII
