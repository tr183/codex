/-
Lex.CourtsGaps: results for paragraphs of the chapter on courts (Chapter 2) that the earlier modules left without a
theorem. Each section names the article it supports.

1. Measures on uncertain evidence (K2(2), K25, K38(1)): the measure threshold of Lex.DueProcess, the detention
   threshold of Lex.CriminalProcedure and the interim-relief threshold of Lex.Remedies are one form, `D / (D + H)`,
   for every chooser; the measure threshold falls with the harm averted.
2. Overruling in the contract (K22(2)): a court model whose reform takes each future case's rate from `π` to `1 − π`
   (a reform whose wrong decisions are exactly the right ones of the old law), in which
   `Adjudication.overrule_superior` applies.
3. Incapacitation below the abuse bound (K44(3)(b), Const. Art. 32): below `h / (h + A)` announced criteria are never
   superior to designation; under G3 with abuse at most the honest gain, never.
4. Collateral review by another level against a neighbour's court of the same level (K86): exact comparison.
5. Offers of settlement with cost consequences (a limit of the courts chapter's derivations): an offer rule whose sanction goes to the court widens the
   settlement range for every pair of beliefs; paid to the offeror it narrows it under optimism; the exact condition.
6. Review of arbitral awards on the merits (K66): review lowers the rate exactly when it catches more than it spoils.
7. Peremptory challenges (K9, K12): challenges without cause lower the rate exactly when the hidden bias they remove
   exceeds the error their strategic use adds.
8. Publication of each judge's vote (K21): lowers the rate exactly when the added detection of bad votes exceeds the
   added capture by pressure.
9. Choice of fact-finder by the accused (K12): the exact condition under which the accused's choice lowers the
   expected cost of wrong decisions.

Every contract theorem is for every increasing concave chooser (weakly; the utilitarian strictly), through
`Courts.Reform`. The rates are premises (empirical); what is derived is the form and the exact condition.
-/
import Lex.Adjudication
import Lex.CriminalProcedure
import Lex.Remedies
import Lex.StandardsBurdens
import Lex.FederalCourts
import Lex.Litigation

open Finset

namespace Lex.CourtsGaps

/-! ## 1. Measures on uncertain evidence: one threshold `D / (D + H)` -/

section Measures

/-- **The value of applying a measure** on a posterior chance `π` that it is needed. Applied where needed, it averts
the harm `V` but costs the (guilty, or dangerous) target `AG`; applied where not needed, it costs the (innocent)
target `AI`. Each term is already weighted by the chooser's valuation and the beings' chances. -/
def measureGain (π V AG AI : ℝ) : ℝ := π * (V - AG) - (1 - π) * AI

/-- **The general measure is the detention form** (`CriminalProcedure.detainGain`) with `H = V − AG`, `D = AI`. -/
theorem measureGain_eq_detainGain (π V AG AI : ℝ) :
    measureGain π V AG AI = CriminalProcedure.detainGain π (V - AG) AI := by
  unfold measureGain CriminalProcedure.detainGain
  ring

/-- **The threshold of every measure is `D / (D + H)`** (Courts K2(1)): a measure pays exactly where the chance
that it is needed exceeds `D / (D + H)`, with `D = AI` its cost where unneeded and `H = V − AG` the harm it averts
net of its cost to a target that needed it. -/
theorem measureGain_pos_iff {π V AG AI : ℝ} (h : 0 < AI + (V - AG)) :
    0 < measureGain π V AG AI ↔ AI / (AI + (V - AG)) < π := by
  rw [measureGain_eq_detainGain]
  exact CriminalProcedure.detain_iff h

/-- **Detention is a measure whose cost the guilty does not bear** (Courts K38(1)): with credit for time served the
detention of an accused later convicted costs it nothing (`AG = 0`), so Lex.CriminalProcedure's `detainGain π H D` is
the measure's gain with `V = H`, `AI = D`. -/
theorem detainGain_eq_measureGain (π H D : ℝ) :
    CriminalProcedure.detainGain π H D = measureGain π H 0 D := by
  rw [measureGain_eq_detainGain, sub_zero]

/-- **Interim relief is a measure** (Courts K68(1), Lex.Remedies): denying relief instead of granting it costs
`errDeny − errGrant = measureGain p Hp 0 Hd`, so the error-cost threshold `Hd / (Hp + Hd)` is `D / (D + H)` with
`D = Hd`, `H = Hp`. -/
theorem interim_eq_measureGain (p Hp Hd : ℝ) :
    Remedies.errDeny p Hp - Remedies.errGrant p Hd = measureGain p Hp 0 Hd := by
  unfold Remedies.errDeny Remedies.errGrant measureGain
  ring

/-- **The measure threshold of Lex.DueProcess is `D / (D + H)`, for every chooser** (Courts K25, K2(2)). For the
chooser `φ`, with `D` the chance-weighted loss of value of an innocent target (`χA (φ wA − φ (wA − c))`) and `H` the
chance-weighted loss of value the measure spares the victim (`χV (φ wV − φ (wV − h))`) less the loss it imposes on a
guilty target (`D` again: the measure costs a guilty target as much as an innocent one), `DueProcess.measureThr` is
`D / (D + H)`. -/
theorem measureThr_eq_DH (φ : ℝ → ℝ) (χA χV wA wV c h : ℝ) :
    DueProcess.measureThr φ χA χV wA wV c h =
      χA * (φ wA - φ (wA - c)) /
        (χA * (φ wA - φ (wA - c)) + (χV * (φ wV - φ (wV - h)) - χA * (φ wA - φ (wA - c)))) := by
  unfold DueProcess.measureThr
  congr 1
  ring

/-- **A measure of investigation pays exactly above its threshold, for every chooser** (Courts K25(1)): for the
chooser `φ`, the value of applying the measure on the posterior `π` is `measureGain π V D D` with `V` and `D` as in
`measureThr_eq_DH`, and it is positive exactly when `π` exceeds `DueProcess.measureThr`. -/
theorem measure_pays_iff (φ : ℝ → ℝ) {χA χV wA wV c h π : ℝ} (hV : 0 < χV * (φ wV - φ (wV - h))) :
    0 < measureGain π (χV * (φ wV - φ (wV - h))) (χA * (φ wA - φ (wA - c))) (χA * (φ wA - φ (wA - c))) ↔
      DueProcess.measureThr φ χA χV wA wV c h < π := by
  rw [measureGain_pos_iff (by linarith), measureThr_eq_DH]

/-- **The threshold falls with the harm averted, for every chooser** (Courts K25(2), K2(2)): for an increasing
`φ`, a measure that averts a larger harm `h' ≥ h` has a threshold no higher. -/
theorem measureThr_antitone_harm {φ : ℝ → ℝ} (hφ : Monotone φ) {χA χV wA wV c h h' : ℝ} (hχA : 0 ≤ χA)
    (hχV : 0 ≤ χV) (hc : 0 ≤ c) (hpos : 0 < χV * (φ wV - φ (wV - h))) (hh : h ≤ h') :
    DueProcess.measureThr φ χA χV wA wV c h' ≤ DueProcess.measureThr φ χA χV wA wV c h := by
  unfold DueProcess.measureThr
  have hN : 0 ≤ χA * (φ wA - φ (wA - c)) := mul_nonneg hχA (sub_nonneg.2 (hφ (by linarith)))
  have hle : χV * (φ wV - φ (wV - h)) ≤ χV * (φ wV - φ (wV - h')) :=
    mul_le_mul_of_nonneg_left (by linarith [hφ (show wV - h' ≤ wV - h by linarith)]) hχV
  exact div_le_div_of_nonneg_left hN hpos hle

end Measures

/-! ## 2. Overruling in the contract: rates of the form `π → 1 − π` -/

section Overrule

variable {W : World} {C : Contract W}

open Classical in
/-- The chance of the complement of an event is the total chance less the event's. -/
theorem mass_not (E : C.State → W.Being → Prop) (b : W.Being) :
    Courts.mass C (fun s b => ¬ E s b) b = Contract.mass C - Courts.mass C E b := by
  unfold Courts.mass Contract.mass
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : E s b <;> simp [h]

/-- **Overruling in the contract, for every chooser** (Courts K22(2)). A reform under which a party's decision is
wrong exactly where the old law's was right (the precedent replaced by its negation), in a contract whose state
chances add up to one, takes each party's rate from `π` to `1 − π`. Progressively funded, with the precedent wrong
with chance `π ≥ 1/2`, it is superior when its cost is below `(2π − 1)` times the stake: `Adjudication.overrule_superior`
with its rates derived rather than assumed. -/
theorem overrule_superior_of_negation {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    (hneg : ∀ s b, R.wrong' s b ↔ ¬ R.wrong s b) (hP : Contract.mass C = 1) {π : ℝ}
    (hπ : ∀ b ∈ R.parties, Courts.mass C R.wrong b = π) (hhalf : 1 / 2 ≤ π)
    (hlt : R.burden < (2 * π - 1) * R.stake (fun _ => 1)) : C.Superior l' l := by
  have hw : R.wrong' = fun s b => ¬ R.wrong s b := by
    funext s b
    exact propext (hneg s b)
  refine Adjudication.overrule_superior R hp (fun _ _ => zero_le_one) hhalf (fun b hb => ⟨?_, ?_⟩) hlt
  · rw [hπ b hb, mul_one]
  · rw [hw, mass_not, hP, hπ b hb, mul_one]

open ThreeActors.Courts3 in
/-- **The overruling model.** Three individuals (`ThreeActors.Courts3.court`, G3 holds): individual `0` a litigant
whose future case turns on a precedent, `1` a taxpayer, `2` untouched. The luck of the case `z` (chances
`1/8, 1/8, 1/4, 1/2`) says whether the precedent is right (`z = 0`, chance `1/8`) or wrong (chance `7/8`). Law `0`
keeps the precedent, law `1` overrules it at a cost `τ` to the taxpayer. -/
noncomputable def σO (τ : ℝ) (l : Fin 2) (s : Fin 3 × Fin 4) (b : Fin 3) : ℝ :=
  if b = 0 then 1 + (if l = 0 then (if (s.2 : ℕ) ≠ 0 then 1 else 0) else (if (s.2 : ℕ) = 0 then 1 else 0))
  else if b = 1 then (if l = 1 then τ else 0) else 0

theorem σO_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (l : Fin 2) (s : Fin 3 × Fin 4) (b : Fin 3) : 0 ≤ σO τ l s b := by
  unfold σO
  split_ifs <;> linarith

open ThreeActors.Courts3 in
/-- The overruling model's contract, every law feasible. -/
noncomputable abbrev CO (τ : ℝ) (hτ : 0 ≤ τ) : Contract (Worlds.humans 3) :=
  court 3 Courts.luck4 Courts.luck4_pos (Fin 2) Set.univ (σO τ) (σO_nonneg hτ)

open ThreeActors.Courts3 in
/-- **The overruling reform of the model**: the litigant's case is wrong under the precedent where `z ≠ 0`, and under
the overruling where `z = 0`; the taxpayer pays `τ`. -/
noncomputable def RO (τ : ℝ) (hτ : 0 ≤ τ) : Courts.Reform (CO τ hτ) 0 1 where
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  wrong s _ := (s.2 : ℕ) ≠ 0
  wrong' s _ := ¬ (s.2 : ℕ) ≠ 0
  party_l s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σO τ 0 s 0 = _
    simp only [σO]
    split_ifs <;> norm_num at *
  party_l' s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σO τ 1 s 0 = _
    simp only [σO]
    split_ifs <;> simp_all
    norm_num
  cost _ _ := τ
  cost_nonneg _ _ := hτ
  payer_l' s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σO τ 1 s 1 = -σO τ 0 s 1 - τ
    simp [σO]
  other s b hb hj := by
    rw [eq_two hb hj]
    show -σO τ 1 s 2 = -σO τ 0 s 2
    simp [σO]

theorem RO_progressive {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) : (RO τ hτ).Progressive := by
  intro s j hj
  rw [Finset.mem_singleton.1 hj]
  show (-1 : ℝ) ≤ -σO τ 1 s 1
  simp [σO]
  exact hτ1

/-- In the model the state chances add up to one. -/
theorem CO_mass {τ : ℝ} (hτ : 0 ≤ τ) : Contract.mass (CO τ hτ) = 1 := by
  simp [Contract.mass, Fintype.sum_prod_type, Fin.sum_univ_four, Courts.luck4]
  norm_num

/-- In the model the precedent is wrong with chance `7/8`. -/
theorem RO_rate {τ : ℝ} (hτ : 0 ≤ τ) : ∀ b ∈ (RO τ hτ).parties, Courts.mass (CO τ hτ) (RO τ hτ).wrong b = 7 / 8 := by
  intro b _
  simp [RO, Courts.mass, Fintype.sum_prod_type, Fin.sum_univ_four, Courts.luck4]
  norm_num

theorem RO_burden {τ : ℝ} (hτ : 0 ≤ τ) : (RO τ hτ).burden = τ := by
  unfold Courts.Reform.burden
  rw [show (RO τ hτ).payers = {1} from rfl, Finset.sum_singleton]
  show 1 * _ = τ
  simp [RO, Fintype.sum_prod_type, Fin.sum_univ_four, Courts.luck4]
  ring

theorem RO_stake {τ : ℝ} (hτ : 0 ≤ τ) : (RO τ hτ).stake (fun _ => 1) = 1 := by
  simp [Courts.Reform.stake, RO]

/-- **Overruling instantiated in the contract** (Courts K22(2)): in the model (G3 holds:
`ThreeActors.Courts3.court_badMinority`) the overruling reform's rates are derived, `7/8 → 1/8`, and at a cost of
`1/8` the overruling law is superior to keeping the precedent, for every chooser. -/
theorem overrule_model_superior : (CO (1 / 8) (by norm_num)).Superior 1 0 := by
  refine overrule_superior_of_negation (RO (1 / 8) (by norm_num)) (RO_progressive _ (by norm_num))
    (fun s b => Iff.rfl) (CO_mass _) (RO_rate _) (by norm_num) ?_
  rw [RO_burden, RO_stake]
  norm_num

/-- **Undoing the overruling is never superior** in the model: the cautious chooser `min (·, t)`, which weighs only
the litigant's loss, strictly prefers the overruling law (`Courts.Reform.not_superior_back`). -/
theorem overrule_model_not_back : ¬ (CO (1 / 8) (by norm_num)).Superior 0 1 := by
  have hr : ∀ b ∈ (RO (1 / 8) (by norm_num)).parties,
      Courts.mass (CO (1 / 8) (by norm_num)) (RO (1 / 8) (by norm_num)).wrong b = 7 / 8 * (fun _ => (1 : ℝ)) b ∧
      Courts.mass (CO (1 / 8) (by norm_num)) (RO (1 / 8) (by norm_num)).wrong' b = 1 / 8 * (fun _ => (1 : ℝ)) b := by
    intro b hb
    have hw : (RO (1 / 8) (by norm_num)).wrong' = fun s b => ¬ (RO (1 / 8) (by norm_num)).wrong s b := rfl
    refine ⟨?_, ?_⟩
    · rw [RO_rate _ b hb]; norm_num
    · rw [hw, mass_not, CO_mass, RO_rate _ b hb]; norm_num
  refine (RO (1 / 8) (by norm_num)).not_superior_back (RO_progressive _ (by norm_num)) ?_
  rw [Courts.Reform.gain_rates _ hr, RO_stake]
  norm_num

end Overrule

/-! ## 3. Incapacitation below the abuse bound -/

section Announced

variable {W : World} {C : Contract W}

open Classical in
/-- What honest designation brings when it gains `h` in every state in which the official is good. -/
theorem honestTotal_const {o : W.Being} {hon : C.State → ℝ} {h : ℝ} (hh : ∀ s, ¬ C.bad s o → hon s = h) :
    Contract.honestTotal C o hon = (Contract.mass C - Contract.pBad C o) * h := by
  unfold Contract.honestTotal Contract.pBad Contract.mass
  have e := Finset.sum_filter_add_sum_filter_not C.states (fun s => C.bad s o) C.prob
  rw [Finset.sum_congr rfl fun s hs => by rw [hh s (Finset.mem_filter.1 hs).2], ← Finset.sum_mul]
  rw [← e]
  ring

/-- **Below the bound announced criteria are never superior** (every chooser; Courts K44(3)(b), Const. Art. 32,
Chapter 4, Article R19(4)). Under `Contract.Exception` (a bad official designates for malice, net loss `A`; a good
one designates more accurately), where the expected honest gain exceeds the expected abuse, the utilitarian strictly
prefers designation, so the law with announced criteria is not superior to it: the veil does not require them. -/
theorem announced_not_superior {lDes lAnn : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lDes lAnn o G A hon)
    (hlt : Contract.pBad C o * A < Contract.honestTotal C o hon) : ¬ C.Superior lAnn lDes := by
  rintro ⟨hpref, -⟩
  obtain ⟨T, h1, h2⟩ := ((hpref.apply id chooser_id).and hE.netGain_eq).exists
  have h3 := Contract.value_id_sub (C := C) lDes lAnn T
  linarith

/-- **The bound, exactly, for the utilitarian.** Where honest designation gains `h` in every good state, the
utilitarian strictly prefers designation exactly when the official's share of being bad is below `h / (h + A)`. -/
theorem util_designation_iff {lDes lAnn : C.Law} {o : W.Being} {G : Finset W.Being} {A h : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lDes lAnn o G A hon) (hh : ∀ s, ¬ C.bad s o → hon s = h)
    (hA : 0 < A) (h0 : 0 ≤ h) (hm : 0 < Contract.mass C) :
    (∀ᶠ T in Filter.atTop, C.value T id lAnn < C.value T id lDes) ↔
      Contract.pBad C o / Contract.mass C < h / (h + A) := by
  have key : Contract.pBad C o / Contract.mass C < h / (h + A) ↔
      Contract.pBad C o * A < Contract.honestTotal C o hon := by
    rw [honestTotal_const hh, div_lt_div_iff₀ hm (by linarith)]
    constructor <;> intro hh' <;> nlinarith
  rw [key]
  constructor
  · intro hev
    obtain ⟨T, h1, h2⟩ := (hev.and hE.netGain_eq).exists
    have h3 := Contract.value_id_sub (C := C) lDes lAnn T
    linarith
  · intro hlt
    exact hE.netGain_eq.mono fun T hT => by
      have h3 := Contract.value_id_sub (C := C) lDes lAnn T
      linarith

/-- **Below the bound `h / (h + A)` announced criteria are not superior** (every chooser): the exact converse of
`StandardsBurdens.announced_incapacitation_superior`, for an honest gain of `h` in every good state. -/
theorem announced_not_superior_below {lDes lAnn : C.Law} {o : W.Being} {G : Finset W.Being} {A h : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lDes lAnn o G A hon) (hh : ∀ s, ¬ C.bad s o → hon s = h)
    (hA : 0 < A) (h0 : 0 ≤ h) (hm : 0 < Contract.mass C)
    (hb : Contract.pBad C o / Contract.mass C < h / (h + A)) : ¬ C.Superior lAnn lDes := by
  rintro ⟨hpref, -⟩
  obtain ⟨T, h1, h2⟩ := ((hpref.apply id chooser_id).and ((util_designation_iff hE hh hA h0 hm).2 hb)).exists
  linarith

/-- **Under G3, with abuse at most the honest gain, announced criteria are never superior** (every chooser; Courts
K44(3)(b) below the bound): bad actors are a minority, so the official's share of being bad is below one half, which
is at most `h / (h + A)` when `A ≤ h`. There Const. Art. 32 for incapacitating measures is not derived from the veil;
the rule stands as one decided above it. -/
theorem announced_not_superior_G3 (hG : BadMinority C) {lDes lAnn : C.Law} {o : W.Being} (ho : W.actor o)
    {G : Finset W.Being} {A h : ℝ} {hon : C.State → ℝ} (hE : Contract.Exception C lDes lAnn o G A hon)
    (hh : ∀ s, ¬ C.bad s o → hon s = h) (hA : 0 < A) (hle : A ≤ h) : ¬ C.Superior lAnn lDes := by
  have h0 : 0 ≤ h := by linarith
  have hm : 0 < Contract.mass C := by
    have := hG.lt_half o ho
    have := Contract.pBad_nonneg (C := C) o
    unfold Contract.mass; linarith
  have h1 := hG.share_lt_half ho
  have h2 := (Contract.half_le_bound_iff h0 hA).2 hle
  exact announced_not_superior_below hE hh hA h0 hm (by unfold Contract.mass; linarith)

end Announced

/-! ## 4. Collateral review: another level against a neighbour's court of the same level -/

section Collateral

variable {W : World} {C : Contract W}

/-- **The two reviewers compared** (clean; Courts K86). A conviction under a level's courts is wrong with chance
`p β`; a reviewer bad together with the reviewed court with chance `q` adds nothing then, and otherwise catches the
error with chance `r` (`FederalCourts.collateralRate`). Review by a court of another level (`qL`, `rL`) against review
by a neighbouring polity's court of the same level (`qN`, `rN`): the difference of the rates. -/
theorem collateral_compare (p β qL rL qN rN : ℝ) :
    FederalCourts.collateralRate p β qL rL - FederalCourts.collateralRate p β qN rN =
      p * β * ((1 - qN) * rN - (1 - qL) * rL) := by
  unfold FederalCourts.collateralRate
  ring

/-- **The neighbour's court errs less exactly when it is less often bad together with the reviewed court, weighted
by its catch rate** (clean): with something at stake (`p β > 0`), `(1 − qL) rL < (1 − qN) rN`. With equal catch
rates, exactly when `qN < qL`. -/
theorem neighbour_lowers_iff {p β qL rL qN rN : ℝ} (hpβ : 0 < p * β) :
    FederalCourts.collateralRate p β qN rN < FederalCourts.collateralRate p β qL rL ↔
      (1 - qL) * rL < (1 - qN) * rN := by
  have := collateral_compare p β qL rL qN rN
  constructor
  · intro h
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hpβ.le (sub_nonneg.2 hn)]
  · intro h
    nlinarith [mul_pos hpβ (sub_pos.2 h)]

/-- **Collateral review, the choice of reviewer in the contract** (every chooser weakly, the utilitarian strictly).
A progressively funded move from review by another level to review by the neighbour's court (or back: exchange the
names) is superior exactly when, roughly, the neighbour is less correlated; precisely, it is weakly preferred by every
chooser iff its added cost is at most the fall in the rate times the stake. -/
theorem neighbour_prefers_iff {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p β qL rL qN rN : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = FederalCourts.collateralRate p β qL rL * case b ∧
      Courts.mass C R.wrong' b = FederalCourts.collateralRate p β qN rN * case b)
    (hle : FederalCourts.collateralRate p β qN rN ≤ FederalCourts.collateralRate p β qL rL) :
    C.Prefers l' l ↔ R.burden ≤ p * β * ((1 - qN) * rN - (1 - qL) * rL) * R.stake case := by
  rw [R.prefers_iff_rates hp h hle hc, collateral_compare]

/-- **A reviewer more often bad together with the reviewed court is never superior** when something is at stake. -/
theorem more_correlated_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ}
    {p β qL rL qN rN : ℝ} (hpβ : 0 < p * β)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = FederalCourts.collateralRate p β qL rL * case b ∧
      Courts.mass C R.wrong' b = FederalCourts.collateralRate p β qN rN * case b)
    (hworse : (1 - qN) * rN < (1 - qL) * rL) (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  R.not_superior_of_raises h ((neighbour_lowers_iff hpβ).2 hworse) hs

end Collateral

/-! ## 5. Offers of settlement with cost consequences -/

section Offers

/-- **The settlement range under an offer rule.** The defendant offers `S`, between nothing and the claim `x` (all or
nothing at trial). A plaintiff that rejects and then does no better at trial (it loses) pays the sanction `F`; the
share `β` of it goes to the defendant, the rest to the court. The plaintiff believes it wins with chance `qp` and
accepts `S` when `S` is at least its trial value `qp x − cp − (1 − qp) F`; the defendant, believing the plaintiff wins
with chance `qd`, offers `S` when `S` is at most its expected trial cost `qd x + cd − β (1 − qd) F`. The range's
width: -/
def offerSaving (qp qd x cp cd F β : ℝ) : ℝ :=
  (qd * x + cd - β * (1 - qd) * F) - (qp * x - cp - (1 - qp) * F)

/-- The width, exactly: `cp + cd − (qp − qd) x + ((1 − qp) − β (1 − qd)) F`. -/
theorem offerSaving_eq (qp qd x cp cd F β : ℝ) :
    offerSaving qp qd x cp cd F β = cp + cd - (qp - qd) * x + ((1 - qp) - β * (1 - qd)) * F := by
  unfold offerSaving
  ring

/-- A settlement acceptable to both exists exactly when the width is not negative. -/
theorem offer_settles_iff (qp qd x cp cd F β : ℝ) :
    (∃ S, qp * x - cp - (1 - qp) * F ≤ S ∧ S ≤ qd * x + cd - β * (1 - qd) * F) ↔
      0 ≤ offerSaving qp qd x cp cd F β := by
  unfold offerSaving
  constructor
  · rintro ⟨S, h1, h2⟩; linarith
  · intro h; exact ⟨qp * x - cp - (1 - qp) * F, le_rfl, by linarith⟩

/-- **When an offer rule widens the settlement range, exactly** (the courts chapter's limits: offers of settlement): a positive sanction widens it iff
the share paid to the offeror is small enough, `β (1 − qd) < 1 − qp`. -/
theorem offer_widens_iff {qp qd x cp cd F β : ℝ} (hF : 0 < F) :
    offerSaving qp qd x cp cd 0 β < offerSaving qp qd x cp cd F β ↔ β * (1 - qd) < 1 - qp := by
  rw [offerSaving_eq, offerSaving_eq]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg (sub_nonneg.2 hn) hF.le]
  · intro h
    nlinarith [mul_pos (sub_pos.2 h) hF]

/-- **A sanction paid to the court widens the range for every pair of beliefs** (a plaintiff not sure to win): the
rejecting plaintiff counts the sanction as a cost of trial and the defendant loses nothing by it. -/
theorem offer_to_court_widens {qp qd x cp cd F : ℝ} (hF : 0 < F) (hqp : qp < 1) :
    offerSaving qp qd x cp cd 0 0 < offerSaving qp qd x cp cd F 0 :=
  (offer_widens_iff hF).2 (by linarith)

/-- **A sanction paid to the offeror never widens the range under optimism** (`qd ≤ qp`): the plain cost-shifting
form, as `Litigation.shifting_narrows`. -/
theorem offer_to_offeror_not_widens {qp qd x cp cd F : ℝ} (hF : 0 < F) (hopt : qd ≤ qp) :
    ¬ offerSaving qp qd x cp cd 0 1 < offerSaving qp qd x cp cd F 1 := by
  rw [offer_widens_iff hF]
  linarith

/-- **An offer rule settles a case that would otherwise be tried** (worked numbers): a plaintiff that believes it
wins with chance `3/4`, a defendant that believes `1/4`, a claim of `4`, costs `1/2` each. Without the rule no
settlement is acceptable to both; with a sanction of `8` paid to the court on a rejected offer not bettered, one is. -/
theorem offer_rule_settles_example :
    ¬ (0 ≤ offerSaving (3 / 4) (1 / 4) 4 (1 / 2) (1 / 2) 0 0) ∧ 0 ≤ offerSaving (3 / 4) (1 / 4) 4 (1 / 2) (1 / 2) 8 0 := by
  norm_num [offerSaving]

end Offers

/-! ## 6. Review of arbitral awards on the merits -/

section Arbitral

variable {W : World} {C : Contract W}

/-- **What review of an award on the merits does to the rate** (clean; Courts K66): an award is wrong with chance
`p`; the reviewing court catches a wrong award with chance `r` and wrongly sets aside a right one with chance `e'`.
The rate falls by `p r − (1 − p) e'` (`Courts.errAfter` with one layer). -/
theorem arbitral_gap (p r e' : ℝ) : Courts.errAfter p r e' 0 - Courts.errAfter p r e' 1 = p * r - (1 - p) * e' := by
  simp only [Courts.errAfter]
  ring

/-- **With a reviewer that errs with chance `P` either way** (`r = 1 − P`, `e' = P`), review lowers the rate exactly
when the reviewer errs less often than the arbitrator: the gap is `p − P` (`Representation.panel_value`). -/
theorem arbitral_gap_panel (p P : ℝ) : Courts.errAfter p (1 - P) P 0 - Courts.errAfter p (1 - P) P 1 = p - P := by
  rw [arbitral_gap]
  ring

/-- **Review on the merits, in the contract** (every chooser weakly, the utilitarian strictly): progressively funded
review of awards is weakly preferred by every chooser exactly when its cost is at most `(p r − (1 − p) e')` times the
stake, where it lowers the rate. -/
theorem arbitral_review_prefers_iff {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p r e' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = Courts.errAfter p r e' 0 * case b ∧
      Courts.mass C R.wrong' b = Courts.errAfter p r e' 1 * case b)
    (hlow : (1 - p) * e' ≤ p * r) :
    C.Prefers l' l ↔ R.burden ≤ (p * r - (1 - p) * e') * R.stake case := by
  rw [R.prefers_iff_rates hp h (by linarith [arbitral_gap p r e']) hc, arbitral_gap]

/-- **Review that spoils more awards than it corrects is never superior** (whoever pays, something at stake): the
finality of arbitration stands where the reviewing court errs more than the arbitrator. -/
theorem arbitral_review_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {p r e' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = Courts.errAfter p r e' 0 * case b ∧
      Courts.mass C R.wrong' b = Courts.errAfter p r e' 1 * case b)
    (hworse : p * r < (1 - p) * e') (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  R.not_superior_of_raises h (by linarith [arbitral_gap p r e']) hs

end Arbitral

/-! ## 7. Peremptory challenges -/

section Peremptory

variable {W : World} {C : Contract W}

/-- **The rate with peremptory challenges** (clean; Courts K9, K12). A fact-finder has, with chance `p`, a bias that
cannot be shown for cause; a biased one adds `β` to the honest rate `e₀`. A party that perceives the bias (chance `k`)
strikes it without cause, and the replacement is again biased with chance `p`. Strategic strikes (of fair
fact-finders a party merely dislikes) add `δ`. -/
def challengeRate (e₀ p k β δ : ℝ) : ℝ := e₀ + p * (1 - k + k * p) * β + δ

/-- Without challenges the rate is `e₀ + p β`; challenges lower it by `p k (1 − p) β − δ`. -/
theorem challenge_gap (e₀ p k β δ : ℝ) : (e₀ + p * β) - challengeRate e₀ p k β δ = p * k * (1 - p) * β - δ := by
  unfold challengeRate
  ring

/-- **Peremptory challenges lower the rate exactly when the hidden bias they remove exceeds the error their
strategic use adds** (clean): `δ < p k (1 − p) β`. -/
theorem challenges_lower_iff (e₀ p k β δ : ℝ) :
    challengeRate e₀ p k β δ < e₀ + p * β ↔ δ < p * k * (1 - p) * β := by
  have := challenge_gap e₀ p k β δ
  constructor <;> intro h <;> linarith

/-- **Peremptory challenges in the contract** (every chooser weakly, the utilitarian strictly): progressively funded,
they are superior when their cost is below `(p k (1 − p) β − δ)` times the stake. -/
theorem challenges_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ p k β δ : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + p * β) * case b ∧
      Courts.mass C R.wrong' b = challengeRate e₀ p k β δ * case b)
    (hlt : R.burden < (p * k * (1 - p) * β - δ) * R.stake case) (hlow : δ ≤ p * k * (1 - p) * β) :
    C.Superior l' l :=
  Courts.Reform.superior_of_rates R hp hc h (by linarith [challenge_gap e₀ p k β δ])
    (hlt.trans_eq (by rw [challenge_gap]))

/-- **Where strategic strikes add more error than hidden bias removes, challenges are never superior.** -/
theorem challenges_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {e₀ p k β δ : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + p * β) * case b ∧
      Courts.mass C R.wrong' b = challengeRate e₀ p k β δ * case b)
    (hworse : p * k * (1 - p) * β < δ) (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  R.not_superior_of_raises h (by linarith [challenge_gap e₀ p k β δ]) hs

end Peremptory

/-! ## 8. Publication of each judge's vote -/

section Votes

variable {W : World} {C : Contract W}

/-- **The rate with and without published votes** (clean; Courts K21). A bad judge (chance `p`) votes wrongly; its
wrong vote is noticed and corrected (or the judge removed) with chance `d` when only the court's ruling is published,
`d'` when each judge's vote is. A judge is captured by pressure with chance `κ` (`κ'` when its vote is known), a
capture costing `β`. -/
theorem votes_gap (p d d' κ κ' β : ℝ) :
    (p * (1 - d) + κ * β) - (p * (1 - d') + κ' * β) = p * (d' - d) - (κ' - κ) * β := by
  ring

/-- **Publishing each vote lowers the rate exactly when the added detection of bad votes exceeds the added
capture** (clean). -/
theorem votes_lower_iff (p d d' κ κ' β : ℝ) :
    p * (1 - d') + κ' * β < p * (1 - d) + κ * β ↔ (κ' - κ) * β < p * (d' - d) := by
  have := votes_gap p d d' κ κ' β
  constructor <;> intro h <;> linarith

/-- **Published votes in the contract** (every chooser weakly, the utilitarian strictly): progressively funded,
superior when the cost is below `(p (d' − d) − (κ' − κ) β)` times the stake. Under premise I a published vote also
deters a selfish bad judge whose expected loss from being noticed exceeds its malice (`Adjudication.publicity_deters`
with `d'`). -/
theorem votes_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p d d' κ κ' β : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (p * (1 - d) + κ * β) * case b ∧
      Courts.mass C R.wrong' b = (p * (1 - d') + κ' * β) * case b)
    (hlow : (κ' - κ) * β ≤ p * (d' - d)) (hlt : R.burden < (p * (d' - d) - (κ' - κ) * β) * R.stake case) :
    C.Superior l' l :=
  Courts.Reform.superior_of_rates R hp hc h (by linarith [votes_gap p d d' κ κ' β])
    (hlt.trans_eq (by rw [votes_gap]))

/-- **Where published votes invite more capture than they expose, they are never superior.** -/
theorem votes_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {p d d' κ κ' β : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (p * (1 - d) + κ * β) * case b ∧
      Courts.mass C R.wrong' b = (p * (1 - d') + κ' * β) * case b)
    (hworse : p * (d' - d) < (κ' - κ) * β) (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  R.not_superior_of_raises h (by linarith [votes_gap p d d' κ κ' β]) hs

end Votes

/-! ## 9. The accused's choice of fact-finder -/

section Choice

/-- **The expected cost of wrong decisions with a given fact-finder** (clean; Courts K12). An accused is guilty with
chance `g`; the fact-finder convicts an innocent accused with chance `e` and acquits a guilty one with chance `a`; a
wrongful conviction costs `L₁`, a wrongful acquittal `L₂`. -/
def caseLoss (g L₁ L₂ e a : ℝ) : ℝ := (1 - g) * L₁ * e + g * L₂ * a

/-- **The cost when the accused chooses** between two fact-finders (a jury `J`, a bench `B`): under premise I an
innocent accused, which knows its innocence, chooses the one that convicts the innocent less, a guilty accused the one
that acquits the guilty more. -/
noncomputable def choiceLoss (g L₁ L₂ eJ eB aJ aB : ℝ) : ℝ :=
  (1 - g) * L₁ * min eJ eB + g * L₂ * max aJ aB

/-- **The accused's choice lowers the expected cost against an assigned fact-finder exactly when** the wrongful
convictions it spares the innocent outweigh the wrongful acquittals it gives the guilty (clean). -/
theorem choice_lowers_iff (g L₁ L₂ eJ eB aJ aB e a : ℝ) :
    choiceLoss g L₁ L₂ eJ eB aJ aB < caseLoss g L₁ L₂ e a ↔
      g * L₂ * (max aJ aB - a) < (1 - g) * L₁ * (e - min eJ eB) := by
  unfold choiceLoss caseLoss
  constructor <;> intro h <;> linarith

/-- **Where the two fact-finders acquit the guilty alike, the choice never hurts**, and it helps exactly where the
assigned fact-finder convicts the innocent more than the other (with an innocent accused possible, `g < 1`, and a
wrongful conviction costly, `L₁ > 0`). -/
theorem choice_helps_of_equal_acquittal {g L₁ L₂ eJ eB a : ℝ} (hg : g < 1) (hL : 0 < L₁) (he : min eJ eB < eB) :
    choiceLoss g L₁ L₂ eJ eB a a < caseLoss g L₁ L₂ eB a := by
  rw [choice_lowers_iff, max_self, sub_self, mul_zero]
  exact mul_pos (mul_pos (by linarith) hL) (by linarith)

/-- **Where the fact-finder that spares the innocent is also the one that acquits the guilty, the choice can hurt**
(worked numbers): guilty with chance `1/2`, both errors costing `1`; the jury convicts no innocent and acquits every
guilty accused; the bench errs `1/10` either way. The choice costs `1/2`, the bench alone `1/10`. -/
theorem choice_can_hurt :
    caseLoss (1 / 2) 1 1 (1 / 10) (1 / 10) < choiceLoss (1 / 2) 1 1 0 (1 / 10) 1 (1 / 10) := by
  norm_num [caseLoss, choiceLoss]

end Choice

/-! ## 10. The suffering step of the cascade on a ladder of benches or layers -/

section Cascade

variable {W : World} {C : Contract W}

/-- A party's expected welfare on a rung of the ladder: its position less its loss times its chance of a wrong
decision. -/
theorem ladder_expWelfare (Lad : Courts.Ladder C) {n : ℕ} (hn : n ≤ Lad.K) {b : W.Being} (hb : b ∈ Lad.parties) :
    C.expWelfare (Lad.lay n) b = (∑ s ∈ C.states, C.prob s) * Lad.w b - Lad.L b * (Lad.E n * Lad.case b) := by
  have h := Courts.expect_ite (C := C) (l := Lad.lay n) (b := b) (w := Lad.w b) (L := Lad.L b) (E := Lad.wrong n)
    fun s => Lad.party n hn s b hb
  rw [Lad.wrong_mass n hn b hb] at h
  exact h

open Classical in
/-- Where a party's chance of a wrong decision is lower on rung `m` than on rung `n`, there is a state in which its
case goes wrong on rung `n` and not on rung `m`. -/
theorem ladder_exists_state (Lad : Courts.Ladder C) {n m : ℕ} (hn : n ≤ Lad.K) (hm : m ≤ Lad.K) {b : W.Being}
    (hb : b ∈ Lad.parties) (hlt : Lad.E m * Lad.case b < Lad.E n * Lad.case b) :
    ∃ s, Lad.wrong n s b ∧ ¬ Lad.wrong m s b := by
  by_contra hno
  push Not at hno
  have hle : Courts.mass C (Lad.wrong n) b ≤ Courts.mass C (Lad.wrong m) b := by
    unfold Courts.mass
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases h1 : Lad.wrong n s b
    · rw [ite_eq_left h1, ite_eq_left (hno s h1)]
    · rw [ite_eq_right h1]
      split_ifs
      exacts [(C.prob_pos s).le, le_rfl]
  rw [Lad.wrong_mass n hn b hb, Lad.wrong_mass m hm b hb] at hle
  linarith

open Classical in
/-- **A smaller rung does not protect ex ante where a litigant's wrong decision is the suffering at stake** (Courts
K11(3), K15(3); P5 in its derived form, `Contract.ProtectsExAnte`). On a ladder of benches or of layers of review whose
rate of wrong decisions on the top rung `K` is below that on rung `n < K`, let a party `b₀` with something at stake
suffer `L` more when its case goes wrong (beyond a suffering `σb` the rungs do not change), not consent, and let no
being's expected suffering on the top rung reach what `b₀` can expect on rung `n`. Then rung `n` does not protect ex
ante: the top rung spares `b₀` suffering, `b₀` is better off there in expectation, and no being suffers as much
there. -/
theorem ladder_not_protects (Lad : Courts.Ladder C) {n : ℕ} (hn : n < Lad.K) {b₀ : W.Being}
    (hb₀ : b₀ ∈ Lad.parties) {σb : C.State → ℝ}
    (hsuf : ∀ m ≤ Lad.K, ∀ s, C.suffering (Lad.lay m) s b₀ = σb s + if Lad.wrong m s b₀ then Lad.L b₀ else 0)
    (hcons : ∀ s, ¬ C.consents (Lad.lay n) s b₀) (hE : Lad.E Lad.K < Lad.E n) (hL : 0 < Lad.L b₀)
    (hc : 0 < Lad.case b₀)
    (hmax : ∀ b', Contract.expSuffering C (Lad.lay Lad.K) b' < Contract.expSuffering C (Lad.lay n) b₀) :
    ¬ Contract.ProtectsExAnte C (Lad.lay n) := by
  intro hP
  obtain ⟨s₀, hw, hnw⟩ := ladder_exists_state Lad hn.le le_rfl hb₀ (mul_lt_mul_of_pos_right hE hc)
  have hlt : C.suffering (Lad.lay Lad.K) s₀ b₀ < C.suffering (Lad.lay n) s₀ b₀ := by
    rw [hsuf Lad.K le_rfl, hsuf n hn.le, ite_eq_left hw, ite_eq_right hnw]
    linarith
  rcases hP s₀ b₀ (Lad.lay Lad.K) (Lad.feasible_lay Lad.K le_rfl) hlt with h | h | ⟨b', hb'⟩
  · exact hcons s₀ h
  · rw [ladder_expWelfare Lad le_rfl hb₀, ladder_expWelfare Lad hn.le hb₀] at h
    nlinarith [mul_lt_mul_of_pos_right hE hc]
  · linarith [hmax b']

/-- **Where more judges or layers never add suffering, the top rung protects ex ante** (as
`ChecksOrder.ladder_top_protects`, restated here without its import). -/
theorem ladder_top_protects' (Lad : Courts.Ladder C)
    (hs : ∀ m ≤ Lad.K, ∀ s b, C.suffering (Lad.lay Lad.K) s b ≤ C.suffering (Lad.lay m) s b) :
    Contract.ProtectsExAnte C (Lad.lay Lad.K) := by
  intro s b l' hl' hlt
  obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'
  exact absurd hlt (not_lt.2 (hs m hm s b))

/-- **The suffering step keeps only the top rung where no smaller rung protects** (Courts K11(3), K15(3)): if the
top rung is justified and protects ex ante and no smaller rung does, step 1 of the cascade keeps exactly the top rung
(the largest bench, the full chain of review). With `ladder_not_protects` this answers the question the articles left
open: the suffering step does not keep the smaller justified rungs `n ≥ min k K` in general; where wrong decisions are
the only suffering the rungs change, it keeps only the largest. -/
theorem ladder_cascadeSuffering_top (Lad : Courts.Ladder C) (hK : C.Justified (Lad.lay Lad.K))
    (htop : Contract.ProtectsExAnte C (Lad.lay Lad.K))
    (hnot : ∀ n < Lad.K, ¬ Contract.ProtectsExAnte C (Lad.lay n)) :
    Contract.cascadeSuffering C = {Lad.lay Lad.K} := by
  ext l
  unfold Contract.cascadeSuffering Contract.stepSuffering Contract.filterOr
  constructor
  · rintro ⟨hj, hP | hno⟩
    · obtain ⟨m, hm, rfl⟩ := Lad.only_lay l hj.1
      rcases hm.lt_or_eq with hlt | heq
      · exact absurd hP (hnot m hlt)
      · rw [heq]; rfl
    · exact absurd htop (hno _ hK)
  · intro hl
    rw [Set.mem_singleton_iff.1 hl]
    exact ⟨hK, Or.inl htop⟩

/-- **And where some being suffers on every rung at least as much as any being can expect on any rung, every rung
protects ex ante** (the third clause of P5: the sparing rung makes some being suffer at least as much), so the
suffering step keeps every justified rung. Between the two theorems the verdict turns on that clause alone. -/
theorem ladder_all_protect (Lad : Courts.Ladder C) {bs : W.Being}
    (hbig : ∀ n ≤ Lad.K, ∀ m ≤ Lad.K, ∀ b, Contract.expSuffering C (Lad.lay n) b ≤
      Contract.expSuffering C (Lad.lay m) bs) {n : ℕ} (hn : n ≤ Lad.K) :
    Contract.ProtectsExAnte C (Lad.lay n) := by
  intro s b l' hl' _
  obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'
  exact Or.inr (Or.inr ⟨bs, hbig n hn m hm b⟩)

/-- Under the hypothesis of `ladder_all_protect`, step 1 keeps every justified law. -/
theorem ladder_cascadeSuffering_all (Lad : Courts.Ladder C) {bs : W.Being}
    (hbig : ∀ n ≤ Lad.K, ∀ m ≤ Lad.K, ∀ b, Contract.expSuffering C (Lad.lay n) b ≤
      Contract.expSuffering C (Lad.lay m) bs) :
    Contract.cascadeSuffering C = {l | C.Justified l} := by
  ext l
  unfold Contract.cascadeSuffering Contract.stepSuffering Contract.filterOr
  constructor
  · exact fun h => h.1
  · intro hj
    obtain ⟨m, hm, rfl⟩ := Lad.only_lay l hj.1
    exact ⟨hj, Or.inl (ladder_all_protect Lad hbig hm)⟩

end Cascade

/-! ## 11. Penal orders and diversion, apart from pleas -/

section PenalOrders

/-- What an innocent accused can expect to bear under a penal order: the order imposes `P` without trial unless the
accused objects. With chance `ν` the order goes unanswered (never received, or not understood) and stands; otherwise
the accused objects exactly when trial costs it less, bearing the cheaper of the order and trial, where trial convicts
an innocent with chance `e`, carries the sentence `S` and costs the accused `c` to attend. -/
noncomputable def penalInnocent (ν P e S c : ℝ) : ℝ := ν * P + (1 - ν) * min P (e * S + c)

/-- **A penal order capped at the innocent's expected sentence at trial never leaves an innocent worse off than
trial, whatever the chance that the order goes unanswered** (Courts K40, penal orders as a separate procedure). An
innocent who sits silent bears the order; one who answers bears at most the order. With `P ≤ e S` either is at most
what trial would impose in expectation. -/
theorem penal_capped_safe {ν P e S c : ℝ} (hν1 : ν ≤ 1) (hcap : P ≤ e * S) :
    penalInnocent ν P e S c ≤ e * S := by
  unfold penalInnocent
  have h1 : min P (e * S + c) ≤ P := min_le_left _ _
  nlinarith

/-- **Above that cap an order that can go unanswered makes the innocent worse off than trial** (Courts K40): where
silence counts as acceptance (`0 < ν`) and objecting costs something (`0 ≤ c`), an order `P > e S` raises the innocent's
expected burden above trial's. -/
theorem penal_uncapped_hurts {ν P e S c : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hc : 0 ≤ c) (hP : e * S < P) :
    e * S < penalInnocent ν P e S c := by
  unfold penalInnocent
  have h1 : e * S ≤ min P (e * S + c) := le_min hP.le (by linarith)
  nlinarith

/-- **Exactly**: where some orders go unanswered and objecting costs something, a penal order leaves the innocent no
worse off than trial if and only if it is at most the innocent's expected sentence at trial. This is the plea cap of
Article K40(3) carried over to orders, which need a cap even more than pleas do, since silence is not consent. -/
theorem penal_safe_iff {ν P e S c : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hc : 0 ≤ c) :
    penalInnocent ν P e S c ≤ e * S ↔ P ≤ e * S := by
  constructor
  · intro h
    by_contra hP
    exact absurd h (not_le.2 (penal_uncapped_hurts hν0 hν1 hc (not_le.1 hP)))
  · exact penal_capped_safe hν1

/-- **What a capped penal order saves.** Of the orders issued, a share `1 - ν'` is not contested and spares the court
a trial costing `k`; where each of those would have been a trial, the saving is `(1 - ν') k`, positive whenever some
orders are accepted and trials cost something. With `penal_capped_safe` the order is a saving that costs innocents
nothing in expectation. -/
theorem penal_saves {ν' k : ℝ} (hν' : ν' < 1) (hk : 0 < k) : 0 < (1 - ν') * k :=
  mul_pos (by linarith) hk

/-- **Diversion screens exactly as a plea does, at the conviction's full cost.** Diversion closes a case without a
conviction against conditions costing `d`; a conviction costs the accused the sentence `S` and the stigma `σ`. A
risk-neutral accused convicted at trial with chance `q` accepts iff `d < q (S + σ)`: the guilty (`g`) accept and the
innocent (`e`) do not exactly when `e (S + σ) ≤ d < g (S + σ)` (the screening band of pleas, with the stigma
added). -/
theorem diversion_screens_iff {d e g S σ : ℝ} :
    (CriminalProcedure.Pleads d g (S + σ) ∧ ¬ CriminalProcedure.Pleads d e (S + σ)) ↔
      e * (S + σ) ≤ d ∧ d < g * (S + σ) :=
  CriminalProcedure.screens_iff

/-- **The stigma a conviction carries widens diversion's screening band** beyond the plea's: where the guilty are
more likely convicted than the innocent and the stigma is positive, the band `[e (S + σ), g (S + σ))` is longer than
`[e S, g S)` by `(g - e) σ`. -/
theorem diversion_band_wider {e g S σ : ℝ} (heg : e < g) (hσ : 0 < σ) :
    g * S - e * S < g * (S + σ) - e * (S + σ) := by
  nlinarith

/-- **Diversion keeps the innocent out where its conditions are capped**: with conditions `d ≤ (1 - δ)` times the
conviction's cost and `δ ≤ 1 - e`, a risk-neutral innocent does not accept (the cap of Article K40(3) applied to
diversion). -/
theorem diversion_cap_keeps_innocent {δ e S σ : ℝ} (hS : 0 < S + σ) (hcap : δ ≤ 1 - e) :
    ¬ CriminalProcedure.Pleads ((1 - δ) * (S + σ)) e (S + σ) :=
  CriminalProcedure.cap_keeps_innocent hS hcap

end PenalOrders

end Lex.CourtsGaps
