/-
Lex.WitnessesC: models in which the hypotheses of headline theorems hold (third part).

For a headline theorem of `Lex.Derived` that assumes premises, a theorem proved from premises that no model satisfies
says nothing. Each theorem here, named `<headline>_nonvacuous`, exhibits a world and contract (or the plain numbers)
in which every hypothesis of the headline holds at once, so the headline applies to at least one case. Where a model
is degenerate (the conclusion holds there for a trivial reason), the docstring says so. The models are those of the
modules and of `Lex.Joint`, reused where they exist.
-/
import Lex.Joint

namespace Lex.Witnesses

open Finset Filter

/-- **`harm_in_bad_hands` applies**: in Lex.Lineages' harm model (`Lineages.M.harmM`), the AI copy 3, when its lineage
is bad, harms the individual 0 under the law `false`, and the law `true` that keeps the power from it is feasible. -/
theorem harm_in_bad_hands_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (k t : W.Being), C.HarmInBadHands l l' k t ∧ l' ∈ C.feasible :=
  ⟨_, Lineages.M.harmM 3 0, false, true, 3, 0, Lineages.M.capture_consistent, (Lineages.M.harm_justified 3 0).1⟩

/-- **`lineages_no_property` applies**: in the same harm model, the owner 0 of the AI copy 3 harms it when bad under
the law of ownership (`false`), and the law without ownership (`true`) is feasible. -/
theorem lineages_no_property_nonvacuous :
    ∃ (W : World) (C : Contract W) (lO lK : C.Law) (o b : W.Being), C.HarmInBadHands lO lK o b ∧ lK ∈ C.feasible :=
  ⟨_, Lineages.M.harmM 0 3, false, true, 0, 3, Lineages.M.ownership_consistent, (Lineages.M.harm_justified 0 3).1⟩

/-- **`same_conduct_heavier_sanction` applies**: in the joint model of `Lex.Joint` (section 1), with the ledger that
books all welfare as a burden, the good law and the bad law induce the same conduct, and the bad law burdens the
being of generation 0 more. -/
theorem same_conduct_heavier_sanction_nonvacuous :
    ∃ (W : World) (C : Contract W) (L : C.Ledger) (l l' : C.Law), l ∈ C.feasible ∧ C.act l = C.act l' ∧
      (∀ s b, L.burden l s b ≤ L.burden l' s b) ∧ (∀ s b, L.receipt l' s b ≤ L.receipt l s b) ∧
      ∃ s b, L.burden l s b < L.burden l' s b ∨ L.receipt l' s b < L.receipt l s b := by
  refine ⟨_, Joint.contract, Contract.Ledger.trivial _, true, false, Set.mem_univ _, rfl,
    fun s b => neg_le_neg (Joint.le_true false s b), fun _ _ => le_rfl, 0, 0, Or.inl ?_⟩
  show -Joint.contract.welfare true 0 0 < -Joint.contract.welfare false 0 0
  rw [Joint.welfare_true, Joint.welfare_false_zero]; norm_num

/-- **`three_bench_G3` applies**: its one hypothesis, a bench size of at most one, holds of the sizes 0 and 1. -/
theorem three_bench_G3_nonvacuous : ∃ n : ℕ, n ≤ 1 := ⟨1, le_rfl⟩

/-- **`lineages_fork_event` applies**: the identity event of the joint model (the individual of generation 0 on
both sides) and the AI of generation 1 on both sides. Degenerate: the event changes no copy count. -/
theorem lineages_fork_event_nonvacuous :
    ∃ (W W' : World) (C : Contract W) (C' : Contract W') (_ : LifeEvent C C') (b : W.Being) (b' : W'.Being),
      W.kind b ≠ .animal ∧ W'.kind b' ≠ .animal :=
  ⟨_, _, Joint.contract, Joint.contract, ⟨0, 0, rfl, rfl, rfl⟩, 1, 1, Joint.kindJ_ne_animal 1,
    Joint.kindJ_ne_animal 1⟩

/-- **`lineages_emancipated` applies**: in Lex.Lineages' world the two AI copies 3 and 4 share a lineage; under the
control in which every being controls itself they have different owners. -/
theorem lineages_emancipated_nonvacuous :
    ∃ (W : World) (C : Contract W) (K : Control C) (e b : W.Being),
      W.lineage e = W.lineage b ∧ K.owner (.inl e) ≠ K.owner (.inl b) :=
  ⟨_, Lineages.M.harmM 0 3, ⟨Sum.elim id fun e => e.elim, fun e => e.elim⟩, 3, 4, rfl, by decide⟩

/-- **`standing_exact` applies**: its hypothesis (weights never negative) holds of the chances of the joint model. -/
theorem standing_exact_nonvacuous :
    ∃ (W : World) (_ : Contract W) (ω : W.Being → ℝ) (_ : W.Being), ∀ b, 0 ≤ ω b :=
  ⟨_, Joint.contract, Joint.contract.chance, 0, fun b => (Joint.contract.chance_pos b).le⟩

/-- **`standing_entity` applies**: a weight `κ = 1` on an entity that weighs nobody. -/
theorem standing_entity_nonvacuous :
    ∃ (W : World) (_ : Contract W) (κ : ℝ) (ν : W.Being → ℝ) (y : W.Being), 0 ≤ κ ∧ (∀ b, 0 ≤ ν b) ∧ ν y = 0 :=
  ⟨_, Joint.contract, 1, fun _ => 0, 0, zero_le_one, fun _ => le_rfl, rfl⟩

/-- **`quasi_option_value` applies**: one state of probability one. -/
theorem quasi_option_value_nonvacuous :
    ∃ (S : Finset Unit) (π : Unit → ℝ), (∀ s ∈ S, 0 ≤ π s) ∧ ∑ s ∈ S, π s = 1 :=
  ⟨univ, fun _ => 1, fun _ _ => zero_le_one, by simp⟩

/-- **`elections_stake_majority` applies**: one voter in the electorate, a zero measure and the identity. -/
theorem elections_stake_majority_nonvacuous :
    ∃ (w : Unit → ℝ) (E : Finset Unit) (μ : Finset Unit → ℝ) (φ : ℝ → ℝ),
      (∀ v, v ∉ E → w v = 0) ∧ (∀ S, 0 ≤ μ S) ∧ Monotone φ :=
  ⟨fun _ => 1, univ, fun _ => 0, id, fun v hv => absurd (mem_univ v) hv, fun _ => le_rfl, monotone_id⟩

/-- The kinds of the three persons in the modules' three-person models, chosen here: all individuals. -/
abbrev kd3 : Fin 3 → Kind := fun _ => .human

/-- None of them is an animal. -/
theorem hna3 : ∀ b, kd3 b ≠ .animal := fun _ => by simp [kd3]

/-- **`crimgen_no_analogy` applies**: Lex.DueProcess' model R0 (`DueProcess.retro_consistent`) has conduct
that depends only on the announced rules, sanctions that are only costs, and a justified law. -/
theorem crimgen_no_analogy_nonvacuous :
    ∃ (W : World) (C : Contract W) (S : DueProcess.Sanctions C) (l : C.Law),
      DueProcess.Announced S ∧ DueProcess.CostOnly S ∧ C.Justified l := by
  obtain ⟨C, S, hA, hC, ⟨l, hl, _⟩, _⟩ := DueProcess.retro_consistent
  exact ⟨_, C, S, l, hA, hC, hl⟩

/-- **`crimproc_one_trial` applies**: in Lex.CriminalProcedure's model DJ1 a wrongful conviction is the more severe
loss, and the record "acquitted, then convicted" has positive chance and a posterior (1/3) below the threshold
(2/5) (`CriminalProcedure.dj1_retry_not_justified`). -/
theorem crimproc_one_trial_nonvacuous :
    ∃ (W : World) (C : Contract W) (E : Type) (_ : DecidableEq E) (T : DueProcess.Trial C E) (r : Finset E)
      (retried : E), T.Severe ∧ 0 < T.cost₂ id ∧ retried ∈ r ∧ 0 < T.pG retried + T.pI retried ∧
        T.post retried < T.tOf id := by
  refine ⟨_, _, Fin 3, inferInstance, CriminalProcedure.dj1 (kd := kd3) (hna := hna3), {0, 1}, 1,
    CriminalProcedure.dj1_severe, ?_, by simp, ?_, ?_⟩
  · rw [CriminalProcedure.djT_cost₂]; norm_num
  · rw [CriminalProcedure.djT_pG, CriminalProcedure.djT_pI]; norm_num
  · rw [CriminalProcedure.dj1_tOf, CriminalProcedure.djT_post.2.1]; norm_num

/-- **`pair_shift` applies**: Lex.WarLaw's model Q (`WarLaw.Models.quarter_model`): denying quarter against granting
it is a pair shift, with bad actors a minority. -/
theorem pair_shift_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (x y : C.State → W.Being), C.PairShift l l' x y ∧ BadMinority C := by
  obtain ⟨C, lK, lQ, pay, pr, hG, hP, _⟩ := WarLaw.Models.quarter_model (kd := kd3) (hna := hna3)
  exact ⟨_, C, lK, lQ, pay, pr, hP, hG⟩

/-- **`specialpart_listing` applies**: Lex.SpecialPart's model K0 (`SpecialPart.listing_consistent`): the
offence deters, victim and offender start alike, the sanction is within the harm and deterrence pays, under G3. -/
theorem specialpart_listing_nonvacuous :
    ∃ (W : World) (C : Contract W) (R : Type) (D : Criminal.DeterCase C R) (r : R),
      D.Deters r ∧ D.wV = D.wA ∧ D.pen ≤ D.harm ∧ D.Pays r ∧ BadMinority C := by
  obtain ⟨C, D, hG, hd, hw, hp, hpay, _⟩ := SpecialPart.listing_consistent (kd := kd3) (hna := hna3)
  exact ⟨_, C, Bool, D, true, hd, hw, hp, hpay, hG⟩

/-- **`sanctions_reversible` applies**: Lex.Sanctions' model IR0 (`Sanctions.irreversible_consistent`): a
wrongly convicted person serves part of a sanction that could be reversed and compensated, under G3. -/
theorem sanctions_reversible_nonvacuous :
    ∃ (W : World) (C : Contract W) (L : C.Ledger) (lR lI : C.Law) (E : Sanctions.ErrorSanction L lR lI),
      (∃ s b, E.wrong s b ∧ (0 < E.κ ∧ 0 < E.served s b ∨ E.served s b < E.D b)) ∧ BadMinority C := by
  obtain ⟨C, L, lR, lI, E, hG, hE, _⟩ := Sanctions.irreversible_consistent (kd := kd3) (hna := hna3)
  exact ⟨_, C, L, lR, lI, E, hE, hG⟩

/-- **`shift_ledger` applies**: Lex.PublicDebt's consumption-debt model (`PublicDebt.Models.cd_model`): the debt
shifts a cost from the present generation to the next, under G3. -/
theorem shift_ledger_nonvacuous :
    ∃ (W : World) (C : Contract W) (P F : Finset W.Being) (l0 lD : C.Law) (g c : ℝ),
      C.Shift P F l0 lD g c ∧ BadMinority C :=
  ⟨_, PublicDebt.Models.cCD, _, _, _, _, _, _, PublicDebt.Models.cd_model.1, PublicDebt.Models.cd_model.2.2.2.2⟩

/-- **`animals_life_at_standing` applies**: Lex.Animals' model M2 with the dolphin's chance `α = 1/2`
(`Animals.M.life_model`): killing the dolphin gains individual 0 a quarter and costs the dolphin a half, the rest
unchanged, and the gainer is never below the dolphin. -/
theorem animals_life_at_standing_nonvacuous :
    ∃ (W : World) (C : Contract W) (_ : Nonempty C.State) (lK lS : C.Law) (a : W.Being) (G : Finset W.Being)
      (g D m : ℝ), a ∉ G ∧ 0 ≤ g ∧ 0 < D ∧ (∀ s b, b ∈ G → C.welfare lK s b = C.welfare lS s b + g) ∧
      (∀ s, C.welfare lK s a = C.welfare lS s a - D) ∧
      (∀ s b, b ∉ G → b ≠ a → C.welfare lK s b = C.welfare lS s b) ∧
      (∀ s b, b ∈ G → m ≤ C.welfare lS s b) ∧ (∀ s, C.welfare lS s a ≤ m) := by
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  let C := Animals.M.m2 (1 / 2) hα0 hα1
  have hw : ∀ l s b, C.welfare l s b = Animals.M.g2 l b := fun l s b => by
    rw [Worlds.Animal3.sl_welfare]; ring
  refine ⟨_, C, ⟨(0 : Fin 3)⟩, false, true, 3, {0}, 1 / 4, 1 / 2, 1 / 2, by decide, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro s b hb
    rw [Finset.mem_singleton] at hb
    rw [hb, hw, hw]
    norm_num [Animals.M.g2]
  · intro s
    rw [hw, hw]
    norm_num [Animals.M.g2]
  · intro s b hb hb3
    rw [Finset.mem_singleton] at hb
    rw [hw, hw]
    fin_cases b <;> simp_all [Animals.M.g2]
  · intro s b hb
    rw [Finset.mem_singleton] at hb
    rw [hb, hw]
    norm_num [Animals.M.g2]
  · intro s
    rw [hw]
    norm_num [Animals.M.g2]

/-- **`weighting_decides` applies**: Lex.Standing's discount model (`Standing.M.weighting_model`, `α = β = 1/2`):
the laws differ only for the individual 0 and the dolphin 3, and the individual is better off under `true`. -/
theorem weighting_decides_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (S : Finset W.Being),
      (∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) ∧
      (∀ s b, b ∈ S → W.kind b ≠ .animal → C.welfare l' s b ≤ C.welfare l s b) ∧
      ∃ s, ∃ b ∈ S, W.kind b ≠ .animal ∧ C.welfare l' s b < C.welfare l s b := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨_, Standing.M.CD (1 / 2) (1 / 2) h0 h1 h0 h1, true, false, {0, 3}, fun s c hc => ?_,
    fun s c hc hk => ?_, ⟨0, 0, by simp, by simp [Standing.M.kindM], ?_⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    show Standing.M.gD (1 / 2) true c = Standing.M.gD (1 / 2) false c
    simp only [Standing.M.gD, ite_eq_right hc.1, ite_eq_right hc.2]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with h | h
    · rw [h]
      show Standing.M.gD (1 / 2) false 0 ≤ Standing.M.gD (1 / 2) true 0
      simp [Standing.M.gD]
      norm_num
    · rw [h] at hk
      exact (hk (by simp [Standing.M.kindM])).elim
  · show Standing.M.gD (1 / 2) false 0 < Standing.M.gD (1 / 2) true 0
    simp [Standing.M.gD]

/-- **`defences_sacrifice_rule` applies**: Lex.PersonalRights' abuse model (`PersonalRights.Models.tM 4`, the
official 0, abuse 4): the exception and banded premises hold, and with `q = 1/3`, `e = 0`, `k = 1`, `S = 6`, `D = 3`
the honest gain and the bound are as the theorem asks. -/
theorem defences_sacrifice_rule_nonvacuous :
    ∃ (W : World) (C : Contract W) (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ)
      (hon : C.State → ℝ) (lo hi q e k S D : ℝ), C.Exception lS lR o G A hon ∧ C.Banded lS lR lo hi ∧ lo < hi ∧
      C.honestTotal o hon ≤ (C.mass - C.pBad o) * PersonalRights.useGain q e (k * S) D ∧
      0 ≤ PersonalRights.useGain q e (k * S) D ∧ 0 < A ∧
      PersonalRights.tortureBound q e (k * S) D A < C.pBad o / C.mass := by
  refine ⟨_, PersonalRights.Models.tM 4 (by norm_num), true, false, 0, univ, 4, PersonalRights.Models.honT,
    -3, 0, 1 / 3, 0, 1, 6, 3, PersonalRights.Models.tE 4 (by norm_num), PersonalRights.Models.tBanded4,
    by norm_num, ?_, by norm_num [PersonalRights.useGain], by norm_num, ?_⟩
  · rw [PersonalRights.Models.tM_honest, Worlds.OneBad.mk_pBad, Worlds.OneBad.mk_mass]
    norm_num [PersonalRights.useGain]
  · rw [Worlds.OneBad.mk_pBad, Worlds.OneBad.mk_mass]
    norm_num [PersonalRights.tortureBound, PersonalRights.useGain]

/-- The surveillance law and the rule in Lex.Policing's model SV (`Policing.Models.surveillance_model`). -/
noncomputable abbrev cSV : Contract (Worlds.pers 3 kd3 hna3) :=
  Worlds.mk3 (kd := kd3) (hna := hna3) Unit Bool Unit Policing.Models.wSV (fun _ _ _ => ()) (fun _ _ => True)

/-- The exception premise in model SV (abuse 3, honest use −1 in each state in which the office holder is good). -/
theorem cSV_exception : Contract.Exception cSV true false 0 univ 3 Policing.Models.honSV := by
  refine ⟨trivial, fun s b hb => absurd (Finset.mem_univ b) hb, fun s hs => ?_, fun s hs => ?_⟩
  · have h0 : s.1 = 0 := hs.symm
    show ∑ b : Fin 3, (1 : ℝ) * (Policing.Models.wSV true s b - Policing.Models.wSV false s b) = -3
    simp [Policing.Models.wSV, h0]
  · have h0 : s.1 ≠ 0 := fun h => hs h.symm
    show ∑ b : Fin 3, (1 : ℝ) * (Policing.Models.wSV true s b - Policing.Models.wSV false s b) =
      Policing.Models.honSV s
    rcases s with ⟨j, u⟩
    fin_cases j
    · exact absurd rfl h0
    · simp [Fin.sum_univ_three, Policing.Models.wSV, Policing.Models.honSV]
    · simp [Fin.sum_univ_three, Policing.Models.wSV, Policing.Models.honSV]

/-- The move in model SV is banded at `[−1, 0]`. -/
theorem cSV_banded : Contract.Banded cSV true false (-1) 0 := by
  intro s b
  show (Policing.Models.wSV true s b < Policing.Models.wSV false s b →
      Policing.Models.wSV true s b ≤ -1 ∧ Policing.Models.wSV false s b ≤ 0) ∧
    (Policing.Models.wSV false s b < Policing.Models.wSV true s b →
      -1 ≤ Policing.Models.wSV false s b ∧ 0 ≤ Policing.Models.wSV true s b)
  rcases s with ⟨j, u⟩
  fin_cases j <;> fin_cases b <;> norm_num [Policing.Models.wSV]

/-- **`exception_rule_superior` applies**: in model SV the honest use is at most `h = 0`, the abuse is 3, and the
bound `0 / 3 = 0` is below the official's share of bad states. -/
theorem exception_rule_superior_nonvacuous :
    ∃ (W : World) (C : Contract W) (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ)
      (hon : C.State → ℝ) (lo hi h : ℝ), C.Exception lS lR o G A hon ∧ C.Banded lS lR lo hi ∧ lo < hi ∧
      (∀ s, ¬ C.bad s o → hon s ≤ h) ∧ 0 ≤ h ∧ 0 < A ∧ h / (h + A) < C.pBad o / C.mass := by
  refine ⟨_, cSV, true, false, 0, univ, 3, Policing.Models.honSV, -1, 0, 0, cSV_exception, cSV_banded,
    by norm_num, fun s _ => ?_, le_rfl, by norm_num, ?_⟩
  · unfold Policing.Models.honSV; split_ifs <;> norm_num
  · rw [zero_div]
    exact div_pos (Contract.pBad_pos (C := cSV) (x := 0) trivial)
      (Contract.mass_pos_of_actor (C := cSV) (o := 0) trivial)

/-- **`policing_mass_surveillance` applies**: in model SV, under G3, the search list `{1, 2}` holds one offender in
each state in which the office holder 0 is good, a find is worth `h = 1` and a search costs `c = 1`, so the honest
use is `1 − 2 = −1`, as the model has it. -/
theorem policing_mass_surveillance_nonvacuous :
    ∃ (W : World) (C : Contract W) (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ)
      (hon : C.State → ℝ) (lo hi : ℝ) (Srch : Finset W.Being) (h c : ℝ), BadMinority C ∧
      C.Exception lS lR o G A hon ∧ C.Banded lS lR lo hi ∧ lo < hi ∧ 0 ≤ A ∧ (∀ b ∈ Srch, W.actor b) ∧
      Srch.Nonempty ∧ 0 ≤ h ∧ 0 < c ∧ h ≤ c ∧
      (∀ s, ¬ C.bad s o → hon s = h * C.badCount Srch s - c * Srch.card) ∧ lR ∈ C.feasible := by
  refine ⟨_, cSV, true, false, 0, univ, 3, Policing.Models.honSV, -1, 0, {1, 2}, 1, 1,
    Worlds.mk3_badMinority _ _ _, cSV_exception, cSV_banded, by norm_num, by norm_num, fun _ _ => trivial,
    ⟨1, by simp⟩, zero_le_one, one_pos, le_rfl, fun s hs => ?_, Set.mem_univ _⟩
  have h0 : s.1 ≠ 0 := fun h => hs h.symm
  rcases s with ⟨j, u⟩
  fin_cases j
  · exact absurd rfl h0
  all_goals
    simp [Policing.Models.honSV, Contract.badCount, Worlds.badJ,
      Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide)]
    norm_num

/-- **`curtailment_stands` applies**: in the joint model, the good law keeps every being at welfare 1, and under
the bad law the being of generation 0 (another being than the holder 1) falls to 0. -/
theorem curtailment_stands_nonvacuous :
    ∃ (W : World) (C : Contract W) (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) (t : ℝ),
      (∀ s c, t ≤ C.welfare l s c) ∧ ∃ s c, (c ≠ b ∨ ¬ compt s b) ∧ C.welfare l' s c < t :=
  ⟨_, Joint.contract, fun _ _ => True, true, false, 1, 1, fun s c => (Joint.welfare_true s c).ge,
    0, 0, Or.inl (by decide), by rw [Joint.welfare_false_zero]; norm_num⟩

/-- **`ban_not_derived_G3` applies**: a three-person model of Lex.Worlds (one person bad in each state, so G3), an
actor, and an abuse `A = 1` no larger than the gain `h = 1`. -/
theorem ban_not_derived_G3_nonvacuous :
    ∃ (W : World) (C : Contract W) (o : W.Being) (h A : ℝ), BadMinority C ∧ W.actor o ∧ 0 ≤ h ∧ 0 < A ∧ A ≤ h :=
  ⟨_, cSV, 0, 1, 1, Worlds.mk3_badMinority _ _ _, trivial, zero_le_one, one_pos, le_rfl⟩

/-- **`order_three_rules_bind` applies**: in the joint model of `Lex.Joint` (`Joint.premisesV8_consistent`), the
justified law is in the order with all three priority rules, and it meets the paternalism rules, permits no torture and
kills no innocent; laws that break each rule are feasible there. -/
theorem order_three_rules_bind_nonvacuous :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (t : ℝ)
      (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (permits kills : C.Law → Prop) (l : C.Law),
      l ∈ C.OrderL I t (C.TRules I.toLiberties bySurrender irreversible permits kills) ∧
      (∃ l' ∈ C.feasible, l' ∈ C.PaternalismRules I.toLiberties bySurrender irreversible ∧ ¬ permits l' ∧
        ¬ kills l') ∧ (∃ l' ∈ C.feasible, permits l') ∧ (∃ l' ∈ C.feasible, kills l') := by
  obtain ⟨W, C, I, l, _, permits, kills, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hJ, _, _, _, _, hO, _,
    hp, hk, hall, -⟩ := Joint.premisesV8_consistent
  exact ⟨W, C, I, 2, _, _, permits, kills, l, hO, ⟨l, hJ.1, hall l hO⟩, hp, hk⟩

/-- **`sanctions_fund_split` applies**, degenerately: the victims' fund of the joint model (`Joint.V4.fund`) with
the same law on both sides. No model in the development splits a fund between two different laws. -/
theorem sanctions_fund_split_nonvacuous :
    ∃ (W : World) (C : Contract W) (K : Fund C) (l l' : C.Law) (v : W.Being), l ∈ C.feasible ∧
      l' ∈ C.feasible ∧ (∀ s b, b ≠ v → K.base l s b = K.base l' s b) ∧
      (∀ s b, b ≠ v → K.payout l s b = K.payout l' s b) ∧ (∀ s b, K.levy l s b = K.levy l' s b) ∧
      ∀ s, C.welfare l s v = C.welfare l' s v :=
  ⟨_, Joint.V3.contractV, Joint.V4.fund, Joint.V3.lStar, Joint.V3.lStar, (0, false), Set.mem_univ _,
    Set.mem_univ _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- **`costbenefit_separated` applies**: Lex.CostBenefit's discounting model (`CostBenefit.Models.disc_separated`):
every being's welfare under the two laws is separated by the threshold 2. -/
theorem costbenefit_separated_nonvacuous :
    ∃ (W : World) (C : Contract W) (t : ℝ) (l l' : C.Law), ∀ b, Courts.Separated C t l' l b :=
  ⟨_, CostBenefit.Models.discC, 2, true, false, CostBenefit.Models.disc_separated⟩

/-- **`policing_warrant` applies**: the joint model with one common controller (`Joint.V8.instC`): the justified law,
the premise of checks and balances read with common control, and a coercive act. -/
theorem policing_warrant_nonvacuous :
    ∃ (W : World) (C : Contract W) (holder : C.Office → W.Being) (K : Control C) (l : C.Law) (a : C.Act),
      C.Justified l ∧ Checks.CheckPremiseC C holder K ∧ C.coercive a :=
  ⟨_, Joint.V3.contractV, Joint.V8.instC.holder, Joint.V8.instC.toControl, Joint.V3.lStar, (), Joint.V3.justified_star,
    Joint.V8.premisesV3C.checks, trivial⟩

/-- **`insurance_mandate` applies**: Lex.Insurance's model M1 (`Insurance.Models.m1_pool_rated`): the mandatory
community-rated policy pools the rated market at 6, and the high risk 0 gets 4 < 6 under rating. -/
theorem insurance_mandate_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lA lM : C.Law) (v : ℝ) (s₀ : C.State) (b₀ : W.Being),
      C.Pool G lA lM v ∧ b₀ ∈ G ∧ C.welfare lA s₀ b₀ < v ∧ lM ∈ C.feasible :=
  ⟨_, Insurance.Models.c1, univ, .rated, .mand, 6, 0, 0, Insurance.Models.m1_pool_rated, mem_univ _,
    by show Insurance.Models.w1 .rated 0 0 < 6; norm_num [Insurance.Models.w1], Set.mem_univ _⟩

/-- **`litigation_fees` applies**: Lex.Litigation's selection model with transfers (`Litigation.Models.selects_world`):
one case of social value 1 (`Δ = 1`, no costs), a plaintiff who expects no judgment (`J = 0`, fee 0) and so does not
sue, a law that acts by the best rule, transfers within the group. -/
theorem litigation_fees_nonvacuous :
    ∃ (W : World) (C : Contract W) (ι : Type) (G : Finset W.Being) (I : Finset ι) (w : ι → ℝ) (κ : C.State → ℝ)
      (J Δ cp cd cs : ι → ℝ) (τ : ℝ) (l l' : C.Law) (_ : Nonempty C.State) (i₀ : ι),
      C.Selects G I w (fun i => Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) κ l (Litigation.suesWith J cp τ) ∧
      C.Selects G I w (fun i => Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) κ l'
        (Selection.best fun i => Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) ∧
      (∀ i ∈ I, 0 ≤ w i) ∧ (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) ∧ i₀ ∈ I ∧ 0 < w i₀ ∧
      Selection.Mismatch (fun i => Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) (Litigation.suesWith J cp τ) i₀ ∧
      C.Transfers G ∧ l' ∈ C.feasible := by
  have ev : (fun _ : Unit => Litigation.socialValue 1 0 0 0) = Litigation.Models.one := by
    funext; simp [Litigation.socialValue, Litigation.Models.one]
  have es : Litigation.suesWith (fun _ : Unit => (0 : ℝ)) (fun _ => 0) 0 = fun _ => false := by
    funext; simp [Litigation.suesWith]
  obtain ⟨hT, h0, h1, -⟩ := Litigation.Models.selects_world
  refine ⟨_, Litigation.Models.seTM, Unit, {0, 1}, univ, Litigation.Models.one, fun _ => 0, fun _ => 0,
    fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, 0, (false, fun _ _ => 0), (true, fun _ _ => 0),
    ⟨((0 : Fin 3), (0 : Fin 2))⟩, (), ?_⟩
  rw [ev, es]
  refine ⟨h0, h1, fun _ _ => by norm_num [Litigation.Models.one], fun s b hb => ?_, mem_univ _,
    by norm_num [Litigation.Models.one], Or.inr ⟨rfl, by norm_num [Litigation.Models.one]⟩, hT, Set.mem_univ _⟩
  show Litigation.Models.seTW _ s b ≤ Litigation.Models.seTW _ s b
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  simp [Litigation.Models.seTW, Litigation.Models.seW, hb.1, hb.2]

/-- **`hidden_ability` applies**: Lex.DoubleDistortion's tax economy (`DoubleDistortion.Models.ksC`, its
`TaxRule` read as the hidden-ability premise): under the regime `R₀` with the redistributive rule each type gets 5/4,
and the admissible regime that replaces the rule by the efficient one with a grant gives each 5/4 + 1/8. -/
theorem hidden_ability_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (Θ A : Type) (ty : W.Being → Θ) (u : Θ → A → ℝ)
      (Adm : Set A) (alloc : C.Law → A) (_ : Nonempty C.State) (l : C.Law) (a : A),
      HiddenAbility C G ty u Adm alloc ∧ a ∈ Adm ∧ (∀ b ∈ G, u (ty b) (alloc l) ≤ u (ty b) a) ∧
      ∃ b ∈ G, u (ty b) (alloc l) < u (ty b) a := by
  open DoubleDistortion DoubleDistortion.Models in
  have hR : ksReplace (fun _ : Bool => (1 : ℝ)) R₀ bE ∈
      {R : Regime Bool | R.b ∈ ({bR, bE} : Set (ℝ → ℝ)) ∧ SelfSelects vM {1, 2} R ∧ Budget (fun _ => 1) 0 R} :=
    ⟨Or.inr rfl, selfSelects_ksReplace _ _ R₀_selfSelects,
      budget_ksReplace _ (by norm_num [Fintype.sum_bool]) R₀_budget⟩
  open DoubleDistortion DoubleDistortion.Models in
  refine ⟨_, ksC, {0, 1}, Bool, Regime Bool, tyM, fun θ R => util vM R θ (R.y θ), _, ksP.regime,
    ⟨(0 : Fin 3)⟩, R₀, _, ksP.toHidden, hR, fun b _ => ?_, ⟨0, by simp, ?_⟩⟩
  · show DoubleDistortion.util DoubleDistortion.Models.vM DoubleDistortion.Models.R₀ _
      (DoubleDistortion.Models.R₀.y _) ≤ DoubleDistortion.util DoubleDistortion.Models.vM _ _ _
    rw [DoubleDistortion.Models.ks_instance.1, DoubleDistortion.Models.ks_instance.2]; norm_num
  · show DoubleDistortion.util DoubleDistortion.Models.vM DoubleDistortion.Models.R₀ _
      (DoubleDistortion.Models.R₀.y _) < DoubleDistortion.util DoubleDistortion.Models.vM _ _ _
    rw [DoubleDistortion.Models.ks_instance.1, DoubleDistortion.Models.ks_instance.2]; norm_num

/-- **`animals_cruelty_step0` applies**: Lex.Animals' model M1 with the dolphin's chance `α = 1/2`
(`Animals.M.thing_model`): the law that treats the dolphin 3 as a being relieves it of the thing law's suffering. -/
theorem animals_cruelty_step0_nonvacuous :
    ∃ (W : World) (C : Contract W) (lP lB : C.Law) (a : W.Being), W.kind a = .animal ∧ C.Relieves lB lP a :=
  ⟨_, Animals.M.m1 (1 / 2) (by norm_num) (by norm_num), false, true, 3, rfl,
    (Animals.M.thing_model (1 / 2) (by norm_num) (by norm_num)).2.2.2.1⟩

/-- **`relief_step0` applies**: in the same model the being law is justified and protects ex ante, so some justified
law protects ex ante, and the being law relieves the dolphin of the thing law. -/
theorem relief_step0_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (a : W.Being), W.kind a = .animal ∧ C.Relieves l' l a ∧
      ∃ l₀, C.Justified l₀ ∧ C.ProtectsExAnte l₀ := by
  have h := Animals.M.thing_model (1 / 2) (by norm_num) (by norm_num)
  exact ⟨_, Animals.M.m1 (1 / 2) (by norm_num) (by norm_num), false, true, 3, rfl, h.2.2.2.1, true, h.2.1,
    h.2.2.2.2.2.1⟩

/-- **`open_listed_animal_lower` applies**: the open world read off the joint model (`OpenWorld.ofCore`, as in
`Joint.V5.openWorld`) lists the dolphin `(0, true)` as an animal and the individual `(0, false)` as a human. -/
theorem open_listed_animal_lower_nonvacuous :
    ∃ (K : Type) (O : OpenWorld K) (a h : O.Being), O.listed (O.kind a) = some .animal ∧
      O.listed (O.kind h) = some .human :=
  ⟨Kind, OpenWorld.ofCore Joint.V3.contractV Joint.V5.kind_zero, (0, true), (0, false),
    (OpenWorld.ofCore_listed Joint.V3.contractV Joint.V5.kind_zero (0, true)).1,
    (OpenWorld.ofCore_listed Joint.V3.contractV Joint.V5.kind_zero (0, false)).1⟩

/-- **`open_unlisted_by_class` applies**: in the same open world the individual `(0, false)` is a person. -/
theorem open_unlisted_by_class_nonvacuous : ∃ (K : Type) (O : OpenWorld K) (h : O.Being), O.person h :=
  ⟨Kind, OpenWorld.ofCore Joint.V3.contractV Joint.V5.kind_zero, (0, false), Joint.V5.openWorld.2.2.2⟩

/-- **`freedom_step_rule` applies**: Lex.Polities' model M1 (`Polities.Models.m1_results`): the law `false` passes the
strict ex ante weighing of freedom. -/
theorem freedom_step_rule_nonvacuous :
    ∃ (W : World) (C : Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
      (l : C.Law), C.WeighedFreedomStrict compt lift l :=
  ⟨_, Polities.Models.cM 1, _, _, false, Polities.Models.m1_results.1⟩

/-- **`review_fallible_veto` applies**: Lex.Representation's model A (`Representation.Models.contractA`, `w = 5/2`):
a being without a vote, a state in which the trustee 1 is good, majority rule implemented, and the checked veto as a
review that never errs (`ReviewedShape.of_checked`). Degenerate in one respect: the court never errs there. -/
theorem review_fallible_veto_nonvacuous :
    ∃ (W : World) (C : Contract W) (P : W.Being → Prop) (τ : W.Being) (err : C.State → Prop)
      (p : Representation.Params) (lM lR : C.Law), (∃ b, ¬ P b) ∧ (∃ s, ¬ C.bad s τ ∧ ¬ err s) ∧
      Representation.Implements C P τ p .majority lM ∧ Representation.ReviewedShape C P τ err p lR :=
  ⟨_, Representation.Models.contractA (5 / 2) (by norm_num), _, 1, fun _ => False, _, .majority, .checkedVeto,
    Representation.Models.notVoterA, ⟨0, fun h => absurd ((Representation.Models.badA 0).1 h) (by decide), id⟩,
    Representation.Models.implementsA .majority,
    Representation.ReviewedShape.of_checked (Representation.Models.implementsA .checkedVeto)⟩

/-- **`employment_minimum_wage` applies**: Lex.Employment's model MT (`Employment.Models.cT`): marginal revenue
product `4 − L`, supply `L` (`a = 0`, `b = c = 1`, `p = 4`), the market clears at `Ls = 2`; a minimum wage of 3 cuts
employment to `Ld = 1`; surpluses 4 and 3; transfers within the whole population. -/
theorem employment_minimum_wage_nonvacuous :
    ∃ (W : World) (C : Contract W) (_ : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lF lW : C.Law)
      (a b c p Ls Ld m : ℝ), C.Transfers G ∧ lF ∈ C.feasible ∧
      C.Surplus G k0 lW ((p - a) * Ld - (b + c) * Ld ^ 2 / 2) ∧
      C.Surplus G k0 lF ((p - a) * Ls - (b + c) * Ls ^ 2 / 2) ∧
      (∀ s x, x ∉ G → C.welfare lW s x ≤ C.welfare lF s x) ∧ 0 < b ∧ 0 < c ∧ p - c * Ls = a + b * Ls ∧
      a + b * Ls < m ∧ p - c * Ld = m := by
  have hfree : ((Employment.Models.LM.free, (0 : Worlds.Kinds.Tr)) : Employment.Models.cT.Law) ∈
      Employment.Models.cT.feasible := ⟨Set.mem_univ _, fun s => by simp⟩
  have hW := Employment.Models.cT_surplus .minWage 0 (fun s => by simp)
  have hF := Employment.Models.cT_surplus .free 0 (fun s => by simp)
  have e1 : ∑ b, Employment.Models.wM .minWage 0 b = (4 - 0) * 1 - (1 + 1) * (1 : ℝ) ^ 2 / 2 := by
    norm_num [Employment.Models.wM, Fin.sum_univ_three]
  have e2 : ∑ b, Employment.Models.wM .free 0 b = (4 - 0) * 2 - (1 + 1) * (2 : ℝ) ^ 2 / 2 := by
    norm_num [Employment.Models.wM, Fin.sum_univ_three]
  rw [e1] at hW
  rw [e2] at hF
  exact ⟨_, Employment.Models.cT, inferInstance, univ, fun _ => 0, (.free, 0), (.minWage, 0), 0, 1, 1, 4, 2, 1, 3,
    Employment.Models.cT_results.1, hfree, hW, hF, fun _ x hx => absurd (mem_univ x) hx, one_pos, one_pos,
    by norm_num, by norm_num, by norm_num⟩

/-- **`contractsII_third_party` applies**: Lex.ContractsII's model V1 (`ContractsII.Models.votes_model`): the bad
buyer 0 buys the vote of 1 and passes a measure that harms the third voter 2; buyer and seller weigh alike, and the
void law is feasible. -/
theorem contractsII_third_party_nonvacuous :
    ∃ (W : World) (C : Contract W) (x y z k : W.Being) (lT lV : C.Law), ContractsII.ThirdPartyHarm C x y z k lT lV ∧
      x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ C.chance x = C.chance y ∧ W.actor k ∧ lV ∈ C.feasible :=
  ⟨_, ContractsII.Models.cV, 0, 1, 2, 0, true, false, ContractsII.Models.votes_model.1, by decide, by decide,
    by decide, rfl, trivial, Set.mem_univ _⟩

/-- In the joint model the being of generation 0 expects 2 under the good law and 0 under the bad law. -/
theorem joint_expWelfare_zero (l : Bool) : Joint.contract.expWelfare l 0 = if l then 2 else 0 := by
  unfold Contract.expWelfare
  rw [show Joint.contract.states = univ from rfl, Fin.sum_univ_two]
  cases l
  · simp [Joint.sufferingJ]
  · simp [Joint.sufferingJ]; norm_num

/-- **`organs_wmaj_margin` applies**: in the joint model, the one voter (generation 0) ranks the two laws by its
expected welfare (2 against 0), a strict ranking. -/
theorem organs_wmaj_margin_nonvacuous :
    ∃ (W : World) (C : Contract W) (V : Finset W.Being) (P : WeightedVoting.Profile V C.Law),
      ∀ (i : V) (x y : C.Law), (P i).rel x y ↔ C.expWelfare y i.1 < C.expWelfare x i.1 := by
  refine ⟨_, Joint.contract, {0}, fun i => ⟨fun x y => Joint.contract.expWelfare y i.1 <
      Joint.contract.expWelfare x i.1, fun a => lt_irrefl _, fun h1 h2 => h2.trans h1, fun {a b} hab => ?_⟩,
    fun _ _ _ => Iff.rfl⟩
  obtain ⟨i, hi⟩ := i
  rw [Finset.mem_singleton] at hi
  subst hi
  simp only [joint_expWelfare_zero]
  cases a <;> cases b <;> simp_all

/-- **`organs_second_chamber` applies**: Lex.Organs' bicameral model A with `H = L = 1`, `d = 1`
(`Organs.Models.chamberA`): a bad bill and a blocked good bill cost the two citizens alike, the second reading delays,
and both chambers are held by actors. -/
theorem organs_second_chamber_nonvacuous :
    ∃ (W : World) (C : Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Chamber C holder l l'),
      W.actor (holder R.acting) ∧ W.actor (holder R.checking) ∧ R.harmMass = R.lostMass ∧ 0 < R.delayMass := by
  refine ⟨_, Organs.Models.bicam 1 1 1 zero_le_one zero_le_one zero_le_one, Organs.Models.holderB, false, true,
    Organs.Models.chamberA 1 1 1 zero_le_one zero_le_one zero_le_one, trivial, trivial, ?_, ?_⟩
  · simp [Checks.Remedy.harmMass, Checks.Chamber.lostMass, Organs.Models.chamberA]
  · simp [Checks.Chamber.delayMass, Organs.Models.chamberA]

/-- **`later_losses_outweigh` applies**: Lex.SocialInsurance's model P2 (`SocialInsurance.GenModels.p2_results`):
pay-as-you-go gives the first generation 1 more and costs every later generation's member `later n` a half in each
of three states (a loss of 3/2 per generation), and nobody outside the first generation gains. -/
theorem later_losses_outweigh_nonvacuous :
    ∃ (W : World) (C : Contract W) (G0 : Finset W.Being) (l l' : C.Law) (δ : ℝ) (g : ℕ → W.Being), 0 < δ ∧
      (∀ s b, b ∉ G0 → C.welfare l s b ≤ C.welfare l' s b) ∧ Function.Injective g ∧ (∀ n, g n ∉ G0) ∧
      (∀ n, W.gen (g n) ≤ n + 1) ∧
      ∀ n, δ ≤ ∑ s ∈ C.states, C.prob s * C.chance (g n) * (C.welfare l' s (g n) - C.welfare l s (g n)) := by
  open SocialInsurance.GenModels in
  have hrest : ∀ s b, b ∉ Worlds.Gens.firstGen → cP2.welfare .payg s b ≤ cP2.welfare .funded s b := fun s b hb => by
    show wP2 .payg s b ≤ wP2 .funded s b
    have : b.1 ≠ 0 := fun h => hb (Worlds.Gens.mem_firstGen.2 h)
    simp only [wP2, this, ite_false]
    norm_num
  open SocialInsurance.GenModels in
  have hloss : ∀ n, (3 / 2 : ℝ) ≤ ∑ s ∈ cP2.states, cP2.prob s * cP2.chance (Worlds.Gens.later n) *
      (cP2.welfare .funded s (Worlds.Gens.later n) - cP2.welfare .payg s (Worlds.Gens.later n)) := fun n => by
    show (3 / 2 : ℝ) ≤ ∑ s : Fin 3, (1 : ℝ) * 1 * (wP2 .funded s (Worlds.Gens.later n) - wP2 .payg s (Worlds.Gens.later n))
    simp [wP2, Worlds.Gens.later]
    norm_num
  open SocialInsurance.GenModels in
  exact ⟨_, cP2, Worlds.Gens.firstGen, .payg, .funded, 3 / 2, Worlds.Gens.later, by norm_num, hrest, Worlds.Gens.later_injective, Worlds.Gens.later_not_first,
    fun _ => le_rfl, hloss⟩

/-! ### The order of decision with the priority rules, in the torture model

Lex.PersonalRights' abuse model (`PersonalRights.Models.tM 4`): the standard `true` lets the official 0 torture, the
rule `false` does not, and the rule is derived (superior for every chooser). Every liberty is free there, so every law
meets the paternalism rules. With institutions added (one office held by 0, one level, every being its own
controller), the hypotheses of the order theorems hold with a law that permits torture (and, read as a killing, a law
that kills), each dominated by the rule. -/

/-- The abuse model. -/
noncomputable abbrev cT4 : Contract (Worlds.humans 4) := PersonalRights.Models.tM 4 (by norm_num)

/-- Institutions for the abuse model. -/
noncomputable def instT4 : Institutions cT4 where
  lift l _ _ := l
  isLift := ⟨fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
  competent _ _ := True
  holder _ := 0
  holder_actor _ := trivial
  move l _ _ := l
  move_assigned _ _ _ := rfl
  can _ _ := True
  seat _ := .earth
  Ann := Unit
  ann _ := ()
  owner _ := 0
  owner_member e := e.elim

/-- Every law of the abuse model meets the paternalism rules. -/
theorem cT4_pat (l : Bool) :
    l ∈ cT4.PaternalismRules instT4.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) :=
  Contract.mem_paternalismRules_of_free _ fun _ _ => trivial

/-- Every law of the abuse model is in the base of the paternalism rules. -/
theorem cT4_base1 (l : Bool) :
    l ∈ cT4.ruleBase [cT4.PaternalismRules instT4.toLiberties (fun _ _ _ => False) (fun _ _ _ => False)] :=
  ⟨Set.mem_univ _, Or.inl (cT4_pat l)⟩

/-- The rule `false` is in the base of the paternalism rules and the rule against torture, torture read as `true`. -/
theorem cT4_base2 :
    false ∈ cT4.ruleBase (cT4.TRulesV4 instT4.toLiberties (fun _ _ _ => False) (fun _ _ _ => False)
      (fun l => l = true)) :=
  ⟨cT4_base1 false, Or.inl (by simp [Contract.TortureRule])⟩

/-- The exception data of the abuse model, with `q = 1/3`, `e = 0`, `S = 6`, `D = 3` (`k = 1` where a factor is
asked). -/
theorem cT4_exception :
    cT4.Exception true false 0 univ 4 PersonalRights.Models.honT ∧ cT4.Banded true false (-3) 0 ∧ (-3 : ℝ) < 0 ∧
      cT4.honestTotal 0 PersonalRights.Models.honT ≤
        (cT4.mass - cT4.pBad 0) * PersonalRights.useGain (1 / 3) 0 (1 * 6) 3 ∧
      0 ≤ PersonalRights.useGain (1 / 3) 0 (1 * 6) 3 ∧ (0 : ℝ) < 4 ∧
      PersonalRights.tortureBound (1 / 3) 0 (1 * 6) 3 4 < cT4.pBad 0 / cT4.mass := by
  refine ⟨PersonalRights.Models.tE 4 (by norm_num), PersonalRights.Models.tBanded4, by norm_num, ?_,
    by norm_num [PersonalRights.useGain], by norm_num, ?_⟩
  · rw [PersonalRights.Models.tM_honest, Worlds.OneBad.mk_pBad, Worlds.OneBad.mk_mass]
    all_goals norm_num [PersonalRights.useGain]
  · rw [Worlds.OneBad.mk_pBad, Worlds.OneBad.mk_mass]
    all_goals norm_num [PersonalRights.tortureBound, PersonalRights.useGain]

/-- **`personal_torture_order` applies**: in the abuse model the law that permits torture is in the base of the
paternalism rules, and the rule, which does not, beats it by the exception's bound. -/
theorem personal_torture_order_nonvacuous :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (_ : ℝ)
      (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (permits : C.Law → Prop),
      (∃ lS ∈ C.ruleBase [C.PaternalismRules I.toLiberties bySurrender irreversible], permits lS) ∧
      ∀ lS ∈ C.ruleBase [C.PaternalismRules I.toLiberties bySurrender irreversible], permits lS →
        ∃ lR ∈ C.ruleBase [C.PaternalismRules I.toLiberties bySurrender irreversible], ¬ permits lR ∧
          ∃ (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ) (lo hi q e S D : ℝ),
            C.Exception lS lR o G A hon ∧ C.Banded lS lR lo hi ∧ lo < hi ∧
            C.honestTotal o hon ≤ (C.mass - C.pBad o) * PersonalRights.useGain q e S D ∧
            0 ≤ PersonalRights.useGain q e S D ∧ 0 < A ∧ PersonalRights.tortureBound q e S D A < C.pBad o / C.mass := by
  refine ⟨_, cT4, instT4, 2, fun _ _ _ => False, fun _ _ _ => False, fun l => l = true, ⟨true, cT4_base1 true, rfl⟩,
    fun lS _ hp => ?_⟩
  subst hp
  exact ⟨false, cT4_base1 false, by simp, 0, univ, 4, _, -3, 0, 1 / 3, 0, 1 * 6, 3, cT4_exception⟩

/-- **`defences_sacrifice_order` applies**: in the abuse model, reading the torture as a killing (`kills = true`) and
permitting nothing, the killing law is in the base and the rule against it beats it by the exception's bound. -/
theorem defences_sacrifice_order_nonvacuous :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (_ : ℝ)
      (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (permits kills : C.Law → Prop),
      (∃ lS ∈ C.ruleBase (C.TRulesV4 I.toLiberties bySurrender irreversible permits), kills lS) ∧
      ∀ lS ∈ C.ruleBase (C.TRulesV4 I.toLiberties bySurrender irreversible permits), kills lS →
        ∃ lR ∈ C.ruleBase (C.TRulesV4 I.toLiberties bySurrender irreversible permits), ¬ kills lR ∧
          ∃ (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ) (lo hi q e k S D : ℝ),
            C.Exception lS lR o G A hon ∧ C.Banded lS lR lo hi ∧ lo < hi ∧
            C.honestTotal o hon ≤ (C.mass - C.pBad o) * PersonalRights.useGain q e (k * S) D ∧
            0 ≤ PersonalRights.useGain q e (k * S) D ∧ 0 < A ∧
            PersonalRights.tortureBound q e (k * S) D A < C.pBad o / C.mass := by
  have hb : ∀ l, l ∈ cT4.ruleBase (cT4.TRulesV4 instT4.toLiberties (fun _ _ _ => False) (fun _ _ _ => False)
      (fun _ => False)) := fun l => ⟨cT4_base1 l, Or.inl (by simp [Contract.TortureRule])⟩
  refine ⟨_, cT4, instT4, 2, fun _ _ _ => False, fun _ _ _ => False, fun _ => False, fun l => l = true,
    ⟨true, hb true, rfl⟩, fun lS _ hk => ?_⟩
  subst hk
  exact ⟨false, hb false, by simp, 0, univ, 4, _, -3, 0, 1 / 3, 0, 1, 6, 3, cT4_exception⟩

/-- **`order_sacrifice_dominated` applies**: in the abuse model, the torture read as a killing, the killing law (in
the base of the paternalism rules and the rule against torture, which permits nothing here) is beaten by the rule
(`PersonalRights.Models.abuse_rule_superior`). -/
theorem order_sacrifice_dominated_nonvacuous :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (_ : ℝ)
      (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (permits kills : C.Law → Prop),
      (∃ l ∈ C.ruleBase (C.TRulesV4 I.toLiberties bySurrender irreversible permits), kills l) ∧
      ∀ l ∈ C.ruleBase (C.TRulesV4 I.toLiberties bySurrender irreversible permits), kills l →
        ∃ l' ∈ C.ruleBase (C.TRulesV4 I.toLiberties bySurrender irreversible permits), ¬ kills l' ∧
          C.Superior l' l := by
  have hb : ∀ l, l ∈ cT4.ruleBase (cT4.TRulesV4 instT4.toLiberties (fun _ _ _ => False) (fun _ _ _ => False)
      (fun _ => False)) := fun l => ⟨cT4_base1 l, Or.inl (by simp [Contract.TortureRule])⟩
  refine ⟨_, cT4, instT4, 2, fun _ _ _ => False, fun _ _ _ => False, fun _ => False, fun l => l = true,
    ⟨true, hb true, rfl⟩, fun l _ hk => ?_⟩
  subst hk
  exact ⟨false, hb false, by simp, PersonalRights.Models.abuse_rule_superior⟩

/-- **`order_three_rules_dominated` applies**: in the abuse model, torture permitted by `true` and beaten by the
rule; the killing (read as the same law) is then already excluded by the rule against torture, so the second
hypothesis holds without a killing law in its base. -/
theorem order_three_rules_dominated_nonvacuous :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (_ : ℝ)
      (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (permits kills : C.Law → Prop),
      (∃ l ∈ C.ruleBase [C.PaternalismRules I.toLiberties bySurrender irreversible], permits l) ∧
      (∀ l ∈ C.ruleBase [C.PaternalismRules I.toLiberties bySurrender irreversible], permits l →
        ∃ l' ∈ C.ruleBase [C.PaternalismRules I.toLiberties bySurrender irreversible], ¬ permits l' ∧
          C.Superior l' l) ∧
      ∀ l ∈ C.ruleBase (C.TRulesV4 I.toLiberties bySurrender irreversible permits), kills l →
        ∃ l' ∈ C.ruleBase (C.TRulesV4 I.toLiberties bySurrender irreversible permits), ¬ kills l' ∧
          C.Superior l' l := by
  refine ⟨_, cT4, instT4, 2, fun _ _ _ => False, fun _ _ _ => False, fun l => l = true, fun l => l = true,
    ⟨true, cT4_base1 true, rfl⟩, fun l _ hp => ?_, fun l hl hk => ?_⟩
  · subst hp
    exact ⟨false, cT4_base1 false, by simp, PersonalRights.Models.abuse_rule_superior⟩
  · rcases hl.2 with h | h
    · exact absurd hk h
    · exact absurd (by simp : ¬ (false = true)) (h false (cT4_base1 false))

/-! ### Immunity for votes, and no shield from the criminal law, in one model

Three individuals: `0` holds the executive and a seat, `1` the seat that checks it, `2` is a citizen; one bad actor
per state. Law `0`: no immunity; law `1`: immunity for votes only; law `2`: immunity from the criminal law too. In
state `0` the executive `0` is bad: without immunity the member `1` approves its act (it would be punished for a
veto), which costs the citizen 1; with immunity for votes it vetoes; shielded from the criminal law, `0` commits a
crime that costs the citizen 1. Action `true` is a veto for `1` and the crime for `0`. -/

/-- Conduct in the combined immunity model. -/
def voAct (l s b : Fin 3) : Bool := (l = 1 && s = 0 && b = 1) || (l = 2 && s = 0 && b = 0)

/-- Suffering in the combined immunity model. -/
def voσ (l s b : Fin 3) : ℝ := if l ≠ 1 ∧ s = 0 ∧ b = 2 then 1 else 0

/-- The sufferings are not negative. -/
theorem voσ_nonneg (l s b : Fin 3) : 0 ≤ voσ l s b := by
  unfold voσ; split_ifs <;> norm_num

/-- The combined immunity model. -/
noncomputable abbrev voC : Contract (Worlds.humans 3) :=
  Worlds.Free.mk (by norm_num) (Fin 3) Bool voσ voσ_nonneg voAct

/-- `Threatened` in the combined model, between no immunity and immunity for votes. -/
noncomputable def voThreat : Organs.Threatened voC 0 1 where
  member := 1
  exec := 0
  member_actor := trivial
  member_selfish _ := trivial
  veto := true
  approve := false
  veto_ne := fun h => Bool.noConfusion h
  twoN s := by cases h : voAct 0 s 1 <;> simp_all
  twoI s := by cases h : voAct 1 s 1 <;> simp_all
  harm b := if b = 2 then 1 else 0
  harm_nonneg b := by dsimp only; split_ifs <;> norm_num
  punish := 1
  punish_nonneg := zero_le_one
  base _ _ := 0
  welfare_N s b := by
    show -voσ 0 s b = _
    fin_cases s <;> fin_cases b <;> simp [voσ, voAct, Worlds.oneBad]
  welfare_I s b := by
    show -voσ 1 s b = _
    fin_cases s <;> fin_cases b <;> simp [voσ, voAct, Worlds.oneBad]
  threat s _ := by
    show Worlds.Free.pay voσ voAct 0 s 1 true < Worlds.Free.pay voσ voAct 0 s 1 false
    simp [Worlds.Free.pay, voAct]
  free s he _ := by
    have hs : s = 0 := he.symm
    subst hs
    show Worlds.Free.pay voσ voAct 1 0 1 false < Worlds.Free.pay voσ voAct 1 0 1 true
    simp [Worlds.Free.pay, voAct]

/-- `Shielded` in the combined model, between immunity for votes and immunity from the criminal law. -/
noncomputable def voShield : Organs.Shielded voC 1 2 where
  member := 0
  member_actor := trivial
  member_selfish _ := trivial
  crime := true
  abstain := false
  crime_ne := fun h => Bool.noConfusion h
  twoV s := by cases h : voAct 1 s 0 <;> simp_all
  harm b := if b = 2 then 1 else 0
  harm_nonneg b := by dsimp only; split_ifs <;> norm_num
  sanction := 1
  base _ _ := 0
  welfare_V s b := by
    show -voσ 1 s b = _
    fin_cases s <;> fin_cases b <;> simp [voσ, voAct]
  welfare_F s b := by
    show -voσ 2 s b = _
    fin_cases s <;> fin_cases b <;> simp [voσ, voAct]
  deter s := by
    show Worlds.Free.pay voσ voAct 1 s 0 true < Worlds.Free.pay voσ voAct 1 s 0 false
    simp [Worlds.Free.pay, voAct]

/-- **`organs_votes_only` applies**: in the combined immunity model the bad executive threatens the unprotected
member, and the shielded member is tempted to the crime; both harms are positive and immunity for votes is feasible.
-/
theorem organs_votes_only_nonvacuous :
    ∃ (W : World) (C : Contract W) (lN lI lF : C.Law) (R : Organs.Threatened C lN lI) (S : Organs.Shielded C lI lF),
      (∃ s b, C.bad s R.exec ∧ ¬ C.bad s R.member ∧ 0 < R.harm b) ∧
      (∃ s, C.payoffIf lF s S.member S.abstain < C.payoffIf lF s S.member S.crime ∧
        (C.act lF s S.member = S.crime ∨ C.act lF s S.member = S.abstain)) ∧
      (∃ b, 0 < S.harm b) ∧ lI ∈ C.feasible := by
  refine ⟨_, voC, 0, 1, 2, voThreat, voShield, ⟨0, 2, rfl, by simp [voThreat, Worlds.oneBad], by simp [voThreat]⟩,
    ⟨0, ?_, Or.inl ?_⟩, ⟨2, by simp [voShield]⟩, Set.mem_univ _⟩
  · show Worlds.Free.pay voσ voAct 2 0 0 false < Worlds.Free.pay voσ voAct 2 0 0 true
    simp [Worlds.Free.pay, voAct]
  · show voAct 2 0 0 = true
    rfl

end Lex.Witnesses
