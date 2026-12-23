import Lex.JointWitnessIII
import Lex.Unverifiable
import Lex.TortureSanction
import Lex.RankFree
import Lex.ConstFamiliesII
import Lex.APCommonFactor

open Finset Filter

namespace Lex.JointWitnessIV

open JointSociety JointWitnessII JointWitnessIII
open JointWitness (JL wJ)
open HumansOnly (AnimalConcern)
open JointAllII (InD envMax lFree envS_le_envMax welS_le_envMax ReachK reachK_self LawT baseT mapT baseT_mapT
  welT sufT envT useT welT_le_envMax sufT_nonneg useT_nonneg envT_nonneg envT_step DSet welS_D_eq KeepsD keepsD_of
  keepsD_right keepsD_measure keepsD_check keepsD_level keepsD_liberty welT_mapT DB inD_linS welS_le_star_D eq_of_DB
  sum_gen pAdd linS_ind)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

variable {lam : ℝ}

abbrev socWorldM : World := { socWorld with actor := fun _ => True }

noncomputable abbrev F₃ : Frame := { F₁ with W := socWorldM, ind_actor := fun _ => trivial }

noncomputable abbrev CLM (lam : ℝ) : Contract socWorldM := contractL lam F₃

theorem superiorM_iff (x y : LawT) : (CLM lam).Superior x y ↔ (CL lam).Superior x y := Iff.rfl
theorem justifiedM_iff (x : LawT) : (CLM lam).Justified x ↔ (CL lam).Justified x := Iff.rfl
theorem badM_iff (s : Fin 3) (b : ℕ × Fin 3) : (CLM lam).bad s b ↔ b.1 % 3 = s.val := by
  show True ∧ (linS b).1 % 3 = s.val ↔ _; simp [linS]

noncomputable def instM (lam : ℝ) : Institutions (CLM lam) :=
  { instT lam with
    holder_actor := fun _ => trivial
    isLift := ⟨(instT lam).isLift.frees, (instT lam).isLift.keeps⟩
    exact := fun l b x hx hf =>
      let e := (instT lam).exact l b x hx hf
      ⟨e.frees, e.free_else, e.holds_eq, e.checks_eq, e.needs_eq, e.assigned_eq, e.inForce_eq⟩
    feasible_of_exact := fun l b x hl hx l' hl' e => (instT lam).feasible_of_exact l b x hl hx l' hl'
      ⟨e.frees, e.free_else, e.holds_eq, e.checks_eq, e.needs_eq, e.assigned_eq, e.inForce_eq⟩ }

theorem alikeVM (lam : ℝ) : Contract.AlikeV (CLM lam) = Contract.AlikeV (CL lam) := by
  funext b b'
  exact propext ⟨fun ⟨h, hc, ⟨m⟩⟩ => ⟨h, hc, ⟨⟨m.γ, m.nonneg, m.left, m.right,
      fun l hl => (m.fwd l hl).imp fun _ k => ⟨k.1, k.2.holds, k.2.obs⟩,
      fun l hl => (m.bwd l hl).imp fun _ k => ⟨k.1, k.2.holds, k.2.obs⟩⟩⟩⟩,
    fun ⟨h, hc, ⟨m⟩⟩ => ⟨h, hc, ⟨⟨m.γ, m.nonneg, m.left, m.right,
      fun l hl => (m.fwd l hl).imp fun _ k => ⟨k.1, k.2.holds, k.2.obs⟩,
      fun l hl => (m.bwd l hl).imp fun _ k => ⟨k.1, k.2.holds, k.2.obs⟩⟩⟩⟩⟩

theorem stepFloorM (lam t : ℝ) (S : Set LawT) :
    Contract.stepFloor (CLM lam) (instM lam) t S = Contract.stepFloor (CL lam) (instT lam) t S := by
  unfold Contract.stepFloor Contract.stepRights
  rw [alikeVM]
  rfl

noncomputable def fundM (lam : ℝ) : Fund (CLM lam) := { fundT lam with }

noncomputable def recountM (lam : ℝ) : Population.Recount (CLM lam) (CL' lam) := { recountT lam with }

theorem badM_ind (s : Fin 3) (n : ℕ) : (CLM lam).bad s (n, 0) ↔ C₁.bad s (n, 0) := by
  show True ∧ _ ↔ ((0 : Fin 3) = 0 ∧ _); simp

theorem ownerS_mod (b : ℕ × Fin 3) : (ownerS (.inl b)).1 % 3 = b.1 % 3 := by
  simp only [ownerS]; split_ifs with h
  · subst h; rfl
  · rfl

theorem sum_one_state (n : ℕ) (P : Fin 3 → Prop) {_ : DecidablePred P} (hP : ∀ s : Fin 3, P s ↔ n % 3 = s.val) :
    ∑ s ∈ (CLM lam).states.filter P, (CLM lam).prob s = 1 := by
  rw [Finset.sum_filter, Finset.sum_eq_single (⟨n % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3)]
  · rw [if_pos ((hP _).2 rfl)]
  · intro t _ ht
    rw [if_neg]
    intro h
    exact ht (Fin.ext ((hP t).1 h).symm)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pBadM (b : ℕ × Fin 3) : (CLM lam).pBad b = 1 :=
  sum_one_state b.1 _ fun s => badM_iff s b

theorem badMinorityM : BadMinority (CLM lam) :=
  ⟨fun b _ => by
    rw [pBadM]
    show (2 : ℝ) * 1 < ∑ s : Fin 3, (1 : ℝ)
    simp; norm_num⟩

theorem controlTogetherM : Corporations.ControlTogether (CLM lam) (instM lam).toControl := fun s b b' h => by
  rw [badM_iff, badM_iff]
  rcases h with h | h
  · have h' : linS b = linS b' := h
    have : (linS b).1 = (linS b').1 := by rw [h']
    have e : b.1 % 3 = b'.1 % 3 := congrArg (· % 3) this
    rw [e]
  · have h' : ownerS (.inl b) = ownerS (.inl b') := h
    rw [← ownerS_mod b, h', ownerS_mod]

@[simp] theorem holderM_def (o : Fin 2) : (instM lam).holder o = (o.val, 0) := rfl

noncomputable def remM {x l' : LawT} (R : Checks.Remedy (CL lam) (instT lam).holder x l') :
    Checks.Remedy (CLM lam) (instM lam).holder x l' :=
  { R with
    welfare_eq := fun s b => by
      have h := R.welfare_eq s b
      simp only [badM_iff, badT_iff, holderT_def, holderM_def, true_and] at h ⊢
      exact h }

theorem prevM {x l' : LawT} (R : Checks.Remedy (CL lam) (instT lam).holder x l') (s : Fin 3) (b : ℕ × Fin 3) :
    (remM R).prevented s b = R.prevented s b := by
  have ea : (remM R).acting = R.acting := rfl
  have ec : (remM R).checking = R.checking := rfl
  have eh : (remM R).harm = R.harm := rfl
  have e : ∀ o : Fin 2, (CLM lam).bad s ((instM lam).holder o) ↔ (CL lam).bad s ((instT lam).holder o) := fun o => by
    simp only [badM_iff, badT_iff, holderT_def, holderM_def, true_and]
  unfold Checks.Remedy.prevented
  rw [ea, ec, eh]
  by_cases ha : (CL lam).bad s ((instT lam).holder R.acting) <;>
    by_cases hc : (CL lam).bad s ((instT lam).holder R.checking) <;> simp [ha, hc, e]

theorem worthM {x l' : LawT} (R : Checks.Remedy (CL lam) (instT lam).holder x l') (h : R.Worth) : (remM R).Worth := by
  unfold Checks.Remedy.Worth Checks.Remedy.gain Checks.Remedy.burden at *
  simp only [prevM]
  exact h

theorem progM {x l' : LawT} (R : Checks.Remedy (CL lam) (instT lam).holder x l') (h : R.Progressive) :
    (remM R).Progressive := by
  unfold Checks.Remedy.Progressive at *
  simp only [prevM]
  exact h

theorem premisesV3M : Derived.PremisesV3 (CLM lam) (instM lam) (.inl lStar) where
  equal_rights := ⟨fun r => Or.inl ⟨(nonRivalT (lam := lam) r).grant⟩⟩
  measures_matter := ⟨(measuresMatterT (lam := lam)).1⟩
  checks :=
    { holder_actor := fun _ => trivial
      office := fun x hf o hn => by
        obtain ⟨l', hl', R, h1, h2, h3, h4⟩ := (checkPremiseT (lam := lam)).office x hf o hn
        exact ⟨l', hl', remM R, h1, h2, worthM R h3, progM R h4⟩
      act := fun x hf a ha hn => by
        obtain ⟨l', hl', R, h1, h2, h3, h4⟩ := (checkPremiseT (lam := lam)).act x hf a ha hn
        exact ⟨l', hl', remM R, h1, h2, worthM R h3, progM R h4⟩ }
  reassign := ⟨(reassignT (lam := lam)).1, (reassignT (lam := lam)).2, (reassignT (lam := lam)).3,
    (reassignT (lam := lam)).4⟩
  devolution := ⟨(devolutionT (lam := lam)).1⟩
  unable := ⟨(unableT (lam := lam)).1⟩
  triage := ⟨fun l' h => (triageAtT (lam := lam)).1 l' { h with }, (triageAtT (lam := lam)).2,
    fun l' h => (triageAtT (lam := lam)).3 l' { h with }, (triageAtT (lam := lam)).4, (triageAtT (lam := lam)).5,
    (triageAtT (lam := lam)).6, (triageAtT (lam := lam)).7⟩
  sovereign := ⟨(sovereignT (lam := lam)).1⟩
  one_earth := ⟨(oneEarthGenT (lam := lam)).1, (oneEarthGenT (lam := lam)).2, (oneEarthGenT (lam := lam)).3,
    (oneEarthGenT (lam := lam)).4⟩
  environment := ⟨2, 2, 0, 1, 0, ⟨(presentEnvT (lam := lam)).1⟩, ⟨⟨(mattersEnoughT (lam := lam)).tangents.a_nonneg,
    (mattersEnoughT (lam := lam)).tangents.good_le, (mattersEnoughT (lam := lam)).tangents.regen_le⟩,
    (mattersEnoughT (lam := lam)).margin⟩, .inl lStar, star_feasibleT, floor_starT (lam := lam)⟩

noncomputable def ncM (lam : ℝ) : Population.NeverCreated (CLM lam) 3 := { ncT lam with }

set_option maxHeartbeats 4000000 in

theorem jointL_CLM (hlam : 1 < lam) : JointL socWorldM (CLM lam) lam := by
  refine ⟨(instM lam), .inl lStar, (fundM lam), permitsT, killsT, bansUseT, (0, 0), kind_ind 0, fun _ => 1, fun x => x / 2, .inl lNoRight, .inl lNoCheck, fun _ c => if c = (0, 0) then 1 else 0, {(0, 0)}, fun s => (CLM lam).welfare (.inl lStar) s (0, 0), (1, 0), (0, 0), fun _ => -2, fun _ _ => 1, fun _ i => provS lNoRight i, fun b => (CLM lam).welfare (.inl lStar) 0 b, fun b => (CLM lam).welfare (.inl lNoCheck) 1 b, fun b => (CLM lam).welfare (.inl lNoCheck) 0 b, recWorld, (CL' lam), (recountM lam), {b | DB b}, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩

  · exact (kind_all)

  · exact (fun _ _ => rfl)

  · exact (⟨(0, 1), (0, 2), by decide, by simp [linS], by simp [kindS], copies_merged⟩)

  · exact (copiesShareGen)

  · exact (kind_rec)

  · exact (copies_rec)

  · exact (fun l' => (recountM lam).justified_iff l')

  · exact (justified_star)

  · exact premisesV3M

  · exact badMinorityM

  · exact (fundT_victims (lam := lam))

  · unfold Contract.OrderL
    rw [stepFloorM]
    exact star_mem_orderLT

  · exact (⟨.inl lBad, by simp [FeasL, lBad, lStar], paternalism_bitesT⟩)

  · exact (⟨.inl lNoCheck, by simp [FeasL, lNoCheck, lStar], rfl⟩)

  · exact (⟨.inl {lStar with measure := false}, by simp [FeasL, lStar], rfl⟩)

  · intro x hl'
    unfold Contract.OrderL at hl'
    rw [stepFloorM] at hl'
    exact orderLT_binds hl'

  · exact ((OpenVeil.justified_ofContract (CLM lam) _ (.inl lStar)).2 justified_star)

  · exact ({ byCapacityS with })

  · exact (⟨.inl lNoCheck, by simp [FeasL, lNoCheck, lStar], not_checkedT⟩)

  · exact (⟨.inl lDeplete, by simp [FeasL, lDeplete, lStar], not_forGoodT (lam := lam)⟩)

  · exact ({ spares with })

  · exact (not_justified_inl noRight_not_justified)

  · exact ({ socialCost with })

  · exact ({ waste with })

  · exact ({ tenancy with })

  · exact (continues)

  · exact (Contract.BadTogether.refl _)

  · unfold Contract.OrderR
    rw [stepFloorM]
    exact star_mem_orderRT

  · intro x hl'
    unfold Contract.OrderR at hl'
    rw [stepFloorM] at hl'
    exact orderR_meetsT hl'

  · exact (unharmed)

  · exact (paretoBetter_one)

  · exact ({ alloc_noRight with })

  · exact ({ alloc_star with })

  · exact (sorting)

  · exact (errs)

  · exact ({ regressive with })

  · exact
      { captured with
        honest := fun s b h => captured.honest s b (fun h' => h ((badM_ind s 0).2 h'))
        captured := fun s b h => captured.captured s b ((badM_ind s 0).1 h) }

  · exact (captured_real)

  · exact ({ saving with })

  · exact ({ costlier with })

  · exact ({ burns with })

  · exact (transfersT_one)

  · exact (⟨.inl lNoLiberty, operatesAs.1, fun h => operatesAs.2 (Sum.inl.inj h), superior_noLiberty⟩)

  · exact controlTogetherM

  · exact (⟨(0, 0), (3, 0), sameS_real.1, sameS_real.2.1⟩)

  · exact (⟨(1, 1), (1, 2), sameS_real.2.2.1, sameS_real.2.2.2⟩)

  · exact (⟨(ncM lam), .inl lDeplete, (9, 0), kind_ind 9, (ncT_real (lam := lam)).1, (ncT_real (lam := lam)).2, fun s => by
            show C₁.welfare lDeplete s (9, 0) < 3
            rw [deplete_child]; norm_num,
          nc_rejectsS.1, not_justified_inl nc_rejectsS.2⟩)

  · exact (⟨.inl lNoProt, _, _, { concernS with },
          fun s b => show (if b.1 = 2 then (1 : ℝ) else 0) ≤ 2 by split_ifs <;> norm_num,
          ⟨0, (0, 0), by norm_num⟩, ⟨0, (2, 0), by norm_num⟩, noProt_feasible, aw_superior,
          not_justified_inl aw_rejects⟩)

  · exact (fun _ hl => hl.animal)

  · exact (⟨.inl lBan, ban_limit.2.1, ban_limit.2.2⟩)

  · exact (⟨.inl lNoExit, {(4, 0)}, 1, _, _, { exitCap with }, one_pos, ⟨0, (4, 0), Finset.mem_singleton_self _, by norm_num⟩,
          not_justified_inl exit_rejected⟩)

  · exact (⟨(5, 0), (5, 1), .inl lNoWarn, { futureHarm with prevents := let ⟨s, h1, h2⟩ := futureHarm.prevents; ⟨s, (badM_ind s 5).2 h1, h2⟩ }, not_justified_inl futureHarm_rejected⟩)

  · exact (⟨(6, 0), .inl lNoOwn, { ownerLiability with }, not_justified_inl ownerLiability_rejected⟩)

  · exact (⟨.inl lBurden, { burdens with }, not_justified_inl (burdens.not_justified star_feasible)⟩)

  · exact (⟨(8, 0), (8, 1), .inl lNoGuard, { guardianCheckS with ward_lt := fun s h => guardianCheckS.ward_lt s ((badM_ind s 8).1 h) }, trivial,
      ⟨0, fun h => guardian_bite.1 ((badM_ind 0 8).1 h), guardian_bite.2⟩,
          not_justified_inl guardian_rejected⟩)

  · exact (⟨(8, 0), (8, 1), .inl lNoGuard, { JointAll.harmsS with lt_of_bad := fun s h => JointAll.harmsS.lt_of_bad s ((badM_ind s 8).1 h) }, trivial, not_justified_inl guardian_rejected⟩)

  · exact ⟨(8, 0), (8, 1), .inl lNoGuard,
      ⟨fun s h => JointAll.abuseS.abuser s ((badM_ind s 8).1 h), fun s h => JointAll.abuseS.victim s ((badM_ind s 8).1 h),
        fun s b h => JointAll.abuseS.others s b ((badM_ind s 8).1 h),
        fun s b h => JointAll.abuseS.good s b (fun h' => h ((badM_ind s 8).2 h'))⟩, by decide⟩

  · exact (⟨(8, 1), fun s => s = 2, inferInstance, .inl lNoGuard, { JointAll.wrongedS with }, 2, rfl⟩)

  · exact (⟨_, .inl lNoGuard, _, _, { JointAll.regulationS with }, 2, by norm_num⟩)

  · exact (⟨.inl lNoGuard, _, _, _, { JointAll.sureLossS with }, ⟨(8, 1), by simp [linS]⟩,
          not_justified_inl guardian_rejected⟩)

  · exact (⟨_, .inl lNoGuard, _, { JointAll.fairS with }, 2, (8, 1), JointAll.ward_loses⟩)

  · exact (DB_infinite)

  · exact (fun a ha => by
          obtain ⟨n, i⟩ := a
          obtain ⟨hi, -⟩ := ha
          simp only at hi
          subst hi
          exact kind_ind n)

  · exact (fun G' hG' => ⟨costlyTransfers_D hlam.le hG', wastefulTransfers_D hlam.le hG'⟩)

  · exact (⟨G34, .inl lDeplete, τc lam, G34_D, by decide, by simp [FeasL, lDeplete, lStar], ⟨0, (3, 0), τc_ne (by linarith)⟩,
          paid_τc (by linarith), transfer_realisedL hlam.le, noFree_G34 hlam,
          fun hB => JointWitness.clash_free_transfers hB (noFree_G34 hlam), not_transfers_G34⟩)

  · exact (fun _ hT => transfersT_card hT)

noncomputable def tortureM (lam : ℝ) : RankedRules.Torture (CLM lam) (bJ .tP) (bJ .tB) := { tortureL lam with }
noncomputable def pairM (lam : ℝ) : RulesAbove.PairModel := ⟨_, CLM lam, bJ .tP, bJ .tB⟩
noncomputable def officeM (lam : ℝ) : ResidueRules.OfficeConsent (CLM lam) (bJ .ocP) (bJ .ocB) := { officeL lam with }
noncomputable def ledgerM (lam : ℝ) : Contract.Ledger (CLM lam) := { ledgerL lam with }
noncomputable def sanctionM (lam : ℝ) : Sanctions.ErrorSanction (ledgerM lam) (bJ .sR) (bJ .sI) := { sanctionL lam with }

theorem ut_M : PremiseUT.UT {pairM lam} :=
  Unverifiable.ut_of_nv fun M hM => by
    rw [Set.mem_singleton_iff] at hM
    subst hM
    exact Or.inl ⟨tortureM lam, fun _ => le_rfl⟩

abbrev ResidueM (lam : ℝ) : Prop :=

    (PremiseUT.UT {pairM lam} ∧ (CLM lam).Superior (bJ .tB) (bJ .tP)) ∧
    ((∃ s b, 0 < (officeM lam).a s b) ∧ (CLM lam).Superior (bJ .ocB) (bJ .ocP)) ∧
    (Nonempty (Sanctions.ErrorSanction (ledgerM lam) (bJ .sR) (bJ .sI)) ∧ (CLM lam).Superior (bJ .sR) (bJ .sI) ∧
      ¬ (CLM lam).Justified (bJ .sI)) ∧
    ((∀ s b, (∑ t ∈ (CLM lam).states, (CLM lam).prob t * (CLM lam).welfare (bJ .dE) t b) / Contract.mass (CLM lam) ≤
      (CLM lam).welfare (bJ .dN) s b) ∧ (CLM lam).Superior (bJ .dN) (bJ .dE)) ∧
    (CLM lam).Superior (bJ .hN) (bJ .hE) ∧

    (ResidueRules.AWM (CLM lam) (· = bJ .awT) ∧ RankedRules.Verdict (CLM lam) (bJ .awC) (bJ .awT)) ∧

    (ResidueMarkets.AddsSuffering (CLM lam) (bJ .gP) (bJ .gB) GB ∧ ¬ Step1Veiled.VeiledProtects (CLM lam) (bJ .gP) ∧
      ResidueMarkets.AddsSuffering (CLM lam) (bJ .pS) (bJ .pB) GB ∧ ¬ Step1Veiled.VeiledProtects (CLM lam) (bJ .pS) ∧
      ResidueMarkets.AddsSuffering (CLM lam) (bJ .cN) (bJ .cR) GB ∧ ¬ Step1Veiled.VeiledProtects (CLM lam) (bJ .cN)) ∧

    ((∀ b ∈ GB, ∀ r : Fin 3,
      ∑ s ∈ (CLM lam).states.filter (fun s => JointWitness.role s (ixB b) = r), (CLM lam).prob s = 1) ∧
      ∀ i, (CLM lam).expect id (bJ .grN) (gb i) < (CLM lam).expect id (bJ .grM) (gb i)) ∧

    (CareInsured.INClass (CLM lam) {bJ .shF, bJ .shE} (GB : Set (ℕ × Fin 3)) w0 (fun _ => 1 / 2) scL ∧
      (CLM lam).Superior (bJ .shF) (bJ .shE) ∧
      ¬ ∃ (base κ : ℕ × Fin 3 → ℝ) (SC : LawT → ℝ), ResidueCivil.Diversified (CLM lam) base κ SC) ∧

    (PremiseFacts.LikeStart (CLM lam) GB (blk vR) 3 (1 / 3) tR ∧ (CLM lam).Prefers (blk vI) (blk vR)) ∧
    (CLM lam).Prefers (blk vX) (blk vN) ∧
    (∀ ρ : ℝ, 1 ≤ ρ → PremiseFactsII.BoundedShrink (CLM lam) ρ) ∧
    (¬ (instM lam).toControl.Same ((instM lam).holder 0) ((instM lam).holder 1) ∧
      (∀ o : Fin 2, Contract.pBad (CLM lam) ((instM lam).holder o) / Contract.mass (CLM lam) = 1 / 3))

theorem residue_M (hlam1 : 103 / 100 ≤ lam) (hlam4 : lam ≤ 4) : ResidueM lam := by
  have h1 : 1 ≤ lam := by linarith
  obtain ⟨-, -, ⟨hab, hocS⟩, ⟨-, hsR, hsI⟩, ⟨hdb, hdbS⟩, hhu, ⟨hawm, hawv⟩, ⟨hgt, hgt', hps, hps', hcr, hcr'⟩,
    ⟨hgr, hgr'⟩, ⟨hin, hinS, hnin⟩, ⟨hls, hlsP⟩, hband, -, hbd, -, -, -, -⟩ := JointWitnessIII.whole_consistent hlam1 hlam4
  refine ⟨⟨ut_M, PremiseUT.Unreliable.superior (ut_M (pairM lam) rfl)⟩, ⟨hab, hocS⟩, ⟨⟨sanctionM lam⟩, hsR, hsI⟩,
    ⟨hdb, hdbS⟩, hhu, ?_, ?_, ⟨hgr, hgr'⟩, ?_, ?_, hband, ?_, ?_⟩
  · refine ⟨fun l hl ht => ?_, ⟨hawv.1, hawv.2, hawv.3, hawv.4⟩⟩
    obtain ⟨l', hl', hnt, cost, concern, hA⟩ := hawm l hl ht
    exact ⟨l', hl', hnt, cost, concern, { hA with aw := ⟨hA.aw.welfare_eq⟩ }⟩
  · exact ⟨hgt, hgt', hps, hps', hcr, hcr'⟩
  · refine ⟨?_, hinS, ?_⟩
    · exact hin
    · rintro ⟨base, κ, SC, hD⟩
      exact hnin ⟨base, κ, SC, hD⟩
  · exact ⟨{ hls with }, hlsP⟩
  · intro ρ hρ
    exact { hbd ρ hρ with }
  · refine ⟨not_sameT_01 (lam := lam), fun o => ?_⟩
    rw [pBadM]
    show 1 / Contract.mass (CL lam) = 1 / 3
    rw [mass_L]

theorem massM : Contract.mass (CLM lam) = 3 := mass_L (lam := lam)

theorem copies_together (n : ℕ) (s : Fin 3) : (CLM lam).bad s (n, 1) ↔ (CLM lam).bad s (n, 2) := by
  rw [badM_iff, badM_iff]

theorem cl_M (n : ℕ) :
    Contract.pBad (CLM lam) (n, 1) / Contract.mass (CLM lam) = 1 / 3 ∧
    (∑ s ∈ (CLM lam).states with (CLM lam).bad s (n, 1) ∧ (CLM lam).bad s (n, 2), (CLM lam).prob s) /
        Contract.mass (CLM lam) = 1 / 3 ∧
    (Contract.pBad (CLM lam) (n, 1) / Contract.mass (CLM lam)) ^ 2 <
      (∑ s ∈ (CLM lam).states with (CLM lam).bad s (n, 1) ∧ (CLM lam).bad s (n, 2), (CLM lam).prob s) /
        Contract.mass (CLM lam) ∧
    RankFree.NotNegCorr (CLM lam) (n, 1) (n, 2) := by
  have hb : (∑ s ∈ (CLM lam).states with (CLM lam).bad s (n, 1) ∧ (CLM lam).bad s (n, 2), (CLM lam).prob s) = 1 :=
    sum_one_state n _ fun s => by rw [badM_iff, badM_iff, and_self]
  refine ⟨by rw [pBadM, massM], by rw [hb, massM], by rw [hb, pBadM, massM]; norm_num, ?_⟩
  unfold RankFree.NotNegCorr RankFree.pBad RankFree.pBoth
  rw [sum_one_state n _ fun s => badM_iff s (n, 1), sum_one_state n _ fun s => badM_iff s (n, 2),
    sum_one_state n _ fun s => by rw [badM_iff, badM_iff, and_self]]
  norm_num

open APCommonFactor in

theorem sepM : ∀ s s' : (CLM lam).State, (∀ a, (CLM lam).bad s a ↔ (CLM lam).bad s' a) → s = s' := by
  intro s s' h
  have h0 : (CLM lam).bad s ((s : Fin 3).val, 0) := (badM_iff _ _).2 (Nat.mod_eq_of_lt s.isLt)
  have h1 := (badM_iff _ _).1 ((h _).1 h0)
  exact Fin.ext (by rw [← h1]; exact (Nat.mod_eq_of_lt s.isLt).symm)

open APCommonFactor in

theorem apG_M (cap : socWorldM.Being → Prop) (l l' : LawT) :
    (PrefersFL (CLM lam) cap (kG (CLM lam)) l l' ↔ (CLM lam).Prefers l l') ∧
      (SuperiorFL (CLM lam) cap (kG (CLM lam)) l l' ↔ (CLM lam).Superior l l') :=
  iff_core_of_sep sepM l l'

open APCommonFactor in
theorem justifiedG_M (cap : socWorldM.Being → Prop) (l : LawT) :
    JustifiedF (CLM lam) cap (kG (CLM lam)) l ↔ (CLM lam).Justified l :=
  and_congr Iff.rfl (forall₂_congr fun l' _ => not_congr (apG_M cap l' l).2)

open APCommonFactor in

theorem ni_M (l : LawT) (b : socWorldM.Being) : ConductOnly (CLM lam) ((CLM lam).welfare l) b :=
  conductOnly_of_sep sepM _ b

theorem sR_ge (s : Fin 3) (b : ℕ × Fin 3) : (CL lam).welfare (bJ .sI) s b ≤ (CL lam).welfare (bJ .sR) s b := by
  rcases cases_GB b with ⟨i, rfl⟩ | hb
  · rw [welB_gb, welB_gb]; simp only [wJ]; split_ifs <;> norm_num
  · rw [welB_out hb, welB_out hb]

noncomputable def dtM (lam : ℝ) : TortureSanction.Regime (CLM lam) (bJ .sI) (bJ .sR) where
  err s b := (CL lam).welfare (bJ .sR) s b - (CL lam).welfare (bJ .sI) s b
  abu _ _ := 0
  dread _ _ := 0
  extra _ _ := 0
  heavier _ _ := 0
  err_nonneg s b := by linarith [sR_ge (lam := lam) s b]
  abu_nonneg _ _ := le_rfl
  dread_nonneg _ _ := le_rfl
  extra_nonneg _ _ := le_rfl
  heavier_nonneg _ _ := le_rfl
  welfare_eq s b := by show (CL lam).welfare (bJ .sR) s b = _; ring

theorem dt_M (h1 : 1 ≤ lam) : (∀ s b, (dtM lam).extra s b = 0 ∧ (dtM lam).heavier s b = 0) ∧
    (CLM lam).Superior (bJ .sR) (bJ .sI) ∧ ¬ (CLM lam).Justified (bJ .sI) := by
  have h0 : ∀ s b, (dtM lam).extra s b = 0 ∧ (dtM lam).heavier s b = 0 := fun _ _ => ⟨rfl, rfl⟩
  have hpos : ∃ s b, 0 < (dtM lam).gain s b := ⟨0, gb 1, by
    show 0 < ((CL lam).welfare (bJ .sR) 0 (gb 1) - (CL lam).welfare (bJ .sI) 0 (gb 1)) + 0 + 0
    rw [welB_gb, welB_gb]; norm_num [wJ]⟩
  exact ⟨h0, (dtM lam).superior_of_ds h0 hpos, (dtM lam).not_justified_of_ds (feasJ h1 _) h0 hpos⟩

section Premises

open Unverifiable

noncomputable def testFB : Test (Fin 2) Unit :=
  ⟨![1 / 5, 4 / 5], fun i => by fin_cases i <;> norm_num, fun ω => ω = 0, fun _ => ()⟩

noncomputable def kFB : Class (Fin 2) Unit := ⟨testFB, 2, 1, 1, 0⟩

noncomputable def testT : Test (Fin 2) Unit :=
  ⟨![1 / 2, 1 / 2], fun i => by fin_cases i <;> norm_num, fun _ => False, fun _ => ()⟩

noncomputable def kT : Class (Fin 2) Unit := ⟨testT, 1, 1, 2, 0⟩

open Classical in
theorem wt_unit (T : Test (Fin 2) Unit) (C : Unit → Prop) :
    T.wt C = if C () then T.p 0 + T.p 1 else 0 := by
  classical
  unfold Test.wt
  by_cases h : C ()
  · rw [if_pos h, Finset.filter_true_of_mem (fun ω _ => by simpa using h), Fin.sum_univ_two]
  · rw [if_neg h, Finset.filter_false_of_mem (fun ω _ => by simpa using h), Finset.sum_empty]

theorem eff_FB (C : Unit → Prop) (hw : 0 < testFB.wt C) : testFB.eff C = 1 / 5 := by
  classical
  have hC : C () := by
    by_contra h; rw [wt_unit, if_neg h] at hw; exact lt_irrefl _ hw
  have hwt : testFB.wt C = 1 := by rw [wt_unit, if_pos hC]; simp [testFB]; norm_num
  have hh : testFB.hits C = 1 / 5 := by
    unfold Test.hits
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp [testFB, hC]
  rw [Test.eff, hwt, hh, div_one]

theorem eff_T (C : Unit → Prop) : testT.eff C = 0 := by
  classical
  have hh : testT.hits C = 0 := by
    unfold Test.hits
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp [testT]
  rw [Test.eff, hh, zero_div]

theorem inScope_two {T : Test (Fin 2) Unit} (h1 : 0 < T.p 1) (hs : ¬ T.succ 1) : T.InScope := by
  rintro ⟨x, -, hS⟩
  exact hs (hS 1 rfl h1)

theorem nv_M : PremiseNV ({kFB, kT} : Set (Class (Fin 2) Unit)) := by
  intro K hK _ _
  rcases hK with rfl | rfl
  · intro C hw
    have e : kFB.T.eff C = 1 / 5 := eff_FB C hw
    rw [e]
    show (1 : ℝ) / 5 ≤ (1 + 0) * 1 / (2 * 1)
    norm_num
  · intro C _
    have e : kT.T.eff C = 0 := eff_T C
    rw [e]
    show (0 : ℝ) ≤ (1 + 0) * 2 / (1 * 1)
    norm_num

theorem kFB_scope : kFB.Grave ∧ kFB.T.InScope :=
  ⟨show (1 : ℝ) ≤ 1 from le_rfl, inScope_two (by show (0 : ℝ) < ![1 / 5, 4 / 5] 1; norm_num)
    (show ¬ ((1 : Fin 2) = 0) by decide)⟩

theorem kT_scope : kT.Grave ∧ kT.T.InScope :=
  ⟨show (1 : ℝ) ≤ 2 by norm_num, inScope_two (by show (0 : ℝ) < ![1 / 2, 1 / 2] 1; norm_num) id⟩

noncomputable def pFB : OneOffKilling.Perm :=
  ⟨2, 1 / 5, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, le_rfl⟩

theorem fb_M : pFB.t * pFB.s ≤ (1 + pFB.b) / pFB.k ∧ pFB.yield ≤ 0 := by
  have hw : 0 < testFB.wt (fun _ => True) := by rw [wt_unit, if_pos trivial]; simp [testFB]; norm_num
  have hnv := nv_M kFB (by simp) kFB_scope.1 kFB_scope.2 (fun _ => True) hw
  have e : kFB.T.eff (fun _ => True) = 1 / 5 := eff_FB _ hw
  rw [e] at hnv
  refine fb_of_nv pFB one_pos ?_
  show (1 / 5 : ℝ) * 1 ≤ (1 + 0) * 1 / (2 * 1)
  have : kFB.breakEven = (1 + 0) * 1 / (2 * 1) := rfl
  rw [this] at hnv
  linarith

noncomputable def rCDN : CompelledDonation.Regime := ⟨1, 2, 1, 0, 1, 0, 1, 0⟩

noncomputable def licM : Set Licence := {cdnLicence rCDN, slLicence JointWitness.slKR 1 0}

theorem sec_M : PremiseSEC licM := by
  intro L hL _
  rcases hL with rfl | rfl
  · simp only [Licence.SEC, Licence.gross, Licence.material, cdnLicence, rCDN]; norm_num
  · simp only [Licence.SEC, Licence.gross, Licence.material, slLicence, JointWitness.slKR]; norm_num

theorem cdn_M : rCDN.q * (rCDN.g - (1 + rCDN.b) * rCDN.c) ≤ rCDN.v * rCDN.g + rCDN.h + rCDN.d + rCDN.a :=
  cdn_of_sec rCDN (sec_M _ (Set.mem_insert _ _) trivial) (by norm_num [rCDN])

theorem sl_M : JointWitness.slKR.S ≤ JointWitness.slKR.X ∧ JointWitness.slKR.BanRegion := by
  have hX : JointWitness.slKR.X = 1 + 0 := rfl
  have hS : (slLicence JointWitness.slKR ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ)) ∈ licM := by
    show _ ∈ ({cdnLicence rCDN, slLicence JointWitness.slKR 1 0} : Set Licence)
    simp
  exact ⟨sl_of_sec JointWitness.slKR hX (sec_M _ hS trivial),
    sl_ban_of_sec JointWitness.slKR hX licM sec_M hS (by norm_num [JointWitness.slKR])⟩

noncomputable def saleM : RankFree.Sale := ⟨0, 0, rCDN.g, rCDN.c, 3 / 2⟩

theorem os_M : saleM.c < saleM.g ∧
    ∀ φ, Chooser φ → φ saleM.uS + φ saleM.uP ≤ φ (saleM.uS + saleM.e) + φ (saleM.uP + saleM.G) :=
  ⟨by norm_num [saleM, rCDN], RankFree.Sale.sale_pareto saleM (by norm_num [RankFree.Sale.e, saleM, rCDN])
    (by norm_num [RankFree.Sale.G, saleM, rCDN])⟩

theorem fv_M : (∀ φ, Chooser φ → ConstFamiliesII.vTake φ 0 2 ≤ ConstFamiliesII.vHyb φ 0 2 1 (1 / 3) ∧
      ConstFamiliesII.vCons φ 0 2 1 (1 / 3) ≤ ConstFamiliesII.vHyb φ 0 2 1 (1 / 3)) ∧
    (1 - 1 / 3) * (min (0 + 1) 0 + min (0 + 2 - 1) 0) + 1 / 3 * (min (0 + -1) 0 + min (0 + 2 - -1) 0) <
      ConstFamiliesII.vCons (fun z => min z 0) 0 2 1 (1 / 3) :=
  ⟨fun _ hφ => ⟨ConstFamiliesII.hyb_ge_take hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      ConstFamiliesII.hyb_ge_cons hφ (by norm_num) (by norm_num)⟩,
    ConstFamiliesII.hyb_under_cautious (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Premises

theorem numeric_M (hlam1 : 1 ≤ lam) (hlam4 : lam ≤ 4) :
    (∃ P : LambdaDerived.Impl.Polity, P.lam = lam ∧
      ∃ o, LambdaDerived.Impl.Meets4 o ∧ LambdaDerived.Impl.Feasible P o) ∧
    (∃ σ m : ℝ, 0 ≤ σ ∧ 0 ≤ m ∧ σ * m < 1 - σ ∧ CoreExtSilence.expressRate σ m < CoreExtSilence.silenceRate σ) ∧
    (∃ R : FoundationsThree.Alter Unit, WelfareExclusions.AllPrefer R.s R.w WelfareExclusions.zero R.prior ∧
      WelfareExclusions.AllPrefer R.s R.w WelfareExclusions.zero R.after) ∧
    (∀ x y : ℝ, 0 ≤ y → y ≤ x → 0 < x → id x * y ≤ id y * x) ∧
    (PaternalismInfo.Garbling (PaternalismInfo.idK (X := Bool)) ∧
      ∀ d : Bool → Bool, PaternalismInfo.valO JointWitness.qPI PaternalismInfo.idK JointWitness.uPI d ≤
        PaternalismInfo.val JointWitness.qPI JointWitness.uPI id) := by
  obtain ⟨hIR, hFF, -, hUA, hSW, -, hPI⟩ := JointWitnessIII.numeric_premises hlam1 hlam4
  exact ⟨hIR, hFF, hUA, hSW, hPI⟩

open APCommonFactor in

theorem whole_consistentIV (hlam1 : 103 / 100 ≤ lam) (hlam4 : lam ≤ 4) :
    JointL socWorldM (CLM lam) lam ∧
    ResidueM lam ∧

    (∀ n : ℕ, Contract.pBad (CLM lam) (n, 1) / Contract.mass (CLM lam) = 1 / 3 ∧
      (∀ s, (CLM lam).bad s (n, 1) ↔ (CLM lam).bad s (n, 2)) ∧
      (Contract.pBad (CLM lam) (n, 1) / Contract.mass (CLM lam)) ^ 2 <
        (∑ s ∈ (CLM lam).states with (CLM lam).bad s (n, 1) ∧ (CLM lam).bad s (n, 2), (CLM lam).prob s) /
          Contract.mass (CLM lam)) ∧

    (∀ cap : socWorldM.Being → Prop, (∀ l l' : LawT,
      (PrefersFL (CLM lam) cap (kG (CLM lam)) l l' ↔ (CLM lam).Prefers l l') ∧
        (SuperiorFL (CLM lam) cap (kG (CLM lam)) l l' ↔ (CLM lam).Superior l l')) ∧
      JustifiedF (CLM lam) cap (kG (CLM lam)) (.inl lStar)) ∧
    (∀ (l : LawT) (b : socWorldM.Being), ConductOnly (CLM lam) ((CLM lam).welfare l) b) ∧

    ((∀ s b, (dtM lam).extra s b = 0 ∧ (dtM lam).heavier s b = 0) ∧
      (CLM lam).Superior (bJ .sR) (bJ .sI) ∧ ¬ (CLM lam).Justified (bJ .sI)) ∧

    (Unverifiable.PremiseNV ({kFB, kT} : Set (Unverifiable.Class (Fin 2) Unit)) ∧
      (kFB.Grave ∧ kFB.T.InScope) ∧ (kT.Grave ∧ kT.T.InScope) ∧
      (pFB.t * pFB.s ≤ (1 + pFB.b) / pFB.k ∧ pFB.yield ≤ 0) ∧ PremiseUT.UT {pairM lam}) ∧

    (Unverifiable.PremiseSEC licM ∧
      rCDN.q * (rCDN.g - (1 + rCDN.b) * rCDN.c) ≤ rCDN.v * rCDN.g + rCDN.h + rCDN.d + rCDN.a ∧
      JointWitness.slKR.S ≤ JointWitness.slKR.X ∧ JointWitness.slKR.BanRegion) ∧

    (saleM.c < saleM.g ∧
      ∀ φ, Chooser φ → φ saleM.uS + φ saleM.uP ≤ φ (saleM.uS + saleM.e) + φ (saleM.uP + saleM.G)) ∧
    (∀ φ, Chooser φ → ConstFamiliesII.vTake φ 0 2 ≤ ConstFamiliesII.vHyb φ 0 2 1 (1 / 3) ∧
      ConstFamiliesII.vCons φ 0 2 1 (1 / 3) ≤ ConstFamiliesII.vHyb φ 0 2 1 (1 / 3)) ∧

    (∃ P : LambdaDerived.Impl.Polity, P.lam = lam ∧
      ∃ o, LambdaDerived.Impl.Meets4 o ∧ LambdaDerived.Impl.Feasible P o) := by
  have h1 : 1 ≤ lam := by linarith
  refine ⟨jointL_CLM (by linarith), residue_M hlam1 hlam4, fun n => ⟨(cl_M n).1, copies_together n, (cl_M n).2.2.1⟩,
    fun cap => ⟨apG_M cap, (justifiedG_M cap _).2 (justified_star (lam := lam))⟩, ni_M, dt_M h1,
    ⟨nv_M, kFB_scope, kT_scope, fb_M, ut_M⟩, ⟨sec_M, cdn_M, sl_M⟩, os_M, fv_M.1, (numeric_M h1 hlam4).1⟩

end Lex.JointWitnessIV
