import Lex.LossAversionJoint

open Finset

namespace Lex.AboveOne

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

variable {lam κ : ℝ}

section Three

open JointSociety JointWitnessII JointWitnessIII
open JointAllII (InD envMax LawT baseT DB pAdd linS_ind welT)
open JointWitness (JL wJ)

theorem whole_III (hlam1 : 1 < lam) (hlam4 : lam ≤ 4) :

    JointL socWorld (CL lam) lam ∧

    (PremiseUT.UT {pairL lam} ∧ (CL lam).Superior (bJ .tB) (bJ .tP)) ∧
    ((∃ s b, 0 < (officeL lam).a s b) ∧ (CL lam).Superior (bJ .ocB) (bJ .ocP)) ∧
    (Nonempty (Sanctions.ErrorSanction (ledgerL lam) (bJ .sR) (bJ .sI)) ∧ (CL lam).Superior (bJ .sR) (bJ .sI) ∧
      ¬ (CL lam).Justified (bJ .sI)) ∧
    ((∀ s b, (∑ t ∈ (CL lam).states, (CL lam).prob t * (CL lam).welfare (bJ .dE) t b) / Contract.mass (CL lam) ≤
      (CL lam).welfare (bJ .dN) s b) ∧ (CL lam).Superior (bJ .dN) (bJ .dE)) ∧
    (CL lam).Superior (bJ .hN) (bJ .hE) ∧

    (ResidueRules.AWM (CL lam) (· = bJ .awT) ∧ RankedRules.Verdict (CL lam) (bJ .awC) (bJ .awT)) ∧

    (ResidueMarkets.AddsSuffering (CL lam) (bJ .gP) (bJ .gB) GB ∧ ¬ Step1Veiled.VeiledProtects (CL lam) (bJ .gP) ∧
      ResidueMarkets.AddsSuffering (CL lam) (bJ .pS) (bJ .pB) GB ∧ ¬ Step1Veiled.VeiledProtects (CL lam) (bJ .pS) ∧
      ResidueMarkets.AddsSuffering (CL lam) (bJ .cN) (bJ .cR) GB ∧ ¬ Step1Veiled.VeiledProtects (CL lam) (bJ .cN)) ∧

    ((∀ b ∈ GB, ∀ r : Fin 3,
      ∑ s ∈ (CL lam).states.filter (fun s => JointWitness.role s (ixB b) = r), (CL lam).prob s = 1) ∧
      ∀ i, (CL lam).expect id (bJ .grN) (gb i) < (CL lam).expect id (bJ .grM) (gb i)) ∧

    (CareInsured.INClass (CL lam) {bJ .shF, bJ .shE} (GB : Set (ℕ × Fin 3)) w0 (fun _ => 1 / 2) scL ∧
      (CL lam).Superior (bJ .shF) (bJ .shE) ∧
      ¬ ∃ (base κ : ℕ × Fin 3 → ℝ) (SC : LawT → ℝ), ResidueCivil.Diversified (CL lam) base κ SC) ∧

    (PremiseFacts.LikeStart (CL lam) GB (blk vR) 3 (1 / 3) tR ∧ (CL lam).Prefers (blk vI) (blk vR)) ∧
    (CL lam).Prefers (blk vX) (blk vN) ∧
    (∀ n : ℕ, (Contract.pBad (CL lam) (n, 1) / Contract.mass (CL lam)) ^ 2 ≤
      (∑ s ∈ (CL lam).states with (CL lam).bad s (n, 1) ∧ (CL lam).bad s (n, 2), (CL lam).prob s) /
        Contract.mass (CL lam)) ∧
    (∀ ρ : ℝ, 1 ≤ ρ → PremiseFactsII.BoundedShrink (CL lam) ρ) ∧
    (¬ (instT lam).toControl.Same ((instT lam).holder 0) ((instT lam).holder 1) ∧
      (∀ o : Fin 2, Contract.pBad (CL lam) ((instT lam).holder o) / Contract.mass (CL lam) = 1 / 3)) ∧

    (∀ l : LawT, (nL lam).Justified l ↔ (CL lam).Justified l) ∧
    (∀ cap : socWorld.Being → Prop, APBridge.JustifiedH (nL lam) cap (.inl lStar) ∧
      APBridge.SuperiorHL (nL lam) cap (bJ .tB) (bJ .tP) ∧ APBridge.SuperiorHL (nL lam) cap (bJ .shF) (bJ .shE)) ∧

    (∃ P : LambdaDerived.Impl.Polity, P.lam = lam ∧
      ∃ o, LambdaDerived.Impl.Meets4 o ∧ LambdaDerived.Impl.Feasible P o) := by
  have hlam : 1 < lam := hlam1
  have h1 : 1 ≤ lam := hlam.le
  have hsI := (ResidueRules.torture_sanction_rejected (sanctionL lam) (feasJ h1 _)
    ⟨0, gb 1, ⟨rfl, rfl⟩, Or.inl ⟨by norm_num [sanctionL], by norm_num [sanctionL]⟩⟩)
  refine ⟨jointL_CL hlam, ⟨ut_L, PremiseUT.Unreliable.superior (ut_L (pairL lam) rfl)⟩,
    ⟨officeL_abused, (officeL lam).superior officeL_abused⟩, ⟨⟨sanctionL lam⟩, hsI.1, hsI.2⟩,
    ⟨db_floorL, ResidueRules.pricedDischarge_superior db_floorL db_strictL⟩, hu_superiorL,
    ⟨awm_L h1, ResidueRules.carveout_beats_total awl_L⟩,
    ⟨gt_L, ResidueMarkets.adds_not_protects gt_L (feasJ h1 _), ps_L, ResidueMarkets.adds_not_protects ps_L (feasJ h1 _),
      cr_L, ResidueMarkets.adds_not_protects cr_L (feasJ h1 _)⟩,
    ⟨gr_L, gr_biteL⟩, ⟨in_L, in_superiorL, not_IN_global_L⟩, ⟨likeStart_L, likeStart_prefersL⟩, band_L, cl_L,
    fun _ h => bounded_L h, ⟨independence_L.1, independence_L.2.2.1⟩, fun _ => justified_nrm_iff mass_L_pos,
    fun cap => ⟨justifiedH_star cap, (ap_residue cap).1, (ap_residue cap).2.2.2.2.2.2.2⟩,
    (numeric_premises h1 hlam4).1⟩

end Three

section Four

open JointSociety JointWitnessII JointWitnessIII JointWitnessIV
open JointWitness (JL wJ)
open HumansOnly (AnimalConcern)
open JointAllII (LawT baseT mapT DB)
open Unverifiable

theorem residue_M_above (hlam1 : 1 < lam) (hlam4 : lam ≤ 4) : ResidueM lam := by
  have h1 : 1 ≤ lam := by linarith
  obtain ⟨-, -, ⟨hab, hocS⟩, ⟨-, hsR, hsI⟩, ⟨hdb, hdbS⟩, hhu, ⟨hawm, hawv⟩, ⟨hgt, hgt', hps, hps', hcr, hcr'⟩,
    ⟨hgr, hgr'⟩, ⟨hin, hinS, hnin⟩, ⟨hls, hlsP⟩, hband, -, hbd, -, -, -, -⟩ := whole_III hlam1 hlam4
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

open APCommonFactor in

theorem whole_IV (hlam1 : 1 < lam) (hlam4 : lam ≤ 4) :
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
  refine ⟨jointL_CLM (by linarith), residue_M_above hlam1 hlam4, fun n => ⟨(cl_M n).1, copies_together n, (cl_M n).2.2.1⟩,
    fun cap => ⟨apG_M cap, (justifiedG_M cap _).2 (justified_star (lam := lam))⟩, ni_M, dt_M h1,
    ⟨nv_M, kFB_scope, kT_scope, fb_M, ut_M⟩, ⟨sec_M, cdn_M, sl_M⟩, os_M, fv_M.1, (numeric_M h1 hlam4).1⟩

end Four

section Five

open JointSociety JointWitnessII JointWitnessIII JointWitnessIV JointWitnessV
open JointWitness (JL wJ)
open JointAllII (LawT baseT mapT KeepsD keepsD_check keepsD_measure keepsD_liberty)
open HybridRisk APCommonFactor

open Nature in

theorem whole_V (hlam1 : 1 < lam) (hlam4 : lam ≤ 4) :
    type_of% (whole_IV hlam1 hlam4) ∧

    ((.inl lStar : LawT) ∈ (CLM lam).OrderL (instM lam) 2 ((CLM lam).TRules permitsT) ∧
      ∀ x ∈ (CLM lam).OrderL (instM lam) 2 ((CLM lam).TRules permitsT),
        x ∈ (CLM lam).PaternalismRules (instM lam).toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧
          ¬ permitsT x ∧ ¬ killsT x) ∧

    (PremiseUT.UT {pairM lam} ∧ 1 - (certM lam).e ≤ (certM lam).breakEven) ∧

    (BadMinority CN ∧ ¬ APGRows.Sep CN ∧ ¬ ConductOnly CN (CN.welfare .lib) bS ∧
      (∀ b st, cmean CN (kG CN) (CN.welfare .lib) st b = ex CN (CN.welfare .lib) b) ∧
      (∀ l, l ≠ .lib → ∀ b, ConductOnly CN (CN.welfare l) b) ∧
      (PrefersFL CN capN (kG CN) .lib .cur ∧ ¬ CN.Prefers .lib .cur) ∧
      (¬ PrefersFL CN capN (kG CN) .cnd .cur ∧ ¬ CN.Prefers .cnd .cur ∧
        ex CN (CN.welfare .cur) bS < ex CN (CN.welfare .cnd) bS) ∧
      (CN.Superior .ins .lib ∧ ¬ SuperiorFL CN capN (kG CN) .ins .lib ∧ ¬ SuperiorFL CN capN (kG CN) .lib .ins) ∧
      (CN.Justified .ins ∧ JustifiedF CN capN (kG CN) .ins ∧ JustifiedF CN capN (kG CN) .lib ∧ ¬ CN.Justified .lib) ∧
      (∀ g : ℕ, RankFree.pBad CN (g, 1) ^ 2 ≤ RankFree.pBoth CN (g, 1) (g, 2) ∧
        RankFree.pBoth CN (g, 1) (g, 2) < RankFree.pBad CN (g, 1) ∧ RankFree.NotNegCorr CN (g, 1) (g, 2))) ∧

    (∀ F : Frame, APGRows.Sep (contractL lam F)) := by
  refine ⟨whole_IV hlam1 hlam4, order10_M, ⟨ut_cert_M.1, certM_nv⟩,
    ⟨badMinority_N, not_sep_N, lib_not_conduct, ni_N.1, ni_N.2, consent_N, conduct_post_N, insurance_N, justified_N,
      fun g => ⟨(cl_N g).2.2.2.1, (cl_N g).2.2.2.2.1, (cl_N g).2.2.2.2.2.1⟩⟩, fun F => sep_contractL lam F⟩

end Five

section Six

open JointSociety JointWitnessII JointWitnessIII JointWitnessIV
open JointWitness (JL wJ)
open HumansOnly (AnimalConcern)
open JointAllII (LawT baseT mapT DB)
open JointWitnessVI
open APCommonFactor (ConductOnly kG JustifiedF)

theorem residue_X_above (hlam1 : 1 < lam) (hlam4 : lam ≤ 4) : ResidueX lam := by
  obtain ⟨⟨-, htS⟩, ⟨⟨s0, b0, ha⟩, hocS⟩, ⟨-, hsR, hsI⟩, ⟨hdb, hdbS⟩, hhu, ⟨hawm, -⟩, ⟨hgt, hgt', hps, hps', hcr, hcr'⟩,
    ⟨hgr, hgr'⟩, ⟨hin, hinS, hnin⟩, ⟨hls, hlsP⟩, hband, hbd, ⟨hns, hpb⟩⟩ := residue_M_above hlam1 hlam4
  have hawm' : ResidueRules.AWM (CX lam) (· = cX lam (bJ .awT)) := by
    rintro f hf rfl
    obtain ⟨l', hl', hnt, cost, concern, hA⟩ := hawm (bJ .awT) (hf 0) rfl
    exact ⟨cX lam l', fun _ => hl', fun h => hnt (congrArg (fun f : (CX lam).Law => f.1 0) h), _, _, awl_cst hA⟩
  refine ⟨⟨ut_X, superior_cst_iff.2 htS⟩, ⟨⟨(s0, 0), b0, ha⟩, superior_cst_iff.2 hocS⟩,
    ⟨⟨sanctionX lam⟩, superior_cst_iff.2 hsR, not_justified_cst hsI⟩,
    ⟨fun st b => by rw [sumP_cst, mass_coin]; exact hdb st.1 b, superior_cst_iff.2 hdbS⟩, superior_cst_iff.2 hhu,
    ⟨hawm', ?_⟩, ⟨addsSuffering_cst hgt, not_veiledProtects_cst hgt', addsSuffering_cst hps, not_veiledProtects_cst hps',
      addsSuffering_cst hcr, not_veiledProtects_cst hcr'⟩, ⟨fun b hb r => ?_, fun i => ?_⟩, ⟨?_, superior_cst_iff.2 hinS,
      not_diversified_coin (C := CLM lam) (hP := sameProvL lam F₃) hnin⟩, ⟨likeStart_cst hls, prefers_cst_iff.2 hlsP⟩, prefers_cst_iff.2 hband,
    fun ρ hρ => boundedShrink_coin (hbd ρ hρ), ⟨hns, fun o => by rw [pBad_coin, mass_coin]; exact hpb o⟩⟩
  · have hA : _root_.VeilAnimals.AWL (CLM lam) (bJ .awT) (bJ .awC) awCostL awConcernL :=
      { awl_L (lam := lam) with aw := ⟨(awl_L (lam := lam)).aw.welfare_eq⟩ }
    exact ResidueRules.carveout_beats_total (awl_cst (hP := sameProvL lam F₃) hA)
  · exact (sum_filter_coin (hP := sameProvL lam F₃) (fun s => JointWitness.role s (ixB b) = r)).trans
      (hgr b hb r)
  · rw [expect_cst, expect_cst]
    exact hgr' i
  · refine ⟨hin.1, fun f hf st b hb => ?_⟩
    rcases hf with rfl | rfl
    · exact hin.2 _ (Or.inl rfl) st.1 b hb
    · exact hin.2 _ (Or.inr rfl) st.1 b hb

open Classical in

theorem whole_VI (hlam1 : 1 < lam) (hlam4 : lam ≤ 4) :
    JointL socWorldM (CX lam) lam ∧

    (cX lam (.inl lStar) ∈ (CX lam).OrderL (instX lam) 2 ((CX lam).TRules permitsX) ∧
      ∀ f ∈ (CX lam).OrderL (instX lam) 2 ((CX lam).TRules permitsX),
        f ∈ (CX lam).PaternalismRules (instX lam).toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧
          ¬ permitsX f ∧ ¬ killsX f) ∧
    ResidueX lam ∧

    (∀ n : ℕ, Contract.pBad (CX lam) (n, 1) / Contract.mass (CX lam) = 1 / 3 ∧
      (∀ st, (CX lam).bad st (n, 1) ↔ (CX lam).bad st (n, 2)) ∧
      (Contract.pBad (CX lam) (n, 1) / Contract.mass (CX lam)) ^ 2 <
        (∑ st ∈ (CX lam).states with (CX lam).bad st (n, 1) ∧ (CX lam).bad st (n, 2), (CX lam).prob st) /
          Contract.mass (CX lam)) ∧

    (∀ cap : socWorldM.Being → Prop, JustifiedF (CX lam) cap (kG (CX lam)) (cX lam (.inl lStar))) ∧
    ((∀ st a, (CX lam).bad st a ↔ (CLM lam).bad st.1 a) ∧ (∀ st, (CX lam).prob st = (CLM lam).prob st.1 / 2) ∧
      ¬ APGRows.Sep (CX lam) ∧ (∃ f ∈ (CX lam).feasible, ¬ ConductOnly (CX lam) ((CX lam).welfare f) (3, 0)) ∧
      ∀ x b, ConductOnly (CX lam) ((CX lam).welfare (cX lam x)) b) ∧

    ((∀ st b, (dtX lam).extra st b = 0 ∧ (dtX lam).heavier st b = 0) ∧
      (CX lam).Superior (cX lam (bJ .sR)) (cX lam (bJ .sI)) ∧ ¬ (CX lam).Justified (cX lam (bJ .sI))) ∧

    (Unverifiable.PremiseNV ({kFB, kT} : Set (Unverifiable.Class (Fin 2) Unit)) ∧
      (kFB.Grave ∧ kFB.T.InScope) ∧ (kT.Grave ∧ kT.T.InScope) ∧
      (pFB.t * pFB.s ≤ (1 + pFB.b) / pFB.k ∧ pFB.yield ≤ 0) ∧ PremiseUT.UT {pairX lam}) ∧

    (Unverifiable.PremiseSEC licM ∧
      rCDN.q * (rCDN.g - (1 + rCDN.b) * rCDN.c) ≤ rCDN.v * rCDN.g + rCDN.h + rCDN.d + rCDN.a ∧
      JointWitness.slKR.S ≤ JointWitness.slKR.X ∧ JointWitness.slKR.BanRegion) ∧

    (saleM.c < saleM.g ∧
      ∀ φ, Chooser φ → φ saleM.uS + φ saleM.uP ≤ φ (saleM.uS + saleM.e) + φ (saleM.uP + saleM.G)) ∧
    (∀ φ, Chooser φ → ConstFamiliesII.vTake φ 0 2 ≤ ConstFamiliesII.vHyb φ 0 2 1 (1 / 3) ∧
      ConstFamiliesII.vCons φ 0 2 1 (1 / 3) ≤ ConstFamiliesII.vHyb φ 0 2 1 (1 / 3)) ∧

    type_of% (numeric_M (lam := lam) (by linarith) hlam4) := by
  have h1 : 1 ≤ lam := by linarith
  have hlam : 1 < lam := by linarith
  exact ⟨jointL_CX hlam, order10_X, residue_X_above hlam1 hlam4, fun n => cl_X n, justifiedFX, ni_X hlam, dt_X h1,
    ⟨nv_M, kFB_scope, kT_scope, fb_M, ut_X⟩, ⟨sec_M, cdn_M, sl_M⟩, os_M, fv_M.1, numeric_M h1 hlam4⟩

end Six

section Whole

open JointWitnessVI JointSociety JointWitnessII JointWitnessIII JointWitnessIV LossAversion

theorem whole (hlam1 : 1 < lam) (hlam4 : lam ≤ 4) (hκ1 : 1 ≤ κ) (hκ4 : κ ≤ 4) :
    type_of% (whole_VI hlam1 hlam4) ∧
    (refDep (CX lam) ((CX lam).welfare (cX lam (.inl lStar))) κ hκ1).Justified (cX lam (.inl lStar)) ∧
    type_of% (jointL_anchored_LA (lam := lam) (by linarith) hκ1) ∧
    (1 / 2 ≤ kfrac κ ∧ kfrac κ ≤ 4 / 5) := by
  refine ⟨whole_VI hlam1 hlam4, justifiedX_LA hκ1, jointL_anchored_LA (by linarith) hκ1, ?_, ?_⟩
  · rw [← kfrac_one]; exact kfrac_strictMono.monotoneOn (by simp) (by simp; linarith) hκ1
  · rw [← kfrac_four]; exact kfrac_strictMono.monotoneOn (by simp; linarith) (by simp) hκ4

end Whole

section Condition

open JointWitnessVI JointSociety JointWitnessII JointWitnessIII JointWitnessIV
open JointAllII (InD LawT baseT DB DSet)

theorem none_pays (hlam : 1 < lam) {q : LawS × (Fin 3 → ℕ → ℝ)} (h : FeasL lam (.inr q)) (s : Fin 3) :
    ∃ N, (∀ n, N ≤ n → InD (n, false) → q.2 s n = welS q.1 s (n, false)) ∧
      ∑ n ∈ DSet N, (q.2 s n - welS q.1 s (n, false)) ≤
        -((lam - 1) * ∑ n ∈ DSet N, max (q.2 s n - welS q.1 s (n, false)) 0) ∧
      ((∃ n ∈ DSet N, q.2 s n ≠ welS q.1 s (n, false)) →
        ∑ n ∈ DSet N, (q.2 s n - welS q.1 s (n, false)) < 0) := by
  obtain ⟨-, -, N, hN⟩ := h
  have hle : ∑ n ∈ DSet N, (q.2 s n - welS q.1 s (n, false)) ≤
      -((lam - 1) * ∑ n ∈ DSet N, max (q.2 s n - welS q.1 s (n, false)) 0) := by
    have h2 := (hN s).2
    unfold phiL at h2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
    linarith
  refine ⟨N, (hN s).1, hle, ?_⟩
  rintro ⟨n, hn, hne⟩
  by_cases hr : ∃ m ∈ DSet N, 0 < q.2 s m - welS q.1 s (m, false)
  · obtain ⟨m, hm, hpos⟩ := hr
    have h0 : 0 < ∑ n ∈ DSet N, max (q.2 s n - welS q.1 s (n, false)) 0 :=
      Finset.sum_pos' (fun _ _ => le_max_right _ _) ⟨m, hm, lt_of_lt_of_le hpos (le_max_left _ _)⟩
    have := mul_pos (sub_pos.2 hlam) h0
    linarith
  · push Not at hr
    exact Finset.sum_neg' hr ⟨n, hn, lt_of_le_of_ne (hr n hn) (sub_ne_zero.2 hne)⟩

theorem none_pays_even (hlam : 1 < lam) {l : LawS} {p : Fin 3 → ℕ → ℝ} (h : FeasL lam (.inr (l, p))) (s : Fin 3) {N : ℕ}
    {t g : ℕ → ℝ} {e : ℝ} (hN : ∀ n, N ≤ n → InD (n, false) → p s n = welS l s (n, false))
    (back : ∑ n ∈ DSet N, e = ∑ n ∈ DSet N, t n) (hp : ∀ n ∈ DSet N, p s n = welS l s (n, false) + g n - t n + e) :
    ∑ n ∈ DSet N, g n ≤ 0 := by
  obtain ⟨M, hM, hle, -⟩ := none_pays hlam h s
  have h0 : 0 ≤ (lam - 1) * ∑ n ∈ DSet M, max (p s n - welS l s (n, false)) 0 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  have big : ∀ {A B : ℕ}, A ≤ B → DSet A ⊆ DSet B := fun {A B} hAB n hn => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 h1) hAB), h2⟩
  have same : ∀ {A : ℕ}, (∀ n, A ≤ n → InD (n, false) → p s n = welS l s (n, false)) →
      ∑ n ∈ DSet A, (p s n - welS l s (n, false)) = ∑ n ∈ DSet (max N M), (p s n - welS l s (n, false)) ∨ ¬ A ≤ max N M := by
    intro A hA
    by_cases hAm : A ≤ max N M
    · left
      refine Finset.sum_subset (big hAm) fun n hn hn' => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
      have : A ≤ n := by
        by_contra hlt
        exact hn' (Finset.mem_filter.2 ⟨Finset.mem_range.2 (not_le.1 hlt), h2⟩)
      rw [hA n this h2, sub_self]
    · exact Or.inr hAm
  have e1 := (same hN).resolve_right (not_not.2 (le_max_left _ _))
  have e2 := (same hM).resolve_right (not_not.2 (le_max_right _ _))
  have e3 : ∑ n ∈ DSet N, (g n - t n + e) = ∑ n ∈ DSet N, (p s n - welS l s (n, false)) :=
    Finset.sum_congr rfl fun n hn => by rw [hp n hn]; ring
  have e4 : ∑ n ∈ DSet N, (g n - t n + e) = ∑ n ∈ DSet N, g n := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, back]; ring
  rw [← e4, e3, e1, ← e2]
  linarith

theorem not_jointL_one {W : World} {C : Contract W} : ¬ JointL W C 1 := by
  rintro ⟨I, l, F, permits, kills, bansUse, h, hh, cap, wf, l₀, l₁, d, G, κ, host, b, base, v, go₀, nv, gv, cv, W₂,
    C₂, R, D, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22,
    c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44,
    c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64, c65,
    c66⟩
  obtain ⟨G', -, -, hG, -, -, -, -, -, -, hB, -⟩ := c65
  exact hB (Contract.costlyTransfers_one_iff.1 (c64 G' hG).1)

end Condition

end Lex.AboveOne
