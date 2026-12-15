import Lex.RankedRules
import Lex.PremiseUT
import Lex.TortureSanction
import Lex.VeilRanked
import Lex.PersonalRights
import Lex.Policing
import Lex.Checks
import Lex.Cyberspace
import Lex.SettledFamilies

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A24

variable {W : World}

def C24_1 (C : Contract W) : Prop :=
  ∀ (lT lB : C.Law) (M : RankedRules.Torture C lT lB), M.Unreliable → RankedRules.Verdict C lB lT

theorem C24_1_iff (C : Contract W) : C24_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ M hU => M.ban_verdict hU⟩

end A24

section A24b

def C24_1_UT : Prop :=
  ∀ S : Set RulesAbove.PairModel, S.Nonempty → PremiseUT.UT S → ∀ M ∈ S, RankedRules.Verdict M.C M.lB M.lP

theorem C24_1_UT_iff : C24_1_UT ↔ True :=
  ⟨fun _ => trivial, fun _ _ hne hUT => (PremiseUT.ban_derived hne hUT).2.2.2⟩

end A24b

section A24c

variable {W : World}

def C24_2 (C : Contract W) : Prop :=
  ∀ (lT lR : C.Law) (R : TortureSanction.Regime C lT lR), lR ∈ C.feasible →
    (∀ s b, R.extra s b = 0 ∧ R.heavier s b = 0) → (∃ s b, 0 < R.gain s b) →
    C.Superior lR lT ∧ ¬ C.Justified lT

theorem C24_2_iff (C : Contract W) : C24_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R hR h0 hpos => ⟨R.superior_of_ds h0 hpos, R.not_justified_of_ds hR h0 hpos⟩⟩

def C24_5 (C : Contract W) : Prop :=
  ∀ (lS lR : C.Law) (p o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ) (lo hi c e S D : ℝ),
    Contract.Exception C lS lR p G A hon → Contract.Banded C lS lR lo hi → lo < hi →
    (∀ s, ¬ C.bad s p → hon s ≤ PersonalRights.useGain c e S D) → Contract.pBad C o ≤ Contract.pBad C p → 0 < A →
    VeilRanked.Region (PersonalRights.useGain c e S D) (Contract.pBad C o / Contract.mass C) A →
    RankedRules.Verdict C lR lS

theorem C24_5_iff (C : Contract W) : C24_5 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hE hB hlh hcert hpo hA hreg =>
    VeilRanked.private_rescue_rejected hE hB hlh hcert hpo hA hreg⟩

end A24c

section A25

variable {W : World}

def C25_1 (C : Contract W) (compt : C.State → W.Being → Prop) (altered : C.Law → C.State → W.Being → Prop) : Prop :=
  ∀ (V : PersonalRights.ValuesJudged C compt altered) (lA lN : C.Law) (k b : W.Being), W.actor k → lN ∈ C.feasible →
    (∀ s, C.welfare lA s b ≤ C.welfare lN s b) →
    (∀ s, C.bad s k → altered lA s b ∧ ¬ altered lN s b ∧ compt s b ∧ V.prior lA s b < V.after lN s b) →
    (∀ s c, c ≠ b → C.welfare lA s c ≤ C.welfare lN s c) → ¬ C.Justified lA

theorem C25_1_iff (C : Contract W) (compt : C.State → W.Being → Prop)
    (altered : C.Law → C.State → W.Being → Prop) : C25_1 C compt altered ↔ True :=
  ⟨fun _ => trivial, fun _ V _ _ _ _ hk hN hle hbad hothers =>
    PersonalRights.alteration_rejected V hk hN hle hbad hothers⟩

def C25_1_content (C : Contract W) (compt : C.State → W.Being → Prop)
    (altered : C.Law → C.State → W.Being → Prop) : Prop :=
  ∀ (V : PersonalRights.ValuesJudged C compt altered) (lA lN : C.Law) (s : C.State) (b : W.Being),
    altered lA s b → ¬ altered lN s b → compt s b → V.prior lA s b < V.after lN s b →
    C.welfare lA s b < C.welfare lN s b

theorem C25_1_content_iff (C : Contract W) (compt : C.State → W.Being → Prop)
    (altered : C.Law → C.State → W.Being → Prop) : C25_1_content C compt altered ↔ True :=
  ⟨fun _ => trivial, fun _ V _ _ _ _ hA hN hc hp => V.harm hA hN hc hp⟩

end A25

section A26

variable {W : World}

def C26_2 (C : Contract W) (holder : C.Office → W.Being) (K : Control C) : Prop :=
  Checks.CheckPremiseC C holder K → ∀ (l : C.Law), C.Justified l → ∀ a : C.Act, C.coercive a →
    ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a

theorem C26_2_iff (C : Contract W) (holder : C.Office → W.Being) (K : Control C) : C26_2 C holder K ↔ True :=
  ⟨fun _ => trivial, fun _ P _ h _ ha => Policing.search_needs_concurrence h P ha⟩

def C26_2_indep (C : Contract W) (holder : C.Office → W.Being) : Prop :=
  ∀ (lP lW : C.Law) (R : Checks.Remedy C holder lP lW),
    (∀ s, C.bad s (holder R.acting) → C.bad s (holder R.checking)) → ¬ C.Superior lW lP

theorem C26_2_indep_iff (C : Contract W) (holder : C.Office → W.Being) : C26_2_indep C holder ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R h => Checks.dependent_warrant_not_superior R h⟩

end A26

section A26b

def C26_2_rises : Prop :=
  ∀ (φ : ℝ → ℝ), StrictMono φ → ∀ χA χV wA wV c c' h : ℝ, 0 < χA → 0 < χV * (φ wV - φ (wV - h)) → c < c' →
    DueProcess.measureThr φ χA χV wA wV c h < DueProcess.measureThr φ χA χV wA wV c' h

theorem C26_2_rises_iff : C26_2_rises ↔ True :=
  ⟨fun _ => trivial, fun _ _ hφ _ _ _ _ _ _ _ hχA hD hcc => Policing.measureThr_strictMono hφ hχA hD hcc⟩

end A26b

section A26c

variable {W : World}

def C26_2_conv (C : Contract W) : Prop :=
  ∀ (E E' : Type) [DecidableEq E] [DecidableEq E'] (Tm : DueProcess.Trial C E) (Tc : DueProcess.Trial C E'),
    Tm.accused = Tc.accused → Tm.victim = Tc.victim → Tm.wA = Tc.wA → Tm.wV = Tc.wV → Tm.harm = Tc.harm →
    Tm.pen ≤ Tc.pen → ∀ φ : ℝ → ℝ, Monotone φ → 0 < C.chance Tc.victim * (φ Tc.wV - φ (Tc.wV - Tc.harm)) →
    Tm.tOf φ ≤ Tc.tOf φ

theorem C26_2_conv_iff (C : Contract W) : C26_2_conv C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ Tm Tc hA hV hwA hwV hh hpen _ hφ hD =>
    Policing.measure_le_conviction Tm Tc hA hV hwA hwV hh hpen hφ hD⟩

def C26_3 (C : Contract W) (holder : C.Office → W.Being) : Prop :=
  ∀ (lP lW : C.Law) (R : Checks.Remedy C holder lP lW), R.gain < R.burden → ¬ C.Superior lW lP

theorem C26_3_iff (C : Contract W) (holder : C.Office → W.Being) : C26_3 C holder ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R hw => Policing.exigent_no_warrant R hw⟩

def C26_4 (C : Contract W) : Prop :=
  ∀ (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ) (lo hi : ℝ),
    Contract.Exception C lS lR o G A hon → Contract.Banded C lS lR lo hi → lo < hi →
    (∀ s, ¬ C.bad s o → hon s ≤ 0) → 0 < A → lR ∈ C.feasible → C.Superior lR lS ∧ ¬ C.Justified lS

theorem C26_4_iff (C : Contract W) : C26_4 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ hE hB hlh hh hA hR => Policing.massSurveillance_rejected hE hB hlh hh hA hR⟩

def C26_4_query (C : Contract W) (I : Institutions C) (t : ℝ) : Prop :=
  ∀ (lC lU : C.Law) (a : C.Act), Contract.stepFreedom C I {l | C.Justified l} = {lC, lU} →
    Contract.CheckedC C I.holder I.toControl lC → C.coercive a →
    (∀ o o', o ∈ C.needs lU a → o' ∈ C.needs lU a → I.toControl.Same (I.holder o) (I.holder o')) →
    C.Cascade I t = {lC}

theorem C26_4_query_iff (C : Contract W) (I : Institutions C) (t : ℝ) : C26_4_query C I t ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ h2 hC ha hU => SettledFamilies.checks_settle_unilateral h2 hC ha hU⟩

def C26_5 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (a d : W.Being), l' ∈ C.feasible → Speech.Exposure C l l' a d →
    Speech.DirectHarmOnly C l l' d ∅ → ¬ C.Justified l

theorem C26_5_iff (C : Contract W) : C26_5 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ hf he hD => Policing.retention_rejected hf he hD⟩

def C26_6 (C : Contract W) (holder : C.Office → W.Being) (K : Control C) : Prop :=
  (Checks.CheckPremiseC C holder K → ∀ (l : C.Law), C.Justified l → ∀ a : C.Act, C.coercive a →
    ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) ∧
  ∀ (lP lW : C.Law) (R : Checks.Remedy C holder lP lW),
    (∀ s, C.bad s (holder R.acting) → C.bad s (holder R.checking)) → ¬ C.Superior lW lP

theorem C26_6_iff (C : Contract W) (holder : C.Office → W.Being) (K : Control C) : C26_6 C holder K ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun P _ h _ ha => Cyberspace.hardware_search_needs_warrant h P ha,
    fun _ _ R h => Cyberspace.host_consent_no_warrant R h⟩⟩

end A26c

end Const
end Qual
end Clauses
end Lex
