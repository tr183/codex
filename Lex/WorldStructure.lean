import Lex.JointWitnessVI
import Lex.CoreExtSilence
import Lex.LambdaTC
import Lex.LambdaRatios
import Lex.JointAllBound

open Finset Filter

namespace Lex.WorldStructure

open Classical

open Unverifiable

structure Params where

  lam : ℝ

  kappa : ℝ

  xi : ℝ

  hz : ℝ

  dreadT : ℝ

  theta : ℝ
  lam_lo : 103 / 100 ≤ lam
  lam_hi : lam ≤ 4
  kappa_lo : 1 ≤ kappa
  kappa_hi : kappa ≤ 5 / 2
  xi_lo : 0 ≤ xi
  xi_hi : xi ≤ 1 / 4
  hz_lo : 1 / 10 ≤ hz
  hz_hi : hz ≤ 4 / 5
  dreadT_lo : 0 ≤ dreadT
  dreadT_hi : dreadT ≤ 1
  theta_lo : 61 / 100 ≤ theta
  theta_hi : theta ≤ 9 / 10

namespace Params

variable (p : Params)

theorem admitted : LambdaRatios.Admitted p.lam := ⟨p.lam_lo, p.lam_hi⟩

theorem one_lt_lam : 1 < p.lam := by linarith [p.lam_lo]

theorem one_le_lam : 1 ≤ p.lam := p.one_lt_lam.le

theorem lam_pos : 0 < p.lam := by linarith [p.lam_lo]

theorem fewfree {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    CoreExtSilence.expressRate p.xi m < CoreExtSilence.silenceRate p.xi :=
  CoreExtSilence.express_lower_of_lt_half p.xi_lo (by linarith [p.xi_hi]) hm1

theorem fewfree' {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) : p.xi * m < 1 - p.xi :=
  (CoreExtSilence.express_lower_iff p.xi m).1 (p.fewfree hm0 hm1)

theorem quota_band : 1 / 2 ≤ p.kappa / (1 + p.kappa) ∧ p.kappa / (1 + p.kappa) ≤ 5 / 7 := by
  have h1 := p.kappa_lo; have h2 := p.kappa_hi
  have hpos : 0 < 1 + p.kappa := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

theorem dreadT_lt_four : p.dreadT < 4 := by linarith [p.dreadT_hi]

theorem theta_ratio : 61 / 39 ≤ p.theta / (1 - p.theta) ∧ p.theta / (1 - p.theta) ≤ 9 := by
  have h1 := p.theta_lo; have h2 := p.theta_hi
  have hpos : 0 < 1 - p.theta := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

end Params

def NNC {W : Lex.World} (C : Contract W) (a a' : W.Being) : Prop :=
  Contract.pBad C a * Contract.pBad C a' ≤ RankFree.pBoth C a a' * Contract.mass C

theorem jointL_parts {W : Lex.World} {C : Contract W} {lam : ℝ} (hJ : JointWitnessII.JointL W C lam) :
    (∃ (I : Institutions C) (l : C.Law), C.Justified l ∧ Derived.PremisesV3 C I l) ∧
    BadMinority C ∧ Contract.Continues C ∧
    (∃ K : Control C, Corporations.ControlTogether C K) ∧
    (∃ D : Set W.Being, D.Infinite ∧ (∀ a ∈ D, W.kind a = .human) ∧ ∀ G : Finset W.Being, (∀ a ∈ G, a ∈ D) →
      Contract.CostlyTransfers C G lam ∧ Contract.WastefulTransfers C G lam) ∧
    (∀ G : Finset W.Being, Contract.Transfers C G → G.card ≤ 1) ∧
    (∀ a : W.Being, W.kind a = .human ∨ W.kind a = .merged) ∧
    (∃ a a' : W.Being, a ≠ a' ∧ W.lineage a = W.lineage a' ∧ W.kind a = .merged ∧ copies a = 2) := by
  obtain ⟨I, l, F, permits, kills, bansUse, h, hh, cap, wf, l₀, l₁, d, G, κ, host, b, base, v, go₀, nv, gv, cv, W₂,
    C₂, R, D, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22,
    c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44,
    c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64, c65,
    c66⟩ := hJ
  exact ⟨⟨I, l, c8, c9⟩, c10, c26, ⟨_, c44⟩, ⟨D, c62, c63, c64⟩, c66, c1, c3⟩

theorem nnc_of_together {W : Lex.World} {C : Contract W} {a a' : W.Being} (h : ∀ s, C.bad s a ↔ C.bad s a') :
    NNC C a a' := by
  have e1 : RankFree.pBoth C a a' = Contract.pBad C a := by
    unfold RankFree.pBoth Contract.pBad
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : C.bad s a
    · simp [h1, (h s).1 h1]
    · simp [h1]
  have e2 : Contract.pBad C a' = Contract.pBad C a := by
    unfold Contract.pBad
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : C.bad s a
    · simp [h1, (h s).1 h1]
    · have h2 : ¬ C.bad s a' := fun h' => h1 ((h s).2 h')
      simp [h1, h2]
  have hle : Contract.pBad C a ≤ Contract.mass C := by
    unfold Contract.pBad Contract.mass
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => (C.prob_pos s).le
  have h0 : 0 ≤ Contract.pBad C a := Finset.sum_nonneg fun s _ => (C.prob_pos s).le
  unfold NNC
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hle h0

structure OW where

  p : Params

  W : Lex.World

  C : Contract W

  env : ∃ (I : Institutions C) (l : C.Law), C.Justified l ∧ Derived.PremisesV3 C I l

  g3 : BadMinority C

  lossWeight : W.Being → ℝ
  hum_kappa : ∀ b, W.kind b = .human → lossWeight b = p.kappa
  nonhuman_kappa : ∀ b, W.kind b ≠ .human → lossWeight b = 1

  f : Contract.Continues C

  cl : ∀ a a', W.lineage a = W.lineage a' → NNC C a a'

  costly : ∃ D : Set W.Being, D.Infinite ∧ (∀ a ∈ D, W.kind a = .human) ∧ ∀ G : Finset W.Being, (∀ a ∈ G, a ∈ D) →
    Contract.CostlyTransfers C G p.lam ∧ Contract.WastefulTransfers C G p.lam

  polity : LambdaDerived.Impl.Polity
  polity_lam : polity.lam = p.lam
  ir : ∃ o, LambdaDerived.Impl.Meets4 o ∧ LambdaDerived.Impl.Feasible polity o

  sales : Set RankFree.Sale
  os : ∀ S ∈ sales, S.c < S.g

structure World extends OW where

  cap : W.Being → Prop

  NVΩ : Type
  [instΩ : Fintype NVΩ]
  NVX : Type
  classes : Set (Class NVΩ NVX)
  nv : PremiseNV classes

  torture : Set RulesAbove.PairModel
  torture_ne : torture.Nonempty
  torture_nv : ∀ M ∈ torture, (∃ T : RankedRules.Torture M.C M.lP M.lB, T.Unreliable) ∨
    ∃ I : CertInstance M, ∃ K ∈ classes, K.Grave ∧ K.T.InScope ∧ K.breakEven = I.breakEven ∧
      ∃ c : NVX → Prop, 0 < K.T.wt c ∧ K.T.eff c = 1 - I.e

  footbridges : Set OneOffKilling.Perm
  footbridges_nv : ∀ q ∈ footbridges, ∃ K ∈ classes, K.Grave ∧ K.T.InScope ∧ 0 < K.D ∧ K.h = K.D ∧ K.k = q.k ∧
    K.b = q.b ∧ ∃ c : NVX → Prop, 0 < K.T.wt c ∧ K.T.eff c = q.t * q.s

  licences : Set Licence
  sec : PremiseSEC licences

  donations : Set CompelledDonation.Regime
  donations_lic : ∀ R ∈ donations, cdnLicence R ∈ licences ∧ 0 ≤ R.d

  killings : Set (KillingRegime.KR × ℕ × ℕ)
  killings_lic : ∀ x ∈ killings, x.1.X = x.2.1 + x.2.2 ∧ slLicence x.1 x.2.1 x.2.2 ∈ licences ∧ 0 < x.1.d

  alterations : Set (FoundationsThree.Alter Unit)
  ua : ∀ R ∈ alterations, WelfareExclusions.AllPrefer R.s R.w WelfareExclusions.zero R.prior ∧
    WelfareExclusions.AllPrefer R.s R.w WelfareExclusions.zero R.after

attribute [instance] World.instΩ

def Derived (P : World → Prop) : Prop := ∀ w, P w

def Splits (P : World → Prop) : Prop := (∃ w, P w) ∧ ∃ w, ¬ P w

theorem not_splits_of_derived {P : World → Prop} (h : Derived P) : ¬ Splits P := fun ⟨_, w, hw⟩ => hw (h w)

namespace World

variable (w : World)

theorem badMinority : BadMinority w.C := w.g3

theorem continues : Contract.Continues w.C := w.f

theorem costlyTransfers : ∃ D : Set w.W.Being, D.Infinite ∧ (∀ a ∈ D, w.W.kind a = .human) ∧
    ∀ G : Finset w.W.Being, (∀ a ∈ G, a ∈ D) → Contract.CostlyTransfers w.C G w.p.lam :=
  let ⟨D, h1, h2, h3⟩ := w.costly
  ⟨D, h1, h2, fun G hG => (h3 G hG).1⟩

theorem notNegCorr (hP : Contract.mass w.C = 1) {a a' : w.W.Being} (hl : w.W.lineage a = w.W.lineage a') :
    RankFree.NotNegCorr w.C a a' := by
  have h := w.cl a a' hl
  unfold NNC at h
  rw [hP, mul_one] at h
  exact h

theorem ir_at_lam : ∃ P : LambdaDerived.Impl.Polity, P.lam = w.p.lam ∧
    ∃ o, LambdaDerived.Impl.Meets4 o ∧ LambdaDerived.Impl.Feasible P o :=
  ⟨w.polity, w.polity_lam, w.ir⟩

theorem cert_of_nv {M : RulesAbove.PairModel} (I : CertInstance M) {K : Class w.NVΩ w.NVX} (hK : K ∈ w.classes)
    (hg : K.Grave) (hs : K.T.InScope) (hbe : K.breakEven = I.breakEven) {c : w.NVX → Prop} (hw : 0 < K.T.wt c)
    (he : K.T.eff c = 1 - I.e) : 1 - I.e ≤ I.breakEven := by
  have := w.nv K hK hg hs c hw
  rw [he, hbe] at this
  exact this

theorem ut : PremiseUT.UT w.torture :=
  ut_of_nv fun M hM => (w.torture_nv M hM).imp id fun ⟨I, K, hK, hg, hs, hbe, c, hw, he⟩ =>
    ⟨I, w.cert_of_nv I hK hg hs hbe hw he⟩

theorem torture_ban : RulesAbove.PairModel.PermRejected w.torture ∧ ¬ RulesAbove.PairModel.BanRejected w.torture ∧
    (∀ M ∈ w.torture, M.C.Superior M.lB M.lP) ∧ ∀ M ∈ w.torture, RankedRules.Verdict M.C M.lB M.lP :=
  PremiseUT.ban_derived w.torture_ne w.ut

theorem fb {q : OneOffKilling.Perm} (hq : q ∈ w.footbridges) : q.t * q.s ≤ (1 + q.b) / q.k ∧ q.yield ≤ 0 := by
  obtain ⟨K, hK, hg, hs, hD, hhD, hk, hb, c, hw, he⟩ := w.footbridges_nv q hq
  have h := w.nv K hK hg hs c hw
  rw [he] at h
  refine fb_of_nv q hD ?_
  have e : K.breakEven = (1 + q.b) * K.D / (q.k * K.D) := by
    unfold Class.breakEven; rw [hhD, hk, hb]
  rw [e] at h; exact h

theorem cdn {R : CompelledDonation.Regime} (hR : R ∈ w.donations) :
    R.q * (R.g - (1 + R.b) * R.c) ≤ R.v * R.g + R.h + R.d + R.a :=
  cdn_of_sec R (w.sec _ (w.donations_lic R hR).1 trivial) (w.donations_lic R hR).2

theorem sl {x : KillingRegime.KR × ℕ × ℕ} (hx : x ∈ w.killings) : x.1.S ≤ x.1.X ∧ x.1.BanRegion := by
  obtain ⟨hX, hL, hd⟩ := w.killings_lic x hx
  exact ⟨sl_of_sec x.1 hX (w.sec _ hL trivial), sl_ban_of_sec x.1 hX w.licences w.sec hL hd⟩

theorem prefersG_iff_prefersH (hP : ∑ s ∈ w.C.states, w.C.prob s = 1) {u u' : w.C.State → w.W.Being → ℝ}
    (hu : ∀ b, w.cap b → ∀ s, HybridRisk.cmean w.C (APCommonFactor.kG w.C) u s b = HybridRisk.ex w.C u b)
    (hu' : ∀ b, w.cap b → ∀ s, HybridRisk.cmean w.C (APCommonFactor.kG w.C) u' s b = HybridRisk.ex w.C u' b) :
    APCommonFactor.PrefersF w.C w.cap (APCommonFactor.kG w.C) u u' ↔ HybridRisk.PrefersH w.C w.cap u u' :=
  APCommonFactor.prefersF_iff_prefersH_of_indep hP hu hu'

theorem superiorG_of_superiorH (hP : ∑ s ∈ w.C.states, w.C.prob s = 1) {u u' : w.C.State → w.W.Being → ℝ}
    (hu : ∀ b, w.cap b → ∀ s, HybridRisk.cmean w.C (APCommonFactor.kG w.C) u s b = HybridRisk.ex w.C u b)
    (hu' : ∀ b, w.cap b → ∀ s, HybridRisk.cmean w.C (APCommonFactor.kG w.C) u' s b = HybridRisk.ex w.C u' b)
    (h : HybridRisk.SuperiorH w.C w.cap u u') : APCommonFactor.SuperiorF w.C w.cap (APCommonFactor.kG w.C) u u' := by
  obtain ⟨h1, φ, hφ, h2⟩ := h
  refine ⟨(w.prefersG_iff_prefersH hP hu hu').2 h1, φ, hφ, ?_⟩
  filter_upwards [h2] with T hT
  rwa [APCommonFactor.valueF_eq_valueH_of_indep hP hu, APCommonFactor.valueF_eq_valueH_of_indep hP hu']

theorem not_transfers {G : Finset w.W.Being} (hG : 2 ≤ G.card) : ¬ Contract.Transfers w.C G := by
  obtain ⟨I, l, -, hp⟩ := w.env
  obtain ⟨b₁, h₁, b₂, h₂, hne⟩ := Finset.one_lt_card.1 hG
  exact JointAllBound.premisesV3_not_transfers hp h₁ h₂ hne

theorem transfers_within_reach :
    (∀ G : Finset w.W.Being, Contract.Transfers w.C G → G.card ≤ 1) ∧
    ∃ D : Set w.W.Being, D.Infinite ∧ ∀ G : Finset w.W.Being, (∀ a ∈ G, a ∈ D) →
      Contract.CostlyTransfers w.C G w.p.lam := by
  refine ⟨fun G hG => ?_, ?_⟩
  · by_contra h
    exact w.not_transfers (by omega) hG
  · obtain ⟨D, h1, -, h3⟩ := w.costly
    exact ⟨D, h1, fun G hG => (h3 G hG).1⟩

theorem lam_ge_one_of_scarcity {ι : Type} [Fintype ι] (E : LambdaDerived.Economy ι) {x : LambdaDerived.Scheme ι}
    (hB : E.Balanced x) : E.received x ≤ E.paid x ∧ 1 ≤ w.p.lam :=
  ⟨E.lam_ge_one x hB, w.p.one_le_lam⟩

theorem lossWeight_human {b : w.W.Being} (hb : w.W.kind b = .human) : w.lossWeight b = w.p.kappa := w.hum_kappa b hb

theorem lossWeight_nonhuman {b : w.W.Being} (hb : w.W.kind b ≠ .human) : w.lossWeight b = 1 := w.nonhuman_kappa b hb

theorem tc_not_zero (t : LambdaTC.TCosts) (ht : t.lam = w.p.lam) : ¬ t.Zero := fun h => by
  have := (LambdaTC.TCosts.lam_eq_one_iff t).2 h
  linarith [w.p.one_lt_lam]

theorem lam_ne_one : w.p.lam ≠ 1 := ne_of_gt w.p.one_lt_lam

theorem theta_ne_blackstone : w.p.theta ≠ 10 / 11 := by
  intro h; have := w.p.theta_hi; rw [h] at this; norm_num at this

theorem quota_condition {n q b : ℝ} (hb : 0 < b) :
    w.p.kappa * b * n < (w.p.kappa * b + b) * q ↔ w.p.kappa / (1 + w.p.kappa) * n < q := by
  have hk : 0 < 1 + w.p.kappa := by linarith [w.p.kappa_lo]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hk]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem simple_majority_fails (hκ : 3 / 2 ≤ w.p.kappa) {n q b : ℝ} (hn : 0 ≤ n) (hb : 0 < b) (hq : q ≤ 3 / 5 * n) :
    ¬ w.p.kappa * b * n < (w.p.kappa * b + b) * q := by
  rw [w.quota_condition hb]
  have hk : 0 < 1 + w.p.kappa := by linarith
  have : 3 / 5 ≤ w.p.kappa / (1 + w.p.kappa) := by rw [le_div_iff₀ hk]; linarith
  intro h; nlinarith

end World

theorem jointL_no_intermediateCL {W : Lex.World} {C : Contract W} {lam : ℝ} (hJ : JointWitnessII.JointL W C lam)
    {a a' : W.Being} (hl : W.lineage a = W.lineage a') :
    RankFree.pBoth C a a' = Contract.pBad C a := by
  obtain ⟨K, hK⟩ := (jointL_parts hJ).2.2.2.1
  unfold RankFree.pBoth Contract.pBad
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : C.bad s a
  · simp [h1, (hK.lineageControl.together s a a' hl).1 h1]
  · simp [h1]

theorem jointL_no_animal {W : Lex.World} {C : Contract W} {lam : ℝ} (hJ : JointWitnessII.JointL W C lam)
    (b : W.Being) : W.kind b ≠ .animal ∧ W.kind b ≠ .ai := by
  rcases (jointL_parts hJ).2.2.2.2.2.2.1 b with h | h <;> rw [h] <;> exact ⟨by decide, by decide⟩

theorem clm_sep (lam : ℝ) : APGRows.Sep (JointWitnessIV.CLM lam) :=
  JointWitnessV.sep_contractL lam _

theorem mass_CX (lam : ℝ) : Contract.mass (JointWitnessVI.CX lam) = 3 := by
  unfold Contract.mass
  show ∑ st ∈ (JointWitnessIV.CLM lam).states ×ˢ (Finset.univ : Finset (Fin 2)),
    (JointWitnessIV.CLM lam).prob st.1 / 2 = 3
  rw [JointWitnessVI.sum_coin (fun st => (JointWitnessIV.CLM lam).prob st.1 / 2)]
  have := JointWitnessIV.massM (lam := lam)
  unfold Contract.mass at this
  rw [← this]
  exact Finset.sum_congr rfl fun s _ => by ring

noncomputable def paramsAt (lam : ℝ) (h1 : 103 / 100 ≤ lam) (h4 : lam ≤ 4) : Params where
  lam := lam
  kappa := 3 / 2
  xi := 1 / 10
  hz := 1 / 2
  dreadT := 0
  theta := 9 / 10
  lam_lo := h1
  lam_hi := h4
  kappa_lo := by norm_num
  kappa_hi := by norm_num
  xi_lo := by norm_num
  xi_hi := by norm_num
  hz_lo := by norm_num
  hz_hi := by norm_num
  dreadT_lo := le_rfl
  dreadT_hi := by norm_num
  theta_lo := by norm_num
  theta_hi := le_rfl

open JointWitnessIV in

noncomputable def one (lam : ℝ) (h1 : 103 / 100 ≤ lam) (h4 : lam ≤ 4) : World where
  p := paramsAt lam h1 h4
  W := socWorldM
  C := JointWitnessVI.CX lam
  env := (jointL_parts (JointWitnessVI.jointL_CX (lam := lam) (by linarith))).1
  g3 := (jointL_parts (JointWitnessVI.jointL_CX (lam := lam) (by linarith))).2.1
  f := (jointL_parts (JointWitnessVI.jointL_CX (lam := lam) (by linarith))).2.2.1
  cl := fun a a' hl => by
    obtain ⟨K, hK⟩ := (jointL_parts (JointWitnessVI.jointL_CX (lam := lam) (by linarith))).2.2.2.1
    exact nnc_of_together fun s => hK.lineageControl.together s a a' hl
  costly := (jointL_parts (JointWitnessVI.jointL_CX (lam := lam) (by linarith))).2.2.2.2.1
  lossWeight := fun b => if socWorldM.kind b = .human then 3 / 2 else 1
  hum_kappa := fun b hb => by
    show (if socWorldM.kind b = .human then (3 / 2 : ℝ) else 1) = 3 / 2
    rw [if_pos hb]
  nonhuman_kappa := fun b hb => by
    show (if socWorldM.kind b = .human then (3 / 2 : ℝ) else 1) = 1
    rw [if_neg hb]
  cap := fun _ => True
  polity := Classical.choose (numeric_M (lam := lam) (by linarith) h4).1
  polity_lam := (Classical.choose_spec (numeric_M (lam := lam) (by linarith) h4).1).1
  ir := (Classical.choose_spec (numeric_M (lam := lam) (by linarith) h4).1).2
  NVΩ := Fin 2
  instΩ := inferInstance
  NVX := Unit
  classes := {kFB, kT}
  nv := nv_M
  torture := {JointWitnessVI.pairX lam}
  torture_ne := Set.singleton_nonempty _
  torture_nv := fun M hM => by
    rw [Set.mem_singleton_iff] at hM
    subst hM
    exact Or.inl ⟨JointWitnessVI.tortureX lam, fun _ => le_rfl⟩
  footbridges := {pFB}
  footbridges_nv := fun q hq => by
    rw [Set.mem_singleton_iff] at hq
    subst hq
    have hw : 0 < testFB.wt (fun _ => True) := by rw [wt_unit, if_pos trivial]; simp [testFB]; norm_num
    refine ⟨kFB, by simp, kFB_scope.1, kFB_scope.2, by norm_num [kFB], rfl, rfl, rfl, fun _ => True, hw, ?_⟩
    change testFB.eff (fun _ => True) = _
    rw [eff_FB _ hw]; norm_num [pFB]
  licences := licM
  sec := sec_M
  donations := {rCDN}
  donations_lic := fun R hR => by
    rw [Set.mem_singleton_iff] at hR
    subst hR
    exact ⟨Set.mem_insert _ _, by norm_num [rCDN]⟩
  killings := {(JointWitness.slKR, 1, 0)}
  killings_lic := fun x hx => by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨by norm_num [JointWitness.slKR], ?_, by norm_num [JointWitness.slKR]⟩
    show _ ∈ ({cdnLicence rCDN, slLicence JointWitness.slKR 1 0} : Set Licence)
    simp
  sales := {saleM}
  os := fun S hS => by
    rw [Set.mem_singleton_iff] at hS
    subst hS
    exact os_M.1
  alterations := {Classical.choose (numeric_M (lam := lam) (by linarith) h4).2.2.1}
  ua := fun R hR => by
    rw [Set.mem_singleton_iff] at hR
    subst hR
    exact Classical.choose_spec (numeric_M (lam := lam) (by linarith) h4).2.2.1

theorem nonempty : Nonempty World := ⟨one 2 (by norm_num) (by norm_num)⟩

theorem exists_at {lam : ℝ} (h1 : 103 / 100 ≤ lam) (h4 : lam ≤ 4) : ∃ w : World, w.p.lam = lam :=
  ⟨one lam h1 h4, rfl⟩

theorem one_nontrivial {lam : ℝ} (h1 : 103 / 100 ≤ lam) (h4 : lam ≤ 4) :
    (one lam h1 h4).classes.Nonempty ∧ (one lam h1 h4).torture.Nonempty ∧ (one lam h1 h4).footbridges.Nonempty ∧
      (one lam h1 h4).donations.Nonempty ∧ (one lam h1 h4).killings.Nonempty ∧ (one lam h1 h4).sales.Nonempty ∧
      ∃ a a' : (one lam h1 h4).W.Being, a ≠ a' ∧ (one lam h1 h4).W.lineage a = (one lam h1 h4).W.lineage a' :=
  ⟨⟨JointWitnessIV.kFB, Set.mem_insert _ _⟩, Set.singleton_nonempty _, Set.singleton_nonempty _,
    Set.singleton_nonempty _, Set.singleton_nonempty _, Set.singleton_nonempty _,
    let ⟨a, a', h, hl, _⟩ := (jointL_parts (JointWitnessVI.jointL_CX (lam := lam) (by linarith))).2.2.2.2.2.2.2
    ⟨a, a', h, hl⟩⟩

theorem one_has_nature {lam : ℝ} (h1 : 103 / 100 ≤ lam) (h4 : lam ≤ 4) :
    ¬ APGRows.Sep (one lam h1 h4).C ∧
      ∃ f ∈ (one lam h1 h4).C.feasible, ∃ b, ¬ APCommonFactor.ConductOnly (one lam h1 h4).C ((one lam h1 h4).C.welfare f) b := by
  obtain ⟨-, -, hsep, ⟨f, hf, hn⟩, -⟩ := JointWitnessVI.ni_X (lam := lam) (by linarith)
  exact ⟨hsep, f, hf, _, hn⟩

end Lex.WorldStructure
