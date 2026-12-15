import Lex.Unverifiable
import Lex.CoreExtSilence
import Lex.RankFree
import Lex.TortureSanction

open Finset

namespace Lex.AbstractPremises

section NV

open Unverifiable

variable {Ω E R : Type*} [Fintype Ω]

def withReport (T : Test Ω E) (r : Ω → R) : Test Ω (E × R) where
  p := T.p
  p_nonneg := T.p_nonneg
  succ := T.succ
  obs := fun ω => (T.obs ω, r ω)

def hardPart (C : E × R → Prop) : E → Prop := fun x => ∃ r', C (x, r')

def SelfInterested (T : Test Ω E) (r : Ω → R) (C : E × R → Prop) : Prop :=
  ∀ ω r', C (T.obs ω, r') → C (T.obs ω, r ω)

theorem certified_iff {T : Test Ω E} {r : Ω → R} {C : E × R → Prop} (h : SelfInterested T r C) (ω : Ω) :
    C ((withReport T r).obs ω) ↔ hardPart C (T.obs ω) :=
  ⟨fun hc => ⟨r ω, hc⟩, fun ⟨r', hc⟩ => h ω r' hc⟩

theorem wt_reported {T : Test Ω E} {r : Ω → R} {C : E × R → Prop} (h : SelfInterested T r C) :
    (withReport T r).wt C = T.wt (hardPart C) := by
  classical
  unfold Test.wt
  exact Finset.sum_congr (Finset.filter_congr fun ω _ => certified_iff h ω) fun _ _ => rfl

theorem hits_reported {T : Test Ω E} {r : Ω → R} {C : E × R → Prop} (h : SelfInterested T r C) :
    (withReport T r).hits C = T.hits (hardPart C) := by
  classical
  unfold Test.hits
  exact Finset.sum_congr (Finset.filter_congr fun ω _ => and_congr (certified_iff h ω) Iff.rfl) fun _ _ => rfl

theorem eff_reported_eq {T : Test Ω E} {r : Ω → R} {C : E × R → Prop} (h : SelfInterested T r C) :
    (withReport T r).eff C = T.eff (hardPart C) := by
  unfold Test.eff; rw [wt_reported h, hits_reported h]

theorem exists_selfInterested [Nonempty R] (T : Test Ω E) (C : E × R → Prop) :
    ∃ r : Ω → R, SelfInterested T r C := by
  classical
  refine ⟨fun ω => if h : ∃ r', C (T.obs ω, r') then h.choose else Classical.arbitrary R, ?_⟩
  intro ω r' hc
  have hx : ∃ r', C (T.obs ω, r') := ⟨r', hc⟩
  dsimp only
  rw [dif_pos hx]
  exact hx.choose_spec

theorem nv_reported_of_hard {K : Class Ω E} (hK : K.NV) {r : Ω → R} {C : E × R → Prop}
    (h : SelfInterested K.T r C) (hw : 0 < (withReport K.T r).wt C) :
    (withReport K.T r).eff C ≤ K.breakEven := by
  rw [eff_reported_eq h]
  exact hK _ (by rwa [wt_reported h] at hw)

theorem nv_iff_hard [Nonempty R] (K : Class Ω E) :
    (∀ (r : Ω → R) (C : E × R → Prop), SelfInterested K.T r C → 0 < (withReport K.T r).wt C →
        (withReport K.T r).eff C ≤ K.breakEven) ↔ K.NV := by
  constructor
  · intro h D hD
    let C : E × R → Prop := fun x => D x.1
    have hsi : ∀ r : Ω → R, SelfInterested K.T r C := fun r ω r' hc => hc
    have hhp : hardPart C = D := funext fun x => propext ⟨fun ⟨_, hc⟩ => hc, fun hd => ⟨Classical.arbitrary R, hd⟩⟩
    obtain ⟨r⟩ : Nonempty (Ω → R) := inferInstance
    have h1 := h r C (hsi r) (by rw [wt_reported (hsi r), hhp]; exact hD)
    rwa [eff_reported_eq (hsi r), hhp] at h1
  · intro hK r C h hw
    exact nv_reported_of_hard hK h hw

theorem honest_report_eff_one (T : Test Ω E) (hw : 0 < (withReport T T.succ).wt (fun x => x.2)) :
    (withReport T T.succ).eff (fun x => x.2) = 1 := by
  classical
  have e : (withReport T T.succ).hits (fun x => x.2) = (withReport T T.succ).wt (fun x => x.2) := by
    unfold Test.hits Test.wt
    refine Finset.sum_congr (Finset.filter_congr fun ω _ => ?_) fun _ _ => rfl
    exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  unfold Test.eff
  rw [e, div_self hw.ne']

end NV

section SEC

variable {ι : Type*}

noncomputable def avoiders (s : Finset ι) (v : ι → ℝ) (τ L : ℝ) : Finset ι := s.filter (fun i => v i < τ * L)

noncomputable def avoidLoss (s : Finset ι) (v m : ι → ℝ) (τ L : ℝ) : ℝ := ∑ i ∈ avoiders s v τ L, m i

theorem avoiders_zero (s : Finset ι) {v : ι → ℝ} (hv : ∀ i ∈ s, 0 ≤ v i) (L : ℝ) : avoiders s v 0 L = ∅ := by
  unfold avoiders
  rw [Finset.filter_eq_empty_iff]
  intro i hi
  simp only [zero_mul, not_lt]
  exact hv i hi

theorem avoidLoss_zero (s : Finset ι) {v : ι → ℝ} (hv : ∀ i ∈ s, 0 ≤ v i) (m : ι → ℝ) (L : ℝ) :
    avoidLoss s v m 0 L = 0 := by
  unfold avoidLoss; rw [avoiders_zero s hv L, Finset.sum_empty]

theorem avoidLoss_mono (s : Finset ι) (v : ι → ℝ) {m : ι → ℝ} (hm : ∀ i ∈ s, 0 ≤ m i) {L τ τ' : ℝ}
    (hL : 0 ≤ L) (h : τ ≤ τ') : avoidLoss s v m τ L ≤ avoidLoss s v m τ' L := by
  unfold avoidLoss avoiders
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ => hm i (Finset.mem_filter.1 hi).1
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_lt_of_le hi.2 (mul_le_mul_of_nonneg_right h hL)⟩

theorem oneoff_avoid_zero (s : Finset ι) {v : ι → ℝ} (hv : ∀ i ∈ s, 0 ≤ v i) (m : ι → ℝ) (L : ℝ) {τann : ℝ}
    (hann : τann = 0) : avoidLoss s v m τann L = 0 := by
  rw [hann]; exact avoidLoss_zero s hv m L

theorem oneoff_not_sec (Lc : Unverifiable.Licence) (havoid : Lc.avoid = 0) (henf : Lc.enforce = 0)
    (hg : 0 < Lc.gross) : ¬ Lc.SEC := by
  unfold Unverifiable.Licence.SEC Unverifiable.Licence.material
  rw [havoid, henf]; linarith

theorem sec_of_avoidance (Lc : Unverifiable.Licence) (s : Finset ι) (v m : ι → ℝ) {τ L : ℝ}
    (havoid : Lc.avoid = avoidLoss s v m τ L) (hcover : Lc.gross ≤ avoidLoss s v m τ L + Lc.enforce) : Lc.SEC := by
  unfold Unverifiable.Licence.SEC Unverifiable.Licence.material
  rw [havoid]; exact hcover

end SEC

section DT

theorem dt_of_saturation {ι S : Type*} (gain : ι → ℝ) (W : S → ℝ) {s r : S} {p : ℝ} (hp : 0 ≤ p)
    (hsat : W s ≤ W r) : {i | p * W r < gain i} ⊆ {i | p * W s < gain i} :=
  TortureSanction.offenders_subset gain (mul_le_mul_of_nonneg_left hsat hp)

theorem dt_of_expected_weight {ι S : Type*} (gain : ι → ℝ) (W : S → ℝ) {s r : S} {pS pR : ℝ}
    (h : pS * W s ≤ pR * W r) : {i | pR * W r < gain i} ⊆ {i | pS * W s < gain i} :=
  TortureSanction.offenders_subset gain h

end DT

section FV

variable {ι M Rp : Type*}

def ReportsBest (a : M → Rp → ℝ) (m : ι → M) (rep : ι → Rp) : Prop := ∀ i r', a (m i) r' ≤ a (m i) (rep i)

theorem award_pooled {a : M → Rp → ℝ} {m : ι → M} {rep : ι → Rp} (h : ReportsBest a m rep) {i j : ι}
    (hij : m i = m j) : a (m i) (rep i) = a (m j) (rep j) := by
  apply le_antisymm
  · rw [hij]; exact h j (rep i)
  · have := h i (rep j); rw [hij] at this ⊢; exact this

theorem fv_iff (s : Finset ι) (hs : s.Nonempty) (v : ι → ℝ) (A : ℝ) :
    (∀ i ∈ s, v i ≤ A) ↔ s.sup' hs v ≤ A :=
  (Finset.sup'_le_iff hs v).symm

theorem fv_of_kappa {v mv : ι → ℝ} {κ : ℝ} (hv : ∀ i, v i ≤ κ * mv i) (i : ι) : v i ≤ κ * mv i := hv i

theorem market_award_fails {κ mv : ℝ} (hκ : 1 < κ) (hm : 0 < mv) : ¬ κ * mv ≤ mv := by
  intro h; nlinarith

end FV

section CL

variable {Z : Type*}

theorem similar_nnc (s : Finset Z) (w p₁ p₂ : Z → ℝ) (hw : ∀ z ∈ s, 0 ≤ w z) (hsum : ∑ z ∈ s, w z = 1)
    (hsim : ∀ z ∈ s, ∀ z' ∈ s, 0 ≤ (p₁ z - p₁ z') * (p₂ z - p₂ z')) :
    (∑ z ∈ s, w z * p₁ z) * (∑ z ∈ s, w z * p₂ z) ≤ ∑ z ∈ s, w z * (p₁ z * p₂ z) := by
  have h0 : 0 ≤ ∑ z ∈ s, ∑ z' ∈ s, w z * w z' * ((p₁ z - p₁ z') * (p₂ z - p₂ z')) :=
    Finset.sum_nonneg fun z hz => Finset.sum_nonneg fun z' hz' =>
      mul_nonneg (mul_nonneg (hw z hz) (hw z' hz')) (hsim z hz z' hz')
  have e : ∀ z z', w z * w z' * ((p₁ z - p₁ z') * (p₂ z - p₂ z')) =
      (w z * (p₁ z * p₂ z)) * w z' + w z * (w z' * (p₁ z' * p₂ z')) - (w z * p₁ z) * (w z' * p₂ z')
        - (w z * p₂ z) * (w z' * p₁ z') := by intro z z'; ring
  simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul_sum, hsum] at h0
  linarith

theorem copies_nnc (s : Finset Z) (w p : Z → ℝ) (hw : ∀ z ∈ s, 0 ≤ w z) (hsum : ∑ z ∈ s, w z = 1) :
    (∑ z ∈ s, w z * p z) * (∑ z ∈ s, w z * p z) ≤ ∑ z ∈ s, w z * (p z * p z) :=
  similar_nnc s w p p hw hsum fun _ _ _ _ => mul_self_nonneg _

theorem notNegCorr_of_common_cause {W : World} {C : Contract W} {a₁ a₂ : W.Being} (s : Finset Z)
    (w p₁ p₂ : Z → ℝ) (hw : ∀ z ∈ s, 0 ≤ w z) (hsum : ∑ z ∈ s, w z = 1)
    (hsim : ∀ z ∈ s, ∀ z' ∈ s, 0 ≤ (p₁ z - p₁ z') * (p₂ z - p₂ z'))
    (h1 : RankFree.pBad C a₁ = ∑ z ∈ s, w z * p₁ z) (h2 : RankFree.pBad C a₂ = ∑ z ∈ s, w z * p₂ z)
    (h12 : RankFree.pBoth C a₁ a₂ = ∑ z ∈ s, w z * (p₁ z * p₂ z)) : RankFree.NotNegCorr C a₁ a₂ := by
  unfold RankFree.NotNegCorr; rw [h1, h2, h12]; exact similar_nnc s w p₁ p₂ hw hsum hsim

theorem anticoupled_not_nnc :
    ¬ ((∑ z ∈ (univ : Finset Bool), (1/2 : ℝ) * (if z then 1 else 0)) *
        (∑ z ∈ (univ : Finset Bool), (1/2 : ℝ) * (if z then 0 else 1)) ≤
      ∑ z ∈ (univ : Finset Bool), (1/2 : ℝ) * ((if z then 1 else 0) * (if z then 0 else 1))) := by
  norm_num [Fintype.sum_bool]

end CL

section OS

theorem os_of_voluntary (S : RankFree.Sale) {ĉ ε : ℝ} (hsell : ĉ ≤ S.p) (hc : S.c ≤ ĉ + ε) (hε : ε ≤ S.G) :
    S.c ≤ S.g := by
  unfold RankFree.Sale.G at hε; linarith

theorem voluntary_pareto (S : RankFree.Sale) (hc : S.c ≤ S.p) (hG : 0 ≤ S.G) :
    ∀ φ, Chooser φ → φ S.uS + φ S.uP ≤ φ (S.uS + S.e) + φ (S.uP + S.G) :=
  S.sale_pareto (by unfold RankFree.Sale.e; linarith) hG

end OS

section FEWFREE

theorem fewfree_of_anticipation {ξ m m₀ : ℝ} (hξ : 0 ≤ ξ) (hm : m ≤ m₀) (hb : ξ * (1 + m₀) < 1) :
    CoreExtSilence.expressRate ξ m < CoreExtSilence.silenceRate ξ := by
  unfold CoreExtSilence.expressRate CoreExtSilence.silenceRate
  nlinarith [mul_le_mul_of_nonneg_left hm hξ]

theorem fewfree_measured {ξ m : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1 / 4) (hm : m ≤ 2) :
    CoreExtSilence.expressRate ξ m < CoreExtSilence.silenceRate ξ :=
  fewfree_of_anticipation h0 hm (by nlinarith)

end FEWFREE

section ODF

theorem odf_of_reading {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 1 / 2 ≤ p) (hθ : 1 / 2 ≤ a / (a + b)) :
    b / (a + b) ≤ p := by
  have hab : 0 < a + b := by linarith
  have e : b / (a + b) = 1 - a / (a + b) := by field_simp; ring
  rw [e]; linarith

end ODF

section PD

variable {Ω I A : Type*}

theorem pd_of_no_private_info (val : I → A → ℝ) (f : I → A) (inf : Ω → I) (d : Ω → A) (good : Ω → Prop)
    (huniq : ∀ x a, (∀ a', val x a' ≤ val x a) → a = f x)
    (hgood : ∀ ω, good ω → ∀ a', val (inf ω) a' ≤ val (inf ω) (d ω)) :
    ∀ ω, d ω ≠ f (inf ω) → ¬ good ω :=
  fun ω hne hg => hne (huniq _ _ (hgood ω hg))

theorem private_info_departure :
    ∃ (val : Bool → Bool → ℝ) (f : Bool),
      (∀ a, (1/2) * val true a + (1/2) * val false a ≤ (1/2) * val true f + (1/2) * val false f) ∧
      val false f < val false (!f) := by
  refine ⟨fun x a => if x = a then 1 else 0, true, ?_, ?_⟩
  · intro a; cases a <;> norm_num
  · norm_num

end PD

end Lex.AbstractPremises
