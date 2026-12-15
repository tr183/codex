import Lex.PremiseUT
import Lex.OneOffKilling
import Lex.EvidenceBreakpoint
import Lex.CompelledDonation

open Finset Set

namespace Lex.Unverifiable

structure Test (Ω X : Type*) [Fintype Ω] where
  p : Ω → ℝ
  p_nonneg : ∀ ω, 0 ≤ p ω
  succ : Ω → Prop
  obs : Ω → X

namespace Test

variable {Ω X : Type*} [Fintype Ω] (T : Test Ω X)

open Classical in

noncomputable def wt (C : X → Prop) : ℝ := ∑ ω ∈ univ.filter (fun ω => C (T.obs ω)), T.p ω

open Classical in

noncomputable def hits (C : X → Prop) : ℝ := ∑ ω ∈ univ.filter (fun ω => C (T.obs ω) ∧ T.succ ω), T.p ω

noncomputable def eff (C : X → Prop) : ℝ := T.hits C / T.wt C

open Classical in
theorem wt_sub_hits (C : X → Prop) :
    T.wt C - T.hits C = ∑ ω ∈ univ.filter (fun ω => C (T.obs ω) ∧ ¬ T.succ ω), T.p ω := by
  unfold wt hits
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h1 : C (T.obs ω) <;> by_cases h2 : T.succ ω <;> simp [h1, h2]

theorem hits_nonneg (C : X → Prop) : 0 ≤ T.hits C := by
  unfold hits; exact Finset.sum_nonneg fun ω _ => T.p_nonneg ω

theorem hits_le_wt (C : X → Prop) : T.hits C ≤ T.wt C := by
  have h := T.wt_sub_hits C
  have : 0 ≤ T.wt C - T.hits C := by rw [h]; exact Finset.sum_nonneg fun ω _ => T.p_nonneg ω
  linarith

theorem eff_nonneg (C : X → Prop) : 0 ≤ T.eff C :=
  div_nonneg (T.hits_nonneg C) (le_trans (T.hits_nonneg C) (T.hits_le_wt C))

theorem eff_le_one (C : X → Prop) : T.eff C ≤ 1 := by
  unfold eff
  rcases (le_trans (T.hits_nonneg C) (T.hits_le_wt C)).lt_or_eq with h | h
  · rw [div_le_one h]; exact T.hits_le_wt C
  · rw [← h, div_zero]; norm_num

def Settles (x : X) : Prop := ∀ ω, T.obs ω = x → 0 < T.p ω → T.succ ω

def Verifiable : Prop := ∃ x, 0 < T.wt (· = x) ∧ T.Settles x

def InScope : Prop := ¬ T.Verifiable

theorem eff_one_of_settles {x : X} (hw : 0 < T.wt (· = x)) (hs : T.Settles x) : T.eff (· = x) = 1 := by
  classical
  have h0 : T.wt (· = x) - T.hits (· = x) = 0 := by
    rw [T.wt_sub_hits]
    refine Finset.sum_eq_zero fun ω hω => ?_
    rw [Finset.mem_filter] at hω
    by_contra hne
    exact hω.2.2 (hs ω hω.2.1 (lt_of_le_of_ne (T.p_nonneg ω) (Ne.symm hne)))
  unfold eff
  rw [show T.hits (· = x) = T.wt (· = x) by linarith, div_self hw.ne']

theorem eff_lt_one_of_inScope (hS : T.InScope) {C : X → Prop} (hw : 0 < T.wt C) : T.eff C < 1 := by
  classical

  obtain ⟨ω, hω, hp⟩ : ∃ ω, C (T.obs ω) ∧ 0 < T.p ω := by
    by_contra hc
    push Not at hc
    have : T.wt C ≤ 0 := by
      unfold wt
      exact Finset.sum_nonpos fun ω hω => hc ω (Finset.mem_filter.1 hω).2
    linarith

  have hwx : 0 < T.wt (· = T.obs ω) := by
    unfold wt
    exact lt_of_lt_of_le hp (Finset.single_le_sum (f := T.p) (fun i _ => T.p_nonneg i)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩))
  have hns : ¬ T.Settles (T.obs ω) := fun hs => hS ⟨_, hwx, hs⟩
  unfold Settles at hns
  push Not at hns
  obtain ⟨ω', hobs, hp', hf⟩ := hns
  have hgap : T.p ω' ≤ T.wt C - T.hits C := by
    rw [T.wt_sub_hits]
    exact Finset.single_le_sum (f := T.p) (fun i _ => T.p_nonneg i)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hobs]; exact hω, hf⟩)
  unfold eff
  rw [div_lt_one hw]
  linarith

theorem verifiable_iff : T.Verifiable ↔ ∃ C : X → Prop, 0 < T.wt C ∧ T.eff C = 1 := by
  constructor
  · rintro ⟨x, hw, hs⟩
    exact ⟨_, hw, T.eff_one_of_settles hw hs⟩
  · rintro ⟨C, hw, he⟩
    by_contra hS
    exact absurd he (T.eff_lt_one_of_inScope hS hw).ne

end Test

def glv (n V U h D d : ℝ) (φ : ℝ → ℝ) : ℝ :=
  V * φ (-(h + d)) + U * φ (-(D + d)) + (n - V - U) * φ (-d)

open KillingRegime in

theorem grave_ban {n V U P h D d : ℝ} (hD : 0 < D) (hDh : D ≤ h) (hV : 0 ≤ V) (hU : 0 ≤ U) (hVU : V + U ≤ n)
    (hd : 0 ≤ d) (hy : P * D ≤ V * h + U * D) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    glv n V U h D d φ ≤ bv n P D φ := by
  unfold glv bv
  have m1 : φ (-(h + d)) ≤ φ (-h) := hφ.1 (by linarith)
  have m2 : φ (-(D + d)) ≤ φ (-D) := hφ.1 (by linarith)
  have m3 : φ (-d) ≤ φ 0 := hφ.1 (by linarith)
  have tp := three_point hφ (x := 0) (y := D) (z := h) hD.le hDh (by linarith)
  simp only [neg_zero] at tp
  have ha : 0 ≤ φ 0 - φ (-D) := by have := hφ.1 (show -D ≤ 0 by linarith); linarith

  have key : h * (φ 0 - φ (-D)) ≤ D * (φ 0 - φ (-h)) := by nlinarith
  have s1 := mul_le_mul_of_nonneg_left key hV
  have s2 := mul_le_mul_of_nonneg_left hy ha
  have e1 := mul_le_mul_of_nonneg_left m1 hV
  have e2 := mul_le_mul_of_nonneg_left m2 hU
  have e3 := mul_le_mul_of_nonneg_left m3 (show 0 ≤ n - V - U by linarith)

  have hD' : 0 ≤ D * (V * (φ 0 - φ (-h)) + U * (φ 0 - φ (-D)) - P * (φ 0 - φ (-D))) := by nlinarith
  have hfin : P * (φ 0 - φ (-D)) ≤ V * (φ 0 - φ (-h)) + U * (φ 0 - φ (-D)) := by
    by_contra hc; push Not at hc
    have : D * (V * (φ 0 - φ (-h)) + U * (φ 0 - φ (-D)) - P * (φ 0 - φ (-D))) < 0 :=
      mul_neg_of_pos_of_neg hD (by linarith)
    linarith
  nlinarith

open KillingRegime in

theorem grave_ban_iff {n V U P h D : ℝ} (hD : 0 < D) (hDh : D ≤ h) (hV : 0 ≤ V) (hU : 0 ≤ U) (hVU : V + U ≤ n) :
    (∀ φ, Chooser φ → glv n V U h D 0 φ ≤ bv n P D φ) ↔ P * D ≤ V * h + U * D := by
  constructor
  · intro H
    have := H id chooser_id
    simp only [glv, bv, id, add_zero, neg_zero] at this
    linarith
  · intro hy φ hφ
    exact grave_ban hD hDh hV hU hVU le_rfl hy hφ

open KillingRegime in

theorem nongrave_split {n V U P h D : ℝ} (h0 : 0 ≤ h) (hhD : h < D) (hUP : U < P)
    (hy : P * D < V * h + U * D) :
    bv n P D id > glv n V U h D 0 id ∧
      bv n P D (fun z => min z (-h)) < glv n V U h D 0 (fun z => min z (-h)) := by
  refine ⟨?_, ?_⟩
  · simp only [glv, bv, id, add_zero, neg_zero]; linarith
  · simp only [glv, bv, add_zero, neg_zero]
    rw [min_self, min_eq_left (show -D ≤ -h by linarith), min_eq_right (show -h ≤ (0 : ℝ) by linarith)]
    nlinarith

structure Act where
  k : ℝ
  D : ℝ
  h : ℝ
  b : ℝ
  t : ℝ
  s : ℝ
  k_pos : 0 < k
  D_pos : 0 < D
  h_nonneg : 0 ≤ h
  b0 : 0 ≤ b
  t0 : 0 ≤ t
  t1 : t ≤ 1
  s0 : 0 ≤ s
  s1 : s ≤ 1

namespace Act

variable (a : Act)

def eff : ℝ := a.t * a.s

noncomputable def breakEven : ℝ := (1 + a.b) * a.h / (a.k * a.D)

def Grave : Prop := a.D ≤ a.h

theorem harm_le_iff {N : ℝ} (hN : 0 < N) :
    a.eff ≤ a.breakEven ↔
      (N * (a.t * a.k)) * a.D ≤ (N * (1 + a.b)) * a.h + (N * (a.t * (1 - a.s) * a.k)) * a.D := by
  have hkD : 0 < a.k * a.D := mul_pos a.k_pos a.D_pos
  unfold eff breakEven
  rw [le_div_iff₀ hkD]
  constructor
  · intro h; nlinarith [mul_le_mul_of_nonneg_left h hN.le]
  · intro h
    have : N * (a.t * a.s * (a.k * a.D)) ≤ N * ((1 + a.b) * a.h) := by nlinarith
    exact le_of_mul_le_mul_left this hN

end Act

open KillingRegime in

theorem ban_of_nv (a : Act) (hg : a.Grave) (hnv : a.eff ≤ a.breakEven) {n N d : ℝ} (hN : 0 < N) (hd : 0 ≤ d)
    (hfit : N * (1 + a.b) + N * (a.t * (1 - a.s) * a.k) ≤ n) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    glv n (N * (1 + a.b)) (N * (a.t * (1 - a.s) * a.k)) a.h a.D d φ ≤ bv n (N * (a.t * a.k)) a.D φ := by
  refine grave_ban a.D_pos hg (mul_nonneg hN.le (by linarith [a.b0]))
    (mul_nonneg hN.le (mul_nonneg (mul_nonneg a.t0 (by linarith [a.s1])) a.k_pos.le)) hfit hd
    ((a.harm_le_iff hN).1 hnv) hφ

structure Class (Ω X : Type*) [Fintype Ω] where
  T : Test Ω X
  k : ℝ
  D : ℝ
  h : ℝ
  b : ℝ

namespace Class

variable {Ω X : Type*} [Fintype Ω] (K : Class Ω X)

noncomputable def breakEven : ℝ := (1 + K.b) * K.h / (K.k * K.D)

def Grave : Prop := K.D ≤ K.h

def NV : Prop := ∀ C : X → Prop, 0 < K.T.wt C → K.T.eff C ≤ K.breakEven

theorem nv_fails_of_verifiable (hv : K.T.Verifiable) (hb : K.breakEven < 1) : ¬ K.NV := by
  obtain ⟨C, hw, he⟩ := (K.T.verifiable_iff).1 hv
  intro hnv
  have := hnv C hw
  rw [he] at this
  linarith

end Class

def PremiseNV {Ω X : Type*} [Fintype Ω] (𝒦 : Set (Class Ω X)) : Prop :=
  ∀ K ∈ 𝒦, K.Grave → K.T.InScope → K.NV

noncomputable def Class.act {Ω X : Type*} [Fintype Ω] (K : Class Ω X) (C : X → Prop) (hk : 0 < K.k) (hD : 0 < K.D)
    (hh : 0 ≤ K.h) (hb : 0 ≤ K.b) : Act where
  k := K.k
  D := K.D
  h := K.h
  b := K.b
  t := K.T.eff C
  s := 1
  k_pos := hk
  D_pos := hD
  h_nonneg := hh
  b0 := hb
  t0 := K.T.eff_nonneg C
  t1 := K.T.eff_le_one C
  s0 := zero_le_one
  s1 := le_rfl

open KillingRegime in

theorem class_ban {Ω X : Type*} [Fintype Ω] {𝒦 : Set (Class Ω X)} (hNV : PremiseNV 𝒦) {K : Class Ω X} (hK : K ∈ 𝒦)
    (hg : K.Grave) (hS : K.T.InScope) {C : X → Prop} (hw : 0 < K.T.wt C) (hk : 0 < K.k) (hD : 0 < K.D)
    (hb : 0 ≤ K.b) {n N d : ℝ} (hN : 0 < N) (hd : 0 ≤ d)
    (hfit : N * (1 + K.b) + N * (K.T.eff C * (1 - 1) * K.k) ≤ n) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    glv n (N * (1 + K.b)) (N * (K.T.eff C * (1 - 1) * K.k)) K.h K.D d φ ≤ bv n (N * (K.T.eff C * K.k)) K.D φ := by
  have hh : 0 ≤ K.h := le_trans hD.le hg
  have := ban_of_nv (K.act C hk hD hh hb) hg (by
    show K.T.eff C * 1 ≤ (1 + K.b) * K.h / (K.k * K.D)
    rw [mul_one]; exact hNV K hK hg hS C hw) hN hd hfit hφ
  exact this

theorem inScope_never_superior {Ω X : Type*} [Fintype Ω] {T : Test Ω X} (hS : T.InScope) {C : X → Prop}
    (hw : 0 < T.wt C) {k b : ℝ} (hk : 1 < k) (hb : 0 ≤ b) (W : OneOffKilling.Pop) (hδ : 0 < W.δ) :
    let p : OneOffKilling.Perm := ⟨k, T.eff C, 1, b, hk, T.eff_nonneg C, T.eff_le_one C, zero_le_one, le_rfl, hb⟩
    W.Fits p → ¬ OneOffKilling.LSup (OneOffKilling.lv W.n (W.Q p) W.D (W.d p)) (OneOffKilling.lv W.n (W.P p) W.D 0) := by
  intro p hF
  have hlt := T.eff_lt_one_of_inScope hS hw
  have hwr : 0 < p.wrongful := by
    show 0 < 1 - T.eff C * 1 + b
    linarith
  exact OneOffKilling.not_sup_of_dread ((W.d_pos_iff p hδ).2 hwr) (W.Q_pos p) hF.2.2.le

theorem scope_not_sufficient : ∃ K : Class (Fin 2) Unit, K.Grave ∧ K.T.InScope ∧ ¬ K.NV := by
  let T : Test (Fin 2) Unit := ⟨![99/100, 1/100], fun i => by fin_cases i <;> norm_num, fun ω => ω = 0, fun _ => ()⟩
  let K : Class (Fin 2) Unit := ⟨T, 5, 1, 1, 0⟩
  have hwt : T.wt (fun _ => True) = 1 := by
    simp [Test.wt, T, Fin.sum_univ_two]; norm_num
  have hhits : T.hits (fun _ => True) = 99/100 := by
    classical
    simp only [Test.hits, T, true_and]
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp
  refine ⟨K, show (1 : ℝ) ≤ 1 from le_rfl, ?_, ?_⟩
  · rintro ⟨x, -, hs⟩
    have := hs 1 rfl (show (0 : ℝ) < ![99/100, 1/100] 1 by norm_num)
    exact absurd (show (1 : Fin 2) = 0 from this) (by decide)
  · intro hnv
    have h := hnv (fun _ => True) (by rw [hwt]; norm_num)
    simp only [Test.eff, hwt, hhits, Class.breakEven, K] at h
    norm_num at h

theorem breakEven_death (k D b : ℝ) (hD : 0 < D) : (1 + b) * D / (k * D) = (1 + b) / k := by
  exact mul_div_mul_right _ _ hD.ne'

theorem fb_of_nv (p : OneOffKilling.Perm) {D : ℝ} (hD : 0 < D)
    (hnv : p.t * p.s ≤ (1 + p.b) * D / (p.k * D)) : p.t * p.s ≤ (1 + p.b) / p.k ∧ p.yield ≤ 0 := by
  rw [breakEven_death _ _ _ hD] at hnv
  exact ⟨hnv, p.yield_nonpos_iff.2 hnv⟩

theorem footbridge_ban_of_nv (W : OneOffKilling.Pop) (p : OneOffKilling.Perm) {D : ℝ} (hD : 0 < D)
    (hnv : p.t * p.s ≤ (1 + p.b) * D / (p.k * D)) (hF : W.Fits p) :
    ∀ φ, Chooser φ → OneOffKilling.lv W.n (W.Q p) W.D (W.d p) φ ≤ OneOffKilling.lv W.n (W.P p) W.D 0 φ :=
  W.ban_of_yield_nonpos p (fb_of_nv p hD hnv).2 hF

theorem footbridge_ban_admitted (W : OneOffKilling.Pop) (S : Set OneOffKilling.Perm) {D : ℝ} (hD : 0 < D)
    (hnv : ∀ p ∈ S, p.t * p.s ≤ (1 + p.b) * D / (p.k * D)) (hF : ∀ p ∈ S, W.Fits p) :
    ∀ p ∈ S, ∀ φ, Chooser φ →
      OneOffKilling.lv W.n (W.Q p) W.D (W.d p) φ ≤ OneOffKilling.lv W.n (W.P p) W.D 0 φ :=
  fun p hp => footbridge_ban_of_nv W p hD (hnv p hp) (hF p hp)

section UT

open Contract RulesAbove RulesAbove.PairModel

structure CertInstance (M : PairModel) where
  o : M.W.Being
  G : Finset M.W.Being
  A : ℝ
  hon : M.C.State → ℝ
  lo : ℝ
  hi : ℝ
  c : ℝ
  e : ℝ
  S : ℝ
  D : ℝ
  exc : Exception M.C M.lP M.lB o G A hon
  banded : Banded M.C M.lP M.lB lo hi
  lo_hi : lo < hi
  cert : ∀ s, ¬ M.C.bad s o → hon s ≤ PersonalRights.useGain c e S D
  c0 : 0 ≤ c
  A_pos : 0 < A
  S_pos : 0 < S
  q_pos : 0 < pBad M.C o / mass M.C
  q_le : pBad M.C o / mass M.C ≤ 1

noncomputable def CertInstance.breakEven {M : PairModel} (I : CertInstance M) : ℝ := I.D / I.S

theorem unreliable_of_nv {M : PairModel} (I : CertInstance M) (hnv : 1 - I.e ≤ I.breakEven) :
    PremiseUT.Unreliable M := by
  have he : (1 - I.e) * I.S ≤ I.D := by
    have := (le_div_iff₀ I.S_pos).1 hnv; linarith
  exact Or.inr (Or.inl (inRegion_certified I.exc I.banded I.lo_hi I.cert
    (VeilRanked.region_of_unreliable I.c0 he I.q_pos I.q_le I.A_pos)))

theorem ut_of_nv {S : Set PairModel}
    (h : ∀ M ∈ S, (∃ T : RankedRules.Torture M.C M.lP M.lB, T.Unreliable) ∨
      ∃ I : CertInstance M, 1 - I.e ≤ I.breakEven) : PremiseUT.UT S := by
  intro M hM
  rcases h M hM with hU | ⟨I, hI⟩
  · exact Or.inl hU
  · exact unreliable_of_nv I hI

theorem ban_derived_of_nv {S : Set PairModel} (hne : S.Nonempty)
    (h : ∀ M ∈ S, (∃ T : RankedRules.Torture M.C M.lP M.lB, T.Unreliable) ∨
      ∃ I : CertInstance M, 1 - I.e ≤ I.breakEven) :
    PermRejected S ∧ ¬ BanRejected S ∧ (∀ M ∈ S, M.C.Superior M.lB M.lP) ∧
      ∀ M ∈ S, RankedRules.Verdict M.C M.lB M.lP :=
  PremiseUT.ban_derived hne (ut_of_nv h)

end UT

section Range

open Admission AdmissionPremises

theorem theta_breakEven : (1 + (0 : ℝ)) * 2 / (1 * 1) = 2 := by norm_num

theorem nv_range_iff_beats {A : Set ℝ} (hne : A.Nonempty) :
    (∀ θ ∈ A, θ ≤ (1 + (0 : ℝ)) * 2 / (1 * 1)) ↔ Admission.Beats A ban permit := by
  rw [theta_breakEven, PremiseUT.ban_beats_iff hne]
  exact Iff.rfl

theorem nv_band_iff {j : ℝ} (hj : 0 ≤ j) :
    (∀ θ ∈ EvidenceBreakpoint.Band (1 / 2) 1 j, θ ≤ (1 + (0 : ℝ)) * 2 / (1 * 1)) ↔ j ≤ 9 / 4 := by
  have hne : (EvidenceBreakpoint.Band (1 / 2) 1 j).Nonempty :=
    ⟨1 / 2, by show ((1 : ℝ) / 2 - 1 / 2) ^ 2 ≤ 1 ^ 2 * j; simp [hj]⟩
  rw [nv_range_iff_beats hne]
  exact EvidenceBreakpoint.torture_band_iff hj

end Range

theorem sl_of_nv {π k e b α : ℝ} (hπ : 0 ≤ π) (hk : 0 < k) (hα : 0 ≤ α) (hnv : 1 - e ≤ (1 + b) / k) :
    π * ((1 - e) * k - 1 - b) - α ≤ 0 := by
  have : (1 - e) * k - 1 - b ≤ 0 := by have := (le_div_iff₀ hk).1 hnv; linarith
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hπ this]

structure Licence where
  gain : ℝ
  loss : ℝ
  avoid : ℝ
  enforce : ℝ
  dread : ℝ
  lasting : Prop

namespace Licence

variable (L : Licence)

def gross : ℝ := L.gain - L.loss

def material : ℝ := L.avoid + L.enforce

def SEC : Prop := L.gross ≤ L.material

theorem net_nonpos (h : L.SEC) (hd : 0 ≤ L.dread) : L.gross - (L.material + L.dread) ≤ 0 := by
  unfold SEC at h; linarith

end Licence

def PremiseSEC (𝓛 : Set Licence) : Prop := ∀ L ∈ 𝓛, L.lasting → L.SEC

def cdnLicence (R : CompelledDonation.Regime) : Licence :=
  ⟨R.q * R.g, R.q * (1 + R.b) * R.c, R.v * R.g + R.h, R.a, R.d, True⟩

theorem cdn_of_sec (R : CompelledDonation.Regime) (hsec : (cdnLicence R).SEC) (hd : 0 ≤ R.d) :
    R.q * (R.g - (1 + R.b) * R.c) ≤ R.v * R.g + R.h + R.d + R.a := by
  simp only [Licence.SEC, Licence.gross, Licence.material, cdnLicence] at hsec
  nlinarith

theorem cdn_ban_of_sec {W : World} {C : Contract W} {cap : W.Being → Prop} (hcap : ∀ b, cap b) (b₀ : W.Being)
    (R : CompelledDonation.Regime) {wV wC : C.State → W.Being → ℝ} {m : ℝ} (hV : ∀ b, HybridRisk.ex C wV b = m)
    (hC : ∀ b, HybridRisk.ex C wC b = m + R.net) (𝓛 : Set Licence) (hS : PremiseSEC 𝓛) (hL : cdnLicence R ∈ 𝓛)
    (hd : 0 ≤ R.d) : HybridRisk.PrefersH C cap wV wC :=
  (CompelledDonation.ban_iff hcap b₀ R hV hC).2 (cdn_of_sec R (hS _ hL trivial) hd)

def slLicence (M : KillingRegime.KR) (Xv Xa : ℝ) : Licence :=
  ⟨M.S * M.D, Xv * M.D, Xa * M.D, 0, M.d, True⟩

theorem sl_of_sec (M : KillingRegime.KR) {Xv Xa : ℕ} (hX : M.X = Xv + Xa)
    (hsec : (slLicence M Xv Xa).SEC) : M.S ≤ M.X := by
  simp only [Licence.SEC, Licence.gross, Licence.material, slLicence, add_zero] at hsec
  have hD : 0 < M.D := by have := M.L_pos; have := M.d_nonneg; have := M.Ld_lt; linarith
  have h1 : ((M.S : ℝ) - Xv - Xa) * M.D ≤ 0 := by nlinarith
  have h2 : (M.S : ℝ) ≤ Xv + Xa := by
    by_contra hc; push Not at hc
    have : 0 < ((M.S : ℝ) - Xv - Xa) * M.D := mul_pos (by linarith) hD
    linarith
  rw [hX]; exact_mod_cast h2

theorem sl_ban_of_sec (M : KillingRegime.KR) {Xv Xa : ℕ} (hX : M.X = Xv + Xa) (𝓛 : Set Licence) (hS : PremiseSEC 𝓛)
    (hL : slLicence M Xv Xa ∈ 𝓛) (hd : 0 < M.d) : M.BanRegion :=
  M.ban_of_no_net_saving hd (sl_of_sec M hX (hS _ hL trivial))

theorem sec_of_nv (a : Act) (hnv : a.eff ≤ a.breakEven) {N avoid enforce dread : ℝ} (hN : 0 ≤ N)
    (havoid : 0 ≤ avoid) (henf : 0 ≤ enforce) (P : Prop) :
    (Licence.mk (N * (a.eff * (a.k * a.D))) (N * ((1 + a.b) * a.h)) avoid enforce dread P).SEC := by
  have hkD : 0 < a.k * a.D := mul_pos a.k_pos a.D_pos
  have h1 : a.eff * (a.k * a.D) ≤ (1 + a.b) * a.h := (le_div_iff₀ hkD).1 hnv
  simp only [Licence.SEC, Licence.gross, Licence.material]
  nlinarith [mul_le_mul_of_nonneg_left h1 hN]

theorem sec_fails_oneoff {D : ℝ} (hD : 0 < D) : ¬ (Licence.mk (5 * D) D 0 0 0 True).SEC := by
  simp only [Licence.SEC, Licence.gross, Licence.material, add_zero]
  linarith

theorem not_lasting_free (𝓛 : Set Licence) (hS : PremiseSEC 𝓛) (gain loss avoid enforce dread : ℝ) :
    PremiseSEC (insert ⟨gain, loss, avoid, enforce, dread, False⟩ 𝓛) := by
  intro L hL hl
  rcases Set.mem_insert_iff.1 hL with rfl | h
  · exact absurd hl id
  · exact hS L h hl

structure Standing where
  q : ℝ
  ts : ℝ
  g : ℝ
  c : ℝ
  b : ℝ
  avoid : ℝ
  adm : ℝ
  δT : ℝ
  δW : ℝ

namespace Standing

variable (R : Standing)

def τ : ℝ := R.q * (1 + R.b)

def ω : ℝ := R.q * ((1 - R.ts) + R.b)

def dread : ℝ := R.δT * R.τ + R.δW * R.ω

def net : ℝ := R.q * (R.ts * R.g) - R.q * (1 + R.b) * R.c - R.avoid - R.dread - R.adm

def toRegime : CompelledDonation.Regime := ⟨R.q, R.ts * R.g, R.c, R.b, 0, R.avoid, R.dread, R.adm⟩

theorem toRegime_net : R.toRegime.net = R.net := by
  simp only [CompelledDonation.Regime.net, toRegime, net]; ring

theorem dread_nonneg (hq : 0 ≤ R.q) (hb : 0 ≤ R.b) (hts : R.ts ≤ 1) (hT : 0 ≤ R.δT) (hW : 0 ≤ R.δW) :
    0 ≤ R.dread := by
  unfold dread τ ω
  have : 0 ≤ R.q * ((1 - R.ts) + R.b) := mul_nonneg hq (by linarith)
  have : 0 ≤ R.q * (1 + R.b) := mul_nonneg hq (by linarith)
  positivity

theorem ban_iff {W : World} {C : Contract W} {cap : W.Being → Prop} (hcap : ∀ b, cap b) (b₀ : W.Being)
    {wV wC : C.State → W.Being → ℝ} {m : ℝ} (hV : ∀ b, HybridRisk.ex C wV b = m)
    (hC : ∀ b, HybridRisk.ex C wC b = m + R.net) :
    HybridRisk.PrefersH C cap wV wC ↔ R.q * (R.ts * R.g - (1 + R.b) * R.c) ≤ R.avoid + R.adm + R.dread := by
  rw [← R.toRegime_net] at hC
  rw [CompelledDonation.ban_iff hcap b₀ R.toRegime hV hC]
  simp only [toRegime]
  constructor <;> intro h <;> linarith

theorem ban_of_nodread {W : World} {C : Contract W} {cap : W.Being → Prop} (hcap : ∀ b, cap b) (b₀ : W.Being)
    {wV wC : C.State → W.Being → ℝ} {m : ℝ} (hV : ∀ b, HybridRisk.ex C wV b = m)
    (hC : ∀ b, HybridRisk.ex C wC b = m + R.net) (hd : 0 ≤ R.dread)
    (h0 : R.q * (R.ts * R.g - (1 + R.b) * R.c) ≤ R.avoid + R.adm) : HybridRisk.PrefersH C cap wV wC :=
  (R.ban_iff hcap b₀ hV hC).2 (by linarith)

theorem sec_iff (P : Prop) :
    (Licence.mk (R.q * (R.ts * R.g)) (R.q * (1 + R.b) * R.c) R.avoid R.adm R.dread P).SEC ↔
      R.q * (R.ts * R.g - (1 + R.b) * R.c) ≤ R.avoid + R.adm := by
  simp only [Licence.SEC, Licence.gross, Licence.material]
  constructor <;> intro h <;> linarith

end Standing

noncomputable def ofPerm (W : OneOffKilling.Pop) (p : OneOffKilling.Perm) : Standing :=
  ⟨W.N / W.n, p.t * p.s, p.k * W.D, W.D, p.b, W.a * W.D / W.n, 0, 0, W.δ⟩

theorem ofPerm_dread (W : OneOffKilling.Pop) (p : OneOffKilling.Perm) : (ofPerm W p).dread = W.d p := by
  simp only [Standing.dread, Standing.τ, Standing.ω, ofPerm, OneOffKilling.Pop.d, OneOffKilling.Perm.wrongful]
  have := W.n_pos.ne'
  field_simp
  ring

theorem ofPerm_net (W : OneOffKilling.Pop) (p : OneOffKilling.Perm) :
    W.n * (ofPerm W p).net = (W.N * p.yield - W.a) * W.D - W.n * W.d p := by
  rw [← ofPerm_dread]
  simp only [Standing.net, Standing.dread, Standing.τ, Standing.ω, ofPerm, OneOffKilling.Perm.yield]
  have := W.n_pos.ne'
  field_simp
  ring

noncomputable def ofCDN (R : CompelledDonation.Regime) : Standing :=
  ⟨R.q, 1, R.g, R.c, R.b, R.v * R.g + R.h, R.a, R.d / (R.q * (1 + R.b)), 0⟩

theorem ofCDN_net (R : CompelledDonation.Regime) (hτ : 0 < R.q * (1 + R.b)) : (ofCDN R).net = R.net := by
  have e : R.d / (R.q * (1 + R.b)) * (R.q * (1 + R.b)) = R.d := div_mul_cancel₀ _ hτ.ne'
  simp only [Standing.net, Standing.dread, Standing.τ, Standing.ω, ofCDN, CompelledDonation.Regime.net, e,
    zero_mul, add_zero]
  ring

noncomputable def ofKR (M : KillingRegime.KR) (Xv Xa : ℝ) : Standing :=
  ⟨Xv / M.n, 1, M.S * M.D / Xv, M.D, 0, Xa * M.D / M.n, 0, M.d * M.n / Xv, 0⟩

theorem ofKR_net (M : KillingRegime.KR) {Xv Xa : ℝ} (hXv : 0 < Xv) (hn : 0 < M.n) :
    M.n * (ofKR M Xv Xa).net = (M.S - (Xv + Xa)) * M.D - M.n * M.d := by
  simp only [Standing.net, Standing.dread, Standing.τ, Standing.ω, ofKR]
  field_simp
  ring

end Lex.Unverifiable
