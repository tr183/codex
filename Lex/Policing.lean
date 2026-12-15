import Lex.Defences
import Lex.ThreeActors
import Lex.Checks
import Lex.Concentration
import Lex.GeneralTheorems

open Finset Filter

namespace Lex.Policing

open Contract (badCount badCount_nonneg sum_badCount)

section Warrant

variable {W : World} {C : Contract W}

theorem search_needs_concurrence {holder : C.Office → W.Being} {K : Control C} {l : C.Law} (h : C.Justified l)
    (P : Checks.CheckPremiseC C holder K) {a : C.Act} (ha : C.coercive a) :
    ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a :=
  (Checks.justified_checkedC h P).2.1 a ha

theorem warrant_superior {holder : C.Office → W.Being} {lP lW : C.Law} (R : Checks.Remedy C holder lP lW)
    (hp : R.Progressive) (hw : R.Worth) : C.Superior lW lP ∧ (lW ∈ C.feasible → ¬ C.Justified lP) :=
  ⟨R.superior hp hw, fun hf hj => hj.2 lW hf (R.superior hp hw)⟩

theorem warrant_worth_iff (hE : C.EqualBadChance) {holder : C.Office → W.Being} {lP lW : C.Law} (R : Checks.Remedy C holder lP lW)
    (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking))
    (hind : Checks.Independent C (holder R.acting) (holder R.checking)) (κ : W.Being → ℝ)
    (hκ : ∀ s b, R.cost s b = κ b) :
    R.Worth ↔ ∑ b ∈ R.affected, C.chance b * κ b <
      Checks.badChance C (holder R.acting) * (1 - Checks.badChance C (holder R.acting)) * R.harmMass :=
  R.worth_iff_indep hE ha hc hind κ hκ

theorem exigent_no_warrant {holder : C.Office → W.Being} {lP lW : C.Law} (R : Checks.Remedy C holder lP lW)
    (hw : R.gain < R.burden) : ¬ C.Superior lW lP :=
  R.not_superior_of_lt hw

end Warrant

section Lapse

alias warrant_lapses := General.exists_mul_pow_mul_lt

alias lapsed_stays := General.mul_pow_mul_lt_stays

end Lapse

section Thresholds

variable {W : World} {C : Contract W}

open DueProcess (measureThr tOf_eq measureThr_id measureThr_mono)

theorem measureThr_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ) {χA χV wA wV c c' h : ℝ} (hχA : 0 < χA)
    (hD : 0 < χV * (φ wV - φ (wV - h))) (hcc : c < c') :
    measureThr φ χA χV wA wV c h < measureThr φ χA χV wA wV c' h := by
  unfold measureThr
  rw [div_lt_div_iff₀ hD hD]
  have h1 : φ (wA - c') < φ (wA - c) := hφ (by linarith)
  have h2 : χA * (φ wA - φ (wA - c)) < χA * (φ wA - φ (wA - c')) :=
    mul_lt_mul_of_pos_left (by linarith) hχA
  exact mul_lt_mul_of_pos_right h2 hD

theorem measure_le_conviction {E E' : Type} [DecidableEq E] [DecidableEq E'] (Tm : DueProcess.Trial C E)
    (Tc : DueProcess.Trial C E') (hA : Tm.accused = Tc.accused) (hV : Tm.victim = Tc.victim) (hwA : Tm.wA = Tc.wA)
    (hwV : Tm.wV = Tc.wV) (hh : Tm.harm = Tc.harm) (hpen : Tm.pen ≤ Tc.pen) {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hD : 0 < C.chance Tc.victim * (φ Tc.wV - φ (Tc.wV - Tc.harm))) : Tm.tOf φ ≤ Tc.tOf φ := by
  rw [tOf_eq, tOf_eq, hA, hV, hwA, hwV, hh]
  exact measureThr_mono hφ (C.chance_pos _).le hD hpen

theorem measure_rule_best {E : Type} [DecidableEq E] [Fintype E] (T : DueProcess.Trial C E) {φ : ℝ → ℝ}
    (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) (r : Finset E) :
    ∀ᶠ n in atTop, C.value n φ (T.law r) ≤ C.value n φ (T.law (T.ruleAt (T.tOf φ))) :=
  T.ruleAt_best h₁ h₂ r

theorem measure_floor {E : Type} [DecidableEq E] (T : DueProcess.Trial C E) (hS : T.Severe) (h₂ : 0 < T.cost₂ id)
    {r : Finset E} (hj : C.Justified (T.law r)) {e : E} (he : e ∈ r) (hp : 0 < T.pG e + T.pI e) :
    T.tOf id ≤ T.post e :=
  T.floor_post hS h₂ hj he hp

theorem measure_ceiling {E : Type} [DecidableEq E] (T : DueProcess.Trial C E) (hS : T.VictimSevere)
    {r : Finset E} (hj : C.Justified (T.law r)) {e : E} (hpos : 0 < T.net id e) : e ∈ r :=
  T.ceiling hS hj hpos

theorem no_measure_on_prior {E : Type} [DecidableEq E] [Fintype E] [Subsingleton E] (T : DueProcess.Trial C E)
    (hS : T.Severe) (h₂ : 0 < T.cost₂ id) (hp : T.cost₂ id * ∑ e', T.pG e' < T.cost₁ id * ∑ e', T.pI e')
    {r : Finset E} (hj : C.Justified (T.law r)) : r = ∅ :=
  T.acquits_without_evidence hS h₂ hp hj

theorem no_measure_on_prior_G3 {E : Type} [DecidableEq E] [Fintype E] [Subsingleton E] (hG : BadMinority C)
    (T : DueProcess.Trial C E) (hS : T.Severe) (h₂ : 0 < T.cost₂ id) (hc : T.cost₂ id ≤ T.cost₁ id)
    {r : Finset E} (hj : C.Justified (T.law r)) : r = ∅ :=
  DueProcess.Trial.acquits_of_badMinority hG T hS h₂ hc hj

end Thresholds

section Surveillance

def searchAllNet (n π h c : ℝ) : ℝ := n * (π * h - c)

theorem searchAll_pays_iff {n π h c : ℝ} (hn : 0 < n) : 0 < searchAllNet n π h c ↔ c < π * h := by
  unfold searchAllNet
  constructor
  · intro h0
    by_contra hc
    push Not at hc
    nlinarith
  · intro h0
    exact mul_pos hn (by linarith)

theorem searchAll_fails_of_G3 {n π h c : ℝ} (hn : 0 < n) (hπ : π < 1 / 2) (hh : 0 ≤ h) (hhc : h ≤ 2 * c)
    (hc : 0 < c) : searchAllNet n π h c < 0 := by
  unfold searchAllNet
  have : π * h < c := by
    rcases hh.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact hc
    · nlinarith
  exact mul_neg_of_pos_of_neg hn (by linarith)

variable {W : World} {C : Contract W}

theorem honestTotal_neg_of_G3 (hG3 : BadMinority C) {o : W.Being} (ho : W.actor o) {Srch : Finset W.Being}
    (hS : ∀ b ∈ Srch, W.actor b) (hne : Srch.Nonempty) {h c : ℝ} (hh : 0 ≤ h) (hc : 0 < c) (hhc : h ≤ c)
    {hon : C.State → ℝ} (hon_eq : ∀ s, ¬ C.bad s o → hon s = h * badCount C Srch s - c * Srch.card) :
    Contract.honestTotal C o hon < 0 := by
  classical
  set M := ∑ s ∈ C.states, C.prob s with hM
  set N : ℝ := (Srch.card : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast hne.card_pos
  have h1 : Contract.honestTotal C o hon =
      h * ∑ s ∈ C.states with ¬ C.bad s o, C.prob s * badCount C Srch s -
        c * N * ∑ s ∈ C.states with ¬ C.bad s o, C.prob s := by
    unfold Contract.honestTotal
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hon_eq s (Finset.mem_filter.1 hs).2]
    ring
  have h2 : ∑ s ∈ C.states with ¬ C.bad s o, C.prob s * badCount C Srch s ≤ ∑ b ∈ Srch, Contract.pBad C b := by
    rw [← sum_badCount]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ =>
      mul_nonneg (C.prob_pos s).le (badCount_nonneg Srch s)
  have h3 : 2 * ∑ b ∈ Srch, Contract.pBad C b < N * M := by
    have e : N * M = ∑ _b ∈ Srch, M := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.mul_sum, e]
    exact Finset.sum_lt_sum_of_nonempty hne fun b hb => hG3.lt_half b (hS b hb)
  have h4 : ∑ s ∈ C.states with ¬ C.bad s o, C.prob s = M - Contract.pBad C o := by
    have := Finset.sum_filter_add_sum_filter_not C.states (fun s => C.bad s o) C.prob
    unfold Contract.pBad
    linarith
  have h5 := hG3.lt_half o ho
  have hP0 : 0 ≤ ∑ b ∈ Srch, Contract.pBad C b := Finset.sum_nonneg fun b _ => Contract.pBad_nonneg b
  have hX0 : 0 ≤ ∑ s ∈ C.states with ¬ C.bad s o, C.prob s * badCount C Srch s :=
    Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (badCount_nonneg Srch s)
  rw [h1, h4]
  set X := ∑ s ∈ C.states with ¬ C.bad s o, C.prob s * badCount C Srch s
  set P := ∑ b ∈ Srch, Contract.pBad C b
  set p := Contract.pBad C o
  have k1 : h * X ≤ c * P := le_trans (mul_le_mul_of_nonneg_left h2 hh) (mul_le_mul_of_nonneg_right hhc hP0)
  have k2 : 2 * (c * P) < c * (N * M) := by nlinarith
  have k3 : c * (N * M) < 2 * (c * N * (M - p)) := by nlinarith [mul_pos hc hNpos]
  linarith

theorem massSurveillance_rejected {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi) (hh : ∀ s, ¬ C.bad s o → hon s ≤ 0) (hA : 0 < A)
    (hR : lR ∈ C.feasible) : C.Superior lR lS ∧ ¬ C.Justified lS :=
  ⟨hE.rule_superior_of_useless hB hlh hh hA, fun hj => hj.2 lR hR (hE.rule_superior_of_useless hB hlh hh hA)⟩

theorem massSurveillance_rejected_G3 (hG3 : BadMinority C) {lS lR : C.Law} {o : W.Being} {G : Finset W.Being}
    {A : ℝ} {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi) (hA : 0 ≤ A) {Srch : Finset W.Being}
    (hS : ∀ b ∈ Srch, W.actor b) (hne : Srch.Nonempty) {h c : ℝ} (hh : 0 ≤ h) (hc : 0 < c) (hhc : h ≤ c)
    (hon_eq : ∀ s, ¬ C.bad s o → hon s = h * badCount C Srch s - c * Srch.card) (hR : lR ∈ C.feasible) :
    C.Superior lR lS ∧ ¬ C.Justified lS := by
  have hlt : Contract.honestTotal C o hon < Contract.pBad C o * A :=
    (honestTotal_neg_of_G3 hG3 hE.official hS hne hh hc hhc hon_eq).trans_le
      (mul_nonneg (Contract.pBad_nonneg o) hA)
  exact ⟨hE.rule_superior hB hlh hlt, fun hj => hj.2 lR hR (hE.rule_superior hB hlh hlt)⟩

theorem massSurveillance_above_bound {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi) {h' : ℝ} (hh : ∀ s, ¬ C.bad s o → hon s ≤ h')
    (h0 : 0 ≤ h') (hA : 0 < A) (hp : h' / (h' + A) < Contract.pBad C o / Contract.mass C) :
    C.Superior lR lS :=
  hE.rule_superior_above_bound hB hlh hh h0 hA hp

theorem massSurveillance_util_iff {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) :
    (∀ᶠ T in atTop, C.value T id lS < C.value T id lR) ↔
      Contract.honestTotal C o hon < Contract.pBad C o * A :=
  hE.util_iff

theorem dataStore_rejected (E : Concentration.Exposure C) {lC lS : C.Law} {G D Ds κ : ℝ} (hC : E.Gives lC G (G - D))
    (hS : E.Gives lS (G - κ) (G - κ - Ds)) (hSf : lS ∈ C.feasible) (hDs : 0 ≤ Ds) (hDsD : Ds ≤ D) (hκ0 : 0 ≤ κ)
    (hκ : κ < E.p * (D - Ds)) : ¬ C.Justified lC :=
  E.split_rejects_concentrated hC hS hSf hDs hDsD hκ0 hκ

theorem retention_rejected {l l' : C.Law} {a d : W.Being} (hf : l' ∈ C.feasible) (he : Speech.Exposure C l l' a d)
    (hD : Speech.DirectHarmOnly C l l' d ∅) : ¬ C.Justified l :=
  Speech.not_justified_exposure hf he hD

end Surveillance

section Force

variable {W : World} {C : Contract W}

theorem arrest_force_superior {lN lF : C.Law} {sus pro : C.State → W.Being} (h : Contract.PairShift C lN lF sus pro)
    (hF : lF ∈ C.feasible) : C.Superior lF lN ∧ ¬ C.Justified lN :=
  ⟨h.superior, h.not_justified hF⟩

theorem excess_force_not_justified (L : Contract.Ledger C) {l lX : C.Law} (hl : l ∈ C.feasible)
    (hact : C.act l = C.act lX) (hb : ∀ s b, L.burden l s b ≤ L.burden lX s b)
    (hr : ∀ s b, L.receipt lX s b ≤ L.receipt l s b) (hlt : ∃ s b, L.burden l s b < L.burden lX s b) :
    ¬ C.Justified lX :=
  Defences.idle_burden_not_justified L hl hact hb hr hlt

theorem lethal_force_rejected {lL lM : C.Law} (hM : lM ∈ C.feasible) {lo hi : ℝ}
    (hB : Contract.Banded C lL lM lo hi) (hlh : lo < hi)
    (hnet : ∀ᶠ T in atTop, Contract.netGain C lL lM T < 0) : ¬ C.Justified lL :=
  Defences.lethal_for_property_rejected hM hB hlh hnet

theorem official_reasonable_iff {d h μ : ℝ} (hd : 0 ≤ d) (hh : 0 < h) (hμ : 0 ≤ μ) :
    Defences.Defends (Defences.reasonableLiab d h μ) μ h ↔ Defences.handBelief d h ≤ μ :=
  Defences.reasonable_defends_iff hd hh hμ

def abusePay (m r f : ℝ) : ℝ := m - r * f

theorem abuse_deterred_iff {m r f : ℝ} : abusePay m r f < 0 ↔ m < r * f := by
  unfold abusePay
  constructor <;> intro h <;> linarith

theorem recording_deters_more {m r r' f : ℝ} (hf : 0 ≤ f) (hr : r ≤ r') (h : abusePay m r f < 0) :
    abusePay m r' f < 0 := by
  unfold abusePay at *
  nlinarith

theorem unrecorded_undeters {m f : ℝ} (hm : 0 < m) : 0 < abusePay m 0 f := by
  unfold abusePay
  linarith

theorem unborne_undeters {m r : ℝ} (hm : 0 < m) : 0 < abusePay m r 0 := by
  unfold abusePay
  linarith

theorem liability_deters_all {M m r f : ℝ} (hm : m ≤ M) (hf : M < r * f) : abusePay m r f < 0 := by
  unfold abusePay
  linarith

end Force

section Entrapment

def Offends (g i x : ℝ) : Prop := x < g + i

theorem manufactured_iff {g i x : ℝ} : (Offends g i x ∧ ¬ Offends g 0 x) ↔ (x - i < g ∧ g ≤ x) := by
  unfold Offends
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by push Not; linarith⟩

theorem ordinary_offer_manufactures_nothing {g i ī x : ℝ} (hi : i ≤ ī) (h : Offends g i x) : Offends g ī x := by
  unfold Offends at *
  linarith

theorem excess_inducement_manufactures {i ī x : ℝ} (hi : ī < i) : ∃ g, Offends g i x ∧ ¬ Offends g ī x :=
  ⟨x - ī, by unfold Offends; linarith, by unfold Offends; push Not; linarith⟩

variable {W : World} {C : Contract W}

theorem entrapment_defence_superior {lU lD : C.Law} (hD : lD ∈ C.feasible)
    (hle : ∀ s b, C.welfare lU s b ≤ C.welfare lD s b) (hlt : ∃ s b, C.welfare lU s b < C.welfare lD s b) :
    C.Superior lD lU ∧ ¬ C.Justified lU :=
  ⟨Contract.superior_of_paretoBetter ⟨hle, hlt⟩, Contract.not_justified_of_better hD hle hlt⟩

theorem sting_superior {lN lO : C.Law} {off vic : C.State → W.Being} (h : Contract.PairShift C lN lO off vic)
    (hO : lO ∈ C.feasible) : C.Superior lO lN ∧ ¬ C.Justified lN :=
  ⟨h.superior, h.not_justified hO⟩

end Entrapment

section Interrogation

variable {W : World} {C : Contract W}

theorem coerced_statement_worthless {E : Type} [DecidableEq E] [Fintype E] (T : DueProcess.Trial C E)
    (φ : ℝ → ℝ) {e : E} (hcoerce : T.pG e * Criminal.PI T = T.pI e * Criminal.PG T) (hp : 0 < T.pG e + T.pI e)
    (hP : 0 < Criminal.PG T + Criminal.PI T) :
    0 < T.net φ e ↔ 0 < T.cost₂ φ * Criminal.PG T - T.cost₁ φ * Criminal.PI T :=
  Evidence.coerced_worthless T φ hcoerce hp hP

theorem coercion_rule_superior {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi)
    (hlh : lo < hi) (hh : ∀ s, ¬ C.bad s o → hon s ≤ 0) (hA : 0 < A) (hR : lR ∈ C.feasible) :
    C.Superior lR lS ∧ ¬ C.Justified lS :=
  massSurveillance_rejected hE hB hlh hh hA hR

end Interrogation

section Robots

theorem robot_route_evades {r fR f : ℝ} (hr : 0 < r) (hf : fR < f) : ∃ g, r * fR < g ∧ ¬ r * f < g :=
  ⟨r * f, mul_lt_mul_of_pos_left hf hr, lt_irrefl _⟩

theorem robot_route_closed {g r fR f : ℝ} (hr : 0 ≤ r) (hf : f ≤ fR) (h : r * fR < g) : r * f < g :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left hf hr) h

variable {W : World} {C : Contract W}

theorem robot_lethal_self_protection_rejected {lL lM : C.Law} (hM : lM ∈ C.feasible) {lo hi : ℝ}
    (hB : Contract.Banded C lL lM lo hi) (hlh : lo < hi)
    (hnet : ∀ᶠ T in atTop, Contract.netGain C lL lM T < 0) : ¬ C.Justified lL :=
  Defences.lethal_for_property_rejected hM hB hlh hnet

open Classical in

theorem license_kind_blind (hE : C.EqualBadChance) {x y : W.Being} (hx : W.actor x) (hy : W.actor y) (A B : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s x then A else B) =
      ∑ s ∈ C.states, C.prob s * (if C.bad s y then A else B) :=
  Contract.same_chance hE hx hy A B

theorem fleet_capped {K : Type*} [DecidableEq K] {ctrl : W.Being ⊕ W.Entity → K} {H : Finset (W.Being ⊕ W.Entity)}
    {l : C.Law} {s : C.State} {κ : ℝ} (hcap : ∀ c, Contract.ctrlPower C ctrl H l s .force c ≤ κ) :
    ∀ h ∈ H, C.power l s .force h ≤ κ :=
  Contract.cap_of_ctrlCap hcap

end Robots

section Strikes

variable {W : World} {C : Contract W}

theorem policeStrike_not_justified {lS lA : C.Law} {emp off : C.State → W.Being}
    (h : Contract.PairShift C lS lA emp off) (hA : lA ∈ C.feasible) : C.Superior lA lS ∧ ¬ C.Justified lS :=
  ⟨h.superior, h.not_justified hA⟩

theorem policeStrike_weighing {lS lA : C.Law} (hA : lA ∈ C.feasible) {lo hi : ℝ}
    (hB : Contract.Banded C lS lA lo hi) (hlh : lo < hi)
    (hnet : ∀ᶠ T in atTop, Contract.netGain C lS lA T < 0) : ¬ C.Justified lS :=
  Contract.not_justified_of_banded hA hB hlh hnet

end Strikes

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff fin3_succ_ne badJ mkO holderO mkO_welfare mkO_bad
  mkO_value mkO_badMinority mkO_justified_iff ctrlO mkO_holders_differ)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable def wW (H c : ℝ) (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 2 then (if l then -c else (if s.1 = 0 then -H else 0)) else 0

noncomputable def remW (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) :
    Checks.Remedy (mkO (kd := kd) (hna := hna) (wW H c)) holderO false true where
  acting := false
  checking := true
  distinct := by intro h; cases h
  affected := univ
  harm b := if b = 2 then H else 0
  cost _ b := if b = 2 then c else 0
  harm_nonneg b := by split_ifs <;> linarith
  cost_nonneg _ b := by split_ifs <;> linarith
  harm_out b hb := absurd (mem_univ b) hb
  cost_out _ b hb := absurd (mem_univ b) hb
  welfare_eq s b := by
    rw [mkO_welfare, mkO_welfare]
    rcases s with ⟨j, u⟩
    fin_cases j <;> fin_cases b <;> simp [wW, holderO, badJ]

theorem remW_gain (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) :
    (remW (kd := kd) (hna := hna) H c hH hc).gain = H := by
  unfold Checks.Remedy.gain Checks.Remedy.prevented
  show ∑ s : Fin 3 × Unit, ∑ b : Fin 3, (1 : ℝ) * 1 * _ = H
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, remW, holderO, badJ]

theorem remW_burden (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) :
    (remW (kd := kd) (hna := hna) H c hH hc).burden = 3 * c := by
  unfold Checks.Remedy.burden
  show ∑ s : Fin 3 × Unit, ∑ b : Fin 3, (1 : ℝ) * 1 * _ = 3 * c
  simp [remW]

theorem remW_progressive (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) (hcH : c ≤ H) :
    (remW (kd := kd) (hna := hna) H c hH hc).Progressive := by
  intro s b s' b' hp hq
  rcases s with ⟨j, u⟩
  rcases s' with ⟨j', u'⟩
  simp only [Checks.Remedy.prevented] at hp hq ⊢
  change 0 < (if b' = 2 then c else 0) at hq
  have hb' : b' = 2 := by by_contra hne; simp [hne] at hq
  subst hb'
  fin_cases j <;> fin_cases b <;> fin_cases j' <;> simp_all [wW, holderO, remW, badJ]

theorem premiseW (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) (hw : 3 * c < H) :
    Checks.CheckPremiseC (mkO (kd := kd) (hna := hna) (wW H c)) holderO (ctrlO (wW H c)) where
  holder_actor _ := trivial
  office _ _ o hn := absurd ⟨!o, mkO_holders_differ (wW H c) o, show (!o) ≠ o by cases o <;> decide⟩ hn
  act l _ a _ hn := by
    cases l
    · refine ⟨true, Set.mem_univ _, remW H c hH hc, by simp, by simp, ?_, remW_progressive H c hH hc (by linarith)⟩
      show (remW (kd := kd) (hna := hna) H c hH hc).burden < (remW (kd := kd) (hna := hna) H c hH hc).gain
      rw [remW_gain, remW_burden]
      exact hw
    · exact absurd ⟨false, true, mkO_holders_differ (wW H c) true, by simp, by simp⟩ hn

theorem warrant_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (holder : C.Office → Fin 3) (K : Control C) (lP lW : C.Law)
      (R : Checks.Remedy C holder lP lW), BadMinority C ∧ Checks.CheckPremiseC C holder K ∧ R.Worth ∧
        R.Progressive ∧ C.Justified lW ∧ ¬ C.Justified lP ∧ C.CheckedC holder K lW := by
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  have h1 : (0 : ℝ) ≤ 1 := by norm_num
  have hw : (remW (kd := kd) (hna := hna) 4 1 h4 h1).Worth := by
    show (remW (kd := kd) (hna := hna) 4 1 h4 h1).burden < (remW (kd := kd) (hna := hna) 4 1 h4 h1).gain
    rw [remW_burden, remW_gain]
    norm_num
  have hp := remW_progressive (kd := kd) (hna := hna) 4 1 h4 h1 (by norm_num)
  have hsup := (warrant_superior (remW (kd := kd) (hna := hna) 4 1 h4 h1) hp hw).1
  have hJ : (mkO (kd := kd) (hna := hna) (wW 4 1)).Justified true :=
    (mkO_justified_iff _ true).2 (Contract.superior_asymm hsup)
  have hP := premiseW (kd := kd) (hna := hna) 4 1 h4 h1 (by norm_num)
  exact ⟨mkO (kd := kd) (hna := hna) (wW 4 1), holderO, ctrlO (wW 4 1), false, true, remW 4 1 h4 h1,
    mkO_badMinority _, hP, hw, hp, hJ,
    fun hj => hj.2 true (Set.mem_univ _) hsup, Checks.justified_checkedC hJ hP⟩

theorem not_checked_false (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) :
    ¬ (mkO (kd := kd) (hna := hna) w).CheckedC holderO (ctrlO w) false := by
  rintro ⟨-, h2, -, -⟩
  obtain ⟨o, o', hne, ho, ho'⟩ := h2 () trivial
  have e1 : o = false := ho
  have e2 : o' = false := ho'
  subst e1
  subst e2
  exact hne (Control.same_refl _ _)

theorem warrant_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (holder : C.Office → Fin 3) (K : Control C) (lP lW : C.Law)
      (R : Checks.Remedy C holder lP lW), BadMinority C ∧ R.Progressive ∧ R.gain < R.burden ∧ C.Justified lP ∧
        ¬ C.CheckedC holder K lP := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have h1 : (0 : ℝ) ≤ 1 := by norm_num
  have hlt : (remW (kd := kd) (hna := hna) 2 1 h2 h1).gain < (remW (kd := kd) (hna := hna) 2 1 h2 h1).burden := by
    rw [remW_burden, remW_gain]
    norm_num
  have hp := remW_progressive (kd := kd) (hna := hna) 2 1 h2 h1 (by norm_num)
  have hJ : (mkO (kd := kd) (hna := hna) (wW 2 1)).Justified false :=
    (mkO_justified_iff _ false).2 (exigent_no_warrant (remW 2 1 h2 h1) hlt)
  exact ⟨mkO (kd := kd) (hna := hna) (wW 2 1), holderO, ctrlO (wW 2 1), false, true, remW 2 1 h2 h1,
    mkO_badMinority _, hp, hlt, hJ, not_checked_false (wW 2 1)⟩

noncomputable def wSV (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if s.1 = 0 then (if l ∧ b = 1 then -3 else 0)
  else if l then (if b = s.1 + 1 then 0 else -1) else (if b = s.1 + 1 then -1 else 0)

noncomputable def honSV (s : Fin 3 × Unit) : ℝ := if s.1 = 0 then 0 else -1

theorem surveillance_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lR : C.Law) (G : Finset (Fin 3)) (hon : C.State → ℝ),
      BadMinority C ∧ Contract.Exception C lS lR 0 G 3 hon ∧ Contract.Banded C lS lR (-1) 0 ∧
        (∀ s, ¬ C.bad s 0 → hon s ≤ 0) ∧ C.Superior lR lS ∧ ¬ C.Justified lS ∧ C.Justified lR := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wSV (fun _ _ _ => ()) (fun _ _ => True)
  have hE : Contract.Exception C true false 0 univ 3 honSV := by
    refine ⟨trivial, fun s b hb => absurd (Finset.mem_univ b) hb, fun s hs => ?_, fun s hs => ?_⟩
    · have h0 : s.1 = 0 := hs.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wSV true s b - wSV false s b) = -3
      simp [wSV, h0]
    · have h0 : s.1 ≠ 0 := fun h => hs h.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wSV true s b - wSV false s b) = honSV s
      rcases s with ⟨j, u⟩
      fin_cases j
      · exact absurd rfl h0
      · simp [Fin.sum_univ_three, wSV, honSV]
      · simp [Fin.sum_univ_three, wSV, honSV]
  have hB : Contract.Banded C true false (-1) 0 := by
    intro s b
    show (wSV true s b < wSV false s b → wSV true s b ≤ -1 ∧ wSV false s b ≤ 0) ∧
      (wSV false s b < wSV true s b → -1 ≤ wSV false s b ∧ 0 ≤ wSV true s b)
    rcases s with ⟨j, u⟩
    fin_cases j <;> fin_cases b <;> norm_num [wSV]
  have hh : ∀ s, ¬ C.bad s 0 → honSV s ≤ 0 := fun s _ => by
    unfold honSV
    split_ifs <;> norm_num
  have hres := massSurveillance_rejected hE hB (by norm_num) hh (by norm_num) (Set.mem_univ _)
  exact ⟨C, true, false, univ, honSV, mk3_badMinority _ _ _, hE, hB, hh, hres.1, hres.2,
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hres.1)⟩

theorem searchAll_G3_model (w : Unit → Fin 3 × Unit → Fin 3 → ℝ) :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (hon : C.State → ℝ), BadMinority C ∧
      (∀ s, ¬ C.bad s 0 → hon s = 1 * badCount C univ s - 1 * (univ : Finset (Fin 3)).card) ∧
        Contract.honestTotal C 0 hon < 0 := by
  let C := mk3 (kd := kd) (hna := hna) Unit Unit Unit w (fun _ _ _ => ()) (fun _ _ => True)
  have hG : BadMinority C := mk3_badMinority _ _ _
  exact ⟨C, fun s => 1 * badCount C univ s - 1 * (univ : Finset (Fin 3)).card, hG, fun _ _ => rfl,
    honestTotal_neg_of_G3 hG trivial (fun _ _ => trivial) univ_nonempty zero_le_one one_pos le_rfl
      fun _ _ => rfl⟩

noncomputable def wSS (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if s.1 = 0 then (if l ∧ b = 1 then -6/5 else 0)
  else if l then (if b = s.1 + 1 then 0 else -1/4) else (if b = s.1 + 1 then -1 else 0)

noncomputable def honSS (s : Fin 3 × Unit) : ℝ := if s.1 = 0 then 0 else 1/2

theorem surveillance_shallow :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lR : C.Law) (G : Finset (Fin 3)) (hon : C.State → ℝ),
      BadMinority C ∧ Contract.Exception C lS lR 0 G (6/5) hon ∧
        (∀ T, C.value T id lS < C.value T id lR) ∧
        (∀ T, C.value T (fun x => min x (-1/4)) lR < C.value T (fun x => min x (-1/4)) lS) ∧
        C.Justified lS ∧ C.Justified lR := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wSS (fun _ _ _ => ()) (fun _ _ => True)
  have hE : Contract.Exception C true false 0 univ (6/5) honSS := by
    refine ⟨trivial, fun s b hb => absurd (Finset.mem_univ b) hb, fun s hs => ?_, fun s hs => ?_⟩
    · have h0 : s.1 = 0 := hs.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wSS true s b - wSS false s b) = -(6/5)
      simp [wSS, h0]
      norm_num
    · have h0 : s.1 ≠ 0 := fun h => hs h.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wSS true s b - wSS false s b) = honSS s
      rcases s with ⟨j, u⟩
      fin_cases j
      · exact absurd rfl h0
      · simp [Fin.sum_univ_three, wSS, honSS]
        norm_num
      · simp [Fin.sum_univ_three, wSS, honSS]
        norm_num
  have hU : ∀ T, C.value T id true < C.value T id false := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wSS]
  have hM : ∀ T, C.value T (fun x => min x (-1/4)) false < C.value T (fun x => min x (-1/4)) true := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wSS]
  exact ⟨C, true, false, univ, honSS, mk3_badMinority _ _ _, hE, hU, hM,
    (mk3_justified_iff _ _ _ true).2 (Contract.not_superior_of_lt (chooser_min (-1/4))
      (Filter.Eventually.of_forall hM)),
    (mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall hU))⟩

noncomputable def wRC (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then -1/4 else (if s.1 = 0 ∧ b = 1 then -3 else 0)

theorem recording_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lR : C.Law),
      BadMinority C ∧ Contract.Banded C lN lR (-1) 0 ∧ C.Superior lR lN ∧ ¬ C.Justified lN ∧
        C.Justified lR := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wRC (fun _ _ _ => ()) (fun _ _ => True)
  have hB : Contract.Banded C false true (-1) 0 := by
    intro s b
    show (wRC false s b < wRC true s b → wRC false s b ≤ -1 ∧ wRC true s b ≤ 0) ∧
      (wRC true s b < wRC false s b → -1 ≤ wRC true s b ∧ 0 ≤ wRC false s b)
    rcases s with ⟨j, u⟩
    fin_cases j <;> fin_cases b <;> norm_num [wRC]
  have hnet : ∀ᶠ T in atTop, Contract.netGain C false true T < 0 := Filter.Eventually.of_forall fun T => by
    rw [← Contract.value_id_sub, mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wRC]
  have hsup : C.Superior true false := Contract.superior_of_banded hB (by norm_num) hnet
  exact ⟨C, false, true, mk3_badMinority _ _ _, hB, hsup, fun hj => hj.2 true (Set.mem_univ _) hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup)⟩

noncomputable def wEN (l : Fin 3) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l = 0 then (if b = s.1 + 1 then -2 else 0)
  else if l = 1 then (if b = s.1 then -1 else 0)
  else (if b = s.1 ∨ b = s.1 + 2 then -1 else 0)

theorem entrapment_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lO lU : C.Law) (off vic : C.State → Fin 3),
      BadMinority C ∧ Contract.PairShift C lN lO off vic ∧ C.Superior lO lU ∧ ¬ C.Justified lN ∧
        ¬ C.Justified lU ∧ C.Justified lO := by
  let C := mk3 (kd := kd) (hna := hna) Unit (Fin 3) Unit wEN (fun _ _ _ => ()) (fun _ _ => True)
  have hS : Contract.PairShift C 0 1 (fun s => s.1) (fun s => s.1 + 1) := by
    refine ⟨fun s => (fin3_succ_ne s.1).symm, fun _ => rfl, fun s => Or.inr ?_, fun s b h1 h2 => ?_,
      ⟨((0 : Fin 3), ()), Or.inl ?_⟩⟩
    · show wEN 0 s (s.1 + 1) ≤ wEN 1 s s.1 ∧ wEN 0 s (s.1 + 1) ≤ wEN 1 s (s.1 + 1) ∧
        wEN 0 s s.1 + wEN 0 s (s.1 + 1) ≤ wEN 1 s s.1 + wEN 1 s (s.1 + 1)
      rcases s with ⟨j, u⟩
      fin_cases j <;> norm_num [wEN]
    · show wEN 0 s b ≤ wEN 1 s b
      rcases s with ⟨j, u⟩
      fin_cases j <;> fin_cases b <;> simp_all [wEN]
    · show wEN 0 ((0 : Fin 3), ()) 0 + wEN 0 ((0 : Fin 3), ()) (0 + 1) <
        wEN 1 ((0 : Fin 3), ()) 0 + wEN 1 ((0 : Fin 3), ()) (0 + 1)
      norm_num [wEN]
  have hle : ∀ s b, C.welfare 2 s b ≤ C.welfare 1 s b := fun s b => by
    show wEN 2 s b ≤ wEN 1 s b
    rcases s with ⟨j, u⟩
    fin_cases j <;> fin_cases b <;> norm_num [wEN]
  have hlt : ∃ s b, C.welfare 2 s b < C.welfare 1 s b :=
    ⟨((0 : Fin 3), ()), 2, by show wEN 2 ((0 : Fin 3), ()) 2 < wEN 1 ((0 : Fin 3), ()) 2; norm_num [wEN]⟩
  have hD := entrapment_defence_superior (C := C) (lU := 2) (lD := 1) (Set.mem_univ _) hle hlt
  have h0 := hS.superior
  refine ⟨C, 0, 1, 2, _, _, mk3_badMinority _ _ _, hS, hD.1, hS.not_justified (Set.mem_univ _), hD.2,
    Set.mem_univ _, fun l' _ hl' => ?_⟩
  fin_cases l'
  · exact Contract.superior_asymm h0 hl'
  · exact Contract.superior_irrefl _ hl'
  · exact Contract.superior_asymm hD.1 hl'

noncomputable def wPS (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  (if b = 0 then -1 else if b = 1 then 1 else 0) - (if l ∧ b = s.1 + 1 then 2 else 0)

theorem strike_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lA : C.Law) (emp off : C.State → Fin 3),
      BadMinority C ∧ Contract.PairShift C lS lA emp off ∧ ¬ C.Justified lS ∧ C.Justified lA := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wPS (fun _ _ _ => ()) (fun _ _ => True)
  have hS : Contract.PairShift C true false (fun _ => 0) (fun _ => 1) := by
    refine ⟨fun _ => (by decide : (0 : Fin 3) ≠ 1), fun _ => rfl, fun s => Or.inl ?_, fun s b h1 h2 => ?_,
      ⟨((1 : Fin 3), ()), Or.inr ⟨2, (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), ?_⟩⟩⟩
    · show wPS true s 0 ≤ wPS false s 0 ∧ wPS true s 1 ≤ wPS false s 1
      rcases s with ⟨j, u⟩
      fin_cases j <;> norm_num [wPS]
    · show wPS true s b ≤ wPS false s b
      rcases s with ⟨j, u⟩
      fin_cases j <;> fin_cases b <;> norm_num [wPS]
    · show wPS true ((1 : Fin 3), ()) 2 < wPS false ((1 : Fin 3), ()) 2
      norm_num [wPS]
  exact ⟨C, true, false, _, _, mk3_badMinority _ _ _, hS, hS.not_justified (Set.mem_univ _),
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hS.superior)⟩

noncomputable def wPN (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 2 then 2 else 1) - (if b = s.1 + 1 then 1/2 else 0) else (if b = 1 then 0 else 2)

theorem strike_split :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lA : C.Law),
      BadMinority C ∧ (∀ s, C.welfare lA s 1 < C.welfare lS s 1) ∧ (∀ T, C.value T id lS < C.value T id lA) ∧
        (∀ T, C.value T (fun x => min x (1/2)) lA < C.value T (fun x => min x (1/2)) lS) ∧
        C.Justified lS ∧ C.Justified lA := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wPN (fun _ _ _ => ()) (fun _ _ => True)
  have hO : ∀ s, C.welfare false s 1 < C.welfare true s 1 := fun s => by
    show wPN false s 1 < wPN true s 1
    rcases s with ⟨j, u⟩
    fin_cases j <;> norm_num [wPN]
  have hU : ∀ T, C.value T id true < C.value T id false := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wPN]
  have hM : ∀ T, C.value T (fun x => min x (1/2)) false < C.value T (fun x => min x (1/2)) true := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wPN]
  exact ⟨C, true, false, mk3_badMinority _ _ _, hO, hU, hM,
    (mk3_justified_iff _ _ _ true).2 (Contract.not_superior_of_lt (chooser_min (1/2))
      (Filter.Eventually.of_forall hM)),
    (mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall hU))⟩

@[deprecated (since := "2026-12-11")] alias mkO := Worlds.mkO
@[deprecated (since := "2026-12-11")] alias holderO := Worlds.holderO
@[deprecated (since := "2026-12-11")] alias mkO_welfare := Worlds.mkO_welfare
@[deprecated (since := "2026-12-11")] alias mkO_bad := Worlds.mkO_bad
@[deprecated (since := "2026-12-11")] alias mkO_value := Worlds.mkO_value
@[deprecated (since := "2026-12-11")] alias mkO_badMinority := Worlds.mkO_badMinority
@[deprecated (since := "2026-12-11")] alias mkO_justified_iff := Worlds.mkO_justified_iff
@[deprecated (since := "2026-12-11")] alias ctrlO := Worlds.ctrlO
@[deprecated (since := "2026-12-11")] alias holders_differ := Worlds.mkO_holders_differ

end Models

@[deprecated (since := "2026-12-11")] alias prevented_zero_of_together := Checks.prevented_zero_of_together
@[deprecated (since := "2026-12-11")] alias dependent_warrant_not_superior := Checks.dependent_warrant_not_superior
@[deprecated (since := "2026-12-11")] alias measureThr := DueProcess.measureThr
@[deprecated (since := "2026-12-11")] alias tOf_eq := DueProcess.tOf_eq
@[deprecated (since := "2026-12-11")] alias measureThr_id := DueProcess.measureThr_id
@[deprecated (since := "2026-12-11")] alias measureThr_mono := DueProcess.measureThr_mono
@[deprecated (since := "2026-12-11")] alias badCount := Contract.badCount
@[deprecated (since := "2026-12-11")] alias badCount_nonneg := Contract.badCount_nonneg
@[deprecated (since := "2026-12-11")] alias sum_badCount := Contract.sum_badCount

end Lex.Policing
