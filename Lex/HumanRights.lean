import Lex.Defences
import Lex.International
import Lex.Checks
import Lex.GeneralTheorems
import Lex.SharesGain

open Finset Filter

namespace Lex.HumanRights

open Contract

section Universal

variable {W : World} {C : Contract W}

theorem worth_same_everywhere (hE : C.EqualBadChance) {holder : C.Office → W.Being} {lA lA' lB lB' : C.Law}
    (RA : Checks.Remedy C holder lA lA') (RB : Checks.Remedy C holder lB lB')
    (haA : W.actor (holder RA.acting)) (hcA : W.actor (holder RA.checking))
    (haB : W.actor (holder RB.acting)) (hcB : W.actor (holder RB.checking))
    (hiA : Checks.Independent C (holder RA.acting) (holder RA.checking))
    (hiB : Checks.Independent C (holder RB.acting) (holder RB.checking))
    (κA κB : W.Being → ℝ) (hκA : ∀ s b, RA.cost s b = κA b) (hκB : ∀ s b, RB.cost s b = κB b)
    (hcost : ∑ b ∈ RA.affected, C.chance b * κA b = ∑ b ∈ RB.affected, C.chance b * κB b)
    (hharm : RA.harmMass = RB.harmMass) : RA.Worth ↔ RB.Worth := by
  rw [RA.worth_iff_indep hE haA hcA hiA κA hκA, RB.worth_iff_indep hE haB hcB hiB κB hκB, hcost, hharm,
    Checks.badChance_eq hE haA haB]

theorem review_everywhere (hE : C.EqualBadChance) {holder : C.Office → W.Being} {lA lA' lB lB' : C.Law}
    (RA : Checks.Remedy C holder lA lA') (RB : Checks.Remedy C holder lB lB')
    (haA : W.actor (holder RA.acting)) (hcA : W.actor (holder RA.checking))
    (haB : W.actor (holder RB.acting)) (hcB : W.actor (holder RB.checking))
    (hiA : Checks.Independent C (holder RA.acting) (holder RA.checking))
    (hiB : Checks.Independent C (holder RB.acting) (holder RB.checking))
    (κA κB : W.Being → ℝ) (hκA : ∀ s b, RA.cost s b = κA b) (hκB : ∀ s b, RB.cost s b = κB b)
    (hcost : ∑ b ∈ RA.affected, C.chance b * κA b = ∑ b ∈ RB.affected, C.chance b * κB b)
    (hharm : RA.harmMass = RB.harmMass) (hwA : RA.Worth) (hpB : RB.Progressive) : C.Superior lB' lB :=
  RB.superior hpB ((worth_same_everywhere hE RA RB haA hcA haB hcB hiA hiB κA κB hκA hκB hcost hharm).1 hwA)

theorem standing_everywhere (l : C.Law) (b : W.Being) (T : ℕ) (φ : ℝ → ℝ) :
    0 < C.chance b ∧ C.value T φ l = ∑ c ∈ W.upto T, C.chance c * Contract.expect C φ l c :=
  ⟨C.chance_pos b, Contract.value_eq T φ l⟩

end Universal

section Review

variable {W : World} {C : Contract W}

theorem badTogether_of_lineage (hL : Corporations.LineageControl C) {a d : W.Being}
    (h : W.lineage a = W.lineage d) : BadTogether C a d :=
  fun s hs => (hL.together s a d h).1 hs

variable {holder : C.Office → W.Being} {l l' : C.Law}

theorem gain_eq_corr (R : Checks.Remedy C holder l l') :
    R.gain = (Checks.mass C (C.bad · (holder R.acting)) -
      Checks.mass C (fun s => C.bad s (holder R.acting) ∧ C.bad s (holder R.checking))) * R.harmMass := by
  rw [R.gain_eq, R.mass_stops]

theorem less_correlated_prevents_more {l₁ l₁' l₂ l₂' : C.Law} (R₁ : Checks.Remedy C holder l₁ l₁')
    (R₂ : Checks.Remedy C holder l₂ l₂') (hact : holder R₁.acting = holder R₂.acting)
    (hH : R₁.harmMass = R₂.harmMass) (hH0 : 0 ≤ R₂.harmMass)
    (hq : Checks.mass C (fun s => C.bad s (holder R₂.acting) ∧ C.bad s (holder R₂.checking)) ≤
      Checks.mass C (fun s => C.bad s (holder R₁.acting) ∧ C.bad s (holder R₁.checking))) :
    R₁.gain ≤ R₂.gain := by
  rw [gain_eq_corr R₁, gain_eq_corr R₂, hH, hact]
  rw [hact] at hq
  exact mul_le_mul_of_nonneg_right (by linarith) hH0

theorem above_superior (hE : C.EqualBadChance) (R : Checks.Remedy C holder l l') (hp : R.Progressive)
    (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking))
    (hind : Checks.Independent C (holder R.acting) (holder R.checking)) (κ : W.Being → ℝ)
    (hκ : ∀ s b, R.cost s b = κ b)
    (hlt : ∑ b ∈ R.affected, C.chance b * κ b <
      Checks.badChance C (holder R.acting) * (1 - Checks.badChance C (holder R.acting)) * R.harmMass) :
    C.Superior l' l :=
  R.superior hp ((R.worth_iff_indep hE ha hc hind κ hκ).2 hlt)

def OfPolity (K : Control C) (holder : C.Office → W.Being) (og o : C.Office) : Prop :=
  K.Same (holder o) (holder og)

theorem review_outside {K : Control C} (h : C.CheckedC holder K l) (og : C.Office) :
    ∃ o', ¬ OfPolity K holder og o' ∧ C.checks l o' og :=
  h.1 og

theorem justified_review_outside {K : Control C} (hl : C.Justified l) (P : Checks.CheckPremiseC C holder K)
    (og : C.Office) : ∃ o', ¬ OfPolity K holder og o' ∧ C.checks l o' og :=
  review_outside (Checks.justified_checkedC hl P) og

end Review

section Exhaustion

def directLoss (pS H cS : ℝ) : ℝ := pS * H + cS

def exhaustLoss (qL pS H cL cS : ℝ) : ℝ := cL + qL * (pS * H + cS)

def localLoss (qL H cL : ℝ) : ℝ := qL * H + cL

theorem exhaust_le_direct_iff (qL pS H cL cS : ℝ) :
    exhaustLoss qL pS H cL cS ≤ directLoss pS H cS ↔ cL ≤ (1 - qL) * (pS * H + cS) := by
  have e : exhaustLoss qL pS H cL cS - directLoss pS H cS = cL - (1 - qL) * (pS * H + cS) := by
    unfold exhaustLoss directLoss; ring
  constructor <;> intro h <;> linarith

theorem exhaust_lt_direct_iff (qL pS H cL cS : ℝ) :
    exhaustLoss qL pS H cL cS < directLoss pS H cS ↔ cL < (1 - qL) * (pS * H + cS) := by
  have e : exhaustLoss qL pS H cL cS - directLoss pS H cS = cL - (1 - qL) * (pS * H + cS) := by
    unfold exhaustLoss directLoss; ring
  constructor <;> intro h <;> linarith

theorem exhaust_residual_le {qL pS H : ℝ} (_hq0 : 0 ≤ qL) (hq1 : qL ≤ 1) (hpH : 0 ≤ pS * H) :
    qL * (pS * H) ≤ pS * H := by
  nlinarith

theorem exhaust_ineffective {pS H cL cS : ℝ} (hcL : 0 < cL) :
    directLoss pS H cS < exhaustLoss 1 pS H cL cS := by
  unfold directLoss exhaustLoss; linarith

theorem supra_stage_worth_iff {qL pS H cL cS : ℝ} (hq : 0 < qL) :
    exhaustLoss qL pS H cL cS < localLoss qL H cL ↔ cS < (1 - pS) * H := by
  have e : localLoss qL H cL - exhaustLoss qL pS H cL cS = qL * ((1 - pS) * H - cS) := by
    unfold localLoss exhaustLoss; ring
  constructor
  · intro h
    have : 0 < qL * ((1 - pS) * H - cS) := by linarith
    have := (pos_iff_pos_of_mul_pos this).1 hq
    linarith
  · intro h
    have : 0 < qL * ((1 - pS) * H - cS) := mul_pos hq (by linarith)
    linarith

theorem exhaust_under_G (p H cL cS : ℝ) :
    exhaustLoss p p H cL cS ≤ directLoss p H cS ↔ cL ≤ (1 - p) * (p * H + cS) :=
  exhaust_le_direct_iff p p H cL cS

end Exhaustion

section Complaint

variable {W : World} {C : Contract W}

open Classical in

structure Complaint (C : Contract W) (lI lS l0 : C.Law) where
  stops : C.State → Prop
  lodgedS : C.State → Prop
  harm : W.Being → ℝ
  cost : C.State → W.Being → ℝ
  harm_nonneg : ∀ b, 0 ≤ harm b
  welfare_I : ∀ s b, C.welfare lI s b = C.welfare l0 s b + (if stops s then harm b else 0) - cost s b
  welfare_S : ∀ s b, C.welfare lS s b = C.welfare l0 s b + (if stops s ∧ lodgedS s then harm b else 0) - cost s b

namespace Complaint

variable {lI lS l0 : C.Law}

theorem welfare_le (K : Complaint C lI lS l0) (s : C.State) (b : W.Being) : C.welfare lS s b ≤ C.welfare lI s b := by
  rw [K.welfare_I, K.welfare_S]
  by_cases h1 : K.stops s
  · by_cases h2 : K.lodgedS s
    · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩]
    · rw [ite_eq_left h1, ite_eq_right (fun h => h2 h.2)]
      linarith [K.harm_nonneg b]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]

theorem prefers (K : Complaint C lI lS l0) : C.Prefers lI lS := prefers_of_le K.welfare_le

theorem superior (K : Complaint C lI lS l0) (h : ∃ s b, K.stops s ∧ ¬ K.lodgedS s ∧ 0 < K.harm b) :
    C.Superior lI lS := by
  refine superior_of_paretoBetter ⟨K.welfare_le, ?_⟩
  obtain ⟨s, b, h1, h2, h3⟩ := h
  refine ⟨s, b, ?_⟩
  rw [K.welfare_I, K.welfare_S, ite_eq_left h1, ite_eq_right (fun h => h2 h.2)]
  linarith

theorem stateOnly_not_justified (K : Complaint C lI lS l0) (hI : lI ∈ C.feasible)
    (h : ∃ s b, K.stops s ∧ ¬ K.lodgedS s ∧ 0 < K.harm b) :
    ¬ C.Justified lS :=
  not_justified_of_superior hI (K.superior h)

end Complaint

end Complaint

section Refugees

variable {W : World} {C : Contract W}

open Classical in

structure Refuge (C : Contract W) (l l' : C.Law) (b : W.Being) (H : ℝ) : Prop where
  sov : ∀ s, C.welfare l s b ≤ C.welfare l' s b
  escapes : H ≤ C.expWelfare l' b - C.expWelfare l b
  bounded : ∀ᶠ T in atTop,
    ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c) ≤ C.chance b * H

theorem return_fails_freedom_step (L : Liberties C) {l : C.Law} {b : W.Being} {x : W.Liberty} {H : ℝ}
    (hx : ¬ C.free l b x) (hf : L.lift l b x ∈ C.feasible) (hR : Refuge C l (L.lift l b x) b H) :
    ¬ WeighedFreedomStrict C L.competent L.lift l := by
  intro h
  obtain ⟨T, h1, h2, h3⟩ := ((h b x hx hf).and ((eventually_ge_atTop (W.gen b)).and hR.bounded)).exists
  have key := (International.migration_passes_strict_iff L.competent hR.sov h2).1 h1
  have := mul_le_mul_of_nonneg_left hR.escapes (C.chance_pos b).le
  linarith

theorem return_not_in_cascade (I : Institutions C) {t : ℝ}
    (hex : ∃ l' ∈ cascadeSuffering C, WeighedFreedomStrict C I.competent I.lift l') {l : C.Law} {b : W.Being}
    {x : W.Liberty} {H : ℝ} (hx : ¬ C.free l b x) (hf : I.lift l b x ∈ C.feasible)
    (hR : Refuge C l (I.lift l b x) b H) : l ∉ Cascade C I t :=
  General.not_mem_cascade_of_not_weighed I t (return_fails_freedom_step I.toLiberties hx hf hR) hex

open Classical in

theorem return_rejected_with_sharing_of_sharesGain {G : Finset W.Being} {l l' : C.Law} {b : W.Being}
    {H : C.State → ℝ} (hS : Contract.SharesGain C G l l') (hb : b ∈ G)
    (hout : ∀ s c, c ∉ G → C.welfare l s c ≤ C.welfare l' s c)
    (hgain : ∀ s, H s ≤ C.welfare l' s b - C.welfare l s b)
    (hstrict : ∃ s, ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) < H s) : ¬ C.Justified l := by
  have hdiff : ∀ s, total C G l' s - total C G l s =
      (C.welfare l' s b - C.welfare l s b) - ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) := by
    intro s
    unfold Contract.total
    rw [← Finset.add_sum_erase G _ hb, ← Finset.add_sum_erase G (fun c => C.welfare l s c) hb,
      Finset.sum_sub_distrib]
    ring
  obtain ⟨s, hs⟩ := hstrict
  refine hS.not_justified hout ⟨s, ?_⟩
  have := hdiff s
  linarith [hgain s]

open Classical in

theorem return_rejected_with_sharing {G : Finset W.Being} {l l' : C.Law} {b : W.Being} {H : C.State → ℝ}
    (hR : Redistributable C G l') (hb : b ∈ G) (hout : ∀ s c, c ∉ G → C.welfare l s c ≤ C.welfare l' s c)
    (hgain : ∀ s, H s ≤ C.welfare l' s b - C.welfare l s b)
    (hloss : ∀ s, ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) ≤ H s)
    (hstrict : ∃ s, ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) < H s) : ¬ C.Justified l := by
  have hdiff : ∀ s, total C G l' s - total C G l s =
      (C.welfare l' s b - C.welfare l s b) - ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) := by
    intro s
    unfold Contract.total
    rw [← Finset.add_sum_erase G _ hb, ← Finset.add_sum_erase G (fun c => C.welfare l s c) hb,
      Finset.sum_sub_distrib]
    ring
  refine return_rejected_with_sharing_of_sharesGain (hR.sharesGain fun s => ?_) hb hout hgain hstrict
  have := hdiff s
  linarith [hgain s, hloss s]

theorem return_fails_step0 {l l' : C.Law} (hl' : l' ∈ C.feasible) {s : C.State} {b : W.Being}
    (hless : C.suffering l' s b < C.suffering l s b) (hnc : ¬ C.consents l s b)
    (hexp : C.expWelfare l b < C.expWelfare l' b)
    (hno : ∀ b', Contract.expSuffering C l' b' < Contract.expSuffering C l b) : ¬ ProtectsExAnte C l :=
  Contract.not_protectsExAnte_of hl' hless hnc hexp hno

theorem return_fails_veiled {l l' : C.Law} (hl' : l' ∈ C.feasible) (hle : ∀ s b, C.suffering l' s b ≤ C.suffering l s b)
    {s : C.State} {b : W.Being} (hless : C.suffering l' s b < C.suffering l s b) (hnc : ¬ C.consents l s b) :
    ¬ VeiledProtects C l :=
  Contract.not_veiledProtects_of_lt hl' hle hless hnc

theorem return_not_in_cascade_step0 (I : Institutions C) (t : ℝ) (h : ∃ l', C.Justified l' ∧ VeiledProtects C l')
    {l : C.Law} (hl : ¬ VeiledProtects C l) : l ∉ Cascade C I t :=
  Contract.not_mem_cascade_of_not_protects I t h hl

theorem exclusion_by_status_rejected {lF lK : C.Law} {b : W.Being} (h : PersonalRights.ConductSuffices C lF lK b)
    (hK : lK ∈ C.feasible) : ¬ C.Justified lF :=
  PersonalRights.forfeiture_rejected h hK

open Classical in

theorem same_harm_same_claim (compt : C.State → W.Being → Prop) {l l₁ l₂ : C.Law} {b₁ b₂ : W.Being} {T : ℕ}
    (h₁ : ∀ s, C.welfare l s b₁ ≤ C.welfare l₁ s b₁) (h₂ : ∀ s, C.welfare l s b₂ ≤ C.welfare l₂ s b₂)
    (hT₁ : W.gen b₁ ≤ T) (hT₂ : W.gen b₂ ≤ T) (hch : C.chance b₁ = C.chance b₂)
    (hg : C.expWelfare l₁ b₁ - C.expWelfare l b₁ = C.expWelfare l₂ b₂ - C.expWelfare l b₂)
    (hp : ∑ c ∈ (W.upto T).erase b₁, C.chance c * (C.expWelfare l c - C.expWelfare l₁ c) =
      ∑ c ∈ (W.upto T).erase b₂, C.chance c * (C.expWelfare l c - C.expWelfare l₂ c)) :
    valueP C T id (judged C compt l l₁ b₁) < C.value T id l ↔
      valueP C T id (judged C compt l l₂ b₂) < C.value T id l := by
  rw [International.migration_passes_strict_iff compt h₁ hT₁, International.migration_passes_strict_iff compt h₂ hT₂,
    hch, hg, hp]

end Refugees

section Quotas

noncomputable def hostCost {ι : Type*} (P : Finset ι) (κ q : ι → ℝ) : ℝ := ∑ i ∈ P, κ i * q i ^ 2 / 2

theorem hostCost_gap {ι : Type*} (P : Finset ι) (κ q q' : ι → ℝ) (m : ℝ) (hq : ∀ i ∈ P, κ i * q' i = m)
    (hsum : ∑ i ∈ P, q i = ∑ i ∈ P, q' i) :
    hostCost P κ q - hostCost P κ q' = ∑ i ∈ P, κ i * (q i - q' i) ^ 2 / 2 := by
  have h1 : ∑ i ∈ P, κ i * q' i * (q i - q' i) = 0 := by
    rw [Finset.sum_congr rfl fun i hi => by rw [hq i hi], ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, sub_self,
      mul_zero]
  unfold hostCost
  rw [← Finset.sum_sub_distrib]
  have e : ∀ i ∈ P, κ i * q i ^ 2 / 2 - κ i * q' i ^ 2 / 2 =
      κ i * (q i - q' i) ^ 2 / 2 + κ i * q' i * (q i - q' i) := fun i _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, h1, add_zero]

theorem hostCost_le {ι : Type*} (P : Finset ι) (κ q q' : ι → ℝ) (m : ℝ) (hκ : ∀ i ∈ P, 0 ≤ κ i)
    (hq : ∀ i ∈ P, κ i * q' i = m) (hsum : ∑ i ∈ P, q i = ∑ i ∈ P, q' i) :
    hostCost P κ q' ≤ hostCost P κ q := by
  have := hostCost_gap P κ q q' m hq hsum
  have h0 : 0 ≤ ∑ i ∈ P, κ i * (q i - q' i) ^ 2 / 2 :=
    Finset.sum_nonneg fun i hi => div_nonneg (mul_nonneg (hκ i hi) (sq_nonneg _)) zero_le_two
  linarith

theorem hostCost_lt {ι : Type*} (P : Finset ι) (κ q q' : ι → ℝ) (m : ℝ) (hκ : ∀ i ∈ P, 0 < κ i)
    (hq : ∀ i ∈ P, κ i * q' i = m) (hsum : ∑ i ∈ P, q i = ∑ i ∈ P, q' i) (hne : ∃ i ∈ P, q i ≠ q' i) :
    hostCost P κ q' < hostCost P κ q := by
  have := hostCost_gap P κ q q' m hq hsum
  obtain ⟨j, hj, hqj⟩ := hne
  have hpos : 0 < ∑ i ∈ P, κ i * (q i - q' i) ^ 2 / 2 :=
    Finset.sum_pos' (fun i hi => div_nonneg (mul_nonneg (hκ i hi).le (sq_nonneg _)) zero_le_two)
      ⟨j, hj, div_pos (mul_pos (hκ j hj) (by positivity)) zero_lt_two⟩
  linarith

noncomputable def quotaPrice {ι : Type*} (P : Finset ι) (κ : ι → ℝ) (Q : ℝ) : ℝ := Q / ∑ j ∈ P, 1 / κ j

noncomputable def quotaAlloc {ι : Type*} (P : Finset ι) (κ : ι → ℝ) (Q : ℝ) (i : ι) : ℝ :=
  quotaPrice P κ Q * (1 / κ i)

theorem market_clears {ι : Type*} (P : Finset ι) (κ : ι → ℝ) (hκ : ∀ i ∈ P, 0 < κ i) (hP : P.Nonempty) (Q : ℝ) :
    (∀ i ∈ P, κ i * quotaAlloc P κ Q i = quotaPrice P κ Q) ∧ ∑ i ∈ P, quotaAlloc P κ Q i = Q := by
  have hS : 0 < ∑ j ∈ P, 1 / κ j := Finset.sum_pos (fun j hj => one_div_pos.2 (hκ j hj)) hP
  refine ⟨fun i hi => ?_, ?_⟩
  · unfold quotaAlloc
    rw [mul_comm, mul_assoc, one_div_mul_cancel (hκ i hi).ne', mul_one]
  · unfold quotaAlloc quotaPrice
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ Q hS.ne'

variable {W : World} {C : Contract W}

theorem quotas_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law}
    {κ0 : C.State → ℝ} {cFixed cMarket : ℝ} (hS : Contract.SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ0 s - cFixed) (hl' : ∀ s, total C G l' s = κ0 s - cMarket)
    (hlt : cMarket < cFixed) : ¬ C.Justified l :=
  hS.costlier_not_justified hout hl hl' hlt

theorem quotas_not_justified [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {κ0 : C.State → ℝ}
    {cFixed cMarket : ℝ} (hR : Redistributable C G l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ0 s - cFixed) (hl' : ∀ s, total C G l' s = κ0 s - cMarket)
    (hlt : cMarket < cFixed) : ¬ C.Justified l :=
  quotas_not_justified_of_sharesGain (hR.sharesGain fun s => by rw [hl s, hl' s]; linarith) hout hl hl' hlt

end Quotas

namespace Models

open Worlds
open Worlds.Four (mk mk_pBad mk_badMinority mk_upto mk_expWelfare)

variable {w : Bool → Fin 4 → Fin 4 → ℝ} {fr : Bool → Fin 4 → Unit → Prop}

def frMove (l : Bool) (b : Fin 4) (_ : Unit) : Prop := l = true ∨ b ≠ 0

def libMove (w : Bool → Fin 4 → Fin 4 → ℝ) : Liberties (mk w frMove) where
  lift _ _ _ := true
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  competent _ _ := True
  exact l b x hx _ :=
    { frees := Or.inl rfl
      free_else := fun c y hc => iff_of_true (Or.inl rfl)
        (Or.inr fun e => hx (Or.inr fun e' => hc ⟨e.trans e'.symm, Subsingleton.elim _ _⟩))
      holds_eq := fun _ _ => Iff.rfl
      checks_eq := fun _ _ => Iff.rfl
      needs_eq := fun _ => rfl
      assigned_eq := fun _ => rfl
      inForce_eq := fun _ => Iff.rfl }
  feasible_of_exact _ _ _ _ _ _ _ _ := Set.mem_univ _

def wRef (l : Bool) (_ : Fin 4) (b : Fin 4) : ℝ :=
  if l then (if b = 0 then 1 else 0) else (if b = 0 then -4 else if b = 3 then 0 else 1)

theorem refuge_premise : Refuge (mk wRef frMove) false true 0 20 where
  sov s := by show wRef false s 0 ≤ wRef true s 0; norm_num [wRef]
  escapes := by
    rw [mk_expWelfare (fun _ _ _ => rfl), mk_expWelfare (fun _ _ _ => rfl)]
    norm_num [wRef]
  bounded := Filter.Eventually.of_forall fun T => by
    rw [mk_upto, sum_erase_univ _ 0]
    simp only [mk_expWelfare (w := wRef) (fr := frMove) (fun _ _ _ => rfl)]
    norm_num [Fin.sum_univ_four, wRef]

theorem refuge_model :
    ¬ WeighedFreedomStrict (mk wRef frMove) (libMove wRef).competent (libMove wRef).lift false ∧
      (mk wRef frMove).Superior true false ∧ ¬ (mk wRef frMove).Justified false ∧
      (mk wRef frMove).Justified true ∧ BadMinority (mk wRef frMove) := by
  have hsup : (mk wRef frMove).Superior true false := by
    refine Contract.superior_of_banded (lo := 0) (hi := 1) ?_ (by norm_num) ?_
    · intro s b
      show (wRef false s b < wRef true s b → wRef false s b ≤ 0 ∧ wRef true s b ≤ 1) ∧
        (wRef true s b < wRef false s b → 0 ≤ wRef true s b ∧ 1 ≤ wRef false s b)
      fin_cases b <;> norm_num [wRef]
    · refine Filter.Eventually.of_forall fun T => ?_
      unfold Contract.netGain
      rw [mk_upto]
      show ∑ s : Fin 4, ∑ b : Fin 4, (1 : ℝ) * 1 * (wRef false s b - wRef true s b) < 0
      norm_num [Fin.sum_univ_four, wRef]
  refine ⟨return_fails_freedom_step (libMove wRef) (b := 0) (x := ()) (by simp [frMove]) (Set.mem_univ _)
      refuge_premise, hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
      mk_badMinority⟩
  cases l'
  · exact Contract.superior_asymm hsup
  · exact superior_irrefl _

def wDanger (l : Bool) (_ : Fin 4) (b : Fin 4) : ℝ :=
  if l then (if b = 0 then 1 else if b = 3 then 0 else -2) else (if b = 0 then -1 else if b = 3 then 0 else 1)

theorem danger_model :
    (¬ ∃ H, Refuge (mk wDanger frMove) false true 0 H) ∧
      WeighedFreedomStrict (mk wDanger frMove) (libMove wDanger).competent (libMove wDanger).lift false ∧
      (mk wDanger frMove).Justified false ∧ BadMinority (mk wDanger frMove) := by
  have hexp := mk_expWelfare (w := wDanger) (fr := frMove) (fun _ _ _ => rfl)
  refine ⟨?_, ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  · rintro ⟨H, hR⟩
    have h1 := hR.escapes
    obtain ⟨T, hT⟩ := hR.bounded.exists
    rw [hexp, hexp] at h1
    rw [mk_upto, sum_erase_univ _ 0] at hT
    simp only [hexp] at hT
    norm_num [Fin.sum_univ_four, wDanger] at h1 hT
    linarith
  · intro b x hx _
    have hb : b = 0 := by
      by_contra h
      exact hx (Or.inr h)
    subst hb
    have hsov : ∀ s, (mk wDanger frMove).welfare false s 0 ≤ (mk wDanger frMove).welfare true s 0 := fun s => by
      show wDanger false s 0 ≤ wDanger true s 0
      norm_num [wDanger]
    refine Filter.Eventually.of_forall fun T => ?_
    rw [show (libMove wDanger).lift false 0 x = true from rfl,
      International.judged_eq_of_le (libMove wDanger).competent hsov]
    show (mk wDanger frMove).value T id true < (mk wDanger frMove).value T id false
    unfold Contract.value
    rw [mk_upto]
    show ∑ s : Fin 4, ∑ b : Fin 4, (1 : ℝ) * 1 * id (wDanger true s b) <
      ∑ s : Fin 4, ∑ b : Fin 4, (1 : ℝ) * 1 * id (wDanger false s b)
    norm_num [Fin.sum_univ_four, wDanger]
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_floor (t := -1) (fun s b => ?_) ⟨0, 1, ?_⟩
      · show (-1 : ℝ) ≤ wDanger false s b
        fin_cases b <;> norm_num [wDanger]
      · show wDanger true 0 1 < -1
        norm_num [wDanger]

def wDer (self : Bool) (l : Bool) (s b : Fin 4) : ℝ :=
  if l then
    (if s = 2 then (if b = 2 then -3 else 0) else if s = 0 ∧ self = true ∧ b = 3 then -4 else 0)
  else (if s = 2 ∧ (b = 1 ∨ b = 3) then -3 else 0)

def honDer (s : Fin 4) : ℝ := if s = 2 then 3 else 0

def frAll (_ : Bool) (_ : Fin 4) (_ : Unit) : Prop := True

theorem derog_self_model :
    Derogation (mk (wDer true) frAll) true false 0 0 (· = 2) univ 4 honDer ∧
      (mk (wDer true) frAll).Superior false true ∧ ¬ (mk (wDer true) frAll).Justified true ∧
      BadMinority (mk (wDer true) frAll) := by
  have hsup : (mk (wDer true) frAll).Superior false true := by
    refine Contract.superior_of_banded (lo := -3) (hi := 0) ?_ (by norm_num) ?_
    · intro s b
      show (wDer true true s b < wDer true false s b → wDer true true s b ≤ -3 ∧ wDer true false s b ≤ 0) ∧
        (wDer true false s b < wDer true true s b → -3 ≤ wDer true false s b ∧ 0 ≤ wDer true true s b)
      fin_cases s <;> fin_cases b <;> norm_num [wDer]
    · refine Filter.Eventually.of_forall fun T => ?_
      unfold Contract.netGain
      rw [mk_upto]
      show ∑ s : Fin 4, ∑ b : Fin 4, (1 : ℝ) * 1 * (wDer true true s b - wDer true false s b) < 0
      norm_num [Fin.sum_univ_four, wDer]
  refine ⟨⟨trivial, fun s b hb => absurd (Finset.mem_univ b) hb, fun s hs => ?_, fun s hs => ?_⟩, hsup,
    fun hj => hj.2 false (Set.mem_univ _) hsup, mk_badMinority⟩
  · have hs0 : s = 0 := hs.symm
    subst hs0
    simp only [Fin.sum_univ_four]
    simp +decide [wDer, oneBad]
  · have hs0 : s ≠ 0 := fun h => hs h.symm
    fin_cases s
    · exact absurd rfl hs0
    all_goals (simp only [Fin.sum_univ_four]; simp +decide [wDer, honDer])

theorem derog_indep_model :
    Derogation (mk (wDer false) frAll) true false 0 1 (· = 2) univ 4 honDer ∧
      (mk (wDer false) frAll).Justified true ∧ BadMinority (mk (wDer false) frAll) := by
  refine ⟨⟨trivial, fun s b hb => absurd (Finset.mem_univ b) hb, fun s hs => ?_, fun s hs => ?_⟩,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  · have hs0 : s = 0 := hs.symm
    subst hs0
    simp only [Fin.sum_univ_four]
    simp +decide [wDer, oneBad]
  · have hs0 : s ≠ 0 := fun h => hs h.symm
    fin_cases s
    · exact absurd rfl hs0
    all_goals (simp only [Fin.sum_univ_four]; simp +decide [wDer, honDer])
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_)
      unfold Contract.value
      rw [mk_upto]
      show ∑ s : Fin 4, ∑ b : Fin 4, (1 : ℝ) * 1 * id (wDer false false s b) <
        ∑ s : Fin 4, ∑ b : Fin 4, (1 : ℝ) * 1 * id (wDer false true s b)
      norm_num [Fin.sum_univ_four, wDer]
    · exact superior_irrefl _

def wCompl (l : Bool) (s b : Fin 4) : ℝ := if b = 3 ∧ (l = false ∨ s = 0) then -1 else 0

theorem complaint_model :
    ∃ K : Complaint (mk wCompl frAll) true false false,
      (∃ s b, K.stops s ∧ ¬ K.lodgedS s ∧ 0 < K.harm b) ∧ (mk wCompl frAll).Superior true false := by
  let K : Complaint (mk wCompl frAll) true false false :=
    { stops := fun s => s ≠ 0
      lodgedS := fun _ => False
      harm := fun b => if b = 3 then 1 else 0
      cost := fun _ _ => 0
      harm_nonneg := fun b => by by_cases h : b = 3 <;> simp [h]
      welfare_I := fun s b => by
        fin_cases s <;> fin_cases b <;> simp +decide [wCompl]
      welfare_S := fun s b => by
        simp }
  have h : ∃ s b, K.stops s ∧ ¬ K.lodgedS s ∧ 0 < K.harm b :=
    ⟨1, 3, show (1 : Fin 4) ≠ 0 by decide, fun h => h, show (0 : ℝ) < if (3 : Fin 4) = 3 then 1 else 0 by norm_num⟩
  exact ⟨K, h, K.superior h⟩

theorem exhaust_example :
    directLoss (1 / 4) 8 2 = 4 ∧ exhaustLoss (1 / 4) (1 / 4) 8 1 2 = 2 ∧ exhaustLoss 1 (1 / 4) 8 1 2 = 5 := by
  unfold directLoss exhaustLoss
  norm_num

theorem quota_example :
    hostCost univ ![(1 : ℝ), 2] ![3 / 2, 3 / 2] = 27 / 8 ∧ hostCost univ ![(1 : ℝ), 2] ![2, 1] = 3 := by
  unfold hostCost
  simp [Fin.sum_univ_two]
  norm_num

@[deprecated (since := "2026-12-11")] alias sum_erase_univ := Lex.sum_erase_univ
@[deprecated (since := "2026-12-11")] alias mk := Lex.Worlds.Four.mk
@[deprecated (since := "2026-12-11")] alias mk_pBad := Lex.Worlds.Four.mk_pBad
@[deprecated (since := "2026-12-11")] alias mk_badMinority := Lex.Worlds.Four.mk_badMinority
@[deprecated (since := "2026-12-11")] alias mk_upto := Lex.Worlds.Four.mk_upto
@[deprecated (since := "2026-12-11")] alias mk_expWelfare := Lex.Worlds.Four.mk_expWelfare

end Models

@[deprecated (since := "2026-12-11")] alias BadTogether := Lex.Contract.BadTogether
@[deprecated (since := "2026-12-11")] alias BadTogether.refl := Lex.Contract.BadTogether.refl
@[deprecated (since := "2026-12-11")] alias within_prevented_zero := Lex.Checks.within_prevented_zero
@[deprecated (since := "2026-12-11")] alias within_gain_zero := Lex.Checks.within_gain_zero
@[deprecated (since := "2026-12-11")] alias within_welfare_le := Lex.Checks.within_welfare_le
@[deprecated (since := "2026-12-11")] alias within_prefers_none := Lex.Checks.within_prefers_none
@[deprecated (since := "2026-12-11")] alias within_not_superior := Lex.Checks.within_not_superior
@[deprecated (since := "2026-12-11")] alias within_rejected := Lex.Checks.within_rejected
@[deprecated (since := "2026-12-11")] alias Derogation := Lex.Contract.Derogation
@[deprecated (since := "2026-12-11")] alias honestE := Lex.Contract.honestE
@[deprecated (since := "2026-12-11")] alias abuseMass := Lex.Contract.abuseMass
@[deprecated (since := "2026-12-11")] alias Derogation.netGain_eq := Lex.Contract.Derogation.netGain_eq
@[deprecated (since := "2026-12-11")] alias Derogation.util_iff := Lex.Contract.Derogation.util_iff
@[deprecated (since := "2026-12-11")] alias Derogation.rule_superior := Lex.Contract.Derogation.rule_superior
@[deprecated (since := "2026-12-11")] alias abuseMass_of_together := Lex.Contract.abuseMass_of_together
@[deprecated (since := "2026-12-11")] alias abuseMass_le := Lex.Contract.abuseMass_le
@[deprecated (since := "2026-12-11")] alias abuseMass_le_union := Lex.Contract.abuseMass_le_union
@[deprecated (since := "2026-12-11")] alias Derogation.not_rejected := Lex.Contract.Derogation.not_rejected
@[deprecated (since := "2026-12-11")] alias honestE_le := Lex.Contract.honestE_le
@[deprecated (since := "2026-12-11")] alias Derogation.toException := Lex.Contract.Derogation.toException
@[deprecated (since := "2026-12-11")] alias Derogation.rule_superior_of_standard := Lex.Contract.Derogation.rule_superior_of_standard
@[deprecated (since := "2026-12-11")] alias Derogation.rule_superior_above_bound := Lex.Contract.Derogation.rule_superior_above_bound
@[deprecated (since := "2026-12-11")] alias OrderR := Lex.Contract.OrderR
@[deprecated (since := "2026-12-11")] alias orderR_univ := Lex.Contract.orderR_univ
@[deprecated (since := "2026-12-11")] alias orderR_nonempty := Lex.Contract.orderR_nonempty
@[deprecated (since := "2026-12-11")] alias orderR_justifiedWithin := Lex.Contract.orderR_justifiedWithin
@[deprecated (since := "2026-12-11")] alias orderR_no_derogation := Lex.Contract.orderR_no_derogation

end Lex.HumanRights
