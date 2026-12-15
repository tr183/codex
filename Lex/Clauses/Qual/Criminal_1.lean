import Lex.Clauses.Qual.FeaturesCriminal
import Lex.Criminal
import Lex.CriminalGeneral
import Lex.CriminalProcedure
import Lex.Transitions
import Lex.Step1DefaultsB
import Lex.KillingRegime
import Lex.Unverifiable
import Lex.Defences
import Lex.Policing
import Lex.PaternalismInfo
import Lex.VeilRanked

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Criminal

variable {W : World} {C : Contract W}

def R7_5 (l c : C.Law) : Prop := Picks l c

theorem R7_5_iff {S : DueProcess.Sanctions C} (hA : DueProcess.Announced S) (hC : DueProcess.CostOnly S)
    {l lE : C.Law} (hm : C.feasible = {l, lE}) (hr : S.Retroactive lE) (c : C.Law) : R7_5 l c ↔ C.Justified c :=
  picks_iff_of_not_justified hm (Transitions.unpublished_sanction_not_justified hA hC hr) c

def R2_3 (P : Lex.Criminal.DM) : Prop := ∀ r : Finset Bool, (r = Finset.univ ∨ false ∈ r) → ¬ P.deters r

theorem R2_3_iff (P : Lex.Criminal.DM) : R2_3 P ↔ ∀ r : Finset Bool, P.deters r → r = {true} := by
  constructor
  · intro h r hr
    have hf : false ∉ r := fun hf => h r (Or.inr hf) hr
    by_cases ht : true ∈ r
    · ext x; cases x <;> simp [hf, ht]
    · exfalso
      have he : r = ∅ := by ext x; cases x <;> simp [hf, ht]
      rw [he] at hr
      exact P.not_deters_empty hr
  · intro h r hr hd
    have h1 := h r hd
    rcases hr with h2 | hf
    · have h3 : false ∈ ({true} : Finset Bool) := by rw [← h1, h2]; exact Finset.mem_univ _
      simp at h3
    · rw [h1] at hf; simp at hf

section PartIII

def R8_2 (lD c : C.Law) : Prop := Picks lD c

theorem R8_2_iff {lN lD : C.Law} {x y : W.Being} (h : CriminalGeneral.EasyRescue C lN lD x y)
    (hm : C.feasible = {lD, lN}) (c : C.Law) : R8_2 lD c ↔ C.Justified c :=
  picks_iff_of_not_justified hm (h.noDuty_not_justified (by rw [hm]; simp)) c

def R10_2 (π ph Ah pa Aa : ℝ) : Prop := π * ph * Ah < pa * Aa

theorem R10_2_iff {π ph Ah pa Aa : ℝ} (hn : 0 ≤ π * ph) :
    R10_2 π ph Ah pa Aa ↔ ∃ g, g ≤ pa * Aa ∧ ∀ x, x ≤ Ah → π * ph * x < g := by
  constructor
  · exact CriminalGeneral.act_based_reaches hn
  · rintro ⟨g, hg, hx⟩
    exact lt_of_lt_of_le (hx Ah le_rfl) hg

def R13_4 (ga sa p : ℝ) : Prop := ga ≤ p * sa

theorem R13_4_iff {r : Prop} (hr : r) {gu su p : ℝ} (hu : p * su < gu) (ga sa : ℝ) :
    R13_4 ga sa p ↔ ¬ CriminalGeneral.Committed r gu su ga sa p :=
  (CriminalGeneral.agent_answers hr hu ga sa).symm

open Suffering in

def R25_2 (M : Step1DefaultsB.SMData) (c : (contract M.spec).Law) : Prop :=
  Picks (C := contract M.spec) true c

open Suffering in

theorem R25_2_iff (M : Step1DefaultsB.SMData) (I : Institutions (contract M.spec)) (t : ℝ)
    (hreg : M.c < M.d ∨ ((contract M.spec).Justified true ∧ (contract M.spec).Justified false))
    (c : (contract M.spec).Law) : R25_2 M c ↔ c ∈ (contract M.spec).Cascade I t := by
  have h : (contract M.spec).Cascade I t = {true} := by
    rcases hreg with h | ⟨h1, h2⟩
    · exact (Step1DefaultsB.R25_2_bar M I t).1 h
    · exact (Step1DefaultsB.R25_2_bar M I t).2 h1 h2
  exact picks_iff_cascade h c

def R25_5 (lR c : C.Law) : Prop := Picks lR c

theorem R25_5_iff {lS lR : C.Law} {p o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR p G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi)
    {c₀ e S D : ℝ} (hcert : ∀ s, ¬ C.bad s p → hon s ≤ PersonalRights.useGain c₀ e S D)
    (hpo : Contract.pBad C o ≤ Contract.pBad C p) (hA : 0 < A)
    (hreg : VeilRanked.Region (PersonalRights.useGain c₀ e S D) (Contract.pBad C o / Contract.mass C) A)
    (hm : C.feasible = {lR, lS}) (c : C.Law) : R25_5 lR c ↔ C.Justified c :=
  picks_iff_of_superior hm (VeilRanked.private_rescue_rejected hE hB hlh hcert hpo hA hreg).superior c

def R26_2 (d h μ : ℝ) : Prop := μ < d / (d + h)

theorem R26_2_iff {d h μ : ℝ} (hd : 0 < d) : R26_2 d h μ ↔ Defences.reasonableLiab d h μ = d := by
  unfold R26_2 Defences.reasonableLiab Defences.handBelief
  split_ifs with h1
  · exact ⟨fun _ => rfl, fun _ => h1⟩
  · exact ⟨fun h => absurd h h1, fun h => absurd h.symm hd.ne'⟩

def R26_4 (wP wI d : ℝ) : Prop := wI + d ≤ wP - d

theorem R26_4_iff {noClaim claim : C.Law} {payer innocent : W.Being} {s₀ : C.State} {d : ℝ}
    (hx : C.welfare claim s₀ payer = C.welfare noClaim s₀ payer - d)
    (hy : C.welfare claim s₀ innocent = C.welfare noClaim s₀ innocent + d) :
    R26_4 (C.welfare noClaim s₀ payer) (C.welfare noClaim s₀ innocent) d ↔
      C.welfare claim s₀ innocent ≤ C.welfare claim s₀ payer := by
  rw [hx, hy]; exact Iff.rfl

theorem R26_4_prefers {noClaim claim : C.Law} {payer innocent : W.Being} (hxy : payer ≠ innocent)
    (hch : C.chance payer = C.chance innocent) {s₀ : C.State} {d : ℝ} (hd : 0 ≤ d)
    (hno : R26_4 (C.welfare noClaim s₀ payer) (C.welfare noClaim s₀ innocent) d)
    (hx : C.welfare claim s₀ payer = C.welfare noClaim s₀ payer - d)
    (hy : C.welfare claim s₀ innocent = C.welfare noClaim s₀ innocent + d)
    (hrest : ∀ s b, (s ≠ s₀ ∨ (b ≠ payer ∧ b ≠ innocent)) → C.welfare claim s b = C.welfare noClaim s b) :
    C.Prefers claim noClaim :=
  Step1DefaultsB.R26_4_fund hxy hch hd hno hx hy hrest

open Suffering in

def R28_1 (M : KillingRegime.KR) (c : (contract M.spec).Law) : Prop := Picks (C := contract M.spec) false c

open Suffering in

theorem R28_1_iff (M : KillingRegime.KR) {Xv Xa : ℕ} (hX : M.X = Xv + Xa) (𝓛 : Set Unverifiable.Licence)
    (hS : Unverifiable.PremiseSEC 𝓛) (hL : Unverifiable.slLicence M Xv Xa ∈ 𝓛) (hd : 0 < M.d)
    (I : Institutions (contract M.spec)) (t : ℝ) (c : (contract M.spec).Law) :
    R28_1 M c ↔ c ∈ (contract M.spec).Cascade I t :=
  picks_iff_cascade (M.ban_region hd (Unverifiable.sl_ban_of_sec M hX 𝓛 hS hL hd) I t).2.1 c

def R28_3 (M : KillingRegime.KR) (c : (Suffering.contract M.spec).Law) : Prop := R28_1 M c

open Suffering in

theorem R28_3_iff (M : KillingRegime.KR) {Xv Xa : ℕ} (hX : M.X = Xv + Xa) (𝓛 : Set Unverifiable.Licence)
    (hS : Unverifiable.PremiseSEC 𝓛) (hL : Unverifiable.slLicence M Xv Xa ∈ 𝓛) (hd : 0 < M.d)
    (I : Institutions (contract M.spec)) (t : ℝ) (c : (contract M.spec).Law) :
    R28_3 M c ↔ c ∈ (contract M.spec).Cascade I t :=
  R28_1_iff M hX 𝓛 hS hL hd I t c

def R28_2 (T p Smax : ℝ) : Prop := p * Smax < T

theorem R28_2_iff {T p Smax : ℝ} (hp : 0 ≤ p) : R28_2 T p Smax ↔ ∀ S, S ≤ Smax → p * S < T :=
  ⟨fun h _ hS => Defences.duress_undeterrable hp hS h, fun h => h Smax le_rfl⟩

def R29_1 (lL : C.Law) : Prop := Kept lL

theorem R29_1_iff {lC lL : C.Law} (hm : C.feasible = {lL, lC}) : R29_1 lL ↔ ¬ C.Superior lC lL :=
  kept_iff_not_superior hm

theorem R29_1_holds {lC lL : C.Law} {b : W.Being} (D : PaternalismInfo.Delegation C lC lL b)
    (hm : C.feasible = {lL, lC}) (hg : D.Garbled) (ho : D.OwnOptimal id)
    (hs : Contract.expect C id lC b < Contract.expect C id lL b) : R29_1 lL :=
  (R29_1_iff hm).2 (D.curtailment_not_superior hg ho hs)

def R30_1 (lL : C.Law) : Prop := Kept lL

theorem R30_1_iff {lC lL : C.Law} (hm : C.feasible = {lL, lC}) : R30_1 lL ↔ ¬ C.Superior lC lL :=
  kept_iff_not_superior hm

theorem R30_1_holds {lC lL : C.Law} {b : W.Being} (D : PaternalismInfo.Delegation C lC lL b)
    (hm : C.feasible = {lL, lC}) (hg : D.Garbled) (ho : D.OwnOptimal id)
    (hs : Contract.expect C id lC b < Contract.expect C id lL b) : R30_1 lL :=
  (R30_1_iff hm).2 (D.curtailment_not_superior hg ho hs)

def R31_2 (d h μ : ℝ) : Prop := d / (d + h) ≤ μ

theorem R31_2_iff {d h μ : ℝ} (hd : 0 ≤ d) (hh : 0 < h) (hμ : 0 ≤ μ) :
    R31_2 d h μ ↔ Defences.Defends (Defences.reasonableLiab d h μ) μ h :=
  (Policing.official_reasonable_iff hd hh hμ).symm

def R32_3 (lGuard c : C.Law) : Prop := Picks lGuard c

theorem R32_3_iff (L : Contract.Ledger C) {lGuard lPunish : C.Law} (hm : C.feasible = {lGuard, lPunish})
    (hact : C.act lGuard = C.act lPunish) (hb : ∀ s b, L.burden lGuard s b ≤ L.burden lPunish s b)
    (hr : ∀ s b, L.receipt lPunish s b ≤ L.receipt lGuard s b)
    (hlt : ∃ s b, L.burden lGuard s b < L.burden lPunish s b) (c : C.Law) : R32_3 lGuard c ↔ C.Justified c :=
  picks_iff_of_not_justified hm
    (CriminalProcedure.punish_incapable_not_justified L (by rw [hm]; simp) hact hb hr hlt) c

def R32_4 (capacity c : C.Law) : Prop := Picks capacity c

theorem R32_4_iff {I : Institutions C} {t : ℝ} {capacity age : C.Law}
    (h3 : Contract.stepChecks C I {l | C.Justified l} = {capacity, age})
    (hE : Contract.EqualRightsAmong C (Contract.Alike C capacity) capacity)
    (hU : ¬ Contract.EqualRightsAmong C (Contract.Alike C age) age)
    (c : C.Law) : R32_4 capacity c ↔ c ∈ C.Cascade I t :=
  picks_iff_cascade (Step1DefaultsB.R32_4_capacity h3 hE hU) c

def R33_2 (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (x : W.Liberty) (c : C.Law) :
    Prop :=
  Picks (lift l b x) c

theorem R33_2_iff {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {b : W.Being} {x : W.Liberty}
    (hm : C.feasible = {lift l b x, l}) (hsov : ∀ s, C.welfare l s b ≤ C.welfare (lift l b x) s b)
    (hsr : Lex.Criminal.SelfRegarding C lift l b x) (hu : Lex.Criminal.OfUse C lift l b x) (c : C.Law) :
    R33_2 lift l b x c ↔ C.Justified c :=
  picks_iff_of_not_justified hm
    (Lex.Criminal.criminalizing_not_justified hsov (by rw [hm]; simp) hsr hu).2 c

def R34_3 (gu su p : ℝ) : Prop := gu ≤ p * su

theorem R34_3_iff {r : Prop} (hr : ¬ r) (gu su ga sa p : ℝ) :
    R34_3 gu su p ↔ ¬ CriminalGeneral.Committed r gu su ga sa p :=
  (CriminalGeneral.tool_user_principal hr gu su ga sa p).symm

def R35_1 (l c : C.Law) : Prop := Picks l c

theorem R35_1_iff (L : Contract.Ledger C) {l lX : C.Law} (hm : C.feasible = {l, lX}) (hact : C.act l = C.act lX)
    (hb : ∀ s b, L.burden l s b ≤ L.burden lX s b) (hr : ∀ s b, L.receipt lX s b ≤ L.receipt l s b)
    (hlt : ∃ s b, L.burden l s b < L.burden lX s b) (c : C.Law) : R35_1 l c ↔ C.Justified c :=
  picks_iff_of_not_justified hm (Defences.idle_burden_not_justified L (by rw [hm]; simp) hact hb hr hlt) c

def R35_2 (g u k p S : ℝ) (excused : Prop) : Prop := excused → ¬ (g - u * (p * S) < (1 - u) * g - k)

theorem R35_2_iff (g u k p S : ℝ) (excused : Prop) :
    R35_2 g u k p S excused ↔ (excused → ¬ k < u * (p * S - g)) := by
  unfold R35_2; rw [Defences.learns_iff]

def R36_2 (lO c : C.Law) : Prop := Picks lO c

theorem R36_2_iff {lN lO : C.Law} {off vic : C.State → W.Being} (h : Contract.PairShift C lN lO off vic)
    (hm : C.feasible = {lO, lN}) (c : C.Law) : R36_2 lO c ↔ C.Justified c :=
  picks_iff_of_superior hm (Policing.sting_superior h (by rw [hm]; simp)).1 c

end PartIII

end Criminal
end Qual
end Clauses
end Lex
