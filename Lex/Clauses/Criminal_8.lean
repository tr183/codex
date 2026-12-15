import Lex.Clauses.Criminal_7
import Lex.DerivedRMXI
import Lex.HumaneLots
import Lex.Step1DefaultsB
import Lex.VeilAnimals
import Lex.TaxAdmin
import Lex.Immigration

open Finset Filter

namespace Lex
namespace Clauses
namespace Criminal

section R10_13b

open CriminalGeneral

def R10_2 (π ph Ah pa Aa : ℝ) : Prop := π * ph * Ah < pa * Aa

theorem R10_2_iff {π ph Ah pa Aa : ℝ} (hn : 0 ≤ π * ph) :
    R10_2 π ph Ah pa Aa ↔ ∃ g, g ≤ pa * Aa ∧ ∀ x, x ≤ Ah → π * ph * x < g := by
  constructor
  · exact act_based_reaches hn
  · rintro ⟨g, hg, hx⟩
    exact lt_of_lt_of_le (hx Ah le_rfl) hg

def R13_4 (ga sa p : ℝ) : Prop := ga ≤ p * sa

theorem R13_4_iff {r : Prop} (hr : r) {gu su p : ℝ} (hu : p * su < gu) (ga sa : ℝ) :
    R13_4 ga sa p ↔ ¬ Committed r gu su ga sa p :=
  (agent_answers hr hu ga sa).symm

end R10_13b

section Terms

variable {W : World} {C : Contract W}

def R4_4 (lS c : C.Law) : Prop := c = lS

def DetersSameMembers {ι : Type*} (cls : Finset ι) (g : ι → ℝ) (p v t t' : ℝ) : Prop :=
  ∀ i ∈ cls, (g i ≤ p * (v * t) ↔ g i ≤ p * (v * t'))

theorem R4_4_iff {ι : Type*} (L : Contract.Ledger C) {lS lL : C.Law} (hm : C.feasible = {lS, lL})
    (cls : Finset ι) (g : ι → ℝ) {gmax p v t t' : ℝ} (hpv : 0 < p * v) (hv : 0 < v)
    (hmax : ∀ i ∈ cls, g i ≤ gmax) (ht : gmax / (p * v) ≤ t) (htt : t < t')
    (hconduct : DetersSameMembers cls g p v t t' → C.act lS = C.act lL)
    (hr : ∀ s b, L.receipt lS s b = L.receipt lL s b) {conv : C.State → W.Being → Prop}
    (hS : ∀ s b, conv s b → L.burden lS s b = v * t) (hL : ∀ s b, conv s b → L.burden lL s b = v * t')
    (hN : ∀ s b, ¬ conv s b → L.burden lL s b = L.burden lS s b) (hex : ∃ s b, conv s b) (c : C.Law) :
    R4_4 lS c ↔ C.Justified c :=
  (pick2 hm (DerivedRMXI.term_above_class_max_not_justified L (by rw [hm]; simp) cls g hpv hv hmax ht htt hconduct
    hr hS hL hN hex) c).symm

def R17_1 (lS c : C.Law) : Prop := c = lS

theorem R17_1_iff (L : Contract.Ledger C) {lS lL : C.Law} (hm : C.feasible = {lS, lL})
    (hact : C.act lS = C.act lL) (hr : ∀ s b, L.receipt lS s b = L.receipt lL s b)
    {conv : C.State → W.Being → Prop} {v t t' : ℝ} (hv : 0 < v) (htt : t < t')
    (hS : ∀ s b, conv s b → L.burden lS s b = v * t) (hL : ∀ s b, conv s b → L.burden lL s b = v * t')
    (hN : ∀ s b, ¬ conv s b → L.burden lL s b = L.burden lS s b) (hex : ∃ s b, conv s b) (c : C.Law) :
    R17_1 lS c ↔ C.Justified c :=
  (pick2 hm (Sanctions.longer_term_not_justified L (by rw [hm]; simp) hact hr hv htt hS hL hN hex) c).symm

def R17_2 (lM c : C.Law) : Prop := c = lM

theorem R17_2_iff (L : Contract.Ledger C) {lM lH : C.Law} (hm : C.feasible = {lM, lH}) (hact : C.act lM = C.act lH)
    (hr : ∀ s b, L.receipt lM s b = L.receipt lH s b) {h v : ℝ} (hv : 0 < v) (hvh : v < h)
    {tH tM : W.Being → ℝ} (heq : ∀ b, v * tM b = h * tH b) {rel : C.State → W.Being → ℝ}
    (hrel : ∀ s b, 0 ≤ rel s b)
    (bM : ∀ s b, L.burden lM s b = v * min (rel s b) (tM b))
    (bH : ∀ s b, L.burden lH s b = h * min (rel s b) (tH b))
    (hearly : ∃ s b, 0 < rel s b ∧ rel s b < tM b) (c : C.Law) :
    R17_2 lM c ↔ C.Justified c :=
  (pick2_sup hm (Sanctions.humane_superior L hact hr hv hvh heq hrel bM bH hearly) c).symm

def R17_3 (lM c : C.Law) : Prop := c = lM

theorem R17_3_iff {lM lH : C.Law} (huniv : ∀ k, k = lM ∨ k = lH) (hM : lM ∈ C.feasible) (hJM : C.Justified lM)
    {A : Finset W.Being} (hA : ∀ s b, b ∉ A → C.suffering lH s b = C.suffering lM s b)
    (hle : ∀ s b, C.suffering lM s b ≤ C.suffering lH s b) {s₀ : C.State} {x : W.Being}
    (hx : C.suffering lM s₀ x < C.suffering lH s₀ x) (I : Institutions C) (t : ℝ) (c : C.Law) :
    R17_3 lM c ↔ c ∈ Step1Veiled.CascadeV C I t := by
  rw [(HumaneLots.humane_kept huniv hM hJM hA hle hx I t).2.2, Set.mem_singleton_iff, R17_3]

end Terms

section R15

open Sanctions

theorem dayFine_set {p g w : ℝ} (hp : 0 < p) (hw : 0 < w) :
    {F | F < w ∧ DetersAt Real.log p g w F} = Set.Ico ((1 - Real.exp (-(g / p))) * w) w := by
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_Ico, DetersAt, fineLoss]
  constructor
  · rintro ⟨hFw, hd⟩
    refine ⟨?_, hFw⟩
    have hpos : 0 < w - F := by linarith
    have h1 : g / p ≤ Real.log w - Real.log (w - F) := by
      rw [div_le_iff₀ hp]; linarith
    have h2 : Real.log (w - F) ≤ Real.log w - g / p := by linarith
    have h3 : w - F ≤ Real.exp (Real.log w - g / p) := (Real.log_le_iff_le_exp hpos).1 h2
    rw [Real.exp_sub, Real.exp_log hw] at h3
    have h4 : w / Real.exp (g / p) = w * Real.exp (-(g / p)) := by
      rw [Real.exp_neg, div_eq_mul_inv]
    rw [h4] at h3
    nlinarith
  · rintro ⟨hlo, hFw⟩
    refine ⟨hFw, ?_⟩
    have hpos : 0 < w - F := by linarith
    have h3 : w - F ≤ Real.exp (Real.log w - g / p) := by
      rw [Real.exp_sub, Real.exp_log hw, div_eq_mul_inv, ← Real.exp_neg]
      nlinarith
    have h2 : Real.log (w - F) ≤ Real.log w - g / p := (Real.log_le_iff_le_exp hpos).2 h3
    have h1 : g / p ≤ Real.log w - Real.log (w - F) := by linarith
    rw [div_le_iff₀ hp] at h1
    linarith

def R15_2 (p g θ : ℝ) : Prop :=
  ∀ w, 0 < w → IsLeast {F | F < w ∧ DetersAt Real.log p g w F} (θ * w)

theorem R15_2_iff {p g : ℝ} (hp : 0 < p) (θ : ℝ) : R15_2 p g θ ↔ θ = 1 - Real.exp (-(g / p)) := by
  have hlt : ∀ w, 0 < w → (1 - Real.exp (-(g / p))) * w < w := fun w hw => by
    nlinarith [Real.exp_pos (-(g / p))]
  have hl : ∀ w, 0 < w → IsLeast {F | F < w ∧ DetersAt Real.log p g w F} ((1 - Real.exp (-(g / p))) * w) :=
    fun w hw => by
      rw [dayFine_set hp hw]
      exact ⟨⟨le_rfl, hlt w hw⟩, fun F hF => hF.1⟩
  constructor
  · intro h
    have e := (h 1 one_pos).unique (hl 1 one_pos)
    simpa using e
  · rintro rfl w hw
    exact hl w hw

end R15

section R16

variable {W : World} {C : Contract W}

def R16_1 (lK c : C.Law) : Prop := c = lK

theorem R16_1_iff (F : Windfalls C) {lN lK : C.Law} (hm : C.feasible = {lK, lN}) {o v : W.Being}
    {G : C.State → ℝ} (hG : ∀ s, 0 ≤ G s) (hpos : ∃ s, 0 < G s)
    (hgo : ∀ s, F.gets lK s o = F.gets lN s o - G s) (hwo : ∀ s, F.windfall lK s o = F.windfall lN s o - G s)
    (hv : ∀ s, C.welfare lK s v = C.welfare lN s v + G s)
    (hrest : ∀ s b, b ≠ o → b ≠ v → C.welfare lK s b = C.welfare lN s b) (c : C.Law) :
    R16_1 lK c ↔ C.Justified c :=
  (pick2_sup hm (Sanctions.confiscation_superior F hG hpos hgo hwo hv hrest) c).symm

def R16_2a (v u : ℝ) : Prop := u < v

theorem R16_2a_iff (v u x : ℝ) (hx : 0 < x) :
    R16_2a v u ↔
      (∀ φ : ℝ → ℝ, Chooser φ → φ (VeilAnimals.whole v u x 0) + φ (VeilAnimals.whole v u x 1) ≤
          φ (VeilAnimals.capped v u x 0) + φ (VeilAnimals.capped v u x 1)) ∧
        ¬ ∀ φ : ℝ → ℝ, Chooser φ → φ (VeilAnimals.capped v u x 0) + φ (VeilAnimals.capped v u x 1) ≤
          φ (VeilAnimals.whole v u x 0) + φ (VeilAnimals.whole v u x 1) := by
  rw [(VeilAnimals.proceeds_pigou_dalton v u x hx).1, (VeilAnimals.proceeds_pigou_dalton v u x hx).2, R16_2a]
  exact ⟨fun h => ⟨h.le, not_le.2 h⟩, fun ⟨_, h⟩ => not_le.1 h⟩

def R16_3 (lC c : C.Law) : Prop := c = lC

theorem R16_3_iff (F : Windfalls C) {lP lC : C.Law} (hm : C.feasible = {lC, lP}) {o v : W.Being}
    {x : C.State → ℝ} (hx : ∀ s, 0 ≤ x s) (hpos : ∃ s, 0 < x s)
    (hgo : ∀ s, F.gets lC s o = F.gets lP s o) (hwo : ∀ s, F.windfall lC s o = F.windfall lP s o - x s)
    (hv : ∀ s, C.welfare lC s v = C.welfare lP s v + x s)
    (hrest : ∀ s b, b ≠ o → b ≠ v → C.welfare lC s b = C.welfare lP s b) (c : C.Law) :
    R16_3 lC c ↔ C.Justified c :=
  (pick2_sup hm (Sanctions.confiscation_before_prison F hx hpos hgo hwo hv hrest) c).symm

end R16

section R18

variable {W : World} {C : Contract W}

def R18_1 (lS c : C.Law) : Prop := c = lS

theorem R18_1_iff (L : Contract.Ledger C) {lS lI : C.Law} (hm : C.feasible = {lS, lI})
    {e : C.State → W.Being → ℝ} (h : Contract.Excess L lS lI e) (hpos : ∃ s b, 0 < e s b) (c : C.Law) :
    R18_1 lS c ↔ C.Justified c :=
  (pick2_sup hm (h.superior hpos) c).symm

def R18_2 (r : ℕ → ℝ) (d : ℝ) (n : ℕ) : Prop := r n < d

theorem R18_2_iff {r : ℕ → ℝ} (hr : Antitone r) (d : ℝ) (n : ℕ) : R18_2 r d n ↔ ∀ m, n ≤ m → r m < d :=
  ⟨fun h _ hm => Sanctions.parole_due hr hm h, fun h => h n le_rfl⟩

open Step1DefaultsB Suffering in

def R18_3 (c : Bool) : Prop := c = true

open Step1DefaultsB Suffering in

theorem R18_3_iff (M : SMData) (I : Institutions (contract M.spec)) (t : ℝ) (h : M.c < M.d) (c : Bool) :
    R18_3 c ↔ c ∈ (contract M.spec).Cascade I t := by
  rw [(R18_3_review M I t).1 h, Set.mem_singleton_iff, R18_3]

end R18

section R19b

variable {W : World} {C : Contract W}

def R19_1 (ρ H d : ℝ) : Prop := d < ρ * H

theorem R19_1_iff (ρ H d : ℝ) : R19_1 ρ H d ↔ 0 < ρ * H - d :=
  (Sanctions.incapacitation_pays_iff ρ H d).symm

theorem R19_1_posterior {π a c H d : ℝ} (hden : 0 < π * a + (1 - π) * c) :
    R19_1 (π * a / (π * a + (1 - π) * c)) H d ↔ d * (π * a + (1 - π) * c) < π * a * H :=
  Sanctions.detain_iff_posterior hden

def R19_3 (lD c : C.Law) : Prop := c = lD

theorem R19_3_iff (L : Contract.Ledger C) {lD lP : C.Law} (hm : C.feasible = {lD, lP}) {e : C.State → W.Being → ℝ}
    (h : Contract.Excess L lD lP e) (hpos : ∃ s b, 0 < e s b) (c : C.Law) : R19_3 lD c ↔ C.Justified c :=
  (pick2 hm (Sanctions.distance_requirement L (by rw [hm]; simp) h hpos) c).symm

def R19_5 (lR c : C.Law) : Prop := c = lR

theorem R19_5_iff (L : Contract.Ledger C) {lR lS : C.Law} (hm : C.feasible = {lR, lS}) {e : C.State → W.Being → ℝ}
    (h : Contract.Excess L lR lS e) (hpos : ∃ s b, 0 < e s b) (c : C.Law) : R19_5 lR c ↔ C.Justified c :=
  (pick2_sup hm (Sanctions.restriction_superior L h hpos) c).symm

end R19b

section R20

variable {W : World} {C : Contract W}

def R20_1 (lR c : C.Law) : Prop := c = lR

theorem R20_1_iff {L : Contract.Ledger C} {lR lI : C.Law} (E : Sanctions.ErrorSanction L lR lI)
    (hm : C.feasible = {lR, lI})
    (herr : ∃ s b, E.wrong s b ∧ ((0 < E.κ ∧ 0 < E.served s b) ∨ E.served s b < E.D b)) (c : C.Law) :
    R20_1 lR c ↔ C.Justified c :=
  (pick2 hm (E.irreversible_not_justified (by rw [hm]; simp) herr) c).symm

def R20_2 (lF c : C.Law) : Prop := c = lF

theorem R20_2_iff {lF lT : C.Law} (hm : C.feasible = {lF, lT}) (h : C.ParetoBetter lF lT) (c : C.Law) :
    R20_2 lF c ↔ C.Justified c :=
  (pick2 hm (PersonalRights.torture_punishment_rejected (by rw [hm]; simp) h) c).symm

def R20_4 (lS c : C.Law) : Prop := c = lS

theorem R20_4_iff (L : Contract.Ledger C) {lS lR : C.Law} (hm : C.feasible = {lS, lR}) (hact : C.act lS = C.act lR)
    (hb : ∀ s b, L.burden lS s b ≤ L.burden lR s b) (hr : ∀ s b, L.receipt lR s b ≤ L.receipt lS s b)
    (hlt : ∃ s b, L.burden lS s b < L.burden lR s b) (c : C.Law) : R20_4 lS c ↔ C.Justified c :=
  (pick2 hm (Immigration.crimmigration_not_justified L (by rw [hm]; simp) hact hb hr hlt) c).symm

end R20

section R23

def R23_4 (R e q P : ℝ) : Prop := R ≤ q * P / e

theorem R23_4_iff {R e q P : ℝ} (he : 0 < e) : R23_4 R e q P ↔ R * e - q * P ≤ 0 := by
  rw [TaxAdmin.false_report_unprofitable_iff, R23_4, le_div_iff₀ he]

end R23

end Criminal
end Clauses
end Lex
