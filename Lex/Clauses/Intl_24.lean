import Lex.ConflictOfLaws
import Lex.Jurisdiction
import Lex.ChoicesSettled

open Finset Filter

namespace Lex
namespace Clauses
namespace Intl

variable {W : World}

def I73_1 (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (g h : ℝ) (lA lT : C.Law), ConflictOfLaws.LossyShift C x y g h lA lT → x ≠ y →
    C.chance x = C.chance y → 0 ≤ g → g < h → W.actor x → lT ∈ C.feasible → ¬ C.Justified lA

theorem I73_1_iff (C : Contract W) : I73_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hS hxy hch hg hgh hx hf =>
    ConflictOfLaws.unread_choice_not_justified hS hxy hch hg hgh hx hf

def I73_1a (g h : ℝ) : Prop := ∃ ρ, h ≤ ρ ∧ ρ ≤ g

theorem I73_1a_iff (g h : ℝ) : I73_1a g h ↔ h ≤ g := ConflictOfLaws.autonomy_agreed_iff g h

def I73_2 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lF lM : C.Law), Contract.Harms C k t lF lM → W.actor k → lM ∈ C.feasible → ¬ C.Justified lF

theorem I73_2_iff (C : Contract W) : I73_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hk hf => ConflictOfLaws.third_party_choice_rejected h hk hf

def I74_1 (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (g h : ℝ) (lA lT : C.Law), ConflictOfLaws.LossyShift C x y g h lA lT → x ≠ y →
    C.chance x = C.chance y → 0 ≤ g → g < h → W.actor x → lT ∈ C.feasible → ¬ C.Justified lA

theorem I74_1_iff (C : Contract W) : I74_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hS hxy hch hg hgh hx hf =>
    ConflictOfLaws.loci_actus_rejected hS hxy hch hg hgh hx hf

def I75_1 (C : Contract W) : Prop :=
  ∀ (G : Cyberspace.Geography W) (pol : G.Site → G.Polity), G.Partition pol →
    ∀ (k t : W.Being) (lU lH : C.Law) (jU : G.Polity), (∀ y ∈ G.hw k, pol y ≠ jU) → (∃ x, x ∈ G.hw k) →
      Contract.HarmInBadHands C lU lH k t → lH ∈ C.feasible → ¬ C.Justified lU

theorem I75_1_iff (C : Contract W) : I75_1 C ↔ True :=
  iff_true_intro fun _ _ hP _ _ _ _ _ hjU ⟨_, hx⟩ harm hf => ConflictOfLaws.unreached_forum_rejected hP hjU hx harm hf

def I75_2 : Prop :=
  ∀ (ι : Type) (D : Set ι) (f : ι → ℝ) (d d₀ : ι), (∀ j ∈ D, f d ≤ f j) → ∀ j ∈ D, f j < f d₀ → f d < f d₀

theorem I75_2_iff : I75_2 ↔ True :=
  iff_true_intro fun _ _ _ _ _ hmin _ hj hlax => ConflictOfLaws.registry_fixes_forum hmin hj hlax

def I76_1 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lU lC : C.Law), Contract.Harms C k t lU lC → W.actor k → lC ∈ C.feasible → ¬ C.Justified lU

theorem I76_1_iff (C : Contract W) : I76_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hk hf => ConflictOfLaws.unconditional_recognition_rejected h hk hf

def I76_2 : Prop := ∀ eF eD L k : ℝ, 0 < k → eF ≤ eD → 0 ≤ L → eF * L < eD * L + k

theorem I76_2_iff : I76_2 ↔ True := iff_true_intro fun _ _ _ _ hk he hL => ConflictOfLaws.merits_review_waste hk he hL

def I76_3 (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (g h : ℝ) (lA lT : C.Law), ConflictOfLaws.LossyShift C x y g h lA lT → x ≠ y →
    C.chance x = C.chance y → 0 ≤ g → g < h → W.actor x → lT ∈ C.feasible → ¬ C.Justified lA

theorem I76_3_iff (C : Contract W) : I76_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hS hxy hch hg hgh hx hf => ConflictOfLaws.refusal_rejected hS hxy hch hg hgh hx hf

def I76_4 (C : Contract W) : Prop :=
  ∀ lR lD lB : C.Law, lB ∈ C.feasible → C.Superior lB lD → (∀ s b, C.welfare lR s b ≤ C.welfare lD s b) →
    ¬ C.Justified lR

theorem I76_4_iff (C : Contract W) : I76_4 C ↔ True :=
  iff_true_intro fun _ _ _ hB hsup hle => ConflictOfLaws.no_recognition_through_another hB hsup hle

def I77_1 : Prop := ∀ g e : ℝ, 0 < e → ConflictOfLaws.abductPay true g e < 0

theorem I77_1_iff : I77_1 ↔ True := iff_true_intro fun _ _ he => ConflictOfLaws.return_deters he

def I77_1k (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lK lR : C.Law), Contract.Harms C k t lK lR → W.actor k → lR ∈ C.feasible → ¬ C.Justified lK

theorem I77_1k_iff (C : Contract W) : I77_1k C ↔ True :=
  iff_true_intro fun _ _ _ _ h hk hf => ConflictOfLaws.keep_rule_rejected h hk hf

def I77_2 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law), l' ∈ C.feasible → ∀ (s : C.State) (b : W.Being), C.suffering l' s b < C.suffering l s b →
    ¬ C.consents l s b → C.expWelfare l b < C.expWelfare l' b →
    (∀ b', Contract.expSuffering C l' b' < Contract.expSuffering C l b) → ¬ C.ProtectsExAnte l

theorem I77_2_iff (C : Contract W) : I77_2 C ↔ True :=
  iff_true_intro fun _ _ hl' _ _ hless hnc hexp hno => ConflictOfLaws.grave_risk_exception hl' hless hnc hexp hno

def I77_3 : Prop := ∀ (d : ℝ → ℝ), Monotone d → ∀ B τ₁ τ : ℝ, B < d τ₁ → τ₁ ≤ τ → B < d τ

theorem I77_3_iff : I77_3 ↔ True := iff_true_intro fun _ hd _ _ _ h1 hτ => ConflictOfLaws.return_window hd h1 hτ

def I81_2 : Prop :=
  ∀ p q g k : ℝ, p ≤ 1 → 0 ≤ q → 0 ≤ g + k → International.attackGain p g k ≤ 0 →
    International.attackGain (p + (1 - p) * q) g k ≤ 0

theorem I81_2_iff : I81_2 ↔ True :=
  iff_true_intro fun _ _ _ _ hp hq hgk hd => ConflictOfLaws.membership_deters hp hq hgk hd

def I81_3 (p q v c : ℝ) : Prop := c / (q * v) ≤ 1 - p

theorem I81_3_iff {p q v c w : ℝ} (hq : 0 < q) (hv : 0 < v) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq1 : q ≤ 1) :
    I81_3 p q v c ↔
      ∀ φ : ℝ → ℝ, Chooser φ → VeilRanked.valFines φ w ((1 - p) * q) v ≤ VeilRanked.valConf φ w c := by
  have h0 : 0 ≤ (1 - p) * q := mul_nonneg (by linarith) hq.le
  have h1 : (1 - p) * q ≤ 1 := by
    calc (1 - p) * q ≤ 1 * 1 := mul_le_mul (by linarith) hq1 hq.le zero_le_one
      _ = 1 := one_mul 1
  rw [ChoicesSettled.threshold_iff h0 h1 hv, I81_3, ← Jurisdiction.impunity_breakpoint (mul_pos hq hv),
    div_le_iff₀ hv]

def I81_4 : Prop := ∀ f₁ f₂ : ℝ, f₁ + max (f₂ - f₁) 0 = max f₁ f₂

theorem I81_4_iff : I81_4 ↔ True := iff_true_intro ConflictOfLaws.credit_restores

def I81_5 (C : Contract W) : Prop :=
  ∀ (G : Cyberspace.Geography W) (pol : G.Site → G.Polity), G.Partition pol →
    ∀ (k t : W.Being) (x : G.Site), G.hw k = {x} → ∀ (lU lH : C.Law) (jU : G.Polity), jU ≠ pol x →
      Contract.HarmInBadHands C lU lH k t → lH ∈ C.feasible → ¬ C.Justified lU

theorem I81_5_iff (C : Contract W) : I81_5 C ↔ True :=
  iff_true_intro fun _ _ hP _ _ _ hk _ _ _ hj harm hf => ConflictOfLaws.cyber_offender_forum hP hk hj harm hf

def I78_1 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lU lC : C.Law), Contract.Harms C k t lU lC → W.actor k → lC ∈ C.feasible → ¬ C.Justified lU

theorem I78_1_iff (C : Contract W) : I78_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hk hf => ConflictOfLaws.extradition_to_captured_rejected h hk hf

def I78_3 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law), l' ∈ C.feasible → ∀ (s : C.State) (b : W.Being), C.suffering l' s b < C.suffering l s b →
    ¬ C.consents l s b → C.expWelfare l b < C.expWelfare l' b →
    (∀ b', Contract.expSuffering C l' b' < Contract.expSuffering C l b) → ¬ C.ProtectsExAnte l

theorem I78_3_iff (C : Contract W) : I78_3 C ↔ True :=
  iff_true_intro fun _ _ hl' _ _ hless hnc hexp hno => ConflictOfLaws.extradition_fails_step0 hl' hless hnc hexp hno

def I78_4 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l'), R.Progressive → R.Worth →
    C.Superior l' l

theorem I78_4_iff (C : Contract W) : I78_4 C ↔ True :=
  iff_true_intro fun _ _ _ R hp hw => ConflictOfLaws.extradition_review_superior R hp hw

def I78_5 : Prop := ∀ g f r : ℝ, 0 < g → 0 < r → 0 * f < g ∧ (g ≤ r * f ↔ g / r ≤ f)

theorem I78_5_iff : I78_5 ↔ True := iff_true_intro fun _ _ _ hg hr => ConflictOfLaws.aut_dedere_aut_judicare hg hr

def I78_6 (C : Contract W) : Prop :=
  ∀ lM lD lB : C.Law, lB ∈ C.feasible → C.Superior lB lD → (∀ s b, C.welfare lM s b ≤ C.welfare lD s b) →
    ¬ C.Justified lM

theorem I78_6_iff (C : Contract W) : I78_6 C ↔ True :=
  iff_true_intro fun _ _ _ hB hsup hle => ConflictOfLaws.evidence_through_another hB hsup hle

end Intl
end Clauses
end Lex
