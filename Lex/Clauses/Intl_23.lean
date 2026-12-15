import Lex.WarLaw
import Lex.IntlGaps2
import Lex.Rectification

open Finset Filter

namespace Lex
namespace Clauses
namespace Intl

variable {W : World}

def I50_1 (C : Contract W) : Prop :=
  ∀ (lU lR : C.Law) (d : C.State → W.Being → ℝ), Contract.Spares C lU lR d → lR ∈ C.feasible →
    C.Superior lR lU ∧ ¬ C.Justified lU

theorem I50_1_iff (C : Contract W) : I50_1 C ↔ True :=
  iff_true_intro fun _ _ _ h hR => WarLaw.restraint_superior h hR

def I50_2 : Prop :=
  ∀ δ g R P : ℝ, 0 ≤ δ → δ < 1 → R - P ≤ 0 → 0 < g → ¬ WarLaw.Complies δ g R P 0

theorem I50_2_iff : I50_2 ↔ True :=
  iff_true_intro fun _ _ _ _ h0 h1 hRP hg => WarLaw.reciprocity_fails_bad h0 h1 hRP hg

def I51_2 (C : Contract W) : Prop :=
  ∀ (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ),
    Contract.Exception C lS lR o G A hon → ∀ lo hi : ℝ, Contract.Banded C lS lR lo hi → lo < hi →
    ∀ q e k S D : ℝ,
      Contract.honestTotal C o hon ≤ (Contract.mass C - Contract.pBad C o) * PersonalRights.useGain q e (k * S) D →
      0 ≤ PersonalRights.useGain q e (k * S) D → 0 < A →
      PersonalRights.tortureBound q e (k * S) D A < Contract.pBad C o / Contract.mass C → C.Superior lR lS

theorem I51_2_iff (C : Contract W) : I51_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hE _ _ hB hlh _ _ _ _ _ hrel hu hA hp =>
    WarLaw.means_rule_superior hE hB hlh hrel hu hA hp

def I51_3 (d a : ℝ) : Prop := a ≤ d

theorem I51_3_iff {d a : ℝ} (hd : 0 ≤ d) (ha : 0 < a) :
    I51_3 d a ↔ ∀ μ : ℝ, μ < 1 / 2 → ¬ ((1 - μ) * d ≤ μ * a) := by
  constructor
  · intro h μ hμ
    exact WarLaw.doubt_civilian hd ha h hμ
  · intro h
    by_contra hc
    rw [I51_3, not_le] at hc
    have had : 0 < a + d := by linarith
    have hμ : d / (a + d) < 1 / 2 := by
      rw [div_lt_iff₀ had]; linarith
    apply h _ hμ
    rw [show (1 - d / (a + d)) = a / (a + d) by field_simp; ring]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]

def I52_1 (aObj _aMeans c : ℝ) : Prop := c ≤ aObj

theorem I52_1_iff (aObj aMeans c : ℝ) : I52_1 aObj aMeans c ↔ WarLaw.B41Proportionate aObj aMeans c := Iff.rfl

def I52_5 : Prop := ∀ g k : ℝ, 0 < g → 0 < International.attackGain 0 g k

theorem I52_5_iff : I52_5 ↔ True := iff_true_intro fun _ _ hg => WarLaw.shielding_defeats_ban hg

def I53_1 : Prop := ∀ p S1 g : ℝ, g ≤ p * S1 → ¬ p * (S1 - 0) < g

theorem I53_1_iff : I53_1 ↔ True := iff_true_intro fun _ _ _ h => WarLaw.privilege_deters h

def I53_2 (C : Contract W) : Prop :=
  ∀ (lK lC : C.Law) (d : C.State → W.Being → ℝ), Contract.Spares C lK lC d → lC ∈ C.feasible →
    C.Superior lC lK ∧ ¬ C.Justified lK

theorem I53_2_iff (C : Contract W) : I53_2 C ↔ True :=
  iff_true_intro fun _ _ _ h hC => WarLaw.capture_superior h hC

def I53_3 : Prop := ∀ g S : ℝ, 0 < g → (0 : ℝ) * S < g

theorem I53_3_iff : I53_3 ↔ True := iff_true_intro fun _ _ hg => WarLaw.delegation_undeters hg

def I54_1 (C : Contract W) : Prop :=
  ∀ (lK lQ : C.Law) (pay pr : C.State → W.Being), Contract.PairShift C lK lQ pay pr → lQ ∈ C.feasible →
    C.Superior lQ lK ∧ ¬ C.Justified lK

theorem I54_1_iff (C : Contract W) : I54_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hQ => WarLaw.quarter_superior h hQ

def I54_5 (C : Contract W) : Prop :=
  ∀ (lA lB : C.Law) (b : W.Being), lB ∈ C.feasible → (∀ s c, c ≠ b → C.welfare lA s c ≤ C.welfare lB s c) →
    (∀ s, C.welfare lA s b ≤ C.welfare lB s b) → (∃ s, C.welfare lA s b < C.welfare lB s b) → ¬ C.Justified lA

theorem I54_5_iff (C : Contract W) : I54_5 C ↔ True :=
  iff_true_intro fun _ _ _ hf ho hb hlt => IntlGaps2.detention_least_restrictive hf ho hb hlt

def I54_5m (C : Contract W) : Prop :=
  ∀ (lR lN : C.Law) (a d : W.Being), lN ∈ C.feasible → Speech.Exposure C lR lN a d →
    Speech.DirectHarmOnly C lR lN d ∅ → ¬ C.Justified lR

theorem I54_5m_iff (C : Contract W) : I54_5m C ↔ True :=
  iff_true_intro fun _ _ _ _ hf he hD => IntlGaps2.memory_reading_not_justified hf he hD

def I55_1 (C : Contract W) : Prop :=
  ∀ (lW lB : C.Law) (d : C.State → W.Being → ℝ), Contract.Spares C lW lB d → lB ∈ C.feasible →
    C.Superior lB lW ∧ ¬ C.Justified lW

theorem I55_1_iff (C : Contract W) : I55_1 C ↔ True :=
  iff_true_intro fun _ _ _ h hB => WarLaw.superfluous_rejected h hB

def I55_1c : Prop :=
  ∀ (ι : Type) (U : Finset ι) (a c : ι → ℝ), (∀ i ∈ U, a i < c i) →
    U.filter (fun i => WarLaw.Proportionate (a i) (c i)) = ∅

theorem I55_1c_iff : I55_1c ↔ True := iff_true_intro fun _ U a c h => WarLaw.class_has_no_lawful_use U a c h

def I55_2 (C : Contract W) : Prop :=
  ∀ (lRep lInd : C.Law) (d : C.State → W.Being → ℝ), Contract.Spares C lRep lInd d → lInd ∈ C.feasible →
    C.Superior lInd lRep ∧ ¬ C.Justified lRep

theorem I55_2_iff (C : Contract W) : I55_2 C ↔ True :=
  iff_true_intro fun _ _ _ h hI => WarLaw.reprisals_rejected h hI

def I56_1 (eA eH : ℝ) : Prop := eA ≤ eH

theorem I56_1_iff {eA eH n h : ℝ} (hnh : 0 < n * h) : I56_1 eA eH ↔ eA * (n * h) ≤ eH * (n * h) :=
  (WarLaw.misid_le_iff hnh).symm

def I56_2 : Prop := ∀ g S : ℝ, 0 < g → (0 : ℝ) * S < g

theorem I56_2_iff : I56_2 ↔ True := iff_true_intro fun _ _ hg => WarLaw.delegation_undeters hg

def I57_1 (C : Contract W) : Prop :=
  ∀ l l' : C.Law, C.Justified l → l' ∈ C.feasible → (∀ s b, C.welfare l' s b = C.welfare l s b) → C.Justified l'

theorem I57_1_iff (C : Contract W) : I57_1 C ↔ True :=
  iff_true_intro fun _ _ hl hf h => WarLaw.same_effects_same_verdict hl hf h

def I59_1 : Prop := ∀ g k : ℝ, 0 < g → 0 < International.attackGain 0 g k

theorem I59_1_iff : I59_1 ↔ True := iff_true_intro fun _ _ hg => WarLaw.captured_court_undeters hg

def I60_1 (C : Contract W) : Prop :=
  ∀ (lI lN : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ),
    Contract.Exception C lI lN o G A hon → ∀ lo hi : ℝ, Contract.Banded C lI lN lo hi → lo < hi →
    ∀ h : ℝ, (∀ s, ¬ C.bad s o → hon s ≤ h) → 0 ≤ h → 0 < A →
      h / (h + A) < Contract.pBad C o / Contract.mass C → C.Superior lN lI

theorem I60_1_iff (C : Contract W) : I60_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hE _ _ hB hlh _ hh h0 hA hp => WarLaw.no_immunity_superior hE hB hlh hh h0 hA hp

def I60_2 (C : Contract W) : Prop :=
  ∀ (lI lN : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ),
    Contract.Exception C lI lN o G A hon → ∀ lo hi : ℝ, Contract.Banded C lI lN lo hi → lo < hi →
    (∀ s, ¬ C.bad s o → hon s ≤ 0) → 0 < A → C.Superior lN lI

theorem I60_2_iff (C : Contract W) : I60_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hE _ _ hB hlh hh hA => WarLaw.no_immunity_superior_of_warrant hE hB hlh hh hA

def I61_1 : Prop :=
  (∀ (Lim δ : ℕ) (S g : ℝ), Lim < δ → 0 < g → CriminalProcedure.sanctionAt Lim δ S < g) ∧
    ∀ (Lim δ : ℕ) (S : ℝ), CriminalProcedure.sanctionAt (δ + Lim) δ S = S

theorem I61_1_iff : I61_1 ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ h hg => WarLaw.tenure_defeats_act_clock h hg,
    fun Lim δ S => WarLaw.reach_clock_keeps_sanction Lim δ S⟩

def I61_2 : Prop :=
  ∀ (Er D H β Pr : ℝ) (err : ℕ → ℝ), (∀ τ, Er * err τ < Pr) → 0 ≤ D * H → 0 ≤ β →
    ∀ τ, Er * err τ < Pr + D * H * β ^ τ

theorem I61_2_iff : I61_2 ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hPr hDH hβ τ => WarLaw.disqualification_never_barred hPr hDH hβ τ

def I62_2 : Prop :=
  (∀ p g k : ℝ, 0 < g + k → p * 0 < g + k) ∧ ∀ p S g k : ℝ, g + k ≤ p * S → ¬ p * S < g + k

theorem I62_2_iff : I62_2 ↔ True :=
  iff_true_intro ⟨fun _ _ _ h => WarLaw.unliable_commander_tolerates h,
    fun _ _ _ _ h => WarLaw.liable_commander_prevents h⟩

def I83_2 (S uH uC e : ℝ) : Prop := e = min S (uH - uC)

theorem I83_2_iff (S uH uC e : ℝ) :
    I83_2 S uH uC e ↔ IsGreatest {e' | e' ≤ S ∧ Rectification.HandsOver uH uC e'} e := by
  have hm : min S (uH - uC) ∈ {e' | e' ≤ S ∧ Rectification.HandsOver uH uC e'} :=
    ⟨min_le_left _ _, Rectification.handsOver_iff.2 (min_le_right _ _)⟩
  constructor
  · rintro rfl
    exact ⟨hm, fun e' ⟨h1, h2⟩ => le_min h1 (Rectification.handsOver_iff.1 h2)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact le_antisymm (le_min h1 (Rectification.handsOver_iff.1 h2)) (h3 hm)

def I83_4 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (heir : W.Being), l' ∈ C.feasible → (∀ s, C.welfare l s heir ≤ C.welfare l' s heir) →
    (∃ s, C.welfare l s heir < C.welfare l' s heir) → (∀ s b, b ≠ heir → C.welfare l s b = C.welfare l' s b) →
    ¬ C.Justified l

theorem I83_4_iff (C : Contract W) : I83_4 C ↔ True :=
  iff_true_intro fun _ _ _ hl' hc hlt hout => Rectification.heir_sanction_rejected hl' hc hlt hout

end Intl
end Clauses
end Lex
