import Lex.HumanRights
import Lex.IntlItems
import Lex.Immigration

open Finset Filter

namespace Lex
namespace Clauses
namespace Intl

variable {W : World}

def I44_1 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (lA lA' lB lB' : C.Law) (RA : Checks.Remedy C holder lA lA')
    (RB : Checks.Remedy C holder lB lB'), W.actor (holder RA.acting) → W.actor (holder RA.checking) →
    W.actor (holder RB.acting) → W.actor (holder RB.checking) →
    Checks.Independent C (holder RA.acting) (holder RA.checking) →
    Checks.Independent C (holder RB.acting) (holder RB.checking) →
    ∀ κA κB : W.Being → ℝ, (∀ s b, RA.cost s b = κA b) → (∀ s b, RB.cost s b = κB b) →
    ∑ b ∈ RA.affected, C.chance b * κA b = ∑ b ∈ RB.affected, C.chance b * κB b →
    RA.harmMass = RB.harmMass → (RA.Worth ↔ RB.Worth)

theorem I44_1_iff (C : Contract W) (hE : C.EqualBadChance) : I44_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ RA RB haA hcA haB hcB hiA hiB κA κB hκA hκB hcost hharm =>
    HumanRights.worth_same_everywhere hE RA RB haA hcA haB hcB hiA hiB κA κB hκA hκB hcost hharm

def I44_2 (C : Contract W) : Prop :=
  ∀ l l' : C.Law, l ∈ C.feasible → l' ∈ C.feasible → (∀ s b, C.welfare l' s b = C.welfare l s b) →
    (C.Justified l ↔ C.Justified l')

theorem I44_2_iff (C : Contract W) : I44_2 C ↔ True :=
  iff_true_intro fun _ _ hl hl' h => International.justified_iff_of_welfare hl hl' h

def I44_3 (C : Contract W) : Prop :=
  ∀ (l : C.Law) (b : W.Being) (T : ℕ) (φ : ℝ → ℝ),
    0 < C.chance b ∧ C.value T φ l = ∑ c ∈ W.upto T, C.chance c * Contract.expect C φ l c

theorem I44_3_iff (C : Contract W) : I44_3 C ↔ True :=
  iff_true_intro fun l b T φ => HumanRights.standing_everywhere l b T φ

def I45_1 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (K : Control C) (l : C.Law), C.Justified l → Checks.CheckPremiseC C holder K →
    ∀ og, ∃ o', ¬ HumanRights.OfPolity K holder og o' ∧ C.checks l o' og

theorem I45_1_iff (C : Contract W) : I45_1 C ↔ True :=
  iff_true_intro fun _ _ _ hl P og => HumanRights.justified_review_outside hl P og

def I45_2 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l'),
    Contract.BadTogether C (holder R.acting) (holder R.checking) → l ∈ C.feasible → (∃ s b, 0 < R.cost s b) →
    ¬ C.Justified l'

theorem I45_2_iff (C : Contract W) : I45_2 C ↔ True :=
  iff_true_intro fun _ _ _ R h hl hc => Checks.within_rejected R h hl hc

def I46_1 (qL pS H cL cS : ℝ) : Prop := cL < (1 - qL) * (pS * H + cS)

theorem I46_1_iff (qL pS H cL cS : ℝ) :
    I46_1 qL pS H cL cS ↔ HumanRights.exhaustLoss qL pS H cL cS < HumanRights.directLoss pS H cS :=
  (HumanRights.exhaust_lt_direct_iff qL pS H cL cS).symm

def I46_2 : Prop :=
  ∀ pS H cL cS : ℝ, 0 < cL → HumanRights.directLoss pS H cS < HumanRights.exhaustLoss 1 pS H cL cS

theorem I46_2_iff : I46_2 ↔ True := iff_true_intro fun _ _ _ _ h => HumanRights.exhaust_ineffective h

def I48_1 (C : Contract W) : Prop :=
  ∀ (lI lS l0 : C.Law) (K : HumanRights.Complaint C lI lS l0),
    (∃ s b, K.stops s ∧ ¬ K.lodgedS s ∧ 0 < K.harm b) → C.Superior lI lS

theorem I48_1_iff (C : Contract W) : I48_1 C ↔ True :=
  iff_true_intro fun _ _ _ K h => K.superior h

open Classical in

def I49_1 (C : Contract W) (l l' : C.Law) (b : W.Being) (T : ℕ) : Prop :=
  ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c) ≤
    C.chance b * (C.expWelfare l' b - C.expWelfare l b)

open Classical in

theorem I49_1_iff {C : Contract W} (compt : C.State → W.Being → Prop) {l l' : C.Law} {b : W.Being}
    (hsov : ∀ s, C.welfare l s b ≤ C.welfare l' s b) {T : ℕ} (hT : W.gen b ≤ T) :
    I49_1 C l l' b T ↔ ¬ (Contract.valueP C T id (Contract.judged C compt l l' b) < C.value T id l) := by
  rw [International.migration_passes_strict_iff compt hsov hT, not_lt, I49_1]

def I49_4 : Prop :=
  ∀ w p c H dA dP dD dR : ℝ, 0 ≤ p → p ≤ 1 → 0 < H → 0 ≤ dA → dA ≤ 1 → 0 ≤ dP → dP ≤ 1 → 0 ≤ dD → dD ≤ 1 →
    0 ≤ dR → dR ≤ 1 →
    ((∀ φ : ℝ → ℝ, Chooser φ →
        VeilRanked.valFines φ w (p * (1 - dA * dP * dD * dR)) H ≤ VeilRanked.valConf φ w c) ↔
      c / H ≤ p * (1 - dA * dP * dD * dR)) ∧
    ((dA = 0 ∨ dP = 0 ∨ dD = 0 ∨ dR = 0) →
      ((∀ φ : ℝ → ℝ, Chooser φ →
          VeilRanked.valFines φ w (p * (1 - dA * dP * dD * dR)) H ≤ VeilRanked.valConf φ w c) ↔ c / H ≤ p))

theorem I49_4_iff : I49_4 ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hp0 hp1 hH hA hA1 hP hP1 hD hD1 hR hR1 =>
    IntlItems.I49_4 hp0 hp1 hH hA hA1 hP hP1 hD hD1 hR hR1

def I49_5 (C : Contract W) : Prop :=
  ∀ (lF lK : C.Law) (b : W.Being), PersonalRights.ConductSuffices C lF lK b → lK ∈ C.feasible → ¬ C.Justified lF

theorem I49_5_iff (C : Contract W) : I49_5 C ↔ True :=
  iff_true_intro fun _ _ _ h hK => HumanRights.exclusion_by_status_rejected h hK

def I49_5d : Prop := ∀ ρ H g : ℝ, 0 < g → Immigration.removalValue 0 ρ H g < 0

theorem I49_5d_iff : I49_5d ↔ True := iff_true_intro fun _ _ _ hg => Immigration.removal_displaces hg

end Intl
end Clauses
end Lex
