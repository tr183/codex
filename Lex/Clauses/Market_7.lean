import Lex.AlphaRange
import Lex.AnimalUses
import Lex.HumansOnly
import Lex.MarketFailures
import Lex.Bottlenecks
import Lex.Freedom
import Lex.Health
import Lex.ContractsII
import Lex.Lineages
import Lex.Insolvency

open Finset

namespace Lex
namespace Clauses
namespace Market

section M53

variable {W : World}

def M53_1 (C : Contract W) (lP lN : C.Law) (cost concern : C.State → W.Being → ℝ) : Prop :=
  HumansOnly.AnimalConcern C lP lN cost concern → (∀ s b, cost s b ≤ concern s b) → (∃ s b, cost s b < concern s b) →
    C.Superior lP lN

theorem M53_1_iff (C : Contract W) (lP lN : C.Law) (cost concern : C.State → W.Being → ℝ) :
    M53_1 C lP lN cost concern ↔ True :=
  iff_true_intro fun h hle hlt => h.superior hle hlt

def M53_4 (Nh α Na e L : ℝ) : Prop := Nh * L < α * Na * e

theorem M53_4_iff (Nh α Na e L : ℝ) : M53_4 Nh α Na e L ↔ 0 < AnimalUses.netRelief Nh α Na e L :=
  (AnimalUses.ban_iff Nh α Na e L).symm

theorem M53_4_sigma_iff {Nh p σ r Na e L : ℝ} (hpos : 0 < p * r * Na * e) :
    0 < AlphaRange.netRelief Nh p σ r Na e L ↔ Nh * L / (p * r * Na * e) < σ :=
  AlphaRange.ban_iff_sigma hpos

def M53_4n (Nh α Na e L : ℝ) : Prop :=
  e ≤ 0 → 0 ≤ α → 0 ≤ Na → 0 ≤ Nh * L → AnimalUses.netRelief Nh α Na e L ≤ 0

theorem M53_4n_iff (Nh α Na e L : ℝ) : M53_4n Nh α Na e L ↔ True :=
  iff_true_intro fun he hα hN hL => AnimalUses.never_banned_of_nonpos_relief he hα hN hL

end M53

section M17

open MarketFailures

def M17_1 (lam sG bG bB : ℝ) : Prop := lam * bG + (1 - lam) * bB < sG

theorem M17_1_iff {lam sG bG bB sB : ℝ} (hs : sB ≤ sG) :
    M17_1 lam sG bG bB ↔ ¬ ∃ p, sB ≤ p ∧ p = lemonValue lam sG bG bB p ∧ sG ≤ p := by
  rw [lemons_iff hs, not_le]; rfl

def M17_1d (lam sG bG bB sB : ℝ) : Prop :=
  0 < lam → sG < bG → (1 - lam) * (bB - sB) < lam * (bG - sG) + (1 - lam) * (bB - sB)

theorem M17_1d_iff (lam sG bG bB sB : ℝ) : M17_1d lam sG bG bB sB ↔ True :=
  iff_true_intro fun hl hG => disclosure_gain hl hG

def M17_2 {W : World} (C : Contract W) : Prop :=
  ∀ (ctrl : W.Being → Prop) (b : W.Being), W.actor b → ¬ ∀ s, (ctrl b ↔ C.bad s b)

theorem M17_2_iff {W : World} (C : Contract W) : M17_2 C ↔ True :=
  iff_true_intro fun ctrl _ hb => Bottlenecks.no_targeting (C := C) ctrl hb

end M17

section M19

open Freedom Freedom.Small

def M19_4 (g k : ℝ) : Prop := k < g

theorem M19_4_iff (g k h : ℝ) : M19_4 g k ↔ (softM g k h).Superior .soft .ban :=
  soft_superior_ban_iff.symm

def M19_4p (g k h : ℝ) : Prop :=
  0 < g → g < h → Contract.ExAnteFreedom (softM g k h) capG softLift .ban ∧ ¬ Contract.ExAnteFreedom (softM g k h) capAll softLift .ban

theorem M19_4p_iff (g k h : ℝ) : M19_4p g k h ↔ True :=
  iff_true_intro fun hg hgh => passing_incapacity hg hgh

def M19_3 : Prop :=
  manipM.Justified .restrict ∧ ¬ manipM.Justified .allow ∧ ¬ manipM.Justified .bar ∧
    Contract.ExAnteFreedom manipM capAll manipLift .restrict ∧ ¬ Contract.ExAnteFreedom manipM capAll manipLift .bar

theorem M19_3_iff : M19_3 ↔ True :=
  iff_true_intro ⟨manipulation.1, manipulation.2.1, manipulation.2.2.1, manipulation.2.2.2.1,
    manipulation.2.2.2.2.2⟩

end M19

section M20

variable {W : World} {C : Contract W}

def M20_1 (C : Contract W) (lL lX : C.Law) (v : ℝ) : Prop :=
  (∀ s b, C.welfare lL s b = v) → (∀ s b, C.welfare lX s b ≤ v) → (∃ s b, C.welfare lX s b < v) → C.Superior lL lX

theorem M20_1_iff (C : Contract W) (lL lX : C.Law) (v : ℝ) : M20_1 C lL lX v ↔ True :=
  iff_true_intro fun hL hX hc => Bottlenecks.ordinary_liability_superior hL hX hc

def M20_2 (θ A m c pH c' Δb q A' h p₀ p₁ s k o : ℝ) : Prop :=
  (θ * A < m ∧ c ≤ pH) ∨ (¬ CostBenefit.Deters c' Δb q A' h ∧ c' + o < (p₀ - p₁) * h + (p₀ - s) * k)

def M20_2_fix (θ A m c pH : ℝ) : Prop := θ * A < m ∧ c ≤ pH

theorem M20_2_fix_iff (E : Concentration.Exposure C) {lL lX : C.Law} {v H c θ A m : ℝ}
    (hL : E.Gives lL v (if m ≤ θ * A then v else v - H)) (hX : ∀ s b, C.welfare lX s b = v - c) (hc : 0 < c) :
    M20_2_fix θ A m c (E.p * H) ↔ C.Prefers lX lL :=
  (Bottlenecks.boundary E hL hX hc).symm

theorem M20_2_iff (E : Concentration.Exposure C) {lL lX : C.Law} {v H c θ A m c' Δb q A' h p₀ p₁ s k r e lag : ℝ}
    (hL : E.Gives lL v (if m ≤ θ * A then v else v - H)) (hX : ∀ s b, C.welfare lX s b = v - c) (hc : 0 < c) :
    M20_2 θ A m c (E.p * H) c' Δb q A' h p₀ p₁ s k (r + e + lag) ↔ C.Prefers lX lL ∨
      (¬ CostBenefit.Deters c' Δb q A' h ∧
        Health.costApprove c' p₁ h r e lag + s * k < CostBenefit.costLiab c' p₀ p₁ h k false) := by
  unfold M20_2
  refine or_congr (Bottlenecks.boundary E hL hX hc).symm (and_congr_right fun _ => ?_)
  unfold Health.costApprove CostBenefit.costReg CostBenefit.costLiab
  simp only [Bool.false_eq_true, if_false]
  constructor <;> intro h <;> linarith

theorem M20_2_gap (θ A m c pH c' Δb q A' h p₀ p₁ s k o : ℝ) :
    (M20_2 θ A m c pH c' Δb q A' h p₀ p₁ s k o ∧ ¬ M20_2_fix θ A m c pH) ↔
      ¬ (θ * A < m ∧ c ≤ pH) ∧ ¬ CostBenefit.Deters c' Δb q A' h ∧ c' + o < (p₀ - p₁) * h + (p₀ - s) * k := by
  unfold M20_2 M20_2_fix
  tauto

end M20

section M85

open CostBenefit

def M85_1 (c Δb q A h p₀ p₁ s k r e lag : ℝ) : Prop :=
  ¬ Deters c Δb q A h ∧ c + (r + e + lag) < (p₀ - p₁) * h + (p₀ - s) * k

def M85_1_fix (c Δb q A h p₀ p₁ k r e lag : ℝ) : Prop :=
  (¬ Deters c Δb q A h ∧ c + (r + e + lag) < (p₀ - p₁) * h + p₀ * k) ∨ (Deters c Δb q A h ∧ r + e + lag < p₁ * k)

theorem M85_1_fix_iff (c Δb q A h p₀ p₁ k r e lag : ℝ) :
    M85_1_fix c Δb q A h p₀ p₁ k r e lag ↔
      Health.costApprove c p₁ h r e lag < costLiab c p₀ p₁ h k (liabCare c Δb q A h) :=
  Health.approval_iff.symm

theorem M85_1_suits_iff (c Δb q A h p₀ p₁ s k r e lag : ℝ) :
    M85_1 c Δb q A h p₀ p₁ s k r e lag ∨ (Deters c Δb q A h ∧ r + e + lag < (p₁ - s) * k) ↔
      Health.costApprove c p₁ h r e lag + s * k < costLiab c p₀ p₁ h k (liabCare c Δb q A h) := by
  unfold M85_1 Health.costApprove costReg costLiab liabCare
  by_cases hD : Deters c Δb q A h
  · simp only [hD, not_true_eq_false, false_and, true_and, false_or, decide_true, if_true]
    constructor <;> intro h <;> linarith
  · simp only [hD, not_false_eq_true, false_and, true_and, or_false, decide_false, Bool.false_eq_true, if_false]
    constructor <;> intro h <;> linarith

theorem M85_1_iff {c Δb q A h : ℝ} (hD : ¬ Deters c Δb q A h) (p₀ p₁ s k r e lag : ℝ) :
    M85_1 c Δb q A h p₀ p₁ s k r e lag ↔
      Health.costApprove c p₁ h r e lag + s * k < costLiab c p₀ p₁ h k (liabCare c Δb q A h) := by
  rw [← M85_1_suits_iff]
  exact ⟨Or.inl, fun h => h.resolve_right fun h' => hD h'.1⟩

theorem M85_1_suits_example : costLiab 1 (1 / 2) (1 / 4) 20 8 true = 8 ∧
    Health.costApprove 1 (1 / 4) 20 1 0 0 + 0 * 8 = 7 ∧ Health.costApprove 1 (1 / 4) 20 1 0 0 + 1 / 4 * 8 = 9 := by
  unfold Health.costApprove costReg costLiab
  norm_num

theorem M85_1_gap (c Δb q A h p₀ p₁ k r e lag : ℝ) :
    (¬ Deters c Δb q A h ↔ M85_1_fix c Δb q A h p₀ p₁ k r e lag) ↔
      ((¬ Deters c Δb q A h → c + (r + e + lag) < (p₀ - p₁) * h + p₀ * k) ∧
        (Deters c Δb q A h → p₁ * k ≤ r + e + lag)) := by
  unfold M85_1_fix
  by_cases hD : Deters c Δb q A h <;> simp [hD]

def M85_3 {Z : Type*} (f g : Z → ℝ) (zo zs : Z) : Prop :=
  (∀ z, f zo ≤ f z) → (∀ z, f zs + g zs ≤ f z + g z) → g zs ≤ g zo

theorem M85_3_iff {Z : Type*} (f g : Z → ℝ) (zo zs : Z) : M85_3 f g zo zs ↔ True :=
  iff_true_intro fun ho hs => Health.office_overstrict ho hs

end M85

section M54

variable {W : World}

def M54_2 (C : Contract W) (x y : W.Being) (lE lV : C.Law) (when : C.State → Prop) : Prop :=
  ContractsII.LossyTransfer C x y lE lV when → x ≠ y → C.chance x = C.chance y → lV ∈ C.feasible → ¬ C.Justified lE

theorem M54_2_iff (C : Contract W) (x y : W.Being) (lE lV : C.Law) (when : C.State → Prop) :
    M54_2 C x y lE lV when ↔ True :=
  iff_true_intro fun h hxy hch hf => h.not_justified hxy hch hf

def M54_4 (C : Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (l : C.Law) (b : W.Being) (z : W.Liberty) : Prop :=
  ¬ C.free l b z → lift l b z ∈ C.feasible → Lineages.ProtectsNoOne C compt l (lift l b z) b →
    ¬ C.WeighedFreedomStrict compt lift l

theorem M54_4_iff (C : Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (l : C.Law) (b : W.Being) (z : W.Liberty) : M54_4 C compt lift l b z ↔ True :=
  iff_true_intro fun hz hf hp => (Lineages.ban_fails hz hf hp).1

end M54

section M38

def M38_1 (D y n : ℝ) : Prop := D ≤ n * y

theorem M38_1_iff (D y n : ℝ) : M38_1 D y n ↔ Insolvency.dischargeGain D y n = 0 := by
  rw [Insolvency.dischargeGain_eq, M38_1]
  constructor
  · intro h; exact max_eq_right (by linarith)
  · intro h
    have := le_max_left (D - n * y) 0
    rw [h] at this; linarith

def M38_2a (p p' ρ r : ℝ) : Prop :=
  ρ < 1 → p < p' → p' < 1 → r < Insolvency.breakEven p ρ → r < Insolvency.breakEven p' ρ

theorem M38_2a_iff (p p' ρ r : ℝ) : M38_2a p p' ρ r ↔ True :=
  iff_true_intro fun hρ hpp hp' href => ContractsII.cap_refuses_riskier hρ hpp hp' href

end M38

end Market
end Clauses
end Lex
