import Lex.CriminalGeneral
import Lex.RescueRefusal
import Lex.Obligations
import Lex.Transport
import Lex.CommercialFinance
import Lex.Insolvency
import Lex.ProcedureError
import Lex.Torts
import Lex.Corporations

open Finset Set

namespace Lex
namespace Clauses
namespace Civil

section V120

def V120_1c : Prop :=
  ∀ u c H : ℝ, c < H → max 0 (u - c) = CriminalGeneral.creatorBest u c H ∧ u - H < CriminalGeneral.creatorBest u c H

theorem V120_1c_iff : V120_1c ↔ True :=
  iff_true_intro fun _ _ _ h =>
    ⟨CriminalGeneral.creator_duty_efficient h.le, CriminalGeneral.creator_no_duty_loss h⟩

def V120_4ct5 (t g ℓ b ℓp δ a : ℝ) : Prop := (1 - t) * ℓ + b * ℓp + δ * (1 + b) + a < t * g

theorem V120_4ct5_iff (t g ℓ b ℓp δ a : ℝ) :
    V120_4ct5 t g ℓ b ℓp δ a ↔ 0 < RescueRefusal.net t g ℓ b ℓp δ a :=
  (RescueRefusal.survives_iff t g ℓ b ℓp δ a).symm

def V120_4b (t π g ℓ b ℓp δ a : ℝ) : Prop := RescueRefusal.UG t π → RescueRefusal.net t g ℓ b ℓp δ a ≤ 0

theorem V120_4b_imp {t π g ℓ b ℓp δ a : ℝ} (h : π * g ≤ (1 - π) * ℓ) (hb : 0 ≤ b) (hp : 0 ≤ ℓp) (hδ : 0 ≤ δ)
    (ha : 0 ≤ a) : V120_4b t π g ℓ b ℓp δ a :=
  fun hUG => RescueRefusal.binds_of_uninformative hUG h hb hp hδ ha

theorem V120_4b_part {π g ℓ b ℓp δ a : ℝ} (h : (1 - π) * ℓ + b * ℓp + δ * (1 + b) + a < π * g) :
    ¬ V120_4b π π g ℓ b ℓp δ a := fun hV =>
  absurd (hV rfl) (not_le.2 ((RescueRefusal.survives_iff π g ℓ b ℓp δ a).2 h))

def V120_5t5 (π R c H : ℝ) : Prop := c / π ≤ R ∧ R ≤ H

theorem V120_5t5_iff {π R c H : ℝ} (hπ : 0 < π) :
    V120_5t5 π R c H ↔ Obligations.Attempts π R c ∧ R ≤ H := by
  rw [V120_5t5, Obligations.attempts_iff hπ]

end V120

section V123

variable {W : World} {C : Contract W}

def V123_1t5 (C : Contract W) : Prop :=
  ∀ (r v : W.Being) (lN lR : C.Law), Obligations.RewardedRescue C r v lN lR → lR ∈ C.feasible → ¬ C.Justified lN

theorem V123_1t5_iff (C : Contract W) : V123_1t5 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hf => Transport.envSalvage_not_justified h hf

def V123_1bt5 (π R c Hp He : ℝ) : Prop := c / π ≤ R ∧ R ≤ Hp + He

theorem V123_1bt5_iff {π R c Hp He : ℝ} (hπ : 0 < π) :
    V123_1bt5 π R c Hp He ↔ Obligations.Attempts π R c ∧ R ≤ Hp + He := by
  rw [V123_1bt5, Obligations.attempts_iff hπ]

end V123

section V126

def V126_4 : Prop := ∀ p ρ' : ℝ, p < 1 → (1 - p) * (1 + Insolvency.breakEven p ρ') + p * ρ' = 1

theorem V126_4_iff : V126_4 ↔ True := iff_true_intro fun _ _ hp => Insolvency.notice_restores hp

def V131_2p (φ : ℝ → ℝ) (w kA eA kC eC L : ℝ) : Prop :=
  RulesPresumptions.lot φ (w - kC) eC L ≤ RulesPresumptions.lot φ (w - kA) eA L

theorem V131_2p_imp {w kA eA kC eC L : ℝ} (hk : kA ≤ kC) (he : eA ≤ eC) (heA : 0 ≤ eA) (heC : eC ≤ 1)
    (hL : 0 ≤ L) : ∀ φ, Chooser φ → V131_2p φ w kA eA kC eC L :=
  fun _ hφ => ProcedureError.fewer_errors_cheaper hk he heA heC hL hφ

def V131_4 : Prop := ∀ D Pl V : ℝ, D ≤ Pl → Pl ≤ V → min Pl D = min V D ∧ (D < V → min V D < V)

theorem V131_4_iff : V131_4 ↔ True :=
  iff_true_intro fun _ _ _ h1 h2 =>
    ⟨CommercialFinance.creditor_indifferent h1 h2, fun h => CommercialFinance.strictForeclosure_gain h⟩

end V126

section V136

def V136_1 : Prop :=
  ∀ c c' q : ℝ, c < c' → c < q → CommercialFinance.bearerCost c q < CommercialFinance.bearerCost c' q

theorem V136_1_iff : V136_1 ↔ True :=
  iff_true_intro fun _ _ _ h hq => CommercialFinance.loss_to_cheaper_avoider h hq

def V136_2 : Prop :=
  ∀ c c' q : ℝ, c < c' → c < q → CommercialFinance.bearerCost c q < CommercialFinance.bearerCost c' q

theorem V136_2_iff : V136_2 ↔ True :=
  iff_true_intro fun _ _ _ h hq => CommercialFinance.loss_to_cheaper_avoider h hq

def V138_2 : Prop :=
  ∀ a₁ b₁ a₂ b₂ k₁ k₂ q₁ L₁ q₂ L₂ η : ℝ, a₁ ≤ b₁ → b₂ ≤ a₂ → (k₁ = a₁ ∨ k₁ = b₁) → (k₂ = b₂ ∨ k₂ = a₂) →
    Torts.bearerCost a₁ q₁ L₁ η + Torts.bearerCost b₂ q₂ L₂ η ≤
      Torts.bearerCost k₁ q₁ L₁ η + Torts.bearerCost k₂ q₂ L₂ η

theorem V138_2_iff : V138_2 ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ _ h1 h2 hk1 hk2 => Torts.by_control h1 h2 hk1 hk2

end V136

section V139

variable {W : World} {C : Contract W}

def V139_1m (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lN lF : C.Law) (Vs : ℝ), Contract.SharesSure C G lN lF →
    (∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lF s b) → (∀ s, Contract.total C G lF s = Vs) →
    ∑ s ∈ C.states, C.prob s * Contract.total C G lN s < Contract.mass C * Vs → ¬ C.Justified lN

theorem V139_1m_iff (C : Contract W) : V139_1m C ↔ True :=
  iff_true_intro fun _ _ _ _ hS hout hsure hmean => Insolvency.noDuty_not_justified_of_sharesSure hS hout hsure hmean

def V139_3 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lR lS : C.Law) (m : C.State → ℝ) (w0 : ℝ), Insolvency.Race C G lR lS m w0 →
    (∃ s, ∃ b ∈ G, C.welfare lR s b < m s) → C.Superior lS lR

theorem V139_3_iff (C : Contract W) : V139_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hr => h.superior hr

def V139_4 : Prop :=
  ∀ N R c₁ k : ℝ, 0 < c₁ → c₁ ≤ 1 → 1 < R → 0 ≤ k → k + 1 ≤ N → Finance.early N c₁ (k + 1) < Finance.late N R c₁ k

theorem V139_4_iff : V139_4 ↔ True :=
  iff_true_intro fun _ _ _ _ hc0 hc1 hR hk hkN => Insolvency.no_race_of_solvent hc0 hc1 hR hk hkN

end V139

section V148

variable {W : World} {C : Contract W}

def V148_1d (Vs D : ℝ) : Prop := Vs ≤ D

theorem V148_1d_iff (Vs D : ℝ) :
    V148_1d Vs D ↔ ∀ θ Vh : ℝ, 0 < θ → D < Vh → Insolvency.eqSafe Vs D < Insolvency.eqGamble θ Vh D := by
  constructor
  · intro h θ Vh hθ hVh
    exact Insolvency.gamble_for_resurrection h hθ hVh
  · intro h
    by_contra hns
    have hlt : D < Vs := not_le.1 hns
    have hθ : 0 < min 1 (Vs - D) := lt_min one_pos (by linarith)
    have hg := h (min 1 (Vs - D)) (D + 1) hθ (by linarith)
    unfold Insolvency.eqSafe Insolvency.eqGamble at hg
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ Vs - D), max_eq_left (by linarith : (0 : ℝ) ≤ D + 1 - D)] at hg
    have hm : min 1 (Vs - D) ≤ Vs - D := min_le_right _ _
    have he : D + 1 - D = 1 := by ring
    rw [he, mul_one] at hg
    linarith

def V149_1o (C : Contract W) : Prop :=
  ∀ (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (I : Institutions C) (t : ℝ) (l : C.Law),
    l ∈ Contract.Order C I t bySurrender irreversible →
    (Contract.PaternalismRules C I.toLiberties bySurrender irreversible ∩ C.feasible).Nonempty →
    Contract.NoSurrenderEnforced C bySurrender irreversible l

theorem V149_1o_iff (C : Contract W) : V149_1o C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hl hR => Insolvency.discharge_required hl hR

end V148

section V152

variable {W : World} {C : Contract W}

def V152_2 (C : Contract W) : Prop :=
  ∀ lC lL : C.Law, lL ∈ C.feasible → (∀ s b, C.welfare lC s b ≤ C.welfare lL s b) →
    (∃ s b, C.welfare lC s b < C.welfare lL s b) → ¬ C.Justified lC

theorem V152_2_iff (C : Contract W) : V152_2 C ↔ True :=
  iff_true_intro fun _ _ hf hle hlt => Insolvency.perCopy_not_justified hf hle hlt

def V153_2 : Prop :=
  ∀ {X : Type} (c q : X → ℝ) (h A : ℝ) (x : X), h ≤ A →
    (Lex.Minimizes (Corporations.cappedCost c q h A) x ↔ Corporations.EfficientCare c q h x)

theorem V153_2_iff : V153_2 ↔ True := iff_true_intro fun _ _ _ _ _ hA => Insolvency.carveout_deters hA

end V152

end Civil
end Clauses
end Lex
