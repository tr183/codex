import Lex.Clauses.Qual.FeaturesConst4
import Lex.Subsidiarity
import Lex.Polities
import Lex.FederalCourts
import Lex.Adjudication
import Lex.Rectification
import Lex.PropertyII

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A111

variable {W : World}

def C111_1 (C : Contract W) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop) : Prop :=
  Subsidiarity.Reassign C move can → Subsidiarity.DevolutionC C move can → Subsidiarity.UnableC C move can →
    ∀ l, C.Justified l → C.SubsidiaryCapable move can l

theorem C111_1_iff (C : Contract W) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop) :
    C111_1 C move can ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C111_1; intros; apply Subsidiarity.Justified.subsidiaryCapable <;> assumption⟩

end A111

section A113

variable {W : World}

def C113_1 (C : Contract W) : Prop :=
  (∀ l l' : C.Law, l ∈ C.feasible → l' ∈ C.feasible → (∀ s b, C.welfare l' s b = C.welfare l s b) →
    (C.Justified l ↔ C.Justified l')) ∧
  ∀ (j : C.Level) (t : C.Task) (b : W.Being), b ∈ C.affected t → b ∉ C.scope j → ¬ C.able j t

theorem C113_1_iff (C : Contract W) : C113_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ _ hl hl' h => Polities.recognition_no_weight hl hl' h,
    fun _ _ _ hb hj => Polities.not_able_of_unreached hb hj⟩⟩

end A113

section A114

variable {W : World}

def C114_1 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (w0 : ℝ) (l lC : C.Law) (c0 : C.State → ℝ) (a : W.Being → ℝ) (e τ : C.State → W.Being → ℝ),
    (∀ b ∈ G, C.chance b = w0) → lC ∈ C.feasible →
    (∀ s, ∀ b ∈ G, C.welfare l s b = c0 s + a b + e s b - e s b ^ 2 / 2 + τ s b) →
    (∀ s, ∑ b ∈ G, τ s b = 0) →
    (∀ s, ∀ b ∈ G, C.welfare lC s b = c0 s + (∑ b ∈ G, a b) / G.card + 1 / 2) →
    (∀ s b, b ∉ G → C.welfare l s b = C.welfare lC s b) →
    (∃ s, ∃ b ∈ G, C.welfare l s b < c0 s + (∑ b ∈ G, a b) / G.card + 1 / 2) →
    C.Superior lC l ∧ ¬ C.Justified l

theorem C114_1_iff (C : Contract W) : C114_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C114_1; intros; apply Polities.capacity_equalization_superior <;> assumption⟩

def C114_1_formula (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lD lR : C.Law), Elections.Contest C lD lR → lR ∈ C.feasible → C.Superior lR lD ∧ ¬ C.Justified lD

theorem C114_1_formula_iff (C : Contract W) [Nonempty C.State] : C114_1_formula C ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C114_1_formula; intros; apply Polities.formula_over_discretion <;> assumption⟩

def C114_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lS lH : C.Law) (G : Finset W.Being) (R ρ : ℝ) (base : C.State → W.Being → ℝ),
    Polities.SoftBudget C lS lH G R ρ base → G.Nonempty → ρ ≠ R → lH ∈ C.feasible → ¬ C.Justified lS

theorem C114_2_iff (C : Contract W) [Nonempty C.State] : C114_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ h hG hρ hH => h.not_justified hG hρ hH⟩

end A114

section A115

variable {W : World}

def C115_12 (C : Contract W) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop) : Prop :=
  Subsidiarity.Reassign C move can → Subsidiarity.DevolutionC C move can → Subsidiarity.UnableC C move can →
    ∀ l, C.Justified l → ∀ t,
      (∀ k, C.smaller (C.assigned l t) k → can k t → ∀ l', Contract.OperatesAs C l' (move l t k) → ¬ C.Justified l') ∧
      (∀ j, C.smaller j (C.assigned l t) → can j t → ∀ l', Contract.OperatesAs C l' (move l t j) → ¬ C.Justified l')

theorem C115_12_iff (C : Contract W) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop) :
    C115_12 C move can ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C115_12; intros; apply FederalCourts.supremacy_within_task <;> assumption⟩

def C115_3 (C : Contract W) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop) : Prop :=
  Subsidiarity.Reassign C move can → Subsidiarity.UnableC C move can →
    ∀ l, l ∈ C.feasible → C.SubsidiaryCapable move can l → ∀ t j, C.smaller j (C.assigned l t) → can j t →
      ∀ l', Contract.OperatesAs C l' (move l t j) → ¬ C.Justified l'

theorem C115_3_iff (C : Contract W) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop) :
    C115_3 C move can ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C115_3; intros; apply FederalCourts.lower_yields_within_task <;> assumption⟩

end A115

section A117

variable {W : World}

def C117_1 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ) (e₀ β : ℝ),
    (∀ b ∈ R.parties, 0 ≤ case b) → 0 ≤ β → e₀ ≤ 1 →
    (∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b) →
    R.burden < β * (1 - e₀) * R.stake case → C.Superior l' l

theorem C117_1_iff (C : Contract W) : C117_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C117_1; intros; apply Courts.insulation_superior <;> assumption⟩

def C117_1_drift : Prop :=
  ∀ μ e₀ β : ℝ, μ < 1 → 0 < β → e₀ < 1 →
    Tendsto (fun n : ℕ => (n : ℝ) * (FederalCourts.driftDep μ e₀ β - FederalCourts.driftInd μ e₀)) atTop atTop

theorem C117_1_drift_iff : C117_1_drift ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C117_1_drift; intros; apply FederalCourts.drift_unbounded <;> assumption⟩

def C117_2 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ) (e₀ β p : ℝ),
    (∀ b ∈ R.parties, 0 ≤ case b) → 0 ≤ p → p ≤ 1 → 0 ≤ β → e₀ ≤ 1 →
    (∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + p * β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = (e₀ + p ^ 2 * β * (1 - e₀)) * case b) →
    R.burden < p * (1 - p) * β * (1 - e₀) * R.stake case → C.Superior l' l

theorem C117_2_iff (C : Contract W) : C117_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ => fun _ _ R hp _ _ _ _ hc hp0 hp1 hβ he h hlt =>
    Adjudication.concurrence_superior R hp hc hp0 hp1 hβ he h hlt⟩

def C117_3_refer (C : Contract W) (I : Institutions C) (t : ℝ) : Prop := ChecksRule C I t

theorem C117_3_refer_iff (C : Contract W) (I : Institutions C) (t : ℝ) : C117_3_refer C I t ↔ True :=
  ⟨fun _ => trivial, fun _ => checksRule C I t⟩

end A117

section A118

variable {W : World}

def C118_12 (C : Contract W) (V : Levels C) : Prop :=
  ∀ (j : C.Level) (t : C.Task) (b : W.Being), b ∈ C.affected t → b ∉ C.scope j →
    ¬ C.able j t ∧ ¬ Contract.Decides C V t j

theorem C118_12_iff (C : Contract W) (V : Levels C) : C118_12 C V ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ hb hn =>
    ⟨Rectification.membership_level_unable hb hn, Polities.part_level_cannot_decide hb hn⟩⟩

def C118_3 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lr la : C.Law) (base : W.Being → ℝ) (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being)
    (t : C.State → ℝ) (e : C.State → W.Being → ℝ), Space.Race C G lr base V c win t e → la ∈ C.feasible →
    (∀ s b, b ∈ G → base b < C.welfare la s b) → (∀ s b, b ∉ G → C.welfare lr s b ≤ C.welfare la s b) →
    ¬ C.Justified lr

theorem C118_3_iff (C : Contract W) [Nonempty C.State] : C118_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C118_3; intros; apply PropertyII.firstPossession_not_justified <;> assumption⟩

def C118_3_title : Prop :=
  (∀ q q' R k : ℝ, q' ≤ q → 0 ≤ R → Rectification.Invests q R k → Rectification.Invests q' R k) ∧
  ∀ q R : ℝ, 0 < q → 0 < R → ∃ k, k ≤ R ∧ ¬ Rectification.Invests q R k

theorem C118_3_title_iff : C118_3_title ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ _ hq hR h => Rectification.secure_invests_more hq hR h,
    fun _ _ hq hR => Rectification.insecure_chills hq hR⟩⟩

end A118

end Const
end Qual
end Clauses
end Lex
