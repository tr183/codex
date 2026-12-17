import Lex.Clauses.Qual.FeaturesConst4
import Lex.Clauses.Qual.Const_4
import Lex.Defence
import Lex.NationalSecurity
import Lex.MinCascade

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A103

variable {W : World}

def C103_1 (C : Contract W) (holder : C.Office → W.Being) : Prop :=
  ∀ (l l' : C.Law) (R : Checks.Remedy C holder l l'), R.Progressive → R.Worth → C.Superior l' l

theorem C103_1_iff (C : Contract W) (holder : C.Office → W.Being) : C103_1 C holder ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C103_1; intros; apply Defence.civilian_check_superior <;> assumption⟩

def C103_1_self (C : Contract W) (holder : C.Office → W.Being) : Prop :=
  ∀ (l l' : C.Law) (R : Checks.Remedy C holder l l'), holder R.checking = holder R.acting → ¬ C.Superior l' l

theorem C103_1_self_iff (C : Contract W) (holder : C.Office → W.Being) : C103_1_self C holder ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C103_1_self; intros; apply Defence.military_self_check_void <;> assumption⟩

def C103_1_incomp (C : Contract W) (holder : C.Office → W.Being) (K : Control C) : Prop :=
  Checks.CheckPremiseC C holder K → ∀ (l : C.Law) (oM oC : C.Office), C.Justified l →
    (∀ o', C.checks l o' oM → o' = oC) → ¬ K.Same (holder oC) (holder oM) ∧ holder oC ≠ holder oM

theorem C103_1_incomp_iff (C : Contract W) (holder : C.Office → W.Being) (K : Control C) :
    C103_1_incomp C holder K ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C103_1_incomp; intros; apply Defence.civilian_incompatible <;> assumption⟩

def C103_2 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lA lU : C.Law), Contract.Harms C k t lA lU → W.actor k → lU ∈ C.feasible →
    C.Superior lU lA ∧ ¬ C.Justified lA

theorem C103_2_iff (C : Contract W) : C103_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C103_2; intros; apply Defence.armed_checker_not_justified <;> assumption⟩

def C103_2_indep (C : Contract W) (holder : C.Office → W.Being) (K : Control C) : Prop :=
  ∀ (l : C.Law) (a : C.Act), C.coercive a →
    (∀ o o', o ∈ C.needs l a → o' ∈ C.needs l a → K.Same (holder o) (holder o')) → ¬ Contract.CheckedC C holder K l

theorem C103_2_indep_iff (C : Contract W) (holder : C.Office → W.Being) (K : Control C) :
    C103_2_indep C holder K ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C103_2_indep; intros; apply SettledFamilies.not_checkedC_of_common_control <;> assumption⟩

def C103_4 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lI lP : C.Law), Contract.Harms C k t lI lP → W.actor k → lP ∈ C.feasible →
    C.Superior lP lI ∧ ¬ C.Justified lI

theorem C103_4_iff (C : Contract W) : C103_4 C ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C103_4; intros; apply Defence.internal_use_not_justified <;> assumption⟩

end A103

section A104

variable {W : World}

def C104_1 (C : Contract W) (holder : C.Office → W.Being) (K : Control C) : Prop :=
  Checks.CheckPremiseC C holder K → ∀ (l : C.Law) (a : C.Act), C.Justified l → C.coercive a →
    ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a

theorem C104_1_iff (C : Contract W) (holder : C.Office → W.Being) (K : Control C) : C104_1 C holder K ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C104_1; intros; apply Defence.deployment_concurrence <;> assumption⟩

def C104_1_two (C : Contract W) (holder : C.Office → W.Being) (K : Control C) : Prop :=
  ∀ (l : C.Law) (a : C.Act) (oE oL : C.Office), Contract.CheckedC C holder K l → C.coercive a →
    (∀ o, o ∈ C.needs l a → o = oE ∨ o = oL) → ¬ K.Same (holder oE) (holder oL)

theorem C104_1_two_iff (C : Contract W) (holder : C.Office → W.Being) (K : Control C) :
    C104_1_two C holder K ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C104_1_two; intros; apply Defence.deployment_two_offices <;> assumption⟩

end A104

section A105

def C105_1 : Prop :=
  (∀ {ι : Type} [DecidableEq ι] (S : Finset ι) (π : ι → ℝ) (j : ι) (k : ℝ), (∀ i ∈ S, 0 ≤ π i) →
    (∀ i ∈ S, π i ≤ 1) → j ∈ S → k ≤ 1 → k * ∏ i ∈ S, π i ≤ π j) ∧
  (∀ {ι : Type} (S : Finset ι) (π : ι → ℝ) (p : ℝ), (∀ i ∈ S, 0 ≤ π i) → (∀ i ∈ S, π i ≤ 1) → 0 < p → p < 1 / 2 →
    (1 - Majority.maj3 p) * ∏ i ∈ S, π i ≤ 1 - Majority.maj3 p)

theorem C105_1_iff : C105_1 ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun S _ _ _ h0 h1 hj hk => Defence.national_vetoes_coalition (S := S) h0 h1 hj hk,
    fun _ _ _ h0 h1 hp0 hp1 => Defence.accession_more_credible h0 h1 hp0 hp1⟩⟩

end A105

section A106

variable {W : World}

def C106_1 (C : Contract W) : Prop :=
  ∀ (lD lP : C.Law) (w V c : W.Being → ℝ), International.SureLoss C lD lP w V c →
    (∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lD s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) →
    lP ∈ C.feasible → ¬ C.Justified lD

theorem C106_1_iff (C : Contract W) : C106_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C106_1; intros; apply Defence.draft_not_justified <;> assumption⟩

def C106_2_buy (C : Contract W) : Prop :=
  ∀ (lD lB : C.Law), lB ∈ C.feasible → (∀ s b, C.welfare lD s b ≤ C.welfare lB s b) →
    (∃ s b, C.welfare lD s b < C.welfare lB s b) → ¬ C.Justified lD

theorem C106_2_buy_iff (C : Contract W) : C106_2_buy C ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C106_2_buy; intros; apply Defence.buyout_not_justified <;> assumption⟩

def C106_2_lot (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lS lF : C.Law), Contract.Harms C k t lS lF → W.actor k → lF ∈ C.feasible →
    C.Superior lF lS ∧ ¬ C.Justified lS

theorem C106_2_lot_iff (C : Contract W) : C106_2_lot C ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C106_2_lot; intros; apply Defence.lottery_beats_discretion <;> assumption⟩

def C106_3 (C : Contract W) : Prop := C13_5 C

theorem C106_3_iff (C : Contract W) : C106_3 C ↔ True := C13_5_iff C

end A106

section A107

variable {W : World}

def C107_1 (C : Contract W) : Prop :=
  ∀ (lN lE : C.Law) (sub obj : C.State → W.Being), Contract.PairShift C lN lE sub obj → lE ∈ C.feasible →
    C.Superior lE lN ∧ ¬ C.Justified lN

theorem C107_1_iff (C : Contract W) : C107_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C107_1; intros; apply Defence.objection_superior <;> assumption⟩

def C107_2 : Prop := ∀ a c m : ℝ, c ≤ a → -(c + m) < -a → 0 < m

theorem C107_2_iff : C107_2 ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C107_2; intros; apply Defence.only_sincere_claim <;> assumption⟩

end A107

section A108

variable {W : World}

def C108 (C : Contract W) : Prop :=
  ∀ (lS lA : C.Law) (pay sol : C.State → W.Being), Contract.PairShift C lS lA pay sol → lA ∈ C.feasible →
    C.Superior lA lS ∧ ¬ C.Justified lS

theorem C108_iff (C : Contract W) : C108 C ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C108; intros; apply Defence.forceStrike_not_justified <;> assumption⟩

end A108

section A109

variable {W : World}

def C109_1 (C : Contract W) : Prop :=
  ∀ (lN lR : C.Law) (captured : C.State → Prop) (u v : C.State → W.Being), Defence.LastResort C lN lR captured u v →
    lR ∈ C.feasible → C.Superior lR lN ∧ ¬ C.Justified lN

theorem C109_1_iff (C : Contract W) : C109_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C109_1; intros; apply Defence.resistance_superior <;> assumption⟩

def C109_2 : Prop :=
  ∀ μ R q ρ P : ℝ, ρ ≤ 1 → μ ≤ 1 → 0 ≤ q → 0 ≤ P → Defence.rvalue μ R q 1 P ≤ Defence.rvalue μ R q ρ P

theorem C109_2_iff : C109_2 ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C109_2; intros; apply Defence.lastResort_ge_broad <;> assumption⟩

def C109_3 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lG lR : C.Law), Contract.Harms C k t lG lR → W.actor k → lR ∈ C.feasible →
    C.Superior lR lG ∧ ¬ C.Justified lG

theorem C109_3_iff (C : Contract W) : C109_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C109_3; intros; apply Defence.broad_right_not_justified <;> assumption⟩

end A109

section A110

variable {W : World}

def C110_1 (C : Contract W) (I : Institutions C) : Prop :=
  ∀ l : C.Law, C.Justified l → ∀ a : C.Act, MinCascade.WorthAct C I.holder I.toControl a → C.coercive a →
    ∃ o o', ¬ I.toControl.Same (I.holder o) (I.holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a

theorem C110_1_iff (C : Contract W) (I : Institutions C) : C110_1 C I ↔ True :=
  ⟨fun _ => trivial, fun _ _ h a hw hc => (MinCascade.justified_checkedWorth h).2 a hw hc⟩

theorem C110_1_fallback (C : Contract W) (I : Institutions C) (t : ℝ) : ChecksRule C I t :=
  checksRule C I t

def C110_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (H R : Finset W.Being) (lP lT : C.Law) (σ : ℝ),
    (∀ s, ∀ b ∈ H, b ∉ R → C.welfare lP s b = C.welfare lT s b - σ) →
    (∀ s b, (b ∉ H ∨ b ∈ R) → C.welfare lP s b = C.welfare lT s b) → 0 < σ → (∃ b ∈ H, b ∉ R) →
    lT ∈ C.feasible → C.Superior lT lP ∧ ¬ C.Justified lP

theorem C110_2_iff (C : Contract W) [Nonempty C.State] : C110_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C110_2; intros; apply Peace.targeted_sanctions_superior <;> assumption⟩

def C110_2_freeze : Prop := ∀ q ρ t A : ℝ, 0 < q → 0 < A → ρ * t < 1 → q * (ρ * t * A) < q * A

theorem C110_2_freeze_iff : C110_2_freeze ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C110_2_freeze; intros; apply NationalSecurity.freeze_lt_confiscation <;> assumption⟩

def C110_3 (C : Contract W) (holder : C.Office → W.Being) : Prop :=
  ∀ (l l' : C.Law) (R : Checks.Remedy C holder l l'), R.Progressive → R.Worth → C.Superior l' l

theorem C110_3_iff (C : Contract W) (holder : C.Office → W.Being) : C110_3 C holder ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C110_3; intros; apply Peace.listing_review_superior <;> assumption⟩

def C110_3_adv (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ) (p r₀ rₐ : ℝ),
    (∀ b ∈ R.parties, 0 ≤ case b) → 0 ≤ p → r₀ ≤ rₐ →
    (∀ b ∈ R.parties, Courts.mass C R.wrong b = p * (1 - r₀) * case b ∧
      Courts.mass C R.wrong' b = p * (1 - rₐ) * case b) →
    R.burden < p * (rₐ - r₀) * R.stake case → C.Superior l' l

theorem C110_3_adv_iff (C : Contract W) : C110_3_adv C ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C110_3_adv; intros; apply NationalSecurity.advocate_superior <;> assumption⟩

end A110

end Const
end Qual
end Clauses
end Lex
