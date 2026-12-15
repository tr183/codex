import Lex.International
import Lex.ChecksOrder
import Lex.Peace
import Lex.IntlGaps
import Lex.Defence
import Lex.Treaties
import Lex.SettledFamilies
import Lex.AIGovernance

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Intl

open Classical

section I5

variable {W : World}

def I5_1 (C : Contract W) : Prop :=
  ∀ (lW lP : C.Law) (d : C.State → W.Being → ℝ), International.War C lW lP d → lP ∈ C.feasible → ¬ C.Justified lW

theorem I5_1_iff (C : Contract W) : I5_1 C ↔ True :=
  iff_true_intro fun _ _ _ h hP => International.War.not_justified h hP

def I5_2 (C : Contract W) : Prop :=
  (∀ p cA cB : ℝ, 0 < cA + cB → ∃ x, p - cA < x ∧ x < p + cB) ∧
    ∀ (l : C.Law) (t : C.Task) (A B : C.Level) (a b : W.Being), C.Subsidiary l → a ∈ C.affected t →
      a ∉ C.scope B → b ∈ C.affected t → b ∉ C.scope A →
      C.assigned l t ≠ A ∧ C.assigned l t ≠ B ∧ C.affected t ⊆ C.scope (C.assigned l t) ∧
        ∀ j, C.smaller j (C.assigned l t) → ¬ C.able j t

theorem I5_2_iff (C : Contract W) : I5_2 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ h => International.bargaining_range_nonempty h,
    fun _ _ _ _ _ _ hS ha haB hb hbA => ChecksOrder.dispute_level hS ha haB hb hbA⟩

def I5_3 : Prop :=
  ∀ (ι σ : Type) (g : ι → σ → ℝ) (M π k : ℝ), (∀ i s, g i s ≤ M) → π ≤ 1 → International.attackGain π M k ≤ 0 →
    ∀ i s, International.attackGain π (g i s) k ≤ 0

theorem I5_3_iff : I5_3 ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hM hπ hd i s => International.deters_all hM hπ hd i s

def I5_4 (C : Contract W) : Prop :=
  ∀ (lN lS : C.Law) (w V c : W.Being → ℝ), International.Security C lN lS w V c →
    (∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lN s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) → C.Superior lS lN

theorem I5_4_iff (C : Contract W) : I5_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hs => International.Security.superior h hs

def I5_5 (C : Contract W) : Prop :=
  ∀ (κ : Domain → ℝ) (l : C.Law), C.Deconcentrated κ l → ∀ (s : C.State) (e : W.Entity),
    C.power l s .force (.inr e) ≤ κ .force

theorem I5_5_iff (C : Contract W) : I5_5 C ↔ True :=
  iff_true_intro fun _ _ h s e => International.force_cap_governments h s e

end I5

section I16

variable {W : World}

def I16_1 (C : Contract W) : Prop :=
  (∀ q aR H : ℝ, 0 ≤ q → q ≤ 1 → aR ≤ 0 → 0 ≤ H → Peace.ivalue q aR H ≤ 0) ∧
    ∀ (i t : W.Being) (lU lB : C.Law), Contract.Harms C i t lU lB → W.actor i → lB ∈ C.feasible →
      C.Superior lB lU ∧ ¬ C.Justified lU

theorem I16_1_iff (C : Contract W) : I16_1 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ hq0 hq1 hR hH => Peace.nonintervention_default hq0 hq1 hR hH,
    fun _ _ _ _ h hi hB => Peace.unilateral_not_justified h hi hB⟩

def I16_2 (C : Contract W) : Prop :=
  (∀ p aR H : ℝ, 0 < p → p < 1 / 2 → 0 < aR + H → Peace.ivalue p aR H < Peace.ivalue (Majority.maj3 p) aR H) ∧
    (∀ p aR H : ℝ, 0 < p → p < 1 → (Peace.ivalue p aR H < Peace.concur2 p aR H ↔ aR < H)) ∧
    ∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l'),
      holder R.checking = holder R.acting → ¬ C.Superior l' l

theorem I16_2_iff (C : Contract W) : I16_2 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ h0 h1 h => Peace.body_beats_unilateral h0 h1 h,
    fun _ _ _ h0 h1 => Peace.veto_iff h0 h1,
    fun _ _ _ R h => Peace.same_control_adds_nothing R h⟩

def I16_3 (C : Contract W) : Prop :=
  ∀ (g t : W.Being) (lN lB : C.Law), Contract.Harms C g t lN lB → W.actor g → lB ∈ C.feasible →
    C.Superior lB lN ∧ ¬ C.Justified lN

theorem I16_3_iff (C : Contract W) : I16_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hg hB => Peace.atrocity_not_tolerated h hg hB

def I16_4 (C : Contract W) : Prop :=
  ∀ (i t : W.Being) (lU lB : C.Law), Contract.Harms C i t lU lB → W.actor i → lB ∈ C.feasible → ¬ C.Justified lU

theorem I16_4_iff (C : Contract W) : I16_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hi hB => (Peace.unilateral_not_justified h hi hB).2

end I16

section I17

variable {W : World}

def I17_1 (C : Contract W) : Prop :=
  (∀ (lN lD : C.Law) (att vic : C.State → W.Being), Contract.PairShift C lN lD att vic → lD ∈ C.feasible →
      C.Superior lD lN ∧ ¬ C.Justified lN) ∧
    ∀ (k t : W.Being) (lX lD : C.Law), Contract.Harms C k t lX lD → W.actor k → lD ∈ C.feasible →
      C.Superior lD lX ∧ ¬ C.Justified lX

theorem I17_1_iff (C : Contract W) : I17_1 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ h hD => Peace.polity_defence_superior h hD,
    fun _ _ _ _ h hk hD => Peace.excess_force_not_justified h hk hD⟩

def I17_2j : Prop :=
  ∀ d h g : ℝ, 0 ≤ d → 0 < h → 0 < g →
    Defences.reasonableLiab d h 1 = 0 ∧ 0 < g - Defences.reasonableLiab d h 1

theorem I17_2j_iff : I17_2j ↔ True :=
  iff_true_intro fun _ _ _ hd hh hg => Peace.pretext_claim hd hh hg

def I17_3 (C : Contract W) : Prop :=
  ∀ (lW lP : C.Law) (d : C.State → W.Being → ℝ), International.War C lW lP d → lP ∈ C.feasible → ¬ C.Justified lW

theorem I17_3_iff (C : Contract W) : I17_3 C ↔ True :=
  iff_true_intro fun _ _ _ h hP => Peace.preventive_war_not_justified h hP

def I17_4 (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (lC lU : C.Law) (a : C.Act),
    Contract.stepFreedom C I {l | C.Justified l} = {lC, lU} → Contract.CheckedC C I.holder I.toControl lC →
    C.coercive a → (∀ o o', o ∈ C.needs lU a → o' ∈ C.needs lU a → I.toControl.Same (I.holder o) (I.holder o')) →
    C.Cascade I t = {lC}

theorem I17_4_iff (C : Contract W) : I17_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h2 hC ha hU => SettledFamilies.checks_settle_unilateral h2 hC ha hU

def I17_6h (C : Contract W) : Prop :=
  ∀ (lF lH : C.Law), lH ∈ C.feasible → (∀ s b, C.welfare lF s b ≤ C.welfare lH s b) →
    (∃ s b, C.welfare lF s b < C.welfare lH s b) → ¬ C.Justified lF

theorem I17_6h_iff (C : Contract W) : I17_6h C ↔ True :=
  iff_true_intro fun _ _ hf hle hlt => IntlGaps.host_action_preferred hf hle hlt

end I17

section I18

variable {W : World}

def I18_1 (C : Contract W) : Prop :=
  ∀ (lN lS : C.Law) (w V c : W.Being → ℝ), International.Security C lN lS w V c →
    (∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lN s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) → C.Superior lS lN

theorem I18_1_iff (C : Contract W) : I18_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hs => Peace.remedy_superior h hs

def I18_2 : Prop :=
  ∀ δ p0 p1 cB : ℝ, δ ≤ 1 → 0 ≤ p1 → p1 - p0 ≤ cB → ¬ (1 - δ * p1 < 1 - p0 - cB)

theorem I18_2_iff : I18_2 ↔ True :=
  iff_true_intro fun _ _ _ _ hδ1 hp1 hslow => Peace.slow_shift_no_war hδ1 hp1 hslow

def I18_3 : Prop := ∀ δ p0 cB : ℝ, δ ≤ 1 → 0 ≤ p0 → 0 ≤ cB → ¬ (1 - δ * p0 < 1 - p0 - cB)

theorem I18_3_iff : I18_3 ↔ True :=
  iff_true_intro fun _ _ _ hδ1 hp0 hc => Peace.guarantee_no_war hδ1 hp0 hc

end I18

section I19

variable {W : World}

def I19_1 (C : Contract W) : Prop :=
  ∀ (lN lS : C.Law) (w V c : W.Being → ℝ), International.Security C lN lS w V c →
    (∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lN s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) → C.Superior lS lN

theorem I19_1_iff (C : Contract W) : I19_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hs => Peace.pooled_security_superior h hs

def I19_2 (C : Contract W) : Prop :=
  (∀ (κ : Domain → ℝ) (l : C.Law), C.Deconcentrated κ l → ∀ F : ℝ, κ .force < F →
      ∀ (s : C.State) (x : W.Being ⊕ W.Entity), C.power l s .force x < F) ∧
    ∀ p : ℝ, 0 < p → p < 1 / 2 → Majority.maj3 p < p

theorem I19_2_iff (C : Contract W) : I19_2 C ↔ True :=
  iff_true_intro ⟨fun _ _ h _ hF s x => Peace.single_cannot h hF s x, fun _ h0 h1 => Majority.maj3_lt h0 h1⟩

def I19_3 : Prop :=
  (∀ (ι : Type) [DecidableEq ι] (S : Finset ι) (π : ι → ℝ), (∀ i ∈ S, 0 ≤ π i) → (∀ i ∈ S, π i ≤ 1) →
      ∀ j ∈ S, ∀ k g k' : ℝ, k ≤ 1 → 0 < g + k' → π j < g / (g + k') →
      0 < International.attackGain (k * ∏ i ∈ S, π i) g k') ∧
    ∀ (ι : Type) (S : Finset ι) (π : ι → ℝ), (∀ i ∈ S, 0 ≤ π i) → (∀ i ∈ S, π i ≤ 1) → ∀ p : ℝ, 0 < p →
      p < 1 / 2 → (1 - Majority.maj3 p) * ∏ i ∈ S, π i ≤ 1 - Majority.maj3 p

theorem I19_3_iff : I19_3 ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ h0 h1 _ hj _ _ _ hk1 hgk hw => Defence.national_vetoes_undeter h0 h1 hj hk1 hgk hw,
    fun _ _ _ h0 h1 _ hp0 hp1 => Defence.accession_more_credible h0 h1 hp0 hp1⟩

def I19_4 (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (lC lU : C.Law), Contract.stepFreedom C I {l | C.Justified l} = {lC, lU} →
    Contract.CheckedC C I.holder I.toControl lC → ¬ Contract.CheckedC C I.holder I.toControl lU →
    C.Cascade I t = {lC}

theorem I19_4_iff (C : Contract W) : I19_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ h2 hC hU => SettledFamilies.checks_settles h2 hC hU

end I19

section I20

variable {W : World}

def I20_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (H R : Finset W.Being) (lP lT : C.Law) (σ : ℝ), (∀ s, ∀ b ∈ H, b ∉ R → C.welfare lP s b = C.welfare lT s b - σ) →
    (∀ s b, (b ∉ H ∨ b ∈ R) → C.welfare lP s b = C.welfare lT s b) → 0 < σ → (∃ b ∈ H, b ∉ R) →
    lT ∈ C.feasible → C.Superior lT lP ∧ ¬ C.Justified lP

theorem I20_1_iff (C : Contract W) [Nonempty C.State] : I20_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hP hsame hσ hne hlT => Peace.targeted_sanctions_superior hP hsame hσ hne hlT

def I20_2s (C : Contract W) : Prop :=
  ∀ (lP lT : C.Law) (s : C.State) (b : W.Being), lT ∈ C.feasible → C.suffering lT s b < C.suffering lP s b →
    ¬ C.consents lP s b → C.expWelfare lP b < C.expWelfare lT b →
    (∀ b', Contract.expSuffering C lT b' < Contract.expSuffering C lP b) → ¬ C.ProtectsExAnte lP

theorem I20_2s_iff (C : Contract W) : I20_2s C ↔ True :=
  iff_true_intro fun _ _ _ _ hT hless hnc hexp hno => Peace.comprehensive_fails_step0 hT hless hnc hexp hno

def I20_3 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l'), R.Progressive → R.Worth →
    C.Superior l' l

theorem I20_3_iff (C : Contract W) : I20_3 C ↔ True :=
  iff_true_intro fun _ _ _ R hp hw => Peace.listing_review_superior R hp hw

def I20_4 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lX lK : C.Law), Contract.Harms C k t lX lK → W.actor k → lK ∈ C.feasible →
    C.Superior lK lX ∧ ¬ C.Justified lX

theorem I20_4_iff (C : Contract W) : I20_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hk hlK => Treaties.countermeasure_excess h hk hlK

end I20

section I21

variable {W : World}

def I21_2 (π g k : ℝ) : Prop := International.attackGain π g k ≤ 0

theorem I21_2_iff {π g k : ℝ} (hgk : 0 < g + k) : I21_2 π g k ↔ g / (g + k) ≤ π :=
  AIGovernance.treaty_enforced_iff hgk

def I21_3 (C : Contract W) : Prop :=
  ∀ (x y : W.Being), W.actor x → W.actor y → ∀ (lx ly : C.Law) (g H : ℝ),
    (∀ s b, C.welfare lx s b = if C.bad s x then g - H else g) →
    (∀ s b, C.welfare ly s b = if C.bad s y then g - H else g) → ¬ C.Superior lx ly ∧ ¬ C.Superior ly lx

theorem I21_3_iff (C : Contract W) (hE : C.EqualBadChance) : I21_3 C ↔ True :=
  iff_true_intro fun _ _ hx hy _ _ _ _ hlx hly => AIGovernance.ai_control_alike hE hx hy hlx hly

end I21

section I22

variable {W : World}

def I22_1 (C : Contract W) : Prop :=
  ∀ (Z Z' : Catastrophe.Hazard C) (lU lV lP : C.Law) (gU gV w z Q ρ : ℝ) (ε : ℕ → ℝ) (n₀ : ℕ),
    AIGovernance.Unverified Z ε ρ n₀ → Contract.Continues C → LongRun.Leaky Z lU gU w → LongRun.Leaky Z' lV gV w →
    LongRun.Sure C lP z → w ≤ gU → w < gV → (∀ n, Z'.q n ≤ Q) → Q < 1 → w < z →
    (lV ∈ C.feasible ∨ lP ∈ C.feasible) → ¬ C.Justified lU

theorem I22_1_iff (C : Contract W) : I22_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ _ _ _ hU hF hVU hVV hP hwU hwV hQ hQ1 hwz hf =>
    AIGovernance.unverified_not_justified hU hF hVU hVV hP hwU hwV hQ hQ1 hwz hf

end I22

end Intl
end Qual
end Clauses
end Lex
