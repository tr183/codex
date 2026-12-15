import Lex.WarLaw
import Lex.AIGovernance
import Lex.Defences
import Lex.Policing
import Lex.Rectification
import Lex.SettledFamilies

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Intl

open Contract

section I52

variable {W : World}

def I52_2 (C : Contract W) : Prop :=
  ∀ (lU lR : C.Law) (d : C.State → W.Being → ℝ), Spares C lU lR d → lR ∈ C.feasible →
    C.Superior lR lU ∧ ¬ C.Justified lU

theorem I52_2_iff (C : Contract W) : I52_2 C ↔ True :=
  iff_true_intro fun _ _ _ h hR => WarLaw.restraint_superior h hR

end I52

section I54

variable {W : World}

def I54_2 (C : Contract W) : Prop :=
  ∀ (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ),
    Contract.Exception C lS lR o G A hon → ∀ lo hi : ℝ, Contract.Banded C lS lR lo hi → lo < hi →
    ∀ q e S D : ℝ, Contract.honestTotal C o hon ≤ (Contract.mass C - Contract.pBad C o) * PersonalRights.useGain q e S D →
      0 ≤ PersonalRights.useGain q e S D → 0 < A →
      PersonalRights.tortureBound q e S D A < Contract.pBad C o / Contract.mass C → C.Superior lR lS

theorem I54_2_iff (C : Contract W) : I54_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hE _ _ hB hlh _ _ _ _ hrel hu hA hp =>
    WarLaw.prisoner_torture_rule hE hB hlh hrel hu hA hp

def I54_3 (C : Contract W) : Prop :=
  ∀ (lS lCt : C.Law) (b : W.Being), (∀ s c, c ≠ b → C.welfare lS s c ≤ C.welfare lCt s c) →
    (∀ s, C.welfare lS s b ≤ C.welfare lCt s b) → (∃ s, C.welfare lS s b < C.welfare lCt s b) →
    C.Superior lCt lS

theorem I54_3_iff (C : Contract W) : I54_3 C ↔ True :=
  iff_true_intro fun _ _ _ ho hb hlt => AIGovernance.control_beats_suspension ho hb hlt

def I54_6 (C : Contract W) : Prop :=
  ∀ (L : Ledger C) (l lX : C.Law), l ∈ C.feasible → C.act l = C.act lX →
    (∀ s b, L.burden l s b ≤ L.burden lX s b) → (∀ s b, L.receipt lX s b ≤ L.receipt l s b) →
    (∃ s b, L.burden l s b < L.burden lX s b) → ¬ C.Justified lX

theorem I54_6_iff (C : Contract W) : I54_6 C ↔ True :=
  iff_true_intro fun L _ _ hl hact hb hr hlt => Defences.idle_burden_not_justified L hl hact hb hr hlt

end I54

section I56

variable {W : World}

def I56_3 (C : Contract W) : Prop :=
  ∀ (K : Type) [DecidableEq K] (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity)) (l : C.Law)
    (s : C.State) (κ : ℝ), (∀ c, Contract.ctrlPower C ctrl H l s .force c ≤ κ) →
    ∀ h ∈ H, C.power l s .force h ≤ κ

theorem I56_3_iff (C : Contract W) : I56_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hcap => Policing.fleet_capped hcap

end I56

section I57

variable {W : World}

def I57_2 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law), C.Justified l → l' ∈ C.feasible → (∀ s b, C.welfare l' s b = C.welfare l s b) →
    C.Justified l'

theorem I57_2_iff (C : Contract W) : I57_2 C ↔ True :=
  iff_true_intro fun _ _ hl hf h => WarLaw.same_effects_same_verdict hl hf h

end I57

def I58_1 : Prop :=
  ∀ g k : ℝ, 0 < g → 0 < International.attackGain 0 g k

theorem I58_1_iff : I58_1 ↔ True :=
  iff_true_intro fun _ _ hg => WarLaw.captured_court_undeters hg

def I59_2 : Prop :=
  ∀ a πN πI cN cI g k : ℝ, 0 ≤ a → πI ≤ πN → cN ≤ cI → 0 ≤ g + k → International.attackGain πI g k ≤ 0 →
    πI ≤ WarLaw.compChance a πN πI ∧ WarLaw.compCost a cN cI ≤ cI ∧
      International.attackGain (WarLaw.compChance a πN πI) g k ≤ 0

theorem I59_2_iff : I59_2 ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ ha h hc hgk hd =>
    ⟨WarLaw.complementarity_deters ha h, WarLaw.complementarity_cheaper ha hc,
      WarLaw.complementarity_keeps_deterrence ha h hgk hd⟩

section I83

variable {W : World}

def I83_1 (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (lC lU : C.Law) (a : C.Act),
    stepFreedom C I {l | C.Justified l} = {lC, lU} → CheckedC C I.holder I.toControl lC → C.coercive a →
    (∀ o o', o ∈ C.needs lU a → o' ∈ C.needs lU a → I.toControl.Same (I.holder o) (I.holder o')) →
    C.Cascade I t = {lC}

theorem I83_1_iff (C : Contract W) : I83_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h2 hC ha hU => SettledFamilies.checks_settle_unilateral h2 hC ha hU

end I83

def I83_3 : Prop :=
  (∀ r p : ℝ, 0 < r → ¬ Rectification.Discloses 0 r p 0) ∧
    ∀ sD r p S : ℝ, 0 ≤ sD → sD + r ≤ p * S → 0 < sD + r → Rectification.Discloses sD r p S

theorem I83_3_iff : I83_3 ↔ True :=
  iff_true_intro ⟨fun _ _ hr => Rectification.blanket_no_disclosure hr,
    fun _ _ _ _ hsD h hpos => (Rectification.conditional_discloses hsD h hpos).1⟩

end Intl
end Qual
end Clauses
end Lex
