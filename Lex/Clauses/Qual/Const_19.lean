import Lex.Majority
import Lex.Elections
import Lex.DerivedConstCourts
import Lex.TraitThreshold
import Lex.PureMathII
import Lex.Arrow
import Lex.WeightedVoting
import Lex.Organs
import Lex.ConstPremises
import Lex.Representation
import Lex.WeightedSupermajority

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A51

def C51_1 {V : Type} [Fintype V] (w : V → ℝ) (D : Majority.Rule V) : Prop :=
  D = Majority.wmajority w

theorem C51_1_iff {V : Type} [Fintype V] (w : V → ℝ) (D : Majority.Rule V) :
    C51_1 w D ↔ (Majority.ByStanding w D ∧ Majority.Neutral D ∧ Majority.StandingResponsive w D) :=
  (Majority.weighted_may w).symm

def C51_3 {V : Type} [Fintype V] (w : V → ℝ) (x : Majority.Profile V) : Prop :=
  Majority.wmajority w x = 0

theorem C51_3_iff {V : Type} [Fintype V] (w : V → ℝ) (x : Majority.Profile V) :
    C51_3 w x ↔ Majority.standingFor w x = Majority.standingAgainst w x :=
  Majority.wmajority_eq_zero_iff w x

def C51_4 {W : World} (C : Contract W) (I : Institutions C) (t : ℝ) : Prop :=
  ∀ l ∈ Contract.Cascade C I t, C.Justified l

theorem C51_4_iff {W : World} (C : Contract W) (I : Institutions C) (t : ℝ) : C51_4 C I t ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => Contract.cascade_justified h⟩

end A51

section A52

variable {W : World}

def C52_1 : Prop :=
  ∀ (μ : Finset (Fin 3) → ℝ), (∀ S, 0 ≤ μ S) → 0 < μ {1, 2} → ∀ φ : ℝ → ℝ, φ 0 < φ 1 →
    Majority.veilValue Elections.w3 μ φ (Majority.majorityOn Elections.w3 {0}) <
      Majority.veilValue Elections.w3 μ φ (Majority.majorityOn Elections.w3 univ)

theorem C52_1_iff : C52_1 ↔ True :=
  ⟨fun _ => trivial, fun _ _ hμ hS _ h01 => Elections.exclusion_worse hμ hS h01⟩

def C52_2 (C : Contract W) : Prop :=
  ∀ (lAge lTest lHyb : C.Law) (X : Elections.Proxy C lAge lTest),
    (∀ s b, C.welfare lTest s b + X.c b - min (X.c b) (X.m b) ≤ C.welfare lHyb s b) →
    ¬ C.Superior lAge lHyb ∧ ¬ C.Superior lTest lHyb

theorem C52_2_iff (C : Contract W) : C52_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ X hH => DerivedConstCourts.hybrid_not_beaten X hH⟩

def C52_3 : Prop :=
  ∀ (μ : Finset (Fin 4) → ℝ), (∀ S, 0 ≤ μ S) → 0 < μ {0, 1} → ∀ φ : ℝ → ℝ, φ 0 < φ 1 →
    Majority.veilValue Elections.w4 μ φ (Majority.majorityOn Elections.one4 {1, 2, 3}) <
      Majority.veilValue Elections.w4 μ φ (Majority.majorityOn Elections.w4 {0, 1, 2})

theorem C52_3_iff : C52_3 ↔ True :=
  ⟨fun _ => trivial, fun _ _ hμ hS _ h01 => Elections.membership_worse hμ hS h01⟩

def C52_3_cyber (C : Contract W) : Prop :=
  ∀ (G : Cyberspace.Geography W) (pol : G.Site → G.Polity) (k t : W.Being) (lU lH : C.Law) (jU : G.Polity)
    (x : G.Site) (lvl : G.Polity → C.Level) (task : C.Task) (E : Finset W.Being) (j : G.Polity),
    G.Partition pol → (∀ y ∈ G.hw k, pol y ≠ jU) → x ∈ G.hw k → Contract.HarmInBadHands C lU lH k t →
    lH ∈ C.feasible → Cyberspace.Reach C G lvl → (G.terr j).Nonempty →
    ¬ C.Justified lU ∧ (k ∈ Contract.electorate C task (lvl j) E ↔
      k ∈ E ∧ k ∈ C.affected task ∧ (∃ y ∈ G.hw k, pol y = j) ∧ W.party k)

theorem C52_3_cyber_iff (C : Contract W) : C52_3_cyber C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ _ task E _ hP hjU hx harm hf hR hjt =>
    DerivedConstCourts.distributed_vote hP hjU hx harm hf hR task E hjt⟩

end A52

section A53

variable {W : World}

def C53 (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (S : Set C.Law) (lB lT : C.Law), lB ∈ Contract.stepChecks C I S →
    Contract.EqualRightsAmong C (Contract.Alike C lB) lB →
    ¬ Contract.EqualRightsAmong C (Contract.Alike C lT) lT →
    lB ∈ Contract.stepRights C I S ∧ lT ∉ Contract.stepRights C I S

theorem C53_iff (C : Contract W) : C53 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ hB hBeq hTeq => TraitThreshold.step4_keeps_blind hB hBeq hTeq⟩

end A53

section A54

def C54_1 : Prop :=
  ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (pick : τ), (∀ σ : Equiv.Perm τ, σ pick = pick) →
    ∀ l l' : τ, l ≠ l' → False

theorem C54_1_iff : C54_1 ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ hfix _ _ hne => DerivedConstCourts.final_tie_no_pick hfix hne⟩

def C54_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w x : ι → ℝ) (i : ι) (q : ℝ) (u : ℝ → ℝ) (a b a' b' : ℝ),
    (∀ j, 0 ≤ w j) → PureMathII.SinglePeaked u (x i) → PureMathII.IsLo w x a → PureMathII.IsHi w x b →
    PureMathII.IsLo w (Function.update x i q) a' → PureMathII.IsHi w (Function.update x i q) b' →
    (u a' + u b') / 2 ≤ (u a + u b) / 2

theorem C54_2_iff : C54_2 ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ _ hw hu ha hb ha' hb' =>
    PureMathII.endpoint_draw_strategyProof hw hu ha hb ha' hb'⟩

end A54

section A55

def C55_3 : Prop :=
  ∀ (ι α : Type) [Fintype ι] [DecidableEq ι], (∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) → ∀ f : Arrow.SCF ι α,
    Arrow.Onto f → Arrow.StrategyProof f → ∃ d, Arrow.ChoiceDictator f d

theorem C55_3_iff : C55_3 ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ h3 f hon hf => Arrow.gibbard_satterthwaite h3 f hon hf⟩

end A55

section A56

def C56_2 : Prop :=
  ∀ (ι α : Type) [Fintype ι] [LinearOrder α] (w : ι → ℝ) (P : WeightedVoting.Profile ι α) (pk : ι → α) (m : α),
    (∀ i, 0 ≤ w i) → (∀ i, WeightedVoting.SinglePeaked (P i) (pk i)) → WeightedVoting.IsWMedian w pk m →
    ∀ x, ¬ WeightedVoting.WMaj w P x m

theorem C56_2_iff : C56_2 ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ hw hsp hm x => WeightedVoting.wmedian_unbeaten hw hsp hm x⟩

end A56

section A57

def C57_1 : Prop :=
  ∀ (ι α β : Type) [Fintype ι] [LinearOrder α] [LinearOrder β] (w : ι → ℝ)
    (P : WeightedVoting.Profile ι (α × β)) (P1 : WeightedVoting.Profile ι α) (P2 : WeightedVoting.Profile ι β)
    (pk1 : ι → α) (pk2 : ι → β) (m1 : α) (m2 : β), (∀ i, 0 ≤ w i) → (∀ i, Organs.Separable (P i) (P1 i) (P2 i)) →
    (∀ i, WeightedVoting.SinglePeaked (P1 i) (pk1 i)) → (∀ i, WeightedVoting.SinglePeaked (P2 i) (pk2 i)) →
    WeightedVoting.IsWMedian w pk1 m1 → WeightedVoting.IsWMedian w pk2 m2 →
    (∀ x, ¬ WeightedVoting.WMaj w P (x, m2) (m1, m2)) ∧ ∀ y, ¬ WeightedVoting.WMaj w P (m1, y) (m1, m2)

theorem C57_1_iff : C57_1 ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw hs hsp1 hsp2 hm1 hm2 =>
    Organs.sie_unbeaten hw hs hsp1 hsp2 hm1 hm2⟩

end A57

section A58

variable {W : World}

def C58_1 (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) (task : C.Task) (j : C.Level) (E : Finset W.Being)
    (l l' : C.Law), l' ∈ C.feasible → (∀ R ∈ rules, l' ∈ R) → C.ParetoBetter l' l →
    l ∉ Contract.DecisionL C I t rules task j E

theorem C58_1_iff (C : Contract W) : C58_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ hl' hR hpb => Contract.not_mem_decisionL_of_better hl' hR hpb⟩

def C58_2 (C : Contract W) : Prop :=
  ∀ (lB lM : C.Law) (M : ConstPremises.VoteMarket C lB lM) (m : ℝ), lB ∈ C.feasible →
    Contract.Regressive C lM lB m → M.G < M.voters.card * M.h → (∃ s, M.buys s) → ¬ C.Justified lM

theorem C58_2_iff (C : Contract W) : C58_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ M _ hB hR hloss hbuy => M.market_not_justified hB hR hloss hbuy⟩

end A58

section A59

variable {W : World}

def C59_1 (W : World) : Prop :=
  ∀ (vote : W.Right) (b : W.Being), ¬ W.capable b vote → ¬ Representation.Voter W vote b

theorem C59_1_iff (W : World) : C59_1 W ↔ True :=
  ⟨fun _ => trivial, fun _ vote _ hb => Representation.incapable_not_voter vote hb⟩

def C59_3 (C : Contract W) : Prop :=
  ∀ (P : W.Being → Prop) (τ : W.Being) (p : Representation.Params) (lM lF lV lW lK : C.Law), W.actor τ →
    (∃ b, P b) → (∃ b, ¬ P b) → p.v < p.w → Representation.Implements C P τ p .majority lM →
    Representation.Implements C P τ p .floor lF → Representation.Implements C P τ p .veto lV →
    Representation.Implements C P τ p .weighted lW → Representation.Implements C P τ p .checkedVeto lK →
    (∀ᶠ T in Filter.atTop, p.g * Representation.wIn C P T ≤ p.L * Representation.wOut C P T) →
    C.Superior lK lV ∧ C.Superior lV lW ∧ C.Superior lF lM ∧ C.Superior lK lM ∧ C.Superior lF lK ∧
      C.Superior lF lV

theorem C59_3_iff (C : Contract W) : C59_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ hτ hP hQ hw hM hF hV hW hK hcond =>
    Representation.guardians_ranked hτ hP hQ hw hM hF hV hW hK hcond⟩

def C59_4 (C : Contract W) : Prop :=
  ∀ (P : W.Being → Prop) (τ : W.Being) (p : Representation.Params) (lV lK : C.Law), W.actor τ → (∃ b, P b) →
    Representation.Implements C P τ p .veto lV → Representation.Implements C P τ p .checkedVeto lK →
    C.Superior lK lV

theorem C59_4_iff (C : Contract W) : C59_4 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ hτ hP hV hK => Representation.checked_beats_veto hτ hP hV hK⟩

def C59_4_review (C : Contract W) : Prop :=
  ∀ (P : W.Being → Prop) (τ : W.Being) (err : C.State → Prop) (p : Representation.Params) (lV lR : C.Law)
    (e V : ℝ) (T : ℕ), Representation.Implements C P τ p .veto lV → Representation.ReviewedShape C P τ err p lR →
    Representation.evWeight C (fun s => C.bad s τ ∧ ¬ err s) = (1 - e) * Representation.trusteeBad C τ →
    Representation.evWeight C (fun s => ¬ C.bad s τ ∧ err s) = e * Representation.trusteeGood C τ →
    p.G * Representation.wIn C P T = V → p.L * Representation.wOut C P T - p.g * Representation.wIn C P T = V →
    0 < V → (C.value T id lV < C.value T id lR ↔ e * Contract.mass C < Representation.trusteeBad C τ)

theorem C59_4_review_iff (C : Contract W) : C59_4_review C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ T hV hR hB hG hsG hsL hV0 =>
    Representation.review_util_iff hV hR T hB hG hsG hsL hV0⟩

def C59_5 (C : Contract W) : Prop :=
  ∀ (P : W.Being → Prop) (τ : W.Being) (p : Representation.Params) (lM lW : C.Law), p.w < p.v →
    Representation.Implements C P τ p .majority lM → Representation.Implements C P τ p .weighted lW →
    ∀ s b, C.welfare lW s b = C.welfare lM s b

theorem C59_5_iff (C : Contract W) : C59_5 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ hw hM hW => Representation.light_is_majority hw hM hW⟩

end A59

section A60

variable {W : World}

def C60_5 (C : Contract W) : Prop :=
  ∀ (Q : WeightedSupermajority.WVote C), Q.F₂ = 0 → 0 ≤ Q.a → 0 < Q.b → Q.b ≤ Q.F₁ → Q.b * Q.tot < Q.m * Q.F₁ →
    ∀ θ₀ : ℝ, (∀ s, ¬ Q.pass θ₀ s) → Q.law θ₀ ∈ C.feasible → ∀ θ : ℝ, C.Justified (Q.law θ) →
      ∀ s, ¬ Q.pass θ s

theorem C60_5_iff (C : Contract W) : C60_5 C ↔ True :=
  ⟨fun _ => trivial, fun _ Q hF₂ ha hb hbF hharm _ hnever hfeas _ hJ s =>
    Q.unamendable hF₂ ha hb hbF hharm hnever hfeas hJ s⟩

def C60_6 (C : Contract W) : Prop :=
  ∀ (Q : WeightedSupermajority.WVote C), Q.F₁ = 0 → 0 < Q.a → 0 ≤ Q.b → Q.a ≤ Q.F₂ → Q.a * Q.tot < Q.m * Q.F₂ →
    ∀ θ₁ : ℝ, (∀ s, Q.pass θ₁ s) → Q.law θ₁ ∈ C.feasible → ∀ θ : ℝ, C.Justified (Q.law θ) → ∀ s, Q.pass θ s

theorem C60_6_iff (C : Contract W) : C60_6 C ↔ True :=
  ⟨fun _ => trivial, fun _ Q hF₁ ha hb haG hharm _ halways hfeas _ hJ s =>
    Q.duty_to_act hF₁ ha hb haG hharm halways hfeas hJ s⟩

end A60

end Const
end Qual
end Clauses
end Lex
