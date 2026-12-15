import Lex.Clauses.Qual.Const_33
import Lex.OrgansII
import Lex.Regulation

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A80

variable {W : World}

def C80_3 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Chamber C holder l l'), W.actor (holder R.acting) →
    W.actor (holder R.checking) → R.harmMass = R.lostMass → 0 < R.delayMass →
    ¬ C.Superior l' l ∧ ∀ᶠ T in Filter.atTop, C.value T id l' < C.value T id l

theorem C80_3_iff (C : Contract W) (hE : C.EqualBadChance) : C80_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ R ha hc hHL hD => R.equal_stakes_not_superior hE ha hc hHL hD⟩

end A80

section A81

variable {W : World}

def C81 (C : Contract W) : Prop :=
  ∀ (lC lD : C.Law) (R : Organs.NoConfidence C lC lD), (∀ s, R.remove s → R.named s) →
    (∃ s b, R.remove s ∧ 0 < R.vacuum b) → C.Superior lC lD ∧ (lC ∈ C.feasible → ¬ C.Justified lD)

theorem C81_iff (C : Contract W) : C81 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R hr hv => ⟨R.superior hr hv, fun hC => R.not_justified hC hr hv⟩⟩

end A81

section A82

variable {W : World}

def C82_1 (C : Contract W) : Prop :=
  ∀ (lF lA : C.Law) (R : Organs.Succession C lF lA), (∀ b, R.gain b = 0) →
    (∃ s b, C.bad s R.decider ∧ 0 < R.harm b) → C.Superior lF lA

theorem C82_1_iff (C : Contract W) : C82_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R hg hs => R.superior hg hs⟩

def C82_2 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (lP lW : C.Law) (R : Checks.Remedy C holder lP lW),
    (∀ s, C.bad s (holder R.acting) → C.bad s (holder R.checking)) → ¬ C.Superior lW lP

theorem C82_2_iff (C : Contract W) : C82_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ R h => Checks.dependent_warrant_not_superior R h⟩

end A82

section A83

variable {W : World}

def C83_1 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Organs.FormCheck C holder l l'),
    (∀ s, C.bad s (holder R.acting) → ¬ R.defect s) → C.Prefers l l' ∧ ¬ C.Superior l' l

theorem C83_1_iff (C : Contract W) : C83_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ R h => Organs.FormCheck.not_superior R h⟩

end A83

section A84

variable {W : World}

def C84_1 (C : Contract W) : Prop :=
  ∀ (lS lB lD : C.Law) (R : Organs.Delegation C lS lB lD), 0 < R.extra →
    (∃ s b, C.bad s R.agent ∧ 0 < R.k b) → C.Superior lB lD ∧ (lB ∈ C.feasible → ¬ C.Justified lD)

theorem C84_1_iff (C : Contract W) : C84_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ R hx hs => ⟨R.bounded_superior hx hs, fun hB => R.open_not_justified hB hx hs⟩⟩

end A84

section A85

variable {W : World}

def C85_2 (C : Contract W) : Prop :=
  (∀ (Ps : List (C.Law → Prop)) (P : C.Law → Prop) (S : Set C.Law),
    (∀ Q ∈ Ps, ∀ a ∈ S, ∀ b ∈ S, (Q a ↔ Q b)) → MinCascade.undom (Ps ++ [P]) S = MinCascade.step S P) ∧
  (∀ (I : Institutions C) (t : ℝ) (lK lF : C.Law) (b : W.Being) (x : W.Liberty), {l | C.Justified l} = {lK, lF} →
    ¬ C.free lK b x → I.lift lK b x = lF → lF ∈ C.feasible →
    (∀ᶠ T in Filter.atTop, C.value T id lK ≤ C.value T id lF) →
    Contract.WeighedFreedomStrict C I.competent I.lift lF →
    ¬ (Contract.VeiledProtects C lK ∧ ¬ Contract.VeiledProtects C lF) → C.Cascade I t = {lF})

theorem C85_2_iff (C : Contract W) : C85_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun Ps P _ hc => MinCascade.undom_eq_step_of_single Ps P hc,
    fun _ _ _ _ _ _ hJ hx hlift hfeas hu hF h1 =>
    (SettledFamilies.freedom_settles (t := _) hJ hx hlift hfeas hu hF).2 h1⟩⟩

end A85

section A86

variable {W : World}

def C86_5 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l') (case : W.Being → ℝ) (e r p c β : ℝ), R.Progressive →
    (∀ b ∈ R.parties, 0 ≤ case b) → 0 ≤ e → 0 ≤ p → p ≤ 1 → 0 ≤ c → 0 ≤ β → (1 - p) * c ≤ r → r ≤ 1 →
    (∀ b ∈ R.parties, Courts.mass C R.wrong b = OrgansII.rate1 e p c β * case b ∧
      Courts.mass C R.wrong' b = OrgansII.rate2 e r p c β * case b) →
    R.burden < p * (1 - p) * β * R.stake case → l' ∈ C.feasible → ¬ C.Justified l

theorem C86_5_iff (C : Contract W) : C86_5 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R _ _ _ _ _ _ hp hc he hp0 hp1 hc0 hβ hr hr1 h hlt hf =>
    OrgansII.single_pardon_not_justified R hp hc he hp0 hp1 hc0 hβ hr hr1 h hlt hf⟩

def C86_2 (C : Contract W) : Prop :=
  ∀ (l : C.Law) (s : C.State) (h : W.Being) (refuse pardon : C.Action), W.actor h → C.selfish s h →
    C.payoffIf l s h refuse < C.payoffIf l s h pardon → C.act l s h ≠ refuse

theorem C86_2_iff (C : Contract W) : C86_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ hh hs hlt => OrgansII.self_pardon hh hs hlt⟩

def C86_3 : Prop :=
  ∀ θ ρ t f : ℝ, 0 < θ → 0 < t → Transitions.evadeCost 1 θ ρ t f < t

theorem C86_3_iff : C86_3 ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ hθ ht => OrgansII.general_amnesty_unravels hθ ht⟩

end A86

section A87

variable {W : World}

def C87_2 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l') (case : W.Being → ℝ) (p δ : ℝ) (k : ℕ), R.Progressive →
    (∀ b ∈ R.parties, 0 ≤ case b) → 0 ≤ p → p ≤ 1 → 0 ≤ δ →
    (∀ b ∈ R.parties, Courts.mass C R.wrong b = (p - OrgansII.caught p δ k) * case b ∧
      Courts.mass C R.wrong' b = (p - OrgansII.caught p δ (k + 1)) * case b) →
    R.burden < p * p ^ k * (1 - p) * δ * R.stake case → C.Superior l' l

theorem C87_2_iff (C : Contract W) : C87_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R _ _ _ k hp hc hp0 hp1 hδ h hlt =>
    OrgansII.minority_right_superior R hp hc k hp0 hp1 hδ h hlt⟩

end A87

section A88

variable {W : World}

def C88_6_rec (C : Contract W) : Prop :=
  ∀ l l' : C.Law, FeaturesConst3.RecordDuty C l l' → C.Superior l' l

theorem C88_6_rec_iff (C : Contract W) : C88_6_rec C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ h => h.superior⟩

end A88

section A89

variable {W : World}

def C89_1 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l') (case : W.Being → ℝ) (p β e : ℝ), R.Progressive →
    (∀ b ∈ R.parties, 0 ≤ case b) → p < 1 → 0 < β → e < 1 →
    (∀ b ∈ R.parties, Courts.mass C R.wrong b = Courts.finalErr (p + (1 - p) * β) e * case b ∧
      Courts.mass C R.wrong' b = Courts.finalErr p e * case b) →
    R.burden < (Courts.finalErr (p + (1 - p) * β) e - Courts.finalErr p e) * R.stake case → C.Superior l' l

theorem C89_1_iff (C : Contract W) : C89_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R _ _ _ _ hp hc hp1 hβ he1 h hlt =>
    Regulation.separation_superior R hp hc hp1 hβ he1 h hlt⟩

end A89

section A90

variable {W : World}

def C90_2 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l') (case : W.Being → ℝ) (E E' : ℝ), 0 ≤ R.stake case →
    (∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b) →
    E ≤ E' → 0 < R.burden → ¬ C.Superior l' l

theorem C90_2_iff (C : Contract W) : C90_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R _ _ _ hc h hE hcost => Regulation.discretionary_inaction_not_superior R hc h hE hcost⟩

end A90

end Const
end Qual
end Clauses
end Lex
