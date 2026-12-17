import Lex.Clauses.Qual.Const_31
import Lex.MinCascade
import Lex.Clauses.Qual.FeaturesConst
import Lex.Interpretation
import Lex.Checks

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A65

variable {W : World}

def C65_1 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l') (case : W.Being → ℝ) (e₀ β p : ℝ), R.Progressive →
    (∀ b ∈ R.parties, 0 ≤ case b) → 0 ≤ p → p ≤ 1 → 0 ≤ β → e₀ ≤ 1 →
    (∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + p * β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = (e₀ + p ^ 2 * β * (1 - e₀)) * case b) →
    R.burden < p * (1 - p) * β * (1 - e₀) * R.stake case → C.Superior l' l

theorem C65_1_iff (C : Contract W) : C65_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R _ _ _ _ hp hc hp0 hp1 hβ he₀ h hlt =>
    Interpretation.lexSuperior_superior R hp hc hp0 hp1 hβ he₀ h hlt⟩

def C65_2 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l') (case : W.Being → ℝ) (e₀ d τ τ' : ℝ), R.Progressive →
    (∀ b ∈ R.parties, 0 ≤ case b) → 0 ≤ d → τ' ≤ τ →
    (∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + d * τ) * case b ∧
      Courts.mass C R.wrong' b = (e₀ + d * τ') * case b) →
    R.burden < d * (τ - τ') * R.stake case → C.Superior l' l

theorem C65_2_iff (C : Contract W) : C65_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R _ _ _ _ _ hp hc hd hτ h hlt =>
    Interpretation.lexPosterior_superior R hp hc hd hτ h hlt⟩

def C65_3 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l') (case : W.Being → ℝ) (u m : ℝ), R.Progressive →
    (∀ b ∈ R.parties, 0 ≤ case b) → 0 ≤ u → m ≤ 1 →
    (∀ b ∈ R.parties, Courts.mass C R.wrong b = u * case b ∧ Courts.mass C R.wrong' b = (m * u) * case b) →
    R.burden < u * (1 - m) * R.stake case → C.Superior l' l

theorem C65_3_iff (C : Contract W) : C65_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R _ _ _ hp hc hu hm h hlt => Interpretation.express_superior R hp hc hu hm h hlt⟩

def C65_3_special (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l') (case : W.Being → ℝ) (eG eS d τ : ℝ), R.Progressive →
    (∀ b ∈ R.parties, 0 ≤ case b) → d * τ ≤ eG - eS →
    (∀ b ∈ R.parties, Courts.mass C R.wrong b = eG * case b ∧
      Courts.mass C R.wrong' b = (eS + d * τ) * case b) →
    R.burden < (eG - (eS + d * τ)) * R.stake case → C.Superior l' l

theorem C65_3_special_iff (C : Contract W) : C65_3_special C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R _ _ _ _ _ hp hc hle h hlt => Interpretation.specialis_superior R hp hc hle h hlt⟩

def C65_4 (C : Contract W) : Prop :=
  ∀ (S : DueProcess.Sanctions C) (l : C.Law) (s : C.State) (b : W.Being) (narrow broad : ℝ),
    DueProcess.Announced S → DueProcess.CostOnly S → C.Justified l →
    S.prescribed l s b = min narrow broad → S.sanction l s b ≤ narrow

theorem C65_4_iff (C : Contract W) : C65_4 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ hA hC h hpre => Interpretation.lenity hA hC h hpre⟩

def C65_5 (C : Contract W) : Prop :=
  ∀ (l : C.Law) (s : C.State) (j : W.Being) (ambig clear : C.Action) (b₀ loss c : ℝ), W.actor j → C.selfish s j →
    C.payoffIf l s j ambig = b₀ - loss → C.payoffIf l s j clear = b₀ - c → c < loss → C.act l s j ≠ ambig

theorem C65_5_iff (C : Contract W) : C65_5 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ hj hs hw hcl hlt =>
    Interpretation.contra_proferentem_clarifies hj hs hw hcl hlt⟩

def C65_6 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l') (case : W.Being → ℝ) (q g qg qp : ℝ), R.Progressive →
    (∀ b ∈ R.parties, 0 ≤ case b) → Interpretation.histErr g qg qp ≤ 1 - q →
    (∀ b ∈ R.parties, Courts.mass C R.wrong b = (1 - q) * case b ∧
      Courts.mass C R.wrong' b = Interpretation.histErr g qg qp * case b) →
    R.burden < ((1 - q) - Interpretation.histErr g qg qp) * R.stake case → C.Superior l' l

theorem C65_6_iff (C : Contract W) : C65_6 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R _ _ _ _ _ hp hc hle h hlt => Interpretation.history_superior R hp hc hle h hlt⟩

def C65_6_plant (C : Contract W) : Prop :=
  ∀ (l : C.Law) (s : C.State) (j : W.Being) (plant abstain : C.Action) (b₀ ω gain c : ℝ), W.actor j →
    C.selfish s j → C.payoffIf l s j plant = b₀ + ω * gain - c → C.payoffIf l s j abstain = b₀ → ω * gain < c →
    C.act l s j ≠ plant

theorem C65_6_plant_iff (C : Contract W) : C65_6_plant C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ _ hj hs hpl hn hlt => Interpretation.planting_deterred hj hs hpl hn hlt⟩

def C65_7 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l') (case : W.Being → ℝ) (px py : ℝ), R.Progressive →
    (∀ b ∈ R.parties, 0 ≤ case b) → py ≤ px →
    (∀ b ∈ R.parties, Courts.mass C R.wrong b = px * case b ∧ Courts.mass C R.wrong' b = py * case b) →
    R.burden < (px - py) * R.stake case → C.Superior l' l

theorem C65_7_iff (C : Contract W) : C65_7 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R _ _ _ hp hc hpy h hlt => Interpretation.conforming_superior R hp hc hpy h hlt⟩

end A65

section A66

variable {W : World}

def C66_2 (C : Contract W) : Prop :=
  ∀ lD lN : C.Law, ImpossibleDemand C lD lN → lN ∈ C.feasible → ¬ C.Justified lD

theorem C66_2_iff (C : Contract W) : C66_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ X hN => X.not_justified hN⟩

def C66_3 (C : Contract W) : Prop :=
  ∀ l l' : C.Law, FeaturesConst3.RecordDuty C l l' → C.Superior l' l

theorem C66_3_iff (C : Contract W) : C66_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ h => h.superior⟩

end A66

section A67

variable {W : World}

def C67_3 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (K : Control C) (l : C.Law) (a : C.Act), C.coercive a →
    (∀ o o', o ∈ C.needs l a → o' ∈ C.needs l a → K.SameOwner (holder o) (holder o')) →
      ¬ Contract.CheckedC C holder K l

theorem C67_3_iff (C : Contract W) : C67_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ ha hU =>
    SettledFamilies.not_checkedC_of_common_control ha fun o o' ho ho' => (hU o o' ho ho').same⟩

def C67_3_ctrl (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (lP lW : C.Law) (R : Checks.Remedy C holder lP lW),
    (∀ s, C.bad s (holder R.acting) → C.bad s (holder R.checking)) →
    (∀ s b, R.prevented s b = 0) ∧ ¬ C.Superior lW lP

theorem C67_3_ctrl_iff (C : Contract W) : C67_3_ctrl C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ R h =>
    ⟨fun s b => Checks.prevented_zero_of_together R h s b, Checks.dependent_warrant_not_superior R h⟩⟩

def C67_3_same (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l'),
    W.lineage (holder R.checking) = W.lineage (holder R.acting) →
    R.gain = Checks.mass C R.stops * R.harmMass ∧
      (Checks.mass C (fun s => C.bad s (holder R.acting) ∧ C.bad s (holder R.checking)) <
        Checks.mass C (C.bad · (holder R.acting)) → 0 < R.harmMass → 0 < R.gain)

theorem C67_3_same_iff (C : Contract W) : C67_3_same C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ R _ => ⟨R.gain_eq, fun hq hH => by
    rw [R.gain_eq, R.mass_stops]
    exact mul_pos (sub_pos.2 hq) hH⟩⟩

end A67

section A68

variable {W : World}

def C68_1 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (lP lW : C.Law) (R : Checks.Remedy C holder lP lW),
    (∀ s, C.bad s (holder R.acting) → C.bad s (holder R.checking)) → ¬ C.Superior lW lP

theorem C68_1_iff (C : Contract W) : C68_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ R h => Checks.dependent_warrant_not_superior R h⟩

def C68_3 (C : Contract W) : Prop :=
  (∀ (I : Institutions C) (l : C.Law), C.Justified l → MinCascade.CheckedWorth C I.holder I.toControl l) ∧
  (∀ (I : Institutions C) (t : ℝ) (lC lU : C.Law), Contract.stepFreedom C I {l | C.Justified l} = {lC, lU} →
    Contract.CheckedC C I.holder I.toControl lC → ¬ Contract.CheckedC C I.holder I.toControl lU →
    C.Cascade I t = {lC})

theorem C68_3_iff (C : Contract W) : C68_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ _ h => MinCascade.justified_checkedWorth h,
    fun _ _ _ _ h2 hC hU => SettledFamilies.checks_settles h2 hC hU⟩⟩

end A68

section A69

variable {W : World}

def C69_1 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l'), R.Progressive → R.Worth →
    C.Superior l' l

theorem C69_1_iff (C : Contract W) : C69_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ R hp hw => R.superior hp hw⟩

def C69_1_reg : Prop :=
  ∀ (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c), 0 < c → (Checks.TwoOffices.cm H c hH hc true).Justified (false, false)

theorem C69_1_reg_iff : C69_1_reg ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ hc0 => Checks.TwoOffices.regressive_unchecked_justified hc0⟩

end A69

end Const
end Qual
end Clauses
end Lex
