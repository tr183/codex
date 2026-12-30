import Lex.AIGovernance
import Lex.APCommonFactor
import Lex.Adjudication
import Lex.Administration
import Lex.Axioms
import Lex.Bottlenecks
import Lex.Checks
import Lex.Clauses.Qual.FeaturesAnnex
import Lex.Concentration
import Lex.Corporations
import Lex.CounterConst
import Lex.Courts
import Lex.Cyberspace
import Lex.Defence
import Lex.Defences
import Lex.Derived
import Lex.DueProcess
import Lex.Elections
import Lex.Employment
import Lex.EqualRights
import Lex.EqualRightsAPG
import Lex.EqualityII
import Lex.Family
import Lex.Freedom
import Lex.Inst.QuotaBand
import Lex.Insurance
import Lex.International
import Lex.Interpretation
import Lex.Majority
import Lex.Migrate.EqualityIIW
import Lex.MinCascade
import Lex.NationalSecurity
import Lex.Organs
import Lex.PersonalRights
import Lex.Policing
import Lex.Population
import Lex.PremiseUT
import Lex.Property
import Lex.Proportionality
import Lex.RankedRules
import Lex.Representation
import Lex.Simplicity
import Lex.Speech
import Lex.Standing
import Lex.StepsMin
import Lex.Supermajority
import Lex.TortureSanction
import Lex.Transitions
import Lex.Treaties
import Lex.Unverifiable
import Lex.WeightedSupermajority
import Lex.WeightedVoting

set_option linter.unusedVariables false

universe u_1 u_2 u_3 u_4 u_5 u_6

namespace Lex.Clauses.Qual.Annex

def E02_1_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law), C.Justified l → ∀ (K : Lex.Simplicity.Complexity C) (m : C.Measure), C.inForce l m → ¬Lex.Simplicity.Dead K l m

def E02_1_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (K : Lex.Simplicity.Complexity C) (l : C.Law), l ∈ C.feasible → ∀ (m : C.Measure), C.inForce l m → Lex.Simplicity.Dead K l m → C.without l m ∈ C.feasible ∧ C.Superior (C.without l m) l

def E02_1_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (K : Lex.Simplicity.Complexity C) (l : C.Law) (m : C.Measure), Lex.Simplicity.Dead K l m → ¬C.Suitable l m

def E02_1_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law), C.ProportionateV l → ∀ (K : Lex.Simplicity.Complexity C) (m : C.Measure), C.inForce l m → ¬Lex.Simplicity.Dead K l m

def E02_1_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lvl : ℕ → C.Law) (X : Lex.Simplicity.Loopholes C lvl) (n : ℕ), (∀ (s : C.State) (b : W.Being), X.honest (n + 1) s b ≤ X.honest n s b) → ∀ (a b : W.Being), a ∈ X.actors → X.harm n a b < X.harm (n + 1) a b → lvl n ∈ C.feasible → ¬C.Justified (lvl (n + 1))

def E02_1_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lvl : ℕ → C.Law) (X : Lex.Simplicity.Loopholes C lvl) (p : ℝ), (∀ a ∈ X.actors, C.pBad a = p) → ∀ (n : ℕ), X.toDrag.Dg n = p * X.potential n

def E02_1_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (K : Lex.Simplicity.Complexity C) (l : C.Law), Lex.Simplicity.UnnecessarilyComplex K l → ¬C.Justified l

def E02_1 : Prop :=
  E02_1_c1 ∧ E02_1_c2 ∧ E02_1_c3 ∧ E02_1_c4 ∧ E02_1_c5 ∧ E02_1_c6 ∧ E02_1_c7

theorem E02_1_holds : E02_1 := by
  unfold E02_1
  exact ⟨(by unfold E02_1_c1; exact @Lex.Simplicity.justified_no_dead), (by unfold E02_1_c2; exact @Lex.Simplicity.delete_dead), (by unfold E02_1_c3; exact @Lex.Simplicity.Dead.not_suitable), (by unfold E02_1_c4; exact @Lex.Simplicity.proportionateV_no_dead), (by unfold E02_1_c5; exact @Lex.Simplicity.Loopholes.useless_branch_rejected), (by unfold E02_1_c6; exact @Lex.Simplicity.Loopholes.expected_exploit), (by unfold E02_1_c7; exact @Lex.Simplicity.unnecessary_complexity_never_justified)⟩

def E02_2_c1 : Prop :=
  ∀ (K : Type) (X : Lex.Standing.Candidates K) (st : X.U → ℝ), X.ByCap st → ∃ I, IsUpperSet I ∧ ∀ (u : X.U), 0 < st u ↔ X.cap u ∈ I

def E02_2_c2 : Prop :=
  ∀ (K : Type) (X : Lex.Standing.Candidates K) (st : X.U → ℝ), X.ByCap st → ∀ (u u' : X.U), X.cap u = X.cap u' → (0 < st u ↔ 0 < st u')

def E02_2_c3 : Prop :=
  ∀ (K : Type) (X : Lex.Standing.Candidates K) (θ : K → ℝ) (st : X.U → ℝ), (∀ (u : X.U), 0 < st u ↔ θ (X.kind u) ≤ X.cap u) → ∀ (u u' : X.U), X.cap u = X.cap u' → θ (X.kind u) ≤ X.cap u → X.cap u' < θ (X.kind u') → ¬X.ByCap st

def E02_2_c4 : Prop :=
  ∀ (K : Type) (X : Lex.Standing.Candidates K) (w : ℝ → ℝ), Monotone w → ∀ (θ : ℝ), 0 < w θ → ∀ (u : X.U), θ ≤ X.cap u → 0 < w (X.cap u)

def E02_2_c5 : Prop :=
  Lex.Standing.onsetCandidates.ByCap Lex.Standing.stOne ∧ (∀ (u : Lex.Standing.Cand), 0 < Lex.Standing.stOne u) ∧ ¬Lex.Standing.onsetCandidates.ByCap Lex.Standing.stPerKind ∧ 0 < Lex.Standing.stPerKind Lex.Standing.Cand.foetus ∧ ¬0 < Lex.Standing.stPerKind Lex.Standing.Cand.aiTraining

def E02_2 : Prop :=
  E02_2_c1 ∧ E02_2_c2 ∧ E02_2_c3 ∧ E02_2_c4 ∧ E02_2_c5

theorem E02_2_holds : E02_2 := by
  unfold E02_2
  exact ⟨(by unfold E02_2_c1; exact @Lex.Standing.onset_threshold), (by unfold E02_2_c2; exact @Lex.Standing.onset_same), (by unfold E02_2_c3; exact @Lex.Standing.perKind_not_byCap), (by unfold E02_2_c4; exact @Lex.Standing.holds_of_threshold), (by unfold E02_2_c5; exact @Lex.Standing.onsetModel)⟩

def E02_3_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (κ : ℝ), 0 ≤ κ → ∀ (ν : W.Being → ℝ), (∀ (b : W.Being), 0 ≤ ν b) → ∀ (y : W.Being), ν y = 0 → (C.ExactRule (Lex.Standing.withEntity C κ ν) ↔ ∀ (b : W.Being), κ * ν b = 0)

def E02_3_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (κ : ℝ), 0 < κ → ∀ (ν : W.Being → ℝ) (a y : W.Being), 0 < ν a → ν y = 0 → C.Band (Lex.Standing.withEntity C κ ν) a y

def E02_3_c3 : Prop :=
  ∀ (cG cy κe : ℝ), 0 < cG → 0 < cy → 0 ≤ κe → (((¬∃ g L, 0 ≤ g ∧ 0 < L ∧ g * cG ≤ L * cy ∧ L * cy < g * κe) ∧ ¬∃ g L, 0 ≤ g ∧ 0 < L ∧ g * cy ≤ L * cG ∧ L * κe < g * cy) ↔ κe = cG)

def E02_3_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (y : W.Being), y ∉ G → ∀ (l l' : C.Law) (g L m : ℝ), 0 < L → (∀ (s : C.State), ∀ b ∉ G, b ≠ y → C.welfare l s b = C.welfare l' s b) → (∀ (s : C.State), ∀ b ∈ G, C.welfare l s b = C.welfare l' s b + g) → (∀ (s : C.State), C.welfare l s y = C.welfare l' s y - L) → C.Regressive l l' m → ∀ (s₀ : C.State), C.Superior l' l ↔ g * ∑ b ∈ G, C.chance b ≤ L * C.chance y

def E02_3_c5 : Prop :=
  ∀ (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1), ¬(Lex.Standing.M.CE α β hα0 hα1 hβ0 hβ1).ExactRule (Lex.Standing.withEntity (Lex.Standing.M.CE α β hα0 hα1 hβ0 hβ1) 1 Lex.Standing.M.shares) ∧ 0 < (Lex.Standing.M.CE α β hα0 hα1 hβ0 hβ1).ruleGain (Lex.Standing.withEntity (Lex.Standing.M.CE α β hα0 hα1 hβ0 hβ1) 1 Lex.Standing.M.shares) {0, 2} Bool.true Bool.false ∧ (Lex.Standing.M.CE α β hα0 hα1 hβ0 hβ1).Superior Bool.false Bool.true ∧ ¬(Lex.Standing.M.CE α β hα0 hα1 hβ0 hβ1).Justified Bool.true

def E02_3_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (inst : DecidableEq W.Being) (ω : W.Being → ℝ) (a b : W.Being), a ≠ b → ∀ (l l' : C.Law), l' ∈ C.feasible → ∀ (g L m : ℝ), 0 < L → (∀ (s : C.State) (c : W.Being), c ≠ a → c ≠ b → C.welfare l s c = C.welfare l' s c) → (∀ (s : C.State), C.welfare l s a = C.welfare l' s a + g) → (∀ (s : C.State), C.welfare l s b = C.welfare l' s b - L) → C.Regressive l l' m → ∀ (s₀ : C.State), g * C.chance a ≤ L * C.chance b → L * ω b < g * ω a → 0 < C.ruleGain ω {a, b} l l' ∧ C.Superior l' l ∧ ¬C.Justified l

def E02_3_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law), l' ∈ C.feasible → C.ParetoBetter l' l → ¬C.Justified l

def E02_3 : Prop :=
  E02_3_c1 ∧ E02_3_c2 ∧ E02_3_c3 ∧ E02_3_c4 ∧ E02_3_c5 ∧ E02_3_c6 ∧ E02_3_c7

theorem E02_3_holds : E02_3 := by
  unfold E02_3
  exact ⟨(by unfold E02_3_c1; exact @Lex.Standing.withEntity_exact_iff), (by unfold E02_3_c2; exact @Lex.Standing.withEntity_band), (by unfold E02_3_c3; exact @Lex.Standing.representative_exact_iff), (by unfold E02_3_c4; exact @Lex.Standing.members_superior_iff), (by unfold E02_3_c5; exact @Lex.Standing.M.entity_model), (by unfold E02_3_c6; exact @Lex.Contract.band_rejected), (by unfold E02_3_c7; exact @Lex.Corporations.entityRight_instrument)⟩

def E02_4_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (b b' : W.Being), C.chance b = C.chance b' → ∀ (l m : C.Law), Lex.EqualRights.Mirrors C b b' l m → ∀ (φ : ℝ → ℝ) (T : ℕ), W.gen b ≤ T → W.gen b' ≤ T → C.value T φ m = C.value T φ l

def E02_4_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l m : C.Law), C.Justified l → ∀ (b b' : W.Being), C.chance b = C.chance b' → Lex.EqualRights.Mirrors C b b' l m → m ∈ C.feasible → C.Justified m

def E02_4_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (b b' : W.Being), C.chance b = C.chance b' → ∀ (l m : C.Law), Lex.EqualRights.Mirrors C b b' l m → ∀ (l' : C.Law), C.Superior l' l ↔ C.Superior l' m

def E02_4_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law), C.Justified l → (∀ (r : W.Right), Lex.EqualRights.NonRival C r) → C.EqualRights l

def E02_4_c5 : Prop :=
  Lex.EqualRights.Worlds.Power.C.Justified Lex.EqualRights.Worlds.Power.Law.r0 ∧ (∀ (l : Lex.EqualRights.Worlds.Power.C.Law), Lex.EqualRights.Worlds.Power.C.Justified l ↔ l = Lex.EqualRights.Worlds.Power.Law.r0) ∧ ¬Lex.EqualRights.Worlds.Power.C.EqualRights Lex.EqualRights.Worlds.Power.Law.r0 ∧ Lex.EqualRights.Worlds.kindW 0 = Lex.Kind.human ∧ ¬Lex.EqualRights.Worlds.Power.C.holds Lex.EqualRights.Worlds.Power.Law.r0 0 0 ∧ Lex.EqualRights.Worlds.Power.C.holds Lex.EqualRights.Worlds.Power.Law.r0 1 0 ∧ Lex.EqualRights.Worlds.Power.C.EqualRightsAmong (fun b b' => ∀ (s : Lex.EqualRights.Worlds.Power.C.State) (d : Lex.Domain), Lex.EqualRights.Worlds.Power.C.power Lex.EqualRights.Worlds.Power.Law.r0 s d (Sum.inl b) = Lex.EqualRights.Worlds.Power.C.power Lex.EqualRights.Worlds.Power.Law.r0 s d (Sum.inl b')) Lex.EqualRights.Worlds.Power.Law.r0 ∧ ¬Lex.EqualRights.Interchangeable Lex.EqualRights.Worlds.Power.C 0 1

open scoped Classical in

def E02_4_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W),
    C.EqualBadChance →
      ∀ (x y : W.Being),
        W.actor x →
          W.actor y →
            ∀ (lx ly : C.Law) (g H : ℝ),
              (∀ (s : C.State) (b : W.Being), C.welfare lx s b = if C.bad s x then g - H else g) →
                (∀ (s : C.State) (b : W.Being), C.welfare ly s b = if C.bad s y then g - H else g) →
                  ¬C.Superior lx ly

def E02_4_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (lT lB : C.Law) (a q : ℝ)
    (ρ : Lex.Kind → ℝ),
    (∀ (s : C.State), ∀ b ∈ G, C.welfare lT s b = a - ρ (W.kind b)) →
      (∀ (s : C.State), ∀ b ∈ G, C.welfare lB s b = a - q) →
        ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (W.kind b) →
          (∀ (s : C.State), ∀ b ∉ G, C.welfare lT s b = C.welfare lB s b) →
            ∀ b₀ ∈ G, q < ρ (W.kind b₀) → lB ∈ C.feasible → C.Superior lB lT ∧ ¬C.Justified lT

def E02_4_c8 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (b b' : W.Being), Lex.EqualRights.Interchangeable C b b' → C.expWelfare l b ≠ C.expWelfare l b' → ¬C.Justified l

def E02_4 : Prop :=
  E02_4_c1 ∧ E02_4_c2 ∧ E02_4_c3 ∧ E02_4_c4 ∧ E02_4_c5 ∧ E02_4_c6 ∧ E02_4_c7 ∧ E02_4_c8

theorem E02_4_holds : E02_4 := by
  unfold E02_4
  exact ⟨(by unfold E02_4_c1; exact @Lex.EqualRights.value_mirror), (by unfold E02_4_c2; exact @Lex.EqualRights.Justified.of_mirror), (by unfold E02_4_c3; exact @Lex.EqualRights.superior_mirror_iff), (by unfold E02_4_c4; exact @Lex.EqualRights.equalRights_of_nonRival), (by unfold E02_4_c5; exact @Lex.EqualRights.Worlds.Power.power_not_kind), (by unfold E02_4_c6; exact @Lex.Bottlenecks.kind_rules_not_superior), (by unfold E02_4_c7; exact @Lex.Insurance.kindRating_not_justified), (by unfold E02_4_c8; exact @Lex.Employment.kindPay_not_justified)⟩

def E02_5_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lP lM : C.Law) (x0 Sp Sgood K lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lM ∈ C.feasible → C.Surplus G k0 lP (x0 + Sp) → C.Surplus G k0 lM (x0 + Sgood - K) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lM s b) → (∀ (s : C.State), C.lossOf G lP lM s ≤ M) → Max.max (lam - 1) 0 * M < Sgood - K - Sp → ¬C.Justified lP

def E02_5_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lG lI : C.Law) (ι : Type) (κ : Type) (I : Finset ι) (θ : ι → ℝ) (c x0 lam M : ℝ) (g : ι → κ) (D : κ → Bool), C.CostlyTransfers G lam → 0 ≤ lam → lI ∈ C.feasible → C.Surplus G k0 lG (x0 + Lex.matchSurplus I θ c fun i => D (g i)) → C.Surplus G k0 lI (x0 + Lex.matchSurplus I θ c fun i => Decidable.decide (c ≤ θ i)) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lG s b ≤ C.welfare lI s b) → (∀ (s : C.State), C.lossOf G lG lI s ≤ M) → (Max.max (lam - 1) 0 * M < (Lex.matchSurplus I θ c fun i => Decidable.decide (c ≤ θ i)) - Lex.matchSurplus I θ c fun i => D (g i)) → ¬C.Justified lG

def E02_5_c3 : Prop :=
  ∀ (F : ℝ → ℝ) (ω g' πs : ℝ), F 0 = 0 → 0 < πs → F (ω * g') < πs → ∀ (t : ℕ), Lex.EqualityII.clPath F ω πs (fun x => 0) (F (ω * g')) t = 0

def E02_5_c4 : Prop :=
  ∀ (F : ℝ → ℝ) (ω πs σ₀ b0 : ℝ),
    b0 < πs →
      πs ≤ F σ₀ →
        πs ≤ F ω →
          Lex.EqualityII.clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 0 = F σ₀ ∧
            ∀ (t : ℕ), Lex.EqualityII.clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 (t + 1) = F ω

def E02_5 : Prop :=
  E02_5_c1 ∧ E02_5_c2 ∧ E02_5_c3 ∧ E02_5_c4

theorem E02_5_holds : E02_5 := by
  unfold E02_5
  exact ⟨(by unfold E02_5_c1; exact @Lex.Migrate.EqualityIIW.permanentPreference_not_justified_W), (by unfold E02_5_c2; exact @Lex.Migrate.EqualityIIW.groupTarget_not_justified_W), (by unfold E02_5_c3; exact @Lex.EqualityII.preference_must_stay), (by unfold E02_5_c4; exact @Lex.EqualityII.temporary_moves)⟩

def E02_6_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lP lM : C.Law) (x0 Sp Sgood K lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lM ∈ C.feasible → C.Surplus G k0 lP (x0 + Sp) → C.Surplus G k0 lM (x0 + Sgood - K) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lM s b) → (∀ (s : C.State), C.lossOf G lP lM s ≤ M) → Max.max (lam - 1) 0 * M < Sgood - K - Sp → ¬C.Justified lP

def E02_6_c2 : Prop :=
  ∀ (F : ℝ → ℝ) (ω g' πs : ℝ), F 0 = 0 → 0 < πs → F (ω * g') < πs → ∀ (t : ℕ), Lex.EqualityII.clPath F ω πs (fun x => 0) (F (ω * g')) t = 0

def E02_6_c3 : Prop :=
  ∀ (F : ℝ → ℝ), Monotone F → ∀ (ω g g' : ℝ), 0 ≤ ω → g' ≤ g → F (ω * g') ≤ F (ω * g)

def E02_6_c4 : Prop :=
  ∀ (F : ℝ → ℝ), StrictMono F → ∀ (ω g g' : ℝ), 0 < ω → g' < g → F (ω * g') < F (ω * g)

def E02_6 : Prop :=
  E02_6_c1 ∧ E02_6_c2 ∧ E02_6_c3 ∧ E02_6_c4

theorem E02_6_holds : E02_6 := by
  unfold E02_6
  exact ⟨(by unfold E02_6_c1; exact @Lex.Migrate.EqualityIIW.permanentPreference_not_justified_W), (by unfold E02_6_c2; exact @Lex.EqualityII.preference_must_stay), (by unfold E02_6_c3; exact @Lex.EqualityII.patronization), (by unfold E02_6_c4; exact @Lex.EqualityII.patronization_strict)⟩

def E02_7_c1 : Prop :=
  ∀ (ι κ : Type) [inst : DecidableEq κ] (I : Finset ι) (θ : ι → ℝ) (c : ℝ) (g : ι → κ) (D : κ → Bool),
    (Lex.matchSurplus I θ c fun i => D (g i)) ≤
      Lex.matchSurplus I θ c fun i => Decidable.decide (0 ≤ ∑ j ∈ I with g j = g i, (θ j - c))

def E02_7_c2 : Prop :=
  ∀ (F : ℝ → ℝ) (ω πs σ₀ b0 : ℝ),
    b0 < πs →
      πs ≤ F σ₀ →
        πs ≤ F ω →
          Lex.EqualityII.clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 0 = F σ₀ ∧
            ∀ (t : ℕ), Lex.EqualityII.clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 (t + 1) = F ω

def E02_7_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (k0 : C.State → ℝ) (lN lM : C.Law)
    (x0 Sbad Sgood K lam M : ℝ),
    C.CostlyTransfers G lam →
      0 ≤ lam →
        lM ∈ C.feasible →
          C.Surplus G k0 lN (x0 + Sbad) →
            C.Surplus G k0 lM (x0 + Sgood - K) →
              (∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lM s b) →
                (∀ (s : C.State), C.lossOf G lN lM s ≤ M) →
                  Max.max (lam - 1) 0 * M < Sgood - K - Sbad → ¬C.Justified lN

def E02_7 : Prop :=
  E02_7_c1 ∧ E02_7_c2 ∧ E02_7_c3

theorem E02_7_holds : E02_7 := by
  unfold E02_7
  exact ⟨(by unfold E02_7_c1; exact @Lex.groupRule_best), (by unfold E02_7_c2; exact @Lex.EqualityII.temporary_moves), (by unfold E02_7_c3; exact @Lex.Migrate.EqualityIIW.stuck_not_justified_W)⟩

def E02_8_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (k0 : C.State → ℝ) (lZ lA : C.Law)
    (ι : Type) (I : Finset ι) (θ : ι → ℝ) (c x0 lam M : ℝ) (d d' : ι → Bool),
    C.CostlyTransfers G lam →
      0 ≤ lam →
        lA ∈ C.feasible →
          C.Surplus G k0 lZ (x0 + Lex.matchSurplus I θ c d) →
            C.Surplus G k0 lA (x0 + Lex.matchSurplus I θ c d') →
              (∀ (s : C.State), ∀ b ∉ G, C.welfare lZ s b ≤ C.welfare lA s b) →
                (∀ (s : C.State), C.lossOf G lZ lA s ≤ M) →
                  Max.max (lam - 1) 0 * M < Lex.matchSurplus I θ c d' - Lex.matchSurplus I θ c d → ¬C.Justified lZ

def E02_8_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (k0 : C.State → ℝ) (lZ lI : C.Law)
    (ι : Type) (I : Finset ι) (θ : ι → ℝ) (c x0 lam M : ℝ) (d : ι → Bool),
    C.CostlyTransfers G lam →
      0 ≤ lam →
        lI ∈ C.feasible →
          C.Surplus G k0 lZ (x0 + Lex.matchSurplus I θ c d) →
            C.Surplus G k0 lI (x0 + Lex.matchSurplus I θ c fun i => Decidable.decide (c ≤ θ i)) →
              (∀ (s : C.State), ∀ b ∉ G, C.welfare lZ s b ≤ C.welfare lI s b) →
                (∀ (s : C.State), C.lossOf G lZ lI s ≤ M) →
                  Max.max (lam - 1) 0 * M <
                      (Lex.matchSurplus I θ c fun i => Decidable.decide (c ≤ θ i)) - Lex.matchSurplus I θ c d →
                    ¬C.Justified lZ

def E02_8 : Prop :=
  E02_8_c1 ∧ E02_8_c2

theorem E02_8_holds : E02_8 := by
  unfold E02_8
  exact ⟨(by unfold E02_8_c1; exact @Lex.Migrate.EqualityIIW.proxy_not_justified_W), (by unfold E02_8_c2; exact @Lex.Migrate.EqualityIIW.proxyByGroup_not_justified_W)⟩

def E02_9_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lP lM : C.Law) (x0 Sp Sgood K lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lM ∈ C.feasible → C.Surplus G k0 lP (x0 + Sp) → C.Surplus G k0 lM (x0 + Sgood - K) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lM s b) → (∀ (s : C.State), C.lossOf G lP lM s ≤ M) → Max.max (lam - 1) 0 * M < Sgood - K - Sp → ¬C.Justified lP

def E02_9_c2 : Prop :=
  Lex.Contract.JustifiedWithin (W := Lex.EqualRights.Worlds.world Lex.EqualRights.Worlds.Indivisible.cap) (C := Lex.EqualRights.Worlds.Indivisible.C) {l | Lex.EqualRights.Worlds.Indivisible.C.EqualRights l} Lex.EqualRights.Worlds.Indivisible.Law.lot

def E02_9_c3 : Prop :=
  ∀ (compt : Lex.EqualRights.Worlds.Indivisible.C.State → (Lex.EqualRights.Worlds.world Lex.EqualRights.Worlds.Indivisible.cap).Being → Prop) (lift : Lex.EqualRights.Worlds.Indivisible.C.Law → (Lex.EqualRights.Worlds.world Lex.EqualRights.Worlds.Indivisible.cap).Being → (Lex.EqualRights.Worlds.world Lex.EqualRights.Worlds.Indivisible.cap).Liberty → Lex.EqualRights.Worlds.Indivisible.C.Law) (t : ℝ), Lex.EqualRights.Worlds.Indivisible.Law.u ∈ Lex.MinCascade.undom [Lex.EqualRights.Worlds.Indivisible.C.VeiledProtects, Lex.EqualRights.Worlds.Indivisible.C.FreedomTest compt, Lex.EqualRights.Worlds.Indivisible.C.Floor t] (Lex.StepOrder.J Lex.EqualRights.Worlds.Indivisible.C) ∧ Lex.EqualRights.Worlds.Indivisible.Law.u ∉ Lex.StepsMin.orderMin Lex.EqualRights.Worlds.Indivisible.C compt lift t

def E02_9_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (cap : W.Being → Prop) (a b : W.Being), a ≠ b → cap a → cap b → C.chance a = C.chance b → ∀ (_inst : Nonempty C.State) (d f : C.Law) (x y : ℝ), y < x → (∀ (s : C.State), C.welfare f s a = x) → (∀ (s : C.State), C.welfare f s b = y) → (∀ (s : C.State), C.welfare d s a + C.welfare d s b = x + y) → (∀ (s : C.State), C.classSum (fun s' => C.welfare d s' a) s = C.classSum (fun s' => C.welfare d s' b) s) → (∀ (c : W.Being), c ≠ a → c ≠ b → ∀ (s : C.State), C.welfare d s c = C.welfare f s c) → C.SuperiorAPG cap d f

def E02_9 : Prop :=
  E02_9_c1 ∧ E02_9_c2 ∧ E02_9_c3 ∧ E02_9_c4

theorem E02_9_holds : E02_9 := by
  unfold E02_9
  exact ⟨(by unfold E02_9_c1; exact @Lex.Migrate.EqualityIIW.permanentPreference_not_justified_W), (by unfold E02_9_c2; exact @Lex.EqualRights.Worlds.Indivisible.justifiedWithin_lot), (by unfold E02_9_c3; exact @Lex.StepsMin.Ind.step4_needed), (by unfold E02_9_c4; exact @Lex.EqualRightsAPG.draw_superiorAPG_fixed)⟩

def E02_10_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lA lO : C.Law) (b₀ : W.Being), lO ∈ C.feasible → (∀ (s : C.State) (b : W.Being), b ≠ b₀ → C.welfare lA s b ≤ C.welfare lO s b) → (∀ (s : C.State), C.welfare lA s b₀ ≤ C.welfare lO s b₀) → ∀ (s₀ : C.State), C.welfare lA s₀ b₀ < C.welfare lO s₀ b₀ → ¬C.Justified lA

def E02_10_c2 : Prop :=
  Lex.EqualityII.Models.cR2.Superior Lex.EqualityII.Models.LR.assigned Lex.EqualityII.Models.LR.own ∧ ¬Lex.EqualityII.Models.cR2.Justified Lex.EqualityII.Models.LR.own ∧ Lex.EqualityII.Models.cR2.Justified Lex.EqualityII.Models.LR.assigned ∧ Lex.BadMinority Lex.EqualityII.Models.cR2

def E02_10 : Prop :=
  E02_10_c1 ∧ E02_10_c2

theorem E02_10_holds : E02_10 := by
  unfold E02_10
  exact ⟨(by unfold E02_10_c1; exact @Lex.EqualityII.assignedRecord_not_justified), (by unfold E02_10_c2; exact @Lex.EqualityII.Models.r2_results)⟩

def E02_11_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (k0 : C.State → ℝ) (lP lK : C.Law)
    (ι κ : Type) (I : Finset ι) (θ : ι → ℝ) (x0 lam M : ℝ) (g : ι → κ) (D : κ → Bool),
    C.CostlyTransfers G lam →
      0 ≤ lam →
        lK ∈ C.feasible →
          C.Surplus G k0 lP (x0 + Lex.matchSurplus I θ 0 fun i => D (g i)) →
            C.Surplus G k0 lK (x0 + Lex.matchSurplus I θ 0 fun i => Decidable.decide (0 ≤ θ i)) →
              (∀ (s : C.State), ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lK s b) →
                (∀ (s : C.State), C.lossOf G lP lK s ≤ M) →
                  (Max.max (lam - 1) 0 * M <
                      (Lex.matchSurplus I θ 0 fun i => Decidable.decide (0 ≤ θ i)) -
                        Lex.matchSurplus I θ 0 fun i => D (g i)) →
                    ¬C.Justified lP

def E02_11_c2 : Prop :=
  ∀ (ι κ : Type) [inst : DecidableEq κ] (I : Finset ι) (θ : ι → ℝ) (c : ℝ) (g : ι → κ) (D : κ → Bool),
    (Lex.matchSurplus I θ c fun i => D (g i)) ≤
      Lex.matchSurplus I θ c fun i => Decidable.decide (0 ≤ ∑ j ∈ I with g j = g i, (θ j - c))

def E02_11 : Prop :=
  E02_11_c1 ∧ E02_11_c2

theorem E02_11_holds : E02_11 := by
  unfold E02_11
  exact ⟨(by unfold E02_11_c1; exact @Lex.Migrate.EqualityIIW.proxyCategory_not_justified_W), (by unfold E02_11_c2; exact @Lex.groupRule_best)⟩

def E02_12_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law), Lex.Freedom.Sovereign C compt lift → ∀ (l : C.Law), C.Justified l → C.ExAnteFreedom compt lift l

def E02_12_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (x : W.Liberty), (∀ (s : C.State), compt s b) → ¬C.free l b x → lift l b x ∈ C.feasible → (∀ (s : C.State) (c : W.Being), c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c) → (∃ s, C.welfare l s b < C.welfare (lift l b x) s b) → ¬C.ExAnteFreedom compt lift l

def E02_12_c3 : Prop :=
  ∀ (g k h : ℝ), (Lex.Freedom.Small.softM g k h).Superior Lex.Freedom.Small.Policy.soft Lex.Freedom.Small.Policy.ban ↔ k < g

def E02_12_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (x : W.Liberty),
    ¬C.free l b x →
      lift l b x ∈ C.feasible →
        (∀ (s : C.State), compt s b) →
          (∀ (s : C.State) (c : W.Being), c ≠ b → C.welfare (lift l b x) s c = C.welfare l s c) →
            ¬C.ExAnteFreedomStrict compt lift l

def E02_12_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) (t : ℝ), (∀ (s : C.State) (c : W.Being), t ≤ C.welfare l s c) → (∃ s c, (c ≠ b ∨ ¬compt s b) ∧ C.welfare l' s c < t) → ¬C.PrefersP (C.judged compt l l' b) (C.welfare l)

def E02_12_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lC lL : C.Law) (b : W.Being) (M : Lex.RankedRules.SelfKnowledge C lC lL b), Lex.RankedRules.Verdict C lL lC

def E02_12_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (cap : W.Being → Prop) (K : Type) (κ : W.Being → C.State → K), ∑ s ∈ C.states, C.prob s = 1 → ∀ (b : W.Being), cap b → ∀ (w w' : C.State → W.Being → ℝ), Lex.HybridRisk.OwnPair C b w w' → (∀ (s : C.State), Lex.HybridRisk.cmean C κ w s b = Lex.HybridRisk.ex C w b) → (∀ (s : C.State), Lex.HybridRisk.cmean C κ w' s b = Lex.HybridRisk.ex C w' b) → (Lex.APCommonFactor.PrefersF C cap κ w w' ↔ Lex.HybridRisk.ex C w' b ≤ Lex.HybridRisk.ex C w b)

def E02_12_c8 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (cap : W.Being → Prop), ∑ s ∈ C.states, C.prob s = 1 → ∀ (b : W.Being), cap b → ∀ (w w' : C.State → W.Being → ℝ), Lex.HybridRisk.OwnPair C b w w' → ∀ (w₀ : ℝ), (∀ (s : C.State), w' s b = w₀) → (∀ (s : C.State), Lex.HybridRisk.cmean C (Lex.APCommonFactor.kG C) w s b = Lex.HybridRisk.ex C w b) → w₀ ≤ Lex.HybridRisk.ex C w b → ∀ (s₀ : C.State), w s₀ b < w₀ → Lex.APCommonFactor.PrefersF C cap (Lex.APCommonFactor.kG C) w w' ∧ ¬C.PrefersP w w'

def E02_12_c9 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (cap : W.Being → Prop),
    ∑ s ∈ C.states, C.prob s = 1 →
      ∀ (lC lL : C.Law) (b : W.Being),
        cap b →
          ∀ (D : Lex.HybridRisk.ValidChoice C lC lL b),
            (∀ (s : C.State),
                Lex.HybridRisk.cmean C (Lex.APCommonFactor.kG C) (C.welfare lL) s b =
                  Lex.HybridRisk.ex C (C.welfare lL) b) →
              (∀ (s : C.State),
                  Lex.HybridRisk.cmean C (Lex.APCommonFactor.kG C) (C.welfare lC) s b =
                    Lex.HybridRisk.ex C (C.welfare lC) b) →
                Lex.APCommonFactor.ExcusedF C cap (Lex.APCommonFactor.kG C) lL lC

def E02_12 : Prop :=
  E02_12_c1 ∧ E02_12_c2 ∧ E02_12_c3 ∧ E02_12_c4 ∧ E02_12_c5 ∧ E02_12_c6 ∧ E02_12_c7 ∧ E02_12_c8 ∧ E02_12_c9

theorem E02_12_holds : E02_12 := by
  unfold E02_12
  exact ⟨(by unfold E02_12_c1; exact @Lex.Freedom.exAnteFreedom_of_justified), (by unfold E02_12_c2; exact @Lex.Freedom.not_exAnteFreedom_of_selfRegarding), (by unfold E02_12_c3; exact @Lex.Freedom.Small.soft_superior_ban_iff), (by unfold E02_12_c4; exact @Lex.Contract.selfMandate_breaks_rule), (by unfold E02_12_c5; exact @Lex.Contract.stands_of_harm), (by unfold E02_12_c6; exact @Lex.RankedRules.SelfKnowledge.lift_verdict), (by unfold E02_12_c7; exact @Lex.APCommonFactor.prefersF_own_iff_indep), (by unfold E02_12_c8; exact @Lex.APCommonFactor.freeSolo_G), (by unfold E02_12_c9; exact @Lex.APCommonFactor.excusedG_of_valid)⟩

open scoped Classical in

def E02_13_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G D V : Finset W.Being) (lC lP : C.Law) (w0 : ℝ)
    (base : C.State → ℝ) (c : W.Being → ℝ),
    (∀ b ∈ G, C.chance b = w0) →
      D ⊆ G →
        G.Nonempty →
          (∀ (s : C.State), ∀ b ∈ G, C.welfare lC s b = base s - if b ∈ D then c b else 0) →
            (∀ (s : C.State), ∀ b ∈ G, C.welfare lP s b = base s - (∑ v ∈ V, c v) / ↑G.card) →
              ∑ v ∈ V, c v ≤ ∑ d ∈ D, c d →
                (∀ (s : C.State), ∀ b ∉ G, C.welfare lC s b = C.welfare lP s b) →
                  (∃ d ∈ D, (∑ v ∈ V, c v) / ↑G.card < c d) → C.Superior lP lC

open scoped Classical in

def E02_13_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G D V : Finset W.Being) (lC lP : C.Law) (w0 : ℝ)
    (base : C.State → ℝ) (c : W.Being → ℝ),
    lP ∈ C.feasible →
      (∀ b ∈ G, C.chance b = w0) →
        D ⊆ G →
          G.Nonempty →
            (∀ (s : C.State), ∀ b ∈ G, C.welfare lC s b = base s - if b ∈ D then c b else 0) →
              (∀ (s : C.State), ∀ b ∈ G, C.welfare lP s b = base s - (∑ v ∈ V, c v) / ↑G.card) →
                ∑ v ∈ V, c v ≤ ∑ d ∈ D, c d →
                  (∀ (s : C.State), ∀ b ∉ G, C.welfare lC s b = C.welfare lP s b) →
                    (∃ d ∈ D, (∑ v ∈ V, c v) / ↑G.card < c d) → ¬C.Justified lC

def E02_13_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lD lP : C.Law) (w V c : W.Being → ℝ), Lex.International.SureLoss C lD lP w V c → (∃ b, LT.lt (α := ℝ) (∑ s ∈ C.states, C.prob s * C.welfare lD s b) (∑ s ∈ C.states, C.prob s * (w b - c b))) → lP ∈ C.feasible → ¬C.Justified lD

def E02_13_c4 : Prop :=
  ∀ (ι : Type) (_inst : DecidableEq ι) (S S' : Finset ι) (c : ι → ℝ) (w0 : ℝ), (∀ i ∈ S, c i ≤ w0) → (∀ j ∈ S', j ∉ S → w0 ≤ c j) → S.card = S'.card → LE.le (α := ℝ) (∑ i ∈ S, c i) (∑ j ∈ S', c j)

def E02_13_c5 : Prop :=
  ∀ (π w c : ℝ), 0 ≤ π → π ≤ 1 → π * w - Max.max (w - c) 0 ≤ π * c

def E02_13_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lD lP : C.Law) (w V c : W.Being → ℝ),
    Lex.International.SureLoss C lD lP w V c →
      (∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lD s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) → C.Superior lP lD

def E02_13 : Prop :=
  E02_13_c1 ∧ E02_13_c2 ∧ E02_13_c3 ∧ E02_13_c4 ∧ E02_13_c5 ∧ E02_13_c6

theorem E02_13_holds : E02_13 := by
  unfold E02_13
  exact ⟨(by unfold E02_13_c1; exact @Lex.PersonalRights.forced_labour_rejected), (by unfold E02_13_c2; exact @Lex.PersonalRights.conscription_not_justified), (by unfold E02_13_c3; exact @Lex.Defence.draft_not_justified), (by unfold E02_13_c4; exact @Lex.Defence.oi_total), (by unfold E02_13_c5; exact @Lex.Defence.oi_each), (by unfold E02_13_c6; exact @Lex.International.SureLoss.superior)⟩

open scoped Classical in

def E02_14_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G D V : Finset W.Being) (lC lP : C.Law) (w0 : ℝ)
    (base : C.State → ℝ) (c : W.Being → ℝ),
    (∀ b ∈ G, C.chance b = w0) →
      D ⊆ G →
        G.Nonempty →
          (∀ (s : C.State), ∀ b ∈ G, C.welfare lC s b = base s - if b ∈ D then c b else 0) →
            (∀ (s : C.State), ∀ b ∈ G, C.welfare lP s b = base s - (∑ v ∈ V, c v) / ↑G.card) →
              ∑ v ∈ V, c v ≤ ∑ d ∈ D, c d →
                (∀ (s : C.State), ∀ b ∉ G, C.welfare lC s b = C.welfare lP s b) →
                  (∃ d ∈ D, (∑ v ∈ V, c v) / ↑G.card < c d) → C.Superior lP lC

open scoped Classical in

def E02_14_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G D V : Finset W.Being) (lC lP : C.Law) (w0 : ℝ)
    (base : C.State → ℝ) (c : W.Being → ℝ),
    lP ∈ C.feasible →
      (∀ b ∈ G, C.chance b = w0) →
        D ⊆ G →
          G.Nonempty →
            (∀ (s : C.State), ∀ b ∈ G, C.welfare lC s b = base s - if b ∈ D then c b else 0) →
              (∀ (s : C.State), ∀ b ∈ G, C.welfare lP s b = base s - (∑ v ∈ V, c v) / ↑G.card) →
                ∑ v ∈ V, c v ≤ ∑ d ∈ D, c d →
                  (∀ (s : C.State), ∀ b ∉ G, C.welfare lC s b = C.welfare lP s b) →
                    (∃ d ∈ D, (∑ v ∈ V, c v) / ↑G.card < c d) → ¬C.Justified lC

def E02_14_c3 : Prop :=
  ∀ (ρ : ℝ), 0 < ρ → ρ < 1 / 2 → 1 - Lex.Majority.jury (1 - ρ) 1 < ρ

def E02_14 : Prop :=
  E02_14_c1 ∧ E02_14_c2 ∧ E02_14_c3

theorem E02_14_holds : E02_14 := by
  unfold E02_14
  exact ⟨(by unfold E02_14_c1; exact @Lex.PersonalRights.forced_labour_rejected), (by unfold E02_14_c2; exact @Lex.PersonalRights.conscription_not_justified), (by unfold E02_14_c3; exact @Lex.Adjudication.lay_panel_capture)⟩

def E02_15_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (cap : W.Being → Prop) (a b : W.Being), a ≠ b → cap a → cap b → C.chance a = C.chance b → ∀ (_inst : Nonempty C.State) (d f : C.Law) (x y : ℝ), y < x → (∀ (s : C.State), C.welfare f s a = x) → (∀ (s : C.State), C.welfare f s b = y) → (∀ (s : C.State), C.welfare d s a + C.welfare d s b = x + y) → (∀ (s : C.State), C.classSum (fun s' => C.welfare d s' a) s = C.classSum (fun s' => C.welfare d s' b) s) → (∀ (c : W.Being), c ≠ a → c ≠ b → ∀ (s : C.State), C.welfare d s c = C.welfare f s c) → C.SuperiorAPG cap d f

def E02_15_c2 : Prop :=
  Lex.Contract.JustifiedWithin (W := Lex.EqualRights.Worlds.world Lex.EqualRights.Worlds.Indivisible.cap) (C := Lex.EqualRights.Worlds.Indivisible.C) {l | Lex.EqualRights.Worlds.Indivisible.C.EqualRights l} Lex.EqualRights.Worlds.Indivisible.Law.lot

def E02_15_c3 : Prop :=
  ∀ (compt : Lex.EqualRights.Worlds.Indivisible.C.State → (Lex.EqualRights.Worlds.world Lex.EqualRights.Worlds.Indivisible.cap).Being → Prop) (lift : Lex.EqualRights.Worlds.Indivisible.C.Law → (Lex.EqualRights.Worlds.world Lex.EqualRights.Worlds.Indivisible.cap).Being → (Lex.EqualRights.Worlds.world Lex.EqualRights.Worlds.Indivisible.cap).Liberty → Lex.EqualRights.Worlds.Indivisible.C.Law) (t : ℝ), Lex.EqualRights.Worlds.Indivisible.Law.u ∈ Lex.MinCascade.undom [Lex.EqualRights.Worlds.Indivisible.C.VeiledProtects, Lex.EqualRights.Worlds.Indivisible.C.FreedomTest compt, Lex.EqualRights.Worlds.Indivisible.C.Floor t] (Lex.StepOrder.J Lex.EqualRights.Worlds.Indivisible.C) ∧ Lex.EqualRights.Worlds.Indivisible.Law.u ∉ Lex.StepsMin.orderMin Lex.EqualRights.Worlds.Indivisible.C compt lift t

def E02_15 : Prop :=
  E02_15_c1 ∧ E02_15_c2 ∧ E02_15_c3

theorem E02_15_holds : E02_15 := by
  unfold E02_15
  exact ⟨(by unfold E02_15_c1; exact @Lex.EqualRightsAPG.draw_superiorAPG_fixed), (by unfold E02_15_c2; exact @Lex.EqualRights.Worlds.Indivisible.justifiedWithin_lot), (by unfold E02_15_c3; exact @Lex.StepsMin.Ind.step4_needed)⟩

def E02_16_c1 : Prop :=
  ∀ (cd cv x : ℝ), cv ≤ x → x ≤ cd → cv < cd → 0 ≤ cd - x ∧ 0 ≤ x - cv ∧ 0 < cd - x + (x - cv)

def E02_16_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lD lB : C.Law), lB ∈ C.feasible → (∀ (s : C.State) (b : W.Being), C.welfare lD s b ≤ C.welfare lB s b) → (∃ s b, C.welfare lD s b < C.welfare lB s b) → ¬C.Justified lD

def E02_16 : Prop :=
  E02_16_c1 ∧ E02_16_c2

theorem E02_16_holds : E02_16 := by
  unfold E02_16
  exact ⟨(by unfold E02_16_c1; exact @Lex.Defence.buyout_gains), (by unfold E02_16_c2; exact @Lex.Defence.buyout_not_justified)⟩

def E02_17_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (P : Finset W.Being) (l l' : C.Law), C.Harmless D P l l' → l' ∈ C.feasible → ¬C.Justified l

def E02_17_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (P : Finset W.Being) (l : C.Law) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (b : W.Being) (x : W.Liberty), ¬C.free l b x → lift l b x ∈ C.feasible → C.Harmless D P l (lift l b x) → ¬C.WeighedFreedomStrict compt lift l

def E02_17_c3 : Prop :=
  Lex.Family.Small.plM.Harmless Lex.Family.Small.plM.noDisapproval {0, 1, 2} Bool.false Bool.true ∧ ¬Lex.Family.Small.plM.Justified Bool.false ∧ Lex.Family.Small.shM.Superior Bool.true Bool.false

def E02_17_c4 : Prop :=
  Lex.Family.Small.accM.Harmless Lex.Family.Small.accD {0, 2} Bool.false Bool.true ∧ ¬Lex.Family.Small.accM.Justified Bool.false ∧ Lex.Family.Small.accM.Justified Bool.true ∧ ¬Lex.Family.Small.accM.WeighedFreedomStrict (fun x x_1 => True) (fun x x_1 x_2 => Bool.true) Bool.false

def E02_17_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (l l' : C.Law) (m : C.State → ℝ) (w0 : ℝ), (∀ b ∈ G, C.chance b = w0) → (∀ (s : C.State), ∀ b ∈ G, C.welfare l' s b = m s) → (∀ (s : C.State), ∑ b ∈ G, C.welfare l s b ≤ ↑G.card * m s) → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b = C.welfare l' s b) → (∃ s₀, ∃ b₀ ∈ G, C.welfare l s₀ b₀ < m s₀) → C.Superior l' l

def E02_17 : Prop :=
  E02_17_c1 ∧ E02_17_c2 ∧ E02_17_c3 ∧ E02_17_c4 ∧ E02_17_c5

theorem E02_17_holds : E02_17 := by
  unfold E02_17
  exact ⟨(by unfold E02_17_c1; exact @Lex.Contract.Harmless.not_justified), (by unfold E02_17_c2; exact @Lex.Contract.Harmless.not_weighedFreedomStrict), (by unfold E02_17_c3; exact @Lex.Family.Small.plural_world), (by unfold E02_17_c4; exact @Lex.Family.Small.access_world), (by unfold E02_17_c5; exact @Lex.Family.equal_shares_superior)⟩

def E02_18_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (x : W.Liberty), ¬C.free l b x → lift l b x ∈ C.feasible → (∀ᶠ (T : ℕ) in Filter.atTop, C.protection l (lift l b x) b T ≤ C.chance b * C.holderValue compt l (lift l b x) b + C.othersValue l (lift l b x) b T) → ¬C.WeighedFreedomStrict compt lift l

def E02_18_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (x : W.Liberty), ¬C.free l b x → lift l b x ∈ C.feasible → D.Only l (lift l b x) b → (∀ (s : C.State), ¬compt s b → C.welfare l s b ≤ C.welfare (lift l b x) s b) → ¬C.WeighedFreedomStrict compt lift l ∧ ¬C.ExAnteFreedomStrict compt lift l

def E02_18_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (I : Lex.Institutions C) (t : ℝ), (∃ l' ∈ C.cascadeSuffering, C.WeighedFreedomStrict I.competent I.lift l') → ∀ (l : C.Law) (b : W.Being) (x : W.Liberty), ¬C.free l b x → I.lift l b x ∈ C.feasible → D.Only l (I.lift l b x) b → (∀ (s : C.State), ¬I.competent s b → C.welfare l s b ≤ C.welfare (I.lift l b x) s b) → l ∉ C.Cascade I t

def E02_18_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (I : Lex.Institutions C) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (l : C.Law), (∀ (b : W.Being) (x : W.Liberty), C.free l b x) → C.WeighedFreedomStrict I.competent I.lift l ∧ l ∈ C.PaternalismRules I.toLiberties bySurrender irreversible

def E02_18 : Prop :=
  E02_18_c1 ∧ E02_18_c2 ∧ E02_18_c3 ∧ E02_18_c4

theorem E02_18_holds : E02_18 := by
  unfold E02_18
  exact ⟨(by unfold E02_18_c1; exact @Lex.PersonalRights.ban_fails_of_weighing), (by unfold E02_18_c2; exact @Lex.PersonalRights.selfRegarding_curtailment_fails), (by unfold E02_18_c3; exact @Lex.PersonalRights.selfRegarding_not_in_cascade), (by unfold E02_18_c4; exact @Lex.PersonalRights.soft_measure_passes)⟩

def E02_20_c1 : Prop :=
  ∀ (ι : Type) (σ : ι → ℝ) (φ : ℝ → ℝ) [inst : DecidableEq ι] (P Q : Lex.Population.Prospect ι) (x j : ι),
    x ∈ P.ex →
      j ∉ P.ex →
        Q.ex = Insert.insert j P.ex →
          (∀ i ∈ P.ex, i ≠ x → Lex.Population.mean φ Q i = Lex.Population.mean φ P i) →
            0 ≤ σ x →
              0 ≤ σ j →
                Lex.Population.mean φ P x ≤ Lex.Population.mean φ Q x →
                  ∀ (z : ℝ), φ z ≤ Lex.Population.mean φ Q j → Lex.Population.cl σ φ z P ≤ Lex.Population.cl σ φ z Q

def E02_20_c2 : Prop :=
  ∀ (ι : Type) (σ : ι → ℝ) (φ : ℝ → ℝ) [inst : DecidableEq ι] (P Q : Lex.Population.Prospect ι) (x j : ι),
    x ∈ P.ex →
      j ∉ P.ex →
        Q.ex = Insert.insert j P.ex →
          (∀ i ∈ P.ex, i ≠ x → Lex.Population.mean φ Q i = Lex.Population.mean φ P i) →
            ∀ (z : ℝ),
              Lex.Population.cl σ φ z Q =
                Lex.Population.cl σ φ z P + σ x * (Lex.Population.mean φ Q x - Lex.Population.mean φ P x) +
                  σ j * (Lex.Population.mean φ Q j - φ z)

def E02_20_c3 : Prop :=
  ∀ (ι : Type) (σ : ι → ℝ) (φ : ℝ → ℝ) [inst : DecidableEq ι],
    Monotone φ →
      ∀ (P Q : Lex.Population.Prospect ι) (x j : ι),
        x ∈ P.ex →
          j ∉ P.ex →
            Q.ex = Insert.insert j P.ex →
              (∀ i ∈ P.ex, i ≠ x → Lex.Population.mean φ Q i = Lex.Population.mean φ P i) →
                0 ≤ σ x →
                  0 ≤ σ j →
                    ∀ (a g s w z : ℝ),
                      Lex.Population.mean φ P x = φ a →
                        Lex.Population.mean φ Q x = φ (a + g - s) →
                          Lex.Population.mean φ Q j = φ (w + s) →
                            s ≤ g → z ≤ w + s → Lex.Population.cl σ φ z P ≤ Lex.Population.cl σ φ z Q

def E02_20 : Prop :=
  E02_20_c1 ∧ E02_20_c2 ∧ E02_20_c3

theorem E02_20_holds : E02_20 := by
  unfold E02_20
  exact ⟨(by unfold E02_20_c1; exact @Lex.Population.liberty_to_create), (by unfold E02_20_c2; exact @Lex.Population.cl_create_change), (by unfold E02_20_c3; exact @Lex.Population.support_allows_creation)⟩

def E02_21_c1 : Prop :=
  ∀ (ι : Type) (σ : ι → ℝ) (φ : ℝ → ℝ) [inst : DecidableEq ι] (P Q : Lex.Population.Prospect ι) (x j : ι),
    x ∈ P.ex →
      j ∉ P.ex →
        Q.ex = Insert.insert j P.ex →
          (∀ i ∈ P.ex, i ≠ x → Lex.Population.mean φ Q i = Lex.Population.mean φ P i) →
            0 ≤ σ x →
              0 ≤ σ j →
                Lex.Population.mean φ P x ≤ Lex.Population.mean φ Q x →
                  ∀ (z : ℝ), φ z ≤ Lex.Population.mean φ Q j → Lex.Population.cl σ φ z P ≤ Lex.Population.cl σ φ z Q

def E02_21_c2 : Prop :=
  ∀ (ι : Type) (σ : ι → ℝ) (φ : ℝ → ℝ) [inst : DecidableEq ι],
    Monotone φ →
      ∀ (P Q : Lex.Population.Prospect ι) (x j : ι),
        x ∈ P.ex →
          j ∉ P.ex →
            Q.ex = Insert.insert j P.ex →
              (∀ i ∈ P.ex, i ≠ x → Lex.Population.mean φ Q i = Lex.Population.mean φ P i) →
                0 ≤ σ x →
                  0 ≤ σ j →
                    ∀ (a g s w z : ℝ),
                      Lex.Population.mean φ P x = φ a →
                        Lex.Population.mean φ Q x = φ (a + g - s) →
                          Lex.Population.mean φ Q j = φ (w + s) →
                            s ≤ g → z ≤ w + s → Lex.Population.cl σ φ z P ≤ Lex.Population.cl σ φ z Q

def E02_21 : Prop :=
  E02_21_c1 ∧ E02_21_c2

theorem E02_21_holds : E02_21 := by
  unfold E02_21
  exact ⟨(by unfold E02_21_c1; exact @Lex.Population.liberty_to_create), (by unfold E02_21_c2; exact @Lex.Population.support_allows_creation)⟩

def E02_22_c1 : Prop :=
  ∀ (ι : Type) (σ : ι → ℝ) (φ : ℝ → ℝ) [inst : DecidableEq ι] (P Q : Lex.Population.Prospect ι) (x j : ι),
    x ∈ P.ex →
      j ∉ P.ex →
        Q.ex = Insert.insert j P.ex →
          (∀ i ∈ P.ex, i ≠ x → Lex.Population.mean φ Q i = Lex.Population.mean φ P i) →
            0 ≤ σ x →
              0 ≤ σ j →
                Lex.Population.mean φ P x ≤ Lex.Population.mean φ Q x →
                  ∀ (z : ℝ), φ z ≤ Lex.Population.mean φ Q j → Lex.Population.cl σ φ z P ≤ Lex.Population.cl σ φ z Q

def E02_22_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lA lB : C.Law) (x : W.Being),
    lA ∈ C.feasible →
      (∀ (s : C.State), C.welfare lB s x ≤ C.welfare lA s x) →
        (∃ s, C.welfare lB s x < C.welfare lA s x) →
          (∀ (s : C.State) (b : W.Being), b ≠ x → C.welfare lB s b ≤ C.welfare lA s b) → ¬C.Justified lB

def E02_22 : Prop :=
  E02_22_c1 ∧ E02_22_c2

theorem E02_22_holds : E02_22 := by
  unfold E02_22
  exact ⟨(by unfold E02_22_c1; exact @Lex.Population.liberty_to_create), (by unfold E02_22_c2; exact @Lex.Population.ban_before_onset_rejected)⟩

def E02_23_c1 : Prop :=
  ∀ (ι : Type) (σ : ι → ℝ) (φ : ℝ → ℝ) [inst : DecidableEq ι] (P Q : Lex.Population.Prospect ι) (x j : ι),
    x ∈ P.ex →
      j ∉ P.ex →
        Q.ex = Insert.insert j P.ex →
          (∀ i ∈ P.ex, i ≠ x → Lex.Population.mean φ Q i = Lex.Population.mean φ P i) →
            0 ≤ σ x →
              0 ≤ σ j →
                Lex.Population.mean φ P x ≤ Lex.Population.mean φ Q x →
                  ∀ (z : ℝ), φ z ≤ Lex.Population.mean φ Q j → Lex.Population.cl σ φ z P ≤ Lex.Population.cl σ φ z Q

def E02_23 : Prop :=
  E02_23_c1

theorem E02_23_holds : E02_23 := by
  unfold E02_23
  exact (by unfold E02_23_c1; exact @Lex.Population.liberty_to_create)

def E02_24_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lA lB : C.Law) (x : W.Being),
    lA ∈ C.feasible →
      (∀ (s : C.State), C.welfare lB s x ≤ C.welfare lA s x) →
        (∃ s, C.welfare lB s x < C.welfare lA s x) →
          (∀ (s : C.State) (b : W.Being), b ≠ x → C.welfare lB s b ≤ C.welfare lA s b) → ¬C.Justified lB

def E02_24_c2 : Prop :=
  ∀ (K : Type) (X : Lex.Standing.Candidates K) (st : X.U → ℝ), X.ByCap st → ∃ I, IsUpperSet I ∧ ∀ (u : X.U), 0 < st u ↔ X.cap u ∈ I

def E02_24_c3 : Prop :=
  ∀ (K : Type) (X : Lex.Standing.Candidates K) (st : X.U → ℝ), X.ByCap st → ∀ (u u' : X.U), X.cap u = X.cap u' → (0 < st u ↔ 0 < st u')

def E02_24_c4 : Prop :=
  ∀ (K : Type) (X : Lex.Standing.Candidates K) (θ : K → ℝ) (st : X.U → ℝ), (∀ (u : X.U), 0 < st u ↔ θ (X.kind u) ≤ X.cap u) → ∀ (u u' : X.U), X.cap u = X.cap u' → θ (X.kind u) ≤ X.cap u → X.cap u' < θ (X.kind u') → ¬X.ByCap st

def E02_24 : Prop :=
  E02_24_c1 ∧ E02_24_c2 ∧ E02_24_c3 ∧ E02_24_c4

theorem E02_24_holds : E02_24 := by
  unfold E02_24
  exact ⟨(by unfold E02_24_c1; exact @Lex.Population.ban_before_onset_rejected), (by unfold E02_24_c2; exact @Lex.Standing.onset_threshold), (by unfold E02_24_c3; exact @Lex.Standing.onset_same), (by unfold E02_24_c4; exact @Lex.Standing.perKind_not_byCap)⟩

def E02_25_c1 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (a b c d : ℝ), 0 ≤ c → c ≤ d → b - d ≤ a - c → φ a + φ (b - d) ≤ φ (a - c) + φ b

def E02_25_c2 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (a b c d : ℝ), 0 ≤ d → d ≤ c → a - c ≤ b - d → φ (a - c) + φ b ≤ φ a + φ (b - d)

def E02_25_c3 : Prop :=
  (1 : ℝ) + (1 : ℝ) < (0 : ℝ) + (3 : ℝ) ∧
    Min.min (0 : ℝ) (1 : ℝ) + Min.min (3 : ℝ) (1 : ℝ) < Min.min (1 : ℝ) (1 : ℝ) + Min.min (1 : ℝ) (1 : ℝ)

def E02_25 : Prop :=
  E02_25_c1 ∧ E02_25_c2 ∧ E02_25_c3

theorem E02_25_holds : E02_25 := by
  unfold E02_25
  exact ⟨(by unfold E02_25_c1; exact @Lex.Population.protect_after_onset), (by unfold E02_25_c2; exact @Lex.Population.permit_when_burden_exceeds), (by unfold E02_25_c3; exact @Lex.Population.abortion_split)⟩

def E02_26_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lP lB : C.Law) (k b : W.Being) (dmg : C.State → Prop), Lex.PersonalRights.RunsOn C lP lB k b dmg → lB ∈ C.feasible → ¬C.Justified lP

def E02_26_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lP lB : C.Law) (k b : W.Being) (dmg : C.State → Prop), Lex.PersonalRights.RunsOn C lP lB k b dmg → C.HarmInBadHands lP lB k b

def E02_26_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lP lB : C.Law) (k t : W.Being), C.HarmInBadHands lP lB k t → lB ∈ C.feasible → ¬C.Justified lP

def E02_26_c4 : Prop :=
  Lex.Lineages.M.world.substrate 3 = Lex.Substrate.cyber ∧ (Lex.PersonalRights.RunsOn Lex.PersonalRights.Models.runsM Bool.false Bool.true 0 3 fun s => s = 0) ∧ ¬Lex.PersonalRights.Models.runsM.Justified Bool.false ∧ Lex.BadMinority Lex.PersonalRights.Models.runsM

def E02_26 : Prop :=
  E02_26_c1 ∧ E02_26_c2 ∧ E02_26_c3 ∧ E02_26_c4

theorem E02_26_holds : E02_26 := by
  unfold E02_26
  exact ⟨(by unfold E02_26_c1; exact @Lex.PersonalRights.substrate_damage_rejected), (by unfold E02_26_c2; exact @Lex.PersonalRights.RunsOn.harmInBadHands), (by unfold E02_26_c3; exact @Lex.PersonalRights.killing_rejected), (by unfold E02_26_c4; exact @Lex.PersonalRights.Models.substrate_model)⟩

def E02_27_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ), C.Exception lS lR o G A hon → ∀ (lo hi : ℝ), C.Banded lS lR lo hi → lo < hi → ∀ (q e S D : ℝ), C.honestTotal o hon ≤ (C.mass - C.pBad o) * Lex.PersonalRights.useGain q e S D → 0 ≤ Lex.PersonalRights.useGain q e S D → 0 < A → Lex.PersonalRights.tortureBound q e S D A < C.pBad o / C.mass → C.Superior lR lS

def E02_27_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ), C.Exception lS lR o G A hon → ∀ (lo hi : ℝ), C.Banded lS lR lo hi → lo < hi → ∀ (q e S D : ℝ), C.honestTotal o hon ≤ (C.mass - C.pBad o) * Lex.PersonalRights.useGain q e S D → 0 ≤ q → (1 - e) * S ≤ D → 0 < A → C.Superior lR lS

def E02_27_c3 : Prop :=
  (Lex.PersonalRights.Models.tM 4 (by norm_num)).Superior Bool.false Bool.true

def E02_27_c4 : Prop :=
  (Lex.PersonalRights.Models.tM 1
          (by norm_num)).Superior
      Bool.true Bool.false ∧
    ¬(Lex.PersonalRights.Models.tM 1
              (by norm_num)).Justified
          Bool.false ∧
      Lex.BadMinority
          (Lex.PersonalRights.Models.tM 1
            (by norm_num)) ∧
        ¬Lex.PersonalRights.tortureBound (1 / 3) 0 6 3 1 <
            (Lex.PersonalRights.Models.tM 1
                    (by norm_num)).pBad
                0 /
              (Lex.PersonalRights.Models.tM 1
                  (by norm_num)).mass

def E02_27_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lT lF : C.Law), lF ∈ C.feasible → C.ParetoBetter lF lT → ¬C.Justified lT

def E02_27_c6 : Prop :=
  ∀ (S : Set Lex.RulesAbove.PairModel),
    (∀ M ∈ S,
        (∃ (T : Lex.RankedRules.Torture M.C M.lP M.lB), T.Unreliable) ∨
          ∃ (I : Lex.Unverifiable.CertInstance M), 1 - I.e ≤ I.breakEven) →
      Lex.PremiseUT.UT S

def E02_27_c7 : Prop :=
  ∀ (S : Set Lex.RulesAbove.PairModel),
    S.Nonempty →
      (∀ M ∈ S,
          (∃ (T : Lex.RankedRules.Torture M.C M.lP M.lB), T.Unreliable) ∨
            ∃ (I : Lex.Unverifiable.CertInstance M), 1 - I.e ≤ I.breakEven) →
        Lex.RulesAbove.PairModel.PermRejected S ∧
          ¬Lex.RulesAbove.PairModel.BanRejected S ∧
            (∀ M ∈ S, M.C.Superior M.lB M.lP) ∧ ∀ M ∈ S, Lex.RankedRules.Verdict M.C M.lB M.lP

def E02_27_c8 : Prop :=
  ∀ (S : Set Lex.RulesAbove.PairModel), S.Nonempty → Lex.PremiseUT.UT S → Lex.RulesAbove.PairModel.PermRejected S ∧ ¬Lex.RulesAbove.PairModel.BanRejected S ∧ (∀ M ∈ S, M.C.Superior M.lB M.lP) ∧ ∀ M ∈ S, Lex.RankedRules.Verdict M.C M.lB M.lP

def E02_27_c9 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind), (∀ (b : Fin 3), kd b ≠ Lex.Kind.animal) → ∃ M, M.C.Superior M.lP M.lB ∧ ¬Lex.PremiseUT.Unreliable M ∧ ∀ (S : Set Lex.RulesAbove.PairModel), Lex.PremiseUT.UT S → M ∉ S

def E02_27_c10 : Prop :=
  ∀ (S : Set Lex.RulesAbove.PairModel), Lex.PremiseUT.UT S → ∀ M ∈ S, ¬M.DeepSplit

def E02_27_c11 : Prop :=
  ∀ (A : Set ℝ), A.Nonempty → (Admission.Beats A AdmissionPremises.ban AdmissionPremises.permit ↔ A ⊆ Set.Iic 2)

def E02_27_c12 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (permits : C.Law → Prop), (∀ l ∈ C.feasible, permits l → ∃ l' ∈ C.feasible, ¬permits l' ∧ Lex.PremiseUT.Unreliable { W := W, C := C, lP := l, lB := l' }) → ∀ (l : C.Law), Lex.Contract.JustifiedWithin (C.TortureRule permits) l ↔ C.Justified l ∧ ¬permits l

def E02_27_c13 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lT lV : C.Law) (M : Lex.PremiseUT.Verification C lT lV), Lex.RankedRules.Verdict C lV lT

def E02_27_c14 : Prop :=
  ∀ (S : Set Lex.RulesAbove.PairModel), S.Nonempty → (∀ M ∈ S, Lex.PremiseUT.Unreliable M ∨ Nonempty (Lex.PremiseUT.Verification M.C M.lP M.lB)) → Lex.RulesAbove.PairModel.PermRejected S ∧ ¬Lex.RulesAbove.PairModel.BanRejected S

def E02_27_c15 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lT lR : C.Law) (R : Lex.TortureSanction.Regime C lT lR), (∀ (s : C.State) (b : W.Being), R.extra s b = 0 ∧ R.heavier s b = 0) → (∃ s b, 0 < R.gain s b) → C.Superior lR lT

def E02_27_c16 : Prop :=
  ∀ (φ : ℝ → ℝ),
    Lex.Chooser φ →
      ∀ (pT pR wT wR y : ℝ),
        0 ≤ pR →
          0 < wT →
            0 ≤ wR →
              wR ≤ wT → pR * wR = pT * wT → pT * φ (y - wT) + (1 - pT) * φ y ≤ pR * φ (y - wR) + (1 - pR) * φ y

def E02_27_c17 : Prop :=
  (1 / 2 : ℝ) * (0 : ℝ) + (1 / 2 : ℝ) * (-3 : ℝ) > (1 / 2 : ℝ) * (-2 : ℝ) + (1 / 2 : ℝ) * (-3 / 2 : ℝ) ∧
    (1 / 2 : ℝ) * Min.min (0 : ℝ) (-2 : ℝ) + (1 / 2 : ℝ) * Min.min (-3 : ℝ) (-2 : ℝ) <
      (1 / 2 : ℝ) * Min.min (-2 : ℝ) (-2 : ℝ) + (1 / 2 : ℝ) * Min.min (-3 / 2 : ℝ) (-2 : ℝ)

def E02_27_c18 : Prop :=
  ∀ (α : Type) (Ps : List (α → Prop)) (a b : α) (P Q : α → Prop), P ∈ Ps → Q ∈ Ps → P a → ¬P b → Q b → ¬Q a → Lex.MinCascade.undom Ps {a, b} = {a, b}

def E02_27_c19 : Prop :=
  ∀ (Ω : Type) (V : Type) (Λ : Type) (Pf : Type) (inst : Fintype Ω) (inst_1 : Fintype V) (inst_2 : Fintype Pf) (inst_3 : DecidableEq Pf) (μ : Ω → ℝ) (w : V → ℝ) (u : Ω → V → Λ → ℝ) (ballot : Ω → Pf) (rank : Pf → V → Λ → Fin 2) (L sX sY : ℝ) (s : Λ → ℝ), Lex.Inst.QuotaBand.TwoLevel u ballot rank L s → 0 < sY → sY ≤ sX → (∀ (l : Λ), s l = sX ∨ s l = sY) → ∀ (P : Pf → Λ), (∀ (Q : Pf → Λ), ¬Lex.ProcedureContract.PSup μ w u ballot Q P) ↔ ∀ (Q : Pf → Λ), ¬((Lex.Inst.QuotaBand.U μ ballot w rank s P ≤ Lex.Inst.QuotaBand.U μ ballot w rank s Q ∧ Lex.Inst.QuotaBand.N μ ballot w rank P ≤ Lex.Inst.QuotaBand.N μ ballot w rank Q) ∧ (Lex.Inst.QuotaBand.U μ ballot w rank s P < Lex.Inst.QuotaBand.U μ ballot w rank s Q ∨ Lex.Inst.QuotaBand.N μ ballot w rank P < Lex.Inst.QuotaBand.N μ ballot w rank Q))

def E02_27 : Prop :=
  E02_27_c1 ∧ E02_27_c2 ∧ E02_27_c3 ∧ E02_27_c4 ∧ E02_27_c5 ∧ E02_27_c6 ∧ E02_27_c7 ∧ E02_27_c8 ∧ E02_27_c9 ∧ E02_27_c10 ∧ E02_27_c11 ∧ E02_27_c12 ∧ E02_27_c13 ∧ E02_27_c14 ∧ E02_27_c15 ∧ E02_27_c16 ∧ E02_27_c17 ∧ E02_27_c18 ∧ E02_27_c19

theorem E02_27_holds : E02_27 := by
  unfold E02_27
  exact ⟨(by unfold E02_27_c1; exact @Lex.PersonalRights.torture_rule_superior), (by unfold E02_27_c2; exact @Lex.PersonalRights.torture_rule_superior_unreliable), (by unfold E02_27_c3; exact @Lex.PersonalRights.Models.abuse_rule_superior), (by unfold E02_27_c4; exact @Lex.PersonalRights.Models.bomb_model), (by unfold E02_27_c5; exact @Lex.PersonalRights.torture_punishment_rejected), (by unfold E02_27_c6; exact @Lex.Unverifiable.ut_of_nv), (by unfold E02_27_c7; exact @Lex.Unverifiable.ban_derived_of_nv), (by unfold E02_27_c8; exact @Lex.PremiseUT.ban_derived), (by unfold E02_27_c9; exact @Lex.PremiseUT.bomb_excluded), (by unfold E02_27_c10; exact @Lex.PremiseUT.no_deepSplit), (by unfold E02_27_c11; exact @Lex.PremiseUT.ban_beats_iff), (by unfold E02_27_c12; exact @Lex.PremiseUT.rule_idle_of_UT), (by unfold E02_27_c13; exact @Lex.PremiseUT.Verification.verdict), (by unfold E02_27_c14; exact @Lex.PremiseUT.ban_derived_with_verification), (by unfold E02_27_c15; exact @Lex.TortureSanction.Regime.superior_of_ds), (by unfold E02_27_c16; exact @Lex.TortureSanction.certainty_over_severity), (by unfold E02_27_c17; exact @Lex.TortureSanction.residue_split), (by unfold E02_27_c18; exact @Lex.MinCascade.undom_conflict), (by unfold E02_27_c19; exact @Lex.Inst.QuotaBand.unrejected_iff_pareto_extremes)⟩

def E02_28_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (K : Lex.Control C) (l : C.Law), C.Justified l → Lex.Checks.CheckPremiseC C holder K → ∀ (a : C.Act), C.coercive a → ∃ o o', ¬K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a

def E02_28_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (lP lW : C.Law) (R : Lex.Checks.Remedy C holder lP lW), R.Progressive → R.Worth → C.Superior lW lP ∧ (lW ∈ C.feasible → ¬C.Justified lP)

def E02_28_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (lP lW : C.Law) (R : Lex.Checks.Remedy C holder lP lW), (∀ (s : C.State), C.bad s (holder R.acting) → C.bad s (holder R.checking)) → ¬C.Superior lW lP

def E02_28_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (lP lW : C.Law) (R : Lex.Checks.Remedy C holder lP lW), (∀ (s : C.State), C.bad s (holder R.acting) → C.bad s (holder R.checking)) → ¬C.Superior lW lP

def E02_28 : Prop :=
  E02_28_c1 ∧ E02_28_c2 ∧ E02_28_c3 ∧ E02_28_c4

theorem E02_28_holds : E02_28 := by
  unfold E02_28
  exact ⟨(by unfold E02_28_c1; exact @Lex.Policing.search_needs_concurrence), (by unfold E02_28_c2; exact @Lex.Policing.warrant_superior), (by unfold E02_28_c3; exact @Lex.Cyberspace.host_consent_no_warrant), (by unfold E02_28_c4; exact @Lex.Checks.dependent_warrant_not_superior)⟩

def E02_29_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (lP lW : C.Law) (R : Lex.Checks.Remedy C holder lP lW), R.Progressive → R.Worth → C.Superior lW lP ∧ (lW ∈ C.feasible → ¬C.Justified lP)

def E02_29_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W), C.EqualBadChance → ∀ (holder : C.Office → W.Being) (lP lW : C.Law) (R : Lex.Checks.Remedy C holder lP lW), W.actor (holder R.acting) → W.actor (holder R.checking) → Lex.Checks.Independent C (holder R.acting) (holder R.checking) → ∀ (κ : W.Being → ℝ), (∀ (s : C.State) (b : W.Being), R.cost s b = κ b) → (R.Worth ↔ ∑ b ∈ R.affected, C.chance b * κ b < Lex.Checks.badChance C (holder R.acting) * (1 - Lex.Checks.badChance C (holder R.acting)) * R.harmMass)

def E02_29_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (lP lW : C.Law) (R : Lex.Checks.Remedy C holder lP lW), R.gain < R.burden → ¬C.Superior lW lP

def E02_29_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (lP lW : C.Law) (R : Lex.Checks.Remedy C holder lP lW), (∀ (s : C.State), C.bad s (holder R.acting) → C.bad s (holder R.checking)) → ¬C.Superior lW lP

def E02_29 : Prop :=
  E02_29_c1 ∧ E02_29_c2 ∧ E02_29_c3 ∧ E02_29_c4

theorem E02_29_holds : E02_29 := by
  unfold E02_29
  exact ⟨(by unfold E02_29_c1; exact @Lex.Policing.warrant_superior), (by unfold E02_29_c2; exact @Lex.Policing.warrant_worth_iff), (by unfold E02_29_c3; exact @Lex.Policing.exigent_no_warrant), (by unfold E02_29_c4; exact @Lex.Checks.dependent_warrant_not_superior)⟩

def E02_30_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ), C.Exception lS lR o G A hon → ∀ (lo hi : ℝ), C.Banded lS lR lo hi → lo < hi → (∀ (s : C.State), ¬C.bad s o → hon s ≤ 0) → 0 < A → lR ∈ C.feasible → C.Superior lR lS ∧ ¬C.Justified lS

def E02_30_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W), Lex.BadMinority C → ∀ (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ), C.Exception lS lR o G A hon → ∀ (lo hi : ℝ), C.Banded lS lR lo hi → lo < hi → 0 ≤ A → ∀ (Srch : Finset W.Being), (∀ b ∈ Srch, W.actor b) → Srch.Nonempty → ∀ (h c : ℝ), 0 ≤ h → 0 < c → h ≤ c → (∀ (s : C.State), ¬C.bad s o → hon s = h * C.badCount Srch s - c * ↑Srch.card) → lR ∈ C.feasible → C.Superior lR lS ∧ ¬C.Justified lS

def E02_30_c3 : Prop :=
  ∀ (n π h c : ℝ), 0 < n → (0 < Lex.Policing.searchAllNet n π h c ↔ c < π * h)

def E02_30_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ), C.Exception lS lR o G A hon → ∀ (lo hi : ℝ), C.Banded lS lR lo hi → lo < hi → ∀ (h' : ℝ), (∀ (s : C.State), ¬C.bad s o → hon s ≤ h') → 0 ≤ h' → 0 < A → h' / (h' + A) < C.pBad o / C.mass → C.Superior lR lS

def E02_30_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W), Lex.BadMinority C → ∀ (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ), C.Exception lS lR o G A hon → ∀ (lo hi : ℝ), C.Banded lS lR lo hi → lo < hi → 0 ≤ A → ∀ (Srch : Finset W.Being), (∀ b ∈ Srch, W.actor b) → Srch.Nonempty → ∀ (h c : ℝ), 0 ≤ h → 0 < c → h ≤ c → (∀ (s : C.State), ¬C.bad s o → hon s = h * C.badCount Srch s - c * ↑Srch.card) → lR ∈ C.feasible → C.Superior lR lS ∧ ¬C.Justified lS

def E02_30 : Prop :=
  E02_30_c1 ∧ E02_30_c2 ∧ E02_30_c3 ∧ E02_30_c4 ∧ E02_30_c5

theorem E02_30_holds : E02_30 := by
  unfold E02_30
  exact ⟨(by unfold E02_30_c1; exact @Lex.Policing.massSurveillance_rejected), (by unfold E02_30_c2; exact @Lex.Policing.massSurveillance_rejected_G3), (by unfold E02_30_c3; exact @Lex.Policing.searchAll_pays_iff), (by unfold E02_30_c4; exact @Lex.Policing.massSurveillance_above_bound), (by unfold E02_30_c5; exact @Lex.Derived.policing_mass_surveillance)⟩

def E02_31_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (a d : W.Being), l' ∈ C.feasible → Lex.Speech.Exposure C l l' a d → Lex.Speech.DirectHarmOnly C l l' d ∅ → ¬C.Justified l

def E02_31_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Lex.Concentration.Exposure C) (lC lS : C.Law) (G D Ds κ : ℝ), E.Gives lC G (G - D) → E.Gives lS (G - κ) (G - κ - Ds) → lS ∈ C.feasible → 0 ≤ Ds → Ds ≤ D → 0 ≤ κ → κ < E.p * (D - Ds) → ¬C.Justified lC

def E02_31_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Lex.Concentration.Exposure C) (lC lS : C.Law) (G D Ds κ : ℝ), E.Gives lC G (G - D) → E.Gives lS (G - κ) (G - κ - Ds) → lS ∈ C.feasible → 0 ≤ Ds → Ds ≤ D → 0 ≤ κ → κ < E.p * (D - Ds) → ¬C.Justified lC

def E02_31 : Prop :=
  E02_31_c1 ∧ E02_31_c2 ∧ E02_31_c3

theorem E02_31_holds : E02_31 := by
  unfold E02_31
  exact ⟨(by unfold E02_31_c1; exact @Lex.Policing.retention_rejected), (by unfold E02_31_c2; exact @Lex.Policing.dataStore_rejected), (by unfold E02_31_c3; exact @Lex.Concentration.Exposure.split_rejects_concentrated)⟩

def E02_32_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lL lM : C.Law), lM ∈ C.feasible → ∀ (lo hi : ℝ), C.Banded lL lM lo hi → lo < hi → (∀ᶠ (T : ℕ) in Filter.atTop, C.netGain lL lM T < 0) → ¬C.Justified lL

def E02_32_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lL lM : C.Law), lM ∈ C.feasible → ∀ (lo hi : ℝ), C.Banded lL lM lo hi → lo < hi → (∀ᶠ (T : ℕ) in Filter.atTop, C.netGain lL lM T < 0) → ¬C.Justified lL

def E02_32_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lL lM : C.Law), lM ∈ C.feasible → ∀ (lo hi : ℝ), C.Banded lL lM lo hi → lo < hi → (∀ᶠ (T : ℕ) in Filter.atTop, C.netGain lL lM T < 0) → ¬C.Justified lL

def E02_32 : Prop :=
  E02_32_c1 ∧ E02_32_c2 ∧ E02_32_c3

theorem E02_32_holds : E02_32 := by
  unfold E02_32
  exact ⟨(by unfold E02_32_c1; exact @Lex.Policing.lethal_force_rejected), (by unfold E02_32_c2; exact @Lex.Policing.robot_lethal_self_protection_rejected), (by unfold E02_32_c3; exact @Lex.Defences.lethal_for_property_rejected)⟩

def E02_33_c1 : Prop :=
  ∀ (m r r' f : ℝ), 0 ≤ f → r ≤ r' → Lex.Policing.abusePay m r f < 0 → Lex.Policing.abusePay m r' f < 0

def E02_33_c2 : Prop :=
  ∀ (m f : ℝ), 0 < m → 0 < Lex.Policing.abusePay m 0 f

def E02_33_c3 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal),
    ∃ (C : Lex.Contract (Lex.Worlds.pers 3 kd hna)) (lN : C.Law) (lR : C.Law),
      Lex.BadMinority C ∧ C.Banded lN lR (-1) 0 ∧ C.Superior lR lN ∧ ¬C.Justified lN ∧ C.Justified lR

def E02_33 : Prop :=
  E02_33_c1 ∧ E02_33_c2 ∧ E02_33_c3

theorem E02_33_holds : E02_33 := by
  unfold E02_33
  exact ⟨(by unfold E02_33_c1; exact @Lex.Policing.recording_deters_more), (by unfold E02_33_c2; exact @Lex.Policing.unrecorded_undeters), (by unfold E02_33_c3; exact @Lex.Policing.Models.recording_model)⟩

def E02_34_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lF lK : C.Law) (b : W.Being), Lex.PersonalRights.ConductSuffices C lF lK b → lK ∈ C.feasible → ¬C.Justified lF

def E02_34_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (r : W.Right) (b : W.Being), W.actor b → ¬∀ (s : C.State), ¬C.holds l b r ↔ C.bad s b

def E02_34_c3 : Prop :=
  Lex.PersonalRights.ConductSuffices Lex.PersonalRights.Models.forfM Bool.false Bool.true 0 ∧ ¬Lex.PersonalRights.Models.forfM.Justified Bool.false ∧ Lex.BadMinority Lex.PersonalRights.Models.forfM

def E02_34_c4 : Prop :=
  Lex.PersonalRights.Models.forfNM.Justified Bool.false ∧ ¬Lex.PersonalRights.ConductSuffices Lex.PersonalRights.Models.forfNM Bool.false Bool.true 0

def E02_34 : Prop :=
  E02_34_c1 ∧ E02_34_c2 ∧ E02_34_c3 ∧ E02_34_c4

theorem E02_34_holds : E02_34 := by
  unfold E02_34
  exact ⟨(by unfold E02_34_c1; exact @Lex.PersonalRights.forfeiture_rejected), (by unfold E02_34_c2; exact @Lex.DueProcess.no_right_names_bad), (by unfold E02_34_c3; exact @Lex.PersonalRights.Models.forfeiture_model), (by unfold E02_34_c4; exact @Lex.PersonalRights.Models.forfeiture_needed)⟩

def E02_35_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lF lK : C.Law) (b : W.Being), Lex.PersonalRights.ConductSuffices C lF lK b → lK ∈ C.feasible → ¬C.Justified lF

def E02_35 : Prop :=
  E02_35_c1

theorem E02_35_holds : E02_35 := by
  unfold E02_35
  exact (by unfold E02_35_c1; exact @Lex.PersonalRights.forfeiture_rejected)

def E02_36_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lF lK : C.Law) (b : W.Being), Lex.PersonalRights.ConductSuffices C lF lK b → lK ∈ C.feasible → ¬C.Justified lF

def E02_36 : Prop :=
  E02_36_c1

theorem E02_36_holds : E02_36 := by
  unfold E02_36
  exact (by unfold E02_36_c1; exact @Lex.PersonalRights.forfeiture_rejected)

def E02_37_c1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (V : ℝ), 0 < V → ∀ (x : ℝ), 0 ≤ x → Lex.Elections.tullockPay V x ((↑n - 1) * Lex.Elections.tullockSpend n V) ≤ Lex.Elections.tullockPay V (Lex.Elections.tullockSpend n V) ((↑n - 1) * Lex.Elections.tullockSpend n V)

def E02_37_c2 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (V : ℝ), ↑n * Lex.Elections.tullockSpend n V = (↑n - 1) * V / ↑n

def E02_37_c3 : Prop :=
  ∀ (V : ℝ), Filter.Tendsto (fun (n : ℕ) => ↑n * Lex.Elections.tullockSpend n V) Filter.atTop (nhds V)

def E02_37_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lD lR : C.Law) (K : Lex.Elections.Contest C lD lR) (_inst : Nonempty C.State), C.Superior lR lD

def E02_37_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lD lR : C.Law) (K : Lex.Elections.Contest C lD lR) (_inst : Nonempty C.State), lR ∈ C.feasible → ¬C.Justified lD

def E02_37_c6 : Prop :=
  Lex.Elections.Models.tlC.Superior Bool.false Bool.true ∧ ¬Lex.Elections.Models.tlC.Justified Bool.true ∧ 3 * Lex.Elections.tullockSpend 3 1 = 2 / 3

def E02_37_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (lD lR : C.Law) (w0 Δ ρ : ℝ)
    (o : W.Being),
    (Lex.PublicDebt.Audit C G lD lR w0 Δ ρ fun x => C.bad x o) →
      Δ * C.pBad o < C.mass * ρ → G.Nonempty → ¬C.Superior lR lD

def E02_37 : Prop :=
  E02_37_c1 ∧ E02_37_c2 ∧ E02_37_c3 ∧ E02_37_c4 ∧ E02_37_c5 ∧ E02_37_c6 ∧ E02_37_c7

theorem E02_37_holds : E02_37 := by
  unfold E02_37
  exact ⟨(by unfold E02_37_c1; exact @Lex.Elections.tullock_best), (by unfold E02_37_c2; exact @Lex.Elections.tullock_total), (by unfold E02_37_c3; exact @Lex.Elections.tullock_tendsto), (by unfold E02_37_c4; exact @Lex.Elections.Contest.rule_superior), (by unfold E02_37_c5; exact @Lex.Elections.Contest.discretion_not_justified), (by unfold E02_37_c6; exact @Lex.Elections.Models.tullock_model), (by unfold E02_37_c7; exact @Lex.Administration.discretion_kept)⟩

def E02_38_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (S : Lex.DueProcess.Sanctions C), Lex.DueProcess.Announced S → Lex.DueProcess.CostOnly S → ∀ (l : C.Law), C.Justified l → ∀ (s : C.State) (b : W.Being), S.sanction l s b ≤ S.prescribed l s b

def E02_38_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (S : Lex.DueProcess.Sanctions C), Lex.DueProcess.Announced S → ∀ (l : C.Law), C.act (S.prosp l) = C.act l

def E02_38_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (S : Lex.DueProcess.Sanctions C), Lex.DueProcess.Announced S → Lex.DueProcess.CostOnly S → ∀ (l : C.Law), S.Retroactive l → C.Superior (S.prosp l) l

def E02_38_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (S : Lex.DueProcess.Sanctions C), Lex.DueProcess.Announced S → Lex.DueProcess.CostOnly S → ∀ (l : C.Law), C.Justified l → ∀ (s : C.State) (b : W.Being), S.sanction l s b ≤ S.prescribed l s b

def E02_38 : Prop :=
  E02_38_c1 ∧ E02_38_c2 ∧ E02_38_c3 ∧ E02_38_c4

theorem E02_38_holds : E02_38 := by
  unfold E02_38
  exact ⟨(by unfold E02_38_c1; exact @Lex.DueProcess.nulla_poena), (by unfold E02_38_c2; exact @Lex.DueProcess.deters_nothing), (by unfold E02_38_c3; exact @Lex.DueProcess.prosp_superior), (by unfold E02_38_c4; exact @Lex.Derived.nulla_poena)⟩

def E02_39_c1 : Prop :=
  ∀ (A : Type) (h L : A → ℝ), Lex.Proportionality.MarginalDeterrence h L ↔ Lex.Proportionality.IncreasingInHarm h L

def E02_39_c2 : Prop :=
  ∀ (A : Type) (h L : A → ℝ) (a₀ : A) (S : ℝ), Lex.Proportionality.Uniform a₀ S L → ∀ (a a' : A), a ≠ a₀ → a' ≠ a₀ → h a < h a' → ¬Lex.Proportionality.MarginalDeterrence h L

def E02_39_c3 : Prop :=
  ∀ (A : Type) (h L g : A → ℝ) (a₀ : A) (S : ℝ), Lex.Proportionality.Uniform a₀ S L → (∀ (a a' : A), h a < h a' → g a < g a') → ∀ (a : A), (∀ (a' : A), Lex.Proportionality.net g L a' ≤ Lex.Proportionality.net g L a) → a ≠ a₀ → ∀ (a' : A), a' ≠ a₀ → h a' ≤ h a

def E02_39_c4 : Prop :=
  ∀ (n : ℕ) (P : Lex.Proportionality.Setting n),
    StrictMono P.gain →
      (2 : ℕ) ≤ n →
        ∀ (L : Lex.Proportionality.Sched n) (S : ℝ),
          (0 : ℝ) < S →
            Lex.Proportionality.Uniform (0 : Fin (n + (1 : ℕ))) S (↑L : Fin (n + (1 : ℕ)) → ℝ) →
              ¬P.contract3.Justified L

def E02_39_c5 : Prop :=
  ∀ (n : ℕ) (P : Lex.Proportionality.Setting n) (L : Lex.Proportionality.Sched n), P.Deters ↑L → L ≠ P.least → ¬P.contract3.Justified L

def E02_39_c6 : Prop :=
  ∀ (n : ℕ) (P : Lex.Proportionality.Setting n), P.DeterrencePays → Lex.BadMinority P.contract3 ∧ P.contract3.Justified P.least ∧ (∀ (L : Lex.Proportionality.Sched n), P.contract3.Justified L → P.Deters ↑L → L = P.least) ∧ ∀ (L : Lex.Proportionality.Sched n), L ≠ P.least → ∀ (T : ℕ), P.contract3.value T id L < P.contract3.value T id P.least

def E02_39_c7 : Prop :=
  ∀ (n : ℕ) (P : Lex.Proportionality.Setting n), StrictMono P.gain → Lex.Proportionality.IncreasingInHarm P.harm ↑P.least

def E02_39_c8 : Prop :=
  Lex.BadMinority Lex.CounterConst.flat.contract3 ∧
    Lex.CounterConst.flat.contract3.Justified Lex.CounterConst.flat.least ∧
      ¬Lex.Proportionality.IncreasingInHarm Lex.CounterConst.flat.harm ↑Lex.CounterConst.flat.least ∧
        ∀ (L : Lex.Proportionality.Sched 2),
          Lex.CounterConst.flat.contract3.Justified L →
            Lex.CounterConst.flat.Deters ↑L → ¬Lex.Proportionality.IncreasingInHarm Lex.CounterConst.flat.harm ↑L

def E02_39 : Prop :=
  E02_39_c1 ∧ E02_39_c2 ∧ E02_39_c3 ∧ E02_39_c4 ∧ E02_39_c5 ∧ E02_39_c6 ∧ E02_39_c7 ∧ E02_39_c8

theorem E02_39_holds : E02_39 := by
  unfold E02_39
  exact ⟨(by unfold E02_39_c1; exact @Lex.Proportionality.marginalDeterrence_iff), (by unfold E02_39_c2; exact @Lex.Proportionality.uniform_not_marginal), (by unfold E02_39_c3; exact @Lex.Proportionality.uniform_worst), (by unfold E02_39_c4; exact @Lex.Proportionality.Setting.uniform_not_justified3), (by unfold E02_39_c5; exact @Lex.Proportionality.Setting.not_justified_of_excess3), (by unfold E02_39_c6; exact @Lex.Proportionality.Setting.veil_chooses_least3), (by unfold E02_39_c7; exact @Lex.Proportionality.Setting.least_increasing), (by unfold E02_39_c8; exact @Lex.CounterConst.art42_least_not_increasing)⟩

def E02_40_c1 : Prop :=
  ∀ (Θ : Type) (X : Type) (Y : Type) (A : Type) (inst : Fintype Θ) (inst_1 : Fintype X) (inst_2 : Fintype Y) (inst_3 : Fintype A) (inst_4 : Nonempty A) (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) (M : X → Y → ℝ), Lex.Speech.Stochastic M → Lex.Speech.value π u (Lex.Speech.garble P M) ≤ Lex.Speech.value π u P

def E02_40_c2 : Prop :=
  ∀ (Θ : Type) (X : Type) (V : Type) (inst : Fintype Θ) (inst_1 : Fintype X) (inst_2 : Fintype V) (inst_3 : DecidableEq X) (π : Θ → ℝ) (u : Bool → Θ → ℝ) (P : Θ → X → ℝ) (R : X → V → ℝ), Lex.Speech.Stochastic R → ∀ (keep : X → V → Bool), Lex.Speech.value π u (Lex.Speech.garble (Lex.Speech.withVerdict P R) (Lex.Speech.det (Lex.Speech.censored keep))) ≤ Lex.Speech.value π u P

def E02_40_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (k t : W.Being), Lex.Speech.InterestedCensor C l l' k t → Lex.Speech.DirectHarmOnly C l l' t ∅ → C.Superior l' l

def E02_40_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (k t : W.Being) (D : Set W.Being),
    C.Justified l →
      l' ∈ C.feasible →
        Lex.Speech.InterestedCensor C l l' k t →
          Lex.Speech.DirectHarmOnly C l l' t D →
            ∃ c ∈ D, c ≠ t ∧ ∃ φ, Lex.Chooser φ ∧ C.expect φ l' c < C.expect φ l c

def E02_40_c5 : Prop :=
  ∀ (Θ : Type) (X : Type) (V : Type) (inst : Fintype Θ) (inst_1 : Fintype X) (inst_2 : Fintype V) (inst_3 : DecidableEq X) (π : Θ → ℝ) (u : Bool → Θ → ℝ) (Pj : Θ → X × V → ℝ) (keep : X → V → Bool), Lex.Speech.value π u (Lex.Speech.garble Pj (Lex.Speech.det (Lex.Speech.censored keep))) ≤ Lex.Speech.value π u Pj

def E02_40_c6 : Prop :=
  ∀ (feas : Set Lex.Speech.Models.Regime) (g H : ℝ), (Lex.Speech.Models.regimeM feas g H).Superior Lex.Speech.Models.Regime.court Lex.Speech.Models.Regime.censor

def E02_40_c7 : Prop :=
  ∀ (feas : Set Lex.Speech.Models.Regime), Lex.Speech.Models.Regime.court ∈ feas → ∀ (g H : ℝ), ¬(Lex.Speech.Models.regimeM feas g H).Justified Lex.Speech.Models.Regime.censor

def E02_40_c8 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (x : W.Liberty) (k : W.Being)
    (err : C.State → Prop) (v : ℝ),
    ¬C.free l b x →
      lift l b x ∈ C.feasible →
        Lex.Speech.HolderCost C l (lift l b x) b k err v →
          0 < v →
            (∀ (c : W.Being), c ≠ b → C.expWelfare l c ≤ C.expWelfare (lift l b x) c) →
              ¬C.WeighedFreedomStrict compt lift l

def E02_40 : Prop :=
  E02_40_c1 ∧ E02_40_c2 ∧ E02_40_c3 ∧ E02_40_c4 ∧ E02_40_c5 ∧ E02_40_c6 ∧ E02_40_c7 ∧ E02_40_c8

theorem E02_40_holds : E02_40 := by
  unfold E02_40
  exact ⟨(by unfold E02_40_c1; exact @Lex.Speech.blackwell), (by unfold E02_40_c2; exact @Lex.Speech.fallible_censor), (by unfold E02_40_c3; exact @Lex.Speech.censorship_superior), (by unfold E02_40_c4; exact @Lex.Speech.speech_boundary), (by unfold E02_40_c5; exact @Lex.Speech.labelling_beats_suppression), (by unfold E02_40_c6; exact @Lex.Speech.Models.court_superior_censor), (by unfold E02_40_c7; exact @Lex.Speech.Models.censor_not_justified), (by unfold E02_40_c8; exact @Lex.Speech.not_weighedStrict_of_harmless)⟩

def E02_41_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Lex.Concentration.Exposure C) (lPub lCh : C.Law) (v H c θ A m : ℝ), E.Gives lPub v (if m ≤ θ * A then v else v - H) → (∀ (s : C.State) (b : W.Being), C.welfare lCh s b = v - c) → 0 < c → (C.Prefers lCh lPub ↔ θ * A < m ∧ c ≤ E.p * H)

def E02_41_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E E' : Lex.Concentration.Exposure C) (lPub lCh : C.Law) (v H c : ℝ), E.Gives lPub v (v - H) → E'.Gives lCh (v - c) (v - H) → 0 ≤ c → c ≤ H → (1 - E'.p) * c < (E.p - E'.p) * H → C.Superior lCh lPub

def E02_41_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E E' : Lex.Concentration.Exposure C) (lPub lCh : C.Law) (v H c : ℝ), E.Gives lPub v (v - H) → E'.Gives lCh (v - c) (v - H) → 0 ≤ c → c ≤ H → (1 - E'.p) * c < (E.p - E'.p) * H → lCh ∈ C.feasible → ¬C.Justified lPub

def E02_41_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lOff lCls : C.Law) (k t : W.Being), Lex.Speech.InterestedCensor C lOff lCls k t → Lex.Speech.DirectHarmOnly C lOff lCls t ∅ → C.Superior lCls lOff

def E02_41_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lOff lCls : C.Law) (k t : W.Being), lCls ∈ C.feasible → Lex.Speech.InterestedCensor C lOff lCls k t → Lex.Speech.DirectHarmOnly C lOff lCls t ∅ → ¬C.Justified lOff

def E02_41_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W), C.EqualBadChance → ∀ (ctrl : W.Being → Prop), (∀ (s : C.State) (b : W.Being), C.bad s b → ctrl b) → ∀ (x y : W.Being), W.actor x → W.actor y → ctrl x ∧ 0 < C.pBad x ∧ C.pBad x = C.pBad y

def E02_41 : Prop :=
  E02_41_c1 ∧ E02_41_c2 ∧ E02_41_c3 ∧ E02_41_c4 ∧ E02_41_c5 ∧ E02_41_c6

theorem E02_41_holds : E02_41 := by
  unfold E02_41
  exact ⟨(by unfold E02_41_c1; exact @Lex.AIGovernance.infohazard_boundary), (by unfold E02_41_c2; exact @Lex.AIGovernance.channel_superior), (by unfold E02_41_c3; exact @Lex.AIGovernance.publication_not_justified), (by unfold E02_41_c4; exact @Lex.AIGovernance.class_rule_superior), (by unfold E02_41_c5; exact @Lex.AIGovernance.discretion_not_justified), (by unfold E02_41_c6; exact @Lex.AIGovernance.restriction_general)⟩

def E02_42_c1 : Prop :=
  ∀ (s δ c : ℝ), 0 ≤ δ → δ < 1 → 0 < c → ∃ T, ∀ t ≥ T, s * δ ^ t < c

def E02_42_c2 : Prop :=
  ∀ (s δ c : ℝ), 0 ≤ s → 0 ≤ δ → δ ≤ 1 → ∀ (t t' : ℕ), t ≤ t' → s * δ ^ t ≤ c → s * δ ^ t' ≤ c

def E02_42_c3 : Prop :=
  ∀ (s δ c : ℝ), 0 ≤ s → 0 ≤ δ → δ < 1 → 0 < c → ∀ (M : ℝ), ∃ N, ∑ t ∈ Finset.range N, (s * δ ^ t - c) < M

def E02_42_c4 : Prop :=
  ∀ (δ : ℝ), 0 ≤ δ → δ < 1 → ∀ (N : ℕ), ∑ t ∈ Finset.range N, δ ^ t ≤ 1 / (1 - δ)

def E02_42 : Prop :=
  E02_42_c1 ∧ E02_42_c2 ∧ E02_42_c3 ∧ E02_42_c4

theorem E02_42_holds : E02_42 := by
  unfold E02_42
  exact ⟨(by unfold E02_42_c1; exact @Lex.NationalSecurity.secrecy_expires), (by unfold E02_42_c2; exact @Lex.NationalSecurity.expired_stays), (by unfold E02_42_c3; exact @Lex.NationalSecurity.permanent_loss_unbounded), (by unfold E02_42_c4; exact @Lex.NationalSecurity.geom_le)⟩

def E02_43_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Remedy C holder l l'), R.Progressive → R.Worth → C.Superior l' l

def E02_43_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Remedy C holder l l'), R.Progressive → R.Worth → l' ∈ C.feasible → ¬C.Justified l

def E02_43_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Remedy C holder l l'), holder R.checking = holder R.acting → ¬C.Superior l' l

def E02_43_c4 : Prop :=
  ∀ (ι : Type) (I : Finset ι) (v d g : ι → ℝ),
    (∀ (i : ι), 0 ≤ g i) → {i ∈ I | d i < v i} ⊆ {i ∈ I | d i < v i + g i}

def E02_43_c5 : Prop :=
  ∀ (ι : Type) (I : Finset ι) (v d g : ι → ℝ),
    ∀ i₀ ∈ I,
      v i₀ < d i₀ →
        d i₀ < v i₀ + g i₀ → ∑ i ∈ I with d i < v i + g i, (v i - d i) < ∑ i ∈ I with 0 < v i - d i, (v i - d i)

def E02_43 : Prop :=
  E02_43_c1 ∧ E02_43_c2 ∧ E02_43_c3 ∧ E02_43_c4 ∧ E02_43_c5

theorem E02_43_holds : E02_43 := by
  unfold E02_43
  exact ⟨(by unfold E02_43_c1; exact @Lex.NationalSecurity.declassifier_superior), (by unfold E02_43_c2; exact @Lex.NationalSecurity.unreviewed_classification_not_justified), (by unfold E02_43_c3; exact @Lex.NationalSecurity.self_declassification_void), (by unfold E02_43_c4; exact @Lex.NationalSecurity.overclassifies), (by unfold E02_43_c5; exact @Lex.NationalSecurity.overclassification_loses)⟩

def E02_44_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (S : Lex.DueProcess.Sanctions C), Lex.DueProcess.Announced S → Lex.DueProcess.CostOnly S → ∀ (l : C.Law), C.Justified l → ∀ (s : C.State) (b : W.Being), S.sanction l s b ≤ S.prescribed l s b

def E02_44_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (S : Lex.DueProcess.Sanctions C), Lex.DueProcess.Announced S → Lex.DueProcess.CostOnly S → ∀ (l : C.Law), S.Retroactive l → ¬C.Justified l

def E02_44_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (S : Lex.DueProcess.Sanctions C), Lex.DueProcess.Announced S → Lex.DueProcess.CostOnly S → ∀ (l : C.Law), S.Retroactive l → ¬C.Justified l

def E02_44_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (S : Lex.DueProcess.Sanctions C), Lex.DueProcess.Announced S → Lex.DueProcess.CostOnly S → ∀ (l : C.Law), C.Justified l → ∀ (s : C.State) (b : W.Being), S.sanction l s b ≤ S.prescribed l s b

def E02_44_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (S : Lex.DueProcess.Sanctions C), Lex.DueProcess.Announced S → Lex.DueProcess.CostOnly S → ∀ (l : C.Law), S.Retroactive l → C.Superior (S.prosp l) l

def E02_44 : Prop :=
  E02_44_c1 ∧ E02_44_c2 ∧ E02_44_c3 ∧ E02_44_c4 ∧ E02_44_c5

theorem E02_44_holds : E02_44 := by
  unfold E02_44
  exact ⟨(by unfold E02_44_c1; exact @Lex.NationalSecurity.no_secret_sanction), (by unfold E02_44_c2; exact @Lex.NationalSecurity.secret_sanction_not_justified), (by unfold E02_44_c3; exact @Lex.Transitions.unpublished_sanction_not_justified), (by unfold E02_44_c4; exact @Lex.DueProcess.nulla_poena), (by unfold E02_44_c5; exact @Lex.DueProcess.prosp_superior)⟩

def E02_45_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lE lN : C.Law) (u : ℝ), lN ∈ C.feasible → (∀ (s : C.State), ∀ b ∈ G, C.welfare lN s b = u) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lE s b = C.welfare lN s b) → (∃ s b, C.welfare lE s b < C.welfare lN s b) → (∀ (s : C.State), ∑ b ∈ G, C.chance b * (C.welfare lE s b - C.welfare lN s b) ≤ 0) → ¬C.Justified lE

def E02_45_c2 : Prop :=
  ¬Lex.PersonalRights.Models.estM.Justified Bool.true ∧ Lex.BadMinority Lex.PersonalRights.Models.estM

def E02_45 : Prop :=
  E02_45_c1 ∧ E02_45_c2

theorem E02_45_holds : E02_45 := by
  unfold E02_45
  exact ⟨(by unfold E02_45_c1; exact @Lex.PersonalRights.establishment_rejected), (by unfold E02_45_c2; exact @Lex.PersonalRights.Models.establishment_model)⟩

def E02_46_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lE lN : C.Law) (u : ℝ), lN ∈ C.feasible → (∀ (s : C.State), ∀ b ∈ G, C.welfare lN s b = u) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lE s b = C.welfare lN s b) → (∃ s b, C.welfare lE s b < C.welfare lN s b) → (∀ (s : C.State), ∑ b ∈ G, C.chance b * (C.welfare lE s b - C.welfare lN s b) ≤ 0) → ¬C.Justified lE

def E02_46 : Prop :=
  E02_46_c1

theorem E02_46_holds : E02_46 := by
  unfold E02_46
  exact (by unfold E02_46_c1; exact @Lex.PersonalRights.establishment_rejected)

def E02_47_c1 : Prop :=
  ∀ (a c m : ℝ), c ≤ a → -(c + m) < -a → 0 < m

def E02_47_c2 : Prop :=
  ∀ (a c m : ℝ), -(c + m) < -a ↔ a < c + m

def E02_47_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lN lE : C.Law) (sub obj : C.State → W.Being), C.PairShift lN lE sub obj → lE ∈ C.feasible → C.Superior lE lN ∧ ¬C.Justified lN

def E02_47 : Prop :=
  E02_47_c1 ∧ E02_47_c2 ∧ E02_47_c3

theorem E02_47_holds : E02_47 := by
  unfold E02_47
  exact ⟨(by unfold E02_47_c1; exact @Lex.Defence.only_sincere_claim), (by unfold E02_47_c2; exact @Lex.Defence.sincere_claims_iff), (by unfold E02_47_c3; exact @Lex.Defence.objection_superior)⟩

def E02_48_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lD lN : C.Law) (o t : W.Being), C.HarmInBadHands lD lN o t → lN ∈ C.feasible → ¬C.Justified lD

def E02_48_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (I : Lex.Institutions C) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (l : C.Law), (∀ (b : W.Being) (x : W.Liberty), C.free l b x) → C.WeighedFreedomStrict I.competent I.lift l ∧ l ∈ C.PaternalismRules I.toLiberties bySurrender irreversible

def E02_48 : Prop :=
  E02_48_c1 ∧ E02_48_c2

theorem E02_48_holds : E02_48 := by
  unfold E02_48
  exact ⟨(by unfold E02_48_c1; exact @Lex.PersonalRights.permission_at_discretion_rejected), (by unfold E02_48_c2; exact @Lex.PersonalRights.soft_measure_passes)⟩

def E02_49_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lM lF : C.Law), lF ∈ C.feasible → C.ParetoBetter lF lM → ¬C.Justified lM

def E02_49_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lM lF : C.Law) (u : W.Being), lF ∈ C.feasible → (∀ (s : C.State) (b : W.Being), C.welfare lM s b ≤ C.welfare lF s b) → (∃ s, C.welfare lM s u < C.welfare lF s u) → ¬C.Justified lM

def E02_49 : Prop :=
  E02_49_c1 ∧ E02_49_c2

theorem E02_49_holds : E02_49 := by
  unfold E02_49
  exact ⟨(by unfold E02_49_c1; exact @Lex.PersonalRights.compulsory_membership_rejected), (by unfold E02_49_c2; exact @Lex.Employment.membership_not_justified)⟩

def E02_50_c1 : Prop :=
  ∀ (ι : Type) (inst : Fintype ι) (inst_1 : DecidableEq ι) (k : ι → ℕ) (i₀ : ι), ∃ n, ∑ i : ι, Function.update (β := fun a => ℕ) k i₀ n i < 2 * n

def E02_50_c2 : Prop :=
  Lex.Representation.MajorityFor Lex.Representation.Models.contractC Finset.univ Bool.true Bool.false ∧ ¬Lex.Representation.StandingMajorityFor Lex.Representation.Models.contractC Finset.univ Bool.true Bool.false ∧ Lex.Representation.Models.contractC.Superior Bool.false Bool.true ∧ 2 * ∑ b : Lex.Representation.Models.worldC.Being with Lex.Representation.Models.worldC.lineage b = 2, Lex.Representation.Models.contractC.chance b ≤ ∑ b : Fin 5, Lex.Representation.Models.contractC.chance b

def E02_50_c3 : Prop :=
  ∀ (α : Type) (inst : DecidableEq α) (a b : α), a ≠ b → ¬Lex.WeightedVoting.WMaj (fun (x : Fin 2) => 1) (fun v => Lex.WeightedVoting.ballotAB a b v) b a ∧ Lex.WeightedVoting.WMaj (fun (x : Fin 3) => 1) (fun v => Lex.WeightedVoting.ballotAB a b (Lex.WeightedVoting.lin3 v)) b a ∧ ¬Lex.WeightedVoting.WMaj (Lex.WeightedVoting.tweight Lex.WeightedVoting.lin3 fun x => 1) (fun v => Lex.WeightedVoting.ballotAB a b (Lex.WeightedVoting.lin3 v)) b a

def E02_50_c4 : Prop :=
  ∀ (Λ : Type) [inst : DecidableEq Λ] (σ : Λ → ℝ) (ι₁ ι₂ : Type) [inst_1 : Fintype ι₁] [inst_2 : Fintype ι₂]
    (ℓ₁ : ι₁ → Λ) (ℓ₂ : ι₂ → Λ) (α : Type),
    Finset.image ℓ₁ Finset.univ = Finset.image ℓ₂ Finset.univ →
      ∀ (P' : Λ → Lex.WeightedVoting.Pref α) (a b : α),
        Lex.WeightedVoting.WMaj (Lex.WeightedVoting.tweight ℓ₁ σ) (fun v => P' (ℓ₁ v)) a b ↔
          Lex.WeightedVoting.WMaj (Lex.WeightedVoting.tweight ℓ₂ σ) (fun v => P' (ℓ₂ v)) a b

def E02_50_c5 : Prop :=
  ∀ (Λ : Type) [inst : DecidableEq Λ] (σ : Λ → ℝ) (ι₁ ι₂ : Type) [inst_1 : Fintype ι₁] [inst_2 : Fintype ι₂]
    (ℓ₁ : ι₁ → Λ) (ℓ₂ : ι₂ → Λ) (τ : Type),
    Finset.image ℓ₁ Finset.univ = Finset.image ℓ₂ Finset.univ →
      ∀ (fav' : τ → Λ → Prop) (θ : ℝ) (s : τ),
        Lex.WeightedVoting.quotaRule (Lex.WeightedVoting.tweight ℓ₁ σ) Finset.univ (fun s v => fav' s (ℓ₁ v)) θ s ↔
          Lex.WeightedVoting.quotaRule (Lex.WeightedVoting.tweight ℓ₂ σ) Finset.univ (fun s v => fav' s (ℓ₂ v)) θ s

def E02_50_c6 : Prop :=
  ∀ (ι : Type) [inst : Fintype ι] (k : ι → ℕ),
    (∀ (i : ι), (0 : ℕ) < k i) →
      ∀ (S : Finset ι),
        (2 : ℕ) * S.card ≤ Fintype.card ι →
          ¬∑ i : ι, ∑ _j ∈ Finset.range (k i), (1 : ℝ) / (↑(k i) : ℝ) <
              (2 : ℝ) * ∑ i ∈ S, ∑ _j ∈ Finset.range (k i), (1 : ℝ) / (↑(k i) : ℝ)

def E02_50 : Prop :=
  E02_50_c1 ∧ E02_50_c2 ∧ E02_50_c3 ∧ E02_50_c4 ∧ E02_50_c5 ∧ E02_50_c6

theorem E02_50_holds : E02_50 := by
  unfold E02_50
  exact ⟨(by unfold E02_50_c1; exact @Lex.Representation.capture_one_copy_one_vote), (by unfold E02_50_c2; exact @Lex.Representation.Models.copies_capture_contrast), (by unfold E02_50_c3; exact @Lex.WeightedVoting.headcount_copying_changes), (by unfold E02_50_c4; exact @Lex.WeightedVoting.copies_wmaj), (by unfold E02_50_c5; exact @Lex.WeightedVoting.copies_quota), (by unfold E02_50_c6; exact @Lex.Representation.no_capture_by_copying)⟩

open scoped Classical in

def E02_51_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Finset W.Being) (g : Lex.Majority.Decision ↥E),
    Lex.Majority.IsMajority (fun (b : ↥E) => C.chance ↑b) g →
      ∀ (μ : Finset ↥E → ℝ),
        (∀ (S : Finset ↥E), 0 ≤ μ S) →
          ∀ (φ : ℝ → ℝ),
            Lex.Chooser φ →
              ∀ (f : Lex.Majority.Decision ↥E),
                Lex.Majority.veilValue (fun (b : ↥E) => C.chance ↑b) μ φ f ≤
                  Lex.Majority.veilValue (fun (b : ↥E) => C.chance ↑b) μ φ g

def E02_51_c2 : Prop :=
  ∀ (V : Type) [inst : Fintype V] (q : ℕ), ¬Lex.Majority.Neutral (V := V) (Lex.Majority.quota q)

def E02_51_c3 : Prop :=
  ∀ (V : Type) [inst : Fintype V] [inst_1 : DecidableEq V] (m : ℕ),
    Fintype.card V = 2 * m + 1 →
      ∀ (i : V) (q : ℕ),
        Lex.Majority.winChance i q ≤ Lex.Majority.winChance i (m + 1) ∧
          (Lex.Majority.winChance i q = Lex.Majority.winChance i (m + 1) ↔ q = m + 1)

def E02_51_c4 : Prop :=
  ∀ (V : Type) [inst : Fintype V] (k : ℕ),
    2 ≤ k → ∀ (v : V), ¬Lex.Majority.PositivelyResponsive (V := V) (Lex.Majority.lead k)

def E02_51 : Prop :=
  E02_51_c1 ∧ E02_51_c2 ∧ E02_51_c3 ∧ E02_51_c4

theorem E02_51_holds : E02_51 := by
  unfold E02_51
  exact ⟨(by unfold E02_51_c1; exact @Lex.Majority.core_veil_majority), (by unfold E02_51_c2; exact @Lex.Majority.quota_not_neutral), (by unfold E02_51_c3; exact @Lex.Majority.raeTaylor_odd), (by unfold E02_51_c4; exact @Lex.Majority.lead_not_responsive)⟩

def E02_52_c1 : Prop :=
  ∀ (V : Type) [inst : Fintype V] [inst_1 : DecidableEq V] (w : V → ℝ) (E : Finset V),
    (∀ v ∉ E, w v = 0) →
      ∀ (μ : Finset V → ℝ),
        (∀ (S : Finset V), 0 ≤ μ S) →
          ∀ (φ : ℝ → ℝ),
            Monotone φ →
              ∀ (f : Lex.Majority.Decision V),
                Lex.Majority.veilValue w μ φ f ≤ Lex.Majority.veilValue w μ φ (Lex.Majority.majorityOn w E)

def E02_52_c2 : Prop :=
  ∀ (V : Type) (inst : Fintype V) (inst_1 : DecidableEq V) (w : V → ℝ) (g f : Lex.Majority.Decision V), Lex.Majority.IsMajority w g → ∀ (μ : Finset V → ℝ), (∀ (S : Finset V), 0 ≤ μ S) → ∀ (φ : ℝ → ℝ), φ 0 < φ 1 → ∀ (S : Finset V), 0 < μ S → Ne (α := ℝ) (∑ v ∈ Sᶜ, w v) (∑ v ∈ S, w v) → f S ≠ g S → Lex.Majority.veilValue w μ φ f < Lex.Majority.veilValue w μ φ g

def E02_52_c3 : Prop :=
  ∀ (μ : Finset (Fin 3) → ℝ),
    (∀ (S : Finset (Fin 3)), 0 ≤ μ S) →
      0 < μ {1, 2} →
        ∀ (φ : ℝ → ℝ),
          φ 0 < φ 1 →
            Lex.Majority.veilValue Lex.Elections.w3 μ φ (Lex.Majority.majorityOn Lex.Elections.w3 {0}) <
              Lex.Majority.veilValue Lex.Elections.w3 μ φ (Lex.Majority.majorityOn Lex.Elections.w3 Finset.univ)

def E02_52_c4 : Prop :=
  Lex.Majority.majorityOn Lex.Elections.w3 {0} {1, 2} = Bool.false ∧
    Lex.Majority.majorityOn Lex.Elections.w3 Finset.univ {1, 2} = Bool.true

def E02_52_c5 : Prop :=
  ∀ (V : Type) [inst : Fintype V] [inst_1 : DecidableEq V] (w : V → ℝ) (E : Finset V),
    (∀ v ∉ E, w v = 0) →
      ∀ (μ : Finset V → ℝ),
        (∀ (S : Finset V), 0 ≤ μ S) →
          ∀ (φ : ℝ → ℝ),
            Monotone φ →
              ∀ (f : Lex.Majority.Decision V),
                Lex.Majority.veilValue w μ φ f ≤ Lex.Majority.veilValue w μ φ (Lex.Majority.majorityOn w E)

def E02_52 : Prop :=
  E02_52_c1 ∧ E02_52_c2 ∧ E02_52_c3 ∧ E02_52_c4 ∧ E02_52_c5

theorem E02_52_holds : E02_52 := by
  unfold E02_52
  exact ⟨(by unfold E02_52_c1; exact @Lex.Elections.stake_majority_best), (by unfold E02_52_c2; exact @Lex.Majority.veilValue_lt), (by unfold E02_52_c3; exact @Lex.Elections.exclusion_worse), (by unfold E02_52_c4; exact @Lex.Elections.exclusion_flips), (by unfold E02_52_c5; exact @Lex.Derived.elections_stake_majority)⟩

def E02_53_c1 : Prop :=
  Lex.Majority.majorityOn Lex.Elections.one4 {1, 2, 3} {0, 1} = Bool.false ∧ Lex.Majority.majorityOn Lex.Elections.w4 {0, 1, 2} {0, 1} = Bool.true

def E02_53_c2 : Prop :=
  ∀ (μ : Finset (Fin 4) → ℝ),
    (∀ (S : Finset (Fin 4)), 0 ≤ μ S) →
      0 < μ {0, 1} →
        ∀ (φ : ℝ → ℝ),
          φ 0 < φ 1 →
            Lex.Majority.veilValue Lex.Elections.w4 μ φ (Lex.Majority.majorityOn Lex.Elections.one4 {1, 2, 3}) <
              Lex.Majority.veilValue Lex.Elections.w4 μ φ (Lex.Majority.majorityOn Lex.Elections.w4 {0, 1, 2})

def E02_53_c3 : Prop :=
  ∀ (V : Type) [inst : Fintype V] [inst_1 : DecidableEq V] (w : V → ℝ) (E : Finset V),
    (∀ v ∉ E, w v = 0) →
      ∀ (μ : Finset V → ℝ),
        (∀ (S : Finset V), 0 ≤ μ S) →
          ∀ (φ : ℝ → ℝ),
            Monotone φ →
              ∀ (f : Lex.Majority.Decision V),
                Lex.Majority.veilValue w μ φ f ≤ Lex.Majority.veilValue w μ φ (Lex.Majority.majorityOn w E)

def E02_53 : Prop :=
  E02_53_c1 ∧ E02_53_c2 ∧ E02_53_c3

theorem E02_53_holds : E02_53 := by
  unfold E02_53
  exact ⟨(by unfold E02_53_c1; exact @Lex.Elections.membership_flips), (by unfold E02_53_c2; exact @Lex.Elections.membership_worse), (by unfold E02_53_c3; exact @Lex.Elections.stake_majority_best)⟩

def E02_54_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lAge lTest : C.Law) (X : Lex.Elections.Proxy C lAge lTest), (∀ (b : W.Being), X.c b ≤ X.m b) → ∀ (b₀ : W.Being), X.c b₀ < X.m b₀ → lTest ∈ C.feasible → ∀ (_inst : Nonempty C.State), ¬C.Justified lAge

def E02_54_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lAge lTest : C.Law) (X : Lex.Elections.Proxy C lAge lTest), (∀ (b : W.Being), X.m b ≤ X.c b) → ∀ (b₀ : W.Being), X.m b₀ < X.c b₀ → lAge ∈ C.feasible → ∀ (_inst : Nonempty C.State), ¬C.Justified lTest

def E02_54_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lAge lTest : C.Law) (X : Lex.Elections.Proxy C lAge lTest) (b : W.Being), C.expect id lAge b - C.expect id lTest b = C.mass * (X.c b - X.m b)

def E02_54_c4 : Prop :=
  ∀ (μ : Finset (Fin 3) → ℝ),
    (∀ (S : Finset (Fin 3)), 0 ≤ μ S) →
      0 < μ {1, 2} →
        ∀ (φ : ℝ → ℝ),
          φ 0 < φ 1 →
            Lex.Majority.veilValue Lex.Elections.w3 μ φ (Lex.Majority.majorityOn Lex.Elections.w3 {0}) <
              Lex.Majority.veilValue Lex.Elections.w3 μ φ (Lex.Majority.majorityOn Lex.Elections.w3 Finset.univ)

def E02_54 : Prop :=
  E02_54_c1 ∧ E02_54_c2 ∧ E02_54_c3 ∧ E02_54_c4

theorem E02_54_holds : E02_54 := by
  unfold E02_54
  exact ⟨(by unfold E02_54_c1; exact @Lex.Elections.Proxy.age_not_justified), (by unfold E02_54_c2; exact @Lex.Elections.Proxy.test_not_justified), (by unfold E02_54_c3; exact @Lex.Elections.Proxy.expect_id_sub), (by unfold E02_54_c4; exact @Lex.Elections.exclusion_worse)⟩

def E02_55_c1 : Prop :=
  ∀ (V : Type) [inst : Fintype V] [inst_1 : DecidableEq V] (w : V → ℝ) (E : Finset V),
    (∀ v ∉ E, w v = 0) →
      ∀ (μ : Finset V → ℝ),
        (∀ (S : Finset V), 0 ≤ μ S) →
          ∀ (φ : ℝ → ℝ),
            Monotone φ →
              ∀ (f : Lex.Majority.Decision V),
                Lex.Majority.veilValue w μ φ f ≤ Lex.Majority.veilValue w μ φ (Lex.Majority.majorityOn w E)

def E02_55_c2 : Prop :=
  ∀ (μ : Finset (Fin 3) → ℝ),
    (∀ (S : Finset (Fin 3)), 0 ≤ μ S) →
      0 < μ {1, 2} →
        ∀ (φ : ℝ → ℝ),
          φ 0 < φ 1 →
            Lex.Majority.veilValue Lex.Elections.w3 μ φ (Lex.Majority.majorityOn Lex.Elections.w3 {0}) <
              Lex.Majority.veilValue Lex.Elections.w3 μ φ (Lex.Majority.majorityOn Lex.Elections.w3 Finset.univ)

def E02_55 : Prop :=
  E02_55_c1 ∧ E02_55_c2

theorem E02_55_holds : E02_55 := by
  unfold E02_55
  exact ⟨(by unfold E02_55_c1; exact @Lex.Elections.stake_majority_best), (by unfold E02_55_c2; exact @Lex.Elections.exclusion_worse)⟩

def E02_56_c1 : Prop :=
  (∀ (x : Fin 5), ¬Lex.Beats Lex.Organs.euclid (x, 0) (2, 0)) ∧ (∀ (y : Fin 5), ¬Lex.Beats Lex.Organs.euclid (2, y) (2, 0)) ∧ Lex.Beats Lex.Organs.euclid (1, 1) (2, 0)

def E02_56_c2 : Prop :=
  Lex.Organs.flip2 Lex.Organs.nonsep (Lex.Organs.flip1 Lex.Organs.nonsep (Bool.false, Bool.false)) = (Bool.true, Bool.false) ∧ Lex.Organs.flip1 Lex.Organs.nonsep (Lex.Organs.flip2 Lex.Organs.nonsep (Bool.false, Bool.false)) = (Bool.false, Bool.true)

def E02_56_c3 : Prop :=
  ∀ (ι : Type) (α : Type) (β : Type) (inst : Fintype ι) (inst_1 : LinearOrder α) (inst_2 : LinearOrder β) (w : ι → ℝ), (∀ (i : ι), 0 ≤ w i) → ∀ (P : Lex.WeightedVoting.Profile ι (α × β)) (P1 : Lex.WeightedVoting.Profile ι α) (P2 : Lex.WeightedVoting.Profile ι β), (∀ (i : ι), Lex.Organs.Separable (P i) (P1 i) (P2 i)) → ∀ (pk1 : ι → α) (pk2 : ι → β), (∀ (i : ι), Lex.WeightedVoting.SinglePeaked (P1 i) (pk1 i)) → (∀ (i : ι), Lex.WeightedVoting.SinglePeaked (P2 i) (pk2 i)) → ∀ (m1 : α) (m2 : β), Lex.WeightedVoting.IsWMedian w pk1 m1 → Lex.WeightedVoting.IsWMedian w pk2 m2 → (∀ (x : α), ¬Lex.WeightedVoting.WMaj w P (x, m2) (m1, m2)) ∧ ∀ (y : β), ¬Lex.WeightedVoting.WMaj w P (m1, y) (m1, m2)

def E02_56_c4 : Prop :=
  ∀ (ι : Type) (α : Type) (β : Type) (inst : Fintype ι) (inst_1 : LinearOrder α) (inst_2 : LinearOrder β) (w : ι → ℝ), (∀ (i : ι), 0 ≤ w i) → ∀ (P : Lex.WeightedVoting.Profile ι (α × β)) (P1 : Lex.WeightedVoting.Profile ι α) (P2 : Lex.WeightedVoting.Profile ι β), (∀ (i : ι), Lex.Organs.Separable (P i) (P1 i) (P2 i)) → ∀ (pk1 : ι → α) (pk2 : ι → β), (∀ (i : ι), Lex.WeightedVoting.SinglePeaked (P1 i) (pk1 i)) → (∀ (i : ι), Lex.WeightedVoting.SinglePeaked (P2 i) (pk2 i)) → ∀ (m1 : α) (m2 : β), Lex.WeightedVoting.IsStrictWMedian w pk1 m1 → Lex.WeightedVoting.IsStrictWMedian w pk2 m2 → (∀ (x : α) (y : β), x ≠ m1 → Lex.WeightedVoting.WMaj w P (m1, y) (x, y)) ∧ ∀ (x : α) (y : β), y ≠ m2 → Lex.WeightedVoting.WMaj w P (x, m2) (x, y)

def E02_56_c5 : Prop :=
  ∀ (ι α β : Type) [inst : Fintype ι] (w : ι → ℝ) (P : Lex.WeightedVoting.Profile ι (α × β))
    (P1 : Lex.WeightedVoting.Profile ι α) (P2 : Lex.WeightedVoting.Profile ι β),
    (∀ (i : ι), Lex.Organs.Separable (P i) (P1 i) (P2 i)) →
      ∀ (a : α) (b : β) (q : α × β),
        Lex.Organs.vote1 w P a (Lex.Organs.vote2 w P b q) = Lex.Organs.vote2 w P b (Lex.Organs.vote1 w P a q)

def E02_56_c6 : Prop :=
  ∀ (α : Type) (M : α → α → Prop),
    (∀ (x : α), ∃ (y : α), M y x) → ∀ (x0 : α), ∃ (f : ℕ → α), f 0 = x0 ∧ ∀ (n : ℕ), M (f (n + 1)) (f n)

def E02_56_c7 : Prop :=
  (∀ (x : Fin 4), ∃ y, Lex.Beats Lex.Organs.mcK y x) ∧
    (∀ (i : Fin 3), Lex.Organs.mcK i 2 < Lex.Organs.mcK i 3) ∧
      Lex.Beats Lex.Organs.mcK 1 3 ∧ Lex.Beats Lex.Organs.mcK 0 1 ∧ Lex.Beats Lex.Organs.mcK 2 0

def E02_56 : Prop :=
  E02_56_c1 ∧ E02_56_c2 ∧ E02_56_c3 ∧ E02_56_c4 ∧ E02_56_c5 ∧ E02_56_c6 ∧ E02_56_c7

theorem E02_56_holds : E02_56 := by
  unfold E02_56
  exact ⟨(by unfold E02_56_c1; exact @Lex.Organs.sie_needs_structure), (by unfold E02_56_c2; exact @Lex.Organs.order_matters), (by unfold E02_56_c3; exact @Lex.Organs.sie_unbeaten), (by unfold E02_56_c4; exact @Lex.Organs.sie_beats), (by unfold E02_56_c5; exact @Lex.Organs.order_free), (by unfold E02_56_c6; exact @Lex.Organs.no_core_endless), (by unfold E02_56_c7; exact @Lex.Organs.mckelvey_finite)⟩

def E02_57_c1 : Prop :=
  (Lex.Supermajority.Models.contract 2 1 0 0).Justified ((Lex.Supermajority.Models.vote 2 1 0 0).law 4) ∧ (Lex.Supermajority.Models.contract 2 1 0 0).Justified ((Lex.Supermajority.Models.vote 2 1 0 0).law 5) ∧ ¬(Lex.Supermajority.Models.contract 2 1 0 0).Justified ((Lex.Supermajority.Models.vote 2 1 0 0).law 3)

def E02_57_c2 : Prop :=
  ∀ (σ : Type) (S : Finset σ) (pr : σ → ℝ) (cnt : σ → ℕ) (n : ℕ), (∀ s ∈ S, cnt s ≤ n) → ∀ (c κ a : ℝ), 0 < c → 0 < a → a * c < κ → κ < a * ↑n * c → (∀ k ≤ n, Lex.Supermajority.mass S pr cnt k = c) → ∀ (q : ℕ), q ≤ n + 1 → (∀ (m : ℕ), Lex.Supermajority.cost S pr cnt n a 0 0 q + κ * ↑q ≤ Lex.Supermajority.cost S pr cnt n a 0 0 m + κ * ↑m) → 1 ≤ q ∧ q < n

def E02_57_c3 : Prop :=
  ∀ (f D : ℕ → ℝ) (q₀ q : ℕ), (∀ (m : ℕ), f q₀ ≤ f m) → StrictMono D → (∀ (m : ℕ), f q + D q ≤ f m + D m) → q ≤ q₀

def E02_57_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Q : Lex.WeightedSupermajority.WVote C),
    Q.F₁ = Q.F₂ →
      0 < Q.b →
        Q.b < Q.a →
          0 < Q.tot →
            (∀ (θ : ℝ), Q.law θ ∈ C.feasible) →
              ∀ (s : C.State), (Q.a + Q.b) * Q.fv s = Q.a * Q.tot → ¬C.Justified (Q.law (Q.a / (Q.a + Q.b)))

def E02_57 : Prop :=
  E02_57_c1 ∧ E02_57_c2 ∧ E02_57_c3 ∧ E02_57_c4

theorem E02_57_holds : E02_57 := by
  unfold E02_57
  exact ⟨(by unfold E02_57_c1; exact @Lex.Supermajority.Models.supermajority_model), (by unfold E02_57_c2; exact @Lex.Supermajority.bt_interior), (by unfold E02_57_c3; exact @Lex.Supermajority.decision_costs_lower), (by unfold E02_57_c4; exact @Lex.WeightedSupermajority.WVote.threshold_rejected)⟩

def E02_58_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law), C.Subsidiary l → ∀ (t : C.Task) (j : C.Level) (b : W.Being), b ∈ C.affected t → b ∉ C.scope j → C.assigned l t ≠ j

def E02_58_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (V : Lex.Levels C) (l : C.Law), C.SubsidiaryCapable V.move V.can l → ∀ (t : C.Task) (j : C.Level) (b : W.Being), b ∈ C.affected t → b ∉ C.scope j → C.assigned l t ≠ j

def E02_58_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (V : Lex.Levels C) (l : C.Law) (t : C.Task) (j : C.Level) (b : W.Being), b ∈ C.affected t → b ∉ C.scope j → ¬C.Subsidiary (V.move l t j)

def E02_58_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (j : C.Level) (t : C.Task) (b : W.Being), b ∈ C.affected t → b ∉ C.scope j → ¬C.able j t

def E02_58_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law), C.Subsidiary l → ∀ (t : C.Task) (j : C.Level), C.able j t → ¬C.smaller j (C.assigned l t)

def E02_58 : Prop :=
  E02_58_c1 ∧ E02_58_c2 ∧ E02_58_c3 ∧ E02_58_c4 ∧ E02_58_c5

theorem E02_58_holds : E02_58 := by
  unfold E02_58
  exact ⟨(by unfold E02_58_c1; exact @Lex.Treaties.treaty_ranks_above), (by unfold E02_58_c2; exact @Lex.Treaties.treaty_ranks_above_v2), (by unfold E02_58_c3; exact @Lex.Treaties.override_not_subsidiary), (by unfold E02_58_c4; exact @Lex.Treaties.not_able_of_reach), (by unfold E02_58_c5; exact @Lex.International.not_above_able)⟩

def E02_59_c1 : Prop :=
  ∀ (u m : ℝ), u - m * u = u * (1 - m)

def E02_59_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (u m : ℝ), 0 ≤ u → m ≤ 1 → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = u * case b ∧ Lex.Courts.mass C R.wrong' b = m * u * case b) → R.burden < u * (1 - m) * R.stake case → C.Superior l' l

def E02_59_c3 : Prop :=
  ∀ (ρ m : ℝ), 0 ≤ ρ → ρ < 1 → 0 ≤ m → (ρ * m / (ρ * m + (1 - ρ)) < 1 / 2 ↔ ρ * m < 1 - ρ)

def E02_59_c4 : Prop :=
  ∀ (eG eS d τ : ℝ), eS + d * τ < eG ↔ d * τ < eG - eS

def E02_59 : Prop :=
  E02_59_c1 ∧ E02_59_c2 ∧ E02_59_c3 ∧ E02_59_c4

theorem E02_59_holds : E02_59 := by
  unfold E02_59
  exact ⟨(by unfold E02_59_c1; exact @Lex.Interpretation.express_gap), (by unfold E02_59_c2; exact @Lex.Interpretation.express_superior), (by unfold E02_59_c3; exact @Lex.Interpretation.silence_posterior_lt_half), (by unfold E02_59_c4; exact @Lex.Interpretation.specialis_iff)⟩

def E02_60_c1 : Prop :=
  ∀ (q g qg qp : ℝ), Lex.Interpretation.histErr g qg qp < 1 - q ↔ (1 - g) * (q - qp) < g * (qg - q)

def E02_60_c2 : Prop :=
  ∀ (q qg qp : ℝ), qp < q → 1 - q < Lex.Interpretation.histErr 0 qg qp

def E02_60_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (j : W.Being), W.actor j → C.selfish s j → ∀ (plant abstain : C.Action) (b₀ ω gain c : ℝ), C.payoffIf l s j plant = b₀ + ω * gain - c → C.payoffIf l s j abstain = b₀ → ω * gain < c → C.act l s j ≠ plant

def E02_60_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (q g qg qp : ℝ), Lex.Interpretation.histErr g qg qp ≤ 1 - q → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (1 - q) * case b ∧ Lex.Courts.mass C R.wrong' b = Lex.Interpretation.histErr g qg qp * case b) → R.burden < (1 - q - Lex.Interpretation.histErr g qg qp) * R.stake case → C.Superior l' l

def E02_60 : Prop :=
  E02_60_c1 ∧ E02_60_c2 ∧ E02_60_c3 ∧ E02_60_c4

theorem E02_60_holds : E02_60 := by
  unfold E02_60
  exact ⟨(by unfold E02_60_c1; exact @Lex.Interpretation.history_useful_iff), (by unfold E02_60_c2; exact @Lex.Interpretation.planted_harms), (by unfold E02_60_c3; exact @Lex.Interpretation.planting_deterred), (by unfold E02_60_c4; exact @Lex.Interpretation.history_superior)⟩

def E02_61_c1 : Prop :=
  ∀ (q g qg qp : ℝ), Lex.Interpretation.histErr g qg qp < 1 - q ↔ (1 - g) * (q - qp) < g * (qg - q)

def E02_61_c2 : Prop :=
  ∀ (q g g' qg qp : ℝ), g ≤ g' → q ≤ qg → qp ≤ q → (1 - g) * (q - qp) < g * (qg - q) → (1 - g') * (q - qp) < g' * (qg - q)

def E02_61_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e r r' : ℝ), 0 ≤ e → r ≤ r' → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = e * (1 - r) * case b ∧ Lex.Courts.mass C R.wrong' b = e * (1 - r') * case b) → R.burden < e * (r' - r) * R.stake case → C.Superior l' l

def E02_61 : Prop :=
  E02_61_c1 ∧ E02_61_c2 ∧ E02_61_c3

theorem E02_61_holds : E02_61 := by
  unfold E02_61
  exact ⟨(by unfold E02_61_c1; exact @Lex.Interpretation.history_useful_iff), (by unfold E02_61_c2; exact @Lex.Interpretation.history_useful_mono), (by unfold E02_61_c3; exact @Lex.Interpretation.purpose_superior)⟩

def E02_62_c1 : Prop :=
  ∀ (πx πy lx ly : ℝ), πy = 0 → 0 ≤ πx → 0 ≤ lx → πy * ly ≤ πx * lx

def E02_62_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (px py : ℝ), py ≤ px → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = px * case b ∧ Lex.Courts.mass C R.wrong' b = py * case b) → R.burden < (px - py) * R.stake case → C.Superior l' l

def E02_62_c3 : Prop :=
  ∀ (e₀ β p : ℝ), e₀ + p * β * (1 - e₀) - (e₀ + p ^ 2 * β * (1 - e₀)) = p * (1 - p) * β * (1 - e₀)

def E02_62 : Prop :=
  E02_62_c1 ∧ E02_62_c2 ∧ E02_62_c3

theorem E02_62_holds : E02_62 := by
  unfold E02_62
  exact ⟨(by unfold E02_62_c1; exact @Lex.Interpretation.clear_text_bars), (by unfold E02_62_c2; exact @Lex.Interpretation.conforming_superior), (by unfold E02_62_c3; exact @Lex.Adjudication.concurrence_gap)⟩

def E02_63_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (E : Lex.Courts.ErrorComp C l l'), E.toTransfer.Progressive → E.toTransfer.levy ≤ E.toTransfer.relief → 0 < E.toTransfer.relief → C.Superior l' l

def E02_63_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (E : Lex.Courts.ErrorComp C l l'), E.toTransfer.Progressive → E.toTransfer.levy ≤ E.toTransfer.relief → 0 < E.toTransfer.relief → l' ∈ C.feasible → ¬C.Justified l

def E02_63_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (E : Lex.Courts.ErrorComp C l l'), E.toTransfer.Progressive → E.toTransfer.levy ≤ E.toTransfer.relief → 0 < E.toTransfer.relief → l' ∈ C.feasible → ¬C.Justified l

def E02_63_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being), W.actor b → C.selfish s b → ∀ (avoid provoke : C.Action) (w L k : ℝ), C.payoffIf l s b avoid = w → C.payoffIf l s b provoke = w - L + k → L < k → C.act l s b ≠ avoid

def E02_63_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being), W.actor b → C.selfish s b → ∀ (claim stay : C.Action) (a k cf : ℝ), C.payoffIf l s b claim = a + k - cf → C.payoffIf l s b stay = a → cf < k → C.act l s b ≠ stay

def E02_63_c6 : Prop :=
  ∀ (m H : ℝ), m < H → 0 < H - Min.min m H

def E02_63 : Prop :=
  E02_63_c1 ∧ E02_63_c2 ∧ E02_63_c3 ∧ E02_63_c4 ∧ E02_63_c5 ∧ E02_63_c6

theorem E02_63_holds : E02_63 := by
  unfold E02_63
  exact ⟨(by unfold E02_63_c1; exact @Lex.Courts.ErrorComp.superior), (by unfold E02_63_c2; exact @Lex.Courts.ErrorComp.uncompensated_not_justified), (by unfold E02_63_c3; exact @Lex.Derived.administration_error_compensation), (by unfold E02_63_c4; exact @Lex.Administration.overcompensation_invites), (by unfold E02_63_c5; exact @Lex.Administration.pay_on_claim_invites), (by unfold E02_63_c6; exact @Lex.Administration.personal_liability_shortfall)⟩

def E02_64_c1 : Prop :=
  ∀ (α σ : ℝ), 0 < α → ((∀ (V H : ℝ), 0 < Lex.Administration.officeNet α σ V H ↔ 0 < V - H) ↔ σ = α)

def E02_64_c2 : Prop :=
  ∀ (α σ : ℝ), 0 < α → 0 ≤ σ → σ < α → ∃ V H, 0 < V ∧ V - H < 0 ∧ 0 < Lex.Administration.officeNet α σ V H

def E02_64_c3 : Prop :=
  ∀ (α σ : ℝ), 0 < α → α < σ → ∃ V H, 0 < H ∧ 0 < V - H ∧ Lex.Administration.officeNet α σ V H ≤ 0

def E02_64_c4 : Prop :=
  ∀ (ι : Type) (S : Set ι) (V κ e : ι → ℝ) (L : ℝ) (α : ℝ), 0 < α → ∀ (x : ι), (∀ y ∈ S, α * (V y - κ y) - α * (e y * L) ≤ α * (V x - κ x) - α * (e x * L)) → ∀ y ∈ S, V y - κ y - e y * L ≤ V x - κ x - e x * L

def E02_64_c5 : Prop :=
  ∀ (k v : ℝ), (∀ (V : ℝ), k < V ↔ v < V) ↔ k = v

def E02_64 : Prop :=
  E02_64_c1 ∧ E02_64_c2 ∧ E02_64_c3 ∧ E02_64_c4 ∧ E02_64_c5

theorem E02_64_holds : E02_64 := by
  unfold E02_64
  exact ⟨(by unfold E02_64_c1; exact @Lex.Administration.office_efficient_iff), (by unfold E02_64_c2; exact @Lex.Administration.underdeter_of_lt), (by unfold E02_64_c3; exact @Lex.Administration.overdeter_of_gt), (by unfold E02_64_c4; exact @Lex.Administration.office_choice_efficient), (by unfold E02_64_c5; exact @Lex.Property.compensation_efficient_iff)⟩

def E02_65_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (π : ℝ → ℝ) (B : Lex.Elections.Bought C l π), Monotone π → ∀ (c κ : ℝ), (∀ (s : C.State) (h : W.Being ⊕ W.Entity), B.given s h ≤ c) → π c ≤ κ → ∀ (s : C.State) (h : W.Being ⊕ W.Entity), C.power l s Lex.Domain.political h ≤ κ

def E02_65_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (K : Type) (inst : DecidableEq K) (l : C.Law) (π : ℝ → ℝ), Monotone π → ∀ (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity)) (given : C.State → K → ℝ), (∀ (s : C.State) (k : K), C.ctrlPower ctrl H l s Lex.Domain.political k ≤ π (given s k)) → ∀ (c κ : ℝ), (∀ (s : C.State) (k : K), given s k ≤ c) → π c ≤ κ → ∀ (s : C.State), ∀ h ∈ H, C.power l s Lex.Domain.political h ≤ κ

def E02_65_c3 : Prop :=
  ∀ (π : ℝ → ℝ), StrictMono π → ∀ (cStar κ : ℝ), π cStar = κ → ∀ (c : ℝ), π c ≤ κ ↔ c ≤ cStar

def E02_65_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lCap lDisc : C.Law) (b : W.Being) (x : W.Liberty), C.Justified lDisc → (∀ (c : W.Being) (u : W.Liberty), C.free lCap c u → C.free lDisc c u) → C.free lDisc b x → ¬C.free lCap b x → ¬C.FreestJustified lCap

def E02_65_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (K : Type) (inst : DecidableEq K) (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity)) (l : C.Law) (s : C.State) (d : Lex.Domain) (κ : ℝ), (∀ (c : K), C.ctrlPower ctrl H l s d c ≤ κ) → ∀ h ∈ H, C.power l s d h ≤ κ

def E02_65_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Lex.Concentration.Exposure C) (K : Lex.Concentration.CapLaws E),
    Lex.Concentration.ScaleAndHarm K → ∀ x ∈ K.grid, C.Justified (K.law x) → x ≤ K.utilCap

def E02_65 : Prop :=
  E02_65_c1 ∧ E02_65_c2 ∧ E02_65_c3 ∧ E02_65_c4 ∧ E02_65_c5 ∧ E02_65_c6

theorem E02_65_holds : E02_65 := by
  unfold E02_65
  exact ⟨(by unfold E02_65_c1; exact @Lex.Elections.contribution_cap), (by unfold E02_65_c2; exact @Lex.Elections.contribution_cap_ctrl), (by unfold E02_65_c3; exact @Lex.Elections.least_restrictive_cap), (by unfold E02_65_c4; exact @Lex.Elections.disclosure_before_cap), (by unfold E02_65_c5; exact @Lex.Contract.cap_of_ctrlCap), (by unfold E02_65_c6; exact @Lex.Concentration.CapLaws.justified_le_utilCap)⟩

def E02_66_c1 : Prop :=
  ∀ (p G D Ds κ : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ Ds → Ds ≤ D → 0 ≤ κ → κ ≤ p * (D - Ds) → ∀ (φ : ℝ → ℝ), Lex.Chooser φ → Lex.Concentration.lv φ p G (G - D) ≤ Lex.Concentration.lv φ p (G - κ) (G - κ - Ds)

def E02_66_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Lex.Concentration.Exposure C) (lPriv lPub : C.Law) (G D Ds κ : ℝ), E.Gives lPriv G (G - D) → E.Gives lPub (G - κ) (G - κ - Ds) → lPub ∈ C.feasible → 0 ≤ Ds → Ds ≤ D → 0 ≤ κ → κ < E.p * (D - Ds) → ¬C.Justified lPriv

def E02_66_c3 : Prop :=
  ∀ (p G D Ds κ : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ Ds → Ds ≤ D → 0 ≤ κ → κ ≤ p * (D - Ds) → ∀ (φ : ℝ → ℝ), Lex.Chooser φ → Lex.Concentration.lv φ p G (G - D) ≤ Lex.Concentration.lv φ p (G - κ) (G - κ - Ds)

def E02_66_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Lex.Concentration.Exposure C) (lC lS : C.Law) (G D Ds κ : ℝ), E.Gives lC G (G - D) → E.Gives lS (G - κ) (G - κ - Ds) → lS ∈ C.feasible → 0 ≤ Ds → Ds ≤ D → 0 ≤ κ → κ < E.p * (D - Ds) → ¬C.Justified lC

def E02_66_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lR lA : C.Law) (E E' : Lex.Concentration.Exposure C) (g w : ℝ), E.Gives lR g w → E'.Gives lA g w → ∀ (q c β : ℝ) (m : ℕ), 1 / 2 ≤ q → q ≤ 1 → 0 ≤ c → c ≤ 1 → 1 / 2 < β → E.p = 1 - Lex.Majority.jury q m → E'.p = 1 - (1 - β) * c → w < g → C.Superior lR lA

def E02_66 : Prop :=
  E02_66_c1 ∧ E02_66_c2 ∧ E02_66_c3 ∧ E02_66_c4 ∧ E02_66_c5

theorem E02_66_holds : E02_66 := by
  unfold E02_66
  exact ⟨(by unfold E02_66_c1; exact @Lex.Elections.public_funding_every_chooser), (by unfold E02_66_c2; exact @Lex.Elections.private_funding_not_justified), (by unfold E02_66_c3; exact @Lex.Concentration.split_every_chooser), (by unfold E02_66_c4; exact @Lex.Concentration.Exposure.split_rejects_concentrated), (by unfold E02_66_c5; exact @Lex.Elections.referendum_on_own_stake)⟩

def E02_67_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Chamber C holder l l'), C.EqualBadChance → W.actor (holder R.acting) → W.actor (holder R.checking) → Lex.Checks.mass C R.obstructs = Lex.Checks.mass C R.stops

def E02_67_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Chamber C holder l l'), C.EqualBadChance → W.actor (holder R.acting) → W.actor (holder R.checking) → (R.Worth ↔ R.delayMass < (Lex.Checks.badChance C (holder R.acting) - Lex.Checks.jointBad C (holder R.acting) (holder R.checking)) * (R.harmMass - R.lostMass))

def E02_67_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Chamber C holder l l'), R.Progressive → R.Worth → C.Superior l' l

def E02_67_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Chamber C holder l l'), C.EqualBadChance → W.actor (holder R.acting) → W.actor (holder R.checking) → R.harmMass = R.lostMass → 0 < R.delayMass → ¬C.Superior l' l ∧ ∀ᶠ (T : ℕ) in Filter.atTop, C.value T id l' < C.value T id l

def E02_67 : Prop :=
  E02_67_c1 ∧ E02_67_c2 ∧ E02_67_c3 ∧ E02_67_c4

theorem E02_67_holds : E02_67 := by
  unfold E02_67
  exact ⟨(by unfold E02_67_c1; exact @Lex.Checks.Chamber.mass_obstructs_eq), (by unfold E02_67_c2; exact @Lex.Checks.Chamber.worth_iff), (by unfold E02_67_c3; exact @Lex.Checks.Chamber.superior), (by unfold E02_67_c4; exact @Lex.Checks.Chamber.equal_stakes_not_superior)⟩

def E02_68_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Chamber C holder l l'), C.EqualBadChance → W.actor (holder R.acting) → W.actor (holder R.checking) → Lex.Checks.Independent C (holder R.acting) (holder R.checking) → (R.Worth ↔ R.delayMass < Lex.Checks.badChance C (holder R.acting) * (1 - Lex.Checks.badChance C (holder R.acting)) * (R.harmMass - R.lostMass))

def E02_68_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Chamber C holder l l'), (∀ (s : C.State), C.bad s (holder R.checking) ↔ C.bad s (holder R.acting)) → C.Prefers l l'

def E02_68_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Chamber C holder l l'), (∀ (s : C.State), C.bad s (holder R.checking) ↔ C.bad s (holder R.acting)) → ¬C.Superior l' l

def E02_68 : Prop :=
  E02_68_c1 ∧ E02_68_c2 ∧ E02_68_c3

theorem E02_68_holds : E02_68 := by
  unfold E02_68
  exact ⟨(by unfold E02_68_c1; exact @Lex.Checks.Chamber.worth_iff_indep), (by unfold E02_68_c2; exact @Lex.Checks.Chamber.alike_prefers_without), (by unfold E02_68_c3; exact @Lex.Checks.Chamber.alike_not_superior)⟩

def E02_69_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (K : Lex.Control C) (l : C.Law), C.CheckedC holder K l → ∀ (oE oL : C.Office), (∀ (o' : C.Office), C.checks l o' oE → o' = oL) → ¬K.Same (holder oL) (holder oE) ∧ holder oL ≠ holder oE

def E02_69_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (K : Lex.Control C) (l : C.Law), C.Justified l → Lex.Checks.CheckPremiseC C holder K → ∀ (oE oL : C.Office), (∀ (o' : C.Office), C.checks l o' oE → o' = oL) → ¬K.Same (holder oL) (holder oE) ∧ holder oL ≠ holder oE

def E02_69_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (K : Lex.Control C) (l : C.Law), C.CheckedC holder K l → ∀ (a : C.Act), C.coercive a → ∀ (o₁ o₂ : C.Office), (∀ o ∈ C.needs l a, o = o₁ ∨ o = o₂) → ¬K.Same (holder o₁) (holder o₂)

open scoped Classical in

def E02_69_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (B : Lex.Bodies C) (o : C.Office) (b : W.Being)
    (hq : B.quota o ≤ ((B.members o).erase b).card) (o' : C.Office) (s : C.State),
    (B.recuse o b hq).Errs o' s → B.Errs o' s

def E02_69 : Prop :=
  E02_69_c1 ∧ E02_69_c2 ∧ E02_69_c3 ∧ E02_69_c4

theorem E02_69_holds : E02_69 := by
  unfold E02_69
  exact ⟨(by unfold E02_69_c1; exact @Lex.Organs.incompatible), (by unfold E02_69_c2; exact @Lex.Organs.justified_incompatible), (by unfold E02_69_c3; exact @Lex.Organs.concurrence_incompatible), (by unfold E02_69_c4; exact @Lex.Bodies.errs_of_recuse)⟩

def E02_70_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Chamber C holder l l'), C.EqualBadChance → W.actor (holder R.acting) → W.actor (holder R.checking) → R.harmMass = R.lostMass → 0 < R.delayMass → ¬C.Superior l' l ∧ ∀ᶠ (T : ℕ) in Filter.atTop, C.value T id l' < C.value T id l

def E02_70_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W), C.EqualBadChance → ∀ (holder : C.Office → W.Being) (l l₁ l₂ : C.Law) (R₁ : Lex.Checks.Chamber C holder l l₁) (R₂ : Lex.Checks.Chamber C holder l l₂), W.actor (holder R₁.acting) → W.actor (holder R₁.checking) → W.actor (holder R₂.checking) → R₂.acting = R₁.acting → R₂.harmMass = R₁.harmMass → R₂.lostMass = R₁.lostMass → R₂.delayMass = R₁.delayMass → Lex.Checks.jointBad C (holder R₁.acting) (holder R₁.checking) ≤ Lex.Checks.jointBad C (holder R₁.acting) (holder R₂.checking) → R₁.lostMass ≤ R₁.harmMass → ∀ᶠ (T : ℕ) in Filter.atTop, C.value T id l₂ ≤ C.value T id l₁

def E02_70 : Prop :=
  E02_70_c1 ∧ E02_70_c2

theorem E02_70_holds : E02_70 := by
  unfold E02_70
  exact ⟨(by unfold E02_70_c1; exact @Lex.Checks.Chamber.equal_stakes_not_superior), (by unfold E02_70_c2; exact @Lex.Organs.separation_better)⟩

end Lex.Clauses.Qual.Annex
