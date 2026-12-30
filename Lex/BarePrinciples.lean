import Lex.Derived
import Lex.BareEarth

open Finset Filter

namespace Lex.BarePrinciples

variable {W : World} {C : Contract W}

theorem principles_of_account [Nonempty C.State] {l lS : C.Law} (I : Institutions C) (h : C.Justified l)
    (h1 : EqualRights.PremiseAmong C C.AlikeV) (h2 : Proportionality.MeasuresMatter C)
    (h3 : Checks.CheckPremiseC C I.holder I.toControl) (h4 : Subsidiarity.Reassign C I.move I.can)
    (h5 : Subsidiarity.DevolutionC C I.move I.can) (h6 : Subsidiarity.UnableC C I.move I.can)
    (h7 : Suffering.TriageAt C l) (h8 : Freedom.Sovereign C I.competent I.lift)
    {P : W.Being → Prop} {t μ a V : ℝ} {κ : ℕ → ℝ} (hf : lS ∈ C.feasible) (hμ : 0 < μ) (ha : 0 ≤ a)
    (hκ : ∀ n, 0 ≤ κ n) (hsum : Tendsto (fun T => ∑ n ∈ range T, κ n) atTop atTop)
    (hrise : ∀ T, ∑ n ∈ range T, max (κ (n + 1) - κ n) 0 ≤ V)
    (hstep : ∀ s n, BareEarth.above C l P t s n ≤
      κ n * BareEarth.slack (C.env l s .earth) (C.env l s .earth 0) μ a n)
    (hout : ∀ s b, ¬ P b → C.welfare lS s b = C.welfare l s b) (hS : ∀ s b, P b → t ≤ C.welfare lS s b) :
    PrinciplesV3 C I l where
  equal_rights := Derived.p1_equalRights h h1
  proportionality := Derived.p2_proportionality h h2
  checks_and_balances := Derived.p3_checksC I h h3
  subsidiarity := Derived.p4_subsidiarity I h h4 h5 h6
  protection_from_suffering := Derived.p5_triageAt h h7
  efficiency := Derived.p6_efficiency h
  freedom := Derived.p7_freedom I h h8
  environment := BareEarth.kept_for_good h hf hμ ha hκ hsum hrise hstep hout hS

theorem old_bundle_gives {l : C.Law} {I : Institutions C} (hp : Derived.PremisesV3 C I l) :
    ∃ (t μ a : ℝ) (lS : C.Law), 0 < μ ∧ 0 ≤ a ∧ lS ∈ C.feasible ∧
      Tendsto (fun T => ∑ n ∈ range T, Environment.genWeight C n) atTop atTop ∧
      (∀ T, ∑ n ∈ range T, max (Environment.genWeight C (n + 1) - Environment.genWeight C n) 0 ≤ 0) ∧
      (∀ s n, BareEarth.above C l (fun b => W.place b = .earth) t s n ≤
        Environment.genWeight C n * BareEarth.slack (C.env l s .earth) (C.env l s .earth 0) μ a n) ∧
      ∀ s b, W.place b = .earth → t ≤ C.welfare lS s b := by
  obtain ⟨e0, t, a, c, ρ, hP, hM, lS, hSf, hS⟩ := hp.environment
  refine ⟨t, a * (ρ - 1) + c, a, lS, hM.margin, hM.toGen.tangents.a_nonneg, hSf,
    (BareEarth.weights_of_equal hp.one_earth).1, (BareEarth.weights_of_equal hp.one_earth).2, fun s n => ?_,
    fun s b _ => hS s b⟩
  rw [hP.present l s]
  exact BareEarth.step_of_one hM l s n

end Lex.BarePrinciples
