import Lex.Axioms
import Lex.BequestFinite
import Lex.BequestJoint
import Lex.Clauses.Qual.FeaturesAnnex
import Lex.Cyberspace
import Lex.DoubleDistortion
import Lex.Family
import Lex.International
import Lex.Lineages
import Lex.MarketFailures
import Lex.Migrate.BequestFiniteW
import Lex.Migrate.BequestJointW
import Lex.Migrate.CyberspaceW
import Lex.Migrate.MarketFailuresTUW
import Lex.Migrate.MarketFailuresW
import Lex.Migrate.SocialInsuranceW
import Lex.Migrate.TaxBasesW
import Lex.Migrate.TaxFinanceW
import Lex.Migrate.TaxInternationalW
import Lex.Migrate.TaxW
import Lex.PersonalRights
import Lex.Polities
import Lex.PublicDebt
import Lex.Regulation
import Lex.DisclosureBoundedTransfers
import Lex.SocialInsurance
import Lex.StatusLifts
import Lex.Tax
import Lex.TaxAdmin
import Lex.TaxBases
import Lex.TaxFinance
import Lex.TaxInternational
import Lex.ThreeActors
import Lex.Transitions

set_option linter.unusedVariables false

universe u_1 u_2 u_3 u_4 u_5 u_6

namespace Lex.Clauses.Qual.Annex

def E07_1_c1 : Prop :=
  ∀ (Θ : Type) (v : Θ → ℝ → ℝ) (R : Lex.DoubleDistortion.Regime Θ) (bₑ : ℝ → ℝ) (θ : Θ) (y : ℝ), Lex.DoubleDistortion.util v R θ y = Lex.DoubleDistortion.util v { T := fun y => R.T y + R.b y - bₑ y, b := bₑ, y := R.y, g := R.g } θ y

def E07_1_c2 : Prop :=
  ∀ (Θ : Type) [inst : Fintype Θ] (v : Θ → ℝ → ℝ) (Y : Set ℝ) (w : Θ → ℝ) (E : ℝ)
    (R : Lex.DoubleDistortion.Regime Θ) (bₑ : ℝ → ℝ),
    0 < ∑ θ, w θ →
      Lex.DoubleDistortion.SelfSelects v Y R →
        Lex.DoubleDistortion.Budget w E R →
          Lex.DoubleDistortion.burden w bₑ R.y < Lex.DoubleDistortion.burden w R.b R.y →
            Lex.DoubleDistortion.SelfSelects v Y (Lex.DoubleDistortion.ksReplace w R bₑ) ∧
              Lex.DoubleDistortion.Budget w E (Lex.DoubleDistortion.ksReplace w R bₑ) ∧
                (Lex.DoubleDistortion.ksReplace w R bₑ).y = R.y ∧
                  ∀ (θ : Θ),
                    Lex.DoubleDistortion.util v R θ (R.y θ) <
                      Lex.DoubleDistortion.util v (Lex.DoubleDistortion.ksReplace w R bₑ) θ
                        ((Lex.DoubleDistortion.ksReplace w R bₑ).y θ)

def E07_1_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Θ : Type) [inst : Fintype Θ] (G : Finset W.Being) (ty : W.Being → Θ)
    (v : Θ → ℝ → ℝ) (Y : Set ℝ) (w : Θ → ℝ) (E : ℝ) (Rules : Set (ℝ → ℝ)) [Nonempty C.State]
    (P : Lex.DoubleDistortion.TaxRule C G ty v Y w E Rules),
    G.Nonempty →
      ∀ (l : C.Law),
        C.Justified l →
          Lex.DoubleDistortion.SelfSelects v Y (P.regime l) →
            Lex.DoubleDistortion.Budget w E (P.regime l) →
              ∀ bₑ ∈ Rules,
                Lex.DoubleDistortion.burden w (P.regime l).b (P.regime l).y ≤
                  Lex.DoubleDistortion.burden w bₑ (P.regime l).y

def E07_1_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Θ : Type) (inst : Fintype Θ) (G : Finset W.Being) (ty : W.Being → Θ) (v : Θ → ℝ → ℝ) (Y : Set ℝ) (w : Θ → ℝ) (E : ℝ) (Rules : Set (ℝ → ℝ)) (_inst : Nonempty C.State) (P : Lex.DoubleDistortion.TaxRule C G ty v Y w E Rules), G.Nonempty → ∀ (l : C.Law), Lex.DoubleDistortion.SelfSelects v Y (P.regime l) → Lex.DoubleDistortion.Budget w E (P.regime l) → ∀ (bₑ : ℝ → ℝ), bₑ ∈ Rules → Lex.DoubleDistortion.burden w bₑ (P.regime l).y < Lex.DoubleDistortion.burden w (P.regime l).b (P.regime l).y → ¬C.Justified l

def E07_1_c5 : Prop :=
  (Lex.Worlds.Gen3.econS Bool Set.univ Lex.DoubleDistortion.Models.wX).Justified Bool.false ∧
    (Lex.Worlds.Gen3.econS Bool Set.univ Lex.DoubleDistortion.Models.wX).Justified Bool.true ∧
      Lex.BadMinority (Lex.Worlds.Gen3.econS Bool Set.univ Lex.DoubleDistortion.Models.wX)

def E07_1 : Prop :=
  E07_1_c1 ∧ E07_1_c2 ∧ E07_1_c3 ∧ E07_1_c4 ∧ E07_1_c5

theorem E07_1_holds : E07_1 := by
  unfold E07_1
  exact ⟨(by unfold E07_1_c1; exact @Lex.DoubleDistortion.rule_as_tax), (by unfold E07_1_c2; exact @Lex.DoubleDistortion.kaplow_shavell), (by unfold E07_1_c3; exact @Lex.DoubleDistortion.Justified.efficient_rule), (by unfold E07_1_c4; exact @Lex.DoubleDistortion.not_justified_of_costlier_rule), (by unfold E07_1_c5; exact @Lex.DoubleDistortion.Models.exception_split)⟩

def E07_2_c1 : Prop :=
  ∀ (T : ℝ → ℝ), ConvexOn ℝ Set.univ T → ∀ (a b d : ℝ), a ≤ b → 0 ≤ d → T (a + d) + T b ≤ T a + T (b + d)

def E07_2_c2 : Prop :=
  ∀ (T : ℝ → ℝ), ConvexOn ℝ Set.univ T → ∀ (y y' d : ℝ), 0 ≤ d → y ≤ y' → T y - T (y - d) ≤ T y' - T (y' - d)

def E07_2_c3 : Prop :=
  ∀ (u : ℝ → ℝ) (m e gm go d : ℝ), (∀ (g : ℝ), u g - (1 - m) * g ≤ u gm - (1 - m) * gm) → HasDerivAt u d gm → (∀ (g : ℝ), g ≠ go → u g - (1 - e) * g < u go - (1 - e) * go) → m ≠ e → u gm - (1 - e) * gm < u go - (1 - e) * go

def E07_2_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → ∀ (f : ℝ → ℝ) (x xo q₀ : ℝ) (l l' : C.Law), l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - (f x - q₀ * x) = C.total G l' s - (f xo - q₀ * xo)) → (∀ (s : C.State), C.lossOf G l l' s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (f xo - q₀ * xo - (f x - q₀ * x)) → ¬C.Justified l

def E07_2 : Prop :=
  E07_2_c1 ∧ E07_2_c2 ∧ E07_2_c3 ∧ E07_2_c4

theorem E07_2_holds : E07_2 := by
  unfold E07_2
  exact ⟨(by unfold E07_2_c1; exact @Lex.TaxBases.convex_incr), (by unfold E07_2_c2; exact @Lex.TaxBases.deduction_rises), (by unfold E07_2_c3; exact @Lex.TaxBases.deduction_wrong_rate), (by unfold E07_2_c4; exact @Lex.Migrate.MarketFailuresW.not_justified_of_wedge_W)⟩

def E07_3_c1 : Prop :=
  ∀ (u : ℝ → ℝ) (m e gm go d : ℝ), (∀ (g : ℝ), u g - (1 - m) * g ≤ u gm - (1 - m) * gm) → HasDerivAt u d gm → (∀ (g : ℝ), g ≠ go → u g - (1 - e) * g < u go - (1 - e) * go) → m ≠ e → u gm - (1 - e) * gm < u go - (1 - e) * go

def E07_3_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → ∀ (f : ℝ → ℝ) (x xo q₀ : ℝ) (l l' : C.Law), l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - (f x - q₀ * x) = C.total G l' s - (f xo - q₀ * xo)) → (∀ (s : C.State), C.lossOf G l l' s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (f xo - q₀ * xo - (f x - q₀ * x)) → ¬C.Justified l

def E07_3_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lE lN : C.Law) (u : ℝ), lN ∈ C.feasible → (∀ (s : C.State), ∀ b ∈ G, C.welfare lN s b = u) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lE s b = C.welfare lN s b) → (∃ s b, C.welfare lE s b < C.welfare lN s b) → (∀ (s : C.State), ∑ b ∈ G, C.chance b * (C.welfare lE s b - C.welfare lN s b) ≤ 0) → ¬C.Justified lE

def E07_3 : Prop :=
  E07_3_c1 ∧ E07_3_c2 ∧ E07_3_c3

theorem E07_3_holds : E07_3 := by
  unfold E07_3
  exact ⟨(by unfold E07_3_c1; exact @Lex.TaxBases.deduction_wrong_rate), (by unfold E07_3_c2; exact @Lex.Migrate.MarketFailuresW.not_justified_of_wedge_W), (by unfold E07_3_c3; exact @Lex.PersonalRights.establishment_rejected)⟩

def E07_4_c1 : Prop :=
  ∀ (X : Type) (π B : X → ℝ) (x₀ xt : X) (t : ℝ), (∀ (x y : X), B x = B y) → (∀ (x : X), π x ≤ π x₀) → (∀ (x : X), π x - t * B x ≤ π xt - t * B xt) → π xt = π x₀

def E07_4_c2 : Prop :=
  ∀ (π B : ℝ → ℝ) (x₀ xt t dπ dB : ℝ), (∀ (x : ℝ), π x ≤ π x₀) → (∀ (x : ℝ), π x = π x₀ → x = x₀) → HasDerivAt π dπ x₀ → HasDerivAt B dB x₀ → dB ≠ 0 → t ≠ 0 → (∀ (x : ℝ), π x - t * B x ≤ π xt - t * B xt) → π xt < π x₀

def E07_4_c3 : Prop :=
  ∀ (β h R x tp τ t : ℝ), 0 < x → 0 < R → τ < 1 → 0 < t → ∃ t', 0 ≤ t' ∧ t' < t ∧ Lex.Tax.revenue β R x tp τ t ≤ Lex.Tax.revenue β R x tp 1 t' ∧ Lex.Tax.surplus β h R x tp τ t < Lex.Tax.surplus β h R x tp 1 t'

def E07_4_c4 : Prop :=
  ∀ (β h R x : ℝ), 0 < x → ∀ (tp τ t : ℝ), Lex.Tax.surplus β h R x tp τ t ≤ Lex.Tax.surplus β h R x h 1 0 ∧ (tp ≠ h ∨ t ≠ 0 → Lex.Tax.surplus β h R x tp τ t < Lex.Tax.surplus β h R x h 1 0) ∧ Lex.Tax.revenue β R x h 1 0 = h * (β - h) + R

def E07_4_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (l l' : C.Law) (β h R x tp τ t lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - Lex.Tax.surplus β h R x tp τ t = C.total G l' s - Lex.Tax.surplus β h R x h 1 0) → (∀ (s : C.State), C.lossOf G l l' s ≤ M) → Max.max (lam - 1) 0 * M < Lex.Tax.surplus β h R x h 1 0 - Lex.Tax.surplus β h R x tp τ t → ¬C.Justified l

def E07_4_c6 : Prop :=
  ∀ (f : ℝ → ℝ), StrictMonoOn f (Set.Ici 0) → ∀ (q ρ r : ℝ), q < ρ → 0 < r → ∃ δ, 0 < δ ∧ q + δ ≤ ρ ∧ 0 ≤ r - δ ∧ f (r - δ) < f r

def E07_4_c7 : Prop :=
  ∀ (f g : ℝ → ℝ) (r₁ r₂ d₁ d₂ : ℝ), HasDerivAt f d₁ r₁ → HasDerivAt g d₂ r₂ → d₁ ≠ d₂ → ∃ ε, f (r₁ + ε) + g (r₂ - ε) < f r₁ + g r₂

def E07_4_c8 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (inh : ℝ → C.Law) (e : ℝ) (A : W.Being → ℝ) (τ : ℝ), (∀ (τ : ℝ) (s : C.State), ∀ b ∈ G, C.welfare (inh τ) s b = e + (1 - τ) * A b + τ * HDiv.hDiv (α := ℝ) (∑ c ∈ G, C.chance c * A c) (∑ c ∈ G, C.chance c)) → (∀ (τ τ' : ℝ) (s : C.State), ∀ b ∉ G, C.welfare (inh τ) s b = C.welfare (inh τ') s b) → τ ≠ 1 → (∃ b ∈ G, A b ≠ HDiv.hDiv (α := ℝ) (∑ c ∈ G, C.chance c * A c) (∑ c ∈ G, C.chance c)) → C.Superior (inh 1) (inh τ)

def E07_4_c9 : Prop :=
  ∀ (ρ i : ℝ) (τ : ℕ → ℝ) (N : ℕ), Lex.Transitions.priceN ρ i (fun x => 0) N - Lex.Transitions.priceN ρ i τ N = Lex.Transitions.revenuePV ρ i τ N

def E07_4_c10 : Prop :=
  ∀ (ρ i τ : ℝ), Lex.Transitions.price ρ i 0 - Lex.Transitions.price ρ i τ = τ * ρ / i

def E07_4_c11 : Prop :=
  ∀ (ρ i τ : ℝ), i ≠ 0 → τ ≠ 1 → ρ ≠ 0 → (1 - τ) * ρ / Lex.Transitions.price ρ i τ = i

def E07_4_c12 : Prop :=
  ∀ (x i : ℝ) (d : ℕ), 1 + i ≠ 0 → x * (1 + i) ^ d / (1 + i) ^ d = x

def E07_4_c13 : Prop :=
  ∀ (φ : ℝ → ℝ),
    Lex.Chooser φ →
      ∀ (n : ℕ),
        0 < n → ∀ (wL wG x : ℝ), 0 ≤ x → wL + x ≤ wG - x / ↑n → φ wL + ↑n * φ wG ≤ φ (wL + x) + ↑n * φ (wG - x / ↑n)

def E07_4 : Prop :=
  E07_4_c1 ∧ E07_4_c2 ∧ E07_4_c3 ∧ E07_4_c4 ∧ E07_4_c5 ∧ E07_4_c6 ∧ E07_4_c7 ∧ E07_4_c8 ∧ E07_4_c9 ∧ E07_4_c10 ∧ E07_4_c11 ∧ E07_4_c12 ∧ E07_4_c13

theorem E07_4_holds : E07_4 := by
  unfold E07_4
  exact ⟨(by unfold E07_4_c1; exact @Lex.Tax.inelastic_no_distortion), (by unfold E07_4_c2; exact @Lex.Tax.responsive_distorts), (by unfold E07_4_c3; exact @Lex.Tax.rent_before_effort), (by unfold E07_4_c4; exact @Lex.Tax.priority), (by unfold E07_4_c5; exact @Lex.Migrate.TaxW.distorting_mix_not_justified_W), (by unfold E07_4_c6; exact @Lex.TaxBases.zero_burden_first), (by unfold E07_4_c7; exact @Lex.TaxBases.exchange_improves), (by unfold E07_4_c8; exact @Lex.Tax.inheritance_equalize_superior), (by unfold E07_4_c9; exact @Lex.Transitions.holder_loss_path), (by unfold E07_4_c10; exact @Lex.Transitions.holder_bears_all), (by unfold E07_4_c11; exact @Lex.Transitions.later_buyer_return), (by unfold E07_4_c12; exact @Lex.Transitions.deferral_neutral), (by unfold E07_4_c13; exact @Lex.Contract.share_loss)⟩

def E07_5_c1 : Prop :=
  ∀ (β h R x tp τ t : ℝ), tp < h → h + tp ≤ β → Lex.Tax.surplus β h R x tp τ t < Lex.Tax.surplus β h R x h τ t ∧ Lex.Tax.revenue β R x tp τ t ≤ Lex.Tax.revenue β R x h τ t

def E07_5_c2 : Prop :=
  ∀ (β h R x tp τ t : ℝ), Lex.Tax.surplus β h R x h τ t - Lex.Tax.surplus β h R x tp τ t = (tp - h) ^ 2 / 2

def E07_5_c3 : Prop :=
  ∀ (β h R x : ℝ), 0 < x → ∀ (tp τ t : ℝ), Lex.Tax.surplus β h R x tp τ t ≤ Lex.Tax.surplus β h R x h 1 0 ∧ (tp ≠ h ∨ t ≠ 0 → Lex.Tax.surplus β h R x tp τ t < Lex.Tax.surplus β h R x h 1 0) ∧ Lex.Tax.revenue β R x h 1 0 = h * (β - h) + R

def E07_5_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (l l' : C.Law) (β h R x tp τ t lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - Lex.Tax.surplus β h R x tp τ t = C.total G l' s - Lex.Tax.surplus β h R x h 1 0) → (∀ (s : C.State), C.lossOf G l l' s ≤ M) → Max.max (lam - 1) 0 * M < Lex.Tax.surplus β h R x h 1 0 - Lex.Tax.surplus β h R x tp τ t → ¬C.Justified l

def E07_5_c5 : Prop :=
  ∀ (π H : ℝ → ℝ) (qs : ℝ), ConcaveOn ℝ Set.univ π → DifferentiableAt ℝ π qs → DifferentiableAt ℝ H qs → (∀ (q : ℝ), π q - H q ≤ π qs - H qs) → ∀ (q : ℝ), π q - deriv H qs * q ≤ π qs - deriv H qs * qs

def E07_5_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lam : ℝ) (lf lp : C.Law) (b : W.Being) (lvl : C.Action → ℝ) (π H : ℝ → ℝ) (κ qs : ℝ), Lex.MarketFailures.Externality C G lf lp b lvl π H κ qs → C.CostlyTransfers G lam → 0 ≤ lam → lp ∈ C.feasible → (∀ (s : C.State), Max.max (lam - 1) 0 * C.lossOf G lf lp s ≤ C.total G lp s - C.total G lf s) → (∀ (s : C.State), C.total G lf s < C.total G lp s → Max.max (lam - 1) 0 * C.lossOf G lf lp s < C.total G lp s - C.total G lf s) → ¬C.Justified lf

def E07_5_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lf lp : C.Law) (b : W.Being) (lvl : C.Action → ℝ) (π H : ℝ → ℝ) (κ qs : ℝ), Lex.MarketFailures.Externality C G lf lp b lvl π H κ qs → C.BoundedTransfers G → lp ∈ C.feasible → ¬C.Justified lf

def E07_5 : Prop :=
  E07_5_c1 ∧ E07_5_c2 ∧ E07_5_c3 ∧ E07_5_c4 ∧ E07_5_c5 ∧ E07_5_c6 ∧ E07_5_c7

theorem E07_5_holds : E07_5 := by
  unfold E07_5
  exact ⟨(by unfold E07_5_c1; exact @Lex.Tax.pigou_before_effort), (by unfold E07_5_c2; exact @Lex.Tax.pigou_best), (by unfold E07_5_c3; exact @Lex.Tax.priority), (by unfold E07_5_c4; exact @Lex.Migrate.TaxW.distorting_mix_not_justified_W), (by unfold E07_5_c5; exact @Lex.MarketFailures.pigou_charge), (by unfold E07_5_c6; exact @Lex.Migrate.MarketFailuresTUW.Externality.not_justified_W), (by unfold E07_5_c7; exact @Lex.DisclosureBoundedTransfers.externality_not_justified_bounded)⟩

def E07_6_c1 : Prop :=
  ∀ (β h R x tp τ t : ℝ), Lex.Tax.surplus β h R x h τ t - Lex.Tax.surplus β h R x tp τ t = (tp - h) ^ 2 / 2

def E07_6_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (l l' : C.Law) (β h R x tp τ t lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - Lex.Tax.surplus β h R x tp τ t = C.total G l' s - Lex.Tax.surplus β h R x h 1 0) → (∀ (s : C.State), C.lossOf G l l' s ≤ M) → Max.max (lam - 1) 0 * M < Lex.Tax.surplus β h R x h 1 0 - Lex.Tax.surplus β h R x tp τ t → ¬C.Justified l

def E07_6_c3 : Prop :=
  ∀ (vL vH h : ℝ → ℝ) (e wL wH p E : ℝ), 0 < wL → 0 < wH → ∀ (xo : ℝ), 0 ≤ xo → (∀ (x : ℝ), x ≠ xo → h x - (p + e * (wL + wH)) * x < h xo - (p + e * (wL + wH)) * xo) → ∀ (A : Lex.Tax.SAlloc), Lex.Tax.SAdmissible vL vH h h wL wH p E A → A.bL ≠ xo ∨ A.bH ≠ xo → ∃ A', Lex.Tax.SAdmissible vL vH h h wL wH p E A' ∧ A'.bL = xo ∧ A'.bH = xo ∧ A'.yL = A.yL ∧ A'.yH = A.yH ∧ Lex.Tax.SUL vL h A - Lex.TaxBases.harm e wL wH A < Lex.Tax.SUL vL h A' - Lex.TaxBases.harm e wL wH A' ∧ Lex.Tax.SUH vH h A - Lex.TaxBases.harm e wL wH A < Lex.Tax.SUH vH h A' - Lex.TaxBases.harm e wL wH A'

def E07_6_c4 : Prop :=
  ∀ (vL vH h : ℝ → ℝ) (e p E : ℝ) (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (alloc : C.Law → Lex.Tax.SAlloc) (_inst : Nonempty C.State), Lex.TaxBases.TwoTypesX C G ty vL vH h p e E alloc → ∀ (xo : ℝ), 0 ≤ xo → (∀ (x : ℝ), x ≠ xo → h x - (p + e * (C.wt G ty Bool.false + C.wt G ty Bool.true)) * x < h xo - (p + e * (C.wt G ty Bool.false + C.wt G ty Bool.true)) * xo) → ∀ (l : C.Law), C.Justified l → Lex.Tax.SAdmissible vL vH h h (C.wt G ty Bool.false) (C.wt G ty Bool.true) p E (alloc l) → (alloc l).bL = xo ∧ (alloc l).bH = xo

def E07_6_c5 : Prop :=
  ∀ (h : ℝ → ℝ) (p xo m d : ℝ), 0 < xo → (∀ (x : ℝ), 0 ≤ x → h x - (p + m) * x ≤ h xo - (p + m) * xo) → HasDerivAt h d xo → d = p + m

def E07_6_c6 : Prop :=
  ∀ (β h R x τ t : ℝ), 0 < x → 0 < t → t < 1 / 2 → 2 * h < β → ∃ tp' t', h < tp' ∧ t' < t ∧ Lex.Tax.revenue β R x h τ t ≤ Lex.Tax.revenue β R x tp' τ t' ∧ Lex.Tax.surplus β h R x h τ t < Lex.Tax.surplus β h R x tp' τ t'

def E07_6_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → ∀ (β h R x τ t tp' t' : ℝ) (l l' : C.Law), l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - Lex.Tax.surplus β h R x h τ t = C.total G l' s - Lex.Tax.surplus β h R x tp' τ t') → (∀ (s : C.State), C.lossOf G l l' s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (Lex.Tax.surplus β h R x tp' τ t' - Lex.Tax.surplus β h R x h τ t) → ¬C.Justified l

def E07_6 : Prop :=
  E07_6_c1 ∧ E07_6_c2 ∧ E07_6_c3 ∧ E07_6_c4 ∧ E07_6_c5 ∧ E07_6_c6 ∧ E07_6_c7

theorem E07_6_holds : E07_6 := by
  unfold E07_6
  exact ⟨(by unfold E07_6_c1; exact @Lex.Tax.pigou_best), (by unfold E07_6_c2; exact @Lex.Migrate.TaxW.distorting_mix_not_justified_W), (by unfold E07_6_c3; exact @Lex.TaxBases.charge_exact_clean), (by unfold E07_6_c4; exact @Lex.TaxBases.Justified.charge_exact), (by unfold E07_6_c5; exact @Lex.TaxBases.charge_as_price), (by unfold E07_6_c6; exact @Lex.TaxBases.sandmo_markup), (by unfold E07_6_c7; exact @Lex.Migrate.TaxBasesW.pigou_exact_not_justified_flat_W)⟩

def E07_7_c1 : Prop :=
  ∀ (vL vH h : ℝ → ℝ) (p E : ℝ) (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (alloc : C.Law → Lex.Tax.SAlloc) (_inst : Nonempty C.State), Lex.TaxBases.TwoTypesX C G ty vL vH h p 0 E alloc → ∀ (xo : ℝ), 0 ≤ xo → (∀ (x : ℝ), x ≠ xo → h x - p * x < h xo - p * xo) → ∀ (l : C.Law), C.Justified l → Lex.Tax.SAdmissible vL vH h h (C.wt G ty Bool.false) (C.wt G ty Bool.true) p E (alloc l) → (alloc l).bL = xo ∧ (alloc l).bH = xo

def E07_7_c2 : Prop :=
  ∀ (f : ℝ → ℝ) (x xo q q₀ d : ℝ),
    (∀ (x' : ℝ), f x' - q * x' ≤ f x - q * x) →
      HasDerivAt f d x →
        (∀ (x' : ℝ), x' ≠ xo → f x' - q₀ * x' < f xo - q₀ * xo) → q ≠ q₀ → f x - q₀ * x < f xo - q₀ * xo

def E07_7_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → ∀ (f : ℝ → ℝ) (x xo q₀ : ℝ) (l l' : C.Law), l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - (f x - q₀ * x) = C.total G l' s - (f xo - q₀ * xo)) → (∀ (s : C.State), C.lossOf G l l' s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (f xo - q₀ * xo - (f x - q₀ * x)) → ¬C.Justified l

def E07_7_c4 : Prop :=
  Lex.ThreeActors.Tax3.nsC.Justified Lex.Tax.Models.Ans ∧ Lex.Tax.Models.Ans.bL ≠ 1 ∧ (∀ (b : ℝ), b ≠ 1 → Lex.Tax.Models.hq b - 1 * b < Lex.Tax.Models.hq 1 - 1 * 1) ∧ Lex.Tax.Models.hq 1 ≠ Lex.Tax.Models.hq' 1

def E07_7 : Prop :=
  E07_7_c1 ∧ E07_7_c2 ∧ E07_7_c3 ∧ E07_7_c4

theorem E07_7_holds : E07_7 := by
  unfold E07_7
  exact ⟨(by unfold E07_7_c1; exact @Lex.TaxBases.Justified.uniform_goods), (by unfold E07_7_c2; exact @Lex.MarketFailures.wedge_loss), (by unfold E07_7_c3; exact @Lex.Migrate.MarketFailuresW.not_justified_of_wedge_W), (by unfold E07_7_c4; exact @Lex.ThreeActors.Tax3.separability_needed)⟩

def E07_8_c1 : Prop :=
  ∀ (v₁ v₂ v₃ t : ℝ), t * v₁ + t * (v₁ * (1 + t) + v₂ + v₃) = t * (v₁ + v₂ + v₃) + t * v₁ * (1 + t) ∧ t * v₁ + t * v₂ = t * (v₁ + v₂)

def E07_8_c2 : Prop :=
  ∀ (ι : Type) (S U : Finset ι), S ⊆ U → ∀ (g : ι → ℝ), LE.le (α := ℝ) (∑ i ∈ S, g i) (∑ i ∈ U with 0 ≤ g i, g i)

def E07_8_c3 : Prop :=
  ∀ (μ t c v : ℝ), 0 < μ * t → (0 ≤ μ * t * v - c ↔ c / (μ * t) ≤ v)

def E07_8_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → ∀ (f : ℝ → ℝ) (x xo q₀ : ℝ) (l l' : C.Law), l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - (f x - q₀ * x) = C.total G l' s - (f xo - q₀ * xo)) → (∀ (s : C.State), C.lossOf G l l' s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (f xo - q₀ * xo - (f x - q₀ * x)) → ¬C.Justified l

def E07_8 : Prop :=
  E07_8_c1 ∧ E07_8_c2 ∧ E07_8_c3 ∧ E07_8_c4

theorem E07_8_holds : E07_8 := by
  unfold E07_8
  exact ⟨(by unfold E07_8_c1; exact @Lex.TaxBases.exemption_cascades), (by unfold E07_8_c2; exact @Lex.TaxBases.threshold_optimal), (by unfold E07_8_c3; exact @Lex.TaxBases.threshold_form), (by unfold E07_8_c4; exact @Lex.Migrate.MarketFailuresW.not_justified_of_wedge_W)⟩

def E07_9_c1 : Prop :=
  ∀ (F : ℝ → ℝ) (p t mt mo d : ℝ), p ≠ 0 → t ≠ 0 → (∀ (m : ℝ), F m - (1 + t) * p * m ≤ F mt - (1 + t) * p * mt) → HasDerivAt F d mt → (∀ (m : ℝ), m ≠ mo → F m - p * m < F mo - p * mo) → F mt - p * mt < F mo - p * mo

def E07_9_c2 : Prop :=
  ∀ (S : ℕ → ℝ) (t : ℝ) (n : ℕ), ∑ i ∈ Finset.range n, t * (S (i + 1) - S i) = t * (S n - S 0)

def E07_9_c3 : Prop :=
  ∀ (v₁ v₂ t : ℝ), (v₁ * (1 + t) + v₂) * (1 + t) - (v₁ + v₂) = t * (v₁ + v₂) + t * v₁ * (1 + t) ∧ (v₁ + v₂) * (1 + t) - (v₁ + v₂) = t * (v₁ + v₂)

def E07_9_c4 : Prop :=
  ∀ (v₁ t : ℝ), 0 < v₁ → 0 < t → 0 < t * v₁ * (1 + t)

def E07_9_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → ∀ (f : ℝ → ℝ) (x xo q₀ : ℝ) (l l' : C.Law), l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - (f x - q₀ * x) = C.total G l' s - (f xo - q₀ * xo)) → (∀ (s : C.State), C.lossOf G l l' s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (f xo - q₀ * xo - (f x - q₀ * x)) → ¬C.Justified l

def E07_9_c6 : Prop :=
  ∀ (R K t : ℝ), K < R → R - K < t * R → 0 < R - K ∧ R - K - t * R < 0

def E07_9_c7 : Prop :=
  ∀ (v₁ v₂ t : ℝ), (v₁ * (1 + t) + v₂) * (1 + t) - (v₁ + v₂) = t * (v₁ + v₂) + t * v₁ * (1 + t) ∧ (v₁ + v₂) * (1 + t) - (v₁ + v₂) = t * (v₁ + v₂)

def E07_9_c8 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lD lP : C.Law) (κ : C.State → ℝ) (σ lam M : ℝ), C.SocialCost G lD lP κ σ 0 → C.CostlyTransfers G lam → 0 ≤ lam → lP ∈ C.feasible → (∀ (s : C.State), C.lossOf G lD lP s ≤ M) → Max.max (lam - 1) 0 * M < σ → ¬C.Justified lD

def E07_9 : Prop :=
  E07_9_c1 ∧ E07_9_c2 ∧ E07_9_c3 ∧ E07_9_c4 ∧ E07_9_c5 ∧ E07_9_c6 ∧ E07_9_c7 ∧ E07_9_c8

theorem E07_9_holds : E07_9 := by
  unfold E07_9
  exact ⟨(by unfold E07_9_c1; exact @Lex.TaxBases.input_tax_loss), (by unfold E07_9_c2; exact @Lex.TaxBases.vat_telescopes), (by unfold E07_9_c3; exact @Lex.TaxBases.turnover_cascades), (by unfold E07_9_c4; exact @Lex.TaxBases.turnover_excess_pos), (by unfold E07_9_c5; exact @Lex.Migrate.MarketFailuresW.not_justified_of_wedge_W), (by unfold E07_9_c6; exact @Lex.Cyberspace.turnover_shuts), (by unfold E07_9_c7; exact @Lex.Cyberspace.dst_cascades), (by unfold E07_9_c8; exact @Lex.Migrate.CyberspaceW.dst_not_justified_W)⟩

def E07_10_c1 : Prop :=
  ∀ (β h R x tp τ t : ℝ), tp ≠ h → Lex.Tax.surplus β h R x tp τ t < Lex.Tax.surplus β h R x h τ t

def E07_10_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → ∀ (β h R x tp τ t : ℝ) (l l' : C.Law), l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - Lex.Tax.surplus β h R x tp τ t = C.total G l' s - Lex.Tax.surplus β h R x h τ t) → (∀ (s : C.State), C.lossOf G l l' s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (Lex.Tax.surplus β h R x h τ t - Lex.Tax.surplus β h R x tp τ t) → ¬C.Justified l

def E07_10_c3 : Prop :=
  ∀ (vL vH h : ℝ → ℝ) (p E : ℝ) (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (alloc : C.Law → Lex.Tax.SAlloc) (_inst : Nonempty C.State), Lex.TaxBases.TwoTypesX C G ty vL vH h p 0 E alloc → ∀ (xo : ℝ), 0 ≤ xo → (∀ (x : ℝ), x ≠ xo → h x - p * x < h xo - p * xo) → ∀ (l : C.Law), C.Justified l → Lex.Tax.SAdmissible vL vH h h (C.wt G ty Bool.false) (C.wt G ty Bool.true) p E (alloc l) → (alloc l).bL = xo ∧ (alloc l).bH = xo

def E07_10_c4 : Prop :=
  ∀ (t : ℝ), 2 * (2 - t) - (2 - t) ^ 2 / 2 - t * (2 - t) + t * (2 - t) = (4 - t ^ 2) / 2

def E07_10_c5 : Prop :=
  Lex.TaxBases.Models.eC.Superior (1 / 2) 0 ∧ ¬Lex.TaxBases.Models.eC.Justified 0 ∧ Lex.BadMinority Lex.TaxBases.Models.eC

def E07_10 : Prop :=
  E07_10_c1 ∧ E07_10_c2 ∧ E07_10_c3 ∧ E07_10_c4 ∧ E07_10_c5

theorem E07_10_holds : E07_10 := by
  unfold E07_10
  exact ⟨(by unfold E07_10_c1; exact @Lex.TaxBases.excise_loss), (by unfold E07_10_c2; exact @Lex.Migrate.TaxBasesW.excise_not_justified_W), (by unfold E07_10_c3; exact @Lex.TaxBases.Justified.uniform_goods), (by unfold E07_10_c4; exact @Lex.TaxBases.Models.internality_welfare), (by unfold E07_10_c5; exact @Lex.TaxBases.Models.excise_internality)⟩

def E07_11_c1 : Prop :=
  ∀ (vb vs t : ℝ), 0 < vb - vs → vb - vs < t → Lex.TaxBases.saleSurplus vb vs t = 0 ∧ Lex.TaxBases.saleSurplus vb vs 0 = vb - vs

def E07_11_c2 : Prop :=
  ∀ (vb vs L : ℝ), vb - L - (vs - L) = vb - vs

def E07_11_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → ∀ (l l' : C.Law) (S S' : ℝ), l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - S = C.total G l' s - S') → (∀ (s : C.State), C.lossOf G l l' s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (S' - S) → ¬C.Justified l

def E07_11 : Prop :=
  E07_11_c1 ∧ E07_11_c2 ∧ E07_11_c3

theorem E07_11_holds : E07_11 := by
  unfold E07_11
  exact ⟨(by unfold E07_11_c1; exact @Lex.TaxBases.transfer_tax_blocks), (by unfold E07_11_c2; exact @Lex.TaxBases.land_value_tax_neutral), (by unfold E07_11_c3; exact @Lex.Migrate.MarketFailuresW.not_justified_of_deadweight_W)⟩

def E07_12_c1 : Prop :=
  ∀ (w r τc c1 c2 : ℝ), 0 < 1 + τc → (1 + τc) * (c1 + c2 / (1 + r)) = w → c1 + c2 / (1 + r) = w - w * τc / (1 + τc) ∧ τc * (c1 + c2 / (1 + r)) = w * τc / (1 + τc)

def E07_12_c2 : Prop :=
  ∀ (U : ℝ → ℝ → ℝ) (w r τ c1 d1 d2 : ℝ), 0 < 1 + r → (∀ (e1 e2 : ℝ), e1 + e2 / (1 + r) = w - (w - c1) * r * τ / (1 + r) → U e1 e2 ≤ U d1 d2) → U c1 ((w - c1) * (1 + r * (1 - τ))) ≤ U d1 d2

def E07_12_c3 : Prop :=
  ∀ (a w r τ : ℝ), 0 < 1 + r → Lex.Tax.Uq a (a - (1 + r)) ((1 + r) * (w - (w - (a - (1 + r * (1 - τ)))) * r * τ / (1 + r) - (a - (1 + r)))) - Lex.Tax.Uq a (a - (1 + r * (1 - τ))) ((w - (a - (1 + r * (1 - τ)))) * (1 + r * (1 - τ))) = (r * τ) ^ 2 / 2

def E07_12_c4 : Prop :=
  ∀ (vL vH h : ℝ → ℝ) (wL wH p E bs : ℝ),
    0 < wL →
      0 < wH →
        0 ≤ bs →
          (∀ (b : ℝ), b ≠ bs → h b - p * b < h bs - p * bs) →
            ∀ (A : Lex.Tax.SAlloc),
              Lex.Tax.SAdmissible vL vH h h wL wH p E A →
                A.bL ≠ bs ∨ A.bH ≠ bs →
                  ∃ A',
                    Lex.Tax.SAdmissible vL vH h h wL wH p E A' ∧
                      A'.bL = bs ∧
                        A'.bH = bs ∧
                          A'.yL = A.yL ∧
                            A'.yH = A.yH ∧
                              Lex.Tax.SUL vL h A < Lex.Tax.SUL vL h A' ∧ Lex.Tax.SUH vH h A < Lex.Tax.SUH vH h A'

def E07_12_c5 : Prop :=
  ∀ (vL vH : ℝ → ℝ) (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (ty : W.Being → Bool) (h : ℝ → ℝ) (p E bs : ℝ) (alloc : C.Law → Lex.Tax.SAlloc), Lex.Tax.TwoTypesS C G ty vL vH h h p E alloc → 0 ≤ bs → (∀ (b : ℝ), b ≠ bs → h b - p * b < h bs - p * bs) → ∀ (l : C.Law), C.Justified l → Lex.Tax.SAdmissible vL vH h h (C.wt G ty Bool.false) (C.wt G ty Bool.true) p E (alloc l) → (alloc l).bL = bs ∧ (alloc l).bH = bs

def E07_12_c6 : Prop :=
  Lex.ThreeActors.Tax3.nsC.Justified Lex.Tax.Models.Ans ∧ Lex.Tax.Models.Ans.bL ≠ 1 ∧ (∀ (b : ℝ), b ≠ 1 → Lex.Tax.Models.hq b - 1 * b < Lex.Tax.Models.hq 1 - 1 * 1) ∧ Lex.Tax.Models.hq 1 ≠ Lex.Tax.Models.hq' 1

def E07_12 : Prop :=
  E07_12_c1 ∧ E07_12_c2 ∧ E07_12_c3 ∧ E07_12_c4 ∧ E07_12_c5 ∧ E07_12_c6

theorem E07_12_holds : E07_12 := by
  unfold E07_12
  exact ⟨(by unfold E07_12_c1; exact @Lex.Tax.consumption_tax_lumpSum), (by unfold E07_12_c2; exact @Lex.Tax.consumption_tax_better), (by unfold E07_12_c3; exact @Lex.Tax.saving_tax_loss), (by unfold E07_12_c4; exact @Lex.Tax.atkinson_stiglitz), (by unfold E07_12_c5; exact @Lex.Tax.Justified.saving_undistorted), (by unfold E07_12_c6; exact @Lex.ThreeActors.Tax3.separability_needed)⟩

def E07_13_c1 : Prop :=
  ∀ (R : ℝ → ℝ) (r τ It Io d : ℝ), 0 < r → 0 < τ → τ < 1 → (∀ (I : ℝ), -I + (R I - τ * (R I - I)) / (1 + r) ≤ -It + (R It - τ * (R It - It)) / (1 + r)) → HasDerivAt R d It → (∀ (I : ℝ), I ≠ Io → Lex.TaxBases.npv r I (R I) < Lex.TaxBases.npv r Io (R Io)) → Lex.TaxBases.npv r It (R It) < Lex.TaxBases.npv r Io (R Io)

def E07_13_c2 : Prop :=
  ∀ (r τ d d' : ℝ), 0 < r * τ → d < d' → (1 - d') * r + d' * (r * (1 - τ)) < (1 - d) * r + d * (r * (1 - τ)) ∧ (1 - d) * (r * (1 - τ)) + d * (r * (1 - τ)) = r * (1 - τ)

def E07_13_c3 : Prop :=
  ∀ (r τ : ℝ),
    τ < 1 →
      ∀ (I R I' R' : ℝ),
        -(1 - τ) * I + (1 - τ) * R / (1 + r) = (1 - τ) * Lex.TaxBases.npv r I R ∧
          ((1 - τ) * Lex.TaxBases.npv r I R ≤ (1 - τ) * Lex.TaxBases.npv r I' R' ↔
            Lex.TaxBases.npv r I R ≤ Lex.TaxBases.npv r I' R')

def E07_13_c4 : Prop :=
  ∀ (r τ I R : ℝ), 1 + r ≠ 0 → -I + (R - τ * (R - (1 + r) * I)) / (1 + r) = (1 - τ) * Lex.TaxBases.npv r I R

def E07_13_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law), (∀ (s : C.State) (b : W.Being), C.welfare l' s b = C.welfare l s b) → ∀ (T : ℕ) (φ : ℝ → ℝ), C.value T φ l' = C.value T φ l

def E07_13_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → ∀ (l l' : C.Law) (S S' : ℝ), l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - S = C.total G l' s - S') → (∀ (s : C.State), C.lossOf G l l' s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (S' - S) → ¬C.Justified l

def E07_13 : Prop :=
  E07_13_c1 ∧ E07_13_c2 ∧ E07_13_c3 ∧ E07_13_c4 ∧ E07_13_c5 ∧ E07_13_c6

theorem E07_13_holds : E07_13 := by
  unfold E07_13
  exact ⟨(by unfold E07_13_c1; exact @Lex.TaxBases.income_tax_distorts), (by unfold E07_13_c2; exact @Lex.TaxBases.debt_bias), (by unfold E07_13_c3; exact @Lex.TaxBases.cashflow_neutral), (by unfold E07_13_c4; exact @Lex.TaxBases.ace_eq_cashflow), (by unfold E07_13_c5; exact @Lex.TaxBases.incidence_only), (by unfold E07_13_c6; exact @Lex.Migrate.MarketFailuresW.not_justified_of_deadweight_W)⟩

def E07_14_c1 : Prop :=
  ∀ (V B rA τ : ℝ), V * (1 + rA) - Lex.TaxBases.keepVal V B rA τ = τ * (V * (1 + rA) - B) ∧ Lex.TaxBases.switchVal 1 0 (1 / 10) (1 / 4) < 1 * (1 + 0)

def E07_14_c2 : Prop :=
  ∀ (V r τ : ℝ), 0 < V → 0 < τ → τ < 1 → 0 < r → r * (1 - τ / 2) < r ∧ Lex.TaxBases.switchVal V 0 r τ < Lex.TaxBases.keepVal V 0 (r * (1 - τ / 2)) τ

def E07_14_c3 : Prop :=
  ∀ (V B rA r τ : ℝ), Lex.TaxBases.switchVal V B r τ - Lex.TaxBases.retroKeep V B rA r τ = (1 - τ) * V * (r - rA)

def E07_14_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → ∀ (l l' : C.Law) (S S' : ℝ), l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - S = C.total G l' s - S') → (∀ (s : C.State), C.lossOf G l l' s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (S' - S) → ¬C.Justified l

def E07_14 : Prop :=
  E07_14_c1 ∧ E07_14_c2 ∧ E07_14_c3 ∧ E07_14_c4

theorem E07_14_holds : E07_14 := by
  unfold E07_14
  exact ⟨(by unfold E07_14_c1; exact @Lex.TaxBases.stepup_forgives), (by unfold E07_14_c2; exact @Lex.TaxBases.lock_in), (by unfold E07_14_c3; exact @Lex.TaxBases.retrospective_neutral), (by unfold E07_14_c4; exact @Lex.Migrate.MarketFailuresW.not_justified_of_deadweight_W)⟩

def E07_15_c1 : Prop :=
  ∀ (V rA r τ : ℝ), 0 < V → τ < 1 → (Lex.TaxBases.keepVal V 0 rA τ < Lex.TaxBases.switchVal V 0 r τ ↔ rA < r * (1 - τ))

def E07_15_c2 : Prop :=
  ∀ (V r τ : ℝ), 0 < V → 0 < τ → τ < 1 → 0 < r → r * (1 - τ / 2) < r ∧ Lex.TaxBases.switchVal V 0 r τ < Lex.TaxBases.keepVal V 0 (r * (1 - τ / 2)) τ

def E07_15_c3 : Prop :=
  ∀ (V B rA r τ : ℝ), Lex.TaxBases.switchVal V B r τ - Lex.TaxBases.retroKeep V B rA r τ = (1 - τ) * V * (r - rA)

def E07_15_c4 : Prop :=
  ∀ (V B π : ℝ), B < V → V < B * (1 + π) → 0 < V - B ∧ V - B * (1 + π) < 0

def E07_15_c5 : Prop :=
  ∀ (a τ : ℝ), 0 ≤ a → 0 ≤ τ → τ ≤ 1 → ∀ (n : ℕ), (1 + a * (1 - τ)) ^ n ≤ (1 - τ) * (1 + a) ^ n + τ

def E07_15_c6 : Prop :=
  ∀ (a τ : ℝ), 0 < a → 0 < τ → τ < 1 → ∀ (n : ℕ), 2 ≤ n → (1 + a * (1 - τ)) ^ n < (1 - τ) * (1 + a) ^ n + τ

def E07_15_c7 : Prop :=
  ∀ (D : ℕ → ℝ) (n : ℕ) (τ : ℝ), 0 < τ → (∃ j ≤ n, D j < D n) → ∃ k ≤ n, (∀ j ≤ n, D k ≤ D j) ∧ τ * (D k - D 0) < τ * (D n - D 0)

def E07_15_c8 : Prop :=
  ∀ (R : ℝ), R ≠ 0 → ∀ (τ : ℝ) (P : ℕ → ℝ) (n : ℕ), τ * (P n - R ^ n * P 0) / R ^ n = ∑ t ∈ Finset.range n, τ * (P (t + 1) - R * P t) / R ^ (t + 1)

def E07_15_c9 : Prop :=
  ∀ (R : ℝ), R ≠ 0 → ∀ (τ : ℝ) (P : ℕ → ℝ) (n : ℕ), ∑ t ∈ Finset.range n, τ * (P (t + 1) - R * P t) / R ^ (t + 1) = τ * (P n / R ^ n - P 0)

def E07_15_c10 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lam : ℝ) [Nonempty C.State] (G : Finset W.Being),
    C.CostlyTransfers G lam →
      1 ≤ lam →
        ∀ (l l' : C.Law) (S k M : ℝ),
          l' ∈ C.feasible →
            (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) →
              (∀ (s : C.State), C.total G l s - (S - k) = C.total G l' s - S) →
                (∀ (s : C.State), C.lossOf G l l' s ≤ M) → (lam - 1) * M < k → ¬C.Justified l

def E07_15 : Prop :=
  E07_15_c1 ∧ E07_15_c2 ∧ E07_15_c3 ∧ E07_15_c4 ∧ E07_15_c5 ∧ E07_15_c6 ∧ E07_15_c7 ∧ E07_15_c8 ∧ E07_15_c9 ∧ E07_15_c10

theorem E07_15_holds : E07_15 := by
  unfold E07_15
  exact ⟨(by unfold E07_15_c1; exact @Lex.TaxBases.lock_in_iff), (by unfold E07_15_c2; exact @Lex.TaxBases.lock_in), (by unfold E07_15_c3; exact @Lex.TaxBases.retrospective_neutral), (by unfold E07_15_c4; exact @Lex.TaxBases.nominal_gain_real_loss), (by unfold E07_15_c5; exact @Lex.TaxFinance.deferral_advantage), (by unfold E07_15_c6; exact @Lex.TaxFinance.deferral_advantage_strict), (by unfold E07_15_c7; exact @Lex.TaxFinance.timing_option), (by unfold E07_15_c8; exact @Lex.TaxFinance.realization_eq_mtm), (by unfold E07_15_c9; exact @Lex.TaxFinance.mtm_pv), (by unfold E07_15_c10; exact @Lex.Migrate.TaxFinanceW.no_costly_structuring_reach)⟩

def E07_16_c1 : Prop :=
  ∀ (r : ℝ), r ≠ 0 → ∀ (w A : ℝ), w * A = w / r * (r * A)

def E07_16_c2 : Prop :=
  ∀ (w r₁ r₂ : ℝ), 0 ≤ w → 0 < r₁ → r₁ ≤ r₂ → w / r₂ ≤ w / r₁

def E07_16_c3 : Prop :=
  ∀ (τ : ℝ), 0 ≤ τ → τ < 1 → ∀ (G : ℕ), 0 < G → ∀ (r : ℝ), ((1 + r) * (1 - Lex.Lineages.annualRate τ G)) ^ G = (1 + r) ^ G * (1 - τ)

def E07_16_c4 : Prop :=
  ∀ (τ : ℝ), 0 ≤ τ → τ < 1 → ∀ (G : ℕ), 0 < G → (1 - Lex.Lineages.annualRate τ G) ^ G = 1 - τ ∧ 0 ≤ Lex.Lineages.annualRate τ G ∧ Lex.Lineages.annualRate τ G < 1

def E07_16 : Prop :=
  E07_16_c1 ∧ E07_16_c2 ∧ E07_16_c3 ∧ E07_16_c4

theorem E07_16_holds : E07_16 := by
  unfold E07_16
  exact ⟨(by unfold E07_16_c1; exact @Lex.TaxBases.wealth_as_return_tax), (by unfold E07_16_c2; exact @Lex.TaxBases.wealth_tax_heavier_on_low_return), (by unfold E07_16_c3; exact @Lex.TaxBases.immortal_equiv), (by unfold E07_16_c4; exact @Lex.Lineages.annualRate_equiv)⟩

def E07_17_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (inh : ℝ → C.Law) (e : ℝ) (A : W.Being → ℝ) (τ : ℝ), (∀ (τ : ℝ) (s : C.State), ∀ b ∈ G, C.welfare (inh τ) s b = e + (1 - τ) * A b + τ * HDiv.hDiv (α := ℝ) (∑ c ∈ G, C.chance c * A c) (∑ c ∈ G, C.chance c)) → (∀ (τ τ' : ℝ) (s : C.State), ∀ b ∉ G, C.welfare (inh τ) s b = C.welfare (inh τ') s b) → τ ≠ 1 → (∃ b ∈ G, A b ≠ HDiv.hDiv (α := ℝ) (∑ c ∈ G, C.chance c * A c) (∑ c ∈ G, C.chance c)) → C.Superior (inh 1) (inh τ)

def E07_17_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (inh : ℝ → C.Law) (e : ℝ)
    (A : W.Being → ℝ) (τ : ℝ),
    (∀ (τ : ℝ) (s : C.State),
        ∀ b ∈ G,
          C.welfare (inh τ) s b = e + (1 - τ) * A b + τ * ((∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c)) →
      (∀ (τ τ' : ℝ) (s : C.State), ∀ b ∉ G, C.welfare (inh τ) s b = C.welfare (inh τ') s b) →
        (∃ b ∈ G, A b ≠ (∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c) →
          inh 1 ∈ C.feasible → C.Justified (inh τ) → τ = 1

def E07_17_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lu le : C.Law), (∀ (s : C.State), ∀ b ∈ G, C.welfare le s b = Lex.MarketFailures.mean C G lu s) → (∀ (s : C.State), ∀ b ∉ G, C.welfare le s b = C.welfare lu s b) → (∃ s, ∃ b ∈ G, C.welfare lu s b ≠ Lex.MarketFailures.mean C G lu s) → C.Superior le lu

def E07_17_c4 : Prop :=
  ∀ (A k Ab kb τ : ℝ), 0 < kb → 0 ≤ A → 0 ≤ k → Lex.Tax.tauMax Ab kb < τ → τ ≤ 1 → Lex.Tax.heirE A k Ab kb τ < Lex.Tax.heirE A k Ab kb (Lex.Tax.tauMax Ab kb) ∧ Lex.Tax.giverW k τ ≤ Lex.Tax.giverW k (Lex.Tax.tauMax Ab kb)

def E07_17_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (ι : Type) (inst : Fintype ι) (_inst : Nonempty C.State) (G : Finset W.Being) (inhL : ℝ → C.Law) (pos : W.Being → Bool × ι) (base : W.Being → ℝ) (A k : ι → ℝ), (∀ (τ : ℝ) (s : C.State), ∀ b ∈ G, C.welfare (inhL τ) s b = base b + if (pos b).1 = Bool.true then Lex.Tax.heirE (A (pos b).2) (k (pos b).2) (Lex.MarketFailures.avg A) (Lex.MarketFailures.avg k) τ else Lex.Tax.giverW (k (pos b).2) τ) → (∀ (τ τ' : ℝ) (s : C.State), ∀ b ∉ G, C.welfare (inhL τ) s b = C.welfare (inhL τ') s b) → (∀ (i : ι), 0 ≤ A i) → (∀ (i : ι), 0 ≤ k i) → 0 < Lex.MarketFailures.avg k → (∃ b ∈ G, (pos b).1 = Bool.true) → inhL (Lex.Tax.tauMax (Lex.MarketFailures.avg A) (Lex.MarketFailures.avg k)) ∈ C.feasible → ∀ (τ : ℝ), Lex.Tax.tauMax (Lex.MarketFailures.avg A) (Lex.MarketFailures.avg k) < τ → τ ≤ 1 → ¬C.Justified (inhL τ)

def E07_17_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (ι : Type) (inst : Fintype ι) (_inst : Nonempty C.State) (G : Finset W.Being) (inhL : ℝ → C.Law) (pos : W.Being → Bool × ι) (base : W.Being → ℝ) (k : ι → ℝ), (∀ (τ : ℝ) (s : C.State), ∀ b ∈ G, C.welfare (inhL τ) s b = base b + if (pos b).1 = Bool.true then Lex.Tax.heirE 0 (k (pos b).2) 0 (Lex.MarketFailures.avg k) τ else Lex.Tax.giverW (k (pos b).2) τ) → (∀ (τ τ' : ℝ) (s : C.State), ∀ b ∉ G, C.welfare (inhL τ) s b = C.welfare (inhL τ') s b) → (∀ (i : ι), 0 ≤ k i) → 0 < Lex.MarketFailures.avg k → (∃ b ∈ G, (pos b).1 = Bool.true) → inhL (1 / 2) ∈ C.feasible → ∀ (τ : ℝ), τ ≤ 1 → C.Justified (inhL τ) → τ ≤ 1 / 2

def E07_17_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (ty : W.Being → Bool) (xL xH AL AH : ℝ) (law : ℝ → ℝ → C.Law), Lex.Tax.Heirs C G ty xL xH AL AH law → AL < AH → 0 < Lex.Tax.wmean (C.wt G ty Bool.false) (C.wt G ty Bool.true) xL xH → ∀ (t τ : ℝ), 0 ≤ t → t ≤ 1 → 0 ≤ τ → τ ≤ 1 → C.Justified (law t τ) → τ = 1 ∧ t ≤ 1 / 2

def E07_17_c8 : Prop :=
  ∀ (A k Ab kb β σ τ : ℝ), 0 < k → ∀ (b : ℝ), β * ((1 - σ) * A + (1 - τ) * b + Lex.BequestJoint.grant Ab kb β σ τ) - b ^ 2 / (2 * k) ≤ Lex.BequestJoint.giverW A k Ab kb β σ τ

def E07_17_c9 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (ι : Type) (inst : Fintype ι) (lam : ℝ) (_inst : Nonempty C.State) (A k : ι → ℝ) (β : ℝ) (σ : ℝ → ℝ) (G : Finset W.Being) (inhL : ℝ → C.Law) (κ : C.State → ℝ) (M : ℝ), C.CostlyTransfers G lam → 1 ≤ lam → inhL (-1 / β) ∈ C.feasible → (∀ (τ τ' : ℝ) (s : C.State), ∀ b ∉ G, C.welfare (inhL τ) s b = C.welfare (inhL τ') s b) → (∀ (τ : ℝ) (s : C.State), C.total G (inhL τ) s = κ s + ∑ i : ι, (Lex.BequestJoint.heirW (A i) (k i) (Lex.MarketFailures.avg A) (Lex.MarketFailures.avg k) β (σ τ) τ + Lex.BequestJoint.giverW (A i) (k i) (Lex.MarketFailures.avg A) (Lex.MarketFailures.avg k) β (σ τ) τ)) → ∀ (τ : ℝ), (∀ (s : C.State), C.lossOf G (inhL τ) (inhL (-1 / β)) s ≤ M) → (lam - 1) * M < HSub.hSub (α := ℝ) (∑ i : ι, (Lex.BequestJoint.heirW (A i) (k i) (Lex.MarketFailures.avg A) (Lex.MarketFailures.avg k) β (σ (-1 / β)) (-1 / β) + Lex.BequestJoint.giverW (A i) (k i) (Lex.MarketFailures.avg A) (Lex.MarketFailures.avg k) β (σ (-1 / β)) (-1 / β))) (∑ i : ι, (Lex.BequestJoint.heirW (A i) (k i) (Lex.MarketFailures.avg A) (Lex.MarketFailures.avg k) β (σ τ) τ + Lex.BequestJoint.giverW (A i) (k i) (Lex.MarketFailures.avg A) (Lex.MarketFailures.avg k) β (σ τ) τ)) → ¬C.Justified (inhL τ)

def E07_17_c10 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (ι : Type) (_inst : Nonempty C.State) (G : Finset W.Being) (inhL : ℝ → C.Law) (pos : W.Being → Bool × ι) (base : W.Being → ℝ) (A k : ι → ℝ) (Ab kb β σ kmin : ℝ), (∀ (τ : ℝ) (s : C.State), ∀ b ∈ G, C.welfare (inhL τ) s b = base b + if (pos b).1 = Bool.true then Lex.BequestJoint.heirW (A (pos b).2) (k (pos b).2) Ab kb β σ τ else Lex.BequestJoint.giverW (A (pos b).2) (k (pos b).2) Ab kb β σ τ) → (∀ (τ τ' : ℝ) (s : C.State), ∀ b ∉ G, C.welfare (inhL τ) s b = C.welfare (inhL τ') s b) → 0 < β → 0 ≤ kmin → (∀ (i : ι), kmin ≤ k i) → 0 < 2 * kb - kmin → G.Nonempty → inhL (Lex.BequestJoint.tauU kmin kb) ∈ C.feasible → ∀ (τ : ℝ), Lex.BequestJoint.tauU kmin kb < τ → τ ≤ 1 → ¬C.Justified (inhL τ)

def E07_17_c11 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (ι : Type) (_inst : Nonempty C.State) (G : Finset W.Being) (inhL : ℝ → C.Law) (pos : W.Being → Bool × ι) (base : W.Being → ℝ) (A k : ι → ℝ) (Ab kb β : ℝ), (∀ (τ : ℝ) (s : C.State), ∀ b ∈ G, C.welfare (inhL τ) s b = base b + if (pos b).1 = Bool.true then Lex.BequestJoint.heirW (A (pos b).2) (k (pos b).2) Ab kb β τ τ else Lex.BequestJoint.giverW (A (pos b).2) (k (pos b).2) Ab kb β τ τ) → (∀ (τ τ' : ℝ) (s : C.State), ∀ b ∉ G, C.welfare (inhL τ) s b = C.welfare (inhL τ') s b) → 0 < β → (∀ (i : ι), 0 ≤ A i) → (∀ (i : ι), 0 ≤ k i) → 0 < kb → G.Nonempty → inhL (Lex.Tax.tauMax Ab (β * kb)) ∈ C.feasible → ∀ (τ : ℝ), Lex.Tax.tauMax Ab (β * kb) < τ → τ ≤ 1 → ¬C.Justified (inhL τ)

def E07_17_c12 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (A k β σ σ' cg ch τ : ℝ), 0 < β → 0 < k → τ < -1 / β → cg + Lex.BequestJoint.giverW A k A k β σ' (-1 / β) ≤ ch + Lex.BequestJoint.heirW A k A k β σ' (-1 / β) → φ (cg + Lex.BequestJoint.giverW A k A k β σ τ) + φ (ch + Lex.BequestJoint.heirW A k A k β σ τ) ≤ φ (cg + Lex.BequestJoint.giverW A k A k β σ' (-1 / β)) + φ (ch + Lex.BequestJoint.heirW A k A k β σ' (-1 / β)) ∧ cg + Lex.BequestJoint.giverW A k A k β σ τ + (ch + Lex.BequestJoint.heirW A k A k β σ τ) < cg + Lex.BequestJoint.giverW A k A k β σ' (-1 / β) + (ch + Lex.BequestJoint.heirW A k A k β σ' (-1 / β))

def E07_17_c13 : Prop :=
  (Lex.Worlds.Tab3.mk3 Bool Lex.BequestJoint.SplitModel.wS Lex.BequestJoint.SplitModel.wS_nonpos).Justified
      Bool.false ∧
    (Lex.Worlds.Tab3.mk3 Bool Lex.BequestJoint.SplitModel.wS Lex.BequestJoint.SplitModel.wS_nonpos).Justified
        Bool.true ∧
      Lex.BadMinority
        (Lex.Worlds.Tab3.mk3 Bool Lex.BequestJoint.SplitModel.wS Lex.BequestJoint.SplitModel.wS_nonpos)

def E07_17_c14 : Prop :=
  ∀ (ι : Type) [inst : Fintype ι] [Nonempty ι] (A k : ι → ℝ),
    (∀ (i : ι), (0 : ℝ) ≤ k i) →
      (∃ (i : ι), (0 : ℝ) < k i) →
        ∀ (β : ℝ),
          (0 : ℝ) < β →
            (1 : ℝ) < (↑(Fintype.card ι) : ℝ) →
              ∀ (σ σ' τ : ℝ),
                τ ≠ Lex.BequestFinite.tauN β (↑(Fintype.card ι) : ℝ) →
                  ∑ i : ι,
                      (Lex.BequestFinite.heirS A (Lex.BequestFinite.eqGift k β τ) σ τ i +
                        Lex.BequestFinite.giverS A k (Lex.BequestFinite.eqGift k β τ) β σ τ i) <
                    ∑ i : ι,
                      (Lex.BequestFinite.heirS A
                          (Lex.BequestFinite.eqGift k β (Lex.BequestFinite.tauN β (↑(Fintype.card ι) : ℝ))) σ'
                          (Lex.BequestFinite.tauN β (↑(Fintype.card ι) : ℝ)) i +
                        Lex.BequestFinite.giverS A k
                          (Lex.BequestFinite.eqGift k β (Lex.BequestFinite.tauN β (↑(Fintype.card ι) : ℝ))) β σ'
                          (Lex.BequestFinite.tauN β (↑(Fintype.card ι) : ℝ)) i)

def E07_17_c15 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (ι : Type) (inst : Fintype ι) (_inst : Nonempty C.State) (A k : ι → ℝ) (β : ℝ) (σ : ℝ → ℝ) (G : Finset W.Being) (inhL : ℝ → C.Law) (κ : C.State → ℝ) (lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → inhL (Lex.BequestFinite.tauN β ↑(Fintype.card ι)) ∈ C.feasible → (∀ (τ τ' : ℝ) (s : C.State), ∀ b ∉ G, C.welfare (inhL τ) s b = C.welfare (inhL τ') s b) → (∀ (τ : ℝ) (s : C.State), C.total G (inhL τ) s = κ s + ∑ i : ι, (Lex.BequestFinite.heirS A (Lex.BequestFinite.eqGift k β τ) (σ τ) τ i + Lex.BequestFinite.giverS A k (Lex.BequestFinite.eqGift k β τ) β (σ τ) τ i)) → ∀ (τ : ℝ), (∀ (s : C.State), C.lossOf G (inhL τ) (inhL (Lex.BequestFinite.tauN β ↑(Fintype.card ι))) s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (HSub.hSub (α := ℝ) (∑ i : ι, (Lex.BequestFinite.heirS A (Lex.BequestFinite.eqGift k β (Lex.BequestFinite.tauN β ↑(Fintype.card ι))) (σ (Lex.BequestFinite.tauN β ↑(Fintype.card ι))) (Lex.BequestFinite.tauN β ↑(Fintype.card ι)) i + Lex.BequestFinite.giverS A k (Lex.BequestFinite.eqGift k β (Lex.BequestFinite.tauN β ↑(Fintype.card ι))) β (σ (Lex.BequestFinite.tauN β ↑(Fintype.card ι))) (Lex.BequestFinite.tauN β ↑(Fintype.card ι)) i)) (∑ i : ι, (Lex.BequestFinite.heirS A (Lex.BequestFinite.eqGift k β τ) (σ τ) τ i + Lex.BequestFinite.giverS A k (Lex.BequestFinite.eqGift k β τ) β (σ τ) τ i))) → ¬C.Justified (inhL τ)

def E07_17_c16 : Prop :=
  ∀ (θ A k Ab kb β σ kmin τ : ℝ), 0 < θ → θ ≤ 1 → 0 < β → 0 ≤ kmin → kmin ≤ k → 0 < 2 * kb - (2 - θ) * kmin → Lex.BequestFinite.tauUS θ kmin kb < τ → τ ≤ 1 → Lex.BequestFinite.heirE θ A k Ab kb β σ τ < Lex.BequestFinite.heirE θ A k Ab kb β σ (Lex.BequestFinite.tauUS θ kmin kb) ∧ Lex.BequestFinite.giverE θ A k Ab kb β σ τ < Lex.BequestFinite.giverE θ A k Ab kb β σ (Lex.BequestFinite.tauUS θ kmin kb)

def E07_17_c17 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (ι : Type) (_inst : Nonempty C.State) (G : Finset W.Being) (inhL : ℝ → C.Law) (pos : W.Being → Bool × ι) (base : W.Being → ℝ) (A k : ι → ℝ) (θ Ab kb β σ kmin : ℝ), (∀ (τ : ℝ) (s : C.State), ∀ b ∈ G, C.welfare (inhL τ) s b = base b + if (pos b).1 = Bool.true then Lex.BequestFinite.heirE θ (A (pos b).2) (k (pos b).2) Ab kb β σ τ else Lex.BequestFinite.giverE θ (A (pos b).2) (k (pos b).2) Ab kb β σ τ) → (∀ (τ τ' : ℝ) (s : C.State), ∀ b ∉ G, C.welfare (inhL τ) s b = C.welfare (inhL τ') s b) → 0 < θ → θ ≤ 1 → 0 < β → 0 ≤ kmin → (∀ (i : ι), kmin ≤ k i) → 0 < 2 * kb - (2 - θ) * kmin → G.Nonempty → inhL (Lex.BequestFinite.tauUS θ kmin kb) ∈ C.feasible → ∀ (τ : ℝ), Lex.BequestFinite.tauUS θ kmin kb < τ → τ ≤ 1 → ¬C.Justified (inhL τ)

def E07_17_c18 : Prop :=
  ∀ (φ : ℝ → ℝ),
    Lex.Chooser φ →
      ∀ (N A k β σ σ' cg ch τ : ℝ),
        0 < β →
          0 < k →
            1 < N →
              τ < Lex.BequestFinite.tauN β N →
                cg + Lex.BequestFinite.giverE (1 - 1 / N) A k A k β σ' (Lex.BequestFinite.tauN β N) ≤
                    ch + Lex.BequestFinite.heirE (1 - 1 / N) A k A k β σ' (Lex.BequestFinite.tauN β N) →
                  φ (cg + Lex.BequestFinite.giverE (1 - 1 / N) A k A k β σ τ) +
                        φ (ch + Lex.BequestFinite.heirE (1 - 1 / N) A k A k β σ τ) ≤
                      φ (cg + Lex.BequestFinite.giverE (1 - 1 / N) A k A k β σ' (Lex.BequestFinite.tauN β N)) +
                        φ (ch + Lex.BequestFinite.heirE (1 - 1 / N) A k A k β σ' (Lex.BequestFinite.tauN β N)) ∧
                    cg + Lex.BequestFinite.giverE (1 - 1 / N) A k A k β σ τ +
                        (ch + Lex.BequestFinite.heirE (1 - 1 / N) A k A k β σ τ) <
                      cg + Lex.BequestFinite.giverE (1 - 1 / N) A k A k β σ' (Lex.BequestFinite.tauN β N) +
                        (ch + Lex.BequestFinite.heirE (1 - 1 / N) A k A k β σ' (Lex.BequestFinite.tauN β N))

def E07_17 : Prop :=
  E07_17_c1 ∧ E07_17_c2 ∧ E07_17_c3 ∧ E07_17_c4 ∧ E07_17_c5 ∧ E07_17_c6 ∧ E07_17_c7 ∧ E07_17_c8 ∧ E07_17_c9 ∧ E07_17_c10 ∧ E07_17_c11 ∧ E07_17_c12 ∧ E07_17_c13 ∧ E07_17_c14 ∧ E07_17_c15 ∧ E07_17_c16 ∧ E07_17_c17 ∧ E07_17_c18

theorem E07_17_holds : E07_17 := by
  unfold E07_17
  exact ⟨(by unfold E07_17_c1; exact @Lex.Tax.inheritance_equalize_superior), (by unfold E07_17_c2; exact @Lex.Tax.Justified.inheritance_full), (by unfold E07_17_c3; exact @Lex.MarketFailures.equalize_superior), (by unfold E07_17_c4; exact @Lex.Tax.inheritance_laffer), (by unfold E07_17_c5; exact @Lex.Tax.inheritance_above_bound_not_justified), (by unfold E07_17_c6; exact @Lex.Tax.responsive_rate_le_half), (by unfold E07_17_c7; exact @Lex.Tax.Justified.inheritance_over_income), (by unfold E07_17_c8; exact @Lex.BequestJoint.giver_choice), (by unfold E07_17_c9; exact @Lex.Migrate.BequestJointW.rate_not_justified_reach), (by unfold E07_17_c10; exact @Lex.BequestJoint.above_tauU_not_justified), (by unfold E07_17_c11; exact @Lex.BequestJoint.single_above_tauMax_not_justified), (by unfold E07_17_c12; exact @Lex.BequestJoint.poorer_givers), (by unfold E07_17_c13; exact @Lex.BequestJoint.SplitModel.split), (by unfold E07_17_c14; exact @Lex.BequestFinite.total_lt_strat), (by unfold E07_17_c15; exact @Lex.Migrate.BequestFiniteW.rate_not_justified_strat_W), (by unfold E07_17_c16; exact @Lex.BequestFinite.above_tauUS), (by unfold E07_17_c17; exact @Lex.BequestFinite.above_tauUS_not_justified), (by unfold E07_17_c18; exact @Lex.BequestFinite.poorer_givers_strat)⟩

def E07_18_c1 : Prop :=
  ∀ (G τ r : ℝ), 0 < G → 0 < τ → 0 < 1 + r → (1 - τ) * G * (1 + r) < G * (1 + r) ∧ (1 - τ) * G * (1 + r) = (1 - τ) * (G * (1 + r))

def E07_18_c2 : Prop :=
  ∀ (T : ℝ → ℝ), ConvexOn ℝ (Set.Ici 0) T → T 0 = 0 → ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → T a + T b ≤ T (a + b)

def E07_18_c3 : Prop :=
  ∀ (ι : Type) (T : ℝ → ℝ), ConvexOn ℝ (Set.Ici 0) T → T 0 = 0 → ∀ (s : Finset ι) (g : ι → ℝ), (∀ i ∈ s, 0 ≤ g i) → ∑ i ∈ s, T (g i) ≤ T (∑ i ∈ s, g i)

def E07_18_c4 : Prop :=
  ∀ (T : ℝ → ℝ) (Gc : ℕ → ℝ) (n : ℕ), ∑ k ∈ Finset.range n, (T (Gc (k + 1)) - T (Gc k)) = T (Gc n) - T (Gc 0)

def E07_18_c5 : Prop :=
  ∀ (τ τg : ℝ), τ ≠ 1 → ((1 - τ) * (1 - τg) = (1 - τ) * (1 - τ) ↔ τg = τ)

def E07_18_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (inh : ℝ → C.Law) (e : ℝ)
    (A : W.Being → ℝ) (τ : ℝ),
    (∀ (τ : ℝ) (s : C.State),
        ∀ b ∈ G,
          C.welfare (inh τ) s b = e + (1 - τ) * A b + τ * ((∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c)) →
      (∀ (τ τ' : ℝ) (s : C.State), ∀ b ∉ G, C.welfare (inh τ) s b = C.welfare (inh τ') s b) →
        (∃ b ∈ G, A b ≠ (∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c) →
          inh 1 ∈ C.feasible → C.Justified (inh τ) → τ = 1

def E07_18 : Prop :=
  E07_18_c1 ∧ E07_18_c2 ∧ E07_18_c3 ∧ E07_18_c4 ∧ E07_18_c5 ∧ E07_18_c6

theorem E07_18_holds : E07_18 := by
  unfold E07_18
  exact ⟨(by unfold E07_18_c1; exact @Lex.TaxBases.gift_loophole), (by unfold E07_18_c2; exact @Lex.TaxBases.superadd_of_convex), (by unfold E07_18_c3; exact @Lex.TaxBases.split_gifts_le), (by unfold E07_18_c4; exact @Lex.TaxBases.cumulation), (by unfold E07_18_c5; exact @Lex.TaxBases.gst_equal), (by unfold E07_18_c6; exact @Lex.Tax.Justified.inheritance_full)⟩

def E07_19_c1 : Prop :=
  ∀ (a b R : ℝ), 0 < a → 0 < b → b * R / (a + b) + a * R / (a + b) = R ∧ a * (b * R / (a + b)) ^ 2 + b * (a * R / (a + b)) ^ 2 + (a - b) ^ 2 * R ^ 2 / (4 * (a + b)) = (a + b) * (R / 2) ^ 2

def E07_19_c2 : Prop :=
  ∀ (a b R : ℝ), 0 < a → 0 < b → a ≠ b → R ≠ 0 → a * (b * R / (a + b)) ^ 2 + b * (a * R / (a + b)) ^ 2 < (a + b) * (R / 2) ^ 2

def E07_19_c3 : Prop :=
  ∀ (T J : ℝ → ℝ), StrictConvexOn ℝ (Set.Ici 0) T → ∀ (y : ℝ), 0 < y → (∀ (y₁ y₂ : ℝ), 0 ≤ y₁ → 0 ≤ y₂ → J (y₁ + y₂) = T y₁ + T y₂) → False

def E07_19 : Prop :=
  E07_19_c1 ∧ E07_19_c2 ∧ E07_19_c3

theorem E07_19_holds : E07_19 := by
  unfold E07_19
  exact ⟨(by unfold E07_19_c1; exact @Lex.Family.boskin_sheshinski), (by unfold E07_19_c2; exact @Lex.Family.boskin_sheshinski_lt), (by unfold E07_19_c3; exact @Lex.Family.splitting_trilemma)⟩

def E07_20_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lD lT : C.Law) (r q : W.Being) (t : C.State → ℝ), r ≠ q → C.chance r = C.chance q → (∀ (s : C.State), C.welfare lT s r = C.welfare lD s r - t s) → (∀ (s : C.State), C.welfare lT s q = C.welfare lD s q + t s) → (∀ (s : C.State), 0 ≤ t s) → (∀ (s : C.State), C.welfare lD s q ≤ C.welfare lD s r - t s) → (∀ (s : C.State) (b : W.Being), b ≠ r → b ≠ q → C.welfare lD s b ≤ C.welfare lT s b) → (∃ s, 0 < t s ∧ C.welfare lD s q + t s ≤ C.welfare lD s r - t s) → C.Superior lT lD

def E07_20 : Prop :=
  E07_20_c1

theorem E07_20_holds : E07_20 := by
  unfold E07_20
  exact (by unfold E07_20_c1; exact @Lex.Family.per_child_transfer)

def E07_21_c1 : Prop :=
  ∀ (J : Type) (inst : Fintype J) (inst_1 : DecidableEq J) (a κ β ν : ℝ), 0 < β → ∀ (c d : ℝ) (i j : J), j ≠ i → Lex.Tax.Wj a κ β ν (Function.update (β := fun a => ℝ) (fun x => c) i (c + d)) j - Lex.Tax.Wj a κ β ν (fun x => c) j = ν * β * c * d / ↑(Fintype.card J) + β * d ^ 2 / (2 * HPow.hPow (α := ℝ) (↑(Fintype.card J)) 2)

def E07_21_c2 : Prop :=
  ∀ (J : Type) (inst : Fintype J) (inst_1 : DecidableEq J) (a κ β ν : ℝ), 0 < β → 1 < ν → 2 ≤ Fintype.card J → (∀ (i : J) (x : ℝ), Lex.Tax.Wj a κ β ν (Function.update (β := fun a => ℝ) (fun x => Lex.Tax.tNash J κ β ν) i x) i ≤ Lex.Tax.Wj a κ β ν (fun x => Lex.Tax.tNash J κ β ν) i) ∧ ∀ (c : ℝ), (∀ (i : J) (x : ℝ), Lex.Tax.Wj a κ β ν (Function.update (β := fun a => ℝ) (fun x => c) i x) i ≤ Lex.Tax.Wj a κ β ν (fun x => c) i) → c = Lex.Tax.tNash J κ β ν

def E07_21_c3 : Prop :=
  ∀ (J : Type) (inst : Fintype J) (κ β ν ε : ℝ), 0 ≤ κ → 1 < ν → 2 ≤ Fintype.card J → 0 < ε → κ * (ν - 1) / (ν * Lex.Tax.mfrac J * ε) < β → Lex.Tax.tNash J κ β ν < ε

def E07_21_c4 : Prop :=
  ∀ (J : Type) [inst : Fintype J] [Nonempty J] (κ β c : ℝ) (i : J), Lex.Tax.kcap κ β (fun x => c) i = κ

def E07_21_c5 : Prop :=
  ∀ (J : Type) [inst : Fintype J] [Nonempty J] (a κ β ν tC : ℝ),
    0 < κ →
      1 < ν →
        Lex.Tax.tNash J κ β ν < tC →
          ∀ (i : J), Lex.Tax.Wj a κ β ν (fun x => Lex.Tax.tNash J κ β ν) i < Lex.Tax.Wj a κ β ν (fun x => tC) i

def E07_21_c6 : Prop :=
  ∀ (J : Type) [inst : Fintype J] (W : Lex.World) (C : Lex.Contract W) [Nonempty J] (home : W.Being → J)
    (a κ β ν tC : ℝ) (lrace lco : C.Law),
    (∀ (s : C.State) (b : W.Being),
        C.welfare lrace s b = Lex.Tax.Wj a κ β ν (fun x => Lex.Tax.tNash J κ β ν) (home b)) →
      (∀ (s : C.State) (b : W.Being), C.welfare lco s b = Lex.Tax.Wj a κ β ν (fun x => tC) (home b)) →
        lco ∈ C.feasible →
          0 < κ → 1 < ν → Lex.Tax.tNash J κ β ν < tC → ∀ (s₀ : C.State) (b₀ : W.Being), ¬C.Justified lrace

def E07_21_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (ι : Type) (inst : Fintype ι) (_inst : Nonempty ι) (E : Lex.International.Economy ι) (pol : W.Being → Option ι) (lN lT lU : C.Law) (a : ι → ℝ), Lex.International.Unenforced C E pol lN lU a → Lex.International.ClimateLaws C E pol lN lT → (∃ i, E.n i * E.β i < E.B) → (∃ b i, pol b = Option.some i) → Nonempty C.State → lT ∈ C.feasible → ¬C.Justified lU

def E07_21_c8 : Prop :=
  ∀ (J : Type) [inst : Fintype J] [inst_1 : DecidableEq J] (a κ β ν m : ℝ),
    0 < β →
      1 < ν →
        2 ≤ Fintype.card J →
          Lex.Tax.tNash J κ β ν ≤ m →
            ∀ (i : J) (x : ℝ),
              m ≤ x →
                Lex.Tax.Wj a κ β ν (Function.update (fun x => m) i x) i ≤ Lex.Tax.Wj a κ β ν (fun x => m) i ∧
                  (m < x →
                    Lex.Tax.Wj a κ β ν (Function.update (fun x => m) i x) i < Lex.Tax.Wj a κ β ν (fun x => m) i)

def E07_21_c9 : Prop :=
  ∀ (J : Type) [inst : Fintype J] [inst_1 : DecidableEq J] (a κ β ν m : ℝ),
    0 < β →
      1 < ν →
        2 ≤ Fintype.card J →
          m ≠ Lex.Tax.tNash J κ β ν →
            ∃ (i : J) (x : ℝ),
              Lex.Tax.Wj a κ β ν (fun (x : J) => m) i <
                Lex.Tax.Wj a κ β ν (Function.update (fun (x : J) => m) i x) i

def E07_21_c10 : Prop :=
  ∀ (J : Type) (inst : Fintype J) (β : J → ℝ), 0 < ∑ i : J, β i → ∀ (κ : J → ℝ) (a : ℝ) (t : J → ℝ), Eq (α := ℝ) (∑ i : J, Lex.StatusLifts.kH β κ a t i) (∑ i : J, κ i)

def E07_21_c11 : Prop :=
  ∀ (J : Type) (inst : Fintype J) (β : J → ℝ), 0 < ∑ i : J, β i → ∀ (κ : J → ℝ) (a d : ℝ) (t : J → ℝ) (i : J), Lex.StatusLifts.kH β κ a (fun j => t j + d) i = Lex.StatusLifts.kH β κ a t i

def E07_21_c12 : Prop :=
  ∀ (J : Type) (inst : Fintype J) (β : J → ℝ), 0 < ∑ i : J, β i → ∀ (κ ν : J → ℝ) (a d : ℝ) (t : J → ℝ) (i : J), Lex.StatusLifts.VH β κ ν a (fun j => t j + d) i - Lex.StatusLifts.VH β κ ν a t i = d * (ν i * Lex.StatusLifts.kH β κ a t i - κ i)

def E07_21_c13 : Prop :=
  ∀ (J : Type) (inst : Fintype J) (β : J → ℝ), 0 < ∑ i : J, β i → ∀ (κ ν : J → ℝ) (a d : ℝ) (t : J → ℝ), HSub.hSub (α := ℝ) (∑ i : J, Lex.StatusLifts.VH β κ ν a (fun j => t j + d) i) (∑ i : J, Lex.StatusLifts.VH β κ ν a t i) = d * ∑ i : J, (ν i - 1) * Lex.StatusLifts.kH β κ a t i

def E07_21_c14 : Prop :=
  ∀ (J : Type) (inst : Fintype J) (β : J → ℝ), 0 < ∑ i : J, β i → ∀ (κ ν : J → ℝ) (a : ℝ) (d : ℝ), 0 < d → ∀ (t : J → ℝ), (∀ (i : J), 1 < ν i) → (∀ (i : J), 0 ≤ Lex.StatusLifts.kH β κ a t i) → (∃ i, 0 < Lex.StatusLifts.kH β κ a t i) → LT.lt (α := ℝ) (∑ i : J, Lex.StatusLifts.VH β κ ν a t i) (∑ i : J, Lex.StatusLifts.VH β κ ν a (fun j => t j + d) i)

def E07_21_c15 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (J : Type) (inst : Fintype J) (_inst : Nonempty C.State) (G : Finset W.Being), C.BoundedTransfers G → ∀ (β κ ν : J → ℝ), 0 < ∑ i : J, β i → ∀ (a d : ℝ), 0 < d → ∀ (t : J → ℝ) (κ₀ : C.State → ℝ) (lloc lco : C.Law), (∀ (s : C.State), C.total G lloc s = κ₀ s + ∑ i : J, Lex.StatusLifts.VH β κ ν a t i) → (∀ (s : C.State), C.total G lco s = κ₀ s + ∑ i : J, Lex.StatusLifts.VH β κ ν a (fun j => t j + d) i) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lloc s b ≤ C.welfare lco s b) → lco ∈ C.feasible → (∀ (i : J), 1 < ν i) → (∀ (i : J), 0 ≤ Lex.StatusLifts.kH β κ a t i) → (∃ i, 0 < Lex.StatusLifts.kH β κ a t i) → ¬C.Justified lloc

def E07_21_c16 : Prop :=
  ∀ (a d : ℝ),
    0 < d →
      Lex.StatusLifts.VH (fun x => 1) ![2, 0] (fun x => 3 / 2) a (fun x => d) 0 <
        Lex.StatusLifts.VH (fun x => 1) ![2, 0] (fun x => 3 / 2) a (fun x => 0) 0

def E07_21 : Prop :=
  E07_21_c1 ∧ E07_21_c2 ∧ E07_21_c3 ∧ E07_21_c4 ∧ E07_21_c5 ∧ E07_21_c6 ∧ E07_21_c7 ∧ E07_21_c8 ∧ E07_21_c9 ∧ E07_21_c10 ∧ E07_21_c11 ∧ E07_21_c12 ∧ E07_21_c13 ∧ E07_21_c14 ∧ E07_21_c15 ∧ E07_21_c16

theorem E07_21_holds : E07_21 := by
  unfold E07_21
  exact ⟨(by unfold E07_21_c1; exact @Lex.Tax.fiscal_spillover), (by unfold E07_21_c2; exact @Lex.Tax.symmetric_nash), (by unfold E07_21_c3; exact @Lex.Tax.race_to_bottom), (by unfold E07_21_c4; exact @Lex.Tax.kcap_const), (by unfold E07_21_c5; exact @Lex.Tax.coordinated_beats_race), (by unfold E07_21_c6; exact @Lex.Tax.race_not_justified), (by unfold E07_21_c7; exact @Lex.International.Unenforced.not_justified), (by unfold E07_21_c8; exact @Lex.TaxInternational.minimum_binds), (by unfold E07_21_c9; exact @Lex.TaxInternational.unenforced_minimum_unravels), (by unfold E07_21_c10; exact @Lex.StatusLifts.sum_kH), (by unfold E07_21_c11; exact @Lex.StatusLifts.kH_shift), (by unfold E07_21_c12; exact @Lex.StatusLifts.VH_shift), (by unfold E07_21_c13; exact @Lex.StatusLifts.total_shift_gain), (by unfold E07_21_c14; exact @Lex.StatusLifts.total_shift_pos), (by unfold E07_21_c15; exact @Lex.StatusLifts.race_not_justified_bt), (by unfold E07_21_c16; exact @Lex.StatusLifts.owner_polity_loses)⟩

def E07_22_c1 : Prop :=
  ∀ (w τe x : ℝ), (1 - τe) * w * x - x ^ 2 / 2 ≤ (1 - τe) * w * ((1 - τe) * w) - ((1 - τe) * w) ^ 2 / 2

def E07_22_c2 : Prop :=
  ∀ (w τe : ℝ), Lex.SocialInsurance.laborSurplus w w - Lex.SocialInsurance.laborSurplus w ((1 - τe) * w) = (τe * w) ^ 2 / 2

def E07_22_c3 : Prop :=
  ∀ (w τ v : ℝ), 0 ≤ v → v ≤ 1 → Lex.SocialInsurance.laborSurplus w w - Lex.SocialInsurance.laborSurplus w ((1 - τ * (1 - v)) * w) ≤ Lex.SocialInsurance.laborSurplus w w - Lex.SocialInsurance.laborSurplus w ((1 - τ) * w)

def E07_22_c4 : Prop :=
  ∀ (w τ v : ℝ), 0 < v → v ≤ 1 → τ * w ≠ 0 → Lex.SocialInsurance.laborSurplus w w - Lex.SocialInsurance.laborSurplus w ((1 - τ * (1 - v)) * w) < Lex.SocialInsurance.laborSurplus w w - Lex.SocialInsurance.laborSurplus w ((1 - τ) * w)

def E07_22_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (k0 : C.State → ℝ) (lX lC : C.Law)
    (x0 w τ v lam M : ℝ),
    C.CostlyTransfers G lam →
      0 ≤ lam →
        lC ∈ C.feasible →
          C.Surplus G k0 lX (x0 + Lex.SocialInsurance.laborSurplus w ((1 - τ) * w)) →
            C.Surplus G k0 lC (x0 + Lex.SocialInsurance.laborSurplus w ((1 - τ * (1 - v)) * w)) →
              (∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lC s b) →
                (∀ (s : C.State), C.lossOf G lX lC s ≤ M) →
                  Max.max (lam - 1) 0 * M <
                      Lex.SocialInsurance.laborSurplus w ((1 - τ * (1 - v)) * w) -
                        Lex.SocialInsurance.laborSurplus w ((1 - τ) * w) →
                    ¬C.Justified lX

def E07_22_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Θ : Type) [inst : Fintype Θ] (G : Finset W.Being) (ty : W.Being → Θ)
    (v : Θ → ℝ → ℝ) (Y : Set ℝ) (w : Θ → ℝ) (E : ℝ) (Rules : Set (ℝ → ℝ)) [Nonempty C.State]
    (P : Lex.DoubleDistortion.TaxRule C G ty v Y w E Rules),
    G.Nonempty →
      ∀ (l : C.Law),
        C.Justified l →
          Lex.DoubleDistortion.SelfSelects v Y (P.regime l) →
            Lex.DoubleDistortion.Budget w E (P.regime l) →
              ∀ bₑ ∈ Rules,
                Lex.DoubleDistortion.burden w (P.regime l).b (P.regime l).y ≤
                  Lex.DoubleDistortion.burden w bₑ (P.regime l).y

def E07_22 : Prop :=
  E07_22_c1 ∧ E07_22_c2 ∧ E07_22_c3 ∧ E07_22_c4 ∧ E07_22_c5 ∧ E07_22_c6

theorem E07_22_holds : E07_22 := by
  unfold E07_22
  exact ⟨(by unfold E07_22_c1; exact @Lex.SocialInsurance.hours_best), (by unfold E07_22_c2; exact @Lex.SocialInsurance.excess_burden), (by unfold E07_22_c3; exact @Lex.SocialInsurance.summers), (by unfold E07_22_c4; exact @Lex.SocialInsurance.summers_strict), (by unfold E07_22_c5; exact @Lex.Migrate.SocialInsuranceW.unlinked_not_justified_W), (by unfold E07_22_c6; exact @Lex.DoubleDistortion.Justified.efficient_rule)⟩

def E07_23_c1 : Prop :=
  ∀ (ι : Type) (U : Finset ι) (v : ι → ℝ) (mc p : ℝ), Lex.PublicDebt.useSurplus U v mc p ≤ Lex.PublicDebt.useSurplus U v mc mc

def E07_23_c2 : Prop :=
  ∀ (ι : Type) (U : Finset ι) (v : ι → ℝ) (mc : ℝ), (∃ i ∈ U, 0 ≤ v i ∧ v i < mc) → Lex.PublicDebt.useSurplus U v mc 0 < Lex.PublicDebt.useSurplus U v mc mc

def E07_23_c3 : Prop :=
  (Lex.Insolvency.Models.mkT Lex.PublicDebt.Models.baseUC).Transfers Finset.univ ∧
    ¬(Lex.Insolvency.Models.mkT Lex.PublicDebt.Models.baseUC).Justified (Bool.false, 0) ∧
      Lex.BadMinority (Lex.Insolvency.Models.mkT Lex.PublicDebt.Models.baseUC)

def E07_23 : Prop :=
  E07_23_c1 ∧ E07_23_c2 ∧ E07_23_c3

theorem E07_23_holds : E07_23 := by
  unfold E07_23
  exact ⟨(by unfold E07_23_c1; exact @Lex.PublicDebt.charge_at_cost_best), (by unfold E07_23_c2; exact @Lex.PublicDebt.free_wastes), (by unfold E07_23_c3; exact @Lex.PublicDebt.Models.charge_model)⟩

def E07_24_c1 : Prop :=
  ∀ (β₁ β₂ G e : ℝ), Lex.PublicDebt.twoUses β₁ β₂ G ((β₁ - β₂ + G) / 2) - Lex.PublicDebt.twoUses β₁ β₂ G e = (e - (β₁ - β₂ + G) / 2) ^ 2

def E07_24_c2 : Prop :=
  ∀ (β V Ve : ℝ), (1 - β) * V < Ve ↔ V - Ve < β * V

def E07_24 : Prop :=
  E07_24_c1 ∧ E07_24_c2

theorem E07_24_holds : E07_24 := by
  unfold E07_24
  exact ⟨(by unfold E07_24_c1; exact @Lex.PublicDebt.earmark_loss), (by unfold E07_24_c2; exact @Lex.PublicDebt.buchanan_iff)⟩

def E07_25_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lD lR : C.Law) (k t : W.Being), Lex.TaxAdmin.Discretion C lD lR k t → C.Superior lR lD

def E07_25_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lD lR : C.Law) (k t : W.Being), Lex.TaxAdmin.Discretion C lD lR k t → lR ∈ C.feasible → ¬C.Justified lD

def E07_25_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (κ : Lex.Kind) (b : W.Being), W.actor b → ∃ s, W.kind b = κ ∧ ¬C.bad s b ∨ ¬W.kind b = κ ∧ C.bad s b

def E07_25_c4 : Prop :=
  ∀ (α mS mR : ℝ), α ≤ 1 → mR ≤ mS → α * mS + (1 - α) * mR ≤ mS

def E07_25_c5 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal),
    ∃ (C : Lex.Contract (Lex.Worlds.pers 3 kd hna)) (lD : C.Law) (lR : C.Law),
      Lex.BadMinority C ∧ C.Justified lD ∧ ∀ (T : ℕ), C.value T id lR < C.value T id lD

def E07_25 : Prop :=
  E07_25_c1 ∧ E07_25_c2 ∧ E07_25_c3 ∧ E07_25_c4 ∧ E07_25_c5

theorem E07_25_holds : E07_25 := by
  unfold E07_25
  exact ⟨(by unfold E07_25_c1; exact @Lex.TaxAdmin.Discretion.superior), (by unfold E07_25_c2; exact @Lex.TaxAdmin.discretion_not_justified), (by unfold E07_25_c3; exact @Lex.TaxAdmin.audit_by_kind_misjudges), (by unfold E07_25_c4; exact @Lex.TaxAdmin.risk_overstates), (by unfold E07_25_c5; exact @Lex.TaxAdmin.audit_cost_needed)⟩

def E07_26_c1 : Prop :=
  ∀ (p θ te : ℝ), 0 < te → (Lex.TaxAdmin.disclosure p θ te = te ↔ p * (1 + θ) = 1)

def E07_26_c2 : Prop :=
  ∀ (p θ te : ℝ), Lex.TaxAdmin.disclosure p θ te - te = (p * (1 + θ) - 1) * te

def E07_26_c3 : Prop :=
  ∀ (p σ θ te : ℝ), 0 ≤ σ → 1 ≤ p * (1 + θ) → 0 ≤ te → σ * te + (p - σ) * ((1 + θ) * te) ≤ σ * Lex.TaxAdmin.disclosure p θ te + (p - σ) * ((1 + θ) * te)

def E07_26_c4 : Prop :=
  ∀ (p θ te : ℝ), p < 1 → p * (1 + θ) = 1 → 0 < te → p * Lex.TaxAdmin.disclosure p θ te < te

def E07_26_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lN lV : C.Law) (o : W.Being), (∀ (s : C.State), C.welfare lV s o = (∑ s' ∈ C.states, C.prob s' * C.welfare lN s' o) / C.mass) → (∀ (s : C.State) (b : W.Being), b ≠ o → C.welfare lN s b ≤ C.welfare lV s b) → (∃ s b, b ≠ o ∧ C.welfare lN s b < C.welfare lV s b) → C.Superior lV lN

def E07_26_c6 : Prop :=
  ∀ (α p θ te : ℝ), Lex.TaxAdmin.amnestyCost α (p * (1 + θ)) p θ te = p * (1 + θ) * te

def E07_26 : Prop :=
  E07_26_c1 ∧ E07_26_c2 ∧ E07_26_c3 ∧ E07_26_c4 ∧ E07_26_c5 ∧ E07_26_c6

theorem E07_26_holds : E07_26 := by
  unfold E07_26
  exact ⟨(by unfold E07_26_c1; exact @Lex.TaxAdmin.disclosure_eq_tax_iff), (by unfold E07_26_c2; exact @Lex.TaxAdmin.surcharge_eq), (by unfold E07_26_c3; exact @Lex.TaxAdmin.exemption_deters_less), (by unfold E07_26_c4; exact @Lex.TaxAdmin.late_disclosure_pays), (by unfold E07_26_c5; exact @Lex.TaxAdmin.disclosure_superior), (by unfold E07_26_c6; exact @Lex.TaxAdmin.disclosure_not_amnesty)⟩

def E07_27_c1 : Prop :=
  ∀ (a p θ te α α' : ℝ), a < p * (1 + θ) → 0 ≤ te → α ≤ α' → Lex.TaxAdmin.amnestyCost α' a p θ te ≤ Lex.TaxAdmin.amnestyCost α a p θ te

def E07_27_c2 : Prop :=
  ∀ (a p θ te α : ℝ), p * (1 + θ) = 1 → a < 1 → 0 < α → 0 < te → Lex.TaxAdmin.amnestyCost α a p θ te < te

def E07_27_c3 : Prop :=
  ∀ (α p θ te : ℝ), Lex.TaxAdmin.amnestyCost α (p * (1 + θ)) p θ te = p * (1 + θ) * te

def E07_27_c4 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal),
    ∃ (C : Lex.Contract (Lex.Worlds.pers 3 kd hna)) (lB : C.Law) (lA : C.Law),
      Lex.BadMinority C ∧ C.Superior lB lA ∧ C.Justified lB ∧ ¬C.Justified lA

def E07_27_c5 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal),
    ∃ (C : Lex.Contract (Lex.Worlds.pers 3 kd hna)) (lB : C.Law) (lA : C.Law),
      Lex.BadMinority C ∧ C.Superior lA lB ∧ C.Justified lA ∧ ¬C.Justified lB

def E07_27 : Prop :=
  E07_27_c1 ∧ E07_27_c2 ∧ E07_27_c3 ∧ E07_27_c4 ∧ E07_27_c5

theorem E07_27_holds : E07_27 := by
  unfold E07_27
  exact ⟨(by unfold E07_27_c1; exact @Lex.TaxAdmin.amnesty_cost_anti), (by unfold E07_27_c2; exact @Lex.TaxAdmin.anticipated_amnesty_pays), (by unfold E07_27_c3; exact @Lex.TaxAdmin.disclosure_not_amnesty), (by unfold E07_27_c4; exact @Lex.TaxAdmin.amnesty_bar_model), (by unfold E07_27_c5; exact @Lex.TaxAdmin.oneoff_amnesty_model)⟩

def E07_28_c1 : Prop :=
  ∀ (p q : ℝ), 0 < p → q < 1 → p * q < p

def E07_28_c2 : Prop :=
  ∀ (c : ℕ → ℝ) (S : ℝ) (F : Finset ℕ) (n : ℕ), n ∉ F → c n < S → ∃ m ∉ F, c m < S

def E07_28_c3 : Prop :=
  ∀ (c : ℕ → ℝ) (S π : ℝ), (∀ (n : ℕ), ¬c n < (1 - π) * S) ↔ ∀ (n : ℕ), (1 - π) * S ≤ c n

def E07_28_c4 : Prop :=
  ∀ (θ g D : ℝ), Lex.Regulation.interimLoss θ g < D ↔ g - D < θ * g

def E07_28 : Prop :=
  E07_28_c1 ∧ E07_28_c2 ∧ E07_28_c3 ∧ E07_28_c4

theorem E07_28_holds : E07_28 := by
  unfold E07_28
  exact ⟨(by unfold E07_28_c1; exact @Lex.TaxAdmin.concurrence_cuts), (by unfold E07_28_c2; exact @Lex.TaxAdmin.specific_rules_leak), (by unfold E07_28_c3; exact @Lex.TaxAdmin.gaar_deters_iff), (by unfold E07_28_c4; exact @Lex.Regulation.interim_better_iff)⟩

def E07_29_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lE lS : C.Law) (a d : W.Being), lS ∈ C.feasible → Lex.Speech.Exposure C lE lS a d → Lex.Speech.DirectHarmOnly C lE lS d ∅ → ¬C.Justified lE

def E07_29_c2 : Prop :=
  ∀ (ι : Type) (R : Finset ι) (g x : ι → ℝ), (∀ r ∈ R, g r ≤ x r) → {r ∈ R | x r < g r} = ∅

def E07_29_c3 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal),
    ∃ (C : Lex.Contract (Lex.Worlds.pers 3 kd hna)) (lS : C.Law) (lP : C.Law),
      Lex.BadMinority C ∧ C.Superior lS lP ∧ C.Justified lS ∧ ¬C.Justified lP

def E07_29 : Prop :=
  E07_29_c1 ∧ E07_29_c2 ∧ E07_29_c3

theorem E07_29_holds : E07_29 := by
  unfold E07_29
  exact ⟨(by unfold E07_29_c1; exact @Lex.TaxAdmin.exposure_not_justified), (by unfold E07_29_c2; exact @Lex.TaxAdmin.case_by_case_uniform), (by unfold E07_29_c3; exact @Lex.TaxAdmin.secrecy_model)⟩

def E07_30_c1 : Prop :=
  ∀ (V K : ℕ → ℝ), Antitone V → Monotone K → ∀ (m n : ℕ), m ≤ n → K n ≤ V n → K m ≤ V m

def E07_30_c2 : Prop :=
  ∀ (Vev Verr K : ℕ → ℝ), (∀ (n : ℕ), Verr n ≤ Vev n) → ∀ (n : ℕ), K n ≤ Verr n → K n ≤ Vev n

def E07_30_c3 : Prop :=
  ∀ (L D S : ℝ), L < D → (if D ≤ L then S else 0) = 0

def E07_30_c4 : Prop :=
  ∀ (F : ℝ → ℝ), Monotone F → ∀ (L Λ S : ℝ), L ≤ Λ → 0 ≤ S → F L * S ≤ F Λ * S

def E07_30 : Prop :=
  E07_30_c1 ∧ E07_30_c2 ∧ E07_30_c3 ∧ E07_30_c4

theorem E07_30_holds : E07_30 := by
  unfold E07_30
  exact ⟨(by unfold E07_30_c1; exact @Lex.TaxAdmin.assessment_pays_earlier), (by unfold E07_30_c2; exact @Lex.TaxAdmin.period_mono), (by unfold E07_30_c3; exact @Lex.TaxAdmin.act_clock_concealment), (by unfold E07_30_c4; exact @Lex.TaxAdmin.discovery_clock_keeps)⟩

def E07_31_c1 : Prop :=
  ∀ (σ : Type) (inst : Fintype σ) (q : σ → ℝ) (R : ℝ), R ≠ 0 → ∑ s : σ, q s * R = 1 → ∀ (τ : ℝ) (X : σ → ℝ), (Lex.TaxFinance.valueOf q fun s => τ * (X s - Lex.TaxFinance.valueOf q X)) = τ * Lex.TaxFinance.valueOf q X * (R - 1) / R

def E07_31_c2 : Prop :=
  ∀ (σ : Type) (inst : Fintype σ) (q : σ → ℝ) (R : ℝ), ∑ s : σ, q s * R = 1 → ∀ (P : ℝ) (X : σ → ℝ), Lex.TaxFinance.valueOf q (Lex.TaxFinance.excess R P X) = Lex.TaxFinance.valueOf q X - P

def E07_31_c3 : Prop :=
  ∀ (σ : Type) (inst : Fintype σ) (q : σ → ℝ) (R : ℝ), ∑ s : σ, q s * R = 1 → ∀ (τ : ℝ) (X : σ → ℝ), (Lex.TaxFinance.valueOf q fun s => τ * Lex.TaxFinance.excess R (Lex.TaxFinance.valueOf q X) X s) = 0

def E07_31_c4 : Prop :=
  ∀ (vL vH h : ℝ → ℝ) (wL wH p E bs : ℝ),
    0 < wL →
      0 < wH →
        0 ≤ bs →
          (∀ (b : ℝ), b ≠ bs → h b - p * b < h bs - p * bs) →
            ∀ (A : Lex.Tax.SAlloc),
              Lex.Tax.SAdmissible vL vH h h wL wH p E A →
                A.bL ≠ bs ∨ A.bH ≠ bs →
                  ∃ A',
                    Lex.Tax.SAdmissible vL vH h h wL wH p E A' ∧
                      A'.bL = bs ∧
                        A'.bH = bs ∧
                          A'.yL = A.yL ∧
                            A'.yH = A.yH ∧
                              Lex.Tax.SUL vL h A < Lex.Tax.SUL vL h A' ∧ Lex.Tax.SUH vH h A < Lex.Tax.SUH vH h A'

def E07_31 : Prop :=
  E07_31_c1 ∧ E07_31_c2 ∧ E07_31_c3 ∧ E07_31_c4

theorem E07_31_holds : E07_31 := by
  unfold E07_31
  exact ⟨(by unfold E07_31_c1; exact @Lex.TaxFinance.incomeTax_value), (by unfold E07_31_c2; exact @Lex.TaxFinance.valueOf_excess), (by unfold E07_31_c3; exact @Lex.TaxFinance.risk_premium_untaxed), (by unfold E07_31_c4; exact @Lex.Tax.atkinson_stiglitz)⟩

def E07_32_c1 : Prop :=
  ∀ (σ : Type) (inst : Fintype σ) (ι : Type) (I : Finset ι) (q : σ → ℝ) (R : ℝ), ∑ s : σ, q s * R = 1 → ∀ (τ : ι → ℝ) (X : ι → σ → ℝ), (∑ i ∈ I, Lex.TaxFinance.valueOf q fun s => τ i * Lex.TaxFinance.excess R (Lex.TaxFinance.valueOf q (X i)) (X i) s) = 0

def E07_32_c2 : Prop :=
  ∀ (σ : Type) (R P b : ℝ) (X : σ → ℝ) (s : σ), X s - R * b - R * (P - b) = Lex.TaxFinance.excess R P X s

def E07_32_c3 : Prop :=
  1 / 2 * Lex.TaxFinance.valueOf Lex.TaxFinance.Models.q Lex.TaxFinance.Models.stock * (2 - 1) / 2 + 0 * (Lex.TaxFinance.valueOf Lex.TaxFinance.Models.q Lex.TaxFinance.Models.put - Lex.TaxFinance.valueOf Lex.TaxFinance.Models.q Lex.TaxFinance.Models.call) * (2 - 1) / 2 = 1 / 4 ∧ 1 / 2 * Lex.TaxFinance.valueOf Lex.TaxFinance.Models.q Lex.TaxFinance.Models.bond * (2 - 1) / 2 = 1 / 8 ∧ Lex.TaxFinance.valueOf Lex.TaxFinance.Models.q Lex.TaxFinance.Models.stock + Lex.TaxFinance.valueOf Lex.TaxFinance.Models.q Lex.TaxFinance.Models.put - Lex.TaxFinance.valueOf Lex.TaxFinance.Models.q Lex.TaxFinance.Models.call = Lex.TaxFinance.valueOf Lex.TaxFinance.Models.q Lex.TaxFinance.Models.bond

def E07_32_c4 : Prop :=
  ∀ (S k sv : ℝ), 0 < k → k < sv → Lex.TaxFinance.structSurplus S k 0 = S ∧ Lex.TaxFinance.structSurplus S k sv < S

def E07_32_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lam : ℝ) [Nonempty C.State] (G : Finset W.Being),
    C.CostlyTransfers G lam →
      1 ≤ lam →
        ∀ (l l' : C.Law) (S k M : ℝ),
          l' ∈ C.feasible →
            (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) →
              (∀ (s : C.State), C.total G l s - (S - k) = C.total G l' s - S) →
                (∀ (s : C.State), C.lossOf G l l' s ≤ M) → (lam - 1) * M < k → ¬C.Justified l

def E07_32_c6 : Prop :=
  ∀ (f : ℝ → ℝ) (x xo q q₀ d : ℝ),
    (∀ (x' : ℝ), f x' - q * x' ≤ f x - q * x) →
      HasDerivAt f d x →
        (∀ (x' : ℝ), x' ≠ xo → f x' - q₀ * x' < f xo - q₀ * xo) → q ≠ q₀ → f x - q₀ * x < f xo - q₀ * xo

def E07_32_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → ∀ (f : ℝ → ℝ) (x xo q₀ : ℝ) (l l' : C.Law), l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - (f x - q₀ * x) = C.total G l' s - (f xo - q₀ * xo)) → (∀ (s : C.State), C.lossOf G l l' s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (f xo - q₀ * xo - (f x - q₀ * x)) → ¬C.Justified l

def E07_32 : Prop :=
  E07_32_c1 ∧ E07_32_c2 ∧ E07_32_c3 ∧ E07_32_c4 ∧ E07_32_c5 ∧ E07_32_c6 ∧ E07_32_c7

theorem E07_32_holds : E07_32 := by
  unfold E07_32
  exact ⟨(by unfold E07_32_c1; exact @Lex.TaxFinance.classes_free), (by unfold E07_32_c2; exact @Lex.TaxFinance.leverage_neutral), (by unfold E07_32_c3; exact @Lex.TaxFinance.Models.parity_income_arbitrage), (by unfold E07_32_c4; exact @Lex.TaxFinance.structures_lowers_surplus), (by unfold E07_32_c5; exact @Lex.Migrate.TaxFinanceW.no_costly_structuring_reach), (by unfold E07_32_c6; exact @Lex.MarketFailures.wedge_loss), (by unfold E07_32_c7; exact @Lex.Migrate.MarketFailuresW.not_justified_of_wedge_W)⟩

def E07_33_c1 : Prop :=
  ∀ (σ : Type) (inst : Fintype σ) (q : σ → ℝ), (∀ (s : σ), 0 ≤ q s) → ∀ (τ : ℝ), 0 ≤ τ → ∀ (e : σ → ℝ), (Lex.TaxFinance.valueOf q fun s => τ * e s) ≤ Lex.TaxFinance.valueOf q fun s => τ * Max.max (e s) 0

def E07_33_c2 : Prop :=
  ∀ (σ : Type) (inst : Fintype σ) (q : σ → ℝ), (∀ (s : σ), 0 ≤ q s) → ∀ (τ : ℝ), 0 < τ → ∀ (e : σ → ℝ), (∃ s, 0 < q s ∧ e s < 0) → (Lex.TaxFinance.valueOf q fun s => τ * e s) < Lex.TaxFinance.valueOf q fun s => τ * Max.max (e s) 0

def E07_33_c3 : Prop :=
  (Lex.TaxFinance.valueOf Lex.TaxFinance.Models.q fun s => 1 / 2 * Lex.TaxFinance.excess 2 1 Lex.TaxFinance.Models.stock s) = 0 ∧ (Lex.TaxFinance.valueOf Lex.TaxFinance.Models.q fun s => 1 / 2 * Max.max (Lex.TaxFinance.excess 2 1 Lex.TaxFinance.Models.stock s) 0) = 1 / 4

def E07_33_c4 : Prop :=
  ∀ (σ : Type) (τ : ℝ), τ ≠ 1 → ∀ (a : ℝ) (e : σ → ℝ) (s : σ), (1 - τ) * (a / (1 - τ) * e s) = a * e s ∧ τ * (a / (1 - τ) * e s) = τ / (1 - τ) * a * e s

def E07_33_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lam : ℝ) [Nonempty C.State] (G : Finset W.Being),
    C.CostlyTransfers G lam →
      1 ≤ lam →
        ∀ (l l' : C.Law) (S k M : ℝ),
          l' ∈ C.feasible →
            (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) →
              (∀ (s : C.State), C.total G l s - (S - k) = C.total G l' s - S) →
                (∀ (s : C.State), C.lossOf G l l' s ≤ M) → (lam - 1) * M < k → ¬C.Justified l

def E07_33 : Prop :=
  E07_33_c1 ∧ E07_33_c2 ∧ E07_33_c3 ∧ E07_33_c4 ∧ E07_33_c5

theorem E07_33_holds : E07_33 := by
  unfold E07_33
  exact ⟨(by unfold E07_33_c1; exact @Lex.TaxFinance.no_offset_ge), (by unfold E07_33_c2; exact @Lex.TaxFinance.no_offset_taxes_risk), (by unfold E07_33_c3; exact @Lex.TaxFinance.Models.no_offset_bites), (by unfold E07_33_c4; exact @Lex.TaxFinance.domar_musgrave), (by unfold E07_33_c5; exact @Lex.Migrate.TaxFinanceW.no_costly_structuring_reach)⟩

def E07_34_c1 : Prop :=
  ∀ (R : ℝ), R ≠ 0 → ∀ (τ : ℝ) (P : ℕ → ℝ) (k m : ℕ), τ * (P (k + m) - R ^ (k + m) * P 0) / R ^ (k + m) + τ * (R ^ m * P k - P (k + m)) / R ^ (k + m) = τ * (P k - R ^ k * P 0) / R ^ k

def E07_34_c2 : Prop :=
  ∀ (R : ℝ), R ≠ 0 → ∀ (τ : ℝ) (P : ℕ → ℝ) (k m : ℕ), τ * (R ^ m * P k - P (k + m)) / R ^ (k + m) = τ * (P k / R ^ k - P (k + m) / R ^ (k + m))

def E07_34_c3 : Prop :=
  ∀ (R τ d : ℝ), 1 < R → 0 < τ * d → ∀ (n : ℕ), 1 ≤ n → 0 < τ * d - τ * d / R ^ n

def E07_34_c4 : Prop :=
  ∀ (D : ℕ → ℝ) (n : ℕ) (τ : ℝ), 0 < τ → (∃ j ≤ n, D j < D n) → ∃ k ≤ n, (∀ j ≤ n, D k ≤ D j) ∧ τ * (D k - D 0) < τ * (D n - D 0)

def E07_34 : Prop :=
  E07_34_c1 ∧ E07_34_c2 ∧ E07_34_c3 ∧ E07_34_c4

theorem E07_34_holds : E07_34 := by
  unfold E07_34
  exact ⟨(by unfold E07_34_c1; exact @Lex.TaxFinance.hedge_equals_sale), (by unfold E07_34_c2; exact @Lex.TaxFinance.short_pv), (by unfold E07_34_c3; exact @Lex.TaxFinance.straddle_defers), (by unfold E07_34_c4; exact @Lex.TaxFinance.timing_option)⟩

def E07_35_c1 : Prop :=
  ∀ (σ : Type) (R P b : ℝ) (X : σ → ℝ) (s : σ), X s - R * b - R * (P - b) = Lex.TaxFinance.excess R P X s

def E07_35_c2 : Prop :=
  ∀ (σ : Type) (inst : Fintype σ) (q : σ → ℝ) (R : ℝ), R ≠ 0 → ∑ s : σ, q s * R = 1 → ∀ (τg τi : ℝ) (X : σ → ℝ), (Lex.TaxFinance.valueOf q fun s => τg * (X s - Lex.TaxFinance.valueOf q X)) - τi * (R - 1) * Lex.TaxFinance.valueOf q X / R = (τg - τi) * Lex.TaxFinance.valueOf q X * (R - 1) / R

def E07_35_c3 : Prop :=
  ∀ (τg τi b R : ℝ), τg < τi → 0 < b → 1 < R → (τg - τi) * b * (R - 1) / R < 0

def E07_35_c4 : Prop :=
  ∀ (r τ d d' : ℝ), 0 < r * τ → d < d' → (1 - d') * r + d' * (r * (1 - τ)) < (1 - d) * r + d * (r * (1 - τ)) ∧ (1 - d) * (r * (1 - τ)) + d * (r * (1 - τ)) = r * (1 - τ)

def E07_35_c5 : Prop :=
  ∀ (r τ I R : ℝ), 1 + r ≠ 0 → -I + (R - τ * (R - (1 + r) * I)) / (1 + r) = (1 - τ) * Lex.TaxBases.npv r I R

def E07_35 : Prop :=
  E07_35_c1 ∧ E07_35_c2 ∧ E07_35_c3 ∧ E07_35_c4 ∧ E07_35_c5

theorem E07_35_holds : E07_35 := by
  unfold E07_35
  exact ⟨(by unfold E07_35_c1; exact @Lex.TaxFinance.leverage_neutral), (by unfold E07_35_c2; exact @Lex.TaxFinance.incomeTax_leverage), (by unfold E07_35_c3; exact @Lex.TaxFinance.incomeTax_leverage_neg), (by unfold E07_35_c4; exact @Lex.TaxBases.debt_bias), (by unfold E07_35_c5; exact @Lex.TaxBases.ace_eq_cashflow)⟩

def E07_36_c1 : Prop :=
  ∀ (σ : Type) (inst : Fintype σ) (q : σ → ℝ) (R : ℝ), ∑ s : σ, q s * R = 1 → ∀ (te tg : ℝ) (X : σ → ℝ), (Lex.TaxFinance.valueOf q X - te * Lex.TaxFinance.valueOf q X - Lex.TaxFinance.valueOf q fun s => tg * Lex.TaxFinance.excess R (Lex.TaxFinance.valueOf q X) X s) = (1 - te) * Lex.TaxFinance.valueOf q X

def E07_36_c2 : Prop :=
  ∀ (σ : Type) (inst : Fintype σ) (q : σ → ℝ) (R : ℝ) (tg : ℝ) (X : σ → ℝ), (Lex.TaxFinance.valueOf q X - Lex.TaxFinance.valueOf q fun s => tg * Lex.TaxFinance.excess R 0 X s) = (1 - tg) * Lex.TaxFinance.valueOf q X

def E07_36_c3 : Prop :=
  ∀ (σ : Type) (inst : Fintype σ) (q : σ → ℝ) (R : ℝ), ∑ s : σ, q s * R = 1 → ∀ (te tg : ℝ) (X : σ → ℝ), (Lex.TaxFinance.valueOf q X - Lex.TaxFinance.valueOf q fun s => tg * Lex.TaxFinance.excess R 0 X s) - (Lex.TaxFinance.valueOf q X - te * Lex.TaxFinance.valueOf q X - Lex.TaxFinance.valueOf q fun s => tg * Lex.TaxFinance.excess R (Lex.TaxFinance.valueOf q X) X s) = (te - tg) * Lex.TaxFinance.valueOf q X

def E07_36_c4 : Prop :=
  ∀ (σ : Type) (inst : Fintype σ) (q : σ → ℝ) (te : ℝ) (X : σ → ℝ), (Lex.TaxFinance.valueOf q fun s => te * X s) = te * Lex.TaxFinance.valueOf q X

def E07_36_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lam : ℝ) [Nonempty C.State] (G : Finset W.Being),
    C.CostlyTransfers G lam →
      1 ≤ lam →
        ∀ (l l' : C.Law) (S k M : ℝ),
          l' ∈ C.feasible →
            (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) →
              (∀ (s : C.State), C.total G l s - (S - k) = C.total G l' s - S) →
                (∀ (s : C.State), C.lossOf G l l' s ≤ M) → (lam - 1) * M < k → ¬C.Justified l

def E07_36 : Prop :=
  E07_36_c1 ∧ E07_36_c2 ∧ E07_36_c3 ∧ E07_36_c4 ∧ E07_36_c5

theorem E07_36_holds : E07_36 := by
  unfold E07_36
  exact ⟨(by unfold E07_36_c1; exact @Lex.TaxFinance.carry_lex), (by unfold E07_36_c2; exact @Lex.TaxFinance.carry_capital), (by unfold E07_36_c3; exact @Lex.TaxFinance.carry_conversion), (by unfold E07_36_c4; exact @Lex.TaxFinance.carry_at_realization), (by unfold E07_36_c5; exact @Lex.Migrate.TaxFinanceW.no_costly_structuring_reach)⟩

def E07_37_c1 : Prop :=
  ∀ (T : ℝ → ℝ), StrictConvexOn ℝ (Set.Ici 0) T → T 0 = 0 → ∀ (a b : ℝ), 0 < a → 0 < b → T a + T b < T (a + b)

def E07_37_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lB lK : C.Law) (b : W.Being), lK ∈ C.feasible → C.Unharmed lB lK b → (∀ (s : C.State), C.welfare lB s b ≤ C.welfare lK s b) → (∃ s, C.welfare lB s b < C.welfare lK s b) → ¬C.Justified lB

def E07_37 : Prop :=
  E07_37_c1 ∧ E07_37_c2

theorem E07_37_holds : E07_37 := by
  unfold E07_37
  exact ⟨(by unfold E07_37_c1; exact @Lex.TaxInternational.source_schedule_lt), (by unfold E07_37_c2; exact @Lex.Polities.charge_beats_ban)⟩

def E07_38_c1 : Prop :=
  ∀ (a₁ a₂ K d : ℝ), Lex.TaxInternational.out a₁ a₂ K (Lex.TaxInternational.kEq a₁ a₂ K 0) - Lex.TaxInternational.out a₁ a₂ K (Lex.TaxInternational.kEq a₁ a₂ K d) = d ^ 2 / 4

def E07_38_c2 : Prop :=
  ∀ (a₁ a₂ K d : ℝ), d ≠ 0 → Lex.TaxInternational.out a₁ a₂ K (Lex.TaxInternational.kEq a₁ a₂ K d) < Lex.TaxInternational.out a₁ a₂ K (Lex.TaxInternational.kEq a₁ a₂ K 0)

def E07_38_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (l l' : C.Law) (a₁ a₂ K d lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - Lex.TaxInternational.out a₁ a₂ K (Lex.TaxInternational.kEq a₁ a₂ K d) = C.total G l' s - Lex.TaxInternational.out a₁ a₂ K (Lex.TaxInternational.kEq a₁ a₂ K 0)) → (∀ (s : C.State), C.lossOf G l l' s ≤ M) → Max.max (lam - 1) 0 * M < Lex.TaxInternational.out a₁ a₂ K (Lex.TaxInternational.kEq a₁ a₂ K 0) - Lex.TaxInternational.out a₁ a₂ K (Lex.TaxInternational.kEq a₁ a₂ K d) → ¬C.Justified l

def E07_38_c4 : Prop :=
  ∀ (I : Type) (J : Type) (τ : I → J → ℝ), (∃ i i' j j', τ i j ≠ τ i' j') → ¬(Lex.TaxInternational.CEN τ ∧ Lex.TaxInternational.CIN τ)

def E07_38_c5 : Prop :=
  ∀ (I : Type) (J : Type) (c : ℝ), (Lex.TaxInternational.CEN fun (x : I) (x_1 : J) => c) ∧ (Lex.TaxInternational.CIN fun (x : I) (x_1 : J) => c) ∧ Lex.TaxInternational.CON fun (x : I) (x_1 : J) => c

def E07_38_c6 : Prop :=
  (Lex.Worlds.Gen3.econS Bool Set.univ Lex.TaxInternational.Models.wN).Justified Bool.true ∧
    (Lex.Worlds.Gen3.econS Bool Set.univ Lex.TaxInternational.Models.wN).Justified Bool.false ∧
      (∀ (s : (Lex.Worlds.Gen3.econS Bool Set.univ Lex.TaxInternational.Models.wN).State),
          (Lex.Worlds.Gen3.econS Bool Set.univ Lex.TaxInternational.Models.wN).total Finset.univ Bool.false s <
            (Lex.Worlds.Gen3.econS Bool Set.univ Lex.TaxInternational.Models.wN).total Finset.univ Bool.true s) ∧
        Lex.BadMinority (Lex.Worlds.Gen3.econS Bool Set.univ Lex.TaxInternational.Models.wN)

def E07_38 : Prop :=
  E07_38_c1 ∧ E07_38_c2 ∧ E07_38_c3 ∧ E07_38_c4 ∧ E07_38_c5 ∧ E07_38_c6

theorem E07_38_holds : E07_38 := by
  unfold E07_38
  exact ⟨(by unfold E07_38_c1; exact @Lex.TaxInternational.location_loss), (by unfold E07_38_c2; exact @Lex.TaxInternational.location_loss_pos), (by unfold E07_38_c3; exact @Lex.Migrate.TaxInternationalW.wedge_not_justified_W), (by unfold E07_38_c4; exact @Lex.TaxInternational.not_all_three), (by unfold E07_38_c5; exact @Lex.TaxInternational.const_all_three), (by unfold E07_38_c6; exact @Lex.TaxInternational.Models.transfers_needed)⟩

def E07_39_c1 : Prop :=
  ∀ (I : Type) (J : Type) (r : I → ℝ) (s : J → ℝ) (i i' : I) (j j' : J), r i ≠ r i' → s j ≠ s j' → ¬Lex.TaxInternational.CON fun (i : I) (j : J) => s j + r i * (1 - s j)

def E07_39_c2 : Prop :=
  ∀ (I : Type) (J : Type) (r : I → ℝ) (s : J → ℝ) (i i' : I) (j j' : J), r i ≠ r i' → s j ≠ s j' → (¬Lex.TaxInternational.CEN fun (i : I) (j : J) => s j + r i * (1 - s j)) ∧ ¬Lex.TaxInternational.CIN fun (i : I) (j : J) => s j + r i * (1 - s j)

def E07_39_c3 : Prop :=
  ∀ (a₁ a₂ s r k : ℝ), r < 1 → ((1 - r) * (a₁ - k) = (1 - r) * ((1 - s) * a₂) ↔ k = a₁ - (1 - s) * a₂) ∧ ((1 - r) * (a₁ - k) = (1 - r) * a₂ ↔ k = a₁ - a₂)

def E07_39_c4 : Prop :=
  ∀ (a₁ a₂ s K : ℝ), Lex.TaxInternational.natY a₁ a₂ s K (a₁ - (1 - s) * a₂) - Lex.TaxInternational.natY a₁ a₂ s K (a₁ - a₂) = (s * a₂) ^ 2 / 2

def E07_39_c5 : Prop :=
  ∀ (a₁ a₂ s K : ℝ), Lex.TaxInternational.worldY a₁ a₂ K (a₁ - a₂) - Lex.TaxInternational.worldY a₁ a₂ K (a₁ - (1 - s) * a₂) = (s * a₂) ^ 2 / 2

def E07_39_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (l l' : C.Law)
    (a₁ a₂ s K lam M : ℝ),
    C.CostlyTransfers G lam →
      0 ≤ lam →
        l' ∈ C.feasible →
          (∀ (st : C.State), ∀ b ∉ G, C.welfare l st b ≤ C.welfare l' st b) →
            (∀ (st : C.State),
                C.total G l st - Lex.TaxInternational.worldY a₁ a₂ K (a₁ - (1 - s) * a₂) =
                  C.total G l' st - Lex.TaxInternational.worldY a₁ a₂ K (a₁ - a₂)) →
              (∀ (st : C.State), C.lossOf G l l' st ≤ M) →
                Max.max (lam - 1) 0 * M <
                    Lex.TaxInternational.worldY a₁ a₂ K (a₁ - a₂) -
                      Lex.TaxInternational.worldY a₁ a₂ K (a₁ - (1 - s) * a₂) →
                  ¬C.Justified l

def E07_39 : Prop :=
  E07_39_c1 ∧ E07_39_c2 ∧ E07_39_c3 ∧ E07_39_c4 ∧ E07_39_c5 ∧ E07_39_c6

theorem E07_39_holds : E07_39 := by
  unfold E07_39
  exact ⟨(by unfold E07_39_c1; exact @Lex.TaxInternational.deduction_not_con), (by unfold E07_39_c2; exact @Lex.TaxInternational.deduction_not_cen_cin), (by unfold E07_39_c3; exact @Lex.TaxInternational.deduction_choice), (by unfold E07_39_c4; exact @Lex.TaxInternational.national_gain), (by unfold E07_39_c5; exact @Lex.TaxInternational.national_rule_loss), (by unfold E07_39_c6; exact @Lex.Migrate.TaxInternationalW.national_rule_not_justified_W)⟩

def E07_40_c1 : Prop :=
  ∀ (τ Y r : ℝ) (n : ℕ), 0 < τ → 0 < Y → 0 < r → 0 < n → Lex.TaxInternational.pv r n (τ * Y) < τ * Y

def E07_40_c2 : Prop :=
  ∀ (τ r : ℝ) (n : ℕ), 0 < τ → 0 < r → 0 < n → 0 < τ - τ / (1 + r) ^ n

def E07_40_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (l l' : C.Law) (a₁ a₂ K τ r lam M : ℝ) (n : ℕ), C.CostlyTransfers G lam → 0 ≤ lam → l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - Lex.TaxInternational.out a₁ a₂ K (Lex.TaxInternational.kEq a₁ a₂ K (τ - τ / (1 + r) ^ n)) = C.total G l' s - Lex.TaxInternational.out a₁ a₂ K (Lex.TaxInternational.kEq a₁ a₂ K 0)) → (∀ (s : C.State), C.lossOf G l l' s ≤ M) → Max.max (lam - 1) 0 * M < Lex.TaxInternational.out a₁ a₂ K (Lex.TaxInternational.kEq a₁ a₂ K 0) - Lex.TaxInternational.out a₁ a₂ K (Lex.TaxInternational.kEq a₁ a₂ K (τ - τ / (1 + r) ^ n)) → ¬C.Justified l

def E07_40_c4 : Prop :=
  ∀ (r : ℝ), 0 < 1 + r → ∀ (τ Y : ℝ) (n : ℕ), Lex.TaxInternational.pv r n (τ * Y * (1 + r) ^ n) = τ * Y

def E07_40 : Prop :=
  E07_40_c1 ∧ E07_40_c2 ∧ E07_40_c3 ∧ E07_40_c4

theorem E07_40_holds : E07_40 := by
  unfold E07_40
  exact ⟨(by unfold E07_40_c1; exact @Lex.TaxInternational.deferral_lowers), (by unfold E07_40_c2; exact @Lex.TaxInternational.deferral_wedge_pos), (by unfold E07_40_c3; exact @Lex.Migrate.TaxInternationalW.deferral_not_justified_W), (by unfold E07_40_c4; exact @Lex.TaxInternational.interest_charge_neutral)⟩

def E07_41_c1 : Prop :=
  ∀ (t₁ t₂ L₁ L P e : ℝ), Lex.TaxInternational.factorTax t₁ t₂ L₁ L P - Lex.TaxInternational.factorTax t₁ t₂ (L₁ - e) L P = (t₁ - t₂) * P * e / L

def E07_41_c2 : Prop :=
  ∀ (t₁ t₂ w P₁ P₂ M p π : ℝ), Lex.TaxInternational.formulaTax t₁ t₂ w P₁ P₂ M p π = Lex.TaxInternational.formulaTax t₁ t₂ w P₁ P₂ M p p

def E07_41_c3 : Prop :=
  ∀ (D X K M π π' : ℝ), Lex.TaxBases.dbcftBase D X K M π' = Lex.TaxBases.dbcftBase D X K M π

def E07_41_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (l l' : C.Law) (cA cR lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - -cA = C.total G l' s - -cR) → (∀ (s : C.State), C.lossOf G l l' s ≤ M) → Max.max (lam - 1) 0 * M < cA - cR → ¬C.Justified l

def E07_41 : Prop :=
  E07_41_c1 ∧ E07_41_c2 ∧ E07_41_c3 ∧ E07_41_c4

theorem E07_41_holds : E07_41 := by
  unfold E07_41
  exact ⟨(by unfold E07_41_c1; exact @Lex.TaxInternational.formula_factor_wedge), (by unfold E07_41_c2; exact @Lex.TaxInternational.formula_shift_proof), (by unfold E07_41_c3; exact @Lex.TaxInternational.destination_shift_proof), (by unfold E07_41_c4; exact @Lex.Migrate.TaxInternationalW.costlier_rule_not_justified_W)⟩

def E07_42_c1 : Prop :=
  ∀ (F x : ℝ), x ≠ F → ∃ g, Lex.TaxInternational.exitW g F x < Lex.TaxInternational.exitW g F F

def E07_42_c2 : Prop :=
  ∀ (τ Y r : ℝ) (n : ℕ), 0 < τ → 0 < Y → 0 < r → 0 < n → Lex.TaxInternational.pv r n (τ * Y) < τ * Y

def E07_42_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (l l' : C.Law) (g F x lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - Lex.TaxInternational.exitW g F x = C.total G l' s - Lex.TaxInternational.exitW g F F) → (∀ (s : C.State), C.lossOf G l l' s ≤ M) → Max.max (lam - 1) 0 * M < Lex.TaxInternational.exitW g F F - Lex.TaxInternational.exitW g F x → ¬C.Justified l

def E07_42_c4 : Prop :=
  ∀ (g τ A E x : ℝ), τ * A + E - E = τ * A ∧ Lex.TaxInternational.exitW g (τ * A + E - E) x ≤ Lex.TaxInternational.exitW g (τ * A + E - E) (τ * A)

def E07_42_c5 : Prop :=
  ∀ (τ τ' A E : ℝ), τ' * A ≠ 0 → τ * A + E - (τ' * A + E) = (τ - τ') * A ∧ ∃ g, Lex.TaxInternational.exitW g ((τ - τ') * A) (τ * A) < Lex.TaxInternational.exitW g ((τ - τ') * A) ((τ - τ') * A)

def E07_42 : Prop :=
  E07_42_c1 ∧ E07_42_c2 ∧ E07_42_c3 ∧ E07_42_c4 ∧ E07_42_c5

theorem E07_42_holds : E07_42 := by
  unfold E07_42
  exact ⟨(by unfold E07_42_c1; exact @Lex.TaxInternational.exit_charge_unique), (by unfold E07_42_c2; exact @Lex.TaxInternational.deferral_lowers), (by unfold E07_42_c3; exact @Lex.Migrate.TaxInternationalW.exit_charge_not_justified_W), (by unfold E07_42_c4; exact @Lex.TaxInternational.accrued_gains_charge_best), (by unfold E07_42_c5; exact @Lex.TaxInternational.stepup_needed)⟩

def E07_43_c1 : Prop :=
  ∀ (F x : ℝ), x ≠ F → ∃ g, Lex.TaxInternational.exitW g F x < Lex.TaxInternational.exitW g F F

def E07_43_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (l l' : C.Law) (g F x lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - Lex.TaxInternational.exitW g F x = C.total G l' s - Lex.TaxInternational.exitW g F F) → (∀ (s : C.State), C.lossOf G l l' s ≤ M) → Max.max (lam - 1) 0 * M < Lex.TaxInternational.exitW g F F - Lex.TaxInternational.exitW g F x → ¬C.Justified l

open scoped Classical in

def E07_43_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : Lex.Liberties C) (l : C.Law) (b : W.Being) (x : W.Liberty),
    ¬C.free l b x →
      L.lift l b x ∈ C.feasible →
        (∀ (s : C.State), C.welfare l s b ≤ C.welfare (L.lift l b x) s b) →
          ∀ (τ : ℝ),
            (∀ (T : ℕ),
                W.gen b ≤ T →
                  ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare (L.lift l b x) c) ≤
                    C.chance b * τ) →
              τ ≤ C.expWelfare (L.lift l b x) b - C.expWelfare l b → ¬C.WeighedFreedomStrict L.competent L.lift l

def E07_43_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lB lK : C.Law) (b : W.Being), lK ∈ C.feasible → C.Unharmed lB lK b → (∀ (s : C.State), C.welfare lB s b ≤ C.welfare lK s b) → (∃ s, C.welfare lB s b < C.welfare lK s b) → ¬C.Justified lB

def E07_43 : Prop :=
  E07_43_c1 ∧ E07_43_c2 ∧ E07_43_c3 ∧ E07_43_c4

theorem E07_43_holds : E07_43 := by
  unfold E07_43
  exact ⟨(by unfold E07_43_c1; exact @Lex.TaxInternational.exit_charge_unique), (by unfold E07_43_c2; exact @Lex.Migrate.TaxInternationalW.exit_charge_not_justified_W), (by unfold E07_43_c3; exact @Lex.Polities.leave_fails_weighing), (by unfold E07_43_c4; exact @Lex.Polities.charge_beats_ban)⟩

def E07_44_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (ι : Type) [inst : DecidableEq ι] (pol : W.Being → ι) (T : ℕ) (φ : ℝ → ℝ)
    (l : C.Law),
    C.value T φ l = ∑ p ∈ Finset.image pol (W.upto T), ∑ b ∈ W.upto T with pol b = p, C.chance b * C.expect φ l b

def E07_44_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law),
    l ∈ C.feasible →
      l' ∈ C.feasible →
        (∀ (s : C.State) (b : W.Being), C.welfare l' s b = C.welfare l s b) → (C.Justified l ↔ C.Justified l')

def E07_44 : Prop :=
  E07_44_c1 ∧ E07_44_c2

theorem E07_44_holds : E07_44 := by
  unfold E07_44
  exact ⟨(by unfold E07_44_c1; exact @Lex.International.value_by_polity), (by unfold E07_44_c2; exact @Lex.International.justified_iff_of_welfare)⟩

def E07_46_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (w0 : ℝ), (∀ b ∈ G, C.chance b = w0) → ∀ (l lC : C.Law) (c0 : C.State → ℝ) (a : W.Being → ℝ) (e τ : C.State → W.Being → ℝ), (∀ (s : C.State), ∀ b ∈ G, C.welfare l s b = c0 s + a b + e s b - e s b ^ 2 / 2 + τ s b) → (∀ (s : C.State), ∑ b ∈ G, τ s b = 0) → (∀ (s : C.State), ∀ b ∈ G, C.welfare lC s b = c0 s + HDiv.hDiv (α := ℝ) (∑ b ∈ G, a b) ↑G.card + 1 / 2) → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b = C.welfare lC s b) → C.Prefers lC l

def E07_46_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (w0 : ℝ), (∀ b ∈ G, C.chance b = w0) → ∀ (l lC : C.Law), lC ∈ C.feasible → ∀ (c0 : C.State → ℝ) (a : W.Being → ℝ) (e τ : C.State → W.Being → ℝ), (∀ (s : C.State), ∀ b ∈ G, C.welfare l s b = c0 s + a b + e s b - e s b ^ 2 / 2 + τ s b) → (∀ (s : C.State), ∑ b ∈ G, τ s b = 0) → (∀ (s : C.State), ∀ b ∈ G, C.welfare lC s b = c0 s + HDiv.hDiv (α := ℝ) (∑ b ∈ G, a b) ↑G.card + 1 / 2) → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b = C.welfare lC s b) → (∃ s, ∃ b ∈ G, C.welfare l s b < c0 s + HDiv.hDiv (α := ℝ) (∑ b ∈ G, a b) ↑G.card + 1 / 2) → C.Superior lC l ∧ ¬C.Justified l

def E07_46_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (l : C.Law) (c0 : C.State → ℝ) (a : W.Being → ℝ) (e τ : C.State → W.Being → ℝ), (∀ (s : C.State), ∀ b ∈ G, C.welfare l s b = c0 s + a b + e s b - e s b ^ 2 / 2 + τ s b) → (∀ (s : C.State), ∑ b ∈ G, τ s b = 0) → ∀ (s : C.State), ∑ b ∈ G, C.welfare l s b ≤ ↑G.card * (c0 s + HDiv.hDiv (α := ℝ) (∑ b ∈ G, a b) ↑G.card + 1 / 2)

def E07_46_c4 : Prop :=
  ∀ (a abar e : ℝ), a + e + (abar - a) - e ^ 2 / 2 ≤ a + 1 + (abar - a) - 1 ^ 2 / 2 ∧ a + 1 + (abar - a) - 1 ^ 2 / 2 = abar + 1 / 2

def E07_46_c5 : Prop :=
  ∀ (abar a θ : ℝ), θ < 1 → 0 < a - abar + (1 + θ) / 2 → Lex.Polities.regionW abar a 1 < Lex.Polities.regionW abar a θ

def E07_46_c6 : Prop :=
  ∀ (θ : ℝ), 1 * 1 - 1 ^ 2 / 2 - (1 - θ - (1 - θ) ^ 2 / 2) = θ ^ 2 / 2

def E07_46 : Prop :=
  E07_46_c1 ∧ E07_46_c2 ∧ E07_46_c3 ∧ E07_46_c4 ∧ E07_46_c5 ∧ E07_46_c6

theorem E07_46_holds : E07_46 := by
  unfold E07_46
  exact ⟨(by unfold E07_46_c1; exact @Lex.Polities.capacity_equalization_prefers), (by unfold E07_46_c2; exact @Lex.Polities.capacity_equalization_superior), (by unfold E07_46_c3; exact @Lex.Polities.capacity_mean), (by unfold E07_46_c4; exact @Lex.Polities.capacity_effort), (by unfold E07_46_c5; exact @Lex.Polities.full_revenue_dominated), (by unfold E07_46_c6; exact @Lex.Polities.revenue_loss)⟩

def E07_47_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (lD lR : C.Law) (K : Lex.Elections.Contest C lD lR), lR ∈ C.feasible → C.Superior lR lD ∧ ¬C.Justified lD

def E07_47 : Prop :=
  E07_47_c1

theorem E07_47_holds : E07_47 := by
  unfold E07_47
  exact (by unfold E07_47_c1; exact @Lex.Polities.formula_over_discretion)

def E07_48_c1 : Prop :=
  ∀ (v m g : ℝ), v * g - g ^ 2 / 2 - (1 - m) * g ≤ v * (v - 1 + m) - (v - 1 + m) ^ 2 / 2 - (1 - m) * (v - 1 + m)

def E07_48_c2 : Prop :=
  ∀ (v m : ℝ), v * (v - 1) - (v - 1) ^ 2 / 2 - (v - 1) - (v * (v - 1 + m) - (v - 1 + m) ^ 2 / 2 - (v - 1 + m)) = m ^ 2 / 2

def E07_48 : Prop :=
  E07_48_c1 ∧ E07_48_c2

theorem E07_48_holds : E07_48 := by
  unfold E07_48
  exact ⟨(by unfold E07_48_c1; exact @Lex.Polities.matching_choice), (by unfold E07_48_c2; exact @Lex.Polities.matching_loss)⟩

def E07_49_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lH : C.Law) (G : Finset W.Being) (R ρ : ℝ) (base : C.State → W.Being → ℝ) (_inst : Nonempty C.State), Lex.Polities.SoftBudget C lS lH G R ρ base → G.Nonempty → ρ ≠ R → C.ParetoBetter lH lS

def E07_49_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lH : C.Law) (G : Finset W.Being) (R ρ : ℝ) (base : C.State → W.Being → ℝ) (_inst : Nonempty C.State), Lex.Polities.SoftBudget C lS lH G R ρ base → G.Nonempty → ρ ≠ R → lH ∈ C.feasible → ¬C.Justified lS

def E07_49_c3 : Prop :=
  ∀ (R ρ : ℝ), Lex.Polities.borrowNet R (1 - R) - Lex.Polities.borrowNet R (1 - ρ) = (R - ρ) ^ 2 / 2

def E07_49_c4 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (L : ℝ), 0 ≤ L → φ (-L) + φ 0 ≤ φ (-L / 2) + φ (-L / 2)

def E07_49_c5 : Prop :=
  ∀ (ρ R D : ℝ), ρ ≤ R → D ≤ 1 - R → Lex.Polities.borrowNet ρ D ≤ Lex.Polities.borrowNet ρ (1 - R)

def E07_49_c6 : Prop :=
  Lex.Polities.perceived (1 / 2) 1 2 = 1 / 4 ∧ (Lex.Polities.SoftBudget Lex.Polities.Models.cB Bool.false Bool.true {0, 1, 2} (1 / 2) (1 / 4) fun x x_1 => 0) ∧ Lex.Polities.Models.cB.ParetoBetter Bool.true Bool.false ∧ ¬Lex.Polities.Models.cB.Justified Bool.false ∧ Lex.BadMinority Lex.Polities.Models.cB

def E07_49 : Prop :=
  E07_49_c1 ∧ E07_49_c2 ∧ E07_49_c3 ∧ E07_49_c4 ∧ E07_49_c5 ∧ E07_49_c6

theorem E07_49_holds : E07_49 := by
  unfold E07_49
  exact ⟨(by unfold E07_49_c1; exact @Lex.Polities.SoftBudget.paretoBetter), (by unfold E07_49_c2; exact @Lex.Polities.SoftBudget.not_justified), (by unfold E07_49_c3; exact @Lex.Polities.soft_loss), (by unfold E07_49_c4; exact @Lex.Polities.bailout_tempting), (by unfold E07_49_c5; exact @Lex.Polities.debt_limit), (by unfold E07_49_c6; exact @Lex.Polities.Models.b_results)⟩

def E07_50_c1 : Prop :=
  ∀ (D : Set ℝ) (B : ℝ → ℝ) (c qF qU : ℝ), 0 < c → qF ∈ D → qU ∈ D → (∀ z ∈ D, B z - c * z ≤ B qF - c * qF) → (∀ z ∈ D, B z ≤ B qU) → qF ≤ qU

def E07_50_c2 : Prop :=
  ∀ (b c : ℝ), b * (b - c) - (b - c) ^ 2 / 2 - c * (b - c) - (b * b - b ^ 2 / 2 - c * b) = c ^ 2 / 2

def E07_50 : Prop :=
  E07_50_c1 ∧ E07_50_c2

theorem E07_50_holds : E07_50 := by
  unfold E07_50
  exact ⟨(by unfold E07_50_c1; exact @Lex.Polities.unfunded_ge), (by unfold E07_50_c2; exact @Lex.Polities.mandate_loss)⟩

end Lex.Clauses.Qual.Annex
