import Lex.BareTransfersTool
import Lex.Administration
import Lex.Migrate.AntitrustW
import Lex.Migrate.AssociationsW
import Lex.Migrate.CostBenefitW
import Lex.Migrate.CyberspaceW
import Lex.Migrate.DerivedRMXIITUW
import Lex.Migrate.EmploymentW
import Lex.Migrate.EqualityIIW
import Lex.Migrate.HealthW
import Lex.Migrate.IPIIW
import Lex.Migrate.InsuranceW
import Lex.Migrate.IntermediariesW
import Lex.Migrate.MarketFailuresTUW
import Lex.Migrate.MarketFailuresW
import Lex.Migrate.MarketGapsIIIW
import Lex.Migrate.QuickWinsW
import Lex.Migrate.ResourcesW
import Lex.Migrate.SecuritiesIIW
import Lex.Migrate.SecuritiesW
import Lex.Migrate.SocialInsuranceW
import Lex.Migrate.TransitionsW
import Lex.Migrate.UtilitiesW
import Lex.NydMxiMarkets
import Lex.StatusLifts

namespace Lex.BareTransfers

open Finset Lex.Contract

theorem Administration.contracting_out_not_justified {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} {lK lG : C.Law} (hP : Repaid C G 1 lK lG)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lK s b ≤ C.welfare lG s b) {base : C.State → ℝ} {σ θ lam : ℝ}
    (hσ : 0 < σ) (hl : lam < 1) (hθ : (1 - lam) * σ / 2 < θ)
    (hK : ∀ (s : C.State), C.total G lK s = base s + Administration.hsv σ θ σ)
    (hG : ∀ (s : C.State), C.total G lG s = base s + Administration.hsv σ θ (lam * σ)) : ¬C.Justified lK :=
  bare% Administration.contracting_out_not_justified

theorem Administration.public_not_justified_of_contractible {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} {lK lG : C.Law} (hP : Repaid C G 1 lG lK)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lG s b ≤ C.welfare lK s b) {base : C.State → ℝ} {σ θ lam : ℝ}
    (hne : lam * σ ≠ σ - θ) (hK : ∀ (s : C.State), C.total G lK s = base s + Administration.hsv σ θ (σ - θ))
    (hG : ∀ (s : C.State), C.total G lG s = base s + Administration.hsv σ θ (lam * σ)) : ¬C.Justified lG :=
  bare% Administration.public_not_justified_of_contractible

theorem Antitrust.cartel_fine_required {W : World} {C : Contract W} {lam : ℝ} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lVoid lFine : C.Law} {a b c QM QE E M : ℝ} (hP : Repaid C G lam lVoid lFine) (hlam : 1 ≤ lam)
    (hV : C.Surplus G k0 lVoid ((a - c) * QM - b * QM ^ 2 / 2))
    (hF : C.Surplus G k0 lFine ((a - c) * QE - b * QE ^ 2 / 2 - E))
    (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare lVoid s x ≤ C.welfare lFine s x) (hb : 0 < b)
    (hQM : 2 * b * QM = a - c) (hQE : b * QE = a - c) (hM : ∀ (s : C.State), C.lossOf G lVoid lFine s ≤ M)
    (hcov : (lam - 1) * M < (a - c) ^ 2 / (8 * b) - E) : ¬C.Justified lVoid :=
  bare% Migrate.AntitrustW.cartel_fine_required_reach

theorem Antitrust.separation_not_justified {W : World} {C : Contract W} {lam : ℝ} [Nonempty C.State]
    {G : Finset W.Being} {k0 : C.State → ℝ} {lSep lInt : C.Law} {πS πI M : ℝ} (hP : Repaid C G lam lSep lInt)
    (hlam : 1 ≤ lam) (hS : C.Surplus G k0 lSep πS) (hIs : C.Surplus G k0 lInt πI)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lSep s b ≤ C.welfare lInt s b)
    (hM : ∀ (s : C.State), C.lossOf G lSep lInt s ≤ M) (hcov : (lam - 1) * M < πI - πS) : ¬C.Justified lSep :=
  bare% Migrate.AntitrustW.separation_not_justified_reach

theorem Antitrust.subsidy_race_not_justified {W : World} {C : Contract W} {lam : ℝ} [Nonempty C.State]
    {G : Finset W.Being} {k0 : C.State → ℝ} {lRace lDisc : C.Law} {x B μ M : ℝ} (hP : Repaid C G lam lRace lDisc)
    (hlam : 1 ≤ lam) (hR : C.Surplus G k0 lRace (x + B / (1 + μ))) (hDs : C.Surplus G k0 lDisc (x + B))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lRace s b ≤ C.welfare lDisc s b)
    (hM : ∀ (s : C.State), C.lossOf G lRace lDisc s ≤ M) (hcov : (lam - 1) * M < B - B / (1 + μ))
    : ¬C.Justified lRace :=
  bare% Migrate.AntitrustW.subsidy_race_not_justified_reach

theorem Associations.unfairTerms_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lX lD : C.Law} {d x0 lam M : ℝ} (hP : Repaid C G lam lX lD)
    (hX : C.Surplus G k0 lX (x0 - d)) (hD : C.Surplus G k0 lD x0)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lD s b)
    (hM : ∀ (s : C.State), C.lossOf G lX lD s ≤ M) (hcov : max (lam - 1) 0 * M < d) : ¬C.Justified lX :=
  bare% Migrate.AssociationsW.unfairTerms_not_justified_W

theorem CostBenefit.cba_compensated {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}
    (hP : Repaid C G lam l' l) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l' s b ≤ C.welfare l s b)
    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G l' l s ≤ C.total G l s - C.total G l' s)
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G l' l s < C.total G l s - C.total G l' s) : ¬C.Justified l' :=
  bare% Migrate.CostBenefitW.cba_compensated_W

theorem CostBenefit.price_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lQ lP : C.Law}
    {κ θ : C.State → ℝ} {b₀ β c₀ γ lam : ℝ} (hP : Repaid C G lam lP lQ)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lQ s b)
    (hQ : ∀ (s : C.State), C.total G lQ s = κ s + CostBenefit.wz b₀ β c₀ γ (θ s) (CostBenefit.qStar b₀ β c₀ γ))
    (hPt : ∀ (s : C.State), C.total G lP s = κ s + CostBenefit.wz b₀ β c₀ γ (θ s) (CostBenefit.qPrice b₀ β c₀ γ (θ
      s)))
    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lP lQ s
      ≤ CostBenefit.wz b₀ β c₀ γ (θ s) (CostBenefit.qStar b₀ β c₀ γ)
      - CostBenefit.wz b₀ β c₀ γ (θ s) (CostBenefit.qPrice b₀ β c₀ γ (θ s)))
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lP lQ s < CostBenefit.wz b₀ β c₀ γ (θ s) (CostBenefit.qStar b₀ β c₀ γ)
      - CostBenefit.wz b₀ β c₀ γ (θ s) (CostBenefit.qPrice b₀ β c₀ γ (θ s)))
    : ¬C.Justified lP :=
  bare% Migrate.CostBenefitW.price_not_justified_W

theorem CostBenefit.quota_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lQ lP : C.Law}
    {κ θ : C.State → ℝ} {b₀ β c₀ γ lam : ℝ} (hP : Repaid C G lam lQ lP)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lQ s b ≤ C.welfare lP s b)
    (hQ : ∀ (s : C.State), C.total G lQ s = κ s + CostBenefit.wz b₀ β c₀ γ (θ s) (CostBenefit.qStar b₀ β c₀ γ))
    (hPt : ∀ (s : C.State), C.total G lP s = κ s + CostBenefit.wz b₀ β c₀ γ (θ s) (CostBenefit.qPrice b₀ β c₀ γ (θ
      s)))
    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lQ lP s
      ≤ CostBenefit.wz b₀ β c₀ γ (θ s) (CostBenefit.qPrice b₀ β c₀ γ (θ s))
      - CostBenefit.wz b₀ β c₀ γ (θ s) (CostBenefit.qStar b₀ β c₀ γ))
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lQ lP s < CostBenefit.wz b₀ β c₀ γ (θ s) (CostBenefit.qPrice b₀ β c₀ γ
      (θ s)) - CostBenefit.wz b₀ β c₀ γ (θ s) (CostBenefit.qStar b₀ β c₀ γ))
    : ¬C.Justified lQ :=
  bare% Migrate.CostBenefitW.quota_not_justified_W

theorem Cyberspace.standard_beats_liability {W : World} {C : Contract W} [Nonempty C.State] {X : Type*}
    {c π : X → ℝ} {H : ℝ} {xA xs : X} {G : Finset W.Being} {lL lS : C.Law} {κ : C.State → ℝ} {lam M : ℝ}
    (h : C.SocialCost G lL lS κ (Torts.socialCost c π H xA) (Torts.socialCost c π H xs)) (hP : Repaid C G lam lL lS)
 (hM : ∀ (s : C.State), C.lossOf G lL lS s ≤ M)
    (hcov : max (lam - 1) 0 * M < Torts.socialCost c π H xA - Torts.socialCost c π H xs) : ¬C.Justified lL :=
  bare% Migrate.CyberspaceW.standard_beats_liability_W

theorem DerivedRMXIITU.charge_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lam L : ℝ}
    (X : DerivedRMXII.ExternalityMP C G) [Nonempty C.State] {t : ℝ}
    (hP : Repaid C G lam (X.law t) (X.law (DerivedRMXII.tStar X.a X.h)))
    (hL : ∀ (s : C.State), C.lossOf G (X.law t) (X.law (DerivedRMXII.tStar X.a X.h)) s ≤ L)
    (hc : Migrate.AxiomsW.CoverW lam L ((t - DerivedRMXII.tStar X.a X.h) ^ 2 / 8)) : ¬C.Justified (X.law t) :=
  bare% Migrate.DerivedRMXIITUW.charge_not_justified_W

theorem DerivedRMXIITU.pigou_charge_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lam L : ℝ}
    (X : DerivedRMXII.ExternalityMP C G) [Nonempty C.State]
    (hP : Repaid C G lam (X.law X.h) (X.law (DerivedRMXII.tStar X.a X.h)))
    (hL : ∀ (s : C.State), C.lossOf G (X.law X.h) (X.law (DerivedRMXII.tStar X.a X.h)) s ≤ L)
    (hc : Migrate.AxiomsW.CoverW lam L ((X.a - X.h) ^ 2 / 8)) : ¬C.Justified (X.law X.h) :=
  bare% Migrate.DerivedRMXIITUW.pigou_charge_not_justified_W

theorem Employment.cartel_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {k0 : C.State → ℝ}
    {lam M : ℝ} [Nonempty C.State] {lU lB : C.Law} {a c p LU Lstar : ℝ} (hP : Repaid C G lam lU lB) (hlam : 1 ≤ lam)
    (hU : C.Surplus G k0 lU ((p - a) * LU - c * LU ^ 2 / 2))
    (hB : C.Surplus G k0 lB ((p - a) * Lstar - c * Lstar ^ 2 / 2))
    (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare lU s x ≤ C.welfare lB s x)
    (hM : ∀ (s : C.State), C.lossOf G lU lB s ≤ M)
    (hcov : (lam - 1) * M < (p - a) * Lstar - c * Lstar ^ 2 / 2 - ((p - a) * LU - c * LU ^ 2 / 2))
    : ¬C.Justified lU :=
  bare% Migrate.EmploymentW.cartel_not_justified_reach

theorem Employment.minimumWage_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {k0 : C.State → ℝ}
    {lam M : ℝ} [Nonempty C.State] {lF lW : C.Law} {a b c p Ls Ld : ℝ} (hP : Repaid C G lam lW lF) (hlam : 1 ≤ lam)
    (hW : C.Surplus G k0 lW ((p - a) * Ld - (b + c) * Ld ^ 2 / 2))
    (hF : C.Surplus G k0 lF ((p - a) * Ls - (b + c) * Ls ^ 2 / 2))
    (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare lW s x ≤ C.welfare lF s x)
    (hM : ∀ (s : C.State), C.lossOf G lW lF s ≤ M)
    (hcov : (lam - 1) * M < (p - a) * Ls - (b + c) * Ls ^ 2 / 2 - ((p - a) * Ld - (b + c) * Ld ^ 2 / 2))
    : ¬C.Justified lW :=
  bare% Migrate.EmploymentW.minimumWage_not_justified_reach

theorem Employment.monopsony_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {k0 : C.State → ℝ}
    {lam M : ℝ} [Nonempty C.State] {lM lW : C.Law} {a b p Lm LM : ℝ} (hP : Repaid C G lam lM lW) (hlam : 1 ≤ lam)
    (hMs : C.Surplus G k0 lM ((p - a) * LM - b * LM ^ 2 / 2)) (hW : C.Surplus G k0 lW ((p - a) * Lm - b * Lm ^ 2 / 2))
    (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare lM s x ≤ C.welfare lW s x)
    (hM : ∀ (s : C.State), C.lossOf G lM lW s ≤ M)
    (hcov : (lam - 1) * M < (p - a) * Lm - b * Lm ^ 2 / 2 - ((p - a) * LM - b * LM ^ 2 / 2)) : ¬C.Justified lM :=
  bare% Migrate.EmploymentW.monopsony_not_justified_reach

theorem Employment.nondisclosure_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {k0 : C.State → ℝ}
    {lam M : ℝ} [Nonempty C.State] {lN lD : C.Law} {X : Type*} {cs π : X → ℝ} {H x0 : ℝ} {x xs : X}
    (hP : Repaid C G lam lN lD) (hlam : 1 ≤ lam) (hN : C.Surplus G k0 lN (x0 - (cs x + π x * H)))
    (hDs : C.Surplus G k0 lD (x0 - (cs xs + π xs * H)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lD s b)
    (hM : ∀ (s : C.State), C.lossOf G lN lD s ≤ M) (hcov : (lam - 1) * M < cs x + π x * H - (cs xs + π xs * H))
    : ¬C.Justified lN :=
  bare% Migrate.EmploymentW.nondisclosure_not_justified_reach

theorem Employment.standard_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {k0 : C.State → ℝ}
    {lam M : ℝ} [Nonempty C.State] {lS lD : C.Law} {X : Type*} {ι : Type*} {E : Finset ι} {cs π : ι → X → ℝ}
    {H x0 : ℝ} {xbar : X} {xo : ι → X} (hP : Repaid C G lam lS lD) (hlam : 1 ≤ lam)
    (hS : C.Surplus G k0 lS (x0 - ∑ i ∈ E, (cs i xbar + π i xbar * H)))
    (hDs : C.Surplus G k0 lD (x0 - ∑ i ∈ E, (cs i (xo i) + π i (xo i) * H)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lS s b ≤ C.welfare lD s b)
    (hM : ∀ (s : C.State), C.lossOf G lS lD s ≤ M)
    (hcov : (lam - 1) * M < ∑ i ∈ E, (cs i xbar + π i xbar * H) - ∑ i ∈ E, (cs i (xo i) + π i (xo i) * H))
    : ¬C.Justified lS :=
  bare% Migrate.EmploymentW.standard_not_justified_reach

theorem Employment.unionBan_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {k0 : C.State → ℝ}
    {lam M : ℝ} [Nonempty C.State] {lB lU : C.Law} {a b p Lw LM : ℝ} (hP : Repaid C G lam lB lU) (hlam : 1 ≤ lam)
    (hB : C.Surplus G k0 lB ((p - a) * LM - b * LM ^ 2 / 2)) (hU : C.Surplus G k0 lU ((p - a) * Lw - b * Lw ^ 2 / 2))
    (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare lB s x ≤ C.welfare lU s x)
    (hM : ∀ (s : C.State), C.lossOf G lB lU s ≤ M)
    (hcov : (lam - 1) * M < (p - a) * Lw - b * Lw ^ 2 / 2 - ((p - a) * LM - b * LM ^ 2 / 2)) : ¬C.Justified lB :=
  bare% Migrate.EmploymentW.unionBan_not_justified_reach

theorem EqualityII.kindAccommodation_not_justified {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} {k0 : C.State → ℝ} {lK lR : C.Law} {ι : Type*} {I : Finset ι} {gain cost : ι → ℝ}
    {x0 lam M : ℝ} (kindOf : ι → Kind) (D : Kind → Bool) (hP : Repaid C G lam lK lR)
    (hK : C.Surplus G k0 lK (x0 + matchSurplus I (fun i ↦ gain i - cost i) 0 fun i ↦ D (kindOf i)))
    (hRs : C.Surplus G k0 lR (x0 + matchSurplus I (fun i ↦ gain i - cost i) 0 fun i ↦ decide (0 ≤ gain i - cost i)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lK s b ≤ C.welfare lR s b)
    (hM : ∀ (s : C.State), C.lossOf G lK lR s ≤ M)
    (hcov : max (lam - 1) 0 * M < (matchSurplus I (fun i ↦ gain i - cost i) 0 fun i ↦ decide (0 ≤ gain i
      - cost i)) - matchSurplus I (fun i ↦ gain i - cost i) 0 fun i ↦ D (kindOf i))
    : ¬C.Justified lK :=
  bare% Migrate.EqualityIIW.kindAccommodation_not_justified_W

theorem EqualityII.unconditionalDuty_not_justified {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} {k0 : C.State → ℝ} {lU lR : C.Law} {ι : Type*} {I : Finset ι} {gain cost : ι → ℝ}
    {x0 lam M : ℝ} (hP : Repaid C G lam lU lR)
    (hU : C.Surplus G k0 lU (x0 + matchSurplus I (fun i ↦ gain i - cost i) 0 fun _ ↦ true))
    (hRs : C.Surplus G k0 lR (x0 + matchSurplus I (fun i ↦ gain i - cost i) 0 fun i ↦ decide (0 ≤ gain i - cost i)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lU s b ≤ C.welfare lR s b)
    (hM : ∀ (s : C.State), C.lossOf G lU lR s ≤ M)
    (hcov : max (lam - 1) 0 * M < (matchSurplus I (fun i ↦ gain i - cost i) 0 fun i ↦ decide (0 ≤ gain i
      - cost i)) - matchSurplus I (fun i ↦ gain i - cost i) 0 fun _ ↦ true)
    : ¬C.Justified lU :=
  bare% Migrate.EqualityIIW.unconditionalDuty_not_justified_W

theorem Health.approval_rejected_of_deters {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lL lA : C.Law} {κ : C.State → ℝ} {c p₁ h k r e lag lam M : ℝ} (hP : Repaid C G lam lA lL)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lA s b ≤ C.welfare lL s b)
    (hL : ∀ (s : C.State), C.total G lL s = κ s - (c + p₁ * (h + k)))
    (hAp : ∀ (s : C.State), C.total G lA s = κ s - Health.costApprove c p₁ h r e lag)
    (hM : ∀ (s : C.State), C.lossOf G lA lL s ≤ M)
    (hcov : max (lam - 1) 0 * M < Health.costApprove c p₁ h r e lag - (c + p₁ * (h + k))) : ¬C.Justified lA :=
  bare% Migrate.HealthW.approval_rejected_of_deters_W

theorem Health.liability_rejected {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lL lA : C.Law}
    {κ : C.State → ℝ} {c p₀ p₁ h k r e lag lam M : ℝ} (hP : Repaid C G lam lL lA)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lL s b ≤ C.welfare lA s b)
    (hL : ∀ (s : C.State), C.total G lL s = κ s - p₀ * (h + k))
    (hAp : ∀ (s : C.State), C.total G lA s = κ s - Health.costApprove c p₁ h r e lag)
    (hM : ∀ (s : C.State), C.lossOf G lL lA s ≤ M)
    (hcov : max (lam - 1) 0 * M < p₀ * (h + k) - Health.costApprove c p₁ h r e lag) : ¬C.Justified lL :=
  bare% Migrate.HealthW.liability_rejected_W

theorem Health.omission_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lS lP : C.Law} {κ : C.State → ℝ} {ι : Type*} {U S : Finset ι} {g c : ι → ℝ} {k lam M : ℝ}
    (hP : Repaid C G lam lS lP)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lS s b ≤ C.welfare lP s b)
    (hlS : ∀ (s : C.State), C.total G lS s = κ s + ∑ j ∈ S, (g j - k * c j))
    (hlP : ∀ (s : C.State), C.total G lP s = κ s + ∑ j ∈ U with 0 ≤ g j - k * c j, (g j - k * c j))
    (hM : ∀ (s : C.State), C.lossOf G lS lP s ≤ M)
    (hcov : max (lam - 1) 0 * M < ∑ j ∈ U with 0 ≤ g j - k * c j, (g j - k * c j) - ∑ j ∈ S, (g j - k * c j))
    : ¬C.Justified lS :=
  bare% Migrate.HealthW.omission_not_justified_W

theorem IPII.funding_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {κ : C.State → ℝ} {lam M : ℝ}
    [Nonempty C.State] {lU lF : C.Law} {μ V c ex : ℝ} (hP : Repaid C G lam lU lF) (hlam : 1 ≤ lam)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lU s b ≤ C.welfare lF s b)
    (hU : ∀ (s : C.State), C.total G lU s = κ s + 0)
    (hF : ∀ (s : C.State), C.total G lF s = κ s + (μ * V - (1 + ex) * c))
    (hM : ∀ (s : C.State), C.lossOf G lU lF s ≤ M) (hcov : (lam - 1) * M < μ * V - (1 + ex) * c) : ¬C.Justified lU :=
  bare% Migrate.IPIIW.funding_not_justified_reach

theorem Insurance.noRequirement_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ}
    {lN lK : C.Law} {τ : ℝ} {L : C.State → ℝ} (hP : Repaid C G lam lN lK) (hlam : 1 ≤ lam)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lK s b)
    (hsure : ∀ (s : C.State), C.total G lK s = τ) (hL : ∀ (s : C.State), C.lossOf G lN lK s ≤ L s)
    (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ τ - C.total G lN s) (hstr : ∃ s, (lam - 1) * L s < τ - C.total G lN s)
    : ¬C.Justified lN :=
  bare% Migrate.InsuranceW.noRequirement_not_justified_reach

theorem Intermediaries.blocking_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lB lN : C.Law} {x Δ e lam M : ℝ} (hP : Repaid C G lam lB lN)
    (hB : C.Surplus G k0 lB (x - Δ)) (hNS : C.Surplus G k0 lN (x - e))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lB s b ≤ C.welfare lN s b)
    (hM : ∀ (s : C.State), C.lossOf G lB lN s ≤ M) (hcov : max (lam - 1) 0 * M < Δ - e) : ¬C.Justified lB :=
  bare% Migrate.IntermediariesW.blocking_not_justified_W

theorem Intermediaries.lottery_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lL lA : C.Law} {x mean vmax e lam M : ℝ} (hP : Repaid C G lam lL lA)
    (hLS : C.Surplus G k0 lL (x + mean)) (hAS : C.Surplus G k0 lA (x + (vmax - e)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lL s b ≤ C.welfare lA s b)
    (hM : ∀ (s : C.State), C.lossOf G lL lA s ≤ M) (hcov : max (lam - 1) 0 * M < vmax - e - mean) : ¬C.Justified lL :=
  bare% Migrate.IntermediariesW.lottery_not_justified_W

theorem Intermediaries.mustcarry_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lMC lF : C.Law} {x u L lam M : ℝ} (hP : Repaid C G lam lMC lF)
    (hMC : C.Surplus G k0 lMC (x - u)) (hFS : C.Surplus G k0 lF (x - L))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lMC s b ≤ C.welfare lF s b)
    (hM : ∀ (s : C.State), C.lossOf G lMC lF s ≤ M) (hcov : max (lam - 1) 0 * M < u - L) : ¬C.Justified lMC :=
  bare% Migrate.IntermediariesW.mustcarry_not_justified_W

theorem Intermediaries.priority_ban_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lBan lP : C.Law} {x n c₁ c₂ e lam M : ℝ} (hP : Repaid C G lam lBan lP)
    (hBan : C.Surplus G k0 lBan (x - n * Intermediaries.fifoCost c₁ c₂))
    (hPS : C.Surplus G k0 lP (x - (n * Intermediaries.prioCost c₁ c₂ + e)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lBan s b ≤ C.welfare lP s b)
    (hM : ∀ (s : C.State), C.lossOf G lBan lP s ≤ M) (hcov : max (lam - 1) 0 * M < n * ((c₁ - c₂) / 2) - e)
    : ¬C.Justified lBan :=
  bare% Migrate.IntermediariesW.priority_ban_not_justified_W

theorem Intermediaries.priority_without_floor_not_justified {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} {k0 : C.State → ℝ} {lU lBan : C.Law} {x n c₁ c₂ D lam M : ℝ} (hP : Repaid C G lam lU lBan)
 (hU : C.Surplus G k0 lU (x - (n * Intermediaries.prioCost c₁ c₂ + D)))
    (hBan : C.Surplus G k0 lBan (x - n * Intermediaries.fifoCost c₁ c₂))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lU s b ≤ C.welfare lBan s b)
    (hM : ∀ (s : C.State), C.lossOf G lU lBan s ≤ M) (hcov : max (lam - 1) 0 * M < D - n * ((c₁ - c₂) / 2))
    : ¬C.Justified lU :=
  bare% Migrate.IntermediariesW.priority_without_floor_not_justified_W

theorem MarketFailures.ban_not_justified_of_harmless {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} {k0 : C.State → ℝ} {lBan lScoped : C.Law} {x e lam L : ℝ} (hP : Repaid C G lam lBan lScoped)
 (hB : C.Surplus G k0 lBan (x - e)) (hSc : C.Surplus G k0 lScoped x)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lBan s b ≤ C.welfare lScoped s b)
    (hL : ∀ (s : C.State), C.lossOf G lBan lScoped s ≤ L) (hc : Migrate.AxiomsW.CoverW lam L e) : ¬C.Justified lBan :=
  bare% Migrate.MarketFailuresW.ban_not_justified_of_harmless_W

theorem MarketFailures.rule_required {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lFree lRule : C.Law} {x D e lam L : ℝ} (hP : Repaid C G lam lFree lRule)
    (hF : C.Surplus G k0 lFree (x - D)) (hRu : C.Surplus G k0 lRule (x - e))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lFree s b ≤ C.welfare lRule s b)
    (hL : ∀ (s : C.State), C.lossOf G lFree lRule s ≤ L) (hc : Migrate.AxiomsW.CoverW lam L (D - e))
    : ¬C.Justified lFree :=
  bare% Migrate.MarketFailuresW.rule_required_W

theorem MarketFailuresTU.ban_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lam L : ℝ}
    [Nonempty C.State] {lb lp : C.Law} {π H : ℝ → ℝ} {κ qs : ℝ} (hP : Repaid C G lam lb lp)
    (hban : ∀ (s : C.State), C.total G lb s = π 0 - H 0 + κ)
    (hpig : ∀ (s : C.State), C.total G lp s = π qs - H qs + κ)
    (hout : ∀ (s : C.State), ∀ c ∉ G, C.welfare lb s c ≤ C.welfare lp s c)
    (hL : ∀ (s : C.State), C.lossOf G lb lp s ≤ L) (hc : Migrate.AxiomsW.CoverW lam L (π qs - H qs - (π 0 - H 0)))
    : ¬C.Justified lb :=
  bare% Migrate.MarketFailuresTUW.ban_not_justified_W

theorem MarketFailuresTU.monopoly_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lam L : ℝ}
    [Nonempty C.State] {lm lr : C.Law} {U K : ℝ → ℝ} {qM qE κ : ℝ} (hP : Repaid C G lam lm lr)
    (hmon : ∀ (s : C.State), C.total G lm s = U qM - K qM + κ)
    (hreg : ∀ (s : C.State), C.total G lr s = U qE - K qE + κ)
    (hout : ∀ (s : C.State), ∀ c ∉ G, C.welfare lm s c ≤ C.welfare lr s c)
    (hL : ∀ (s : C.State), C.lossOf G lm lr s ≤ L) (hc : Migrate.AxiomsW.CoverW lam L (U qE - K qE - (U qM - K qM)))
    : ¬C.Justified lm :=
  bare% Migrate.MarketFailuresTUW.monopoly_not_justified_W

theorem MarketFailuresTU.nondisclosure_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lam L : ℝ}
    [Nonempty C.State] {ln ld : C.Law} {lg sG bG bB sB N κ : ℝ} (hP : Repaid C G lam ln ld)
    (hno : ∀ (s : C.State), C.total G ln s = N * ((1 - lg) * (bB - sB)) + κ)
    (hdis : ∀ (s : C.State), C.total G ld s = N * (lg * (bG - sG) + (1 - lg) * (bB - sB)) + κ)
    (hout : ∀ (s : C.State), ∀ c ∉ G, C.welfare ln s c ≤ C.welfare ld s c)
    (hL : ∀ (s : C.State), C.lossOf G ln ld s ≤ L) (hc : Migrate.AxiomsW.CoverW lam L (N * (lg * (bG - sG))))
    : ¬C.Justified ln :=
  bare% Migrate.MarketFailuresTUW.nondisclosure_not_justified_W

theorem MarketFailuresTU.voluntary_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lam L : ℝ}
    [Nonempty C.State] {lv lc : C.Law} {v : ℝ → ℝ} {n GN GS κ : ℝ} (hP : Repaid C G lam lv lc)
    (hvol : ∀ (s : C.State), C.total G lv s = n * v GN - GN + κ)
    (hcomp : ∀ (s : C.State), C.total G lc s = n * v GS - GS + κ)
    (hout : ∀ (s : C.State), ∀ c ∉ G, C.welfare lv s c ≤ C.welfare lc s c)
    (hL : ∀ (s : C.State), C.lossOf G lv lc s ≤ L)
    (hc : Migrate.AxiomsW.CoverW lam L (n * v GS - GS - (n * v GN - GN))) : ¬C.Justified lv :=
  bare% Migrate.MarketFailuresTUW.voluntary_not_justified_W

theorem MarketGapsIII.selfpref_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lFree lRule : C.Law} {v₀ k₀ v₁ k₁ e lam M : ℝ} (hP : Repaid C G lam lFree lRule)
 (hF : C.Surplus G k0 lFree (v₀ - k₀)) (hRu : C.Surplus G k0 lRule (v₁ - k₁ - e))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lFree s b ≤ C.welfare lRule s b)
    (hM : ∀ (s : C.State), C.lossOf G lFree lRule s ≤ M) (hcov : max (lam - 1) 0 * M < v₁ - k₁ - e - (v₀ - k₀))
    : ¬C.Justified lFree :=
  bare% Migrate.MarketGapsIIIW.selfpref_not_justified_W

theorem NydMxiMarkets.charge_not_justified {W : World} {C : Contract W} {G : Finset W.Being}
    (X : NydMxiMarkets.ExternalityMPG C G) [Nonempty C.State] {qs ts : ℝ} (hmax : ∀ (q : ℝ), q ≠ qs → X.S q < X.S qs)
    (hts : X.resp ts = qs) {t : ℝ} (hP : Repaid C G 1 (X.law t) (X.law ts)) (ht : X.resp t ≠ qs)
    : ¬C.Justified (X.law t) :=
  bare% NydMxiMarkets.charge_not_justified

theorem NydMxiMarkets.harm_charge_not_justified {W : World} {C : Contract W} {G : Finset W.Being}
    (X : NydMxiMarkets.ExternalityMPG C G) [Nonempty C.State] {qs ts h : ℝ} (hP : Repaid C G 1 (X.law h) (X.law ts))
    (hmax : ∀ (q : ℝ), q ≠ qs → X.S q < X.S qs) (hts : X.resp ts = qs) (hh : X.resp h ≠ qs)
    : ¬C.Justified (X.law h) :=
  bare% NydMxiMarkets.harm_charge_not_justified

theorem NydMxiMarkets.package_not_justified {T : Type*} {W : World} {C : Contract W} {G : Finset W.Being}
    (law : Finset T → C.Law) (B : Finset T → ℝ) (c : T → ℝ) (θ : ℝ) (κ : C.State → ℝ)
    (htot : ∀ (P : Finset T) (s : C.State), C.total G (law P) s = NydMxiMarkets.net B c θ P + κ s)
    (hout : ∀ (P P' : Finset T) (s : C.State), ∀ b ∉ G, C.welfare (law P) s b = C.welfare (law P') s b)
    [Nonempty C.State] {P P' : Finset T} (hP : Repaid C G 1 (law P) (law P'))
    (hlt : NydMxiMarkets.net B c θ P < NydMxiMarkets.net B c θ P') : ¬C.Justified (law P) :=
  bare% NydMxiMarkets.package_not_justified

theorem QuickWins.one_verifier_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {l1 l2 : C.Law} {κ : C.State → ℝ} {π H c p e j lam L : ℝ} (hP : Repaid C G lam l1 l2)
    (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare l1 s x ≤ C.welfare l2 s x)
    (h1 : ∀ (s : C.State), C.total G l1 s = κ s + -(π * QuickWins.missChance p e * H))
    (h2 : ∀ (s : C.State), C.total G l2 s = κ s + (-c - π * QuickWins.missChance p j * H))
    (hL : ∀ (s : C.State), C.lossOf G l1 l2 s ≤ L)
    (hc : Migrate.AxiomsW.CoverW lam L (-c - π * QuickWins.missChance p j * H - -(π * QuickWins.missChance p e * H)))
    : ¬C.Justified l1 :=
  bare% Migrate.QuickWinsW.one_verifier_not_justified_W

theorem QuickWins.two_verifiers_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {l1 l2 : C.Law} {κ : C.State → ℝ} {π H c p e j lam L : ℝ} (hP : Repaid C G lam l2 l1)
    (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare l2 s x ≤ C.welfare l1 s x)
    (h1 : ∀ (s : C.State), C.total G l1 s = κ s + -(π * QuickWins.missChance p e * H))
    (h2 : ∀ (s : C.State), C.total G l2 s = κ s + (-c - π * QuickWins.missChance p j * H))
    (hL : ∀ (s : C.State), C.lossOf G l2 l1 s ≤ L)
    (hc : Migrate.AxiomsW.CoverW lam L (-(π * QuickWins.missChance p e * H) - (-c
      - π * QuickWins.missChance p j * H)))
    : ¬C.Justified l2 :=
  bare% Migrate.QuickWinsW.two_verifiers_not_justified_W

theorem Resources.freeWater_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {κ : C.State → ℝ} {lF lC : C.Law} {N p lam M : ℝ} (hP : Repaid C G lam lF lC)
    (hF : ∀ (s : C.State), C.total G lF s = κ s + -(N * (p ^ 2 / 2)))
    (hCt : ∀ (s : C.State), C.total G lC s = κ s + 0)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lF s b ≤ C.welfare lC s b)
    (hM : ∀ (s : C.State), C.lossOf G lF lC s ≤ M) (hcov : max (lam - 1) 0 * M < N * (p ^ 2 / 2)) : ¬C.Justified lF :=
  bare% Migrate.ResourcesW.freeWater_not_justified_W

theorem Resources.missingMoney_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {κ : C.State → ℝ} {lCap lS : C.Law} {Vm e lam M : ℝ} (hP : Repaid C G lam lCap lS)
    (hCap : ∀ (s : C.State), C.total G lCap s = κ s + -Vm) (hSt : ∀ (s : C.State), C.total G lS s = κ s + -e)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lCap s b ≤ C.welfare lS s b)
    (hM : ∀ (s : C.State), C.lossOf G lCap lS s ≤ M) (hcov : max (lam - 1) 0 * M < Vm - e) : ¬C.Justified lCap :=
  bare% Migrate.ResourcesW.missingMoney_not_justified_W

theorem Resources.priceSupport_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {κ : C.State → ℝ} {lS lD : C.Law} {N P p₀ lam M : ℝ} (hP : Repaid C G lam lS lD)
    (hS : ∀ (s : C.State), C.total G lS s = κ s + -(N * ((P - p₀) ^ 2 / 2)))
    (hDt : ∀ (s : C.State), C.total G lD s = κ s + 0)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lS s b ≤ C.welfare lD s b)
    (hM : ∀ (s : C.State), C.lossOf G lS lD s ≤ M) (hcov : max (lam - 1) 0 * M < N * ((P - p₀) ^ 2 / 2))
    : ¬C.Justified lS :=
  bare% Migrate.ResourcesW.priceSupport_not_justified_W

theorem Resources.zonal_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {κ : C.State → ℝ} {lZ lN : C.Law} {Lz e lam M : ℝ} (hP : Repaid C G lam lZ lN)
    (hZ : ∀ (s : C.State), C.total G lZ s = κ s + -Lz) (hNt : ∀ (s : C.State), C.total G lN s = κ s + -e)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lZ s b ≤ C.welfare lN s b)
    (hM : ∀ (s : C.State), C.lossOf G lZ lN s ≤ M) (hcov : max (lam - 1) 0 * M < Lz - e) : ¬C.Justified lZ :=
  bare% Migrate.ResourcesW.zonal_not_justified_W

theorem Securities.merit_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι}
    {base : C.State → ℝ} {lam : ℝ} {lM lD : C.Law} {v : C.State → ι → ℝ} {A : Finset ι}
    (hM : C.Alloc G lM I base v fun s i ↦ i ∈ A ∧ 0 < v s i) (hD : C.Alloc G lD I base v fun s i ↦ 0 < v s i)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lM s b ≤ C.welfare lD s b) (hP : Repaid C G lam lM lD)

    (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lM lD s ≤ ∑ i ∈ I, gated (0 < v s i) (v s i)
      - ∑ i ∈ I, gated (i ∈ A ∧ 0 < v s i) (v s i))
    (hgt : ∃ s, (lam - 1) * C.lossOf G lM lD s < ∑ i ∈ I, gated (0 < v s i) (v s i)
      - ∑ i ∈ I, gated (i ∈ A ∧ 0 < v s i) (v s i))
    : ¬C.Justified lM :=
  bare% Migrate.SecuritiesW.merit_not_justified_W

theorem Securities.voluntary_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {ln ld : C.Law}
    {lam sG bG bB sB N κ lf M : ℝ} [Nonempty C.State] (hP : Repaid C G lf ln ld)
    (hno : ∀ (s : C.State), C.total G ln s = N * ((1 - lam) * (bB - sB)) + κ)
    (hdis : ∀ (s : C.State), C.total G ld s = N * (lam * (bG - sG) + (1 - lam) * (bB - sB)) + κ)
    (hout : ∀ (s : C.State), ∀ c ∉ G, C.welfare ln s c ≤ C.welfare ld s c)
    (hM : ∀ (s : C.State), C.lossOf G ln ld s ≤ M) (hcov : max (lf - 1) 0 * M < N * (lam * (bG - sG)))
    : ¬C.Justified ln :=
  bare% Migrate.SecuritiesW.voluntary_not_justified_W

theorem SecuritiesII.blanket_mandate_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*}
    {I : Finset ι} {base : C.State → ℝ} {lam : ℝ} {lB lM : C.Law} {v : C.State → ι → ℝ}
    (hB : C.Alloc G lB I base v fun _ _ ↦ True) (hM : C.Alloc G lM I base v fun s i ↦ 0 < v s i)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lB s b ≤ C.welfare lM s b) (hP : Repaid C G lam lB lM)

    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lB lM s ≤ ∑ i ∈ I, gated (0 < v s i) (v s i)
      - ∑ i ∈ I, gated True (v s i))
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lB lM s < ∑ i ∈ I, gated (0 < v s i) (v s i)
      - ∑ i ∈ I, gated True (v s i))
    : ¬C.Justified lB :=
  bare% Migrate.SecuritiesIIW.blanket_mandate_not_justified_W

theorem SecuritiesII.captured_audit_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*}
    {I : Finset ι} {base : C.State → ℝ} {lam : ℝ} {lK lI : C.Law} {v : C.State → ι → ℝ}
    {Made Missed : C.State → ι → Prop} (hK : C.Alloc G lK I base v fun s i ↦ Made s i)
    (hI : C.Alloc G lI I base v fun s i ↦ Made s i ∧ Missed s i)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lK s b ≤ C.welfare lI s b) (hP : Repaid C G lam lK lI)

    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lK lI s ≤ ∑ i ∈ I, gated (Made s i ∧ Missed s i) (v s i)
      - ∑ i ∈ I, gated (Made s i) (v s i))
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lK lI s < ∑ i ∈ I, gated (Made s i ∧ Missed s i) (v s i)
      - ∑ i ∈ I, gated (Made s i) (v s i))
    : ¬C.Justified lK :=
  bare% Migrate.SecuritiesIIW.captured_audit_not_justified_W

theorem SecuritiesII.circular_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ}
    {lX lE : C.Law} {L : C.State → ℝ} (h : C.Burns G lX lE L) (hP : Repaid C G lam lX lE)
    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lX lE s ≤ L s)
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lX lE s < L s) : ¬C.Justified lX :=
  bare% Migrate.SecuritiesIIW.circular_not_justified_W

theorem SecuritiesII.proxy_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*}
    {I : Finset ι} {base : C.State → ℝ} {lam : ℝ} {lP lT : C.Law} {v : C.State → ι → ℝ} {Rich Able : ι → Prop}
    (hP : C.Alloc G lP I base v fun _ i ↦ Rich i) (hTt : C.Alloc G lT I base v fun _ i ↦ Able i)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lT s b) (hP1 : Repaid C G lam lP lT)

    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lP lT s ≤ ∑ i ∈ I, gated (Able i) (v s i)
      - ∑ i ∈ I, gated (Rich i) (v s i))
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lP lT s < ∑ i ∈ I, gated (Able i) (v s i)
      - ∑ i ∈ I, gated (Rich i) (v s i))
    : ¬C.Justified lP :=
  bare% Migrate.SecuritiesIIW.proxy_not_justified_W

theorem SecuritiesII.race_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ} {lC lB : C.Law}
    {L : C.State → ℝ} (h : C.Burns G lC lB L) (hP : Repaid C G lam lC lB)
    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lC lB s ≤ L s)
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lC lB s < L s) : ¬C.Justified lC :=
  bare% Migrate.SecuritiesIIW.race_not_justified_W

theorem SecuritiesII.voluntary_clearing_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*}
    {I : Finset ι} {base : C.State → ℝ} {lam : ℝ} {lV lM : C.Law} {priv ext cost : C.State → ι → ℝ}
    (hV : C.Alloc G lV I base (fun s i ↦ priv s i + ext s i - cost s i) fun s i ↦ cost s i < priv s i)
    (hM : C.Alloc G lM I base (fun s i ↦ priv s i + ext s i - cost s i) fun s i ↦ 0 < priv s i + ext s i - cost s i)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lV s b ≤ C.welfare lM s b) (hP : Repaid C G lam lV lM)

    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lV lM s ≤ ∑ i ∈ I, gated (0 < priv s i + ext s i
      - cost s i) (priv s i + ext s i - cost s i) - ∑ i ∈ I, gated (cost s i < priv s i) (priv s i + ext s i
      - cost s i))
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lV lM s < ∑ i ∈ I, gated (0 < priv s i + ext s i
      - cost s i) (priv s i + ext s i - cost s i) - ∑ i ∈ I, gated (cost s i < priv s i) (priv s i + ext s i
      - cost s i))
    : ¬C.Justified lV :=
  bare% Migrate.SecuritiesIIW.voluntary_clearing_not_justified_W

theorem SocialInsurance.samaritan_mandate {W : World} {C : Contract W} {G : Finset W.Being} {lN lM : C.Law}
    {c : W.Being → ℝ} (hP : PaidSure C G lM c) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lM s b)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lN s b ≤ C.mass * c b)
    (hlt : ∃ b0 ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lN s b0 < C.mass * c b0) : ¬C.Justified lN :=
  bare% Migrate.SocialInsuranceW.samaritan_mandate_W

theorem SocialInsurance.useTax_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lX lG : C.Law} {x0 a t lam M : ℝ} (hP : Repaid C G lam lX lG)
    (hX : C.Surplus G k0 lX (x0 + SocialInsurance.techSurplus a (a - t)))
    (hG : C.Surplus G k0 lG (x0 + SocialInsurance.techSurplus a a))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lG s b)
    (hM : ∀ (s : C.State), C.lossOf G lX lG s ≤ M)
    (hcov : max (lam - 1) 0 * M < SocialInsurance.techSurplus a a - SocialInsurance.techSurplus a (a - t))
    : ¬C.Justified lX :=
  bare% Migrate.SocialInsuranceW.useTax_not_justified_W

theorem StatusLifts.no_liability_rejected {W : World} {C : Contract W} {X : Type*} [Nonempty C.State]
    [LinearOrder X] [OrderBot X] {c π : X → ℝ} {H : ℝ} {x xs : X} (hc : StrictMono c)
    (hpays : ∃ y, Torts.socialCost c π H y < Torts.socialCost c π H ⊥) (hx : Minimizes c x)
    (hs : Torts.EfficientCare c π H xs) {G : Finset W.Being} {lN lL : C.Law} {κ : C.State → ℝ}
    (h : C.SocialCost G lN lL κ (Torts.socialCost c π H x) (Torts.socialCost c π H xs)) (hP : Repaid C G 1 lN lL)
    : ¬C.Justified lN :=
  bare% StatusLifts.no_liability_rejected_bt

theorem Transitions.permanent_grandfathering_not_justified {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} {lam L : ℝ} {lP lE : C.Law} (hP : Repaid C G lam lP lE) {κ : C.State → ℝ}
    {P : Finset ℕ} {h : ℝ} {c : ℕ → ℝ} (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lE s b)
    (hP2 : ∀ (s : C.State), C.total G lP s = κ s - Transitions.gfCost P P h c)
    (hE : ∀ (s : C.State), C.total G lE s = κ s - Transitions.gfCost P (Transitions.effSet P h c) h c)
    (hL : ∀ (s : C.State), C.lossOf G lP lE s ≤ L)
    (hc : Migrate.AxiomsW.CoverW lam L (Transitions.gfCost P P h c
      - Transitions.gfCost P (Transitions.effSet P h c) h c))
    : ¬C.Justified lP :=
  bare% Migrate.TransitionsW.permanent_grandfathering_not_justified_W

theorem Utilities.costAccess_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lCost lEcpr : C.Law} {x cE cI qE e lam L : ℝ} (hP : Repaid C G lam lCost lEcpr)
 (hC : C.Surplus G k0 lCost (x - (cE - cI) * qE)) (hEc : C.Surplus G k0 lEcpr (x - e))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lCost s b ≤ C.welfare lEcpr s b)
    (hL : ∀ (s : C.State), C.lossOf G lCost lEcpr s ≤ L) (hc : Migrate.AxiomsW.CoverW lam L ((cE - cI) * qE - e))
    : ¬C.Justified lCost :=
  bare% Migrate.UtilitiesW.costAccess_not_justified_W

theorem Utilities.crossSubsidy_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lX lD : C.Law} {x Dx k S e lam L : ℝ} (hP : Repaid C G lam lX lD)
    (hXs : C.Surplus G k0 lX (x - Dx)) (hDs : C.Surplus G k0 lD (x - (k * S + e)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lD s b)
    (hL : ∀ (s : C.State), C.lossOf G lX lD s ≤ L) (hc : Migrate.AxiomsW.CoverW lam L (Dx - (k * S + e)))
    : ¬C.Justified lX :=
  bare% Migrate.UtilitiesW.crossSubsidy_not_justified_W

theorem Utilities.ror_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lRor lCap : C.Law} {x Wst e lam L : ℝ} (hP : Repaid C G lam lRor lCap)
    (hR : C.Surplus G k0 lRor (x - Wst)) (hCp : C.Surplus G k0 lCap (x - e))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lRor s b ≤ C.welfare lCap s b)
    (hL : ∀ (s : C.State), C.lossOf G lRor lCap s ≤ L) (hc : Migrate.AxiomsW.CoverW lam L (Wst - e))
    : ¬C.Justified lRor :=
  bare% Migrate.UtilitiesW.ror_not_justified_W

theorem Utilities.uniform_markup_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lU lR : C.Law} {x Du Dr e lam L : ℝ} (hP : Repaid C G lam lU lR)
    (hUs : C.Surplus G k0 lU (x - Du)) (hRs : C.Surplus G k0 lR (x - Dr - e))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lU s b ≤ C.welfare lR s b)
    (hL : ∀ (s : C.State), C.lossOf G lU lR s ≤ L) (hc : Migrate.AxiomsW.CoverW lam L (Du - Dr - e))
    : ¬C.Justified lU :=
  bare% Migrate.UtilitiesW.uniform_markup_not_justified_W

end Lex.BareTransfers
