import Lex.BareTransfersTool
import Lex.CivilGaps
import Lex.Clauses.Qual.Civil_1
import Lex.Cyberspace
import Lex.DerivedCivil
import Lex.DerivedCivilII
import Lex.Migrate.AssociationsW
import Lex.Migrate.CivilGapsIIW
import Lex.Migrate.CommercialFinanceW
import Lex.Migrate.ContractsIIW
import Lex.Migrate.ContractsW
import Lex.Migrate.CorporationsIIIW
import Lex.Migrate.CorporationsIIW
import Lex.Migrate.CulturalPropertyW
import Lex.Migrate.CyberspaceExclusionW
import Lex.Migrate.EmploymentW
import Lex.Migrate.FamilyW
import Lex.Migrate.IPIIW
import Lex.Migrate.IPW
import Lex.Migrate.InsolvencyW
import Lex.Migrate.InsuranceW
import Lex.Migrate.IntermediariesW
import Lex.Migrate.LitigationW
import Lex.Migrate.ObligationsW
import Lex.Migrate.PropertyIIW
import Lex.Migrate.PropertyW
import Lex.Migrate.QuickWinsW
import Lex.Migrate.ResourcesW
import Lex.Migrate.SecuritiesW
import Lex.Migrate.SocialInsuranceW
import Lex.Migrate.SuccessionW
import Lex.Migrate.TransportW
import Lex.NYDCivilContracts
import Lex.ResidueCivil

namespace Lex.BareTransfers

open Finset Lex.Contract

theorem Associations.duty_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lN lD : C.Law} {g V e x0 lam M : ℝ} (hP : Repaid C G lam lD lN)
    (hN : C.Surplus G k0 lN x0) (hD : C.Surplus G k0 lD (x0 + (min V e - g)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lD s b ≤ C.welfare lN s b)
    (hM : ∀ (s : C.State), C.lossOf G lD lN s ≤ M) (hcov : max (lam - 1) 0 * M < g - min V e) : ¬C.Justified lD :=
  bare% Migrate.AssociationsW.duty_not_justified_W

theorem Associations.forcedAdmission_not_justified {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} {k0 : C.State → ℝ} {lA lE : C.Law} {v c n x0 lam M : ℝ} (hP : Repaid C G lam lA lE)
 (hA : C.Surplus G k0 lA (x0 + Associations.entrySurplus v c n)) (hE : C.Surplus G k0 lE x0)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lA s b ≤ C.welfare lE s b)
    (hM : ∀ (s : C.State), C.lossOf G lA lE s ≤ M) (hcov : max (lam - 1) 0 * M < -Associations.entrySurplus v c n)
    : ¬C.Justified lA :=
  bare% Migrate.AssociationsW.forcedAdmission_not_justified_W

theorem Associations.noDuty_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lN lD : C.Law} {g V e x0 lam M : ℝ} (hP : Repaid C G lam lN lD)
    (hN : C.Surplus G k0 lN x0) (hD : C.Surplus G k0 lD (x0 + (min V e - g)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lD s b)
    (hM : ∀ (s : C.State), C.lossOf G lN lD s ≤ M) (hcov : max (lam - 1) 0 * M < min V e - g) : ¬C.Justified lN :=
  bare% Migrate.AssociationsW.noDuty_not_justified_W

theorem Associations.noReview_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lD lR : C.Law} {q r L e h x0 lam M : ℝ} (hP : Repaid C G lam lD lR)
    (hD : C.Surplus G k0 lD (x0 - Courts.noReview q L e)) (hR : C.Surplus G k0 lR (x0 - Courts.withReview q r L e h))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lD s b ≤ C.welfare lR s b)
    (hM : ∀ (s : C.State), C.lossOf G lD lR s ≤ M) (hcov : max (lam - 1) 0 * M < q * r * min L e - h)
    : ¬C.Justified lD :=
  bare% Migrate.AssociationsW.noReview_not_justified_W

theorem Associations.nonuniform_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lQ lC : C.Law} {Δ x0 lam M : ℝ} (hP : Repaid C G lam lQ lC)
    (hQ : C.Surplus G k0 lQ (x0 + Δ)) (hC : C.Surplus G k0 lC x0)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lQ s b ≤ C.welfare lC s b)
    (hM : ∀ (s : C.State), C.lossOf G lQ lC s ≤ M) (hcov : max (lam - 1) 0 * M < -Δ) : ¬C.Justified lQ :=
  bare% Migrate.AssociationsW.nonuniform_not_justified_W

theorem Associations.review_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lD lR : C.Law} {q r L e h x0 lam M : ℝ} (hP : Repaid C G lam lR lD)
    (hD : C.Surplus G k0 lD (x0 - Courts.noReview q L e)) (hR : C.Surplus G k0 lR (x0 - Courts.withReview q r L e h))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lR s b ≤ C.welfare lD s b)
    (hM : ∀ (s : C.State), C.lossOf G lR lD s ≤ M) (hcov : max (lam - 1) 0 * M < h - q * r * min L e)
    : ¬C.Justified lR :=
  bare% Migrate.AssociationsW.review_not_justified_W

theorem Associations.summaryExpulsion_not_justified {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} {k0 : C.State → ℝ} {lS lH : C.Law} {e₀ e₁ V h x0 lam M : ℝ} (hP : Repaid C G lam lS lH)
 (hS : C.Surplus G k0 lS (x0 - e₀ * V)) (hH : C.Surplus G k0 lH (x0 - (e₁ * V + h)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lS s b ≤ C.welfare lH s b)
    (hM : ∀ (s : C.State), C.lossOf G lS lH s ≤ M) (hcov : max (lam - 1) 0 * M < (e₀ - e₁) * V - h)
    : ¬C.Justified lS :=
  bare% Migrate.AssociationsW.summaryExpulsion_not_justified_W

theorem Associations.vetoByStake_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lV lC : C.Law} {E k x0 lam M : ℝ} (hP : Repaid C G lam lV lC)
    (hV : C.Surplus G k0 lV x0) (hC : C.Surplus G k0 lC (x0 + (E - k)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lV s b ≤ C.welfare lC s b)
    (hM : ∀ (s : C.State), C.lossOf G lV lC s ≤ M) (hcov : max (lam - 1) 0 * M < E - k) : ¬C.Justified lV :=
  bare% Migrate.AssociationsW.vetoByStake_not_justified_W

theorem CivilGaps.HoursCap.not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lf lc : C.Law}
    {b : W.Being} {lvl : C.Action → ℝ} {π H : ℝ → ℝ} {κ qs : ℝ} (hC : CivilGaps.HoursCap C G lf lc b lvl π H κ qs)
    (hP : Repaid C G 1 lf lc) : ¬C.Justified lf :=
  bare% CivilGaps.HoursCap.not_justified

theorem CivilGapsII.lossier_rule_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lX lY : C.Law} {κ : C.State → ℝ} {LX LY lam L : ℝ} (hP : Repaid C G lam lX lY)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lY s b)
    (hX : ∀ (s : C.State), C.total G lX s = κ s + -LX) (hY : ∀ (s : C.State), C.total G lY s = κ s + -LY)
    (hL : ∀ (s : C.State), C.lossOf G lX lY s ≤ L) (hc : Migrate.AxiomsW.CoverW lam L (LX - LY)) : ¬C.Justified lX :=
  bare% Migrate.CivilGapsIIW.lossier_rule_not_justified_W

theorem Clauses.Qual.Civil.V196_1_gap {W : World} {C : Contract W} [Nonempty C.State] {lS lH : C.Law}
    (hP : MadeWhole C lH lS) : ¬C.Justified lH :=
  bare% Clauses.Qual.Civil.V196_1_gap

theorem Clauses.Qual.Civil.V197_1_converse {W : World} {C : Contract W} [Nonempty C.State] {lD lR : C.Law}
    (hP : MadeWhole C lR lD) : ¬C.Justified lR :=
  bare% Clauses.Qual.Civil.V197_1_converse

theorem CommercialFinance.hiddenLien_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ}
    {lS lN : C.Law} {κ L : C.State → ℝ} (h : C.Costlier G lS lN κ) (hP : Repaid C G lam lS lN) (hlam : 1 ≤ lam)
    (hL : ∀ (s : C.State), C.lossOf G lS lN s ≤ L s) (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ κ s)
    (hstr : ∃ s, (lam - 1) * L s < κ s) : ¬C.Justified lS :=
  bare% Migrate.CommercialFinanceW.hiddenLien_not_justified_reach

theorem CommercialFinance.uptier_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ}
    {lD lA : C.Law} {κ L : C.State → ℝ} (h : C.Costlier G lD lA κ) (hP : Repaid C G lam lD lA) (hlam : 1 ≤ lam)
    (hL : ∀ (s : C.State), C.lossOf G lD lA s ≤ L s) (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ κ s)
    (hstr : ∃ s, (lam - 1) * L s < κ s) : ¬C.Justified lD :=
  bare% Migrate.CommercialFinanceW.uptier_not_justified_reach

theorem Contracts.justified_remedy_efficient {W : World} {C : Contract W} [DecidableEq W.Being] {lX lE : C.Law}
    {bu se : W.Being} {lam : ℝ} (hj : C.Justified lX) (hP : Repaid C {bu, se} lam lX lE)
    (hbs : bu ≠ se) (hrest : ∀ (s : C.State) (b : W.Being), b ≠ bu → b ≠ se → C.welfare lX s b ≤ C.welfare lE s b)
    : ¬((∀ (s : C.State), (lam - 1) * C.lossOf {bu, se} lX lE s ≤ C.welfare lE s bu + C.welfare lE s se
      - (C.welfare lX s bu + C.welfare lX s se)) ∧ ∃ s, (lam - 1) * C.lossOf {bu, se} lX lE s < C.welfare lE s bu
      + C.welfare lE s se - (C.welfare lX s bu + C.welfare lX s se)) :=
  bare% Migrate.ContractsW.justified_remedy_efficient_W

theorem ContractsII.superiorRiskBearer {W : World} {C : Contract W} {G : Finset W.Being} {lY lX : C.Law} {y : W.Being}
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lY s b ≤ C.welfare lX s b) {c : W.Being → ℝ} (hP : PaidSure C G lX c)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lY s b ≤ C.mass * c b) (hy : y ∈ G) {s₁ s₂ : C.State}
    (hrisk : C.welfare lY s₁ y ≠ C.welfare lY s₂ y) : ¬C.Justified lY :=
  bare% Migrate.ContractsIIW.superiorRiskBearer_W

theorem CorporationsII.capitalRule_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*}
    {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {lam : ℝ} {L : C.State → ℝ} {lK lS : C.Law}
    {d : C.State → ι → ℝ} {slack : C.State → ℝ} {K : ℝ} (hX : C.Alloc G lK I base v fun s i ↦ d s i ≤ slack s - K)
    (hE : C.Alloc G lS I base v fun s i ↦ d s i ≤ slack s)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lK s b ≤ C.welfare lS s b) (hP : Repaid C G lam lK lS)
    (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf G lK lS s ≤ L s)
    (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ Migrate.ReachA.allocGain I v (fun s i ↦ d s i ≤ slack s
      - K) (fun s i ↦ d s i ≤ slack s) s)
    (hstr : ∃ s, (lam - 1) * L s < Migrate.ReachA.allocGain I v (fun s i ↦ d s i ≤ slack s
      - K) (fun s i ↦ d s i ≤ slack s) s)
    : ¬C.Justified lK :=
  bare% Migrate.CorporationsIIW.capitalRule_not_justified_reach

theorem CorporationsII.codeterminationBan_not_justified {W : World} {C : Contract W} {G : Finset W.Being}
    {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {lam : ℝ}
    {L : C.State → ℝ} {passes : C.State → ι → Prop} (hX : C.Alloc G lX I base v fun _ _ ↦ False)
    (hE : C.Alloc G lE I base v passes) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b)
    (hP : Repaid C G lam lX lE) (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf G lX lE s ≤ L s)
    (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ Migrate.ReachA.allocGain I v (fun _ _ ↦ False) passes s)
    (hstr : ∃ s, (lam - 1) * L s < Migrate.ReachA.allocGain I v (fun _ _ ↦ False) passes s) : ¬C.Justified lX :=
  bare% Migrate.CorporationsIIW.codeterminationBan_not_justified_reach

theorem CorporationsII.codeterminationMandate_not_justified {W : World} {C : Contract W} {G : Finset W.Being}
    {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {lam : ℝ}
    {L : C.State → ℝ} {passes : C.State → ι → Prop} (hX : C.Alloc G lX I base v fun _ _ ↦ True)
    (hE : C.Alloc G lE I base v passes) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b)
    (hP : Repaid C G lam lX lE) (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf G lX lE s ≤ L s)
    (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ Migrate.ReachA.allocGain I v (fun _ _ ↦ True) passes s)
    (hstr : ∃ s, (lam - 1) * L s < Migrate.ReachA.allocGain I v (fun _ _ ↦ True) passes s) : ¬C.Justified lX :=
  bare% Migrate.CorporationsIIW.codeterminationMandate_not_justified_reach

theorem CorporationsII.investorOnly_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law}
    {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {lam : ℝ} {L : C.State → ℝ}
    {cheaper : C.State → ι → Prop} (hX : C.Alloc G lX I base v fun _ _ ↦ False) (hE : C.Alloc G lE I base v cheaper)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) (hP : Repaid C G lam lX lE)
    (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf G lX lE s ≤ L s)
    (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ Migrate.ReachA.allocGain I v (fun _ _ ↦ False) cheaper s)
    (hstr : ∃ s, (lam - 1) * L s < Migrate.ReachA.allocGain I v (fun _ _ ↦ False) cheaper s) : ¬C.Justified lX :=
  bare% Migrate.CorporationsIIW.investorOnly_not_justified_reach

theorem CorporationsII.majorityFundamental_not_justified {W : World} {C : Contract W} {G : Finset W.Being}
    {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {lam : ℝ} {L : C.State → ℝ} {lM lU : C.Law}
    {g : C.State → ι → ℝ} {maj : C.State → ι → Prop} (hX : C.Alloc G lM I base g maj)
    (hE : C.Alloc G lU I base g fun s i ↦ 0 < g s i)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lM s b ≤ C.welfare lU s b) (hP : Repaid C G lam lM lU)
    (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf G lM lU s ≤ L s)
    (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ Migrate.ReachA.allocGain I g maj (fun s i ↦ 0 < g s i) s)
    (hstr : ∃ s, (lam - 1) * L s < Migrate.ReachA.allocGain I g maj (fun s i ↦ 0 < g s i) s) : ¬C.Justified lM :=
  bare% Migrate.CorporationsIIW.majorityFundamental_not_justified_reach

theorem CorporationsII.noAvoidance_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*}
    {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {lam : ℝ} {L : C.State → ℝ} {lN lS : C.Law}
    {t val assets debt : C.State → ι → ℝ} (hX : C.Alloc G lN I base v fun _ _ ↦ True)
    (hE : C.Alloc G lS I base v fun s i ↦ ¬(val s i < t s i ∧ assets s i - t s i + val s i < debt s i))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lS s b) (hP : Repaid C G lam lN lS)
    (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf G lN lS s ≤ L s)
    (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ Migrate.ReachA.allocGain I v (fun _ _ ↦ True) (fun s i ↦ ¬(val s i
      < t s i ∧ assets s i - t s i + val s i < debt s i)) s)
    (hstr : ∃ s, (lam - 1) * L s < Migrate.ReachA.allocGain I v (fun _ _ ↦ True) (fun s i ↦ ¬(val s i
      < t s i ∧ assets s i - t s i + val s i < debt s i)) s)
    : ¬C.Justified lN :=
  bare% Migrate.CorporationsIIW.noAvoidance_not_justified_reach

theorem CorporationsII.noTest_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*}
    {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {lam : ℝ} {L : C.State → ℝ} {lN lS : C.Law}
    {d : C.State → ι → ℝ} {slack : C.State → ℝ} (hX : C.Alloc G lN I base v fun _ _ ↦ True)
    (hE : C.Alloc G lS I base v fun s i ↦ d s i ≤ slack s)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lS s b) (hP : Repaid C G lam lN lS)
    (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf G lN lS s ≤ L s)
    (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ Migrate.ReachA.allocGain I v (fun _ _ ↦ True) (fun s i ↦ d s i
      ≤ slack s) s)
    (hstr : ∃ s, (lam - 1) * L s < Migrate.ReachA.allocGain I v (fun _ _ ↦ True) (fun s i ↦ d s i ≤ slack s) s)
    : ¬C.Justified lN :=
  bare% Migrate.CorporationsIIW.noTest_not_justified_reach

theorem CorporationsII.nonprofitBan_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law}
    {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {lam : ℝ} {L : C.State → ℝ}
    {unver : C.State → ι → Prop} (hX : C.Alloc G lX I base v fun _ _ ↦ False) (hE : C.Alloc G lE I base v unver)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) (hP : Repaid C G lam lX lE)
    (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf G lX lE s ≤ L s)
    (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ Migrate.ReachA.allocGain I v (fun _ _ ↦ False) unver s)
    (hstr : ∃ s, (lam - 1) * L s < Migrate.ReachA.allocGain I v (fun _ _ ↦ False) unver s) : ¬C.Justified lX :=
  bare% Migrate.CorporationsIIW.nonprofitBan_not_justified_reach

theorem CorporationsII.nonprofitMandate_not_justified {W : World} {C : Contract W} {G : Finset W.Being}
    {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {lam : ℝ}
    {L : C.State → ℝ} {unver : C.State → ι → Prop} (hX : C.Alloc G lX I base v fun _ _ ↦ True)
    (hE : C.Alloc G lE I base v unver) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b)
    (hP : Repaid C G lam lX lE) (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf G lX lE s ≤ L s)
    (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ Migrate.ReachA.allocGain I v (fun _ _ ↦ True) unver s)
    (hstr : ∃ s, (lam - 1) * L s < Migrate.ReachA.allocGain I v (fun _ _ ↦ True) unver s) : ¬C.Justified lX :=
  bare% Migrate.CorporationsIIW.nonprofitMandate_not_justified_reach

theorem CorporationsII.overAvoidance_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*}
    {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {lam : ℝ} {L : C.State → ℝ} {lK lS : C.Law}
    {t val assets debt : C.State → ι → ℝ} (hX : C.Alloc G lK I base v fun _ _ ↦ False)
    (hE : C.Alloc G lS I base v fun s i ↦ ¬(val s i < t s i ∧ assets s i - t s i + val s i < debt s i))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lK s b ≤ C.welfare lS s b) (hP : Repaid C G lam lK lS)
    (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf G lK lS s ≤ L s)
    (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ Migrate.ReachA.allocGain I v (fun _ _ ↦ False) (fun s i ↦ ¬(val s i
      < t s i ∧ assets s i - t s i + val s i < debt s i)) s)
    (hstr : ∃ s, (lam - 1) * L s < Migrate.ReachA.allocGain I v (fun _ _ ↦ False) (fun s i ↦ ¬(val s i
      < t s i ∧ assets s i - t s i + val s i < debt s i)) s)
    : ¬C.Justified lK :=
  bare% Migrate.CorporationsIIW.overAvoidance_not_justified_reach

theorem CorporationsIII.anyHolder_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law}
    {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {lam : ℝ} {go ok : C.State → ι → Prop}
    (hX : C.Alloc G lX I base v go) (hE : C.Alloc G lE I base v ok)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) (hP : Repaid C G lam lX lE)

    (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (ok s i) (v s i)
      - ∑ i ∈ I, gated (go s i) (v s i))
    (hgt : ∃ s, (lam - 1) * C.lossOf G lX lE s < ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i))
    : ¬C.Justified lX :=
  bare% Migrate.CorporationsIIIW.anyHolder_not_justified_W

theorem CorporationsIII.boardAlways_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law}
    {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {lam : ℝ} {go ok : C.State → ι → Prop}
    (hX : C.Alloc G lX I base v go) (hE : C.Alloc G lE I base v ok)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) (hP : Repaid C G lam lX lE)

    (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (ok s i) (v s i)
      - ∑ i ∈ I, gated (go s i) (v s i))
    (hgt : ∃ s, (lam - 1) * C.lossOf G lX lE s < ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i))
    : ¬C.Justified lX :=
  bare% Migrate.CorporationsIIIW.boardAlways_not_justified_W

theorem CorporationsIII.deferConflicted_not_justified {W : World} {C : Contract W} {G : Finset W.Being}
    {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {lam : ℝ}
    {go : C.State → ι → Prop} (hX : C.Alloc G lX I base v go) (hE : C.Alloc G lE I base v fun s i ↦ 0 < v s i)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) (hP : Repaid C G lam lX lE)

    (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (0 < v s i) (v s i)
      - ∑ i ∈ I, gated (go s i) (v s i))
    (hgt : ∃ s, (lam - 1) * C.lossOf G lX lE s < ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i))
    : ¬C.Justified lX :=
  bare% Migrate.CorporationsIIIW.deferConflicted_not_justified_W

theorem CorporationsIII.freezeoutBan_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law}
    {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {lam : ℝ} {ok : C.State → ι → Prop}
    (hX : C.Alloc G lX I base v fun _ _ ↦ False) (hE : C.Alloc G lE I base v ok)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) (hP : Repaid C G lam lX lE)

    (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (ok s i) (v s i)
      - ∑ i ∈ I, gated False (v s i))
    (hgt : ∃ s, (lam - 1) * C.lossOf G lX lE s < ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated False (v s i))
    : ¬C.Justified lX :=
  bare% Migrate.CorporationsIIIW.freezeoutBan_not_justified_W

theorem CorporationsIII.managerReincorporation_not_justified {W : World} {C : Contract W} {G : Finset W.Being}
    {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {lam : ℝ}
    {go : C.State → ι → Prop} (hX : C.Alloc G lX I base v go) (hE : C.Alloc G lE I base v fun s i ↦ 0 < v s i)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) (hP : Repaid C G lam lX lE)

    (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (0 < v s i) (v s i)
      - ∑ i ∈ I, gated (go s i) (v s i))
    (hgt : ∃ s, (lam - 1) * C.lossOf G lX lE s < ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i))
    : ¬C.Justified lX :=
  bare% Migrate.CorporationsIIIW.managerReincorporation_not_justified_W

theorem CorporationsIII.outcomeLiability_not_justified {W : World} {C : Contract W} {G : Finset W.Being}
    {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {lam : ℝ}
    {go : C.State → ι → Prop} (hX : C.Alloc G lX I base v go) (hE : C.Alloc G lE I base v fun s i ↦ 0 < v s i)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) (hP : Repaid C G lam lX lE)

    (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (0 < v s i) (v s i)
      - ∑ i ∈ I, gated (go s i) (v s i))
    (hgt : ∃ s, (lam - 1) * C.lossOf G lX lE s < ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i))
    : ¬C.Justified lX :=
  bare% Migrate.CorporationsIIIW.outcomeLiability_not_justified_W

theorem CorporationsIII.payCap_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law}
    {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {lam : ℝ} {go ok : C.State → ι → Prop}
    (hX : C.Alloc G lX I base v go) (hE : C.Alloc G lE I base v ok)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) (hP : Repaid C G lam lX lE)

    (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (ok s i) (v s i)
      - ∑ i ∈ I, gated (go s i) (v s i))
    (hgt : ∃ s, (lam - 1) * C.lossOf G lX lE s < ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i))
    : ¬C.Justified lX :=
  bare% Migrate.CorporationsIIIW.payCap_not_justified_W

theorem CulturalProperty.costlyBan_not_justified {W : World} {C : Contract W} {lam : ℝ} [Nonempty C.State]
    {G : Finset W.Being} (hlam : 1 ≤ lam) {lB lO : C.Law} (hP : Repaid C G lam lB lO) {κ : C.State → ℝ}
    {vf vd g M : ℝ} (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lB s b ≤ C.welfare lO s b)
    (hB : ∀ (s : C.State), C.total G lB s = κ s + (vd + g))
    (hOt : ∀ (s : C.State), C.total G lO s = κ s + CulturalProperty.optionSurplus vf vd g)
    (hM : ∀ (s : C.State), C.lossOf G lB lO s ≤ M)
    (hcov : (lam - 1) * M < CulturalProperty.optionSurplus vf vd g - (vd + g)) : ¬C.Justified lB :=
  bare% Migrate.CulturalPropertyW.costlyBan_not_justified_reach

theorem Cyberspace.nonrival_exclusion_rejected {W : World} {C : Contract W} {ι : Type*} [Nonempty C.State]
    {G : Finset W.Being} {lx lo : C.Law} {U : Finset ι} {θ : ι → ℝ} {p : ℝ} {κ : C.State → ℝ}
    (hP : Repaid C G 1 lx lo) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ (s : C.State), C.total G lx s = κ s + Property.excluded θ U p)
    (ho : ∀ (s : C.State), C.total G lo s = κ s + ∑ i ∈ U, θ i) (hθ : ∀ i ∈ U, 0 ≤ θ i)
    (hloss : ∃ i ∈ U, 0 < θ i ∧ θ i < p) : ¬C.Justified lx :=
  bare% Cyberspace.nonrival_exclusion_rejected

theorem CyberspaceExclusion.nonrival_exclusion_rejected {W : World} {C : Contract W} {ι : Type*} [Nonempty C.State]
    {G : Finset W.Being} {lx lo : C.Law} {U : Finset ι} {θ : ι → ℝ} {p : ℝ} {κ : C.State → ℝ} {lam M : ℝ}
    (hP : Repaid C G lam lx lo)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ (s : C.State), C.total G lx s = κ s + Property.excluded θ U p)
    (ho : ∀ (s : C.State), C.total G lo s = κ s + ∑ i ∈ U, θ i) (hM : ∀ (s : C.State), C.lossOf G lx lo s ≤ M)
    (hcov : max (lam - 1) 0 * M < ∑ i ∈ U, θ i - Property.excluded θ U p) : ¬C.Justified lx :=
  bare% Migrate.CyberspaceExclusionW.nonrival_exclusion_rejected_W

theorem DerivedCivil.justified_sorts {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι}
    {base : C.State → ℝ} {v : C.State → ι → ℝ} {ok : C.State → ι → Prop} {lE l : C.Law} {go : C.State → ι → Prop}
    (hS : Sorting v ok) (hP : Repaid C G 1 l lE) (hE : C.Alloc G lE I base v ok) (hX : C.Alloc G l I base v go)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare lE s b) (hj : C.Justified l) (s : C.State) (i : ι)
    (a1 : i ∈ I) : (0 < v s i → go s i) ∧ (v s i < 0 → ¬go s i) :=
  bare% DerivedCivil.justified_sorts

theorem DerivedCivil.openAccess_not_justified_I2 {W : World} {C : Contract W} {lo lq : C.Law} {G : Finset W.Being}
    {A : ℝ → ℝ} {c : ℝ} {lvl : C.Action → ℝ} {κ : C.State → W.Being → ℝ} (hO : CivilGaps.OpenAccess C lo G A c lvl κ)
    {Xs : ℝ} (hX : Property.IsEfficient A c Xs) (hP : Repaid C G 1 lo lq) {base : C.State → ℝ}
    (hto : ∀ (s : C.State), C.total G lo s = base s + Property.surplus A c (Property.tot G (CivilGaps.effort lo lvl
      s)))
    (htq : ∀ (s : C.State), C.total G lq s = base s + Property.surplus A c Xs)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lo s b ≤ C.welfare lq s b) {j : W.Being} (hj : j ∈ G)
    (hej : ∀ (s : C.State), 0 < CivilGaps.effort lo lvl s j)
    (hY : ∀ (s : C.State), 0 < Property.tot G (CivilGaps.effort lo lvl s) - CivilGaps.effort lo lvl s j)
    (hder : ∀ (s : C.State), ∃ d < 0, HasDerivAt A d (Property.tot G (CivilGaps.effort lo lvl s)))
    : ¬C.Justified lo :=
  bare% DerivedCivil.openAccess_not_justified_I2

theorem Employment.atWill_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {k0 : C.State → ℝ}
    {lam M : ℝ} [Nonempty C.State] {lA lP : C.Law} {β g k D x0 : ℝ} (hP : Repaid C G lam lA lP) (hlam : 1 ≤ lam)
    (hA : C.Surplus G k0 lA (x0 + Employment.gainAt β g k 0))
    (hP2 : C.Surplus G k0 lP (x0 + (Employment.gainAt β g k ((1 - β) * g) - D)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lA s b ≤ C.welfare lP s b)
    (hM : ∀ (s : C.State), C.lossOf G lA lP s ≤ M)
    (hcov : (lam - 1) * M < x0 + (Employment.gainAt β g k ((1 - β) * g) - D) - (x0 + Employment.gainAt β g k 0))
    : ¬C.Justified lA :=
  bare% Migrate.EmploymentW.atWill_not_justified_reach

theorem Employment.groupRule_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {k0 : C.State → ℝ}
    {lam M : ℝ} [Nonempty C.State] {lG lI : C.Law} {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d : ι → Bool}
    (hP : Repaid C G lam lG lI) (hlam : 1 ≤ lam) (hG : C.Surplus G k0 lG (x0 + matchSurplus I θ c d))
    (hI : C.Surplus G k0 lI (x0 + matchSurplus I θ c fun i ↦ decide (c ≤ θ i)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lG s b ≤ C.welfare lI s b)
    (hM : ∀ (s : C.State), C.lossOf G lG lI s ≤ M)
    (hcov : (lam - 1) * M < (matchSurplus I θ c fun i ↦ decide (c ≤ θ i)) - matchSurplus I θ c d) : ¬C.Justified lG :=
  bare% Migrate.EmploymentW.groupRule_not_justified_reach

theorem Employment.noRepayment_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {k0 : C.State → ℝ}
    {lam M : ℝ} [Nonempty C.State] {lN lR : C.Law} {a t x0 : ℝ} (hP : Repaid C G lam lN lR) (hlam : 1 ≤ lam)
    (hN : C.Surplus G k0 lN x0) (hR : C.Surplus G k0 lR (x0 + (a - t)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lR s b)
    (hM : ∀ (s : C.State), C.lossOf G lN lR s ≤ M) (hcov : (lam - 1) * M < a - t) : ¬C.Justified lN :=
  bare% Migrate.EmploymentW.noRepayment_not_justified_reach

theorem Employment.protection_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {k0 : C.State → ℝ}
    {lam M : ℝ} [Nonempty C.State] {lA lP : C.Law} {β g k D x0 : ℝ} (hP : Repaid C G lam lP lA) (hlam : 1 ≤ lam)
    (hA : C.Surplus G k0 lA (x0 + Employment.gainAt β g k 0))
    (hP2 : C.Surplus G k0 lP (x0 + (Employment.gainAt β g k ((1 - β) * g) - D)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lA s b)
    (hM : ∀ (s : C.State), C.lossOf G lP lA s ≤ M)
    (hcov : (lam - 1) * M < x0 + Employment.gainAt β g k 0 - (x0 + (Employment.gainAt β g k ((1 - β) * g) - D)))
    : ¬C.Justified lP :=
  bare% Migrate.EmploymentW.protection_not_justified_reach

open Classical in

theorem Employment.unpaid_not_justified {W : World} {C : Contract W} {k0 : C.State → ℝ} {lam M : ℝ} [Nonempty C.State]
    {o a : W.Being} {lU lP : C.Law} {x y : ℝ} (hP : Repaid C {o, a} lam lU lP) (hlam : 1 ≤ lam)
    (hU : C.Surplus {o, a} k0 lU x) (hP2 : C.Surplus {o, a} k0 lP y)
    (hout : ∀ (s : C.State), ∀ b ∉ ({o, a} : Finset W.Being), C.welfare lU s b ≤ C.welfare lP s b)
    (hM : ∀ (s : C.State), C.lossOf {o, a} lU lP s ≤ M) (hcov : (lam - 1) * M < y - x) : ¬C.Justified lU :=
  bare% Migrate.EmploymentW.unpaid_not_justified_reach

theorem Family.DivorceRules.not_justified {W : World} {C : Contract W} {lam : ℝ} [DecidableEq W.Being] {x y : W.Being}
    {lM lU : C.Law} {L : C.State → ℝ} (h : Family.DivorceRules C x y lM lU) (hxy : x ≠ y)
    (hP : Repaid C {x, y} lam lM lU) (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf {x, y} lM lU s ≤ L s)
    (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ C.welfare lU s x + C.welfare lU s y
      - (C.welfare lM s x + C.welfare lM s y))
    (hstr : ∃ s, (lam - 1) * L s < C.welfare lU s x + C.welfare lU s y - (C.welfare lM s x + C.welfare lM s y))
    : ¬C.Justified lM :=
  bare% Migrate.FamilyW.DivorceRules.not_justified_reach

theorem Family.compensation_required {W : World} {C : Contract W} {lam : ℝ} [DecidableEq W.Being] {lN lC : C.Law}
    {x y : W.Being} {gain L : C.State → ℝ} (hxy : x ≠ y) (hP : Repaid C {x, y} lam lN lC) (hlam : 1 ≤ lam)
    (htot : ∀ (s : C.State), C.welfare lC s x + C.welfare lC s y = C.welfare lN s x + C.welfare lN s y + gain s)
    (hrest : ∀ (s : C.State) (b : W.Being), b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lC s b)
    (hL : ∀ (s : C.State), C.lossOf {x, y} lN lC s ≤ L s) (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ gain s)
    (hstr : ∃ s, (lam - 1) * L s < gain s) : ¬C.Justified lN :=
  bare% Migrate.FamilyW.compensation_required_reach

theorem Family.decider_duty {W : World} {C : Contract W} {lam : ℝ} [DecidableEq W.Being] {lO lD : C.Law}
    {x y : W.Being} {gain L : C.State → ℝ} (hxy : x ≠ y) (hP : Repaid C {x, y} lam lO lD) (hlam : 1 ≤ lam)
    (htot : ∀ (s : C.State), C.welfare lD s x + C.welfare lD s y = C.welfare lO s x + C.welfare lO s y + gain s)
    (hrest : ∀ (s : C.State) (b : W.Being), b ≠ x → b ≠ y → C.welfare lO s b ≤ C.welfare lD s b)
    (hL : ∀ (s : C.State), C.lossOf {x, y} lO lD s ≤ L s) (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ gain s)
    (hstr : ∃ s, (lam - 1) * L s < gain s) : ¬C.Justified lO :=
  bare% Migrate.FamilyW.decider_duty_reach

theorem IP.OneWork.longer_not_justified {W : World} {C : Contract W} {lam : ℝ} {ip : ℝ → C.Law} {cr : W.Being}
    {U : Finset W.Being} {wk : IP.Work} {val pay dw : W.Being → ℝ} {base' : C.State → W.Being → ℝ}
    [DecidableEq W.Being] [Nonempty C.State] (h : IP.OneWork C ip cr U wk val pay dw base')
    (hπ : 0 < wk.prof) (hpd : ∀ u ∈ U, 0 ≤ pay u + dw u) {x : ℝ}
    (hP : Repaid C (insert cr U) lam (ip x) (ip wk.least)) (hx : wk.least < x) (hx1 : x ≤ 1)
    (hc : Migrate.AxiomsW.CoverW lam (wk.prof * (x - wk.least)) (wk.dwl * (x - wk.least))) : ¬C.Justified (ip x) :=
  bare% Migrate.IPW.OneWork.longer_not_justified_W

theorem IP.OneWork.perpetual_not_justified {W : World} {C : Contract W} {lam : ℝ} {ip : ℝ → C.Law} {cr : W.Being}
    {U : Finset W.Being} {wk : IP.Work} {val pay dw : W.Being → ℝ} {base' : C.State → W.Being → ℝ}
    [DecidableEq W.Being] [Nonempty C.State] (h : IP.OneWork C ip cr U wk val pay dw base')
    (hP : Repaid C (insert cr U) lam (ip 1) (ip wk.least)) (hπ : 0 < wk.prof)
    (hpd : ∀ u ∈ U, 0 ≤ pay u + dw u) (hlt : wk.cost - wk.own < wk.prof)
    (hc : Migrate.AxiomsW.CoverW lam (wk.prof * (1 - wk.least)) (wk.dwl * (1 - wk.least))) : ¬C.Justified (ip 1) :=
  bare% Migrate.IPW.OneWork.perpetual_not_justified_W

theorem IP.PolicyFamily.justified_max {W : World} {C : Contract W} {lam : ℝ} {G : Finset W.Being} {base : C.State → ℝ}
    {Θ : Type*} {ΘF : Set Θ} {pol : Θ → C.Law} {policy : C.Law → Θ} {S : Θ → ℝ} [Nonempty C.State]
    (hF : IP.PolicyFamily C G ΘF pol policy S base) {l : C.Law} (h : C.Justified l) {θ : Θ}
    (hP : Repaid C G lam l (pol θ)) (hθ : θ ∈ ΘF) {L : ℝ} (hL : ∀ (s : C.State), C.lossOf G l (pol θ) s ≤ L)
    : S θ - S (policy l) ≤ max (lam - 1) 0 * L :=
  bare% Migrate.IPW.PolicyFamily.justified_max_W

theorem IP.PolicyFamily.justified_unique {W : World} {C : Contract W} {lam : ℝ} {G : Finset W.Being}
    {base : C.State → ℝ} {Θ : Type*} {ΘF : Set Θ} {pol : Θ → C.Law} {policy : C.Law → Θ} {S : Θ → ℝ}
    [Nonempty C.State] (hF : IP.PolicyFamily C G ΘF pol policy S base) {l : C.Law}
    (h : C.Justified l) {θs : Θ} (hP : Repaid C G lam l (pol θs)) (hθs : θs ∈ ΘF) {L : ℝ}
    (hL : ∀ (s : C.State), C.lossOf G l (pol θs) s ≤ L)
    (hgap : policy l ≠ θs → Migrate.AxiomsW.CoverW lam L (S θs - S (policy l))) : policy l = θs :=
  bare% Migrate.IPW.PolicyFamily.justified_unique_W

theorem IPII.design_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {κ : C.State → ℝ} {lam M : ℝ}
    [Nonempty C.State] (D : IPII.Design) {l₁ l₂ : C.Law} {b₁ b₂ x₁ x₂ : ℝ} (hP : Repaid C G lam l₁ l₂)
    (hlam : 1 ≤ lam) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l₁ s b ≤ C.welfare l₂ s b)
    (h₁ : ∀ (s : C.State), C.total G l₁ s = κ s + -(D.dwl b₁ * x₁))
    (h₂ : ∀ (s : C.State), C.total G l₂ s = κ s + -(D.dwl b₂ * x₂)) (hM : ∀ (s : C.State), C.lossOf G l₁ l₂ s ≤ M)
    (hcov : (lam - 1) * M < D.dwl b₁ * x₁ - D.dwl b₂ * x₂) : ¬C.Justified l₁ :=
  bare% Migrate.IPIIW.design_not_justified_reach

theorem IPII.frand_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {κ : C.State → ℝ} {lam M : ℝ}
    [Nonempty C.State] {lI lF : C.Law} {V K : ℝ} (hP : Repaid C G lam lI lF) (hlam : 1 ≤ lam)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lI s b ≤ C.welfare lF s b)
    (hI : ∀ (s : C.State), C.total G lI s = κ s + 0) (hF : ∀ (s : C.State), C.total G lF s = κ s + (V - K))
    (hM : ∀ (s : C.State), C.lossOf G lI lF s ≤ M) (hcov : (lam - 1) * M < V - K) : ¬C.Justified lI :=
  bare% Migrate.IPIIW.frand_not_justified_reach

theorem IPII.lost_pair_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {κ : C.State → ℝ} {lam M : ℝ}
    [Nonempty C.State] {lL lB : C.Law} {v₁ v₂ c₁ c₂ : ℝ} (hP : Repaid C G lam lL lB) (hlam : 1 ≤ lam)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lL s b ≤ C.welfare lB s b)
    (hL : ∀ (s : C.State), C.total G lL s = κ s + 0)
    (hB : ∀ (s : C.State), C.total G lB s = κ s + (v₁ + v₂ - c₁ - c₂)) (hM : ∀ (s : C.State), C.lossOf G lL lB s ≤ M)
    (hcov : (lam - 1) * M < v₁ + v₂ - c₁ - c₂) : ¬C.Justified lL :=
  bare% Migrate.IPIIW.lost_pair_not_justified_reach

theorem Insolvency.deviation_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lD lA : C.Law} {lam : ℝ}
    (h : C.Waste G lD lA) (hP : Repaid C G lam lD lA)
    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lD lA s ≤ C.total G lA s - C.total G lD s)
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lD lA s < C.total G lA s - C.total G lD s) : ¬C.Justified lD :=
  bare% Migrate.InsolvencyW.deviation_not_justified_W

theorem Insolvency.noDuty_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lN lF : C.Law}
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lF s b) {c : W.Being → ℝ} (hP : PaidSure C G lF c)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lN s b ≤ C.mass * c b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    {s₁ s₂ : C.State} (hrisk : C.welfare lN s₁ b₀ ≠ C.welfare lN s₂ b₀) : ¬C.Justified lN :=
  bare% Migrate.InsolvencyW.noDuty_not_justified_W

theorem Insolvency.valuation_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lV lM : C.Law} {lam : ℝ}
    (h : C.Waste G lV lM) (hP : Repaid C G lam lV lM)
    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lV lM s ≤ C.total G lM s - C.total G lV s)
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lV lM s < C.total G lM s - C.total G lV s) : ¬C.Justified lV :=
  bare% Migrate.InsolvencyW.valuation_not_justified_W

theorem Insurance.wager_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ} {lW lI : C.Law}
    {L : C.State → ℝ} (h : C.Waste G lW lI) (hP : Repaid C G lam lW lI) (hlam : 1 ≤ lam)
    (hL : ∀ (s : C.State), C.lossOf G lW lI s ≤ L s)
    (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ C.total G lI s - C.total G lW s)
    (hstr : ∃ s, (lam - 1) * L s < C.total G lI s - C.total G lW s) : ¬C.Justified lW :=
  bare% Migrate.InsuranceW.wager_not_justified_reach

theorem Intermediaries.immunity_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lI lN : C.Law} {x n q v H ν φ κ c lam M : ℝ} (hP : Repaid C G lam lI lN)
    (hI : C.Surplus G k0 lI (x + n * Intermediaries.immW q v H))
    (hNS : C.Surplus G k0 lN (x + n * Intermediaries.ntW q v H ν φ κ c))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lI s b ≤ C.welfare lN s b)
    (hM : ∀ (s : C.State), C.lossOf G lI lN s ≤ M)
    (hcov : max (lam - 1) 0 * M < n * Intermediaries.ntW q v H ν φ κ c - n * Intermediaries.immW q v H)
    : ¬C.Justified lI :=
  bare% Migrate.IntermediariesW.immunity_not_justified_W

theorem Intermediaries.nt_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lI lN : C.Law} {x n q v H ν φ κ c lam M : ℝ} (hP : Repaid C G lam lN lI)
    (hNS : C.Surplus G k0 lN (x + n * Intermediaries.ntW q v H ν φ κ c))
    (hIS : C.Surplus G k0 lI (x + n * Intermediaries.immW q v H))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lI s b)
    (hM : ∀ (s : C.State), C.lossOf G lN lI s ≤ M)
    (hcov : max (lam - 1) 0 * M < n * Intermediaries.immW q v H - n * Intermediaries.ntW q v H ν φ κ c)
    : ¬C.Justified lN :=
  bare% Migrate.IntermediariesW.nt_not_justified_W

theorem Intermediaries.strict_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lS lI : C.Law} {x n α q v H lam M : ℝ} (hP : Repaid C G lam lS lI)
    (hSS : C.Surplus G k0 lS (x + n * Intermediaries.strictW α q v H))
    (hIS : C.Surplus G k0 lI (x + n * Intermediaries.immW q v H))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lS s b ≤ C.welfare lI s b)
    (hM : ∀ (s : C.State), C.lossOf G lS lI s ≤ M)
    (hcov : max (lam - 1) 0 * M < n * Intermediaries.immW q v H - n * Intermediaries.strictW α q v H)
    : ¬C.Justified lS :=
  bare% Migrate.IntermediariesW.strict_not_justified_W

theorem Litigation.limitation_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {N : ℕ} {w D : ℕ → ℝ}
    {κ : C.State → ℝ} {lX lP : C.Law} {d : ℕ → Bool} {lam M : ℝ} [Nonempty C.State]
    (hX : C.Selects G (range N) w D κ lX d) (hP : C.Selects G (range N) w D κ lP (Selection.best D))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lP s b) (hP2 : Repaid C G lam lX lP)
 (hM : ∀ (s : C.State), C.lossOf G lX lP s ≤ M)
    (hcov : max (lam - 1) 0 * M < Selection.gain (range N) w D (Selection.best D) - Selection.gain (range N) w D d)
    : ¬C.Justified lX :=
  bare% Migrate.LitigationW.limitation_not_justified_W

theorem NYDCivilContracts.justified_total_eq {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*}
    {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {ok : C.State → ι → Prop} {lE l : C.Law}
    (hS : Sorting v ok) (hP : Repaid C G 1 l lE) (hE : C.Alloc G lE I base v ok)
    (hAB : NYDCivilContracts.AB C G l I base v) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare lE s b)
    (hj : C.Justified l) (s : C.State) : C.total G l s = C.total G lE s :=
  bare% NYDCivilContracts.justified_total_eq

theorem NYDCivilContracts.justified_total_ge {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}
    (hP : Repaid C G 1 l l') (hge : ∀ (s : C.State), C.total G l s ≤ C.total G l' s)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) (hj : C.Justified l) (s : C.State)
    : C.total G l s = C.total G l' s :=
  bare% NYDCivilContracts.justified_total_ge

theorem Obligations.cheaper_bearer_not_justified {W : World} {C : Contract W} [DecidableEq W.Being] [Nonempty C.State]
    {x y : W.Being} {lE lB : C.Law} {κ : C.State → ℝ} {cE cB lam M : ℝ}
    (h : C.JointCost x y lE lB κ (fun _ ↦ cE) fun _ ↦ cB) (hxy : x ≠ y) (hP : Repaid C {x, y} lam lE lB)
 (hM : ∀ (s : C.State), C.lossOf {x, y} lE lB s ≤ M) (hcov : max (lam - 1) 0 * M < cE - cB)
    : ¬C.Justified lE :=
  bare% Migrate.ObligationsW.cheaper_bearer_not_justified_W

theorem Obligations.unrequested_not_justified {W : World} {C : Contract W} [DecidableEq W.Being] [Nonempty C.State]
    {x y : W.Being} {lC lN : C.Law} {v c m lam M : ℝ}
    (h : C.JointCost x y lC lN (fun _ ↦ 0) (fun _ ↦ -Obligations.claimSurplus v c m) fun _ ↦
      -Obligations.contractSurplus v c)
    (hxy : x ≠ y) (hP : Repaid C {x, y} lam lC lN)
    (hM : ∀ (s : C.State), C.lossOf {x, y} lC lN s ≤ M)
    (hcov : max (lam - 1) 0 * M < Obligations.contractSurplus v c - Obligations.claimSurplus v c m)
    : ¬C.Justified lC :=
  bare% Migrate.ObligationsW.unrequested_not_justified_W

theorem Property.coase_veil {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lr lw : C.Law}
    {κ : C.State → ℝ} {S dw τ lam M : ℝ} (hP : Repaid C G lam lw lr)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lw s b ≤ C.welfare lr s b)
    (hr : ∀ (s : C.State), C.total G lr s = κ s + Property.reached S S τ)
    (hw : ∀ (s : C.State), C.total G lw s = κ s + Property.reached S dw τ)
    (hM : ∀ (s : C.State), C.lossOf G lw lr s ≤ M)
    (hcov : max (lam - 1) 0 * M < Property.reached S S τ - Property.reached S dw τ) : ¬C.Justified lw :=
  bare% Migrate.PropertyW.coase_veil_W

theorem Property.exclusion_not_justified {W : World} {C : Contract W} {ι : Type*} [Nonempty C.State]
    {G : Finset W.Being} {lx lo : C.Law} {U : Finset ι} {θ : ι → ℝ} {p : ℝ} {κ : C.State → ℝ} {lam M : ℝ}
    (hP : Repaid C G lam lx lo)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ (s : C.State), C.total G lx s = κ s + Property.excluded θ U p)
    (ho : ∀ (s : C.State), C.total G lo s = κ s + ∑ i ∈ U, θ i) (hM : ∀ (s : C.State), C.lossOf G lx lo s ≤ M)
    (hcov : max (lam - 1) 0 * M < ∑ i ∈ U, θ i - Property.excluded θ U p) : ¬C.Justified lx :=
  bare% Migrate.PropertyW.exclusion_not_justified_W

theorem Property.free_use_not_justified {W : World} {C : Contract W} {ι : Type*} [Nonempty C.State]
    {G : Finset W.Being} {lf lc : C.Law} {U : Finset ι} {v h : ι → ℝ} {τc τs : ℝ} {κ : C.State → ℝ} {lam M : ℝ}
    (hc : 0 ≤ τc) (hs : 0 ≤ τs) (hP : Repaid C G lam lf lc)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lf s b ≤ C.welfare lc s b)
    (hf : ∀ (s : C.State), C.total G lf s = κ s + ∑ i ∈ U, Property.freeSurplus (v i) (h i) τs)
    (hcl : ∀ (s : C.State), C.total G lc s = κ s + ∑ i ∈ U, Property.consentSurplus (v i) (h i) τc)
    (hM : ∀ (s : C.State), C.lossOf G lf lc s ≤ M)
    (hcov : max (lam - 1) 0 * M < ∑ i ∈ U with v i ≤ h i, min (h i - v i) τs - ∑ i ∈ U with ¬v i ≤ h i, min (v i
      - h i) τc)
    : ¬C.Justified lf :=
  bare% Migrate.PropertyW.free_use_not_justified_W

theorem Property.right_to_higher_value_veil {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lD lN : C.Law} {κ : C.State → ℝ} {g h τ lam M : ℝ} (hP : Repaid C G lam lN lD) (hP2 : Repaid C G lam lD lN)
 (hD : ∀ (s : C.State), C.total G lD s = κ s + Property.toDoer g h τ)
    (hN : ∀ (s : C.State), C.total G lN s = κ s + Property.toNeighbour g h τ)
    : (lD ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lD s b)
      → (∀ (s : C.State), C.lossOf G lN lD s ≤ M) → max (lam - 1) 0 * M < Property.toDoer g h τ
      - Property.toNeighbour g h τ → ¬C.Justified lN) ∧ (lN ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G,
      C.welfare lD s b ≤ C.welfare lN s b) → (∀ (s : C.State), C.lossOf G lD lN s ≤ M) → max (lam
      - 1) 0 * M < Property.toNeighbour g h τ - Property.toDoer g h τ → ¬C.Justified lD) :=
  bare% Migrate.PropertyW.right_to_higher_value_veil_W

theorem PropertyII.dearerAvoider_not_justified {W : World} {C : Contract W} [Nonempty C.State] [DecidableEq W.Being]
    {o bu : W.Being} {lD lC : C.Law} {κ : C.State → ℝ} {a b L lam M : ℝ} (hP : Repaid C {o, bu} lam lD lC)
 (hout : ∀ (s : C.State), ∀ c ∉ ({o, bu} : Finset W.Being), C.welfare lD s c ≤ C.welfare lC s c)
    (hD : ∀ (s : C.State), C.total {o, bu} lD s = κ s - PropertyII.borne b L)
    (hCt : ∀ (s : C.State), C.total {o, bu} lC s = κ s - PropertyII.borne a L)
    (hM : ∀ (s : C.State), C.lossOf {o, bu} lD lC s ≤ M)
    (hcov : max (lam - 1) 0 * M < PropertyII.borne b L - PropertyII.borne a L) : ¬C.Justified lD :=
  bare% Migrate.PropertyIIW.dearerAvoider_not_justified_W

theorem PropertyII.rentControl_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lc lm : C.Law} {κ : C.State → ℝ} {dw lam M : ℝ} (hP : Repaid C G lam lc lm)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lc s b ≤ C.welfare lm s b)
    (hc : ∀ (s : C.State), C.total G lc s = κ s - dw) (hmk : ∀ (s : C.State), C.total G lm s = κ s)
    (hM : ∀ (s : C.State), C.lossOf G lc lm s ≤ M) (hcov : max (lam - 1) 0 * M < dw) : ¬C.Justified lc :=
  bare% Migrate.PropertyIIW.rentControl_not_justified_W

theorem QuickWins.cover_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lI lX : C.Law} {κ : C.State → ℝ} {g μ h lam L : ℝ} (hP : Repaid C G lam lI lX)
    (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare lI s x ≤ C.welfare lX s x)
    (hI : ∀ (s : C.State), C.total G lI s = κ s + if 0 < QuickWins.keeps g μ h 1 then g - h else 0)
    (hX : ∀ (s : C.State), C.total G lX s = κ s + if 0 < QuickWins.keeps g μ h 0 then g - h else 0)
    (hL : ∀ (s : C.State), C.lossOf G lI lX s ≤ L)
    (hc : Migrate.AxiomsW.CoverW lam L ((if 0 < QuickWins.keeps g μ h 0 then g - h else 0)
      - if 0 < QuickWins.keeps g μ h 1 then g - h else 0))
    : ¬C.Justified lI :=
  bare% Migrate.QuickWinsW.cover_not_justified_W

theorem QuickWins.noLiability_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lN lL : C.Law} {κ : C.State → ℝ} {g D lam L : ℝ} (hP : Repaid C G lam lN lL)
    (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare lN s x ≤ C.welfare lL s x)
    (hN : ∀ (s : C.State), C.total G lN s = κ s + (g * D - D)) (hL0 : ∀ (s : C.State), C.total G lL s = κ s + 0)
    (hL : ∀ (s : C.State), C.lossOf G lN lL s ≤ L) (hc : Migrate.AxiomsW.CoverW lam L ((1 - g) * D))
    : ¬C.Justified lN :=
  bare% Migrate.QuickWinsW.noLiability_not_justified_W

theorem QuickWins.prize_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lP lR : C.Law} {κ : C.State → ℝ} {w : IP.Work} {ex q lam L : ℝ} (hP : Repaid C G lam lP lR)
    (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare lP s x ≤ C.welfare lR s x)
    (hP2 : ∀ (s : C.State), C.total G lP s = κ s + w.prizeSurplus ex q (w.leastPrize q))
    (hR : ∀ (s : C.State), C.total G lR s = κ s + w.surplus w.least) (hL : ∀ (s : C.State), C.lossOf G lP lR s ≤ L)
    (hc : Migrate.AxiomsW.CoverW lam L (w.surplus w.least - w.prizeSurplus ex q (w.leastPrize q)))
    : ¬C.Justified lP :=
  bare% Migrate.QuickWinsW.prize_not_justified_W

theorem QuickWins.right_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lP lR : C.Law} {κ : C.State → ℝ} {w : IP.Work} {ex q lam L : ℝ} (hP : Repaid C G lam lR lP)
    (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare lR s x ≤ C.welfare lP s x)
    (hP2 : ∀ (s : C.State), C.total G lP s = κ s + w.prizeSurplus ex q (w.leastPrize q))
    (hR : ∀ (s : C.State), C.total G lR s = κ s + w.surplus w.least) (hL : ∀ (s : C.State), C.lossOf G lR lP s ≤ L)
    (hc : Migrate.AxiomsW.CoverW lam L (w.prizeSurplus ex q (w.leastPrize q) - w.surplus w.least))
    : ¬C.Justified lR :=
  bare% Migrate.QuickWinsW.right_not_justified_W

theorem ResidueCivil.regime_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}
    {τ δ : C.State → W.Being → ℝ} {lam : ℝ} (hP : Repaid C G lam l l')
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hdec : ∀ (s : C.State), ∀ b ∈ G, C.welfare l s b = C.welfare l' s b + τ s b - δ s b)
    (hτ : ∀ (s : C.State), ∑ b ∈ G, τ s b = 0)
    (hcover : ∀ (s : C.State), (lam - 1) * C.lossOf G l l' s ≤ ∑ b ∈ G, δ s b)
    (hgt : ∃ s, (lam - 1) * C.lossOf G l l' s < ∑ b ∈ G, δ s b) : ¬C.Justified l :=
  bare% ResidueCivil.regime_not_justified

theorem Resources.transferRule_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {κ : C.State → ℝ} {lX lH : C.Law} {gX gH lam M : ℝ} (hP : Repaid C G lam lX lH)
    (hX : ∀ (s : C.State), C.total G lX s = κ s + gX) (hHt : ∀ (s : C.State), C.total G lH s = κ s + gH)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lH s b)
    (hM : ∀ (s : C.State), C.lossOf G lX lH s ≤ M) (hcov : max (lam - 1) 0 * M < gH - gX) : ¬C.Justified lX :=
  bare% Migrate.ResourcesW.transferRule_not_justified_W

theorem Securities.defence_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*}
    {I : Finset ι} {base : C.State → ℝ} {lam : ℝ} {lD lN : C.Law} {v : C.State → ι → ℝ} {allow : C.State → ι → Prop}
    (hD : C.Alloc G lD I base v fun s i ↦ allow s i ∧ 0 < v s i) (hN : C.Alloc G lN I base v fun s i ↦ 0 < v s i)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lD s b ≤ C.welfare lN s b) (hP : Repaid C G lam lD lN)

    (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lD lN s ≤ ∑ i ∈ I, gated (0 < v s i) (v s i)
      - ∑ i ∈ I, gated (allow s i ∧ 0 < v s i) (v s i))
    (hgt : ∃ s, (lam - 1) * C.lossOf G lD lN s < ∑ i ∈ I, gated (0 < v s i) (v s i)
      - ∑ i ∈ I, gated (allow s i ∧ 0 < v s i) (v s i))
    : ¬C.Justified lD :=
  bare% Migrate.SecuritiesW.defence_not_justified_W

theorem Securities.eor_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι}
    {base : C.State → ℝ} {lam : ℝ} {lE lX : C.Law} {deal : C.State → ι → Securities.Deal}
    (hE : C.Alloc G lE I base (fun s i ↦ (deal s i).gain) fun s i ↦ Securities.EORGo (deal s i).α (deal s i).vI
      (deal s i).bI (deal s i).vB (deal s i).bB)
    (hX : C.Alloc G lX I base (fun s i ↦ (deal s i).gain) fun s i ↦ Securities.FXGo (deal s i).α (deal s i).vI (deal
      s i).bI (deal s i).vB (deal s i).bB)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lE s b ≤ C.welfare lX s b) (hP : Repaid C G lam lE lX)

    (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lE lX s ≤ ∑ i ∈ I,
      gated (Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal s i).gain
      - ∑ i ∈ I, gated (Securities.EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal
      s i).gain)
    (hgt : ∃ s, (lam - 1) * C.lossOf G lE lX s < ∑ i ∈ I, gated (Securities.FXGo (deal s i).α (deal s i).vI (deal s
      i).bI (deal s i).vB (deal s i).bB) (deal s i).gain - ∑ i ∈ I,
      gated (Securities.EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal s i).gain)
    : ¬C.Justified lE :=
  bare% Migrate.SecuritiesW.eor_not_justified_W

theorem Securities.freeRider_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*}
    {I : Finset ι} {base : C.State → ℝ} {lam : ℝ} {lF lR : C.Law} {v : C.State → ι → ℝ}
    (hF : C.Alloc G lF I base v fun _ _ ↦ False) (hR : C.Alloc G lR I base v fun s i ↦ 0 < v s i)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lF s b ≤ C.welfare lR s b) (hP : Repaid C G lam lF lR)

    (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lF lR s ≤ ∑ i ∈ I, gated (0 < v s i) (v s i)
      - ∑ i ∈ I, gated False (v s i))
    (hgt : ∃ s, (lam - 1) * C.lossOf G lF lR s < ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated False (v s i))
    : ¬C.Justified lF :=
  bare% Migrate.SecuritiesW.freeRider_not_justified_W

theorem Securities.mr_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι}
    {base : C.State → ℝ} {lam : ℝ} {lM lX : C.Law} {deal : C.State → ι → Securities.Deal}
    (hM : C.Alloc G lM I base (fun s i ↦ (deal s i).gain) fun s i ↦ Securities.MRGo (deal s i).α (deal s i).vI (deal
      s i).bI (deal s i).vB (deal s i).bB)
    (hX : C.Alloc G lX I base (fun s i ↦ (deal s i).gain) fun s i ↦ Securities.FXGo (deal s i).α (deal s i).vI (deal
      s i).bI (deal s i).vB (deal s i).bB)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lM s b ≤ C.welfare lX s b) (hP : Repaid C G lam lM lX)

    (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lM lX s ≤ ∑ i ∈ I,
      gated (Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal s i).gain
      - ∑ i ∈ I, gated (Securities.MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal
      s i).gain)
    (hgt : ∃ s, (lam - 1) * C.lossOf G lM lX s < ∑ i ∈ I, gated (Securities.FXGo (deal s i).α (deal s i).vI (deal s
      i).bI (deal s i).vB (deal s i).bB) (deal s i).gain - ∑ i ∈ I,
      gated (Securities.MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal s i).gain)
    : ¬C.Justified lM :=
  bare% Migrate.SecuritiesW.mr_not_justified_W

theorem SocialInsurance.tort_not_justified {W : World} {C : Contract W} [Nonempty C.State] {X : Type*}
    {G : Finset W.Being} {k0 : C.State → ℝ} {lT lN : C.Law} {x0 : ℝ} {c π : X → ℝ} {H AN AT lam M : ℝ} {xN xT : X}
    (hP : Repaid C G lam lT lN)
    (hTs : C.Surplus G k0 lT (x0 - SocialInsurance.adminCost c π H AT xT))
    (hNs : C.Surplus G k0 lN (x0 - SocialInsurance.adminCost c π H AN xN))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lT s b ≤ C.welfare lN s b)
    (hM : ∀ (s : C.State), C.lossOf G lT lN s ≤ M)
    (hcov : max (lam - 1) 0 * M < SocialInsurance.adminCost c π H AT xT - SocialInsurance.adminCost c π H AN xN)
    : ¬C.Justified lT :=
  bare% Migrate.SocialInsuranceW.tort_not_justified_W

theorem Succession.ForcedShare.not_justified {W : World} {C : Contract W} {lam M : ℝ} [Nonempty C.State]
    {G : Finset W.Being} {lN lF : C.Law} {κ : C.State → ℝ} {d : ℝ} (h : Succession.ForcedShare C G lN lF κ d)
    (hP : Repaid C G lam lF lN) (hlam : 1 ≤ lam) (hM : ∀ (s : C.State), C.lossOf G lF lN s ≤ M)
    (hcov : (lam - 1) * M < d) : ¬C.Justified lF :=
  bare% Migrate.SuccessionW.ForcedShare.not_justified_reach

theorem Succession.minority_default_not_justified {W : World} {C : Contract W} {lam M : ℝ} {ι : Type*}
    {α : Type*} [DecidableEq α] [Nonempty C.State] {G : Finset W.Being} (hlam : 1 ≤ lam) {D : Finset ι}
    {wish : ι → α} {k : ℝ} {lDef : α → C.Law} {d d' : α} (hP : Repaid C G lam (lDef d') (lDef d)) {κ : C.State → ℝ}
    (htot : ∀ (x : α) (s : C.State), C.total G (lDef x) s = κ s - Succession.defaultCost D wish k x)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare (lDef d') s b ≤ C.welfare (lDef d) s b)
    (hM : ∀ (s : C.State), C.lossOf G (lDef d') (lDef d) s ≤ M)
    (hcov : (lam - 1) * M < Succession.defaultCost D wish k d' - Succession.defaultCost D wish k d)
    : ¬C.Justified (lDef d') :=
  bare% Migrate.SuccessionW.minority_default_not_justified_reach

theorem Transport.nauticalFault_not_justified {W : World} {C : Contract W} {lam : ℝ} [DecidableEq W.Being]
    {x y : W.Being} {lE lL : C.Law} {κ c c' L : C.State → ℝ} (h : C.JointCost x y lE lL κ c c') (hxy : x ≠ y)
    (hP : Repaid C {x, y} lam lE lL) (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf {x, y} lE lL s ≤ L s)
    (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ c s - c' s) (hstr : ∃ s, (lam - 1) * L s < c s - c' s)
    : ¬C.Justified lE :=
  bare% Migrate.TransportW.nauticalFault_not_justified_reach

theorem Transport.unlimitedCargo_not_justified {W : World} {C : Contract W} {lam : ℝ} [DecidableEq W.Being]
    {x y : W.Being} {lU lD : C.Law} {κ c c' L : C.State → ℝ} (h : C.JointCost x y lU lD κ c c') (hxy : x ≠ y)
    (hP : Repaid C {x, y} lam lU lD) (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf {x, y} lU lD s ≤ L s)
    (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ c s - c' s) (hstr : ∃ s, (lam - 1) * L s < c s - c' s)
    : ¬C.Justified lU :=
  bare% Migrate.TransportW.unlimitedCargo_not_justified_reach

end Lex.BareTransfers
