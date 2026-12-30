import Lex.BareTransfersTool
import Lex.Migrate.BasicIncomeW
import Lex.Migrate.BenchmarkGapsIIW
import Lex.Migrate.BequestJointW
import Lex.Migrate.CyberspaceW
import Lex.Migrate.ExportRenewalW
import Lex.Migrate.MarketFailuresTUW
import Lex.Migrate.MarketFailuresW
import Lex.Migrate.QuickWinsW
import Lex.Migrate.SocialInsuranceW
import Lex.Migrate.TaxBasesW
import Lex.Migrate.TaxFinanceW
import Lex.Migrate.TaxInternationalW
import Lex.Migrate.TaxW
import Lex.Migrate.TradeIIW
import Lex.StatusLifts
import Lex.TaxSchedules

namespace Lex.BareTransfers

open Finset Lex.Contract

theorem BasicIncome.dividend_before_needs_not_justified {W : World} {C : Contract W} {lam : ℝ} [Nonempty C.State]
    {G : Finset W.Being} (hlam : 1 ≤ lam) {lD l0 : C.Law} (hP : Repaid C G lam lD l0) {X R D D' M : ℝ}
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lD s b ≤ C.welfare l0 s b)
    (hacc : ∀ (s : C.State), C.total G lD s + BasicIncome.divBurden X R D' = C.total G l0 s
      + BasicIncome.divBurden X R D)
    (hM : ∀ (s : C.State), C.lossOf G lD l0 s ≤ M)
    (hcov : (lam - 1) * M < BasicIncome.divBurden X R D' - BasicIncome.divBurden X R D) : ¬C.Justified lD :=
  bare% Migrate.BasicIncomeW.dividend_before_needs_not_justified_reach

theorem BenchmarkGapsII.rate_not_justified {W : World} {C : Contract W} [Nonempty C.State] {ι : Type*} [Fintype ι]
    {k : ι → ℝ} {η ω β lam M : ℝ} {G : Finset W.Being} {inhL : ℝ → C.Law} {κ : C.State → ℝ}
    (hout : ∀ (τ τ' : ℝ) (s : C.State), ∀ b ∉ G, C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ (τ : ℝ) (s : C.State), C.total G (inhL τ) s = κ s + ∑ i, BenchmarkGapsII.famTot η ω β (k i) τ) {τ : ℝ}
    (hP : Repaid C G lam (inhL τ) (inhL (BenchmarkGapsII.tauStar η ω β)))
    (hM : ∀ (s : C.State), C.lossOf G (inhL τ) (inhL (BenchmarkGapsII.tauStar η ω β)) s ≤ M)
    (hcov : max (lam - 1) 0 * M < ∑ i, BenchmarkGapsII.famTot η ω β (k i) (BenchmarkGapsII.tauStar η ω β)
      - ∑ i, BenchmarkGapsII.famTot η ω β (k i) τ)
    : ¬C.Justified (inhL τ) :=
  bare% Migrate.BenchmarkGapsIIW.rate_not_justified_W

theorem BenchmarkGapsII.zero_rate_not_justified {W : World} {C : Contract W} [Nonempty C.State] {ι : Type*}
    [Fintype ι] {k : ι → ℝ} {β lam M : ℝ} {G : Finset W.Being} {inhL : ℝ → C.Law} {κ : C.State → ℝ}
    (hP : Repaid C G lam (inhL 0) (inhL (BenchmarkGapsII.tauStar 1 1 β)))
    (hout : ∀ (τ τ' : ℝ) (s : C.State), ∀ b ∉ G, C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ (τ : ℝ) (s : C.State), C.total G (inhL τ) s = κ s + ∑ i, BenchmarkGapsII.famTot 1 1 β (k i) τ)
    (hM : ∀ (s : C.State), C.lossOf G (inhL 0) (inhL (BenchmarkGapsII.tauStar 1 1 β)) s ≤ M)
    (hcov : max (lam - 1) 0 * M < ∑ i, BenchmarkGapsII.famTot 1 1 β (k i) (BenchmarkGapsII.tauStar 1 1 β)
      - ∑ i, BenchmarkGapsII.famTot 1 1 β (k i) 0)
    : ¬C.Justified (inhL 0) :=
  bare% Migrate.BenchmarkGapsIIW.zero_rate_not_justified_W

theorem BequestJoint.rate_not_justified {W : World} {C : Contract W} {ι : Type*} [Fintype ι] {lam : ℝ}
    [Nonempty C.State] {A k : ι → ℝ} {β : ℝ} {σ : ℝ → ℝ} {G : Finset W.Being} {inhL : ℝ → C.Law} {κ : C.State → ℝ}
    {M : ℝ} (hlam : 1 ≤ lam)
    (hout : ∀ (τ τ' : ℝ) (s : C.State), ∀ b ∉ G, C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ (τ : ℝ) (s : C.State), C.total G (inhL τ) s = κ s + ∑ i,
      (BequestJoint.heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ
      + BequestJoint.giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ))
    {τ : ℝ} (hP : Repaid C G lam (inhL τ) (inhL (-1 / β)))
    (hM : ∀ (s : C.State), C.lossOf G (inhL τ) (inhL (-1 / β)) s ≤ M)
    (hcov : (lam - 1) * M < ∑ i, (BequestJoint.heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ
      (-1 / β)) (-1 / β) + BequestJoint.giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ (-1 /
      β)) (-1 / β)) - ∑ i, (BequestJoint.heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ
      + BequestJoint.giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ))
    : ¬C.Justified (inhL τ) :=
  bare% Migrate.BequestJointW.rate_not_justified_reach

theorem Cyberspace.dst_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lD lP : C.Law} {κ : C.State → ℝ} {σ lam M : ℝ} (h : C.SocialCost G lD lP κ σ 0) (hP : Repaid C G lam lD lP)
 (hM : ∀ (s : C.State), C.lossOf G lD lP s ≤ M) (hcov : max (lam - 1) 0 * M < σ)
    : ¬C.Justified lD :=
  bare% Migrate.CyberspaceW.dst_not_justified_W

theorem ExportRenewal.charge_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lg lB : C.Law} {κ : C.State → ℝ} {A b c a h f g lam L : ℝ} (hP : Repaid C G lam lg lB)
    (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare lg s x ≤ C.welfare lB s x)
    (hg : ∀ (s : C.State), C.total G lg s = κ s + ExportRenewal.lWorld A b c a h g f)
    (hB : ∀ (s : C.State), C.total G lB s = κ s + ExportRenewal.lWorld A b c a h (ExportRenewal.exportCharge a b h
      f) f)
    (hL : ∀ (s : C.State), C.lossOf G lg lB s ≤ L)
    (hc : Migrate.AxiomsW.CoverW lam L (ExportRenewal.lWorld A b c a h (ExportRenewal.exportCharge a b h f) f
      - ExportRenewal.lWorld A b c a h g f))
    : ¬C.Justified lg :=
  bare% Migrate.ExportRenewalW.charge_not_justified_W

theorem MarketFailures.not_justified_of_deadweight {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} {lam L : ℝ} {l l' : C.Law} (hP : Repaid C G lam l l') {S S' : ℝ}
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ (s : C.State), C.total G l s - S = C.total G l' s - S') (hL : ∀ (s : C.State), C.lossOf G l l' s ≤ L)
    (hc : Migrate.AxiomsW.CoverW lam L (S' - S)) : ¬C.Justified l :=
  bare% Migrate.MarketFailuresW.not_justified_of_deadweight_W

theorem MarketFailures.not_justified_of_wedge {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lam L : ℝ} {f : ℝ → ℝ} {x xo q₀ : ℝ} {l l' : C.Law} (hP : Repaid C G lam l l')
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ (s : C.State), C.total G l s - (f x - q₀ * x) = C.total G l' s - (f xo - q₀ * xo))
    (hL : ∀ (s : C.State), C.lossOf G l l' s ≤ L)
    (hc : Migrate.AxiomsW.CoverW lam L (f xo - q₀ * xo - (f x - q₀ * x))) : ¬C.Justified l :=
  bare% Migrate.MarketFailuresW.not_justified_of_wedge_W

theorem MarketFailuresTU.not_justified_of_total_lt {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ}
    {l l' : C.Law} (hP : Repaid C G lam l l')
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G l l' s ≤ C.total G l' s - C.total G l s)
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G l l' s < C.total G l' s - C.total G l s) : ¬C.Justified l :=
  bare% Migrate.MarketFailuresTUW.not_justified_of_total_lt_W

theorem MarketFailuresTU.total_undominated {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ} {l l' : C.Law}
    (h : C.Justified l) (hP : Repaid C G lam l l')
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G l l' s ≤ C.total G l' s - C.total G l s) (s : C.State)
    : C.total G l' s - C.total G l s ≤ max (lam - 1) 0 * C.lossOf G l l' s :=
  bare% Migrate.MarketFailuresTUW.total_undominated_W

theorem QuickWins.rebate_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lR lK : C.Law} {κ : C.State → ℝ} {c h f lam L : ℝ} (hP : Repaid C G lam lR lK)
    (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare lR s x ≤ C.welfare lK s x)
    (hR : ∀ (s : C.State), C.total G lR s = κ s + TradeII.mWorld c h 0 f)
    (hK : ∀ (s : C.State), C.total G lK s = κ s + TradeII.mWorld c h h f)
    (hL : ∀ (s : C.State), C.lossOf G lR lK s ≤ L)
    (hc : Migrate.AxiomsW.CoverW lam L (TradeII.mWorld c h h f - TradeII.mWorld c h 0 f)) : ¬C.Justified lR :=
  bare% Migrate.QuickWinsW.rebate_not_justified_W

theorem SocialInsurance.unlinked_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lX lC : C.Law} {x0 w τ v lam M : ℝ} (hP : Repaid C G lam lX lC)
    (hX : C.Surplus G k0 lX (x0 + SocialInsurance.laborSurplus w ((1 - τ) * w)))
    (hC : C.Surplus G k0 lC (x0 + SocialInsurance.laborSurplus w ((1 - τ * (1 - v)) * w)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lC s b)
    (hM : ∀ (s : C.State), C.lossOf G lX lC s ≤ M)
    (hcov : max (lam - 1) 0 * M < SocialInsurance.laborSurplus w ((1 - τ * (1 - v)) * w)
      - SocialInsurance.laborSurplus w ((1 - τ) * w))
    : ¬C.Justified lX :=
  bare% Migrate.SocialInsuranceW.unlinked_not_justified_W

theorem StatusLifts.race_not_justified {W : World} {C : Contract W} {J : Type*} [Fintype J] [Nonempty C.State]
    {G : Finset W.Being} {β κ ν : J → ℝ} (hβ : 0 < ∑ i, β i) {a d : ℝ} (hd : 0 < d) {t : J → ℝ} {κ₀ : C.State → ℝ}
    {lloc lco : C.Law} (hP : Repaid C G 1 lloc lco)
    (hloc : ∀ (s : C.State), C.total G lloc s = κ₀ s + ∑ i, StatusLifts.VH β κ ν a t i)
    (hco : ∀ (s : C.State), C.total G lco s = κ₀ s + ∑ i, StatusLifts.VH β κ ν a (fun j ↦ t j + d) i)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lloc s b ≤ C.welfare lco s b) (hν : ∀ (i : J), 1 < ν i)
    (hk : ∀ (i : J), 0 ≤ StatusLifts.kH β κ a t i) (hk' : ∃ i, 0 < StatusLifts.kH β κ a t i) : ¬C.Justified lloc :=
  bare% StatusLifts.race_not_justified_bt

theorem Tax.distorting_mix_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {l l' : C.Law} {β h R x tp τ t lam M : ℝ} (hP : Repaid C G lam l l')
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ (s : C.State), C.total G l s - Tax.surplus β h R x tp τ t = C.total G l' s - Tax.surplus β h R x h 1 0)
    (hM : ∀ (s : C.State), C.lossOf G l l' s ≤ M)
    (hcov : max (lam - 1) 0 * M < Tax.surplus β h R x h 1 0 - Tax.surplus β h R x tp τ t) : ¬C.Justified l :=
  bare% Migrate.TaxW.distorting_mix_not_justified_W

theorem TaxBases.excise_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lam L : ℝ}
 {β h R x tp τ t : ℝ} {l l' : C.Law} (hP : Repaid C G lam l l')
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ (s : C.State), C.total G l s - Tax.surplus β h R x tp τ t = C.total G l' s - Tax.surplus β h R x h τ t)
    (hL : ∀ (s : C.State), C.lossOf G l l' s ≤ L)
    (hc : Migrate.AxiomsW.CoverW lam L (Tax.surplus β h R x h τ t - Tax.surplus β h R x tp τ t)) : ¬C.Justified l :=
  bare% Migrate.TaxBasesW.excise_not_justified_W

theorem TaxBases.pigou_exact_not_justified_flat {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lam L : ℝ} {β h R x τ t tp' t' : ℝ} {l l' : C.Law} (hP : Repaid C G lam l l')
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ (s : C.State), C.total G l s - Tax.surplus β h R x h τ t = C.total G l' s
      - Tax.surplus β h R x tp' τ t')
    (hL : ∀ (s : C.State), C.lossOf G l l' s ≤ L)
    (hc : Migrate.AxiomsW.CoverW lam L (Tax.surplus β h R x tp' τ t' - Tax.surplus β h R x h τ t)) : ¬C.Justified l :=
  bare% Migrate.TaxBasesW.pigou_exact_not_justified_flat_W

theorem TaxFinance.no_costly_structuring {W : World} {C : Contract W} {lam : ℝ} [Nonempty C.State]
    {G : Finset W.Being} (hlam : 1 ≤ lam) {l l' : C.Law} (hP : Repaid C G lam l l') {S k M : ℝ}
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ (s : C.State), C.total G l s - (S - k) = C.total G l' s - S)
    (hM : ∀ (s : C.State), C.lossOf G l l' s ≤ M) (hcov : (lam - 1) * M < k) : ¬C.Justified l :=
  bare% Migrate.TaxFinanceW.no_costly_structuring_reach

theorem TaxInternational.costlier_rule_not_justified {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} {l l' : C.Law} {cA cR lam M : ℝ} (hP : Repaid C G lam l l')
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ (s : C.State), C.total G l s - -cA = C.total G l' s - -cR) (hM : ∀ (s : C.State), C.lossOf G l l' s ≤ M)
    (hcov : max (lam - 1) 0 * M < cA - cR) : ¬C.Justified l :=
  bare% Migrate.TaxInternationalW.costlier_rule_not_justified_W

theorem TaxInternational.deferral_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {l l' : C.Law} {a₁ a₂ K τ r lam M : ℝ} {n : ℕ} (hP : Repaid C G lam l l')
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ (s : C.State), C.total G l s - TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K (τ
      - τ / (1 + r) ^ n)) = C.total G l' s - TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K 0))
    (hM : ∀ (s : C.State), C.lossOf G l l' s ≤ M)
    (hcov : max (lam - 1) 0 * M < TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K 0)
      - TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K (τ - τ / (1 + r) ^ n)))
    : ¬C.Justified l :=
  bare% Migrate.TaxInternationalW.deferral_not_justified_W

theorem TaxInternational.exit_charge_not_justified {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} {l l' : C.Law} {g F x lam M : ℝ} (hP : Repaid C G lam l l')
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ (s : C.State), C.total G l s - TaxInternational.exitW g F x = C.total G l' s
      - TaxInternational.exitW g F F)
    (hM : ∀ (s : C.State), C.lossOf G l l' s ≤ M)
    (hcov : max (lam - 1) 0 * M < TaxInternational.exitW g F F - TaxInternational.exitW g F x) : ¬C.Justified l :=
  bare% Migrate.TaxInternationalW.exit_charge_not_justified_W

theorem TaxInternational.national_rule_not_justified {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} {l l' : C.Law} {a₁ a₂ s K lam M : ℝ} (hP : Repaid C G lam l l')
    (hout : ∀ (st : C.State), ∀ b ∉ G, C.welfare l st b ≤ C.welfare l' st b)
    (hacc : ∀ (st : C.State), C.total G l st - TaxInternational.worldY a₁ a₂ K (a₁ - (1
      - s) * a₂) = C.total G l' st - TaxInternational.worldY a₁ a₂ K (a₁ - a₂))
    (hM : ∀ (st : C.State), C.lossOf G l l' st ≤ M)
    (hcov : max (lam - 1) 0 * M < TaxInternational.worldY a₁ a₂ K (a₁ - a₂) - TaxInternational.worldY a₁ a₂ K (a₁
      - (1 - s) * a₂))
    : ¬C.Justified l :=
  bare% Migrate.TaxInternationalW.national_rule_not_justified_W

theorem TaxInternational.reach_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {l l' : C.Law} {μ θ t R c lam M : ℝ} (hP : Repaid C G lam l l')
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ (s : C.State), C.total G l s - -(μ * ((1 - θ) * (t * R))) = C.total G l' s - -c)
    (hM : ∀ (s : C.State), C.lossOf G l l' s ≤ M) (hcov : max (lam - 1) 0 * M < μ * ((1 - θ) * (t * R)) - c)
    : ¬C.Justified l :=
  bare% Migrate.TaxInternationalW.reach_not_justified_W

theorem TaxInternational.wedge_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {l l' : C.Law} {a₁ a₂ K d lam M : ℝ} (hP : Repaid C G lam l l')
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ (s : C.State), C.total G l s - TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K d)
      = C.total G l' s - TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K 0))
    (hM : ∀ (s : C.State), C.lossOf G l l' s ≤ M)
    (hcov : max (lam - 1) 0 * M < TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K 0)
      - TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K d))
    : ¬C.Justified l :=
  bare% Migrate.TaxInternationalW.wedge_not_justified_W

theorem TaxSchedules.above_band_not_justified {W : World} {C : Contract W} [Nonempty C.State] [DecidableEq W.Being]
    {H V : Finset W.Being} (hHV : Disjoint H V) (hcard : #H = #V) (hH0 : H.Nonempty) {inhL : ℝ → C.Law}
    {base : W.Being → ℝ} {θ A k β σ lam τ τ' : ℝ} (hP : Repaid C (H ∪ V) lam (inhL τ) (inhL τ')) (hlam : 1 ≤ lam)
    (hk : 0 < k)
    (hH : ∀ (t : ℝ) (s : C.State), ∀ b ∈ H, C.welfare (inhL t) s b = base b + BequestFinite.heirE θ A k A k β σ t)
    (hV : ∀ (t : ℝ) (s : C.State), ∀ b ∈ V, C.welfare (inhL t) s b = base b + BequestFinite.giverE θ A k A k β σ t)
    (hout : ∀ (s : C.State), ∀ b ∉ H ∪ V, C.welfare (inhL τ) s b ≤ C.welfare (inhL τ') s b)
    (hτ : -1 < lam * (β * (θ * τ))) (hτ' : lam * (β * (θ * τ')) = -1) : ¬C.Justified (inhL τ) :=
  bare% TaxSchedules.above_band_not_justified

theorem TaxSchedules.alike_costly_not_justified {W : World} {C : Contract W} [Nonempty C.State] [DecidableEq W.Being]
    {H V : Finset W.Being} (hHV : Disjoint H V) (hcard : #H = #V) (hH0 : H.Nonempty) {inhL : ℝ → C.Law}
    {base : W.Being → ℝ} {θ A k β σ lam τ τ' : ℝ} (hP : Repaid C (H ∪ V) lam (inhL τ) (inhL τ'))
    (hH : ∀ (t : ℝ) (s : C.State), ∀ b ∈ H, C.welfare (inhL t) s b = base b + BequestFinite.heirE θ A k A k β σ t)
    (hV : ∀ (t : ℝ) (s : C.State), ∀ b ∈ V, C.welfare (inhL t) s b = base b + BequestFinite.giverE θ A k A k β σ t)
    (hout : ∀ (s : C.State), ∀ b ∉ H ∪ V, C.welfare (inhL τ) s b ≤ C.welfare (inhL τ') s b)
    (hgt : (lam - 1) * (max (BequestFinite.heirE θ A k A k β σ τ - BequestFinite.heirE θ A k A k β σ τ') 0
      + max (BequestFinite.giverE θ A k A k β σ τ - BequestFinite.giverE θ A k A k β σ τ') 0)
      < BequestFinite.heirE θ A k A k β σ τ' + BequestFinite.giverE θ A k A k β σ τ'
      - (BequestFinite.heirE θ A k A k β σ τ + BequestFinite.giverE θ A k A k β σ τ))
    : ¬C.Justified (inhL τ) :=
  bare% TaxSchedules.alike_costly_not_justified

theorem TaxSchedules.below_band_not_justified {W : World} {C : Contract W} [Nonempty C.State] [DecidableEq W.Being]
    {H V : Finset W.Being} (hHV : Disjoint H V) (hcard : #H = #V) (hH0 : H.Nonempty) {inhL : ℝ → C.Law}
    {base : W.Being → ℝ} {θ A k β σ lam τ τ' : ℝ} (hP : Repaid C (H ∪ V) lam (inhL τ) (inhL τ')) (hlam : 1 ≤ lam)
    (hk : 0 < k)
    (hH : ∀ (t : ℝ) (s : C.State), ∀ b ∈ H, C.welfare (inhL t) s b = base b + BequestFinite.heirE θ A k A k β σ t)
    (hV : ∀ (t : ℝ) (s : C.State), ∀ b ∈ V, C.welfare (inhL t) s b = base b + BequestFinite.giverE θ A k A k β σ t)
    (hout : ∀ (s : C.State), ∀ b ∉ H ∪ V, C.welfare (inhL τ) s b ≤ C.welfare (inhL τ') s b) (hτ : β * (θ * τ) < -lam)
    (hτ' : β * (θ * τ') = -lam) : ¬C.Justified (inhL τ) :=
  bare% TaxSchedules.below_band_not_justified

theorem TradeII.border_charge_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lB lH : C.Law} {κ : C.State → ℝ} {c h b lam M : ℝ} (hP : Repaid C G lam lB lH)
    (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare lB s x ≤ C.welfare lH s x)
    (hlB : ∀ (s : C.State), C.total G lB s = κ s + TradeII.mWorld c h h b)
    (hlH' : ∀ (s : C.State), C.total G lH s = κ s + TradeII.mWorld c h h h)
    (hM : ∀ (s : C.State), C.lossOf G lB lH s ≤ M)
    (hcov : max (lam - 1) 0 * M < TradeII.mWorld c h h h - TradeII.mWorld c h h b) : ¬C.Justified lB :=
  bare% Migrate.TradeIIW.border_charge_not_justified_W

end Lex.BareTransfers
