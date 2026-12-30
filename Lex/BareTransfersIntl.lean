import Lex.BareTransfersTool
import Lex.Clauses.Intl_2
import Lex.Migrate.BenchmarkGapsIIW
import Lex.Migrate.CulturalPropertyW
import Lex.Migrate.HumanRightsW
import Lex.Migrate.IPIIW
import Lex.Migrate.ImmigrationW
import Lex.Migrate.MarketFailuresTUW
import Lex.Migrate.PolitiesSignsW
import Lex.Migrate.PolitiesW
import Lex.Migrate.SecuritiesW
import Lex.Migrate.TradeIIW
import Lex.Migrate.TreatiesW

namespace Lex.BareTransfers

open Finset Lex.Contract

theorem BenchmarkGapsII.nash_not_justified {W : World} {C : Contract W} {J : Type*} [Fintype J] [Nonempty C.State]
    {G : Finset W.Being} {lx lo : C.Law} {κ : C.State → ℝ} {a lam M : ℝ} {m e x xs : J → ℝ}
    (hP : Repaid C G lam lx lo)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ (s : C.State), C.total G lx s = κ s + BenchmarkGapsII.wW a m e x)
    (ho : ∀ (s : C.State), C.total G lo s = κ s + BenchmarkGapsII.wW a m e xs)
    (hM : ∀ (s : C.State), C.lossOf G lx lo s ≤ M)
    (hcov : max (lam - 1) 0 * M < BenchmarkGapsII.wW a m e xs - BenchmarkGapsII.wW a m e x) : ¬C.Justified lx :=
  bare% Migrate.BenchmarkGapsIIW.nash_not_justified_W

theorem BenchmarkGapsII.profile_not_justified {W : World} {C : Contract W} {J : Type*} [Fintype J]
    [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law} {κ : C.State → ℝ} {a lam M : ℝ} {m e x xs : J → ℝ}
    (hP : Repaid C G lam lx lo)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ (s : C.State), C.total G lx s = κ s + BenchmarkGapsII.wW a m e x)
    (ho : ∀ (s : C.State), C.total G lo s = κ s + BenchmarkGapsII.wW a m e xs)
    (hM : ∀ (s : C.State), C.lossOf G lx lo s ≤ M)
    (hcov : max (lam - 1) 0 * M < BenchmarkGapsII.wW a m e xs - BenchmarkGapsII.wW a m e x) : ¬C.Justified lx :=
  bare% Migrate.BenchmarkGapsIIW.profile_not_justified_W

theorem BenchmarkGapsII.uniform_not_justified {W : World} {C : Contract W} {J : Type*} [Fintype J]
    [Nonempty C.State] {G : Finset W.Being} {lu lo : C.Law} {κ : C.State → ℝ} {a u lam M : ℝ} {m e xs : J → ℝ}
    (hP : Repaid C G lam lu lo)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lu s b ≤ C.welfare lo s b)
    (hx : ∀ (s : C.State), C.total G lu s = κ s + BenchmarkGapsII.wW a m e fun _ ↦ u)
    (ho : ∀ (s : C.State), C.total G lo s = κ s + BenchmarkGapsII.wW a m e xs)
    (hM : ∀ (s : C.State), C.lossOf G lu lo s ≤ M)
    (hcov : max (lam - 1) 0 * M < BenchmarkGapsII.wW a m e xs - BenchmarkGapsII.wW a m e fun _ ↦ u)
    : ¬C.Justified lu :=
  bare% Migrate.BenchmarkGapsIIW.uniform_not_justified_W

theorem Clauses.I3_2c_fix_void {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ} {l l' : C.Law}
    [Nonempty C.State] (hP : Repaid C G lam l l')
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (h : ∀ (s : C.State), Clauses.I3_2c_fix lam (C.lossOf G l l' s) (C.gainOf G l l' s)) : ¬C.Justified l :=
  bare% Clauses.I3_2c_fix_void

theorem CulturalProperty.stolenWork_owner_wins {W : World} {C : Contract W} {lam : ℝ} [Nonempty C.State]
    [DecidableEq W.Being] {o bu : W.Being} (hlam : 1 ≤ lam) {lKeep lReturn : C.Law}
    (hP : Repaid C {o, bu} lam lKeep lReturn) {κ : C.State → ℝ} {k a L M : ℝ}
    (hout : ∀ (s : C.State), ∀ c ∉ ({o, bu} : Finset W.Being), C.welfare lKeep s c ≤ C.welfare lReturn s c)
    (hK : ∀ (s : C.State), C.total {o, bu} lKeep s = κ s - PropertyII.borne a L)
    (hRt : ∀ (s : C.State), C.total {o, bu} lReturn s = κ s - PropertyII.borne k L)
    (hM : ∀ (s : C.State), C.lossOf {o, bu} lKeep lReturn s ≤ M)
    (hcov : (lam - 1) * M < PropertyII.borne a L - PropertyII.borne k L) : ¬C.Justified lKeep :=
  bare% Migrate.CulturalPropertyW.stolenWork_owner_wins_reach

theorem HumanRights.quotas_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {l l' : C.Law} {κ0 : C.State → ℝ} {cFixed cMarket lam M : ℝ} (hP : Repaid C G lam l l')
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ (s : C.State), C.total G l s = κ0 s - cFixed) (hl'' : ∀ (s : C.State), C.total G l' s = κ0 s - cMarket)
    (hM : ∀ (s : C.State), C.lossOf G l l' s ≤ M) (hcov : max (lam - 1) 0 * M < cFixed - cMarket) : ¬C.Justified l :=
  bare% Migrate.HumanRightsW.quotas_not_justified_W

open Classical in

theorem HumanRights.return_rejected_with_sharing {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}
    {b : W.Being} {H : C.State → ℝ} {lam : ℝ} (hP : Repaid C G lam l l') (hb : b ∈ G)
    (hout : ∀ (s : C.State), ∀ c ∉ G, C.welfare l s c ≤ C.welfare l' s c)
    (hgain : ∀ (s : C.State), H s ≤ C.welfare l' s b - C.welfare l s b)
    (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G l l' s + ∑ c ∈ G.erase b, (C.welfare l s c
      - C.welfare l' s c) ≤ H s)
    (hstrict : ∃ s, (lam - 1) * C.lossOf G l l' s + ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) < H s)
    : ¬C.Justified l :=
  bare% Migrate.HumanRightsW.return_rejected_with_sharing_W

theorem IPII.term_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {κ : C.State → ℝ} {lam M : ℝ}
    [Nonempty C.State] {lX lH : C.Law} {a c X : ℝ} (hP : Repaid C G lam lX lH) (hlam : 1 ≤ lam)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lH s b)
    (hlX : ∀ (s : C.State), C.total G lX s = κ s + IPII.worldWelfare a c X)
    (hlH' : ∀ (s : C.State), C.total G lH s = κ s + IPII.worldWelfare a c (a - c))
    (hM : ∀ (s : C.State), C.lossOf G lX lH s ≤ M)
    (hcov : (lam - 1) * M < IPII.worldWelfare a c (a - c) - IPII.worldWelfare a c X) : ¬C.Justified lX :=
  bare% Migrate.IPIIW.term_not_justified_reach

theorem Immigration.free_entry_not_justified {W : World} {C : Contract W} [Nonempty C.State] {ι : Type*}
    {G : Finset W.Being} {k0 : C.State → ℝ} {lF lC : C.Law} {N : Finset ι} {v e : ι → ℝ} {lam M : ℝ}
    (hP : Repaid C G lam lF lC) (hF : C.Surplus G k0 lF (Immigration.admitSurplus N v e))
    (hC : C.Surplus G k0 lC (Immigration.chargeSurplus N v e))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lF s b ≤ C.welfare lC s b)
    (hM : ∀ (s : C.State), C.lossOf G lF lC s ≤ M)
    (hcov : max (lam - 1) 0 * M < Immigration.chargeSurplus N v e - Immigration.admitSurplus N v e)
    : ¬C.Justified lF :=
  bare% Migrate.ImmigrationW.free_entry_not_justified_W

theorem Immigration.quota_not_justified {W : World} {C : Contract W} [Nonempty C.State] {ι : Type*}
    {G : Finset W.Being} {k0 : C.State → ℝ} {lQ lC : C.Law} {N S : Finset ι} {v e : ι → ℝ} {lam M : ℝ}
    (hP : Repaid C G lam lQ lC) (hQ : C.Surplus G k0 lQ (Immigration.admitSurplus S v e))
    (hC : C.Surplus G k0 lC (Immigration.chargeSurplus N v e))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lQ s b ≤ C.welfare lC s b)
    (hM : ∀ (s : C.State), C.lossOf G lQ lC s ≤ M)
    (hcov : max (lam - 1) 0 * M < Immigration.chargeSurplus N v e - Immigration.admitSurplus S v e)
    : ¬C.Justified lQ :=
  bare% Migrate.ImmigrationW.quota_not_justified_W

theorem MarketFailuresTU.Externality.not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ}
    {lf lp : C.Law} {b : W.Being} {lvl : C.Action → ℝ} {π H : ℝ → ℝ} {κ qs : ℝ}
    (hE : MarketFailures.Externality C G lf lp b lvl π H κ qs) (hP : Repaid C G lam lf lp)
    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lf lp s ≤ C.total G lp s - C.total G lf s)
    (hcs : ∀ (s : C.State), C.total G lf s < C.total G lp s → max (lam - 1) 0 * C.lossOf G lf lp s
      < C.total G lp s - C.total G lf s)
    : ¬C.Justified lf :=
  bare% Migrate.MarketFailuresTUW.Externality.not_justified_W

open Classical in

theorem Polities.secession_by_part_rejected {W : World} {C : Contract W} [Nonempty C.State] {S R : Finset W.Being}
    {lam : ℝ} (hS : S.Nonempty) {lU lX : C.Law} (hP : Repaid C (S ∪ R) lam lX lU)
    (hgain : ∀ b ∈ S, C.expWelfare lU b < C.expWelfare lX b)
    (hout : ∀ (s : C.State), ∀ b ∉ S ∪ R, C.welfare lX s b ≤ C.welfare lU s b)
    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf (S ∪ R) lX lU s < C.total (S ∪ R) lU s - C.total (S ∪ R) lX s)
    : 0 < C.margin S lX lU ∧ ¬C.Justified lX :=
  bare% Migrate.PolitiesW.secession_by_part_rejected_W

open Classical in

theorem PolitiesSigns.secession_by_part_rejected_signs {W : World} {C : Contract W} {lam : ℝ} [Nonempty C.State]
    {S R : Finset W.Being} {gS rL : ℝ} (hd : Disjoint S R) (hS : S.Nonempty) {lU lX : C.Law}
    (hP : Repaid C (S ∪ R) lam lX lU) (hgain : ∀ b ∈ S, C.expWelfare lU b < C.expWelfare lX b)
    (hout : ∀ (s : C.State), ∀ b ∉ S ∪ R, C.welfare lX s b ≤ C.welfare lU s b)
    (hSs : ∀ (s : C.State), ∀ b ∈ S, C.welfare lU s b ≤ C.welfare lX s b)
    (hRs : ∀ (s : C.State), ∀ b ∈ R, C.welfare lX s b ≤ C.welfare lU s b)
    (hgS : ∀ (s : C.State), C.total S lX s - C.total S lU s = gS)
    (hrL : ∀ (s : C.State), C.total R lU s - C.total R lX s = rL) (hc : Migrate.AxiomsW.CoverW lam gS (rL - gS))
    : 0 < C.margin S lX lU ∧ ¬C.Justified lX :=
  bare% Migrate.PolitiesSignsW.secession_by_part_rejected_signs_W

open Classical in

theorem PolitiesSigns.veto_by_remainder_rejected_signs {W : World} {C : Contract W} {lam : ℝ} [Nonempty C.State]
    {S R : Finset W.Being} {gS rL : ℝ} (hd : Disjoint R S) (hR : R.Nonempty) {lU lX : C.Law}
    (hP : Repaid C (R ∪ S) lam lU lX) (hkeep : ∀ b ∈ R, C.expWelfare lX b < C.expWelfare lU b)
    (hout : ∀ (s : C.State), ∀ b ∉ R ∪ S, C.welfare lU s b ≤ C.welfare lX s b)
    (hRs : ∀ (s : C.State), ∀ b ∈ R, C.welfare lX s b ≤ C.welfare lU s b)
    (hSs : ∀ (s : C.State), ∀ b ∈ S, C.welfare lU s b ≤ C.welfare lX s b)
    (hrL : ∀ (s : C.State), C.total R lU s - C.total R lX s = rL)
    (hgS : ∀ (s : C.State), C.total S lX s - C.total S lU s = gS) (hc : Migrate.AxiomsW.CoverW lam rL (gS - rL))
    : 0 < C.margin R lU lX ∧ ¬C.Justified lU :=
  bare% Migrate.PolitiesSignsW.veto_by_remainder_rejected_signs_W

theorem Securities.single_procedure_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*}
    {I : Finset ι} {base : C.State → ℝ} {lam : ℝ} {lT lS : C.Law} {v : C.State → ι → ℝ}
    (hTr : C.Alloc G lT I base v fun _ _ ↦ False) (hS : C.Alloc G lS I base v fun s i ↦ 0 < v s i)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lT s b ≤ C.welfare lS s b) (hP : Repaid C G lam lT lS)

    (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lT lS s ≤ ∑ i ∈ I, gated (0 < v s i) (v s i)
      - ∑ i ∈ I, gated False (v s i))
    (hgt : ∃ s, (lam - 1) * C.lossOf G lT lS s < ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated False (v s i))
    : ¬C.Justified lT :=
  bare% Migrate.SecuritiesW.single_procedure_not_justified_W

theorem TradeII.discrimination_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lD lM : C.Law} {κ : C.State → ℝ} {p t₁ t₂ lam M : ℝ} (hP : Repaid C G lam lD lM)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lD s b ≤ C.welfare lM s b)
    (hlD : ∀ (s : C.State), C.total G lD s = κ s + -TradeII.supplyCost (p - t₁) (p - t₂))
    (hlM' : ∀ (s : C.State), C.total G lM s = κ s + -TradeII.supplyCost (p - (t₁ + t₂) / 2) (p - (t₁ + t₂) / 2))
    (hM : ∀ (s : C.State), C.lossOf G lD lM s ≤ M)
    (hcov : max (lam - 1) 0 * M < TradeII.supplyCost (p - t₁) (p - t₂) - TradeII.supplyCost (p - (t₁ + t₂) / 2) (p
      - (t₁ + t₂) / 2))
    : ¬C.Justified lD :=
  bare% Migrate.TradeIIW.discrimination_not_justified_W

theorem TradeII.duty_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lD lF : C.Law} {κ : C.State → ℝ} {α pw t lam M : ℝ} (hP : Repaid C G lam lD lF)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lD s b ≤ C.welfare lF s b)
    (hlD : ∀ (s : C.State), C.total G lD s = κ s + International.tariffSurplus α pw t)
    (hlF' : ∀ (s : C.State), C.total G lF s = κ s + International.tariffSurplus α pw 0)
    (hM : ∀ (s : C.State), C.lossOf G lD lF s ≤ M)
    (hcov : max (lam - 1) 0 * M < International.tariffSurplus α pw 0 - International.tariffSurplus α pw t)
    : ¬C.Justified lD :=
  bare% Migrate.TradeIIW.duty_not_justified_W

theorem TradeII.largeTariff_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lT lF : C.Law} {κ : C.State → ℝ} {a t lam M : ℝ} (hP : Repaid C G lam lT lF)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lT s b ≤ C.welfare lF s b)
    (hlT : ∀ (s : C.State), C.total G lT s = κ s + TradeII.worldSurplus a t)
    (hlF' : ∀ (s : C.State), C.total G lF s = κ s + TradeII.worldSurplus a 0)
    (hM : ∀ (s : C.State), C.lossOf G lT lF s ≤ M)
    (hcov : max (lam - 1) 0 * M < TradeII.worldSurplus a 0 - TradeII.worldSurplus a t) : ¬C.Justified lT :=
  bare% Migrate.TradeIIW.largeTariff_not_justified_W

theorem TradeII.manipulation_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lM lF : C.Law} {κ : C.State → ℝ} {a b t lam M : ℝ} (hP : Repaid C G lam lM lF)
    (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare lM s x ≤ C.welfare lF s x)
    (hlM : ∀ (s : C.State), C.total G lM s = κ s + (TradeII.worldSurplus a t + TradeII.exportWorld b t))
    (hlF' : ∀ (s : C.State), C.total G lF s = κ s + (TradeII.worldSurplus a 0 + TradeII.exportWorld b 0))
    (hM : ∀ (s : C.State), C.lossOf G lM lF s ≤ M)
    (hcov : max (lam - 1) 0 * M < TradeII.worldSurplus a 0 + TradeII.exportWorld b 0
      - (TradeII.worldSurplus a t + TradeII.exportWorld b t))
    : ¬C.Justified lM :=
  bare% Migrate.TradeIIW.manipulation_not_justified_W

theorem TradeII.nashTariffs_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lN lB : C.Law} {κ : C.State → ℝ} {a t lam M : ℝ} (hP : Repaid C G lam lN lB)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lB s b)
    (hlN : ∀ (s : C.State), C.total G lN s = κ s + (TradeII.payoff a t t + TradeII.payoff a t t))
    (hlB' : ∀ (s : C.State), C.total G lB s = κ s + (TradeII.payoff a 0 0 + TradeII.payoff a 0 0))
    (hM : ∀ (s : C.State), C.lossOf G lN lB s ≤ M)
    (hcov : max (lam - 1) 0 * M < TradeII.payoff a 0 0 + TradeII.payoff a 0 0 - (TradeII.payoff a t t
      + TradeII.payoff a t t))
    : ¬C.Justified lN :=
  bare% Migrate.TradeIIW.nashTariffs_not_justified_W

theorem TradeII.safeguard_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {lS lC : C.Law} {κ : C.State → ℝ} {α pw t lam M : ℝ} (hP : Repaid C G lam lS lC)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lS s b ≤ C.welfare lC s b)
    (hlS : ∀ (s : C.State), C.total G lS s = κ s + International.tariffSurplus α pw t)
    (hlC' : ∀ (s : C.State), C.total G lC s = κ s + International.tariffSurplus α pw 0)
    (hM : ∀ (s : C.State), C.lossOf G lS lC s ≤ M)
    (hcov : max (lam - 1) 0 * M < International.tariffSurplus α pw 0 - International.tariffSurplus α pw t)
    : ¬C.Justified lS :=
  bare% Migrate.TradeIIW.safeguard_not_justified_W

theorem Treaties.change_of_circumstances {W : World} {C : Contract W} {G : Finset W.Being} {lY lX : C.Law}
    {y : W.Being} {c : W.Being → ℝ} (hP : PaidSure C G lX c)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lY s b ≤ C.welfare lX s b)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lY s b ≤ C.mass * c b) (hy : y ∈ G) {s₁ s₂ : C.State}
    (hrisk : C.welfare lY s₁ y ≠ C.welfare lY s₂ y) : ¬C.Justified lY :=
  bare% Migrate.TreatiesW.change_of_circumstances_W

end Lex.BareTransfers
