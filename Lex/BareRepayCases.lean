import Lex.BareRepayGain
import Lex.BareTransfersIP
import Lex.BareTransfersMore

namespace Lex.BareRepay

open Finset Lex.Contract Lex.BareTransfers

macro "countc" : tactic => `(tactic| first | exact le_rfl | linarith | (ring_nf; exact le_rfl) | (ring_nf; linarith) | (simp only [Migrate.ReachA.allocGain] at *; first | exact le_rfl | linarith) | nlinarith)

theorem BasicIncome.dividend_before_needs_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lD l0 : C.Law} {X R D D' : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lD l0) (hD
    : ∑ s ∈ C.states, C.prob s * (BasicIncome.divBurden X R D' - BasicIncome.divBurden X R D) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l0 s -
    C.total G lD s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (BasicIncome.divBurden X R D' -
    BasicIncome.divBurden X R D)) : ¬ C.Justified lD ∧ ∀ cap, ¬ C.JustifiedAPG cap lD :=
  rejected hP hD hw

theorem BenchmarkGapsII.nash_not_justified
    {W : World} {C : Contract W} {J : Type*} [Fintype J] {G : Finset W.Being} {lx lo : C.Law} {a : ℝ} {m e x xs : J → ℝ} {lost : C.State →
    ℝ} (hP : PaidBack C G lost lx lo) (hD : ∑ s ∈ C.states, C.prob s * ((BenchmarkGapsII.wW a m e xs) - (BenchmarkGapsII.wW a m e x)) ≤ ∑ s
    ∈ C.states, C.prob s * (C.total G lo s - C.total G lx s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s *
    (BenchmarkGapsII.wW a m e xs - BenchmarkGapsII.wW a m e x)) : ¬ C.Justified lx ∧ ∀ cap, ¬ C.JustifiedAPG cap lx :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem BenchmarkGapsII.profile_not_justified
    {W : World} {C : Contract W} {J : Type*} [Fintype J] {G : Finset W.Being} {lx lo : C.Law} {a : ℝ} {m e x xs : J → ℝ} {lost : C.State →
    ℝ} (hP : PaidBack C G lost lx lo) (hD : ∑ s ∈ C.states, C.prob s * ((BenchmarkGapsII.wW a m e xs) - (BenchmarkGapsII.wW a m e x)) ≤ ∑ s
    ∈ C.states, C.prob s * (C.total G lo s - C.total G lx s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s *
    (BenchmarkGapsII.wW a m e xs - BenchmarkGapsII.wW a m e x)) : ¬ C.Justified lx ∧ ∀ cap, ¬ C.JustifiedAPG cap lx :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem BenchmarkGapsII.rate_not_justified
    {W : World} {C : Contract W} {ι : Type*} [Fintype ι] {k : ι → ℝ} {η ω β : ℝ} {G : Finset W.Being} {inhL : ℝ → C.Law} {lost : C.State →
    ℝ} {τ : ℝ} (hP : PaidBack C G lost (inhL τ) (inhL (BenchmarkGapsII.tauStar η ω β))) (hD : ∑ s ∈ C.states, C.prob s * (∑ i,
    BenchmarkGapsII.famTot η ω β (k i) (BenchmarkGapsII.tauStar η ω β) - ∑ i, BenchmarkGapsII.famTot η ω β (k i) τ) ≤ ∑ s ∈ C.states, C.prob
    s * (C.total G (inhL (BenchmarkGapsII.tauStar η ω β)) s - C.total G (inhL τ) s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈
    C.states, C.prob s * (∑ i, BenchmarkGapsII.famTot η ω β (k i) (BenchmarkGapsII.tauStar η ω β) - ∑ i, BenchmarkGapsII.famTot η ω β (k i)
    τ)) : ¬ C.Justified (inhL τ) ∧ ∀ cap, ¬ C.JustifiedAPG cap (inhL τ) :=
  rejected hP hD hw

theorem BenchmarkGapsII.uniform_not_justified
    {W : World} {C : Contract W} {J : Type*} [Fintype J] {G : Finset W.Being} {lu lo : C.Law} {a u : ℝ} {m e xs : J → ℝ} {lost : C.State →
    ℝ} (hP : PaidBack C G lost lu lo) (hD : ∑ s ∈ C.states, C.prob s * ((BenchmarkGapsII.wW a m e xs) - (BenchmarkGapsII.wW a m e fun _ ↦
    u)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lo s - C.total G lu s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s *
    (BenchmarkGapsII.wW a m e xs - BenchmarkGapsII.wW a m e fun _ ↦ u)) : ¬ C.Justified lu ∧ ∀ cap, ¬ C.JustifiedAPG cap lu :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem not_justified_of_total
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {x y : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost l l') (hD : ∑ s
    ∈ C.states, C.prob s * ((y) - (x)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l' s - C.total G l s)) (hw : ∑ s ∈ C.states, C.prob s * lost
    s < ∑ s ∈ C.states, C.prob s * (y - x)) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem costlier_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {x y : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost l l') (hD : ∑ s
    ∈ C.states, C.prob s * ((-(y)) - (-(x))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l' s - C.total G l s)) (hw : ∑ s ∈ C.states, C.prob s *
    lost s < ∑ s ∈ C.states, C.prob s * (x - y)) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem not_justified_of_total_costly
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {x y : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost l l') (hD : ∑ s
    ∈ C.states, C.prob s * ((y) - (x)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l' s - C.total G l s)) (hw : ∑ s ∈ C.states, C.prob s * lost
    s < ∑ s ∈ C.states, C.prob s * (y - x)) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem CostBenefit.quota_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lQ lP : C.Law} {θ : C.State → ℝ} {b₀ β c₀ γ : ℝ} {lost : C.State → ℝ} (hP : PaidBack
    C G lost lQ lP) (hD : ∑ s ∈ C.states, C.prob s * ((CostBenefit.wz b₀ β c₀ γ (θ s) (CostBenefit.qPrice b₀ β c₀ γ (θ s))) -
    (CostBenefit.wz b₀ β c₀ γ (θ s) (CostBenefit.qStar b₀ β c₀ γ))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lP s - C.total G lQ s)) (hw : ∑
    s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (CostBenefit.wz b₀ β c₀ γ (θ s) (CostBenefit.qPrice b₀ β c₀ γ (θ s)) -
    CostBenefit.wz b₀ β c₀ γ (θ s) (CostBenefit.qStar b₀ β c₀ γ))) : ¬ C.Justified lQ ∧ ∀ cap, ¬ C.JustifiedAPG cap lQ :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem CulturalProperty.stolenWork_owner_wins
    {W : World} {C : Contract W} [DecidableEq W.Being] {o bu : W.Being} {lKeep lReturn : C.Law} {k a L : ℝ} {lost : C.State → ℝ} (hP :
    PaidBack C {o, bu} lost lKeep lReturn) (hD : ∑ s ∈ C.states, C.prob s * ((-(PropertyII.borne k L)) - (-(PropertyII.borne a L))) ≤ ∑ s ∈
    C.states, C.prob s * (C.total {o, bu} lReturn s - C.total {o, bu} lKeep s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states,
    C.prob s * (PropertyII.borne a L - PropertyII.borne k L)) : ¬ C.Justified lKeep ∧ ∀ cap, ¬ C.JustifiedAPG cap lKeep :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem ExportRenewal.charge_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lg lB : C.Law} {A b c a h f g : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lg
    lB) (hD : ∑ s ∈ C.states, C.prob s * ((ExportRenewal.lWorld A b c a h (ExportRenewal.exportCharge a b h f) f) - (ExportRenewal.lWorld A
    b c a h g f)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lB s - C.total G lg s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states,
    C.prob s * (ExportRenewal.lWorld A b c a h (ExportRenewal.exportCharge a b h f) f - ExportRenewal.lWorld A b c a h g f)) : ¬ C.Justified
    lg ∧ ∀ cap, ¬ C.JustifiedAPG cap lg :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem Family.compensation_required
    {W : World} {C : Contract W} [DecidableEq W.Being] {lN lC : C.Law} {x y : W.Being} {gain : C.State → ℝ} {lost : C.State → ℝ} (hP :
    PaidBack C {x, y} lost lN lC) (hD : ∑ s ∈ C.states, C.prob s * (gain s) ≤ ∑ s ∈ C.states, C.prob s * (C.total {x, y} lC s - C.total {x,
    y} lN s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (gain s)) : ¬ C.Justified lN ∧ ∀ cap, ¬ C.JustifiedAPG
    cap lN :=
  rejected hP hD hw

theorem Family.decider_duty
    {W : World} {C : Contract W} [DecidableEq W.Being] {lO lD : C.Law} {x y : W.Being} {gain : C.State → ℝ} {lost : C.State → ℝ} (hP :
    PaidBack C {x, y} lost lO lD) (hD : ∑ s ∈ C.states, C.prob s * (gain s) ≤ ∑ s ∈ C.states, C.prob s * (C.total {x, y} lD s - C.total {x,
    y} lO s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (gain s)) : ¬ C.Justified lO ∧ ∀ cap, ¬ C.JustifiedAPG
    cap lO :=
  rejected hP hD hw

theorem not_justified_pair
    {W : World} {C : Contract W} {l l' : C.Law} [DecidableEq W.Being] {x y : W.Being} {Δ : C.State → ℝ} {lost : C.State → ℝ} (hP : PaidBack
    C {x, y} lost l l') (hD : ∑ s ∈ C.states, C.prob s * (Δ s) ≤ ∑ s ∈ C.states, C.prob s * (C.total {x, y} l' s - C.total {x, y} l s)) (hw
    : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Δ s)) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD hw

theorem Health.approval_rejected_of_deters
    {W : World} {C : Contract W} {G : Finset W.Being} {lL lA : C.Law} {c p₁ h k r e lag : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lA
    lL) (hD : ∑ s ∈ C.states, C.prob s * (Health.costApprove c p₁ h r e lag - (c + p₁ * (h + k))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lL
    s - C.total G lA s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Health.costApprove c p₁ h r e lag - (c + p₁ *
    (h + k)))) : ¬ C.Justified lA ∧ ∀ cap, ¬ C.JustifiedAPG cap lA :=
  rejected hP hD hw

theorem Health.omission_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lS lP : C.Law} {ι : Type*} {U S : Finset ι} {g c : ι → ℝ} {k : ℝ} {lost : C.State →
    ℝ} (hP : PaidBack C G lost lS lP) (hD : ∑ s ∈ C.states, C.prob s * ((∑ j ∈ U with 0 ≤ g j - k * c j, (g j - k * c j)) - (∑ j ∈ S, (g j -
    k * c j))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lP s - C.total G lS s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states,
    C.prob s * (∑ j ∈ U with 0 ≤ g j - k * c j, (g j - k * c j) - ∑ j ∈ S, (g j - k * c j))) : ¬ C.Justified lS ∧ ∀ cap, ¬ C.JustifiedAPG
    cap lS :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem IPII.frand_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lI lF : C.Law} {V K : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lI lF) (hD : ∑
    s ∈ C.states, C.prob s * (((V - K)) - (0)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lF s - C.total G lI s)) (hw : ∑ s ∈ C.states, C.prob
    s * lost s < ∑ s ∈ C.states, C.prob s * (V - K)) : ¬ C.Justified lI ∧ ∀ cap, ¬ C.JustifiedAPG cap lI :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem IPII.lost_pair_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lL lB : C.Law} {v₁ v₂ c₁ c₂ : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lL lB)
    (hD : ∑ s ∈ C.states, C.prob s * (((v₁ + v₂ - c₁ - c₂)) - (0)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lB s - C.total G lL s)) (hw : ∑ s
    ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (v₁ + v₂ - c₁ - c₂)) : ¬ C.Justified lL ∧ ∀ cap, ¬ C.JustifiedAPG cap lL :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem IPII.term_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lH : C.Law} {a c X : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lH) (hD :
    ∑ s ∈ C.states, C.prob s * ((IPII.worldWelfare a c (a - c)) - (IPII.worldWelfare a c X)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lH s -
    C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (IPII.worldWelfare a c (a - c) - IPII.worldWelfare
    a c X)) : ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG cap lX :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem MarketFailuresTU.ban_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lb lp : C.Law} {π H : ℝ → ℝ} {qs : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lb
    lp) (hD : ∑ s ∈ C.states, C.prob s * (π qs - H qs - (π 0 - H 0)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lp s - C.total G lb s)) (hw : ∑
    s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (π qs - H qs - (π 0 - H 0))) : ¬ C.Justified lb ∧ ∀ cap, ¬ C.JustifiedAPG
    cap lb :=
  rejected hP hD hw

theorem MarketFailuresTU.monopoly_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lm lr : C.Law} {U K : ℝ → ℝ} {qM qE : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost
    lm lr) (hD : ∑ s ∈ C.states, C.prob s * (U qE - K qE - (U qM - K qM)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lr s - C.total G lm s))
    (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (U qE - K qE - (U qM - K qM))) : ¬ C.Justified lm ∧ ∀ cap, ¬
    C.JustifiedAPG cap lm :=
  rejected hP hD hw

theorem MarketFailuresTU.nondisclosure_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ln ld : C.Law} {lg sG bG N : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost ln ld)
    (hD : ∑ s ∈ C.states, C.prob s * (N * (lg * (bG - sG))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G ld s - C.total G ln s)) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (N * (lg * (bG - sG)))) : ¬ C.Justified ln ∧ ∀ cap, ¬ C.JustifiedAPG cap ln :=
  rejected hP hD hw

theorem MarketFailures.not_justified_of_deadweight
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {S S' : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost l l') (hD : ∑ s
    ∈ C.states, C.prob s * (S' - S) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l' s - C.total G l s)) (hw : ∑ s ∈ C.states, C.prob s * lost s <
    ∑ s ∈ C.states, C.prob s * (S' - S)) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD hw

theorem MarketFailures.not_justified_of_wedge
    {W : World} {C : Contract W} {G : Finset W.Being} {f : ℝ → ℝ} {x xo q₀ : ℝ} {l l' : C.Law} {lost : C.State → ℝ} (hP : PaidBack C G lost
    l l') (hD : ∑ s ∈ C.states, C.prob s * (f xo - q₀ * xo - (f x - q₀ * x)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l' s - C.total G l s))
    (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (f xo - q₀ * xo - (f x - q₀ * x))) : ¬ C.Justified l ∧ ∀ cap, ¬
    C.JustifiedAPG cap l :=
  rejected hP hD hw

theorem MarketFailuresTU.voluntary_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lv lc : C.Law} {v : ℝ → ℝ} {n GN GS : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost
    lv lc) (hD : ∑ s ∈ C.states, C.prob s * (n * v GS - GS - (n * v GN - GN)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lc s - C.total G lv
    s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (n * v GS - GS - (n * v GN - GN))) : ¬ C.Justified lv ∧ ∀ cap,
    ¬ C.JustifiedAPG cap lv :=
  rejected hP hD hw

theorem BenchmarkGapsII.zero_rate_not_justified
    {W : World} {C : Contract W} {ι : Type*} [Fintype ι] {k : ι → ℝ} {β : ℝ} {G : Finset W.Being} {inhL : ℝ → C.Law} {lost : C.State → ℝ}
    (hP : PaidBack C G lost (inhL 0) (inhL (BenchmarkGapsII.tauStar 1 1 β))) (hD : ∑ s ∈ C.states, C.prob s * (∑ i, BenchmarkGapsII.famTot 1
    1 β (k i) (BenchmarkGapsII.tauStar 1 1 β) - ∑ i, BenchmarkGapsII.famTot 1 1 β (k i) 0) ≤ ∑ s ∈ C.states, C.prob s * (C.total G (inhL
    (BenchmarkGapsII.tauStar 1 1 β)) s - C.total G (inhL 0) s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (∑ i,
    BenchmarkGapsII.famTot 1 1 β (k i) (BenchmarkGapsII.tauStar 1 1 β) - ∑ i, BenchmarkGapsII.famTot 1 1 β (k i) 0)) : ¬ C.Justified (inhL
    0) ∧ ∀ cap, ¬ C.JustifiedAPG cap (inhL 0) :=
  rejected hP hD hw

theorem BequestFinite.rate_not_justified_strat
    {W : World} {C : Contract W} {ι : Type*} [Fintype ι] {A k : ι → ℝ} {β : ℝ} {σ : ℝ → ℝ} {G : Finset W.Being} {inhL : ℝ → C.Law} {lost :
    C.State → ℝ} {τ : ℝ} (hP : PaidBack C G lost (inhL τ) (inhL (BequestFinite.tauN β ↑(Fintype.card ι)))) (hD : ∑ s ∈ C.states, C.prob s *
    (∑ i, (BequestFinite.heirS A (BequestFinite.eqGift k β (BequestFinite.tauN β ↑(Fintype.card ι))) (σ (BequestFinite.tauN β ↑(Fintype.card
    ι))) (BequestFinite.tauN β ↑(Fintype.card ι)) i + BequestFinite.giverS A k (BequestFinite.eqGift k β (BequestFinite.tauN β
    ↑(Fintype.card ι))) β (σ (BequestFinite.tauN β ↑(Fintype.card ι))) (BequestFinite.tauN β ↑(Fintype.card ι)) i) - ∑ i,
    (BequestFinite.heirS A (BequestFinite.eqGift k β τ) (σ τ) τ i + BequestFinite.giverS A k (BequestFinite.eqGift k β τ) β (σ τ) τ i)) ≤ ∑
    s ∈ C.states, C.prob s * (C.total G (inhL (BequestFinite.tauN β ↑(Fintype.card ι))) s - C.total G (inhL τ) s)) (hw : ∑ s ∈ C.states,
    C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (∑ i, (BequestFinite.heirS A (BequestFinite.eqGift k β (BequestFinite.tauN β
    ↑(Fintype.card ι))) (σ (BequestFinite.tauN β ↑(Fintype.card ι))) (BequestFinite.tauN β ↑(Fintype.card ι)) i + BequestFinite.giverS A k
    (BequestFinite.eqGift k β (BequestFinite.tauN β ↑(Fintype.card ι))) β (σ (BequestFinite.tauN β ↑(Fintype.card ι))) (BequestFinite.tauN β
    ↑(Fintype.card ι)) i) - ∑ i, (BequestFinite.heirS A (BequestFinite.eqGift k β τ) (σ τ) τ i + BequestFinite.giverS A k
    (BequestFinite.eqGift k β τ) β (σ τ) τ i))) : ¬ C.Justified (inhL τ) ∧ ∀ cap, ¬ C.JustifiedAPG cap (inhL τ) :=
  rejected hP hD hw

theorem BequestJoint.rate_not_justified
    {W : World} {C : Contract W} {ι : Type*} [Fintype ι] {A k : ι → ℝ} {β : ℝ} {σ : ℝ → ℝ} {G : Finset W.Being} {inhL : ℝ → C.Law} {lost :
    C.State → ℝ} {τ : ℝ} (hP : PaidBack C G lost (inhL τ) (inhL (-1 / β))) (hD : ∑ s ∈ C.states, C.prob s * (∑ i, (BequestJoint.heirW (A i)
    (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ (-1 / β)) (-1 / β) + BequestJoint.giverW (A i) (k i) (MarketFailures.avg A)
    (MarketFailures.avg k) β (σ (-1 / β)) (-1 / β)) - ∑ i, (BequestJoint.heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β
    (σ τ) τ + BequestJoint.giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ)) ≤ ∑ s ∈ C.states, C.prob s *
    (C.total G (inhL (-1 / β)) s - C.total G (inhL τ) s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (∑ i,
    (BequestJoint.heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ (-1 / β)) (-1 / β) + BequestJoint.giverW (A i) (k i)
    (MarketFailures.avg A) (MarketFailures.avg k) β (σ (-1 / β)) (-1 / β)) - ∑ i, (BequestJoint.heirW (A i) (k i) (MarketFailures.avg A)
    (MarketFailures.avg k) β (σ τ) τ + BequestJoint.giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ))) : ¬
    C.Justified (inhL τ) ∧ ∀ cap, ¬ C.JustifiedAPG cap (inhL τ) :=
  rejected hP hD hw

theorem CivilGapsII.lossier_rule_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lY : C.Law} {LX LY : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lY) (hD :
    ∑ s ∈ C.states, C.prob s * ((-LY) - (-LX)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lY s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob
    s * lost s < ∑ s ∈ C.states, C.prob s * (LX - LY)) : ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG cap lX :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem CostBenefit.cba_compensated
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lost : C.State → ℝ} (hP : PaidBack C G lost l' l) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (C.total G l s - C.total G l' s)) : ¬ C.Justified l' ∧ ∀ cap, ¬ C.JustifiedAPG
    cap l' :=
  rejected hP le_rfl hw

theorem CostBenefit.price_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lQ lP : C.Law} {θ : C.State → ℝ} {b₀ β c₀ γ : ℝ} {lost : C.State → ℝ} (hP : PaidBack
    C G lost lP lQ) (hD : ∑ s ∈ C.states, C.prob s * ((CostBenefit.wz b₀ β c₀ γ (θ s) (CostBenefit.qStar b₀ β c₀ γ)) - (CostBenefit.wz b₀ β
    c₀ γ (θ s) (CostBenefit.qPrice b₀ β c₀ γ (θ s)))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lQ s - C.total G lP s)) (hw : ∑ s ∈ C.states,
    C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (CostBenefit.wz b₀ β c₀ γ (θ s) (CostBenefit.qStar b₀ β c₀ γ) - CostBenefit.wz b₀ β c₀ γ
    (θ s) (CostBenefit.qPrice b₀ β c₀ γ (θ s)))) : ¬ C.Justified lP ∧ ∀ cap, ¬ C.JustifiedAPG cap lP :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem CulturalProperty.costlyBan_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lB lO : C.Law} {vf vd g : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lB lO) (hD
    : ∑ s ∈ C.states, C.prob s * ((CulturalProperty.optionSurplus vf vd g) - ((vd + g))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lO s -
    C.total G lB s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (CulturalProperty.optionSurplus vf vd g - (vd +
    g))) : ¬ C.Justified lB ∧ ∀ cap, ¬ C.JustifiedAPG cap lB :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem CyberspaceExclusion.nonrival_exclusion_rejected
    {W : World} {C : Contract W} {ι : Type*} {G : Finset W.Being} {lx lo : C.Law} {U : Finset ι} {θ : ι → ℝ} {p : ℝ} {lost : C.State → ℝ}
    (hP : PaidBack C G lost lx lo) (hD : ∑ s ∈ C.states, C.prob s * ((∑ i ∈ U, θ i) - (Property.excluded θ U p)) ≤ ∑ s ∈ C.states, C.prob s
    * (C.total G lo s - C.total G lx s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (∑ i ∈ U, θ i -
    Property.excluded θ U p)) : ¬ C.Justified lx ∧ ∀ cap, ¬ C.JustifiedAPG cap lx :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem Health.liability_rejected
    {W : World} {C : Contract W} {G : Finset W.Being} {lL lA : C.Law} {c p₀ p₁ h k r e lag : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost
    lL lA) (hD : ∑ s ∈ C.states, C.prob s * (p₀ * (h + k) - Health.costApprove c p₁ h r e lag) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lA s
    - C.total G lL s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (p₀ * (h + k) - Health.costApprove c p₁ h r e
    lag)) : ¬ C.Justified lL ∧ ∀ cap, ¬ C.JustifiedAPG cap lL :=
  rejected hP hD hw

theorem HumanRights.quotas_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {cFixed cMarket : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost l l')
    (hD : ∑ s ∈ C.states, C.prob s * ((-(cMarket)) - (-(cFixed))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l' s - C.total G l s)) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (cFixed - cMarket)) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem IPII.design_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} (D : IPII.Design) {l₁ l₂ : C.Law} {b₁ b₂ x₁ x₂ : ℝ} {lost : C.State → ℝ} (hP :
    PaidBack C G lost l₁ l₂) (hD : ∑ s ∈ C.states, C.prob s * ((-(D.dwl b₂ * x₂)) - (-(D.dwl b₁ * x₁))) ≤ ∑ s ∈ C.states, C.prob s *
    (C.total G l₂ s - C.total G l₁ s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (D.dwl b₁ * x₁ - D.dwl b₂ * x₂))
    : ¬ C.Justified l₁ ∧ ∀ cap, ¬ C.JustifiedAPG cap l₁ :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem IPII.funding_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lU lF : C.Law} {μ V c ex : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lU lF) (hD
    : ∑ s ∈ C.states, C.prob s * (((μ * V - (1 + ex) * c)) - (0)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lF s - C.total G lU s)) (hw : ∑ s
    ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (μ * V - (1 + ex) * c)) : ¬ C.Justified lU ∧ ∀ cap, ¬ C.JustifiedAPG cap lU
    :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem IP.OneWork.longer_not_justified
    {W : World} {C : Contract W} {ip : ℝ → C.Law} {cr : W.Being} {U : Finset W.Being} {wk : IP.Work} [DecidableEq W.Being] {x : ℝ} {lost :
    C.State → ℝ} (hP : PaidBack C (insert cr U) lost (ip x) (ip wk.least)) (hD : ∑ s ∈ C.states, C.prob s * (wk.dwl * (x - wk.least)) ≤ ∑ s
    ∈ C.states, C.prob s * (C.total (insert cr U) (ip wk.least) s - C.total (insert cr U) (ip x) s)) (hw : ∑ s ∈ C.states, C.prob s * lost s
    < ∑ s ∈ C.states, C.prob s * (wk.dwl * (x - wk.least))) : ¬ C.Justified (ip x) ∧ ∀ cap, ¬ C.JustifiedAPG cap (ip x) :=
  rejected hP hD hw

theorem IP.OneWork.perpetual_not_justified
    {W : World} {C : Contract W} {ip : ℝ → C.Law} {cr : W.Being} {U : Finset W.Being} {wk : IP.Work} [DecidableEq W.Being] {lost : C.State →
    ℝ} (hP : PaidBack C (insert cr U) lost (ip 1) (ip wk.least)) (hD : ∑ s ∈ C.states, C.prob s * (wk.dwl * (1 - wk.least)) ≤ ∑ s ∈
    C.states, C.prob s * (C.total (insert cr U) (ip wk.least) s - C.total (insert cr U) (ip 1) s)) (hw : ∑ s ∈ C.states, C.prob s * lost s <
    ∑ s ∈ C.states, C.prob s * (wk.dwl * (1 - wk.least))) : ¬ C.Justified (ip 1) ∧ ∀ cap, ¬ C.JustifiedAPG cap (ip 1) :=
  rejected hP hD hw

theorem Insurance.noRequirement_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lN lK : C.Law} {τ : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lN lK) (hD : ∑ s
    ∈ C.states, C.prob s * (τ - C.total G lN s) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lK s - C.total G lN s)) (hw : ∑ s ∈ C.states, C.prob
    s * lost s < ∑ s ∈ C.states, C.prob s * (τ - C.total G lN s)) : ¬ C.Justified lN ∧ ∀ cap, ¬ C.JustifiedAPG cap lN :=
  rejected hP hD hw

theorem Lineages.ownership_beaten_by_contract
    {W : World} {C : Contract W} [DecidableEq W.Being] {o b : W.Being} {lO lK : C.Law} {lost : C.State → ℝ} (hP : PaidBack C {o, b} lost lO
    lK) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (C.total {o, b} lK s - C.total {o, b} lO s)) : ¬ C.Justified lO
    ∧ ∀ cap, ¬ C.JustifiedAPG cap lO :=
  rejected hP le_rfl hw

theorem Polities.border_change_rejected
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lost : C.State → ℝ} (hP : PaidBack C G lost l l') (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (C.total G l' s - C.total G l s)) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG
    cap l :=
  rejected hP le_rfl hw

theorem not_justified_of_surplus_R
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {x y : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost l l') (hD : ∑ s
    ∈ C.states, C.prob s * ((y) - (x)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l' s - C.total G l s)) (hw : ∑ s ∈ C.states, C.prob s * lost
    s < ∑ s ∈ C.states, C.prob s * (y - x)) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem PropertyII.dearerAvoider_not_justified
    {W : World} {C : Contract W} [DecidableEq W.Being] {o bu : W.Being} {lD lC : C.Law} {a b L : ℝ} {lost : C.State → ℝ} (hP : PaidBack C
    {o, bu} lost lD lC) (hD : ∑ s ∈ C.states, C.prob s * ((-(PropertyII.borne a L)) - (-(PropertyII.borne b L))) ≤ ∑ s ∈ C.states, C.prob s
    * (C.total {o, bu} lC s - C.total {o, bu} lD s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (PropertyII.borne
    b L - PropertyII.borne a L)) : ¬ C.Justified lD ∧ ∀ cap, ¬ C.JustifiedAPG cap lD :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem PropertyII.rentControl_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lc lm : C.Law} {dw : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lc lm) (hD : ∑ s
    ∈ C.states, C.prob s * (dw) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lm s - C.total G lc s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑
    s ∈ C.states, C.prob s * (dw)) : ¬ C.Justified lc ∧ ∀ cap, ¬ C.JustifiedAPG cap lc :=
  rejected hP hD hw

theorem Property.coase_veil
    {W : World} {C : Contract W} {G : Finset W.Being} {lr lw : C.Law} {S dw τ : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lw lr) (hD :
    ∑ s ∈ C.states, C.prob s * ((Property.reached S S τ) - (Property.reached S dw τ)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lr s - C.total
    G lw s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Property.reached S S τ - Property.reached S dw τ)) : ¬
    C.Justified lw ∧ ∀ cap, ¬ C.JustifiedAPG cap lw :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem Property.exclusion_not_justified
    {W : World} {C : Contract W} {ι : Type*} {G : Finset W.Being} {lx lo : C.Law} {U : Finset ι} {θ : ι → ℝ} {p : ℝ} {lost : C.State → ℝ}
    (hP : PaidBack C G lost lx lo) (hD : ∑ s ∈ C.states, C.prob s * ((∑ i ∈ U, θ i) - (Property.excluded θ U p)) ≤ ∑ s ∈ C.states, C.prob s
    * (C.total G lo s - C.total G lx s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (∑ i ∈ U, θ i -
    Property.excluded θ U p)) : ¬ C.Justified lx ∧ ∀ cap, ¬ C.JustifiedAPG cap lx :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem Property.free_use_not_justified
    {W : World} {C : Contract W} {ι : Type*} {G : Finset W.Being} {lf lc : C.Law} {U : Finset ι} {v h : ι → ℝ} {τc τs : ℝ} {lost : C.State →
    ℝ} (hP : PaidBack C G lost lf lc) (hc : 0 ≤ τc) (hs : 0 ≤ τs) (hD : ∑ s ∈ C.states, C.prob s * ((∑ i ∈ U, Property.consentSurplus (v i)
    (h i) τc) - (∑ i ∈ U, Property.freeSurplus (v i) (h i) τs)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lc s - C.total G lf s)) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (∑ i ∈ U with v i ≤ h i, min (h i - v i) τs - ∑ i ∈ U with ¬v i ≤ h i, min (v i
    - h i) τc)) : ¬ C.Justified lf ∧ ∀ cap, ¬ C.JustifiedAPG cap lf :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by linarith [Property.control_minus_free U v h hc hs]))

theorem QuickWins.cover_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lI lX : C.Law} {g μ h : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lI lX) (hD :
    ∑ s ∈ C.states, C.prob s * ((if 0 < QuickWins.keeps g μ h 0 then g - h else 0) - (if 0 < QuickWins.keeps g μ h 1 then g - h else 0)) ≤ ∑
    s ∈ C.states, C.prob s * (C.total G lX s - C.total G lI s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * ((if 0
    < QuickWins.keeps g μ h 0 then g - h else 0) - if 0 < QuickWins.keeps g μ h 1 then g - h else 0)) : ¬ C.Justified lI ∧ ∀ cap, ¬
    C.JustifiedAPG cap lI :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem QuickWins.noLiability_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lN lL : C.Law} {g D : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lN lL) (hD : ∑
    s ∈ C.states, C.prob s * ((0) - ((g * D - D))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lL s - C.total G lN s)) (hw : ∑ s ∈ C.states,
    C.prob s * lost s < ∑ s ∈ C.states, C.prob s * ((1 - g) * D)) : ¬ C.Justified lN ∧ ∀ cap, ¬ C.JustifiedAPG cap lN :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem QuickWins.one_verifier_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {l1 l2 : C.Law} {π H c p e j : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost l1 l2)
    (hD : ∑ s ∈ C.states, C.prob s * (((-c - π * QuickWins.missChance p j * H)) - (-(π * QuickWins.missChance p e * H))) ≤ ∑ s ∈ C.states,
    C.prob s * (C.total G l2 s - C.total G l1 s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (-c - π *
    QuickWins.missChance p j * H - -(π * QuickWins.missChance p e * H))) : ¬ C.Justified l1 ∧ ∀ cap, ¬ C.JustifiedAPG cap l1 :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem QuickWins.prize_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lP lR : C.Law} {w : IP.Work} {ex q : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost
    lP lR) (hD : ∑ s ∈ C.states, C.prob s * ((w.surplus w.least) - (w.prizeSurplus ex q (w.leastPrize q))) ≤ ∑ s ∈ C.states, C.prob s *
    (C.total G lR s - C.total G lP s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (w.surplus w.least -
    w.prizeSurplus ex q (w.leastPrize q))) : ¬ C.Justified lP ∧ ∀ cap, ¬ C.JustifiedAPG cap lP :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem QuickWins.rebate_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lR lK : C.Law} {c h f : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lR lK) (hD :
    ∑ s ∈ C.states, C.prob s * ((TradeII.mWorld c h h f) - (TradeII.mWorld c h 0 f)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lK s - C.total
    G lR s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (TradeII.mWorld c h h f - TradeII.mWorld c h 0 f)) : ¬
    C.Justified lR ∧ ∀ cap, ¬ C.JustifiedAPG cap lR :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem QuickWins.right_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lP lR : C.Law} {w : IP.Work} {ex q : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost
    lR lP) (hD : ∑ s ∈ C.states, C.prob s * ((w.prizeSurplus ex q (w.leastPrize q)) - (w.surplus w.least)) ≤ ∑ s ∈ C.states, C.prob s *
    (C.total G lP s - C.total G lR s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (w.prizeSurplus ex q
    (w.leastPrize q) - w.surplus w.least)) : ¬ C.Justified lR ∧ ∀ cap, ¬ C.JustifiedAPG cap lR :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem QuickWins.two_verifiers_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {l1 l2 : C.Law} {π H c p e j : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost l2 l1)
    (hD : ∑ s ∈ C.states, C.prob s * ((-(π * QuickWins.missChance p e * H)) - ((-c - π * QuickWins.missChance p j * H))) ≤ ∑ s ∈ C.states,
    C.prob s * (C.total G l1 s - C.total G l2 s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (-(π *
    QuickWins.missChance p e * H) - (-c - π * QuickWins.missChance p j * H))) : ¬ C.Justified l2 ∧ ∀ cap, ¬ C.JustifiedAPG cap l2 :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem Resources.freeWater_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lF lC : C.Law} {N p : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lF lC) (hD : ∑
    s ∈ C.states, C.prob s * ((0) - (-(N * (p ^ 2 / 2)))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lC s - C.total G lF s)) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (N * (p ^ 2 / 2))) : ¬ C.Justified lF ∧ ∀ cap, ¬ C.JustifiedAPG cap lF :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem Resources.missingMoney_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lCap lS : C.Law} {Vm e : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lCap lS) (hD
    : ∑ s ∈ C.states, C.prob s * ((-e) - (-Vm)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lS s - C.total G lCap s)) (hw : ∑ s ∈ C.states,
    C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Vm - e)) : ¬ C.Justified lCap ∧ ∀ cap, ¬ C.JustifiedAPG cap lCap :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem Resources.priceSupport_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lS lD : C.Law} {N P p₀ : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lS lD) (hD :
    ∑ s ∈ C.states, C.prob s * ((0) - (-(N * ((P - p₀) ^ 2 / 2)))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lD s - C.total G lS s)) (hw : ∑ s
    ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (N * ((P - p₀) ^ 2 / 2))) : ¬ C.Justified lS ∧ ∀ cap, ¬ C.JustifiedAPG cap lS
    :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem Resources.transferRule_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lH : C.Law} {gX gH : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lH) (hD :
    ∑ s ∈ C.states, C.prob s * ((gH) - (gX)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lH s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s
    * lost s < ∑ s ∈ C.states, C.prob s * (gH - gX)) : ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG cap lX :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem Resources.zonal_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lZ lN : C.Law} {Lz e : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lZ lN) (hD : ∑
    s ∈ C.states, C.prob s * ((-e) - (-Lz)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lN s - C.total G lZ s)) (hw : ∑ s ∈ C.states, C.prob s *
    lost s < ∑ s ∈ C.states, C.prob s * (Lz - e)) : ¬ C.Justified lZ ∧ ∀ cap, ¬ C.JustifiedAPG cap lZ :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem Securities.voluntary_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ln ld : C.Law} {lam sG bG N : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost ln ld)
    (hD : ∑ s ∈ C.states, C.prob s * (N * (lam * (bG - sG))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G ld s - C.total G ln s)) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (N * (lam * (bG - sG)))) : ¬ C.Justified ln ∧ ∀ cap, ¬ C.JustifiedAPG cap ln :=
  rejected hP hD hw

theorem Succession.minority_default_not_justified
    {W : World} {C : Contract W} {ι : Type*} {α : Type*} [DecidableEq α] {G : Finset W.Being} {D : Finset ι} {wish : ι → α} {k : ℝ} {lDef :
    α → C.Law} {d d' : α} {lost : C.State → ℝ} (hP : PaidBack C G lost (lDef d') (lDef d)) (hD : ∑ s ∈ C.states, C.prob s *
    (Succession.defaultCost D wish k d' - Succession.defaultCost D wish k d) ≤ ∑ s ∈ C.states, C.prob s * (C.total G (lDef d) s - C.total G
    (lDef d') s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Succession.defaultCost D wish k d' -
    Succession.defaultCost D wish k d)) : ¬ C.Justified (lDef d') ∧ ∀ cap, ¬ C.JustifiedAPG cap (lDef d') :=
  rejected hP hD hw

theorem TaxBases.excise_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {β h R x tp τ t : ℝ} {l l' : C.Law} {lost : C.State → ℝ} (hP : PaidBack C G lost l l')
    (hD : ∑ s ∈ C.states, C.prob s * (Tax.surplus β h R x h τ t - Tax.surplus β h R x tp τ t) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l' s -
    C.total G l s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Tax.surplus β h R x h τ t - Tax.surplus β h R x tp
    τ t)) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD hw

theorem TaxBases.pigou_exact_not_justified_flat
    {W : World} {C : Contract W} {G : Finset W.Being} {β h R x τ t tp' t' : ℝ} {l l' : C.Law} {lost : C.State → ℝ} (hP : PaidBack C G lost l
    l') (hD : ∑ s ∈ C.states, C.prob s * (Tax.surplus β h R x tp' τ t' - Tax.surplus β h R x h τ t) ≤ ∑ s ∈ C.states, C.prob s * (C.total G
    l' s - C.total G l s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Tax.surplus β h R x tp' τ t' - Tax.surplus
    β h R x h τ t)) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD hw

theorem TaxFinance.no_costly_structuring
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {k : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost l l') (hD : ∑ s ∈
    C.states, C.prob s * (k) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l' s - C.total G l s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈
    C.states, C.prob s * (k)) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD hw

theorem TaxInternational.costlier_rule_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {cA cR : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost l l') (hD : ∑
    s ∈ C.states, C.prob s * (cA - cR) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l' s - C.total G l s)) (hw : ∑ s ∈ C.states, C.prob s * lost
    s < ∑ s ∈ C.states, C.prob s * (cA - cR)) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD hw

theorem TaxInternational.deferral_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {a₁ a₂ K τ r : ℝ} {n : ℕ} {lost : C.State → ℝ} (hP : PaidBack C G lost
    l l') (hD : ∑ s ∈ C.states, C.prob s * (TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K 0) - TaxInternational.out a₁ a₂ K
    (TaxInternational.kEq a₁ a₂ K (τ - τ / (1 + r) ^ n))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l' s - C.total G l s)) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K 0) -
    TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K (τ - τ / (1 + r) ^ n)))) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD hw

theorem TaxInternational.exit_charge_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {g F x : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost l l') (hD : ∑
    s ∈ C.states, C.prob s * (TaxInternational.exitW g F F - TaxInternational.exitW g F x) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l' s -
    C.total G l s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (TaxInternational.exitW g F F -
    TaxInternational.exitW g F x)) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD hw

theorem TaxInternational.national_rule_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {a₁ a₂ s K : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost l l') (hD
    : ∑ st ∈ C.states, C.prob st * (TaxInternational.worldY a₁ a₂ K (a₁ - a₂) - TaxInternational.worldY a₁ a₂ K (a₁ - (1 - s) * a₂)) ≤ ∑ st
    ∈ C.states, C.prob st * (C.total G l' st - C.total G l st)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ st ∈ C.states, C.prob st *
    (TaxInternational.worldY a₁ a₂ K (a₁ - a₂) - TaxInternational.worldY a₁ a₂ K (a₁ - (1 - s) * a₂))) : ¬ C.Justified l ∧ ∀ cap, ¬
    C.JustifiedAPG cap l :=
  rejected hP hD hw

theorem TaxInternational.reach_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {μ θ t R c : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost l l') (hD
    : ∑ s ∈ C.states, C.prob s * (μ * ((1 - θ) * (t * R)) - c) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l' s - C.total G l s)) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (μ * ((1 - θ) * (t * R)) - c)) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap
    l :=
  rejected hP hD hw

theorem TaxInternational.wedge_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {a₁ a₂ K d : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost l l') (hD
    : ∑ s ∈ C.states, C.prob s * (TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K 0) - TaxInternational.out a₁ a₂ K
    (TaxInternational.kEq a₁ a₂ K d)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l' s - C.total G l s)) (hw : ∑ s ∈ C.states, C.prob s * lost s
    < ∑ s ∈ C.states, C.prob s * (TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K 0) - TaxInternational.out a₁ a₂ K
    (TaxInternational.kEq a₁ a₂ K d))) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD hw

theorem Tax.distorting_mix_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {β h R x tp τ t : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost l l')
    (hD : ∑ s ∈ C.states, C.prob s * (Tax.surplus β h R x h 1 0 - Tax.surplus β h R x tp τ t) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l' s -
    C.total G l s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Tax.surplus β h R x h 1 0 - Tax.surplus β h R x tp
    τ t)) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD hw

theorem TradeII.border_charge_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lB lH : C.Law} {c h b : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lB lH) (hD :
    ∑ s ∈ C.states, C.prob s * ((TradeII.mWorld c h h h) - (TradeII.mWorld c h h b)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lH s - C.total
    G lB s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (TradeII.mWorld c h h h - TradeII.mWorld c h h b)) : ¬
    C.Justified lB ∧ ∀ cap, ¬ C.JustifiedAPG cap lB :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem TradeII.largeTariff_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lT lF : C.Law} {a t : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lT lF) (hD : ∑
    s ∈ C.states, C.prob s * ((TradeII.worldSurplus a 0) - (TradeII.worldSurplus a t)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lF s -
    C.total G lT s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (TradeII.worldSurplus a 0 - TradeII.worldSurplus a
    t)) : ¬ C.Justified lT ∧ ∀ cap, ¬ C.JustifiedAPG cap lT :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem TradeII.manipulation_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lM lF : C.Law} {a b t : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lM lF) (hD :
    ∑ s ∈ C.states, C.prob s * (((TradeII.worldSurplus a 0 + TradeII.exportWorld b 0)) - ((TradeII.worldSurplus a t + TradeII.exportWorld b
    t))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lF s - C.total G lM s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s
    * (TradeII.worldSurplus a 0 + TradeII.exportWorld b 0 - (TradeII.worldSurplus a t + TradeII.exportWorld b t))) : ¬ C.Justified lM ∧ ∀
    cap, ¬ C.JustifiedAPG cap lM :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem TradeII.safeguard_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lS lC : C.Law} {α pw t : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lS lC) (hD :
    ∑ s ∈ C.states, C.prob s * ((International.tariffSurplus α pw 0) - (International.tariffSurplus α pw t)) ≤ ∑ s ∈ C.states, C.prob s *
    (C.total G lC s - C.total G lS s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (International.tariffSurplus α
    pw 0 - International.tariffSurplus α pw t)) : ¬ C.Justified lS ∧ ∀ cap, ¬ C.JustifiedAPG cap lS :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem Transitions.permanent_grandfathering_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lP lE : C.Law} {P : Finset ℕ} {h : ℝ} {c : ℕ → ℝ} {lost : C.State → ℝ} (hP : PaidBack
    C G lost lP lE) (hD : ∑ s ∈ C.states, C.prob s * ((-(Transitions.gfCost P (Transitions.effSet P h c) h c)) - (-(Transitions.gfCost P P h
    c))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lE s - C.total G lP s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s
    * (Transitions.gfCost P P h c - Transitions.gfCost P (Transitions.effSet P h c) h c)) : ¬ C.Justified lP ∧ ∀ cap, ¬ C.JustifiedAPG cap
    lP :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem ResidueCivil.regime_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {δ : C.State → W.Being → ℝ} {lost : C.State → ℝ} (hP : PaidBack C G
    lost l l') (hD : ∑ s ∈ C.states, C.prob s * (∑ b ∈ G, δ s b) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l' s - C.total G l s)) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (∑ b ∈ G, δ s b)) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD hw

theorem TradeII.discrimination_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lD lM : C.Law} {p t₁ t₂ : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lD lM) (hD
    : ∑ s ∈ C.states, C.prob s * ((-TradeII.supplyCost (p - (t₁ + t₂) / 2) (p - (t₁ + t₂) / 2)) - (-TradeII.supplyCost (p - t₁) (p - t₂))) ≤
    ∑ s ∈ C.states, C.prob s * (C.total G lM s - C.total G lD s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s *
    (TradeII.supplyCost (p - t₁) (p - t₂) - TradeII.supplyCost (p - (t₁ + t₂) / 2) (p - (t₁ + t₂) / 2))) : ¬ C.Justified lD ∧ ∀ cap, ¬
    C.JustifiedAPG cap lD :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem TradeII.duty_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lD lF : C.Law} {α pw t : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lD lF) (hD :
    ∑ s ∈ C.states, C.prob s * ((International.tariffSurplus α pw 0) - (International.tariffSurplus α pw t)) ≤ ∑ s ∈ C.states, C.prob s *
    (C.total G lF s - C.total G lD s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (International.tariffSurplus α
    pw 0 - International.tariffSurplus α pw t)) : ¬ C.Justified lD ∧ ∀ cap, ¬ C.JustifiedAPG cap lD :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

theorem TradeII.nashTariffs_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lN lB : C.Law} {a t : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lN lB) (hD : ∑
    s ∈ C.states, C.prob s * (((TradeII.payoff a 0 0 + TradeII.payoff a 0 0)) - ((TradeII.payoff a t t + TradeII.payoff a t t))) ≤ ∑ s ∈
    C.states, C.prob s * (C.total G lB s - C.total G lN s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s *
    (TradeII.payoff a 0 0 + TradeII.payoff a 0 0 - (TradeII.payoff a t t + TradeII.payoff a t t))) : ¬ C.Justified lN ∧ ∀ cap, ¬
    C.JustifiedAPG cap lN :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by countc))

section Hand

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lost : C.State → ℝ}

def Chosen (C : Contract W) (l : C.Law) : Prop := C.Justified l ∨ ∃ cap, C.JustifiedAPG cap l

theorem Chosen.feasible (h : Chosen C l) : l ∈ C.feasible := by
  rcases h with h | ⟨cap, h⟩ <;> exact h.1

theorem Chosen.le (h : Chosen C l) {A : C.State → ℝ} (hP : PaidBack C G lost l l')
    (hD : ∑ s ∈ C.states, C.prob s * A s ≤ ∑ s ∈ C.states, C.prob s * (total C G l' s - total C G l s)) :
    ∑ s ∈ C.states, C.prob s * A s ≤ ∑ s ∈ C.states, C.prob s * lost s := by
  by_contra hn
  obtain ⟨h1, h2⟩ := rejected hP hD (lt_of_not_ge hn)
  rcases h with h | ⟨cap, h⟩
  · exact h1 h
  · exact h2 cap h

theorem justified_total_eq (hP : PaidBack C G lost l l') (h0 : ∑ s ∈ C.states, C.prob s * lost s ≤ 0)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hj : Chosen C l) (s : C.State) : total C G l s = total C G l' s := by
  by_contra hne
  have h1 := hj.le hP le_rfl
  have h2 := mean_lt (D := fun _ => (0 : ℝ)) (E := fun s => total C G l' s - total C G l s) (fun s => sub_nonneg.2 (hge s))
    ⟨s, sub_pos.2 (lt_of_le_of_ne (hge s) hne)⟩
  simp only [mul_zero, Finset.sum_const_zero] at h2
  linarith

theorem justified_sorts {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {go : C.State → ι → Prop}
    (hP : PaidBack C G lost l l') (h0 : ∑ s ∈ C.states, C.prob s * lost s ≤ 0)
    (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, max (v s i) 0 - ∑ i ∈ I, gated (go s i) (v s i)) ≤
      ∑ s ∈ C.states, C.prob s * (total C G l' s - total C G l s))
    (hj : Chosen C l) (s : C.State) (i : ι) (hi : i ∈ I) : (0 < v s i → go s i) ∧ (v s i < 0 → ¬ go s i) := by
  have hle : ∀ s i, gated (go s i) (v s i) ≤ max (v s i) 0 := fun s i => by
    unfold gated; split_ifs
    exacts [le_max_left _ _, le_max_right _ _]
  by_contra hne
  have hlt : gated (go s i) (v s i) < max (v s i) 0 := by
    refine lt_of_le_of_ne (hle s i) fun he => hne ⟨fun hv => ?_, fun hv hg => ?_⟩
    · by_contra hg
      unfold gated at he
      simp only [hg, ite_false] at he
      exact absurd he (ne_of_lt (lt_max_of_lt_left hv))
    · unfold gated at he
      simp only [hg, ite_true] at he
      exact absurd (he ▸ le_max_right (v s i) 0) (not_le.2 hv)
  have h1 := hj.le hP hD
  have h2 := mean_lt (C := C) (D := fun _ => (0 : ℝ)) (E := fun s => ∑ i ∈ I, max (v s i) 0 - ∑ i ∈ I, gated (go s i) (v s i))
    (fun s => sub_nonneg.2 (Finset.sum_le_sum fun i _ => hle s i))
    ⟨s, sub_pos.2 (Finset.sum_lt_sum (fun i _ => hle s i) ⟨i, hi, hlt⟩)⟩
  simp only [mul_zero, Finset.sum_const_zero] at h2
  linarith

theorem MarketFailuresTU.Externality.not_justified {lf lp : C.Law} {b : W.Being} {lvl : C.Action → ℝ} {π H : ℝ → ℝ} {κ qs : ℝ}
    (hE : MarketFailures.Externality C G lf lp b lvl π H κ qs) (hP : PaidBack C G lost lf lp)
    (h0 : ∑ s ∈ C.states, C.prob s * lost s ≤ 0) : ¬ C.Justified lf ∧ ∀ cap, ¬ C.JustifiedAPG cap lf := by
  refine rejected hP le_rfl (lt_of_le_of_lt h0 ?_)
  obtain ⟨s0, hs0⟩ := exists_selfish (C := C) hE.actor
  have h2 := mean_lt (C := C) (D := fun _ => (0 : ℝ)) (E := fun s => total C G lp s - total C G lf s)
    (fun s => by rw [hE.market, hE.pigou]; linarith [hE.efficient (lvl (C.act lf s b))])
    ⟨s0, by
      have hm := MarketFailures.act_level_max hE.actor hs0 hE.level (hE.payoff s0)
      have := MarketFailures.market_inefficient hm hE.efficient (hE.smooth_payoff _) (hE.smooth_harm _) (hE.harm _)
      rw [hE.market, hE.pigou]; linarith⟩
  simpa only [mul_zero, Finset.sum_const_zero] using h2

theorem CivilGaps.HoursCap.not_justified {lf lc : C.Law} {b : W.Being} {lvl : C.Action → ℝ} {π H : ℝ → ℝ} {κ qs : ℝ}
    (hC : CivilGaps.HoursCap C G lf lc b lvl π H κ qs) (hP : PaidBack C G lost lf lc)
    (h0 : ∑ s ∈ C.states, C.prob s * lost s ≤ 0) : ¬ C.Justified lf ∧ ∀ cap, ¬ C.JustifiedAPG cap lf := by
  refine rejected hP le_rfl (lt_of_le_of_lt h0 ?_)
  obtain ⟨s0, hs0⟩ := exists_selfish (C := C) hC.actor
  have h2 := mean_lt (C := C) (D := fun _ => (0 : ℝ)) (E := fun s => total C G lc s - total C G lf s)
    (fun s => sub_nonneg.2 (hC.total_le s))
    ⟨s0, by
      have hm := MarketFailures.act_level_max hC.actor hs0 hC.level (hC.payoff s0)
      have hge := CivilGaps.market_hours_ge hm hC.efficient (strictMono_of_deriv_pos hC.harm)
      have hlt := MarketFailures.market_inefficient hm hC.efficient (hC.smooth_payoff _) (hC.smooth_harm _) (hC.harm _)
      rw [hC.uncapped, hC.capped, min_eq_right hge]; linarith⟩
  simpa only [mul_zero, Finset.sum_const_zero] using h2

theorem Administration.bureau_budget_not_justified {lB lL : C.Law} {a b c q : ℝ} (hP : PaidBack C G lost lB lL)
    (hD : ∑ s ∈ C.states, C.prob s * (Administration.nSurplus a b c ((a - c) / b) - Administration.nSurplus a b c q) ≤
      ∑ s ∈ C.states, C.prob s * (total C G lL s - total C G lB s))
    (hw : ∑ s ∈ C.states, C.prob s * lost s <
      ∑ s ∈ C.states, C.prob s * (Administration.nSurplus a b c ((a - c) / b) - Administration.nSurplus a b c q)) :
    ¬ C.Justified lB ∧ ∀ cap, ¬ C.JustifiedAPG cap lB :=
  rejected hP hD hw

theorem Administration.wrong_provider_not_justified {lX lR : C.Law} {σ θ eX eR : ℝ} (hP : PaidBack C G lost lX lR)
    (hD : ∑ s ∈ C.states, C.prob s * (Administration.hsv σ θ eR - Administration.hsv σ θ eX) ≤
      ∑ s ∈ C.states, C.prob s * (total C G lR s - total C G lX s))
    (hw : ∑ s ∈ C.states, C.prob s * lost s <
      ∑ s ∈ C.states, C.prob s * (Administration.hsv σ θ eR - Administration.hsv σ θ eX)) :
    ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG cap lX :=
  rejected hP hD hw

theorem Cyberspace.nonrival_exclusion_rejected {ι : Type*} {lx lo : C.Law} {U : Finset ι} {θ : ι → ℝ} {p : ℝ} (hP : PaidBack C G lost lx lo)
    (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ U, θ i - Property.excluded θ U p) ≤ ∑ s ∈ C.states, C.prob s * (total C G lo s - total C G lx s))
    (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (∑ i ∈ U, θ i - Property.excluded θ U p)) :
    ¬ C.Justified lx ∧ ∀ cap, ¬ C.JustifiedAPG cap lx :=
  rejected hP hD hw

theorem DerivedCivil.openAccess_not_justified {lo lq : C.Law} {A : ℝ → ℝ} {c : ℝ} {lvl : C.Action → ℝ} {κ : C.State → W.Being → ℝ}
    (hO : CivilGaps.OpenAccess C lo G A c lvl κ) {Xs : ℝ} (hX : Property.IsEfficient A c Xs) (hP : PaidBack C G lost lo lq)
    (h0 : ∑ s ∈ C.states, C.prob s * lost s ≤ 0)
    (hD : ∑ s ∈ C.states, C.prob s * (Property.surplus A c Xs - Property.surplus A c (Property.tot G (CivilGaps.effort lo lvl s))) ≤
      ∑ s ∈ C.states, C.prob s * (total C G lq s - total C G lo s))
    {j : W.Being} (hj : j ∈ G) (hej : ∀ s, 0 < CivilGaps.effort lo lvl s j)
    (hY : ∀ s, 0 < Property.tot G (CivilGaps.effort lo lvl s) - CivilGaps.effort lo lvl s j)
    (hder : ∀ s, ∃ d < 0, HasDerivAt A d (Property.tot G (CivilGaps.effort lo lvl s))) :
    ¬ C.Justified lo ∧ ∀ cap, ¬ C.JustifiedAPG cap lo := by
  refine rejected hP hD (lt_of_le_of_lt h0 ?_)
  obtain ⟨s0, hs0⟩ := exists_selfish (C := C) (hO.actor j hj)
  have h2 := mean_lt (C := C) (D := fun _ => (0 : ℝ))
    (E := fun s => Property.surplus A c Xs - Property.surplus A c (Property.tot G (CivilGaps.effort lo lvl s)))
    (fun s => sub_nonneg.2 (hX.2 _ (Finset.sum_nonneg fun b hb => hO.effort_nonneg s b hb)))
    ⟨s0, by
      obtain ⟨d, hd, hA⟩ := hder s0
      have := Lex.DerivedCivil.waste_one hX (hej s0) (hY s0)
        (fun y hy => Lex.DerivedCivil.openAccess_best_response hO hj hs0 y hy) hA hd
      linarith⟩
  simpa only [mul_zero, Finset.sum_const_zero] using h2

theorem NydMxiMarkets.package_not_justified {T : Type*} {law : Finset T → C.Law} {B : Finset T → ℝ} {c : T → ℝ} {θ : ℝ} {P P' : Finset T}
    (hP : PaidBack C G lost (law P) (law P'))
    (hD : ∑ s ∈ C.states, C.prob s * (NydMxiMarkets.net B c θ P' - NydMxiMarkets.net B c θ P) ≤
      ∑ s ∈ C.states, C.prob s * (total C G (law P') s - total C G (law P) s))
    (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (NydMxiMarkets.net B c θ P' - NydMxiMarkets.net B c θ P)) :
    ¬ C.Justified (law P) ∧ ∀ cap, ¬ C.JustifiedAPG cap (law P) :=
  rejected hP hD hw

theorem rejected_of_sure {l'' : C.Law} (hl'' : l'' ∈ C.feasible) (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l'' s b) {c : W.Being → ℝ}
    (hc : ∀ s, ∀ b ∈ G, c b ≤ C.welfare l'' s b) (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hlt : ∑ s ∈ C.states, C.prob s * C.welfare l s b₀ < mass C * c b₀) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l := by
  refine not_justified_of_levels hl'' (fun b => ?_) ⟨b₀, ?_⟩
  · by_cases hb : b ∈ G
    · exact Or.inr ⟨c b, fun s => hc s b hb, hmean b hb⟩
    · exact Or.inl fun s => hout s b hb
  · refine lt_of_lt_of_le hlt ?_
    rw [mass, Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hc s b₀ hb₀) (C.prob_pos s).le

theorem rejected_of_risk {l'' : C.Law} (hl'' : l'' ∈ C.feasible) (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l'' s b) {c : W.Being → ℝ}
    (hc : ∀ s, ∀ b ∈ G, c b ≤ C.welfare l'' s b) (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    {s₁ s₂ : C.State} (hrisk : C.welfare l s₁ b₀ ≠ C.welfare l s₂ b₀) : ¬ C.Justified l := by
  obtain ⟨s₀, hs₀⟩ := General.CostlyCover.exists_below_of_risk (hmean b₀ hb₀) hrisk
  refine not_justified_of_prospectsWhole ⟨l'', hl'', fun φ hφ b => ?_, fun z => min z (c b₀), chooser_min _, b₀, ?_⟩
  · by_cases hb : b ∈ G
    · exact expect_le_of_floor (x := c b) (fun s => hc s b hb) (hmean b hb) hφ
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hout s b hb)) (C.prob_pos s).le
  · unfold Contract.expect
    refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le) ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
    · simp only [min_eq_right (hc s b₀ hb₀)]; exact min_le_right _ _
    · simp only [min_eq_right (hc s₀ b₀ hb₀), min_eq_left hs₀.le]; exact hs₀

theorem paidBack_of_better {l'' : C.Law} (hl'' : l'' ∈ C.feasible) (hge : ∀ s b, C.welfare l s b ≤ C.welfare l'' s b)
    (hgt : ∃ s, ∃ b ∈ G, C.welfare l s b < C.welfare l'' s b) (l' : C.Law) :
    ∃ lost : C.State → ℝ, PaidBack C G lost l l' ∧
      ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (total C G l' s - total C G l s) := by
  refine ⟨fun s => total C G l' s - total C G l'' s, ⟨l'', hl'', fun s b => C.welfare l'' s b - C.welfare l' s b, fun s b _ => hge s b,
    fun s b _ => by linarith, fun b _ => Or.inl fun s => ⟨fun _ => by linarith [hge s b], fun _ => by linarith [hge s b]⟩, mean_le fun s => ?_⟩,
    mean_lt (fun s => ?_) ?_⟩
  · unfold total; rw [Finset.sum_sub_distrib]; linarith
  · have : total C G l s ≤ total C G l'' s := Finset.sum_le_sum fun b _ => hge s b
    linarith
  · obtain ⟨s, b, hb, h⟩ := hgt
    have : total C G l s < total C G l'' s := Finset.sum_lt_sum (fun b _ => hge s b) ⟨b, hb, h⟩
    exact ⟨s, by linarith⟩

theorem StatusLifts.no_liability_rejected [Nonempty C.State] {X : Type*} [LinearOrder X] [OrderBot X] {c π : X → ℝ} {H : ℝ} {x xs : X} (hc : StrictMono c)
    (hpays : ∃ y, Torts.socialCost c π H y < Torts.socialCost c π H ⊥) (hx : Minimizes c x) (hs : Torts.EfficientCare c π H xs)
    {lN lL : C.Law} (hP : PaidBack C G lost lN lL) (h0 : ∑ s ∈ C.states, C.prob s * lost s ≤ 0)
    (hD : ∑ s ∈ C.states, C.prob s * (Torts.socialCost c π H x - Torts.socialCost c π H xs) ≤
      ∑ s ∈ C.states, C.prob s * (total C G lL s - total C G lN s)) : ¬ C.Justified lN ∧ ∀ cap, ¬ C.JustifiedAPG cap lN := by
  refine rejected hP hD (lt_of_le_of_lt h0 ?_)
  have hp : 0 < Torts.socialCost c π H x - Torts.socialCost c π H xs := by
    obtain ⟨y, hy⟩ := not_forall.1 (Torts.none_inefficient hc hpays hx)
    exact sub_pos.2 (lt_of_le_of_lt (hs y) (not_le.1 hy))
  have h2 := mean_lt (C := C) (D := fun _ => (0 : ℝ)) (E := fun _ => Torts.socialCost c π H x - Torts.socialCost c π H xs) (fun _ => hp.le)
    ⟨Classical.arbitrary _, hp⟩
  simpa only [mul_zero, Finset.sum_const_zero] using h2

theorem StatusLifts.race_not_justified {J : Type*} [Fintype J] {β κ ν : J → ℝ} (hβ : 0 < ∑ i, β i) {a d : ℝ} (hd : 0 < d) {t : J → ℝ}
    {lloc lco : C.Law} (hP : PaidBack C G lost lloc lco) (h0 : ∑ s ∈ C.states, C.prob s * lost s ≤ 0) [Nonempty C.State]
    (hD : ∑ s ∈ C.states, C.prob s * (∑ i, StatusLifts.VH β κ ν a (fun j => t j + d) i - ∑ i, StatusLifts.VH β κ ν a t i) ≤
      ∑ s ∈ C.states, C.prob s * (total C G lco s - total C G lloc s))
    (hν : ∀ i, 1 < ν i) (hk : ∀ i, 0 ≤ StatusLifts.kH β κ a t i) (hk' : ∃ i, 0 < StatusLifts.kH β κ a t i) :
    ¬ C.Justified lloc ∧ ∀ cap, ¬ C.JustifiedAPG cap lloc := by
  refine rejected hP hD (lt_of_le_of_lt h0 ?_)
  have hp := StatusLifts.total_shift_pos hβ κ ν a hd t hν hk hk'
  have h2 := mean_lt (C := C) (D := fun _ => (0 : ℝ))
    (E := fun _ => ∑ i, StatusLifts.VH β κ ν a (fun j => t j + d) i - ∑ i, StatusLifts.VH β κ ν a t i)
    (fun _ => by linarith) ⟨Classical.arbitrary _, by linarith⟩
  simpa only [mul_zero, Finset.sum_const_zero] using h2

theorem Property.right_to_higher_value_veil {lX lR : C.Law} {vX vR : ℝ} (hP : PaidBack C G lost lX lR)
    (hD : ∑ s ∈ C.states, C.prob s * (vR - vX) ≤ ∑ s ∈ C.states, C.prob s * (total C G lR s - total C G lX s))
    (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (vR - vX)) :
    ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG cap lX :=
  rejected hP hD hw

theorem HumanRights.return_rejected_with_sharing [DecidableEq W.Being] {b : W.Being} {H : C.State → ℝ} (hP : PaidBack C G lost l l') (hb : b ∈ G)
    (hgain : ∑ s ∈ C.states, C.prob s * H s ≤ ∑ s ∈ C.states, C.prob s * (C.welfare l' s b - C.welfare l s b))
    (hw : ∑ s ∈ C.states, C.prob s * lost s <
      ∑ s ∈ C.states, C.prob s * (H s - ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c))) :
    ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l := by
  refine rejected hP ?_ hw
  have e : ∀ s, total C G l' s - total C G l s =
      (C.welfare l' s b - C.welfare l s b) - ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) := fun s => by
    unfold total
    rw [← Finset.add_sum_erase G _ hb, ← Finset.add_sum_erase G (fun c => C.welfare l s c) hb, Finset.sum_sub_distrib]
    ring
  simp only [e, mul_sub, Finset.sum_sub_distrib] at hgain ⊢
  linarith

open Classical in

theorem Polities.own_vote_rejected {S : Finset W.Being} (hS : S.Nonempty) {lU lX : C.Law} (hP : PaidBack C G lost lX lU)
    (hgain : ∀ b ∈ S, C.expWelfare lU b < C.expWelfare lX b)
    (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (total C G lU s - total C G lX s)) :
    0 < C.margin S lX lU ∧ ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG cap lX :=
  ⟨margin_pos_of_all hS hgain, rejected hP le_rfl hw⟩

theorem Contracts.justified_remedy_efficient [DecidableEq W.Being] {lX lE : C.Law} {bu se : W.Being} (hbs : bu ≠ se)
    (hP : PaidBack C {bu, se} lost lX lE) (hj : Chosen C lX) :
    ∑ s ∈ C.states, C.prob s * (C.welfare lE s bu + C.welfare lE s se - (C.welfare lX s bu + C.welfare lX s se)) ≤
      ∑ s ∈ C.states, C.prob s * lost s :=
  hj.le hP (mean_le fun s => by unfold total; rw [Finset.sum_pair hbs, Finset.sum_pair hbs])

end Hand

namespace IP

open Lex.IP

variable {W : World} {C : Contract W} {G : Finset W.Being} {Θ : Type*} {ΘF : Set Θ} {pol : Θ → C.Law} {policy : C.Law → Θ} {S : Θ → ℝ}
  {base lost : C.State → ℝ}

theorem justified_max (hF : PolicyFamily C G ΘF pol policy S base) {l : C.Law} (h : Chosen C l) {θ : Θ} (hθ : θ ∈ ΘF)
    (hP : PaidBack C G lost l (pol θ)) :
    ∑ s ∈ C.states, C.prob s * (S θ - S (policy l)) ≤ ∑ s ∈ C.states, C.prob s * lost s :=
  h.le hP (mean_le fun s => by
    have h1 : total C G l s ≤ base s + S (policy l) := hF.total_le l h.feasible s
    have h2 : total C G (pol θ) s = base s + S θ := hF.total_pol θ hθ s
    linarith)

theorem justified_max' [Nonempty C.State] (hF : PolicyFamily C G ΘF pol policy S base) {l : C.Law} (h : Chosen C l) {θ : Θ} (hθ : θ ∈ ΘF)
    (hP : PaidBack C G lost l (pol θ)) (h0 : ∑ s ∈ C.states, C.prob s * lost s ≤ 0) : S θ ≤ S (policy l) := by
  by_contra hn
  have h1 := justified_max hF h hθ hP
  have h2 := mean_lt (C := C) (D := fun _ => (0 : ℝ)) (E := fun _ => S θ - S (policy l)) (fun _ => (sub_pos.2 (lt_of_not_ge hn)).le)
    ⟨Classical.arbitrary _, sub_pos.2 (lt_of_not_ge hn)⟩
  simp only [mul_zero, Finset.sum_const_zero] at h2
  linarith

theorem justified_unique [Nonempty C.State] (hF : PolicyFamily C G ΘF pol policy S base) {l : C.Law} (h : Chosen C l) {θs : Θ} (hθs : θs ∈ ΘF)
    (hP : PaidBack C G lost l (pol θs)) (h0 : ∑ s ∈ C.states, C.prob s * lost s ≤ 0) (huniq : ∀ θ ∈ ΘF, θ ≠ θs → S θ < S θs) :
    policy l = θs := by
  by_contra hne
  exact absurd (justified_max' hF h hθs hP h0) (not_le.2 (huniq _ (hF.policy_mem l h.feasible) hne))

theorem justified_unique_cost (hF : PolicyFamily C G ΘF pol policy S base) {l : C.Law} (h : Chosen C l) {θs : Θ} (hθs : θs ∈ ΘF)
    (hP : PaidBack C G lost l (pol θs))
    (hw : policy l ≠ θs → ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (S θs - S (policy l))) : policy l = θs := by
  by_contra hne
  exact absurd (justified_max hF h hθs hP) (not_le.2 (hw hne))

theorem justified_least [Nonempty C.State] {wk : Work} {pol : ℝ → C.Law} {policy : C.Law → ℝ}
    (hF : PolicyFamily C G (Set.Icc 0 1) pol policy wk.surplus base) {l : C.Law} (h : Chosen C l) (hu : wk.UniqueOpt)
    (hP : PaidBack C G lost l (pol wk.least)) (h0 : ∑ s ∈ C.states, C.prob s * lost s ≤ 0) : policy l = wk.least :=
  justified_unique hF h ⟨Work.least_nonneg, Work.least_le_one hu.prof_pos hu.le_one⟩ hP h0
    fun _ hx hne => Work.surplus_lt_least hu.prof_pos hu.dwl_pos hu.value hx.1 hne

theorem justified_anyway [Nonempty C.State] {wk : Work} {pol : ℝ → C.Law} {policy : C.Law → ℝ}
    (hF : PolicyFamily C G (Set.Icc 0 1) pol policy wk.surplus base) {l : C.Law} (h : Chosen C l) (hπ : 0 < wk.prof) (hd : 0 < wk.dwl)
    (hanyway : wk.cost ≤ wk.own) (hv : wk.cost < wk.val + wk.own) (hP : PaidBack C G lost l (pol 0))
    (h0 : ∑ s ∈ C.states, C.prob s * lost s ≤ 0) : policy l = 0 := by
  have e := Work.least_eq_zero hπ hanyway
  rw [justified_least hF h ⟨hπ, hd, by rw [e]; linarith, by linarith⟩ (e.symm ▸ hP) h0, e]

theorem justified_need [Nonempty C.State] {ι : Type*} [Fintype ι] {wk : ι → Work} {pol : (ι → ℝ) → C.Law} {policy : C.Law → ι → ℝ}
    (hF : PolicyFamily C G {τ : ι → ℝ | ∀ i, τ i ∈ Set.Icc 0 1} pol policy (Work.ruleTotal wk) base) {l : C.Law} (h : Chosen C l)
    (hu : ∀ i, (wk i).UniqueOpt) (hP : PaidBack C G lost l (pol fun i => (wk i).least)) (h0 : ∑ s ∈ C.states, C.prob s * lost s ≤ 0) :
    policy l = fun i => (wk i).least :=
  justified_unique hF h (fun i => ⟨Work.least_nonneg, Work.least_le_one (hu i).prof_pos (hu i).le_one⟩) hP h0
    fun _ hτ hne => Work.need_rule_unique wk hu (fun i => (hτ i).1) hne

theorem justified_kind_blind [Nonempty C.State] {ι : Type*} [Fintype ι] {wk : ι → Work} {pol : (ι → ℝ) → C.Law} {policy : C.Law → ι → ℝ}
    (hF : PolicyFamily C G {τ : ι → ℝ | ∀ i, τ i ∈ Set.Icc 0 1} pol policy (Work.ruleTotal wk) base) {l : C.Law} (h : Chosen C l)
    (hu : ∀ i, (wk i).UniqueOpt) (hP : PaidBack C G lost l (pol fun i => (wk i).least)) (h0 : ∑ s ∈ C.states, C.prob s * lost s ≤ 0) {i j : ι}
    (hij : wk i = wk j) : policy l i = policy l j := by
  rw [justified_need hF h hu hP h0]
  simp only [hij]

theorem justified_interior [Nonempty C.State] {ι : Type*} [Fintype ι] {wk : ι → Work} {pol : ℝ → C.Law} {policy : C.Law → ℝ}
    (hF : PolicyFamily C G (Set.Icc 0 1) pol policy (Work.total wk) base) {l : C.Law} (h : Chosen C l) (hπ : ∀ i, 0 < (wk i).prof)
    (hd : ∀ i, 0 ≤ (wk i).dwl) (hc : ∀ i, (wk i).own < (wk i).cost) (hne : ∀ i, (wk i).cost - (wk i).own ≠ (wk i).prof)
    (hv : ∀ i, (wk i).cost - (wk i).own < (wk i).prof → 0 ≤ (wk i).val + (wk i).own - (wk i).cost - (wk i).dwl) {j : ι}
    (hj : (wk j).cost - (wk j).own < (wk j).prof) (hdj : 0 < (wk j).dwl) {xs : ℝ} (hxs : xs ∈ Set.Icc (0 : ℝ) 1)
    (hbest : ∀ x ∈ Set.Icc (0 : ℝ) 1, Work.total wk x ≤ Work.total wk xs) (hP : PaidBack C G lost l (pol xs))
    (h0 : ∑ s ∈ C.states, C.prob s * lost s ≤ 0) : 0 < policy l ∧ policy l < 1 := by
  have hm := hF.policy_mem l h.feasible
  exact Work.optimal_interior wk hπ hd hc hne hv hj hdj hm.1 hm.2 fun x hx0 hx1 =>
    (hbest x ⟨hx0, hx1⟩).trans (justified_max' hF h hxs hP h0)

theorem justified_later_shortens [Nonempty C.State] {pol : ℝ → C.Law} {policy : C.Law → ℝ} {Sp Sl : ℝ → ℝ}
    (hF : PolicyFamily C G (Set.Icc 0 1) pol policy (fun x => Sp x + Sl x) base) {l : C.Law} (h : Chosen C l)
    (hl : StrictAntiOn Sl (Set.Icc 0 1)) {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hmax : ∀ x ∈ Set.Icc (0 : ℝ) 1, Sp x ≤ Sp x₁)
    (hP : PaidBack C G lost l (pol x₁)) (h0 : ∑ s ∈ C.states, C.prob s * lost s ≤ 0) : policy l ≤ x₁ := by
  have hm := hF.policy_mem l h.feasible
  by_contra hgt
  have h1 := justified_max' hF h hx₁ hP h0
  have h2 := hl hx₁ hm (lt_of_not_ge hgt)
  have h3 := hmax _ hm
  linarith

theorem OneWork.justified_least [Nonempty C.State] [DecidableEq W.Being] {ip : ℝ → C.Law} {cr : W.Being} {U : Finset W.Being} {wk : Work}
    {val pay dw : W.Being → ℝ} {base' : C.State → W.Being → ℝ} (h : OneWork C ip cr U wk val pay dw base') (hu : wk.UniqueOpt) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hP : PaidBack C (insert cr U) lost (ip x) (ip wk.least)) (h0 : ∑ s ∈ C.states, C.prob s * lost s ≤ 0)
    (hj : Chosen C (ip x)) : x = wk.least := by
  by_contra hne
  have h1 := hj.le hP le_rfl
  have hlt := Work.surplus_lt_least hu.prof_pos hu.dwl_pos hu.value hx0 hne
  have hd : ∀ s, 0 < total C (insert cr U) (ip wk.least) s - total C (insert cr U) (ip x) s := fun s => by
    unfold total
    rw [h.total_eq hx0 hx1, h.total_eq Work.least_nonneg (Work.least_le_one hu.prof_pos hu.le_one)]
    linarith
  have h2 := mean_lt (C := C) (D := fun _ => (0 : ℝ))
    (E := fun s => total C (insert cr U) (ip wk.least) s - total C (insert cr U) (ip x) s) (fun s => (hd s).le) ⟨Classical.arbitrary _, hd _⟩
  simp only [mul_zero, Finset.sum_const_zero] at h2
  linarith

end IP

end Lex.BareRepay
