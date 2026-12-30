import Lex.Insurance
import Lex.CriminalGeneral
import Lex.CivilGapsII
import Lex.RankFree
import Lex.RescueRefusal
import Lex.Obligations
import Lex.Transport
import Lex.CommercialFinance
import Lex.Insolvency
import Lex.Torts
import Lex.QuickWins
import Lex.RulesPresumptions
import Lex.BenchmarkGaps
import Lex.CivilExactConditions
import Lex.SettledFamilies
import Lex.Corporations
import Lex.Family
import Lex.CleanLifts
import Lex.StatusProxies

open Finset Set

namespace Lex
namespace Clauses
namespace Civil

section V119

variable {W : World} {C : Contract W}

def V119_1 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lW lI : C.Law), Contract.Waste C G lW lI → Contract.SharesGain C G lW lI → ¬ C.Justified lW

theorem V119_1_iff (C : Contract W) : V119_1 C ↔ True :=
  iff_true_intro fun _ _ _ h hS => Insurance.wager_not_justified_of_sharesGain h hS

def V119_3 (C : Contract W) : Prop :=
  ∀ (l : C.Law) (s : C.State) (b : W.Being) (harm refrain : C.Action) (p e : ℝ),
    Contract.Choice C l s b harm refrain p (0 - 0 - e) → W.actor b → C.selfish s b → 0 < e → C.act l s b ≠ harm

theorem V119_3_iff (C : Contract W) : V119_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ h hb hs he => Insurance.indemnity_no_harm h hb hs le_rfl he

def V119_4 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lW lI : C.Law) (w0 : ℝ), Contract.Waste C G lW lI → (∀ b ∈ G, C.chance b = w0) →
    ¬ C.Superior lW lI

theorem V119_4_iff (C : Contract W) : V119_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hch => Insurance.wager_not_superior h hch

end V119

section V120

variable {W : World} {C : Contract W}

def V120_1 (C : Contract W) : Prop :=
  ∀ (lN lD : C.Law) (x y : W.Being), CriminalGeneral.EasyRescue C lN lD x y → lD ∈ C.feasible → ¬ C.Justified lN

theorem V120_1_iff (C : Contract W) : V120_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hD => h.noDuty_not_justified hD

def V120_2 (C : Contract W) : Prop :=
  ∀ (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b y : W.Being)
    (x : W.Liberty), ¬ C.free l b x → lift l b x ∈ C.feasible → b ≠ y → C.chance b = C.chance y →
    ∀ c H : C.State → ℝ, (∀ s, 0 ≤ c s) → (∀ s, C.welfare (lift l b x) s b = C.welfare l s b + c s) →
    (∀ s, C.welfare (lift l b x) s y = C.welfare l s y - H s) →
    (∀ s a, a ≠ b → a ≠ y → C.welfare (lift l b x) s a = C.welfare l s a) →
    ∑ s ∈ C.states, C.prob s * H s ≤ ∑ s ∈ C.states, C.prob s * c s → ¬ Contract.WeighedFreedomStrict C compt lift l

theorem V120_2_iff (C : Contract W) : V120_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hx hf hby hch c H hc hb hy hrest hcost =>
    CriminalGeneral.costly_duty_not_strict hx hf hby hch c H hc hb hy hrest hcost

def V120_3 (C : Contract W) : Prop :=
  ∀ (lN lD : C.Law) (x y : W.Being), x ≠ y → C.chance x = C.chance y →
    (∀ s b, b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lD s b) → ∀ w c H : C.State → ℝ,
    (∀ s, 0 ≤ c s) → (∀ s, c s ≤ H s) →
    (∀ s, (C.welfare lN s x = C.welfare lD s x ∧ C.welfare lN s y = C.welfare lD s y) ∨
      (∃ r v, ((r = x ∧ v = y) ∨ (r = y ∧ v = x)) ∧ C.welfare lN s r = w s ∧ C.welfare lN s v = w s - H s ∧
        C.welfare lD s r = w s - c s ∧ C.welfare lD s v = w s)) →
    (∃ s, C.welfare lN s x + C.welfare lN s y < C.welfare lD s x + C.welfare lD s y) →
    lD ∈ C.feasible → C.Superior lD lN ∧ ¬ C.Justified lN

theorem V120_3_iff (C : Contract W) : V120_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ hxy hch ho _ _ _ hc hcH he hg hD =>
    CivilGapsII.damages_superior hxy hch ho hc hcH he hg hD

open HybridRisk in

def V120_4 (ρ Δ D r : ℝ) : Prop := ¬ (ρ * Δ + r < ρ * D)

open HybridRisk in

theorem V120_4_iff {cap : W.Being → Prop} (hcap : ∀ b, cap b) (b₀ : W.Being) {wL wC : C.State → W.Being → ℝ}
    {m ρ Δ D r : ℝ} (hC : ∀ a, ex C wC a = m) (hL : ∀ a, ex C wL a = m + ρ * (Δ - D) + r) :
    V120_4 ρ Δ D r ↔ PrefersH C cap wL wC := by
  rw [RankFree.refusal_alike_iff hcap b₀ hC hL, V120_4, not_lt]

def V120_4c (t g ℓ b ℓp δ : ℝ) (_a : ℝ) : Prop := (1 - t) * ℓ + b * ℓp + δ * (1 + b) < t * g

def V120_4c_fix (t g ℓ b ℓp δ a : ℝ) : Prop := (1 - t) * ℓ + b * ℓp + δ * (1 + b) + a < t * g

theorem V120_4c_fix_iff (t g ℓ b ℓp δ a : ℝ) :
    V120_4c_fix t g ℓ b ℓp δ a ↔ 0 < RescueRefusal.net t g ℓ b ℓp δ a :=
  (RescueRefusal.survives_iff t g ℓ b ℓp δ a).symm

theorem V120_4c_gap (t g ℓ b ℓp δ a : ℝ) (ha : 0 ≤ a) :
    (V120_4c t g ℓ b ℓp δ a ↔ 0 < RescueRefusal.net t g ℓ b ℓp δ a) ↔
      (V120_4c t g ℓ b ℓp δ a → V120_4c_fix t g ℓ b ℓp δ a) := by
  rw [← V120_4c_fix_iff]
  unfold V120_4c V120_4c_fix
  constructor
  · intro h; exact h.1
  · intro h; exact ⟨h, fun h' => by linarith⟩

def V120_5 (_π R c H : ℝ) : Prop := c ≤ R ∧ R ≤ H

def V120_5_derived (π R c H : ℝ) : Prop := Obligations.Attempts π R c ∧ R ≤ H

def V120_5_fix (π R c H : ℝ) : Prop := c / π ≤ R ∧ R ≤ H

theorem V120_5_fix_iff {π R c H : ℝ} (hπ : 0 < π) : V120_5_fix π R c H ↔ V120_5_derived π R c H := by
  rw [V120_5_fix, V120_5_derived, Obligations.attempts_iff hπ]

theorem V120_5_gap {π R c H : ℝ} (hπ : 0 < π) (hπ1 : π ≤ 1) (hc : 0 ≤ c) :
    (V120_5 π R c H ↔ V120_5_derived π R c H) ↔ ¬ (c ≤ R ∧ R < c / π ∧ R ≤ H) := by
  rw [← V120_5_fix_iff hπ]
  have hcc : c ≤ c / π := by rw [le_div_iff₀ hπ]; nlinarith
  unfold V120_5 V120_5_fix
  constructor
  · rintro h ⟨h1, h2, h3⟩; exact absurd (h.1 ⟨h1, h3⟩).1 (not_le.2 h2)
  · intro h
    refine ⟨fun ⟨h1, h3⟩ => ⟨not_lt.1 fun h2 => h ⟨h1, h2, h3⟩, h3⟩, fun ⟨h1, h3⟩ => ⟨le_trans hcc h1, h3⟩⟩

def V120_5c (C : Contract W) : Prop :=
  ∀ (r v : W.Being) (lN lR : C.Law), Obligations.RewardedRescue C r v lN lR → lR ∈ C.feasible → ¬ C.Justified lN

theorem V120_5c_iff (C : Contract W) : V120_5c C ↔ True :=
  iff_true_intro fun _ _ _ _ h hf => h.not_justified hf

def V120_6 (C : Contract W) : Prop :=
  ∀ (r v : W.Being) (lN lE : C.Law) (e : C.State → ℝ), Obligations.Reimbursement C r v lN lE e → v ≠ r →
    C.chance v = C.chance r → lE ∈ C.feasible → ¬ C.Justified lN

theorem V120_6_iff (C : Contract W) : V120_6 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hvr hch hf => h.not_justified hvr hch hf

end V120

section V121

variable {W : World} {C : Contract W}

def V121_1 (C : Contract W) : Prop :=
  ∀ (F : Windfalls C) (x y : W.Being) (lN lR : C.Law) (t : C.State → ℝ), Obligations.MistakenPayment C F x y lN lR t →
    lR ∈ C.feasible → ¬ C.Justified lN

theorem V121_1_iff (C : Contract W) : V121_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ h hf => h.not_justified hf

def V121_2 : Prop := ∀ base t d : ℝ, 0 < d → base + t - d - (t - d) = base ∧ base + t - d - t < base

theorem V121_2_iff : V121_2 ↔ True := iff_true_intro fun _ _ _ hd => Obligations.change_of_position hd

end V121

section V122

variable {W : World} {C : Contract W}

def V122_1 (C : Contract W) [DecidableEq W.Being] : Prop :=
  ∀ (x y : W.Being) (lC lN : C.Law) (v c m : ℝ),
    Contract.JointCost C x y lC lN (fun _ => 0) (fun _ => - Obligations.claimSurplus v c m)
      (fun _ => - Obligations.contractSurplus v c) →
    x ≠ y → Contract.SharesGain C {x, y} lC lN → v < c → c ≤ m → C.State → ¬ C.Justified lC

theorem V122_1_iff (C : Contract W) [DecidableEq W.Being] : V122_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ h hxy hS hvc hcm s₀ =>
    Obligations.unrequested_not_justified_of_sharesGain h hxy hS hvc hcm s₀

def V122_2 : Prop :=
  ∀ v c m : ℝ, (0 ≤ Obligations.interestSurplus v c m ∧
    Obligations.claimSurplus v c m ≤ Obligations.interestSurplus v c m) ∧
    (c ≤ m → Obligations.interestSurplus v c m = Obligations.contractSurplus v c)

theorem V122_2_iff : V122_2 ↔ True :=
  iff_true_intro fun v c m => ⟨Obligations.interest_ge_claim v c m, fun h => Obligations.interest_efficient h⟩

def V122_2r (C : Contract W) : Prop := V120_6 C

theorem V122_2r_iff (C : Contract W) : V122_2r C ↔ True := V120_6_iff C

end V122

section V123

variable {W : World} {C : Contract W}

def V123_1 (C : Contract W) : Prop :=
  ∀ (r v : W.Being) (lN lR : C.Law), Obligations.RewardedRescue C r v lN lR → lR ∈ C.feasible → ¬ C.Justified lN

theorem V123_1_iff (C : Contract W) : V123_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hf => Transport.envSalvage_not_justified h hf

def V123_1b (_π R c Hp He : ℝ) : Prop := c ≤ R ∧ R ≤ Hp + He

def V123_1b_derived (π R c Hp He : ℝ) : Prop := Obligations.Attempts π R c ∧ R ≤ Hp + He

def V123_1b_fix (π R c Hp He : ℝ) : Prop := c / π ≤ R ∧ R ≤ Hp + He

theorem V123_1b_fix_iff {π R c Hp He : ℝ} (hπ : 0 < π) :
    V123_1b_fix π R c Hp He ↔ V123_1b_derived π R c Hp He :=
  V120_5_fix_iff hπ

theorem V123_1b_gap {π R c Hp He : ℝ} (hπ : 0 < π) (hπ1 : π ≤ 1) (hc : 0 ≤ c) :
    (V123_1b π R c Hp He ↔ V123_1b_derived π R c Hp He) ↔ ¬ (c ≤ R ∧ R < c / π ∧ R ≤ Hp + He) :=
  V120_5_gap hπ hπ1 hc

def V123_1h : Prop :=
  ∀ π c Hp He : ℝ, π * Hp < c → c ≤ π * (Hp + He) →
    ¬ Obligations.Attempts π Hp c ∧ Obligations.Attempts π (Hp + He) c

theorem V123_1h_iff : V123_1h ↔ True :=
  iff_true_intro fun _ _ _ _ hl he => Transport.propertyOnly_underinduces hl he

end V123

section V124

variable {W : World} {C : Contract W}

def V124_1 : Prop :=
  ∀ p ρ ρ' : ℝ, 0 < p → p < 1 → ρ' < ρ → Insolvency.breakEven p ρ < Insolvency.breakEven p ρ'

theorem V124_1_iff : V124_1 ↔ True := iff_true_intro fun _ _ _ hp0 hp hρ => Insolvency.breakEven_lt hp0 hp hρ

def V124_2 (C : Contract W) : Prop :=
  (∀ (lS lN : C.Law) (d : W.Being) (κ : C.State → ℝ), Contract.Saving C lS lN d κ → lN ∈ C.feasible →
    ¬ C.Justified lS) ∧
  ∀ (G : Finset W.Being) (lS lN : C.Law) (κ : C.State → ℝ), Contract.Costlier C G lS lN κ →
    Contract.SharesGain C G lS lN → ¬ C.Justified lS

theorem V124_2_iff (C : Contract W) : V124_2 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ h hf => CommercialFinance.secretLien_not_justified h hf,
    fun _ _ _ _ h hS => CommercialFinance.hiddenLien_not_justified_of_sharesGain h hS⟩

def V125_2 : Prop := ∀ (k : ℕ) (fn ft : ℝ), 1 ≤ k → fn ≤ ft → 0 ≤ ft → fn ≤ k * ft

theorem V125_2_iff : V125_2 ↔ True :=
  iff_true_intro fun _ _ _ hk hf hft => CommercialFinance.one_filing_covers hk hf hft

def V126_1 (C : Contract W) : Prop := V124_2 C

theorem V126_1_iff (C : Contract W) : V126_1 C ↔ True := V124_2_iff C

def V126_3 (C : Contract W) : Prop := V124_2 C

theorem V126_3_iff (C : Contract W) : V126_3 C ↔ True := V124_2_iff C

def V126_2 : Prop :=
  ∀ N M h fn ft q r : ℝ, 0 ≤ N → 0 ≤ M * h → fn ≤ ft → q ≤ r → N * fn + M * h * q ≤ N * ft + M * h * r

theorem V126_2_iff : V126_2 ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hN hMh hf hq => CommercialFinance.notice_le_transaction hN hMh hf hq

end V124

section V127

variable {W : World} {C : Contract W}

def V127_1 (C : Contract W) : Prop :=
  ∀ (l : C.Law) (s : C.State) (b : W.Being) (a a' : C.Action) (p e : ℝ), W.actor b → C.selfish s b →
    Contract.Choice C l s b a a' p (0 - e) → 0 < e → C.act l s b ≠ a

theorem V127_1_iff (C : Contract W) : V127_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hb hs h he => CommercialFinance.selfish_no_race hb hs h he

def V128 (C : Contract W) : Prop :=
  ∀ (lN lP : C.Law) (f n d : W.Being) (A V D I : C.State → ℝ) (w : C.State → W.Being → ℝ),
    CivilGapsII.PMFinance C lN lP f n d A V D I w → lP ∈ C.feasible → ¬ C.Justified lN

theorem V128_iff (C : Contract W) : V128 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ h hf => h.not_justified hf

def V129 (C : Contract W) : Prop :=
  (∀ c c' q : ℝ, c < c' → c < q → CommercialFinance.bearerCost c q < CommercialFinance.bearerCost c' q) ∧
  ∀ (G : Finset W.Being) (l l' : C.Law) (κ : C.State → ℝ), Contract.Costlier C G l l' κ → Contract.SharesGain C G l l' →
    ¬ C.Justified l

theorem V129_iff (C : Contract W) : V129 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ h hq => CommercialFinance.loss_to_cheaper_avoider h hq,
    fun _ _ _ _ h hS => h.not_justified_of_sharesGain hS⟩

def V130 (C : Contract W) : Prop :=
  (∀ (l : C.Law) (s : C.State) (b : W.Being) (a a' : C.Action) (p g : ℝ), W.actor b → C.selfish s b →
    Contract.Choice C l s b a a' p g → 0 < g → C.act l s b ≠ a') ∧
  ∀ p ρ ρ' : ℝ, 0 < p → p < 1 → ρ' < ρ → Insolvency.breakEven p ρ < Insolvency.breakEven p ρ'

theorem V130_iff (C : Contract W) : V130 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ _ _ _ hb hs h hg => CommercialFinance.selfish_converts hb hs h hg,
    fun _ _ _ hp0 hp hρ => CommercialFinance.noProceeds_raises_rate hp0 hp hρ⟩

end V127

section V131

variable {W : World} {C : Contract W}

def V131_1 : Prop :=
  ∀ w cs cj : ℝ, (w ≤ 1 → cs ≤ cj → CommercialFinance.objectionCost w cs cj ≤ cj) ∧
    (w < 1 → cs < cj → CommercialFinance.objectionCost w cs cj < cj)

theorem V131_1_iff : V131_1 ↔ True :=
  iff_true_intro fun _ _ _ => ⟨fun h1 h2 => CommercialFinance.objection_le_judicial h1 h2,
    fun h1 h2 => CommercialFinance.objection_lt_judicial h1 h2⟩

def V131_2 : Prop :=
  (∀ D Pl Ph eh el : ℝ, eh - el < Ph - Pl → Pl - (Ph - D) - el < D - eh) ∧
  ∀ D Pl Ph : ℝ, D ≤ Pl → Pl ≤ Ph → min Pl D = min Ph D

theorem V131_2_iff : V131_2 ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ _ h => CommercialFinance.marketValue_sells_well h,
    fun _ _ _ hD h => CommercialFinance.creditor_indifferent hD h⟩

def V131_3 : Prop := ∀ V D : ℝ, D < V → min V D < V

theorem V131_3_iff : V131_3 ↔ True := iff_true_intro fun _ _ h => CommercialFinance.strictForeclosure_gain h

def V132_1 (C : Contract W) : Prop :=
  ∀ (D : Finset W.Being) (lN lF : C.Law) (t : W.Being → ℝ) (b₀ : W.Being) (s₀ : C.State), Contract.Cut C D lN lF t →
    b₀ ∈ D → C.welfare lN s₀ b₀ < t b₀ → C.Superior lF lN

theorem V132_1_iff (C : Contract W) : V132_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ h hb hs => CommercialFinance.hardware_floor_superior h hb hs

def V133 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (l l' : C.Law) (κ : C.State → ℝ), Contract.Costlier C G l l' κ → Contract.SharesGain C G l l' →
    ¬ C.Justified l

theorem V133_iff (C : Contract W) : V133 C ↔ True := iff_true_intro fun _ _ _ _ h hS => h.not_justified_of_sharesGain hS

end V131

section V134

variable {W : World} {C : Contract W}

def V134_3 : Prop :=
  ∀ R s0 s : ℝ, 0 ≤ R → 0 < s → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → R + n * s0 < CommercialFinance.chainCost s n

theorem V134_3_iff : V134_3 ↔ True :=
  iff_true_intro fun _ _ _ hR hs => CommercialFinance.register_eventually_cheaper hR hs

def V135_1 (C : Contract W) : Prop := V124_2 C

theorem V135_1_iff (C : Contract W) : V135_1 C ↔ True := V124_2_iff C

def V135_4 (C : Contract W) : Prop := V124_2 C

theorem V135_4_iff (C : Contract W) : V135_4 C ↔ True := V124_2_iff C

def V135_2 : Prop :=
  ∀ c c' q : ℝ, c < c' → c < q → CommercialFinance.bearerCost c q < CommercialFinance.bearerCost c' q

theorem V135_2_iff : V135_2 ↔ True :=
  iff_true_intro fun _ _ _ h hq => CommercialFinance.loss_to_cheaper_avoider h hq

def V135_3 (C : Contract W) : Prop :=
  ∀ (lK lV : C.Law) (d : W.Being) (κ : C.State → ℝ), Contract.Saving C lK lV d κ → lV ∈ C.feasible →
    ¬ C.Justified lK

theorem V135_3_iff (C : Contract W) : V135_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hf => CommercialFinance.antiAssign_not_justified h hf

def V136 (C : Contract W) : Prop := V129 C

theorem V136_iff (C : Contract W) : V136 C ↔ True := V129_iff C

def V137_1 : Prop := V135_2

theorem V137_1_iff : V137_1 ↔ True := V135_2_iff

def V137_2 (C : Contract W) : Prop :=
  ∀ (l : C.Law) (s : C.State) (b : W.Being) (a a' : C.Action) (p d g S : ℝ), W.actor b → C.selfish s b →
    Contract.Choice C l s b a a' p ((1 - d) * g - d * S) → g < d * (g + S) → C.act l s b ≠ a

theorem V137_2_iff (C : Contract W) : V137_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hb hs h hd => CommercialFinance.selfish_no_forgery hb hs h hd

def V138_1 : Prop :=
  ∀ a₁ b₁ a₂ b₂ k₁ k₂ q₁ L₁ q₂ L₂ η : ℝ, a₁ ≤ b₁ → b₂ ≤ a₂ → (k₁ = a₁ ∨ k₁ = b₁) → (k₂ = b₂ ∨ k₂ = a₂) →
    Torts.bearerCost a₁ q₁ L₁ η + Torts.bearerCost b₂ q₂ L₂ η ≤
      Torts.bearerCost k₁ q₁ L₁ η + Torts.bearerCost k₂ q₂ L₂ η

theorem V138_1_iff : V138_1 ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ _ h1 h2 hk1 hk2 => Torts.by_control h1 h2 hk1 hk2

end V134

section V139

variable {W : World} {C : Contract W}

def V139_1 : Prop :=
  ∀ N R c₁ k : ℝ, 0 < c₁ → c₁ ≤ 1 → 1 < R → 0 ≤ k → k + 1 ≤ N → Finance.early N c₁ (k + 1) < Finance.late N R c₁ k

theorem V139_1_iff : V139_1 ↔ True :=
  iff_true_intro fun _ _ _ _ hc0 hc1 hR hk hkN => Insolvency.no_race_of_solvent hc0 hc1 hR hk hkN

def V139_2 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lR lS : C.Law) (m : C.State → ℝ) (w0 : ℝ), Insolvency.Race C G lR lS m w0 →
    (∃ s, ∃ b ∈ G, C.welfare lR s b < m s) → lS ∈ C.feasible → C.Superior lS lR ∧ ¬ C.Justified lR

theorem V139_2_iff (C : Contract W) : V139_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hr hf => ⟨h.superior hr, h.not_justified hr hf⟩

open Contract in

def V139_5 (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (lE lU : C.Law), stepChecks C I {l | C.Justified l} = {lE, lU} →
    EqualRightsAmong C (AlikeV C) lE → ¬ EqualRightsAmong C (AlikeV C) lU → C.Cascade I t = {lE}

theorem V139_5_iff (C : Contract W) : V139_5 C ↔ True :=
  iff_true_intro fun _ _ _ _ h3 hE hU => SettledFamilies.rights_settles h3 hE hU

def V140_1 (C : Contract W) : Prop :=
  (∀ (G : Finset W.Being) (lR lS : C.Law) (m : C.State → ℝ) (w0 : ℝ), Insolvency.Race C G lR lS m w0 →
    (∃ s, ∃ b ∈ G, C.welfare lR s b < m s) → lS ∈ C.feasible → ¬ C.Justified lR) ∧
  ∀ (l : C.Law) (s : C.State) (b : W.Being) (a a' : C.Action) (p κ' : ℝ), W.actor b → C.selfish s b →
    Contract.Choice C l s b a a' p (0 - κ') → 0 < κ' → C.act l s b ≠ a

theorem V140_1_iff (C : Contract W) : V140_1 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ _ h hr hf => CommercialFinance.preference_not_justified h hr hf,
    fun _ _ _ _ _ _ _ hb hs h hκ => CommercialFinance.selfish_no_grab hb hs h hκ⟩

def V140_2 : Prop := ∀ A D t : ℝ, ¬ min (A - t + t) D < min A D

theorem V140_2_iff : V140_2 ↔ True := iff_true_intro CivilGapsII.exchange_not_harmful

def V141 (C : Contract W) : Prop :=
  ∀ (lS lA : C.Law) (d : W.Being) (κ : C.State → ℝ), Contract.Saving C lS lA d κ → lA ∈ C.feasible →
    ¬ C.Justified lS

theorem V141_iff (C : Contract W) : V141 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hf => CommercialFinance.strongArm_not_justified h hf

end V139

section V142

variable {W : World} {C : Contract W}

def V142_1 : Prop := ∀ v k : ℝ, 0 < CommercialFinance.assumeValue v k ↔ k < v

theorem V142_1_iff : V142_1 ↔ True := iff_true_intro fun _ _ => CommercialFinance.assume_iff

def V142_2 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lD lA : C.Law), Contract.Waste C G lD lA → Contract.SharesGain C G lD lA → ¬ C.Justified lD

theorem V142_2_iff (C : Contract W) : V142_2 C ↔ True :=
  iff_true_intro fun _ _ _ h hS => Insolvency.deviation_not_justified_of_sharesGain h hS

def V143_2 (C : Contract W) : Prop :=
  (∀ c d π : ℝ, 0 < c → c ≤ d → π < 1 → π * c < min c d) ∧
  ∀ (lS lN : C.Law) (d : W.Being) (κ : C.State → ℝ), Contract.Saving C lS lN d κ → lN ∈ C.feasible →
    ¬ C.Justified lS

theorem V143_2_iff (C : Contract W) : V143_2 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ hc hcd hπ => CommercialFinance.setoff_priority hc hcd hπ,
    fun _ _ _ _ h hf => CommercialFinance.secretLien_not_justified h hf⟩

def V144 : Prop :=
  (∀ A S δ : ℝ, 0 < δ → A ≤ S → min (A - δ) S < min A S) ∧ ∀ A S δ : ℝ, min (A - δ + δ) S = min A S

theorem V144_iff : V144 ↔ True :=
  iff_true_intro ⟨fun _ _ _ hδ hAS => CommercialFinance.unprotected_stay_loss hδ hAS,
    CommercialFinance.protected_stay_keeps⟩

def V145 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lD lA : C.Law) (κ : C.State → ℝ), Contract.Costlier C G lD lA κ →
    Contract.SharesGain C G lD lA → ¬ C.Justified lD

theorem V145_iff (C : Contract W) : V145 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hS => CommercialFinance.uptier_not_justified_of_sharesGain h hS

end V142

section V146

variable {W : World} {C : Contract W}

def V146_1 (C : Contract W) : Prop := V142_2 C

theorem V146_1_iff (C : Contract W) : V146_1 C ↔ True := V142_2_iff C

def V146_2 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lR lS : C.Law) (m : C.State → ℝ) (w0 : ℝ), Insolvency.Race C G lR lS m w0 →
    (∃ s, ∃ b ∈ G, C.welfare lR s b < m s) → C.Superior lS lR

theorem V146_2_iff (C : Contract W) : V146_2 C ↔ True := iff_true_intro fun _ _ _ _ _ h hr => h.superior hr

def V147_1 (P L : ℝ) : Prop := (if L < P then P else L) = max P L

theorem V147_1_iff (P L : ℝ) : V147_1 P L ↔ Insolvency.realized P L = max P L := Iff.rfl

def V147_2 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lV lM : C.Law), Contract.Waste C G lV lM → Contract.SharesGain C G lV lM → ¬ C.Justified lV

theorem V147_2_iff (C : Contract W) : V147_2 C ↔ True :=
  iff_true_intro fun _ _ _ h hS => Insolvency.valuation_not_justified_of_sharesGain h hS

def V147_2c_fix (_w k p e H : ℝ) : Prop := k ≤ (p - e) * H

theorem V147_2c_fix_iff (w k p e H : ℝ) :
    V147_2c_fix w k p e H ↔ RulesPresumptions.lot id w p H ≤ RulesPresumptions.inq id w k e H :=
  RulesPresumptions.util_inquiry_iff.symm

def V147_2c (w k p e H : ℝ) : Prop := V147_2c_fix w k p e H

theorem V147_2c_iff (w k p e H : ℝ) :
    V147_2c w k p e H ↔ RulesPresumptions.lot id w p H ≤ RulesPresumptions.inq id w k e H := V147_2c_fix_iff w k p e H

theorem V147_2c_gap (w k p e H : ℝ) :
    ¬ RulesPresumptions.lot id w p H ≤ RulesPresumptions.inq id w k e H ↔ (p - e) * H < k := by
  rw [← V147_2c_fix_iff]
  exact not_le

def V148_1 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lN lF : C.Law) (Vs : ℝ), Contract.SharesSure C G lN lF →
    (∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lF s b) → (∀ s, Contract.total C G lF s = Vs) →
    ∑ s ∈ C.states, C.prob s * Contract.total C G lN s < Contract.mass C * Vs → ¬ C.Justified lN

theorem V148_1_iff (C : Contract W) : V148_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ hS hout hsure hmean => Insolvency.noDuty_not_justified_of_sharesSure hS hout hsure hmean

def V148_2 (g q f : ℝ) : Prop := g ≤ q * (1 + f)

theorem V148_2_iff {g q f D : ℝ} (hD : 0 < D) :
    V148_2 g q f ↔ ∀ d, 0 ≤ d → d ≤ D → Corporations.divert g q f d ≤ Corporations.divert g q f 0 :=
  (QuickWins.delay_deterred_iff hD).symm

def V148_2l (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lN lL : C.Law) (κ : C.State → ℝ) (g D : ℝ), Contract.SharesGain C G lN lL →
    (∀ s x, x ∉ G → C.welfare lN s x ≤ C.welfare lL s x) → (∀ s, Contract.total C G lN s = κ s + (g * D - D)) →
    (∀ s, Contract.total C G lL s = κ s + 0) → g < 1 → 0 < D → ¬ C.Justified lN

theorem V148_2l_iff (C : Contract W) [Nonempty C.State] : V148_2l C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hS hout hN hL hg hD =>
    QuickWins.noLiability_not_justified_of_sharesGain hS hout hN hL hg hD

end V146

section V149

variable {W : World} {C : Contract W}

def V149_1 (C : Contract W) : Prop :=
  ∀ (D : Finset W.Being) (lN lD : C.Law) (t : W.Being → ℝ) (b₀ : W.Being) (s₀ : C.State), Contract.Cut C D lN lD t →
    b₀ ∈ D → C.welfare lN s₀ b₀ < t b₀ → C.Superior lD lN

theorem V149_1_iff (C : Contract W) : V149_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ h hb hs => Insolvency.discharge_superior h hb hs

def V149_2 (C : Contract W) : Prop :=
  ∀ (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (lN lD : C.Law) (b : W.Being) (z : W.Liberty),
    Insolvency.PerpetualDebt C bySurrender irreversible lN lD b z →
    ¬ Contract.NoSurrenderEnforced C bySurrender irreversible lN

theorem V149_2_iff (C : Contract W) : V149_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ h => h.breaks_rule

def V149_3 (D y n : ℝ) : Prop :=
  Insolvency.dischargeGain D y n = 0 ∧ ∀ n', Insolvency.dischargeGain D y n' = 0 → n ≤ n'

theorem V149_3_iff {D y n : ℝ} (hy : 0 < y) : V149_3 D y n ↔ n = D / y := by
  have key : ∀ m, Insolvency.dischargeGain D y m = 0 ↔ D / y ≤ m := by
    intro m
    rw [Insolvency.dischargeGain_eq, div_le_iff₀ hy]
    constructor
    · intro h
      by_contra hc
      have : 0 < D - m * y := by linarith [not_le.1 hc]
      have h2 : max (D - m * y) 0 = D - m * y := max_eq_left this.le
      linarith [h2 ▸ h]
    · intro h; exact max_eq_right (by linarith)
  unfold V149_3
  rw [key]
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm (h2 _ ((key _).2 le_rfl)) h1
  · rintro rfl; exact ⟨le_rfl, fun n' h => (key n').1 h⟩

def V150_1 (C : Contract W) : Prop :=
  ∀ (D : Finset W.Being) (lN lD : C.Law) (t : W.Being → ℝ) (b₀ : W.Being) (s₀ : C.State), Contract.Cut C D lN lD t →
    b₀ ∈ D → C.welfare lN s₀ b₀ < t b₀ → lD ∈ C.feasible → ¬ C.Justified lN

theorem V150_1_iff (C : Contract W) : V150_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ h hb hs hf => Insolvency.seizure_below_floor_not_justified h hb hs hf

open Contract in

def V150_2 (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (lA lB : C.Law), stepRights C I {l | C.Justified l} = {lA, lB} → Floor C t lA →
    ¬ Floor C t lB → C.Cascade I t = {lA}

theorem V150_2_iff (C : Contract W) : V150_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ h4 hA hB => SettledFamilies.floor_settles h4 hA hB

def V151_1 (C : Contract W) : Prop :=
  ∀ (k : W.Being) (V : Finset W.Being) (lD lX : C.Law) (base : W.Being → ℝ) (h a : ℝ),
    Corporations.Vehicle C k V lD lX base h a → W.actor k → 0 ≤ a → a < h → V.Nonempty → lX ∈ C.feasible →
    ¬ C.Justified lD

theorem V151_1_iff (C : Contract W) : V151_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hD hk ha hah hV hf => Insolvency.maliceDebt_not_justified hD hk ha hah hV hf

def V151_1n (C : Contract W) : Prop :=
  ∀ {X : Type} (c q : X → ℝ) (h : ℝ) (xD xs : X) (G : Finset W.Being) (lD lX : C.Law) (base : W.Being → ℝ),
    Corporations.EfficientCare c q h xs → ¬ Corporations.EfficientCare c q h xD →
    Corporations.Reciprocal C G lD base (Corporations.socialCost c q h xD) →
    Corporations.Insured C G lX base (Corporations.socialCost c q h xs) →
    (∀ s b, b ∉ G → C.welfare lX s b = C.welfare lD s b) → ∀ b0 : W.Being, b0 ∈ G → C.states.Nonempty →
    lX ∈ C.feasible → C.Superior lX lD ∧ ¬ C.Justified lD

theorem V151_1n_iff (C : Contract W) : V151_1n C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hs hne hR hI hout _ hb0 hst hf =>
    BenchmarkGaps.negligentDebt_not_justified hs hne hR hI hout hb0 hst hf

def V151_1c (c q q' H : ℝ) : Prop := c < (q - q') * H

theorem V151_1c_iff (w c q q' H : ℝ) :
    V151_1c c q q' H ↔ RulesPresumptions.lot id w q H < RulesPresumptions.inq id w c q' H := by
  unfold V151_1c RulesPresumptions.lot RulesPresumptions.inq
  simp only [id]
  constructor <;> intro h <;> nlinarith

def V151_1d (C : Contract W) : Prop :=
  ∀ (lX lD : C.Law) (v i : W.Being) (u : C.State → ℝ), v ≠ i → C.chance v = C.chance i →
    (∀ s, C.welfare lD s v = C.welfare lX s v - u s) → (∀ s, C.welfare lD s i = C.welfare lX s i + u s) →
    (∀ s, 0 ≤ u s) → (∀ s, C.welfare lX s i ≤ C.welfare lX s v - u s) →
    (∀ s b, b ≠ v → b ≠ i → C.welfare lX s b ≤ C.welfare lD s b) →
    (∃ s, 0 < u s ∧ C.welfare lX s i + u s ≤ C.welfare lX s v - u s) → C.Superior lD lX

theorem V151_1d_iff (C : Contract W) : V151_1d C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hvi hch hv hi hu hm hr hp => CivilExactConditions.nonDeterring_discharge_superior hvi hch hv hi hu hm hr hp

def V151_3 (C : Contract W) : Prop :=
  ∀ (lX lD : C.Law) (v i : W.Being) (u : C.State → ℝ), i ≠ v → C.chance i = C.chance v →
    (∀ s, C.welfare lX s i = C.welfare lD s i - u s) → (∀ s, C.welfare lX s v = C.welfare lD s v + u s) →
    (∀ s, 0 ≤ u s) → (∀ s, C.welfare lD s v ≤ C.welfare lD s i - u s) →
    (∀ s b, b ≠ i → b ≠ v → C.welfare lD s b ≤ C.welfare lX s b) →
    (∃ s, 0 < u s ∧ C.welfare lD s v + u s ≤ C.welfare lD s i - u s) → C.Superior lX lD

theorem V151_3_iff (C : Contract W) : V151_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hiv hch hi hv hu hm hr hp => CivilExactConditions.nonDeterring_exclusion_superior hiv hch hi hv hu hm hr hp

end V149

section V152

variable {W : World} {C : Contract W}

def V152_1 (C : Contract W) : Prop :=
  ∀ lC lL : C.Law, lL ∈ C.feasible → (∀ s b, C.welfare lC s b ≤ C.welfare lL s b) →
    (∃ s b, C.welfare lC s b < C.welfare lL s b) → ¬ C.Justified lC

theorem V152_1_iff (C : Contract W) : V152_1 C ↔ True :=
  iff_true_intro fun _ _ hf hle hlt => Insolvency.perCopy_not_justified hf hle hlt

def V152_3 (C : Contract W) : Prop :=
  ∀ (K : Control C) (e b : W.Being), W.lineage e = W.lineage b →
    K.Same e b ∧ (K.SameOwner e b ↔ K.owner (.inl e) = K.owner (.inl b)) ∧
      (K.owner (.inl e) ≠ K.owner (.inl b) → ¬ K.SameOwner e b)

theorem V152_3_iff (C : Contract W) : V152_3 C ↔ True :=
  iff_true_intro fun K _ _ hL => CivilGapsII.lineage_estate_rule K hL

def V153_1 (C : Contract W) : Prop :=
  ∀ {X : Type} (c q : X → ℝ) (h : ℝ) (xA xs : X) (G : Finset W.Being) (lP lC : C.Law) (base : W.Being → ℝ),
    Corporations.EfficientCare c q h xs → ¬ Corporations.EfficientCare c q h xA →
    Corporations.Reciprocal C G lP base (Corporations.socialCost c q h xA) →
    Corporations.Insured C G lC base (Corporations.socialCost c q h xs) →
    (∀ s b, b ∉ G → C.welfare lC s b = C.welfare lP s b) → ∀ b0 : W.Being, b0 ∈ G → C.states.Nonempty →
    lC ∈ C.feasible → C.Superior lC lP ∧ ¬ C.Justified lP

theorem V153_1_iff (C : Contract W) : V153_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hs hne hR hI hout _ hb0 hst hf =>
    Insolvency.fullPriority_not_justified hs hne hR hI hout hb0 hst hf

def V153_3 (C : Contract W) : Prop :=
  ∀ (lN lP : C.Law) (o : W.Being) (v : ℝ) (sf : C.State → ℝ), (∀ s, C.welfare lN s o = v - sf s) →
    (∀ s, C.welfare lP s o = v - (∑ t ∈ C.states, C.prob t * sf t) / Contract.mass C) →
    (∀ s b, b ≠ o → C.welfare lN s b ≤ C.welfare lP s b) → ∀ s0 : C.State,
    (∑ t ∈ C.states, C.prob t * sf t) / Contract.mass C < sf s0 → C.Superior lP lN

theorem V153_3_iff (C : Contract W) : V153_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hN hP hr _ h0 => QuickWins.undiversified_protection_superior hN hP hr h0

end V152

section V154

variable {W : World} {C : Contract W}

def V154_2 (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (P : Finset W.Being) (l l' : C.Law), Contract.Harmless C D P l l' → l' ∈ C.feasible →
    ¬ C.Justified l

theorem V154_2_iff (C : Contract W) : V154_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hl' => h.not_justified hl'

def V155_1 (C : Contract W) : Prop := V154_2 C

theorem V155_1_iff (C : Contract W) : V155_1 C ↔ True := V154_2_iff C

def V155_2 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (l l' : C.Law) (m : C.State → ℝ) (w0 : ℝ), (∀ b ∈ G, C.chance b = w0) →
    (∀ s, ∀ b ∈ G, C.welfare l' s b = m s) → (∀ s, ∑ b ∈ G, C.welfare l s b ≤ G.card * m s) →
    (∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) → (∃ s₀, ∃ b₀ ∈ G, C.welfare l s₀ b₀ < m s₀) →
    C.Superior l' l

theorem V155_2_iff (C : Contract W) : V155_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hch heq hmean hout hs => Family.equal_shares_superior hch heq hmean hout hs

def V156 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lA lB : C.Law), Family.IncapableUnion C k t lA lB → W.actor k → lB ∈ C.feasible →
    ¬ C.Justified lA

theorem V156_iff (C : Contract W) : V156 C ↔ True := iff_true_intro fun _ _ _ _ h hk hf => h.not_justified hk hf

def V157_1 (C : Contract W) [DecidableEq W.Being] : Prop :=
  ∀ (x y : W.Being) (lM lU : C.Law), Family.DivorceRules C x y lM lU → x ≠ y → Contract.SharesGain C {x, y} lM lU →
    ¬ C.Justified lM

theorem V157_1_iff (C : Contract W) [DecidableEq W.Being] : V157_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hxy hS => h.not_justified_of_sharesGain hxy hS

def V157_2 (u₁ u₂ o₁ o₂ : ℝ) : Prop := u₁ < o₁ - (u₂ - o₂)

theorem V157_2_iff (u₁ u₂ o₁ o₂ : ℝ) : V157_2 u₁ u₂ o₁ o₂ ↔ u₁ + u₂ < o₁ + o₂ :=
  (Family.unilateral_compensated u₁ u₂ o₁ o₂).1

def V157_3 (C : Contract W) : Prop :=
  ∀ (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (x y : W.Being) (v p : ℝ)
    (cost : C.State → ℝ) (z : W.Liberty) (lS lD : C.Law), Contracts.Surrender C x y v p cost z lS lD → x ≠ y →
    W.actor x → (∀ s, C.bad s x → v < cost s) → lD ∈ C.feasible → bySurrender lS y z → irreversible lS y z →
    (∀ b w, bySurrender lD b w → ¬ irreversible lD b w) →
    ¬ C.Justified lS ∧ ¬ Contract.NoSurrenderEnforced C bySurrender irreversible lS

theorem V157_3_iff (C : Contract W) : V157_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ h hxy hx hab hf hby hirr hrev =>
    let r := Family.no_barred_exit h hxy hx hab hf hby hirr hrev
    ⟨r.1, r.2.1⟩

def V158_1 (C : Contract W) [DecidableEq W.Being] : Prop :=
  ∀ (lN lC : C.Law) (x y : W.Being) (gain : C.State → ℝ), x ≠ y → Contract.SharesGain C {x, y} lN lC →
    (∀ s, C.welfare lC s x + C.welfare lC s y = C.welfare lN s x + C.welfare lN s y + gain s) →
    (∃ s, 0 < gain s) → (∀ s b, b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lC s b) → ¬ C.Justified lN

theorem V158_1_iff (C : Contract W) [DecidableEq W.Being] : V158_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hxy hS htot hpos hrest =>
    Family.compensation_required_of_sharesGain hxy hS htot hpos hrest

def V158_2 (q R k : ℝ) : Prop := k ≤ (1 - q) * R

theorem V158_2_iff {q R k : ℝ} (hq0 : 0 ≤ q) (hR : 0 ≤ R) :
    V158_2 q R k ↔ ((k ≤ (1 - q) * R ∧ k ≤ R) ∨ (¬ k ≤ (1 - q) * R ∧ k ≤ (1 - q) * R)) :=
  (CleanLifts.limited_induces_iff hq0 hR).symm

def V158_2m (R σ : ℝ) : Prop := σ = R

theorem V158_2m_iff {q R σ : ℝ} (hq : 0 < q) :
    V158_2m R σ ↔ ∀ k : ℝ, 0 ≤ (1 - q) * R + q * σ - k ↔ 0 ≤ R - k :=
  (StatusProxies.fixed_payment_exact_iff hq).symm

def V158_3 (C : Contract W) : Prop :=
  ∀ (lS lL : C.Law) (x y : W.Being) (τ : ℝ) (wage : C.State → ℝ),
    (∀ s, C.welfare lL s x - C.welfare lS s x = τ ^ 2 * wage s ^ 2 / 2) →
    (∀ s, C.welfare lS s y ≤ C.welfare lL s y) → (∀ s b, b ≠ x → b ≠ y → C.welfare lS s b ≤ C.welfare lL s b) →
    τ ≠ 0 → (∃ s, wage s ≠ 0) → lL ∈ C.feasible → ¬ C.Justified lS

theorem V158_3_iff (C : Contract W) : V158_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hx hy hr hτ hw hf => Family.maintenance_lumpSum hx hy hr hτ hw hf

def V159_1 : Prop :=
  (∀ m : ℝ, 0 < m → ∃ u, 0 < u ∧ u - m ≤ 0) ∧
  ∀ q R : ℝ, 0 < q → q ≤ 1 → 0 < R → ∃ k, 0 < k ∧ k < R ∧ (1 - q) * R - k < 0 ∧ 0 < R - k

theorem V159_1_iff : V159_1 ↔ True :=
  iff_true_intro ⟨fun _ hm => CivilGapsII.support_deters_union hm,
    fun _ _ hq hq1 hR => CivilGapsII.unionCaused_gain hq hq1 hR⟩

def V159_2 (C : Contract W) : Prop := V158_3 C

theorem V159_2_iff (C : Contract W) : V159_2 C ↔ True := V158_3_iff C

end V154

end Civil
end Clauses
end Lex
