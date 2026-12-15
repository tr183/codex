import Lex.SettledFamilies
import Lex.FVKappa
import Lex.CostBenefit
import Lex.PropertyII
import Lex.CivilItems
import Lex.Contracts
import Lex.ContractsII
import Lex.BoundedTransfers
import Lex.Obligations
import Lex.Corporations
import Lex.ResidueCivil
import Lex.ResidueRules
import Lex.RankedRules
import Lex.Freedom
import Lex.Torts
import Lex.StandardsBurdens
import Lex.BurdensFunds

open Finset Set

namespace Lex
namespace Clauses
namespace Civil

section V5

variable {W : World}

open Contract in

def V5_2 (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (lA lB : C.Law), stepRights C I {l | C.Justified l} = {lA, lB} → Floor C t lA →
    ¬ Floor C t lB → C.Cascade I t = {lA}

theorem V5_2_iff (C : Contract W) : V5_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ h4 hA hB => SettledFamilies.floor_settles h4 hA hB

end V5

section V10

open CostBenefit

def V10_1t5 (m p : ℝ) : Prop := p = m

theorem V10_1t5_iff (a m p : ℝ) : V10_1t5 m p ↔ ∀ p', userW a m (a - p') ≤ userW a m (a - p) := by
  unfold V10_1t5
  constructor
  · intro e p'
    rw [e]
    have := CostBenefit.misprice_loss a m p'
    nlinarith [sq_nonneg (p' - m)]
  · intro hb
    by_contra hne
    have h1 := hb m
    have h2 := CostBenefit.misprice_loss a m p
    have h3 := CostBenefit.misprice_loss_pos hne
    linarith

end V10

section V11

open FVKappa

def V11_1t5 (κbar sbar mv x A : ℝ) : Prop := A = mv * mult κbar sbar + x

theorem V11_1t5_iff {κbar sbar mv : ℝ} (hκ : 1 ≤ κbar) (hs : 0 ≤ sbar) (hm : 0 ≤ mv) (x A : ℝ) :
    V11_1t5 κbar sbar mv x A ↔
      IsLeast {A' | ∀ κ s, 1 ≤ κ → κ ≤ κbar → 0 ≤ s → s ≤ sbar → mv * mult κ s + x ≤ A'} A := by
  have mem : mv * mult κbar sbar + x ∈
      {A' | ∀ κ s, 1 ≤ κ → κ ≤ κbar → 0 ≤ s → s ≤ sbar → mv * mult κ s + x ≤ A'} :=
    fun κ s h1 h2 h3 h4 => by
      have := mul_le_mul_of_nonneg_left (mult_mono h1 h2 h3 h4) hm
      linarith
  unfold V11_1t5
  constructor
  · rintro rfl
    exact ⟨mem, fun A' hA' => hA' κbar sbar hκ le_rfl hs le_rfl⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm (h2 mem) (h1 κbar sbar hκ le_rfl hs le_rfl)

def V11_1t5s (ρ μ s : ℝ) : Prop := s = ρ * μ / (1 + ρ * μ)

theorem V11_1t5s_iff {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (s : ℝ) :
    V11_1t5s ρ μ s ↔ s = sharePerp (1 / μ) (1 / (1 + ρ)) := by
  rw [V11_1t5s, sharePerp_eq_mu hμ hρ]

def V11_1t5e (m A : ℝ) : Prop := A = m

theorem V11_1t5e_iff (m A : ℝ) :
    V11_1t5e m A ↔ IsLeast {A' | ∀ κ r, 1 ≤ κ → r ≤ felt κ r (r - m + A')} A := by
  have mem : m ∈ {A' | ∀ κ r, 1 ≤ κ → r ≤ felt κ r (r - m + A')} :=
    fun κ r hκ => (netting_whole_iff hκ).2 le_rfl
  unfold V11_1t5e
  constructor
  · rintro rfl
    exact ⟨mem, fun A' hA' => (netting_whole_iff le_rfl).1 (hA' 1 0 le_rfl)⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm (h2 mem) ((netting_whole_iff le_rfl).1 (h1 1 0 le_rfl))

def V11_1t5o (mv x A : ℝ) : Prop := A = mv + x

theorem V11_1t5o_iff {sbar mv : ℝ} (hs : 0 ≤ sbar) (hm : 0 ≤ mv) (x A : ℝ) :
    V11_1t5o mv x A ↔
      IsLeast {A' | ∀ κ s, 1 ≤ κ → κ ≤ 1 → 0 ≤ s → s ≤ sbar → mv * mult κ s + x ≤ A'} A := by
  rw [← V11_1t5_iff le_rfl hs hm, V11_1t5, V11_1t5o, mult_one, mul_one]

def V11_1t5k (κbar mv x A : ℝ) : Prop := A = κbar * mv + x

theorem V11_1t5k_iff {κbar mv : ℝ} (hκ : 1 ≤ κbar) (hm : 0 ≤ mv) (x A : ℝ) :
    V11_1t5k κbar mv x A ↔
      IsLeast {A' | ∀ κ s, 1 ≤ κ → κ ≤ κbar → 0 ≤ s → s ≤ 1 → mv * mult κ s + x ≤ A'} A := by
  rw [← V11_1t5_iff hκ zero_le_one hm, V11_1t5, V11_1t5k]
  have : mv * mult κbar 1 = κbar * mv := by unfold mult; ring
  rw [this]

end V11

section V17

def V17_1 : Prop :=
  ∀ p w k : ℝ, 1 / 2 ≤ p → 0 ≤ k → ∀ φ : ℝ → ℝ, Monotone φ →
    (1 - p) * φ w + p * φ (w - k) ≤ p * φ w + (1 - p) * φ (w - k)

theorem V17_1_iff : V17_1 ↔ True :=
  iff_true_intro fun _ _ _ hp hk _ hφ => SettledFamilies.majority_default hp hk hφ

end V17

section V19

variable {W : World}

def V19_2b (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lN lP : C.Law) (κ : C.State → ℝ) (x y : ℝ), Contract.BoundedTransfers C G →
    lP ∈ C.feasible → (∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lP s b) →
    (∀ s, Contract.total C G lN s = κ s - x) → (∀ s, Contract.total C G lP s = κ s - y) → y < x →
    ¬ C.Justified lN

theorem V19_2b_iff (C : Contract W) [Nonempty C.State] : V19_2b C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hT hf hout hl hlc hxy =>
    Contract.costlier_not_justified_bt hT hf hout hl hlc hxy

end V19

section V20

variable {W : World}

def V20_3 (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (lP lM : C.Law) (h : W.Being), lM ∈ C.feasible → D.Only lP lM h →
    (∀ s, C.welfare lP s h ≤ C.welfare lM s h) → (∃ s, C.welfare lP s h < C.welfare lM s h) → ¬ C.Justified lP

theorem V20_3_iff (C : Contract W) : V20_3 C ↔ True :=
  iff_true_intro fun D _ _ _ hM hO hle hlt => PropertyII.perpetual_not_justified D hM hO hle hlt

open Contract in

def V20_5f (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (lK lE : C.Law), stepRights C I {l | C.Justified l} = {lK, lE} → Floor C t lK →
    ¬ Floor C t lE → C.Cascade I t = {lK}

theorem V20_5f_iff (C : Contract W) : V20_5f C ↔ True :=
  iff_true_intro fun _ _ _ _ h4 hA hB => SettledFamilies.floor_settles h4 hA hB

def V21_4t5 (f : ℕ → ℝ) : Prop := ∀ t, 0 ≤ f t

theorem V21_4t5_iff (f : ℕ → ℝ) :
    V21_4t5 f ↔ ∀ K N, K ≤ N → ∑ t ∈ range K, f t ≤ ∑ t ∈ range N, f t :=
  (CivilItems.entrenched_best_iff f).symm

open Contract in

def V21_4t5f (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (lK lE : C.Law), stepRights C I {l | C.Justified l} = {lK, lE} → Floor C t lK →
    ¬ Floor C t lE → C.Cascade I t = {lK}

theorem V21_4t5f_iff (C : Contract W) : V21_4t5f C ↔ True :=
  iff_true_intro fun _ _ _ _ h4 hA hB => SettledFamilies.floor_settles h4 hA hB

end V20

section V22

variable {W : World}

open Classical in

def V22_1 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lf lz : C.Law) (base : W.Being → ℝ) (m : ℝ) (y : C.State → ℝ),
    Contract.Regulation C G lf lz base m y → C.Justified lz → lf ∈ C.feasible → G.Nonempty →
    ∀ (r : W.Being) (Sstar Rgood Rbad : ℝ), (∀ s, ¬ C.bad s r → y s = Sstar - Rgood) →
      (∀ s, C.bad s r → y s = Sstar - Rbad) →
      (∑ s ∈ C.states.filter (C.bad · r), C.prob s) * Rbad +
        (∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s) * Rgood ≤
        (∑ s ∈ C.states, C.prob s) * (Sstar - m)

theorem V22_1_iff (C : Contract W) : V22_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hR h hlf hG _ _ _ _ hgood hbad =>
    PropertyII.zoning_capture_test hR h hlf hG hgood hbad

end V22

section V28

open ContractsII

def V28_3 : Prop :=
  ∀ ρ q K : ℝ, 0 < ρ → ∃ d₀, ∀ d, d₀ < d → mailboxCost ρ d q K < receiptCost ρ d

theorem V28_3_iff : V28_3 ↔ True := iff_true_intro fun _ _ _ hρ => mailbox_far hρ

end V28

section V29

variable {W : World}

def V29_1 (C : Contract W) [DecidableEq W.Being] [Nonempty C.State] : Prop :=
  ∀ (x y : W.Being) (l l' : C.Law) (κ c c' : C.State → ℝ) (k f : ℝ), Contract.JointCost C x y l l' κ c c' →
    x ≠ y → Contract.BoundedTransfers C {x, y} → l' ∈ C.feasible → (∀ s, κ s = k) → (∀ s, c' s = f) →
    Contract.mass C * f < ∑ s ∈ C.states, C.prob s * c s →
    (∀ s, ∀ b ∈ ({x, y} : Finset W.Being), Contract.WithinReach C s b (Contract.sureShare C {x, y} l (k - f) b)) →
    ¬ C.Justified l

theorem V29_1_iff (C : Contract W) [DecidableEq W.Being] [Nonempty C.State] : V29_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ h hxy hT hf hk hs hm hr =>
    Contract.JointCost.not_justified_of_mean_bt h hxy hT hf hk hs hm hr

open Contract in

def V29_2 (C : Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) :
    Prop :=
  ∀ l : C.Law, (∀ b x, C.free l b x) →
    ExAnteFreedomStrict C compt lift l ∧ ExAnteFreedom C compt lift l ∧ C.MaxFreedom l

theorem V29_2_iff (C : Contract W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) : V29_2 C compt lift ↔ True :=
  iff_true_intro fun _ h => Freedom.freedom_of_free h

end V29

section V31

variable {W : World}

def V31_2 (C : Contract W) [DecidableEq W.Being] : Prop :=
  ∀ (rep tp : W.Being) (lR lT : C.Law) (κ : C.State → ℝ) (cR cT : ℝ),
    Contract.JointCost C rep tp lR lT κ (fun _ => cR) (fun _ => cT) → rep ≠ tp →
    Contract.SharesGain C {rep, tp} lR lT → cT < cR → C.State → ¬ C.Justified lR

theorem V31_2_iff (C : Contract W) [DecidableEq W.Being] : V31_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ h hxy hS hlt s₀ =>
    Obligations.cheaper_bearer_not_justified_of_sharesGain h hxy hS hlt s₀

def V32_1 (C : Contract W) : Prop :=
  ∀ (O : Finset W.Being) (M : W.Being) (lN lG : C.Law) (base : W.Being → ℝ) (u0 V lam D κ sN sG : ℝ),
    Corporations.Agency C O M lN lG base u0 V lam D κ sN sG → κ < lam * D → O.Nonempty → Nonempty C.State →
    C.Superior lG lN

theorem V32_1_iff (C : Contract W) : V32_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ _ _ hA hκ hO hst => hA.superior hκ hO hst

def V34_1 (C : Contract W) : Prop :=
  ∀ (a₁ a₂ x y : W.Being) (lI lC : C.Law) (t : C.State → ℝ), Obligations.BothSides C a₁ a₂ x y lI lC t → x ≠ y →
    C.chance x = C.chance y → W.actor a₁ → (∀ s, C.bad s a₁ → C.bad s a₂) → C.Superior lC lI

theorem V34_1_iff (C : Contract W) : V34_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ h hxy hch ha htog => h.superior_of_together hxy hch ha htog

end V31

section V35

open Contracts

def V35_5 (v D : ℝ) : Prop := D = v

theorem V35_5_iff (v D : ℝ) : V35_5 v D ↔ ∀ c, joint v c D = joint v c v := expectation_unique.symm

def V35_5p : Prop := ∀ v π : ℝ, 0 < π → ∃ c, joint v c (v + π) < joint v c v

theorem V35_5p_iff : V35_5p ↔ True :=
  iff_true_intro fun v π hπ => ⟨v + π / 2, joint_lt_expectation (Or.inr ⟨by linarith, by linarith⟩)⟩

end V35

section V36

open Contracts

def V36_1r (v D : ℝ) : Prop := D = v

theorem V36_1r_iff (v D : ℝ) : V36_1r v D ↔ ∀ c, joint v c D = joint v c v := expectation_unique.symm

def V36_1b (kC kD PV PN : ℝ) : Prop := kC * PV ≤ kD * PN

variable {W : World} {C : Contract W}

theorem V36_1b_imp (B : StandardsBurdens.BurdenK C) :
    C.Prefers B.onClaimant B.onDefendant → V36_1b B.kC B.kD B.PV B.PN := by
  intro h
  rcases (BurdensFunds.BK.prefers_onClaimant_iff B).1 h with ⟨_, h2⟩ | h0
  · exact h2
  · unfold V36_1b
    rw [h0, mul_zero]
    exact mul_nonneg B.kD_pos.le B.PN_nonneg

def V36_1h : Prop := ∀ p kA kB : ℝ, 0 ≤ kA → kA ≤ kB → 1 / 2 ≤ p → (1 - p) * kA ≤ p * kB

theorem V36_1h_iff : V36_1h ↔ True :=
  iff_true_intro fun _ _ _ hA hAB hp => ResidueCivil.passes_of_half hA hAB hp

def V36_2 (P cI d : ℝ) : Prop := d ≤ P - cI

theorem V36_2_iff (P cI d : ℝ) : V36_2 P cI d ↔ ∀ cE, cE < cI → cE ≤ P - d := by
  unfold V36_2
  constructor
  · intro hd cE hE; exact ContractsII.expectation_blocks_none hd hE
  · intro h
    by_contra hd
    push Not at hd
    obtain ⟨cE, h1, h2⟩ := ContractsII.penalty_blocks hd
    have := h cE h1
    linarith

end V36

section V41

def V41_3b : Prop :=
  ∀ k k' q L η η' : ℝ, k ≤ k' → η ≤ η' → 0 ≤ q * L → Torts.bearerCost k q L η ≤ Torts.bearerCost k' q L η'

theorem V41_3b_iff : V41_3b ↔ True := iff_true_intro fun _ _ _ _ _ _ hk hη hqL => Torts.bearerCost_le hk hη hqL

end V41

section V43

variable {W : World} {C : Contract W}

def V43_2 : Prop := ∀ g h : ℝ, (∃ ρ, h ≤ ρ ∧ ρ ≤ g) ↔ h ≤ g

theorem V43_2_iff : V43_2 ↔ True := iff_true_intro fun _ _ => Contracts.informed_agree

def V43_4ct5 (B : StandardsBurdens.BurdenK C) : Prop :=
  (B.kD < B.kC ∧ B.kC * B.PV < B.kD * B.PN) ∨ (B.kC < B.kD ∧ B.kD * B.PN < B.kC * B.PV) ∨
    (B.kD = B.kC ∧ B.PN = B.PV)

theorem V43_4ct5_iff (B : StandardsBurdens.BurdenK C) (hV : 0 < B.PV) (hN : 0 < B.PN) :
    V43_4ct5 B ↔ ¬ C.Superior B.onDefendant B.onClaimant ∧ ¬ C.Superior B.onClaimant B.onDefendant :=
  (BurdensFunds.BK.neither_superior_iff B hV hN).symm

end V43

section V44

variable {W : World}

def V44_1 (C : Contract W) : Prop :=
  ∀ (lE lN : C.Law) (b cp : W.Being), RankedRules.Exit C lE lN b cp → lN ∈ C.feasible → ¬ C.Justified lE

theorem V44_1_iff (C : Contract W) : V44_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ M hf => M.lift_verdict.not_justified hf

def V44_1p (C : Contract W) : Prop :=
  ∀ (lE lN : C.Law), lN ∈ C.feasible →
    (∀ s b, (∑ t ∈ C.states, C.prob t * C.welfare lE t b) / Contract.mass C ≤ C.welfare lN s b) →
    ∀ b0 : W.Being, C.expect id lE b0 < C.expect id lN b0 → ¬ C.Justified lE

theorem V44_1p_iff (C : Contract W) : V44_1p C ↔ True :=
  iff_true_intro fun _ _ hN hfl _ hu => ResidueRules.pricedDischarge_not_justified hN hfl hu

open Contract in

def V44_4 (C : Contract W) : Prop :=
  ∀ (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (lD : C.Law),
    (∀ b w, bySurrender lD b w → ¬ irreversible lD b w) → C.Justified lD →
    C.JustifiedWithin {l | NoSurrenderEnforced C bySurrender irreversible l} lD

theorem V44_4_iff (C : Contract W) : V44_4 C ↔ True :=
  iff_true_intro fun _ _ _ hrev hj => Contract.justifiedWithin_of_justified hj fun b w _ hb => hrev b w hb

open Contract in

def V44_5 (C : Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) :
    Prop :=
  ∀ l : C.Law, (∀ b x, C.free l b x) →
    ExAnteFreedomStrict C compt lift l ∧ ExAnteFreedom C compt lift l ∧ C.MaxFreedom l

theorem V44_5_iff (C : Contract W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) : V44_5 C compt lift ↔ True :=
  iff_true_intro fun _ h => Freedom.freedom_of_free h

end V44

end Civil
end Clauses
end Lex
