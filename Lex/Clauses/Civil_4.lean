import Lex.Contracts
import Lex.ContractsII
import Lex.CopiesPair
import Lex.CivilExactConditions
import Lex.NYDCivilContracts
import Lex.RulesPresumptions
import Lex.BurdensFunds
import Lex.CivilGapsII
import Lex.RankFree
import Lex.Evidence
import Lex.Torts
import Lex.TortsII
import Lex.DerivedCivilII
import Lex.Intermediaries
import Lex.Derived
import Lex.CareErrors
import Lex.PremiseFacts
import Lex.Insurance
import Lex.LiabilityPayer
import Lex.Lineages
import Lex.SettledFamilies
import Lex.Animals
import Lex.BandsFractions
import Lex.QuickWins
import Lex.IP
import Lex.IPII
import Lex.CleanLifts
import Lex.CulturalProperty

open Finset Set

namespace Lex
namespace Clauses
namespace Civil

section Helper

open Torts

theorem liab_exact_iff (k h : ℝ) :
    (∀ (c π : Bool → ℝ) (x : Bool), Minimizes (fun y => c y + π y * k) x ↔ EfficientCare c π h x) ↔ k = h := by
  constructor
  · intro H
    by_contra hne
    let c : Bool → ℝ := fun b => if b then (k + h) / 2 else 0
    let π : Bool → ℝ := fun b => if b then 0 else 1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    ·
      have hm : Minimizes (fun y => c y + π y * k) false := by
        intro y; cases y <;> simp [c, π] <;> linarith
      have he := (H c π false).1 hm
      have := he true
      simp [socialCost, c, π] at this
      linarith
    · have hm : Minimizes (fun y => c y + π y * k) true := by
        intro y; cases y <;> simp [c, π] <;> linarith
      have he := (H c π true).1 hm
      have := he false
      simp [socialCost, c, π] at this
      linarith
  · rintro rfl c π x; exact Iff.rfl

end Helper

section V37

def V37_1 : Prop := ∀ μ k : ℝ, 0 ≤ k → 1 / 2 ≤ μ → (1 - μ) * k ≤ μ * k

theorem V37_1_iff : V37_1 ↔ True := iff_true_intro fun _ _ hk hμ => ContractsII.majoritarian hk hμ

def V37_2 : Prop :=
  ∀ (θ Lh Ll eh el : ℝ) (p : ℝ → ℝ) (a cd : ℝ), 0 ≤ θ → θ ≤ 1 → (∀ a, eh ≤ a + p a * Lh) →
    (∀ a, el ≤ a + p a * Ll) →
    θ * cd ≤ a + p a * (θ * Lh + (1 - θ) * Ll) - (θ * eh + (1 - θ) * el) →
    θ * eh + (1 - θ) * el + θ * cd ≤ a + p a * (θ * Lh + (1 - θ) * Ll)

theorem V37_2_iff : V37_2 ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ h0 h1 heh hel hcd => (ContractsII.hadley_le_of_free h0 h1 heh hel _ hcd).1

end V37

section V38

open Torts

def V38_1c (k q L η : ℝ) : Prop := bearerCost k q L η = min k (q * L * (1 + η))

theorem V38_1c_iff (k q L η : ℝ) : V38_1c k q L η ↔ True := iff_true_intro rfl

def V38_1 : Prop :=
  ∀ k k' q L η η' : ℝ, k ≤ k' → η ≤ η' → 0 ≤ q * L → bearerCost k q L η ≤ bearerCost k' q L η'

theorem V38_1_iff : V38_1 ↔ True := iff_true_intro fun _ _ _ _ _ _ hk hη hqL => bearerCost_le hk hη hqL

variable {W : World} {C : Contract W}

def V38_1k (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lY lX : C.Law) (y : W.Being), Contract.SharesSure C G lY lX →
    (∀ s b, b ∉ G → C.welfare lY s b ≤ C.welfare lX s b) → y ∈ G →
    ∀ s₁ s₂ : C.State, C.welfare lY s₁ y ≠ C.welfare lY s₂ y → ¬ C.Justified lY

theorem V38_1k_iff (C : Contract W) : V38_1k C ↔ True :=
  iff_true_intro fun _ _ _ _ hS hout hy _ _ hr => ContractsII.superiorRiskBearer_of_sharesSure hS hout hy hr

def V38_2 (g h : ℝ) : Prop := h ≤ g

theorem V38_2_iff (g h : ℝ) : V38_2 g h ↔ ∃ ρ, h ≤ ρ ∧ ρ ≤ g := Contracts.informed_agree.symm

end V38

section V39

open ContractsII

def V39_12 : Prop :=
  ∀ β G k A : ℝ, 0 ≤ β → 0 ≤ G → 0 ≤ A → relSurplus A (1 - β) G k ≤ relSurplus A 1 G k ∧ relSurplus 0 1 G k ≤ relSurplus A 1 G k

theorem V39_12_iff : V39_12 ↔ True := iff_true_intro fun _ _ _ _ hβ hG hA => duress_test_best hβ hG hA

open NYDCivilContracts in

def V39_3 : Prop :=
  ∀ {ι : Type} (I : Finset ι) (p x y : ι → ℝ), (∀ i ∈ I, 0 ≤ p i) → ∀ R : ι → Prop,
    joint I p x y R ≤ joint I p x y (gfTerm x y)

open NYDCivilContracts in

theorem V39_3_iff : V39_3 ↔ True := iff_true_intro fun _ _ _ _ hp R => joint_le_gf hp R

end V39

section V40

variable {W : World} {C : Contract W}

def V40_1 (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (lE lV : C.Law), Contracts.ConsentDefect C x y lE lV → x ≠ y → C.chance x = C.chance y →
    W.actor x → (∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y) →
    lV ∈ C.feasible → ¬ C.Justified lE

theorem V40_1_iff (C : Contract W) : V40_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hxy hch hx hl hf => Contracts.ConsentDefect.not_justified h hxy hch hx hl hf

def V40_2a (vE pE lose take nP nV : ℝ) : Prop :=
  vE < pE - take ∧ nV * take + max (vE + lose - pE) 0 * nP ≤ lose * nP

theorem V40_2a_gainCovers {vE pE lose take nP nV : ℝ} (hP : 0 ≤ nP) (hn : nP < nV) (htake : 0 < take) :
    V40_2a vE pE lose take nP nV ↔ RetreatRegion.GainCovers nP nV lose take (vE + lose) pE := by
  unfold V40_2a RetreatRegion.GainCovers
  set M := max (vE + lose - pE) 0 with hM
  have hnV : 0 < nV * take := mul_pos (hP.trans_lt hn) htake
  constructor
  · rintro ⟨h1, h2⟩
    right
    refine ⟨by linarith, ?_⟩
    rw [mul_sub]; linarith [mul_comm M nP, mul_comm lose nP]
  · rintro (h | ⟨h1, h2⟩)
    · exact absurd h hnV.ne'
    rw [mul_sub] at h2
    refine ⟨?_, by linarith [mul_comm M nP, mul_comm lose nP]⟩
    by_contra hc
    push Not at hc
    have hM1 : lose - take ≤ M := by rw [hM]; refine le_trans ?_ (le_max_left _ _); linarith
    have e1 : nP * (lose - M) ≤ nP * take := mul_le_mul_of_nonneg_left (by linarith) hP
    have e2 : nP * take < nV * take := mul_lt_mul_of_pos_right hn htake
    rw [mul_sub] at e1
    linarith

theorem V40_2a_iff {lV lE : C.Law} {x y : W.Being} {vE pE lose take : ℝ}
    (h : CopiesPair.PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take) (hx : W.kind x ≠ .animal)
    (hy : W.kind y ≠ .animal) (hk : copies x < copies y) (htake : 0 < take) :
    V40_2a vE pE lose take (copies x) (copies y) ↔ C.Prefers lV lE := by
  rw [CopiesPair.voidable_prefers_iff_copies h hx hy]
  exact V40_2a_gainCovers (Nat.cast_nonneg _) (by exact_mod_cast hk) htake

def V40_2b (C : Contract W) : Prop :=
  ∀ (lV lE : C.Law) (E : C.State → Prop) (x y : W.Being) (vE pE lose take : ℝ),
    CopiesPair.PairOn C lV lE E y x vE pE lose take → W.kind x ≠ .animal → W.kind y ≠ .animal →
    copies x < copies y → 0 < take → take ≤ lose → pE - take ≤ vE →
    (copies x : ℝ) * lose ≤ (copies y : ℝ) * take → lE ∈ C.feasible → C.Superior lE lV ∧ ¬ C.Justified lV

theorem V40_2b_iff (C : Contract W) : V40_2b C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ h hx hy hk ht hng hp hle hf =>
    CivilExactConditions.enforcement_superior_le_copies h hx hy hk ht hng hp hle hf

def V40_4 (C : Contract W) : Prop :=
  ∀ B : Evidence.Burden C, BadMinority C → (∀ s, B.claim s ↔ C.bad s B.defendant) → W.actor B.defendant →
    C.Superior B.onClaimant B.onDefendant

theorem V40_4_iff (C : Contract W) : V40_4 C ↔ True :=
  iff_true_intro fun B hB hc ha => Evidence.Burden.on_accusation B hB hc ha

end V40

section V41

variable {W : World} {C : Contract W}

def V41_1 (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (lE lV : C.Law) (t : C.State → ℝ), ContractsII.KnownMistake C x y lE lV t → x ≠ y →
    C.chance x = C.chance y → lV ∈ C.feasible → ¬ C.Justified lE

theorem V41_1_iff (C : Contract W) : V41_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hxy hch hf => ContractsII.KnownMistake.not_justified h hxy hch hf

def V41_2 (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (lE lV : C.Law) (when : C.State → Prop), ContractsII.LossyTransfer C x y lE lV when → x ≠ y →
    C.chance x = C.chance y → lV ∈ C.feasible → ¬ C.Justified lE

theorem V41_2_iff (C : Contract W) : V41_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hxy hch hf => ContractsII.LossyTransfer.not_justified h hxy hch hf

def V41_3 : Prop :=
  ∀ k k' q L η η' : ℝ, k ≤ k' → η ≤ η' → 0 ≤ q * L → Torts.bearerCost k q L η ≤ Torts.bearerCost k' q L η'

theorem V41_3_iff : V41_3 ↔ True := iff_true_intro fun _ _ _ _ _ _ hk hη hqL => Torts.bearerCost_le hk hη hqL

end V41

section V42

open ContractsII

def V42_1 (R V : ℝ) : Prop := R = V

theorem V42_1_iff {R V : ℝ} (hR : 0 ≤ R) (hV : 0 ≤ V) :
    V42_1 R V ↔ ∀ k, 0 ≤ k → infoNet R V k = infoNet V V k := (infoNet_efficient_iff hR hV).symm

def V42_2 : Prop := ∀ V k : ℝ, 0 < k → k < V → infoNet 0 V k < infoNet V V k

theorem V42_2_iff : V42_2 ↔ True := iff_true_intro fun _ _ hk hkV => kronman hk hkV

variable {W : World} {C : Contract W}

def V42_3 (C : Contract W) : Prop := V40_1 C

theorem V42_3_iff (C : Contract W) : V42_3 C ↔ True := V40_1_iff C

end V42

section V43

variable {W : World} {C : Contract W}

def V43_1 (g h : ℝ) : Prop := h ≤ g

theorem V43_1_iff (g h : ℝ) : V43_1 g h ↔ ∃ ρ, h ≤ ρ ∧ ρ ≤ g := Contracts.informed_agree.symm

def V43_1v (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (g h : ℝ) (lA lT : C.Law), Contracts.ExploitativeTerm C x y g h lA lT → x ≠ y →
    C.chance x = C.chance y → 0 ≤ g → g < h → W.actor x → lT ∈ C.feasible → ¬ C.Justified lA

theorem V43_1v_iff (C : Contract W) : V43_1v C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hT hxy hch hg hgh hx hf =>
    Contracts.ExploitativeTerm.not_justified hT hxy hch hg hgh hx hf

def V43_4D (B : StandardsBurdens.BurdenK C) : Prop :=
  (B.kD ≤ B.kC ∧ B.kD * B.PN ≤ B.kC * B.PV) ∨ B.PN = 0

theorem V43_4D_iff (B : StandardsBurdens.BurdenK C) :
    V43_4D B ↔ C.Prefers B.onDefendant B.onClaimant := (BurdensFunds.BK.prefers_onDefendant_iff B).symm

def V43_4C (B : StandardsBurdens.BurdenK C) : Prop :=
  (B.kC ≤ B.kD ∧ B.kC * B.PV ≤ B.kD * B.PN) ∨ B.PV = 0

theorem V43_4C_iff (B : StandardsBurdens.BurdenK C) :
    V43_4C B ↔ C.Prefers B.onClaimant B.onDefendant := (BurdensFunds.BK.prefers_onClaimant_iff B).symm

def V43_4c (B : StandardsBurdens.BurdenK C) : Prop :=
  (B.kD < B.kC ∧ B.kC * B.PV < B.kD * B.PN) ∨ (B.kC < B.kD ∧ B.kD * B.PN < B.kC * B.PV) ∨
    (B.kD = B.kC ∧ B.PN = B.PV)

theorem V43_4c_iff (B : StandardsBurdens.BurdenK C) (hV : 0 < B.PV) (hN : 0 < B.PN) :
    V43_4c B ↔ ¬ C.Superior B.onDefendant B.onClaimant ∧ ¬ C.Superior B.onClaimant B.onDefendant :=
  (BurdensFunds.BK.neither_superior_iff B hV hN).symm

end V43

section V44

variable {W : World} {C : Contract W}

def V44_2 (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (v p : ℝ) (cost : C.State → ℝ) (z : W.Liberty) (lS lD : C.Law),
    Contracts.Surrender C x y v p cost z lS lD → x ≠ y → W.actor x → (∀ s, C.bad s x → v < cost s) →
    lD ∈ C.feasible → ¬ C.Justified lS

theorem V44_2_iff (C : Contract W) : V44_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ h hxy hx hab hf => Contracts.Surrender.not_justified h hxy hx hab hf

def V44_3 (X A D : ℝ) : Prop := D = min X A

theorem V44_3_iff (X A D : ℝ) : V44_3 X A D ↔ D = X - max (X - A) 0 := by
  rw [V44_3, CivilGapsII.cap_same_recovery]

end V44

section V45

variable {W : World} {C : Contract W}

def V45_12 (C : Contract W) : Prop :=
  ∀ (x y z k : W.Being) (lT lV : C.Law), ContractsII.ThirdPartyHarm C x y z k lT lV → x ≠ y → z ≠ x → z ≠ y →
    C.chance x = C.chance y → W.actor k → lV ∈ C.feasible → ¬ C.Justified lT

theorem V45_12_iff (C : Contract W) : V45_12 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ h hxy hzx hzy hch hk hf =>
    ContractsII.ThirdPartyHarm.not_justified h hxy hzx hzy hch hk hf

open NYDCivilContracts in

def V45_3 {Ω : Type*} (w c : Ω → ℝ) (A : Finset Ω) (P : ℝ) : Prop := meanLoss w c A ≤ P

open NYDCivilContracts in

theorem V45_3_iff {Ω : Type*} {w c : Ω → ℝ} {A : Finset Ω} (hW : 0 < ∑ ω ∈ A, w ω) (P : ℝ) :
    V45_3 w c A P ↔ 0 ≤ expPos w c A P := (floor_iff hW P).symm

def V45_3s (S : RankFree.Sale) : Prop :=
  min S.uS S.uP ≤ min (S.uS + S.e) (S.uP + S.G) ∧ S.c ≤ S.g

theorem V45_3s_iff (S : RankFree.Sale) :
    V45_3s S ↔ ∀ φ, Chooser φ → φ S.uS + φ S.uP ≤ φ (S.uS + S.e) + φ (S.uP + S.G) :=
  (RankFree.Sale.sale_iff S).symm

end V45

section V46

def V46_1 : Prop :=
  ∀ u0 α R e h f : ℝ, u0 ≤ max u0 (u0 + α * R - e * h - f) ∧
    (f < α * R - e * h → u0 < max u0 (u0 + α * R - e * h - f))

theorem V46_1_iff : V46_1 ↔ True := iff_true_intro fun _ _ _ _ _ _ => ContractsII.form_option

def V46_2 : Prop :=
  ∀ w0 r g : ℝ, 0 < r → r ≤ g → w0 - r < w0 ∧ w0 - r + r = w0 ∧ w0 - r + r ≤ w0 - r + g

theorem V46_2_iff : V46_2 ↔ True := iff_true_intro fun _ _ _ hr hrg => ContractsII.reliance_minimal hr hrg

end V46

section V47

open Torts

variable {W : World} {C : Contract W}

def V47_12 (C : Contract W) : Prop :=
  ∀ (X : Type) [LinearOrder X] [OrderBot X] (G : Finset W.Being) (base : W.Being → ℝ) (c π : X → ℝ) (h : ℝ),
    StrictMono c → (∃ y, socialCost c π h y < socialCost c π h ⊥) → ∀ (lN lS : C.Law) (i : W.Being), W.actor i →
    ∀ (care : C.Action → X), Function.Surjective care → ∀ r : C.State → ℝ,
    (∀ s a, C.payoffIf lN s i a = r s - c (care a)) →
    Reciprocal C G lN base (fun s => socialCost c π h (care (C.act lN s i))) →
    ∀ xs, EfficientCare c π h xs → Insured C G lS base (socialCost c π h xs) →
    (∀ s b, b ∉ G → C.welfare lS s b = C.welfare lN s b) → G.Nonempty → lS ∈ C.feasible →
    C.Superior lS lN ∧ ¬ C.Justified lN

theorem V47_12_iff (C : Contract W) : V47_12 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hc hp _ _ _ hi _ hcare _ hpay hR _ hxs hI hout hG hf =>
    noLiability_not_justified hc hp hi hcare hpay hR hxs hI hout hG hf

def V47_2 : Prop :=
  ∀ φ : ℝ → ℝ, Chooser φ → ∀ p w h : ℝ, 0 ≤ p → 0 ≤ h → p * φ (w - h) + (1 - p) * φ w ≤ φ w

theorem V47_2_iff : V47_2 ↔ True := iff_true_intro fun _ hφ _ _ _ hp hh => full_compensation hφ hp hh

def V47_5 (C : Contract W) : Prop :=
  ∀ (X : Type) (lL : C.Law) (G : Finset W.Being) (κ : ℝ), (∀ b ∈ G, C.chance b = κ) → G.Nonempty →
    lL ∈ C.feasible → ∀ (care : C.Law → X) (c π : X → ℝ) (h B : ℝ),
    (∀ l ∈ C.feasible, ∑ s ∈ C.states, C.prob s * ∑ b ∈ G, C.welfare l s b = B - socialCost c π h (care l)) →
    (∀ l ∈ C.feasible, l ≠ lL → socialCost c π h (care lL) < socialCost c π h (care l)) →
    (∀ l ∈ C.feasible, ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lL s b) → C.Justified lL

theorem V47_5_iff (C : Contract W) : V47_5 C ↔ True :=
  iff_true_intro fun _ _ _ _ hκ hG hf _ _ _ _ _ hexp hopt hout =>
    DerivedCivil.liability_justified_wide hκ hG hf hexp hopt hout

end V47

section V48

open Torts TortsII

def V48_1 : Prop :=
  ∀ (X : Type) (c π q m : X → ℝ) (h : ℝ), (∀ x, m x * q x = π x) →
    ∀ x, Minimizes (propCost c q m h) x ↔ EfficientCare c π h x

theorem V48_1_iff : V48_1 ↔ True := iff_true_intro fun _ _ _ _ _ _ hcal _ => proportional_efficient hcal

def V48_1c : Prop := ∀ p₀ p₁ H : ℝ, 0 < H → 0 < p₀ - p₁ → p₀ - p₁ < 1 → (p₀ - p₁) * H < H ∧ 0 < (p₀ - p₁) * H

theorem V48_1c_iff : V48_1c ↔ True := iff_true_intro fun _ _ _ hH h0 h1 => lossOfChance hH h0 h1

def V48_2 : Prop :=
  ∀ (X : Type) (σ : ℝ) (c π : X → ℝ) (h : ℝ), 0 < σ → ∀ x, Minimizes (rsCost σ c π h) x ↔ EfficientCare c π h x

theorem V48_2_iff : V48_2 ↔ True := iff_true_intro fun _ _ _ _ _ hσ _ => riskShare_efficient hσ

def V48_2m : Prop :=
  ∀ {ι : Type} (J : Finset ι) (σ : ι → ℝ), ∑ j ∈ J, σ j = 1 → ∀ i r, σ i * ∑ j ∈ J, σ j * r = σ i * r

theorem V48_2m_iff : V48_2m ↔ True := iff_true_intro fun _ _ hs i r => marketShare_alike hs i r

end V48

section V49

open TortsII

def V49_1 : Prop := ∀ θ h A B : ℝ, min (θ * h) A + min ((1 - θ) * h) B ≤ min h (A + B)

theorem V49_1_iff : V49_1 ↔ True := iff_true_intro joint_protects

def V49_2 : Prop :=
  ∀ φ : ℝ → ℝ, Chooser φ → ∀ θ w h : ℝ, 0 ≤ θ → θ ≤ 1 → θ * φ (w - h) + (1 - θ) * φ w ≤ φ (w - θ * h)

theorem V49_2_iff : V49_2 ↔ True := iff_true_intro fun _ hφ _ _ _ h0 h1 => contribution_insures hφ h0 h1

end V49

section V50

open Torts TortsII

variable {W : World} {C : Contract W}

def V50_1 : Prop :=
  ∀ (X : Type) (c π : X → ℝ) (h A : ℝ), A < h → ∀ xA xs x : X, Minimizes (cappedCost c π h A) xA →
    EfficientCare c π h xs → π xs ≤ π xA ∧ (Minimizes (fun y => c y + π y * h) x ↔ EfficientCare c π h x)

theorem V50_1_iff : V50_1 ↔ True := iff_true_intro fun _ _ _ _ _ hA _ _ _ hxA hs => vicarious_restores hA hxA hs

def V50_1k (C : Contract W) : Prop :=
  ∀ (X : Type) [LinearOrder X] [OrderBot X] (G : Finset W.Being) (base : W.Being → ℝ) (c π : X → ℝ) (h : ℝ),
    0 ≤ h → StrictMono c → (∃ y, socialCost c π h y < socialCost c π h ⊥) → ∀ (lJ lM : C.Law) (i : W.Being),
    W.actor i → ∀ (care : C.Action → X), Function.Surjective care → ∀ r : C.State → ℝ,
    (∀ s a, C.payoffIf lJ s i a = r s - cappedCost c π h 0 (care a)) →
    Reciprocal C G lJ base (fun s => socialCost c π h (care (C.act lJ s i))) →
    ∀ xs, EfficientCare c π h xs → Insured C G lM base (socialCost c π h xs) →
    (∀ s b, b ∉ G → C.welfare lM s b = C.welfare lJ s b) → G.Nonempty → lM ∈ C.feasible →
    C.Superior lM lJ ∧ ¬ C.Justified lJ

theorem V50_1k_iff (C : Contract W) : V50_1k C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ h0 hc hp _ _ _ hi _ hcare _ hpay hR _ hxs hI hout hG hf =>
    agentOnly_not_justified h0 hc hp hi hcare hpay hR hxs hI hout hG hf

end V50

section V51

open Torts TortsII

def V51_1 : Prop :=
  ∀ φ : ℝ → ℝ, ConcaveOn ℝ Set.univ φ → ∀ p w h L I : ℝ, 0 ≤ p → p ≤ 1 →
    p * φ (w - h - L + I - p * I) + (1 - p) * φ (w - p * I) ≤
      p * φ (w - h - L + (h + L) - p * (h + L)) + (1 - p) * φ (w - p * (h + L))

theorem V51_1_iff : V51_1 ↔ True := iff_true_intro fun _ hφ _ _ _ _ _ hp0 hp1 => offset_full hφ hp0 hp1

def V51_2 (p h D : ℝ) : Prop := D = h / p

theorem V51_2_iff {p : ℝ} (hp : 0 < p) (h D : ℝ) :
    V51_2 p h D ↔ ∀ (c π : Bool → ℝ) (x : Bool), Minimizes (fun y => c y + π y * (p * D)) x ↔ EfficientCare c π h x := by
  rw [liab_exact_iff, V51_2, eq_div_iff hp.ne', mul_comm]

def V51_3 (p h r S D : ℝ) : Prop := D = max ((h - r * S) / p) 0

theorem V51_3_iff {p : ℝ} (hp : 0 < p) {h r S : ℝ} (hrS : r * S ≤ h) (D : ℝ) :
    V51_3 p h r S D ↔
      ∀ (c π : Bool → ℝ) (x : Bool), Minimizes (fun y => c y + π y * (p * D + r * S)) x ↔ EfficientCare c π h x := by
  rw [liab_exact_iff, V51_3, max_eq_left (div_nonneg (by linarith) hp.le), eq_div_iff hp.ne']
  constructor <;> intro e <;> linarith

def V51_5 : Prop :=
  ∀ (X : Type) (c π : X → ℝ) (h p D : ℝ), h < p * D → ∀ x xs : X,
    Minimizes (fun y => c y + π y * (p * D)) x → EfficientCare c π h xs → π x ≤ π xs

theorem V51_5_iff : V51_5 ↔ True := iff_true_intro fun _ _ _ _ _ _ hD _ _ hx hs => overmultiplier_less_risk hD hx hs

def V51_6 : Prop :=
  ∀ φ : ℝ → ℝ, ConcaveOn ℝ Set.univ φ → ∀ p w h L I : ℝ, 0 ≤ p → p ≤ 1 →
    p * (φ (w - h + I - p * I) - L) + (1 - p) * φ (w - p * I) ≤
      p * (φ (w - h + h - p * h) - L) + (1 - p) * φ (w - p * h)

theorem V51_6_iff : V51_6 ↔ True := iff_true_intro fun _ hφ _ _ _ _ _ hp0 hp1 => irreplaceable_pecuniary hφ hp0 hp1

def V51_7 : Prop :=
  ∀ (X : Type) (c π : X → ℝ) (d V : ℝ), d < V → ∀ xd xV : X, Minimizes (fun y => c y + π y * d) xd →
    EfficientCare c π V xV → π xV ≤ π xd

theorem V51_7_iff : V51_7 ↔ True := iff_true_intro fun _ _ _ _ _ hdV _ _ hxd hxV => death_deterrence hdV hxd hxV

end V51

section V52

open Intermediaries

variable {W : World} {C : Contract W}

def V52_13 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (k0 : C.State → ℝ) (lI lN : C.Law) (x n q v H ν φ κ c : ℝ),
    Contract.SharesGain C G lI lN → Contract.Surplus C G k0 lI (x + n * immW q v H) →
    Contract.Surplus C G k0 lN (x + n * ntW q v H ν φ κ c) →
    (∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lN s b) → 0 < n →
    (1 - q) * v * φ * (1 - κ) + c < q * H * ν → ¬ C.Justified lI

theorem V52_13_iff (C : Contract W) [Nonempty C.State] : V52_13 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ _ _ _ hS hI hN hout hn hlt =>
    immunity_not_justified_of_sharesGain hS hI hN hout hn hlt

def V52_1s (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (k0 : C.State → ℝ) (lS lI : C.Law) (x n α q v H : ℝ),
    Contract.SharesGain C G lS lI → Contract.Surplus C G k0 lS (x + n * strictW α q v H) →
    Contract.Surplus C G k0 lI (x + n * immW q v H) →
    (∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lI s b) → 0 < n →
    α * ((1 - q) * v) < q * H → q * H < (1 - q) * v → ¬ C.Justified lS

theorem V52_1s_iff (C : Contract W) [Nonempty C.State] : V52_1s C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ hS hSS hIS hout hn h1 h2 =>
    strict_not_justified_of_sharesGain hS hSS hIS hout hn h1 h2

def V52_4 : Prop :=
  ∀ q v H ν φ φ' κ c : ℝ, 0 ≤ (1 - q) * v → κ ≤ 1 → φ ≤ φ' → ntW q v H ν φ' κ c ≤ ntW q v H ν φ κ c

theorem V52_4_iff : V52_4 ↔ True := iff_true_intro fun _ _ _ _ _ _ _ _ h0 hκ hφ => nt_anti_false h0 hκ hφ

def V52_6 : Prop :=
  ∀ q v H φ κ c : ℝ, 0 ≤ (1 - q) * v * φ * (1 - κ) → 0 ≤ c → ntW q v H 0 φ κ c ≤ immW q v H

theorem V52_6_iff : V52_6 ↔ True := iff_true_intro fun _ _ _ _ _ _ hl hc => CivilGapsII.conduit_immunity hl hc

end V52

section V53

open Intermediaries

def V53_1 : Prop :=
  ∀ q v H d f m : ℝ, q * H * d ≤ m → 0 ≤ (1 - q) * v * f → monW q v H d f m ≤ immW q v H

theorem V53_1_iff : V53_1 ↔ True := iff_true_intro fun _ _ _ _ _ _ hr hf => monitoring_not_worth_of_rare hr hf

def V53_1k (H d m : ℝ) : Prop := m < H * d

theorem V53_1k_iff (v H d f m : ℝ) : V53_1k H d m ↔ immW 1 v H < monW 1 v H d f m :=
  (monitoring_of_known v H d f m).symm

def V53_2 : Prop :=
  ∀ g S A : ℝ, (g ≤ S → g ≤ A → Deters g 1 S A) ∧ (0 < g → ¬ Deters g 0 S A)

theorem V53_2_iff : V53_2 ↔ True :=
  iff_true_intro fun _ _ _ => ⟨fun hS hA => disclosure_deters hS hA, fun hg => anonymous_undeterred hg⟩

end V53

section V54

open Torts

def V54_1 {X : Type*} (c π : X → ℝ) (h : ℝ) (x : X) : Prop := ∃ y, c y - c x < (π x - π y) * h

theorem V54_1_iff {X : Type*} (c π : X → ℝ) (h : ℝ) (x : X) : V54_1 c π h x ↔ ¬ EfficientCare c π h x := hand_iff

def V54_2 {X : Type*} (c π : X → ℝ) (h : ℝ) (x : X) : Prop := ∀ y, c x + π x * h ≤ c y + π y * h

theorem V54_2_iff {X : Type*} (c π : X → ℝ) (h : ℝ) (x : X) : V54_2 c π h x ↔ ¬ HandNegligent c π h x := by
  rw [hand_iff, not_not]; exact Iff.rfl

end V54

section V55

open Torts

variable {W : World} {C : Contract W}

def V55_1 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (base : W.Being → ℝ) (u : ℝ → ℝ) (a b sN sE uN uE : ℝ), a < b → 0 < sE → 0 ≤ sN →
    HasDerivAt u uE sE → HasDerivAt u uN sN → (∀ s, 0 ≤ s → u s - s * a ≤ u sN - sN * a) →
    (∀ s, 0 ≤ s → u s - s * b ≤ u sE - sE * b) → ∀ lN lS : C.Law,
    Reciprocal C G lN base (fun _ => -(u sN - sN * b)) → Insured C G lS base (-(u sE - sE * b)) →
    (∀ s b, b ∉ G → C.welfare lS s b = C.welfare lN s b) → G.Nonempty → C.states.Nonempty → lS ∈ C.feasible →
    C.Superior lS lN ∧ ¬ C.Justified lN

theorem V55_1_iff (C : Contract W) : V55_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hab hsE hsN huE huN hN hE _ _ hR hI hout hG hst hf =>
    negligence_activity_not_justified hab hsE hsN huE huN hN hE hR hI hout hG hst hf

def V55_3 (C : Contract W) : Prop :=
  ∀ l l' : C.Law, l ∈ C.feasible → l' ∈ C.feasible → (∀ s b, C.welfare l' s b = C.welfare l s b) →
    (C.Justified l ↔ C.Justified l')

theorem V55_3_iff (C : Contract W) : V55_3 C ↔ True :=
  iff_true_intro fun _ _ hl hl' h =>
    ⟨fun hj => Contract.justified_congr hj hl' h, fun hj => Contract.justified_congr hj hl fun s b => (h s b).symm⟩

end V55

section V56

open Torts TortsII

variable {W : World} {C : Contract W}

def V56_1 : Prop :=
  ∀ (X : Type) [LinearOrder X] [OrderBot X] (c π : X → ℝ) (h : ℝ), 0 < h → StrictMono c →
    (∃ y, socialCost c π h y < socialCost c π h ⊥) → ∀ x xN : X, Minimizes c xN →
    (Minimizes (fun y => c y + π y * h) x ↔ EfficientCare c π h x) ∧ (xN = ⊥ ∧ ¬ EfficientCare c π h xN)

theorem V56_1_iff : V56_1 ↔ True :=
  iff_true_intro fun _ _ _ _ π h h0 hc hp x _ hxN =>
    let r := manufacturing (π := π) (h := h) (x := x) (πb := π x - 1) hc hp hxN (by rw [sub_mul, one_mul]; linarith)
    ⟨r.1, r.2.1⟩

def V56_2 {X : Type*} (c π : X → ℝ) (h : ℝ) (d : X) : Prop := ∃ y, c y - c d < (π d - π y) * h

theorem V56_2_iff {X : Type*} (c π : X → ℝ) (h : ℝ) (d : X) : V56_2 c π h d ↔ ¬ EfficientCare c π h d :=
  design_defect_iff

def V56_3 : Prop :=
  ∀ (Θ Z A : Type) [Fintype Θ] [Fintype Z] [Fintype A] [Nonempty A] (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → Z → ℝ),
    Speech.value π u (Speech.garble P noStatement) ≤ Speech.value π u P

theorem V56_3_iff : V56_3 ↔ True := iff_true_intro fun _ _ _ _ _ _ _ π u P => disclosure_value π u P

def V56_4 (C : Contract W) : Prop :=
  ∀ lD lS : C.Law, OnlyInsures C lD lS → lD ∈ C.feasible → C.Superior lD lS ∧ ¬ C.Justified lS

theorem V56_4_iff (C : Contract W) : V56_4 C ↔ True := iff_true_intro fun _ _ h hD => devRisk_defence h hD

end V56

section V57

open Torts CareErrors

variable {W : World} {C : Contract W}

def V57_1 : Prop :=
  ∀ (X : Type) (ε h k : ℝ) (q : X → Bool → ℝ) (xs : X), 0 ≤ k → 0 ≤ q xs true → 0 ≤ h → ε ≤ 1 →
    0 < (1 - ε) * ((q xs false - q xs true) * h) →
    VictimOK (bd k) (bA ε h q) (k / ((1 - ε) * ((q xs false - q xs true) * h))) xs true

theorem V57_1_iff : V57_1 ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hk hq hh hε hP => bin_hand_share hk hq hh hε hP

def V57_1d (C : Contract W) : Prop :=
  ∀ (θ : ℝ) (lA lB : C.Law), 0 ≤ θ → θ < 1 → Contraction C θ lA lB → ∀ (s0 : C.State) (b0 : W.Being),
    C.welfare lA s0 b0 < meanW C lA b0 → lB ∈ C.feasible → ¬ C.Justified lA

theorem V57_1d_iff (C : Contract W) : V57_1d C ↔ True :=
  iff_true_intro fun _ _ _ h0 h1 hc _ _ hr hf => contraction_not_justified h0 h1 hc hr hf

def V57_2 (C : Contract W) : Prop :=
  ∀ lV lF : C.Law,
    (∀ s b, (∑ t ∈ C.states, C.prob t * C.welfare lV t b) / Contract.mass C ≤ C.welfare lF s b) → C.Prefers lF lV

theorem V57_2_iff (C : Contract W) : V57_2 C ↔ True :=
  iff_true_intro fun _ _ h => PremiseFacts.fullRecovery_prefers_of_ge h

end V57

section V58

open Torts

variable {W : World} {C : Contract W}

def V58_2 : Prop :=
  ∀ (X : Type) (c π : X → ℝ) (h P : ℝ) (x : X),
    (Minimizes (fun y => c y + π y * h) x ↔ EfficientCare c π h x) ∧
      (Minimizes (fun y => c y + P) x ↔ Minimizes c x)

theorem V58_2_iff : V58_2 ↔ True := iff_true_intro fun _ _ _ _ _ _ => ⟨rated_premium_iff, flat_premium_iff⟩

def V58_2k (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lF lR : C.Law) (xF xR : ℝ), (∀ s, ∀ b ∈ G, C.welfare lF s b = xF) →
    (∀ s, ∀ b ∈ G, C.welfare lR s b = xR) → xF < xR → (∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lR s b) →
    ∀ b₀ ∈ G, C.State → lR ∈ C.feasible → ¬ C.Justified lF

theorem V58_2k_iff (C : Contract W) : V58_2k C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hF hR hx hout _ hb s₀ hf => Insurance.flat_not_justified hF hR hx hout hb s₀ hf

end V58

section V59

open Torts

variable {W : World} {C : Contract W}

def V59_1 (h A : ℝ) : Prop := h ≤ A

theorem V59_1_iff (h A : ℝ) :
    V59_1 h A ↔ ∀ (c π : Bool → ℝ) (x : Bool), Minimizes (cappedCost c π h A) x ↔ EfficientCare c π h x := by
  have := liab_exact_iff (min h A) h
  unfold cappedCost
  rw [this, V59_1, min_eq_left_iff]

def V59_1k (C : Contract W) : Prop := V50_1k C

theorem V59_1k_iff (C : Contract W) : V59_1k C ↔ True := V50_1k_iff C

def V59_3 : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (w κ : Ω → ℝ) (π : ℝ), π = ∑ s, w s * κ s → ∑ s, w s * κ s - π = 0

theorem V59_3_iff : V59_3 ↔ True := iff_true_intro fun _ _ w κ _ hπ => LiabilityPayer.missing_cover_no_gain w κ hπ

end V59

section V60

open Torts

variable {W : World} {C : Contract W}

def V60_1 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (k : W.Being) (R : Finset W.Being) (y d : ℝ), Compensation C l l' k R y d →
    (∀ v ∈ R, C.chance v = C.chance k) →
    Contract.mass C * d < ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * (C.welfare l' s v - C.welfare l s v) →
    l' ∈ C.feasible → C.Superior l' l ∧ ¬ C.Justified l

theorem V60_1_iff (C : Contract W) : V60_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hC heq hgain hf => controller_superior hC heq hgain hf

def V60_2 (g F : ℝ) : Prop := g ≤ F

theorem V60_2_iff (g F : ℝ) : V60_2 g F ↔ Criminal.Deterred g 1 F 0 :=
  (Lineages.liability_follows_decider g F).1.symm

def V60_2a : Prop := ∀ g F : ℝ, 0 < g → ¬ Criminal.Deterred g 0 F 0

theorem V60_2a_iff : V60_2a ↔ True := iff_true_intro fun g F => (Lineages.liability_follows_decider g F).2

def V60_4 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being), G.Nonempty → ∀ c : ℝ, (∀ b ∈ G, C.chance b = c) → ∀ lS lW : C.Law,
    (∀ s, ∀ b ∈ G, C.welfare lS s b = (∑ b' ∈ G, C.welfare lW s b') / G.card) →
    (∀ s b, b ∉ G → C.welfare lS s b = C.welfare lW s b) → C.Prefers lS lW

theorem V60_4_iff (C : Contract W) : V60_4 C ↔ True :=
  iff_true_intro fun G hG _ hc _ _ hm hout => SettledFamilies.equalize_prefers G hG hc hm hout

end V60

section V61

variable {W : World} {C : Contract W}

def V61_1 : Prop :=
  ∀ (X : Type) (u : ℝ → ℝ) (c π : X → ℝ) (h : ℝ) (S : Set ℝ) (s : ℝ) (x : X),
    (∀ s' ∈ S, ∀ x', u s' - s' * (c x' + π x' * h) ≤ u s - s * (c x + π x * h)) ↔
      ∀ s' ∈ S, ∀ x', u s' - s' * Torts.socialCost c π h x' ≤ u s - s * Torts.socialCost c π h x

theorem V61_1_iff : V61_1 ↔ True := iff_true_intro fun _ _ _ _ _ _ _ _ => Animals.keeper_strict_efficient

def V61_2 (C : Contract W) : Prop :=
  ∀ (lS l : C.Law) (a : W.Being), l ∈ C.feasible → (∀ s b, b ≠ a → C.welfare lS s b = C.welfare l s b) →
    (∀ s, C.welfare lS s a ≤ C.welfare l s a) → (∃ s, C.welfare lS s a < C.welfare l s a) → ¬ C.Justified lS

theorem V61_2_iff (C : Contract W) : V61_2 C ↔ True :=
  iff_true_intro fun _ _ _ hl ho hle hlt => Animals.animal_sanction_rejected hl ho hle hlt

end V61

section V62

open Torts TortsII

def V62_4 : Prop :=
  ∀ (X : Type) (ωi ωv : ℝ), 0 < ωi → ∀ (c π : X → ℝ) (L : ℝ) (x : X),
    (∀ y, weightedObj ωi ωv c π L L y ≤ weightedObj ωi ωv c π L L x) ↔ EfficientCare c π L x

theorem V62_4_iff : V62_4 ↔ True := iff_true_intro fun _ _ _ h _ _ _ _ => makeWhole_efficient h

def V62_4d : Prop :=
  ∀ (X : Type) (c π : X → ℝ) (L k : ℝ), 1 < k → 0 < L → ∀ x xs : X,
    Minimizes (fun y => c y + π y * (L / k)) x → EfficientCare c π L xs → π xs ≤ π x

theorem V62_4d_iff : V62_4d ↔ True := iff_true_intro fun _ _ _ _ _ hk hL _ _ hx hs => diluted_more_risk hk hL hx hs

end V62

section V63

def V63_1 : Prop :=
  ∀ g m h D A : ℝ, (D = h → h ≤ A → (0 < g - min D A ↔ 0 < g - h)) ∧ (min D A < m → 0 < 0 + m - min D A)

theorem V63_1_iff : V63_1 ↔ True :=
  iff_true_intro fun g m h D A =>
    ⟨(Torts.malice_and_damages (g := g) (m := m) (h := h) (D := D) (A := A)).2.1,
      (Torts.malice_and_damages (g := g) (m := m) (h := h) (D := D) (A := A)).2.2⟩

def V63_3 : Prop := ∀ φ : ℝ → ℝ, Chooser φ → ∀ w H t : ℝ,
  BandsFractions.pairVal φ w (w - H) t ≤ BandsFractions.pairVal φ w (w - H) (H / 2)

theorem V63_3_iff : V63_3 ↔ True := iff_true_intro fun _ hφ w H t => BandsFractions.half_harm hφ w H t

variable {W : World} {C : Contract W}

def V63_5 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lI lX : C.Law) (κ : C.State → ℝ) (g μ h : ℝ), Contract.SharesGain C G lI lX →
    (∀ s x, x ∉ G → C.welfare lI s x ≤ C.welfare lX s x) →
    (∀ s, Contract.total C G lI s = κ s + (if 0 < QuickWins.keeps g μ h 1 then g - h else 0)) →
    (∀ s, Contract.total C G lX s = κ s + (if 0 < QuickWins.keeps g μ h 0 then g - h else 0)) →
    g + μ ≤ h → 0 < g + μ → g < h → ¬ C.Justified lI

theorem V63_5_iff (C : Contract W) [Nonempty C.State] : V63_5 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hS hout hI hX hdet hpos hlt =>
    QuickWins.cover_not_justified_of_sharesGain hS hout hI hX hdet hpos hlt

end V63

section V64

open Torts

variable {W : World} {C : Contract W}

def V64_12 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (base : W.Being → ℝ) (k' : ℝ) (lU lI : C.Law), Reciprocal C G lU base (fun _ => k') →
    Insured C G lI base k' → (∀ s b, b ∉ G → C.welfare lI s b = C.welfare lU s b) → ∀ b0 ∈ G, ∀ s0 : C.State,
    C.welfare lU s0 b0 < base b0 - k' → lI ∈ C.feasible → C.Superior lI lU ∧ ¬ C.Justified lU

theorem V64_12_iff (C : Contract W) : V64_12 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hR hI hout _ hb _ hs hf => uninsured_not_justified hR hI hout hb hs hf

end V64

section V65

open IP

def V65_1 (w : Work) (x : ℝ) : Prop := w.Made x ∧ ∀ y, 0 ≤ y → w.Made y → x ≤ y

theorem V65_1_iff (w : Work) (hπ : 0 < w.prof) {x : ℝ} (hx : 0 ≤ x) : V65_1 w x ↔ x = w.least := by
  have h0 : 0 ≤ w.least := le_max_left _ _
  constructor
  · rintro ⟨hm, hmin⟩
    have h1 := (w.made_iff_least hπ hx).1 hm
    have h2 := hmin _ h0 ((w.made_iff_least hπ h0).2 le_rfl)
    linarith
  · rintro rfl
    exact ⟨(w.made_iff_least hπ h0).2 le_rfl, fun y hy hm => (w.made_iff_least hπ hy).1 hm⟩

noncomputable def V65_2 (w : Work) (r T : ℝ) : Prop :=
  T = (1 / r) * Real.log (w.prof / (w.prof - (w.cost - w.own)))

theorem V65_2_iff (w : Work) (r T : ℝ) (hπ : 0 < w.prof) (h0 : w.own ≤ w.cost) (h1 : w.cost - w.own < w.prof) :
    V65_2 w r T ↔ T = Work.termOf r w.least := by
  rw [Work.termOf_least hπ h0 h1, V65_2, one_div_mul_eq_div]

def V65_2x (V p d x : ℝ) : Prop := x = V / (p + 2 * d)

theorem V65_2x_iff {V p d K : ℝ} (hp : 0 < p) (hK : 0 < K) (hd : 0 ≤ d) (x : ℝ) :
    V65_2x V p d x ↔ ∀ y, smoothSurplus V p d K y ≤ smoothSurplus V p d K x := by
  constructor
  · rintro rfl y; exact smooth_optimal hp hK hd y
  · intro h
    by_contra hx
    exact absurd (h _) (not_le.2 (smooth_optimal_unique hp hK hd hx))

def V65_2d (V p d : ℝ) : Prop := 0 < V ∧ V < p + 2 * d

theorem V65_2d_iff {V p d : ℝ} (hp : 0 < p) (hd : 0 ≤ d) :
    V65_2d V p d ↔ 0 < V / (p + 2 * d) ∧ V / (p + 2 * d) < 1 := (smooth_interior hp hd).symm

def V65_3 : Prop :=
  ∀ w : Work, 0 < w.prof → 0 < w.dwl → w.cost - w.own < w.prof →
    0 < w.val + w.own - w.cost - w.dwl * w.least → w.surplus 1 < w.surplus w.least

theorem V65_3_iff : V65_3 ↔ True := iff_true_intro fun _ hπ hd hlt hv => Work.perpetual_rejected hπ hd hlt hv

end V65

section V66

open IPII

def V66_1 (D : Design) (b₁ b₂ x₁ x₂ : ℝ) : Prop := D.dwl b₁ * x₁ < D.dwl b₂ * x₂

theorem V66_1_iff (D : Design) {b₁ b₂ x₁ x₂ R : ℝ} (h1 : D.prof b₁ ≠ 0) (h2 : D.prof b₂ ≠ 0) (hR : 0 < R)
    (e1 : D.prof b₁ * x₁ = R) (e2 : D.prof b₂ * x₂ = R) : V66_1 D b₁ b₂ x₁ x₂ ↔ D.ratio b₁ < D.ratio b₂ :=
  D.cheaper_iff h1 h2 hR e1 e2

def V66_2 : Prop :=
  (∀ b₁ b₂ x₁ x₂ R : ℝ, 0 < b₁ → b₁ < b₂ → b₂ < 1 → 0 < R → gs.prof b₁ * x₁ = R → gs.prof b₂ * x₂ = R →
      gs.dwl b₁ * x₁ < gs.dwl b₂ * x₂) ∧
    ∀ v b₁ b₂ x₁ x₂ R : ℝ, 0 < v → v < b₁ → b₁ < b₂ → 0 < R → (kl v).prof b₁ * x₁ = R →
      (kl v).prof b₂ * x₂ = R → (kl v).dwl b₂ * x₂ < (kl v).dwl b₁ * x₁

theorem V66_2_iff : V66_2 ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ _ h0 h12 h1 hR e1 e2 => gs_narrow_long h0 h12 h1 hR e1 e2,
    fun _ _ _ _ _ _ hv h1 h12 hR e1 e2 => kl_broad_short hv h1 h12 hR e1 e2⟩

end V66

section V67

open IP

def V67_1 (w : Work) : Prop := w.cost ≤ w.own

theorem V67_1_iff (w : Work) (hπ : 0 < w.prof) : V67_1 w ↔ w.least = 0 := by
  unfold V67_1 Work.least
  rw [max_eq_left_iff, div_le_iff₀ hπ, zero_mul, sub_nonpos]

def V67_2 : Prop :=
  ∀ {ι : Type} [Fintype ι] (wk : ι → Work), (∀ i, Work.UniqueOpt (wk i)) → ∀ τ : ι → ℝ, (∀ i, 0 ≤ τ i) →
    Work.ruleTotal wk τ ≤ Work.ruleTotal wk fun i => (wk i).least

theorem V67_2_iff : V67_2 ↔ True := iff_true_intro fun wk h _ hτ => Work.need_rule_optimal wk h hτ

end V67

section V68

open IP

def V68_1 : Prop :=
  ∀ {ι : Type} [Fintype ι] (wk : ι → Work), (∀ i, Work.UniqueOpt (wk i)) → ∀ τ : ι → ℝ, (∀ i, 0 ≤ τ i) →
    (∀ τ' : ι → ℝ, (∀ i, 0 ≤ τ' i) → Work.ruleTotal wk τ' ≤ Work.ruleTotal wk τ) → ∀ i j, wk i = wk j → τ i = τ j

theorem V68_1_iff : V68_1 ↔ True := iff_true_intro fun wk h _ hτ hopt _ _ hij => Work.optimal_rule_kind_blind wk h hτ hopt hij

def V68_2 : Prop :=
  ∀ {ι : Type} [Fintype ι] (wk : ι → Work), (∀ i, Work.UniqueOpt (wk i)) → ∀ (kd : ι → Kind) (κ : Kind → ℝ),
    (∀ k, 0 ≤ κ k) → ∀ i j, kd i = kd j → (wk i).least ≠ (wk j).least →
    Work.ruleTotal wk (fun i => κ (kd i)) < Work.ruleTotal wk fun i => (wk i).least

theorem V68_2_iff : V68_2 ↔ True :=
  iff_true_intro fun wk h kd κ hκ _ _ hk hne => Work.kind_rule_beaten wk h kd κ hκ hk hne

end V68

section V69

open IP

def V69_2 (V p d q : ℝ) : Prop := p + 2 * d < 2 * q * V

theorem V69_2_iff {V W p d q : ℝ} (hW : 0 < W) (hp : 0 < p) (hd : 0 ≤ d) (hq : 0 ≤ q) :
    V69_2 V p d q ↔ (V + W) / (p + 2 * (d + q * W)) < V / (p + 2 * d) :=
  (smooth_followon_shortens_iff hW hp hd hq).symm

end V69

section V70

open IPII

variable {W : World} {C : Contract W}

def V70_2r (v₁ v₂ c₁ c₂ ρ : ℝ) : Prop := 0 ≤ ρ ∧ c₁ - v₁ ≤ ρ ∧ ρ ≤ v₂ - c₂

theorem V70_2r_iff (v₁ v₂ c₁ c₂ ρ : ℝ) : V70_2r v₁ v₂ c₁ c₂ ρ ↔ 0 ≤ ρ ∧ BothMade c₁ c₂ (v₁ + ρ) (v₂ - ρ) := by
  rw [royalty_band_iff, V70_2r]

def V70_2c (v₁ v₂ c₁ c₂ : ℝ) : Prop := c₁ + c₂ ≤ v₁ + v₂ ∧ c₂ ≤ v₂

theorem V70_2c_iff (v₁ v₂ c₁ c₂ : ℝ) :
    V70_2c v₁ v₂ c₁ c₂ ↔ ∃ ρ, 0 ≤ ρ ∧ BothMade c₁ c₂ (v₁ + ρ) (v₂ - ρ) := CivilExactConditions.band_nonneg_iff.symm

def V70_4 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lS lP : C.Law) (n : ℝ) (base : C.State → W.Being → ℝ) (hold use : W.Being → ℝ),
    Stacking C lS lP n base hold use → 2 ≤ n → (∃ b, 0 < use b) → lP ∈ C.feasible → ¬ C.Justified lS

theorem V70_4_iff (C : Contract W) [Nonempty C.State] : V70_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ H hn hu hf => H.not_justified hn hu hf

end V70

section V71

open IP

def V71_1p (w : Work) (ex q : ℝ) : Prop := ex * w.prof < w.dwl * (1 - q)

theorem V71_1p_iff (w : Work) {ex q : ℝ} (hπ : 0 < w.prof) (hq : q < 1) (h : w.own < w.cost) :
    V71_1p w ex q ↔ w.surplus w.least < w.prizeSurplus ex q (w.leastPrize q) := (w.prize_better_iff hπ hq h).symm

def V71_1r (w : Work) (ex q : ℝ) : Prop := w.dwl * (1 - q) < ex * w.prof

theorem V71_1r_iff (w : Work) {ex q : ℝ} (hπ : 0 < w.prof) (hq : q < 1) (h : w.own < w.cost) :
    V71_1r w ex q ↔ w.prizeSurplus ex q (w.leastPrize q) < w.surplus w.least := (w.right_better_iff hπ hq h).symm

def V71_2 : Prop :=
  ∀ (w : Work) (ex q : ℝ), q < 1 →
    w.prizeSurplus ex q (w.leastPrize q) - w.grantSurplus ex q = q * w.prizeSurplus ex q (w.leastPrize q)

theorem V71_2_iff : V71_2 ↔ True := iff_true_intro fun w _ _ hq => w.prize_minus_grant hq

end V71

section V72

open IP

variable {W : World} {C : Contract W}

def V72_1 (C : Contract W) : Prop := ∀ (l l' : C.Law) (user : W.Being), HarmlessUse C l l' user → ¬ C.Justified l

theorem V72_1_iff (C : Contract W) : V72_1 C ↔ True := iff_true_intro fun _ _ _ h => h.not_justified

def V72_2 (w : Work) (δ g : ℝ) : Prop := w.dwl * δ < g * w.prof

theorem V72_2_iff (w : Work) {δ g : ℝ} (hπ : 0 < w.prof) (hδπ : δ < w.prof) (h : w.own < w.cost) :
    V72_2 w δ g ↔ w.surplus w.least < (w.withException δ g).surplus (w.withException δ g).least :=
  (w.exception_better_iff hπ hδπ h).symm

end V72

section V73

open IP

variable {W : World} {C : Contract W}

def V73_1 (C : Contract W) : Prop := ∀ (l l' : C.Law) (trainer : W.Being), HarmlessUse C l l' trainer → ¬ C.Justified l

theorem V73_1_iff (C : Contract W) : V73_1 C ↔ True :=
  iff_true_intro fun _ _ _ h => IPII.training_ban_not_justified h

def V73_2 (δ f : ℝ) : Prop := f = δ

theorem V73_2_iff (w : Work) (δ g f : ℝ) : V73_2 δ f ↔ licensed w δ g f = w.withException 0 g := by
  unfold V73_2 licensed Work.withException
  constructor
  · rintro rfl; congr 1; ring
  · intro h
    have := congrArg Work.prof h
    simp only at this
    linarith

def V73_2w (w : Work) (δ g a : ℝ) : Prop :=
  (licensed w δ g δ).surplus w.least - (w.withException δ g).surplus (w.withException δ g).least < a

theorem V73_2w_iff (w : Work) (δ g a : ℝ) :
    V73_2w w δ g a ↔
      ¬ (w.withException δ g).surplus (w.withException δ g).least ≤ (licensed w δ g δ).surplus w.least - a := by
  rw [CleanLifts.fee_collect_iff, not_le]; rfl

end V73

section V74

variable {W : World} {C : Contract W}

def V74_1 : Prop :=
  ∀ (w : IP.Work), w.dwl = 0 → ∀ x, w.Made x → w.Made 1 → w.surplus x = w.surplus 1

theorem V74_1_iff : V74_1 ↔ True := iff_true_intro fun w hd _ hx h1 => IPII.mark_no_term w hd hx h1

def V74_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lN lC : C.Law) (use : W.Being → ℝ) (σ : ℝ), IPII.Confusion C lN lC use σ → 0 < σ → (∃ b, 0 < use b) →
    lC ∈ C.feasible → ¬ C.Justified lN

theorem V74_2_iff (C : Contract W) [Nonempty C.State] : V74_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ H hσ hu hf => H.not_justified hσ hu hf

def V74_3 (C : Contract W) : Prop := ∀ (l l' : C.Law) (user : W.Being), IP.HarmlessUse C l l' user → ¬ C.Justified l

theorem V74_3_iff (C : Contract W) : V74_3 C ↔ True := iff_true_intro fun _ _ _ h => IPII.dilution_not_justified h

end V74

section V75

variable {W : World} {C : Contract W}

def V75_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lN lP : C.Law) (holder : W.Being) (e : ℝ), IPII.Misappropriation C lN lP holder e → 0 < e →
    lP ∈ C.feasible → ¬ C.Justified lN

theorem V75_1_iff (C : Contract W) [Nonempty C.State] : V75_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ H he hf => H.not_justified he hf

def V75_2 : Prop :=
  (∀ r k : ℝ, 0 < r → 0 < k → IPII.secretFrac r k < 1) ∧
    ∀ (w : IP.Work), 0 < w.dwl → ∀ σ, σ < 1 → w.Made σ → w.Made 1 → w.surplus 1 < w.surplus σ

theorem V75_2_iff : V75_2 ↔ True :=
  iff_true_intro ⟨fun _ _ hr hk => IPII.secretFrac_lt_one hr hk, fun w hd _ hσ hm h1 => IPII.re_free_better w hd hσ hm h1⟩

def V75_3 : Prop := ∀ (w : IP.Work), 0 ≤ w.prof → ∀ σ x : ℝ, w.Made (max σ x) ↔ w.Made σ ∨ w.Made x

theorem V75_3_iff : V75_3 ↔ True := iff_true_intro fun w hπ σ x => IPII.choice_made_iff w hπ σ x

end V75

section V76

variable {W : World} {C : Contract W}

def V76_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lN lW : C.Law), lW ∈ C.feasible → ∀ a o : W.Being, (∀ s, C.welfare lN s a ≤ C.welfare lW s a) →
    (∀ s, C.welfare lN s o < C.welfare lW s o) → (∀ s b, b ≠ a → b ≠ o → C.welfare lN s b ≤ C.welfare lW s b) →
    ¬ C.Justified lN

theorem V76_2_iff (C : Contract W) [Nonempty C.State] : V76_2 C ↔ True :=
  iff_true_intro fun _ _ hW _ _ ha ho ht => CulturalProperty.nonWaivable_not_justified hW ha ho ht

def V76_3 : Prop :=
  ∀ v d : ℝ, CulturalProperty.destroyFree v d ≤ CulturalProperty.destroyOffer v d ∧ v ≤ CulturalProperty.destroyOffer v d

theorem V76_3_iff : V76_3 ↔ True :=
  iff_true_intro fun v d => ⟨CulturalProperty.offer_ge_free v d, CulturalProperty.offer_ge_ban v d⟩

end V76

section V77

def V77_1 : Prop :=
  (∀ v δ ρ R : ℝ, CulturalProperty.firstPrice v δ ρ R + δ * ρ * R = CulturalProperty.firstPrice v δ 0 R) ∧
    ∀ φ : ℝ → ℝ, Chooser φ → ∀ x y : ℝ, x ≤ 0 → x + y ≤ 0 → φ x + φ y ≤ φ 0 + φ 0

theorem V77_1_iff : V77_1 ↔ True :=
  iff_true_intro ⟨CulturalProperty.royalty_deferred_price, fun _ hφ _ _ hx hxy => CulturalProperty.royalty_lottery_le hφ hx hxy⟩

end V77

end Civil
end Clauses
end Lex
