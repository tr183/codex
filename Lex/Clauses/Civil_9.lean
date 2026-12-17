import Lex.FVKappa
import Lex.LiabilityPayer
import Lex.CivilGapsII
import Lex.Health
import Lex.CostBenefit
import Lex.CareInsured
import Lex.Step1Goods
import Lex.Step1DefaultsA
import Lex.DerivedCivil
import Lex.IP
import Lex.IPII
import Lex.CleanLifts
import Lex.CivilExactConditions
import Lex.Torts
import Lex.TortsII
import Lex.Intermediaries
import Lex.EqualRights

open Finset Set

namespace Lex
namespace Clauses
namespace Civil

section V51

variable {W : World} {C : Contract W}

def V51_1m (κbar sbar m w A : ℝ) : Prop := m * FVKappa.mult κbar sbar + w ≤ A

theorem V51_1m_iff {ι : Type*} (S : Finset ι) (κ sh : ι → ℝ) {κbar sbar m w A : ℝ} (hm : 0 ≤ m)
    (hκ : ∀ i ∈ S, 1 ≤ κ i ∧ κ i ≤ κbar) (hs : ∀ i ∈ S, 0 ≤ sh i ∧ sh i ≤ sbar) {j : ι} (hj : j ∈ S)
    (hκj : κ j = κbar) (hsj : sh j = sbar) :
    V51_1m κbar sbar m w A ↔ ∀ i ∈ S, m * FVKappa.mult (κ i) (sh i) + w ≤ A := by
  unfold V51_1m
  constructor
  · intro h i hi
    have := FVKappa.class_multiple_enough S κ sh hm hκ hs i hi
    linarith
  · intro h
    have := FVKappa.class_multiple_exact S κ sh (m := m) (A := A - w) hj hκj hsj
      (fun i hi => by have := h i hi; linarith)
    linarith

def V51_4 (C : Contract W) : Prop :=
  ∀ (K : Fund C) (l l' : C.Law) (v : W.Being),
    (∀ s b, b ≠ v → K.base l s b = K.base l' s b) → (∀ s b, b ≠ v → K.payout l s b = K.payout l' s b) →
    (∀ s b, K.levy l s b = K.levy l' s b) → (∀ s, C.welfare l s v = C.welfare l' s v) →
    ∀ s b, C.welfare l s b = C.welfare l' s b

theorem V51_4_iff (C : Contract W) : V51_4 C ↔ True :=
  iff_true_intro fun K _ _ _ hb hp hl hv => K.welfare_eq_of_split hb hp hl hv

end V51

section V52

open Intermediaries

def V52_2 (q v H ν φ κ c : ℝ) : Prop := (1 - q) * v * φ * (1 - κ) + c < q * H * ν

theorem V52_2_iff (q v H ν φ κ c : ℝ) : V52_2 q v H ν φ κ c ↔ immW q v H < ntW q v H ν φ κ c :=
  (nt_beats_immunity_iff q v H ν φ κ c).symm

def V52_3 : Prop :=
  ∀ q v H ν φ κ c : ℝ, 0 ≤ (1 - q) * v * φ → κ ≤ 1 →
    ntW q v H ν φ κ c ≤ ntW q v H ν φ 1 c ∧ ntW q v H ν φ 1 c = (1 - q) * v - q * H * (1 - ν) - c

theorem V52_3_iff : V52_3 ↔ True :=
  iff_true_intro fun q v H ν φ _ c h0 hκ => ⟨nt_mono_counter h0 hκ, nt_full_counter q v H ν φ c⟩

def V52_5 : Prop := ∀ a b : ℝ, a + b ≤ 2 * max a b

theorem V52_5_iff : V52_5 ↔ True := iff_true_intro one_rule_for_all_labels

def V53_3 : Prop := ∀ h mD : ℝ, min (min h mD) mD = min h mD ∧ min h mD ≤ h

theorem V53_3_iff : V53_3 ↔ True :=
  iff_true_intro fun h mD => ⟨LiabilityPayer.recourse_same_burden h mD, LiabilityPayer.recourse_victim_ge h mD⟩

end V52

section V55

open Torts TortsII

variable {W : World} {C : Contract W}

def V55_2 (hI hV : ℝ) : Prop := hV ^ 2 ≤ hI ^ 2

theorem V55_2_iff (a b hI hV : ℝ) :
    V55_2 hI hV ↔ LiabilityPayer.social a b hI hV a (b - hV) ≤ LiabilityPayer.social a b hI hV (a - hI) b :=
  (LiabilityPayer.sl_ge_iff a b hI hV).symm

def V56_4o : Prop :=
  ∀ c Δb q A h p₀ p₁ k r e lag : ℝ, ¬ CostBenefit.Deters c Δb q A h →
    c + (r + e + lag) < (p₀ - p₁) * h + p₀ * k →
    Health.costApprove c p₁ h r e lag < CostBenefit.costLiab c p₀ p₁ h k (CostBenefit.liabCare c Δb q A h)

theorem V56_4o_iff : V56_4o ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ _ hnd hlt => CivilGapsII.outsideApproval_gain hnd hlt

def V56_5 {X : Type*} (c π : X → ℝ) (h : ℝ) (d : X) : Prop := ∃ y, c y - c d < (π d - π y) * h

theorem V56_5_iff {X : Type*} (c π : X → ℝ) (h : ℝ) (d : X) : V56_5 c π h d ↔ ¬ EfficientCare c π h d :=
  design_defect_iff

def V57_1i : Prop :=
  ∀ av ai L πv πi α : ℝ, 0 < L → 0 < πv → πv ≤ 1 → 0 < πi → πi ≤ 1 → 0 ≤ α → α ≤ 1 →
    CareInsured.socialVI av ai L (av - πv * L) (ai - πi * L) <
      CareInsured.socialVI av ai L (av - πv * (α * L)) (ai - πi * ((1 - α) * L))

theorem V57_1i_iff : V57_1i ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hL h1 h2 h3 h4 h5 h6 => CareInsured.fault_beats_share hL h1 h2 h3 h4 h5 h6

def V57_1j (C : Contract W) : Prop :=
  ∀ (S : Set C.Law) (base κ : W.Being → ℝ) (SC : C.Law → ℝ), CareInsured.INClass C S Set.univ base κ SC →
    ∀ lF lA : C.Law, lF ∈ S → lA ∈ S → ∀ av ai L πv πi α : ℝ,
    SC lF = CareInsured.socialVI av ai L (av - πv * L) (ai - πi * L) →
    SC lA = CareInsured.socialVI av ai L (av - πv * (α * L)) (ai - πi * ((1 - α) * L)) →
    0 < L → 0 < πv → πv ≤ 1 → 0 < πi → πi ≤ 1 → 0 ≤ α → α ≤ 1 → lF ∈ C.feasible →
    ∀ (_s0 : C.State) (_b0 : W.Being), C.Superior lF lA ∧ ¬ C.Justified lA

theorem V57_1j_iff (C : Contract W) : V57_1j C ↔ True :=
  iff_true_intro fun _ _ _ _ h _ _ hF hA _ _ _ _ _ _ hSF hSA hL h1 h2 h3 h4 h5 h6 hf s0 b0 =>
    CareInsured.insured_fault_superior h hF hA hSF hSA hL h1 h2 h3 h4 h5 h6 hf s0 b0

end V55

section V62

open Contract

variable {W : World} {C : Contract W}

def V62_1 (C : Contract W) : Prop :=
  ∀ (l m : C.Law) (b b' : W.Being), C.Justified l → C.chance b = C.chance b' → EqualRights.Mirrors C b b' l m →
    m ∈ C.feasible → C.Justified m

theorem V62_1_iff (C : Contract W) : V62_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hc hm hmF => EqualRights.Justified.of_mirror h hc hm hmF

open Step1DefaultsA.Prot in

def V62_2 : Prop :=
  ∀ (d c : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ c), c < d → wt .animal * d < 2 * c →
    ∀ (I : Institutions (Suffering.contract (spec .animal d c hd hc))) (t : ℝ),
      (Suffering.contract (spec .animal d c hd hc)).Cascade I t = {true}

theorem V62_2_iff : V62_2 ↔ True :=
  iff_true_intro fun _ _ hd hc hcd hu I t => (Step1DefaultsA.V62_2_treatment hd hc hcd hu I t).2

def V62_2v (t u : ℝ) : Prop := t ≤ u

theorem V62_2v_iff {α t u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    V62_2v t u ↔ VeiledProtects (Suffering.contract (Step1Goods.vetSpec α t u hα0 hα1 ht hu)) false :=
  (Step1Goods.vet_verdict (hα0 := hα0) (hα1 := hα1) (ht := ht) (hu := hu)).1.symm

def V63_2 (C : Contract W) : Prop :=
  ∀ (F : Fund C) (l : C.Law) (s : C.State) (v : W.Being) (w h x : ℝ),
    F.base l s v = w - h + x → F.payout l s v = h - x → F.levy l s v = 0 → C.welfare l s v = w

theorem V63_2_iff (C : Contract W) : V63_2 C ↔ True :=
  iff_true_intro fun F _ _ _ _ _ _ hb hp hl => F.victim_whole hb hp hl

def V63_3m : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (I : Finset ι) (w a b : ι → ℝ) (i₀ j : ι) (u v x : ℝ),
    i₀ ∈ I → j ∈ I → i₀ ≠ j → a i₀ = v + x → b i₀ = v → a j = u → b j = u + x →
    (∀ i ∈ I, i ≠ i₀ → i ≠ j → a i = b i) → u ≤ v → 0 ≤ x → 0 ≤ w i₀ → w i₀ ≤ w j →
    ∀ φ : ℝ → ℝ, Chooser φ → ∑ i ∈ I, w i * φ (a i) ≤ ∑ i ∈ I, w i * φ (b i)

theorem V63_3m_iff : V63_3m ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ _ hi hj hne ha hb haj hbj hr huv hx hw0 hw =>
    DerivedCivil.proceeds_transfer_prefers hi hj hne ha hb haj hbj hr huv hx hw0 hw

def V63_4 (C : Contract W) : Prop :=
  ∀ (K : Fund C) (l l' : C.Law) (v : W.Being),
    (∀ s b, b ≠ v → K.base l s b = K.base l' s b) → (∀ s b, b ≠ v → K.payout l s b = K.payout l' s b) →
    (∀ s b, K.levy l s b = K.levy l' s b) → (∀ s, C.welfare l s v = C.welfare l' s v) →
    ∀ s b, C.welfare l s b = C.welfare l' s b

theorem V63_4_iff (C : Contract W) : V63_4 C ↔ True :=
  iff_true_intro fun K _ _ _ hb hp hl hv => K.welfare_eq_of_split hb hp hl hv

def V64_2 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (base : W.Being → ℝ) (k' : ℝ) (lU lI : C.Law), Torts.Reciprocal C G lU base (fun _ => k') →
    Torts.Insured C G lI base k' → (∀ s b, b ∉ G → C.welfare lI s b = C.welfare lU s b) → ∀ b0 ∈ G, ∀ s0 : C.State,
    C.welfare lU s0 b0 < base b0 - k' → lI ∈ C.feasible → C.Superior lI lU ∧ ¬ C.Justified lU

theorem V64_2_iff (C : Contract W) : V64_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hR hI hout _ hb _ hs hf => Torts.uninsured_not_justified hR hI hout hb hs hf

end V62

section V65

open IP

variable {W : World} {C : Contract W}

def V65_4 (C : Contract W) [DecidableEq W.Being] : Prop :=
  ∀ (ip : ℝ → C.Law) (cr : W.Being) (U : Finset W.Being) (wk : Work) (val pay dw : W.Being → ℝ)
    (base' : C.State → W.Being → ℝ) (κ : ℝ), OneWork C ip cr U wk val pay dw base' →
    (∀ b ∈ insert cr U, C.chance b = κ) → wk.UniqueOpt → ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ≠ wk.least →
    ¬ C.Superior (ip x) (ip wk.least)

theorem V65_4_iff (C : Contract W) [DecidableEq W.Being] : V65_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ h hκ hu _ hx0 hx1 hne => h.not_superior_least hκ hu hx0 hx1 hne

def V65_4j (C : Contract W) [DecidableEq W.Being] : Prop :=
  ∀ (ip : ℝ → C.Law) (cr : W.Being) (U : Finset W.Being) (wk : Work) (val pay dw : W.Being → ℝ)
    (base' : C.State → W.Being → ℝ) (κ : ℝ), OneWork C ip cr U wk val pay dw base' →
    (∀ b ∈ insert cr U, C.chance b = κ) → wk.UniqueOpt → (∀ l ∈ C.feasible, ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ l = ip x) →
    C.Justified (ip wk.least)

theorem V65_4j_iff (C : Contract W) [DecidableEq W.Being] : V65_4j C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ h hκ hu hall => DerivedCivil.least_justified_wide h hκ hu hall

def V67_3 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (ι : Type) (I : Finset ι) (baseb : C.State → W.Being → ℝ) (θ : W.Being → ℝ)
    (v : C.State → ι → ℝ) (ok goA goB : C.State → ι → Prop) (lA lB : C.Law),
    Contract.Sorting v ok → (∀ b ∈ G, 0 ≤ θ b) → CivilGaps.SharedAlloc C G lA I baseb θ v goA →
    CivilGaps.SharedAlloc C G lB I baseb θ v goB →
    (∀ s, ∀ i ∈ I, ¬ (goA s i ↔ goB s i) → (goA s i ↔ ok s i)) →
    (∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lA s b) →
    (∃ s, ∃ i ∈ I, ¬ (goA s i ↔ goB s i) ∧ v s i ≠ 0) → (∃ b ∈ G, 0 < θ b) → lA ∈ C.feasible →
    ¬ C.Justified lB

theorem V67_3_iff (C : Contract W) : V67_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ _ hS hθ hA hB hn ho he hp hf =>
    DerivedCivil.nested_test_not_justified hS hθ hA hB hn ho he hp hf

def V69_1 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (pol : ℝ → C.Law) (policy : C.Law → ℝ) (Sp Sl : ℝ → ℝ) (base : C.State → ℝ),
    PolicyFamily C G (Set.Icc 0 1) pol policy (fun x => Sp x + Sl x) base → Contract.Shareable C G →
    ∀ l : C.Law, C.Justified l → StrictAntiOn Sl (Set.Icc 0 1) → ∀ x₁ ∈ Set.Icc (0 : ℝ) 1,
    (∀ x ∈ Set.Icc (0 : ℝ) 1, Sp x ≤ Sp x₁) → policy l ≤ x₁

theorem V69_1_iff (C : Contract W) : V69_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hF hS _ h hl _ hx₁ hmax => hF.justified_later_shortens hS h hl hx₁ hmax

end V65

section V70

open IPII

variable {W : World} {C : Contract W}

def V70_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lL lB : C.Law) (κ : C.State → ℝ) (v₁ v₂ c₁ c₂ : ℝ), Contract.SharesGain C G lL lB →
    (∀ s b, b ∉ G → C.welfare lL s b ≤ C.welfare lB s b) → (∀ s, Contract.total C G lL s = κ s + 0) →
    (∀ s, Contract.total C G lB s = κ s + (v₁ + v₂ - c₁ - c₂)) → c₁ + c₂ < v₁ + v₂ → ¬ C.Justified lL

theorem V70_1_iff (C : Contract W) [Nonempty C.State] : V70_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hS hout hL hB hw => lost_pair_not_justified_of_sharesGain hS hout hL hB hw

def V70_2e (v₁ v₂ c₁ c₂ : ℝ) : Prop := c₂ ≤ v₂ ∧ v₁ + v₂ < c₁ + c₂

theorem V70_2e_iff (v₁ v₂ c₁ c₂ : ℝ) :
    V70_2e v₁ v₂ c₁ c₂ ↔ c₂ ≤ v₂ ∧ ¬ ∃ ρ, 0 ≤ ρ ∧ BothMade c₁ c₂ (v₁ + ρ) (v₂ - ρ) := by
  unfold V70_2e
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun hb => ?_⟩
    have := (CivilExactConditions.band_nonneg_iff.1 hb).1
    linarith
  · rintro ⟨h2, h⟩
    refine ⟨h2, ?_⟩
    rcases CleanLifts.empty_band_cases h with h' | ⟨_, h'⟩
    · linarith
    · linarith

def V70_2x : Prop :=
  ∀ v₁ v₂ c₁ c₂ : ℝ, c₂ ≤ v₂ → v₁ + v₂ < c₁ + c₂ → ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ v₂ - c₂ → v₁ + ρ < c₁ ∧ c₂ ≤ v₂ - ρ

theorem V70_2x_iff : V70_2x ↔ True :=
  iff_true_intro fun _ _ _ _ _ h _ h0 hρ =>
    ⟨CleanLifts.licence_idle_ex_ante (by linarith) hρ, (CleanLifts.licence_gain_ex_post h0 hρ).1⟩

def V70_3 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lI lF : C.Law) (κ : C.State → ℝ) (V K : ℝ), Contract.SharesGain C G lI lF →
    (∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lF s b) → (∀ s, Contract.total C G lI s = κ s + 0) →
    (∀ s, Contract.total C G lF s = κ s + (V - K)) → K < V → ¬ C.Justified lI

theorem V70_3_iff (C : Contract W) [Nonempty C.State] : V70_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hS hout hI hF hK => frand_not_justified_of_sharesGain hS hout hI hF hK

def V71_3 : Prop :=
  ∀ (w₁ w₂ : IP.Work) (ex q : ℝ), 0 < w₁.prof → w₂.own = w₁.own → w₂.cost = w₁.cost → w₁.own < w₁.cost →
    w₂.prof < w₁.prof → q < 1 → 0 ≤ ex → 0 < w₁.val + w₁.own - w₁.cost - w₁.dwl * w₁.least →
    w₁.val + w₂.val + 2 * w₁.own - 2 * w₁.cost - 2 * ex * w₁.leastPrize q <
      w₁.val + w₁.own - w₁.cost - w₁.dwl * w₁.least →
    ∀ P : ℝ, w₁.prizeSurplus ex q P + w₂.prizeSurplus ex q P < w₁.surplus w₁.least + w₂.surplus w₁.least

theorem V71_3_iff : V71_3 ↔ True :=
  iff_true_intro fun _ _ _ _ hπ₁ hown hcost hu hπ hq hex hpos hwaste P =>
    IP.Work.right_beats_uniform_prize hπ₁ hown hcost hu hπ hq hex hpos hwaste P

end V70

end Civil
end Clauses
end Lex
