import Lex.SocialInsurance
import Lex.JointTaxLabour
import Lex.JointInsuranceLiability
import Lex.LambdaRatiosII
import Lex.SettledFamilies
import Lex.TaxBases
import Lex.MarketFailures

open Finset

namespace Lex
namespace Clauses
namespace Market

variable {W : World}

section M55

def M55_2 (C : Contract W) (G : Finset W.Being) (lu le : C.Law) : Prop :=
  (∀ s b, b ∈ G → C.welfare le s b = MarketFailures.mean C G lu s) → (∀ s b, b ∉ G → C.welfare le s b = C.welfare lu s b) →
    (∃ s, ∃ b ∈ G, C.welfare lu s b ≠ MarketFailures.mean C G lu s) → C.Superior le lu

theorem M55_2_iff (C : Contract W) (G : Finset W.Being) (lu le : C.Law) : M55_2 C G lu le ↔ True :=
  iff_true_intro fun hin hout hne => MarketFailures.equalize_superior hin hout hne

def M55_3 (G B τ z ψ : ℝ) : Prop := B < G + (1 - τ) * z - ψ

theorem M55_3_iff {G B τ z ψ : ℝ} (hB : G ≤ B) : M55_3 G B τ z ψ ↔ max B G < G + (1 - τ) * z - ψ :=
  (JointTaxLabour.participates_iff hB).symm

end M55

section M56

def M56_1 (π R A B : ℝ) : Prop := 0 < π → π ≤ 1 → 0 ≤ R → 0 ≤ B → R * B + R * (A - B) / π ≤ R * A / π

theorem M56_1_iff (π R A B : ℝ) : M56_1 π R A B ↔ True :=
  iff_true_intro fun h0 h1 hR hB => SocialInsurance.yaari h0 h1 hR hB

end M56

section M57

def M57_1 (G r : ℝ) : Prop := 1 + r < G

theorem M57_1_iff {C : ℕ → ℝ} {G r : ℝ} (hC : ∀ t, C (t + 1) = G * C t) {t : ℕ} (ht : 0 < C t) :
    M57_1 G r ↔ (1 + r) * C t < C (t + 1) :=
  (SocialInsurance.aaron_iff hC ht).symm

end M57

section M58

def M58_1 (g κ : ℝ) : Prop := g ≤ max g (-κ)

theorem M58_1_iff (g κ : ℝ) : M58_1 g κ ↔ True := iff_true_intro (SocialInsurance.optOut_ge_mandate g κ)

def M58_2 (p w k : ℝ) : Prop :=
  1 / 2 ≤ p → 0 ≤ k → ∀ φ : ℝ → ℝ, Monotone φ → (1 - p) * φ w + p * φ (w - k) ≤ p * φ w + (1 - p) * φ (w - k)

theorem M58_2_iff (p w k : ℝ) : M58_2 p w k ↔ True :=
  iff_true_intro fun hp hk _ hφ => SettledFamilies.majority_default hp hk hφ

end M58

section M59

def M59_3 (p δ θ : ℝ) : Prop := 1 - θ < p * δ

theorem M59_3_iff {c p δ θ : ℝ} (hc : 0 < c) : M59_3 p δ θ ↔ (1 - p) * c + p * ((1 - δ) * c) < θ * c := by
  rw [SocialInsurance.guardian_iff hc, M59_3]
  constructor <;> intro h <;> linarith

end M59

section M60

def M60_2 (G Lo : ℝ) : Prop := Lo < G

theorem M60_2_iff (G Lo : ℝ) : M60_2 G Lo ↔ JointInsuranceLiability.Passes 1 G Lo := by
  unfold M60_2 JointInsuranceLiability.Passes; rw [one_mul]

theorem M60_2_lam_iff {lam G Lo : ℝ} (hL : 0 < Lo) : JointInsuranceLiability.Passes lam G Lo ↔ lam < G / Lo :=
  JointInsuranceLiability.nofault_passes_iff hL

end M60

section M61

def M61_1 (C : Contract W) (lN lM : C.Law) : Prop := C.ParetoBetter lM lN → lM ∈ C.feasible → ¬ C.Justified lN

theorem M61_1_iff (C : Contract W) (lN lM : C.Law) : M61_1 C lN lM ↔ True :=
  iff_true_intro fun hP hf => Contract.not_justified_of_superior hf (Contract.superior_of_paretoBetter hP)

end M61

section M62

def M62_1 (w0 w1 ℓ s b : ℝ) : Prop :=
  w1 ≤ w0 → 0 ≤ s → 0 ≤ b → w1 - (ℓ + b) ≤ w1 - ℓ ∧ w1 - ℓ ≤ (1 - s) * w1 + s * w0 - ℓ

theorem M62_1_iff (w0 w1 ℓ s b : ℝ) : M62_1 w0 w1 ℓ s b ↔ True :=
  iff_true_intro fun hw hs hb => SocialInsurance.wageInsurance_incentive hw hs hb

def M62_2 (a t : ℝ) : Prop := t ≠ 0 → SocialInsurance.techSurplus a (a - t) < SocialInsurance.techSurplus a a

theorem M62_2_iff (a t : ℝ) : M62_2 a t ↔ True := iff_true_intro fun ht => SocialInsurance.useTax_lt ht

theorem M62_2_wedge_iff {A t : ℝ} (ht : 0 < t) (hA : t < A) :
    (∀ lam, LambdaRatios.Admitted lam → LambdaRatios.Passes lam (A ^ 2 / 2 - (A - t) ^ 2 / 2) (t * (A - t))) ↔
      6 * A / 7 < t :=
  LambdaRatios.wedge_holds_iff ht hA

end M62

section M63

def M63_1 (m c : ℝ) (U : ℝ × ℝ → ℝ) (qC : ℝ × ℝ) : Prop :=
  0 ≤ c → (∀ q ∈ SocialInsurance.cashSet m c, U q ≤ U qC) → ∀ q ∈ SocialInsurance.kindSet m c, U q ≤ U qC

theorem M63_1_iff (m c : ℝ) (U : ℝ × ℝ → ℝ) (qC : ℝ × ℝ) : M63_1 m c U qC ↔ True :=
  iff_true_intro fun hc hbest _ hq => SocialInsurance.cash_ge_kind hc hbest hq

def M63_2 (C : Contract W) (N R : Finset W.Being) (lC lS : C.Law) (v c : ℝ) : Prop :=
  (∀ s, ∀ b ∈ N, C.welfare lS s b = C.welfare lC s b + (v - c)) →
    (∀ s, ∀ b ∈ R, b ∉ N → C.welfare lS s b = C.welfare lC s b - c) →
    (∀ s b, b ∉ N → b ∉ R → C.welfare lS s b = C.welfare lC s b) → v < c → 0 ≤ c → N.Nonempty → Nonempty C.State →
    lC ∈ C.feasible → ¬ C.Justified lS

theorem M63_2_iff (C : Contract W) (N R : Finset W.Being) (lC lS : C.Law) (v c : ℝ) : M63_2 C N R lC lS v c ↔ True :=
  iff_true_intro fun hN hR hout hvc hc hNe ⟨s₀⟩ hC =>
    SocialInsurance.screen_not_justified hN hR hout hvc hc hNe.choose_spec s₀ hC

end M63

section M64

def M64_2 (e f ρ : ℝ) : Prop :=
  0 ≤ f → ρ * e ≤ f → (e + max (f - ρ * e) 0) - (0 + max (f - ρ * 0) 0) = (1 - ρ) * e

theorem M64_2_iff (e f ρ : ℝ) : M64_2 e f ρ ↔ True := iff_true_intro fun hf hph => SocialInsurance.nit_gain hf hph

def M64_2u (f : ℝ → ℝ) (q ρ r : ℝ) : Prop :=
  StrictMonoOn f (Set.Ici 0) → q < ρ → 0 < r → ∃ δ, 0 < δ ∧ q + δ ≤ ρ ∧ 0 ≤ r - δ ∧ f (r - δ) < f r

theorem M64_2u_iff (f : ℝ → ℝ) (q ρ r : ℝ) : M64_2u f q ρ r ↔ True :=
  iff_true_intro fun hm hq hr => TaxBases.zero_burden_first hm hq hr

def M64_3 (t r : ℝ) : Prop := t + r < 1

theorem M64_3_iff {G t r w k : ℝ} (hk : 0 < k) (hw : 0 < w) :
    M64_3 t r ↔ ∃ h, 0 < h ∧ ∀ h', 0 ≤ h' → JointTaxLabour.util G (t + r) w k h' ≤ JointTaxLabour.util G (t + r) w k h :=
  (JointTaxLabour.works_iff hk hw).symm

def M64_3s (G t r w k : ℝ) : Prop :=
  0 < k → 0 < w → r < 1 → 1 ≤ t + r →
    ¬ ∃ h, 0 < h ∧ ∀ h', 0 ≤ h' → JointTaxLabour.util G (t + r) w k h' ≤ JointTaxLabour.util G (t + r) w k h

theorem M64_3s_iff (G t r w k : ℝ) : M64_3s G t r w k ↔ True :=
  iff_true_intro fun hk hw hr htr => JointTaxLabour.separate_bound_admits_trap hk hw hr htr

end M64

end Market
end Clauses
end Lex
