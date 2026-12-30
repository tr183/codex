import Lex.Securities
import Lex.SecuritiesII
import Lex.Simplicity
import Lex.Finance
import Lex.SocialInsurance
import Lex.ChoicesSettled

open Finset Filter

namespace Lex
namespace Clauses
namespace Market

theorem m20_lt_iff_le_iff {x y : ℝ} : ((x < y) ↔ (x ≤ y)) ↔ x ≠ y := by
  constructor
  · intro h hxy
    exact absurd (h.2 hxy.le) (by rw [hxy]; exact lt_irrefl y)
  · intro hne
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩

theorem m20_le_iff_lt_iff {x y : ℝ} : ((x ≤ y) ↔ (x < y)) ↔ x ≠ y := by
  rw [← m20_lt_iff_le_iff]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

section Detail

variable {W : World} {C : Contract W} {l l' : C.Law}

def M101_2 (D : Simplicity.Detail C l l') : Prop := D.burden ≤ D.accuracy

theorem M101_2_iff (D : Simplicity.Detail C l l') {m : ℝ} (hR : Contract.Regressive C l l' m)
    (hg : ∃ s b, C.welfare l s b < C.welfare l' s b) : M101_2 D ↔ C.Superior l' l :=
  (D.superior_iff hR hg).symm

theorem M101_2_util (D : Simplicity.Detail C l l') :
    M101_2 D ↔ ∀ᶠ T in atTop, C.value T id l ≤ C.value T id l' :=
  D.util_prefers_iff.symm

def M101_2r (D : Simplicity.Detail C l l') : Prop := D.burden < D.accuracy

theorem M101_2r_iff (D : Simplicity.Detail C l l') {m : ℝ} (hR : Contract.Regressive C l' l m)
    (hc : ∃ s b, C.welfare l' s b < C.welfare l s b) : M101_2r D ↔ ¬ C.Superior l l' := by
  rw [D.simpler_superior_iff hR hc, not_le]
  rfl

def M101_2r_fix (D : Simplicity.Detail C l l') : Prop := D.burden < D.accuracy

theorem M101_2r_fix_iff (D : Simplicity.Detail C l l') {m : ℝ} (hR : Contract.Regressive C l' l m)
    (hc : ∃ s b, C.welfare l' s b < C.welfare l s b) : M101_2r_fix D ↔ ¬ C.Superior l l' :=
  M101_2r_iff D hR hc

theorem M101_2r_gap (D : Simplicity.Detail C l l') : M101_2r D ↔ M101_2r_fix D :=
  Iff.rfl

def M128_2 (D : Simplicity.Detail C l l') : Prop := D.burden ≤ D.accuracy

theorem M128_2_iff (D : Simplicity.Detail C l l') {m : ℝ} (hR : Contract.Regressive C l l' m)
    (hg : ∃ s b, C.welfare l s b < C.welfare l' s b) : M128_2 D ↔ C.Superior l' l :=
  (D.superior_iff hR hg).symm

def M128_2r (D : Simplicity.Detail C l l') : Prop := D.burden < D.accuracy

theorem M128_2r_iff (D : Simplicity.Detail C l l') {m : ℝ} (hR : Contract.Regressive C l' l m)
    (hc : ∃ s b, C.welfare l' s b < C.welfare l s b) : M128_2r D ↔ ¬ C.Superior l l' := by
  rw [D.simpler_superior_iff hR hc, not_le]
  rfl

def M128_2r_fix (D : Simplicity.Detail C l l') : Prop := D.burden < D.accuracy

theorem M128_2r_fix_iff (D : Simplicity.Detail C l l') {m : ℝ} (hR : Contract.Regressive C l' l m)
    (hc : ∃ s b, C.welfare l' s b < C.welfare l s b) : M128_2r_fix D ↔ ¬ C.Superior l l' :=
  M128_2r_iff D hR hc

theorem M128_2r_gap (D : Simplicity.Detail C l l') : M128_2r D ↔ M128_2r_fix D :=
  Iff.rfl

def M130_4 (D : Simplicity.Detail C l l') : Prop := D.burden ≤ D.accuracy

theorem M130_4_iff (D : Simplicity.Detail C l l') {m : ℝ} (hR : Contract.Regressive C l l' m)
    (hg : ∃ s b, C.welfare l s b < C.welfare l' s b) : M130_4 D ↔ C.Superior l' l :=
  (D.superior_iff hR hg).symm

def M130_4r (D : Simplicity.Detail C l l') : Prop := D.burden < D.accuracy

theorem M130_4r_iff (D : Simplicity.Detail C l l') {m : ℝ} (hR : Contract.Regressive C l' l m)
    (hc : ∃ s b, C.welfare l' s b < C.welfare l s b) : M130_4r D ↔ ¬ C.Superior l l' := by
  rw [D.simpler_superior_iff hR hc, not_le]
  rfl

def M130_4r_fix (D : Simplicity.Detail C l l') : Prop := D.burden < D.accuracy

theorem M130_4r_fix_iff (D : Simplicity.Detail C l l') {m : ℝ} (hR : Contract.Regressive C l' l m)
    (hc : ∃ s b, C.welfare l' s b < C.welfare l s b) : M130_4r_fix D ↔ ¬ C.Superior l l' :=
  M130_4r_iff D hR hc

theorem M130_4r_gap (D : Simplicity.Detail C l l') : M130_4r D ↔ M130_4r_fix D :=
  Iff.rfl

end Detail

def M102 (g : ℝ → ℝ) (c : ℝ) : Prop :=
  0 < c → (∀ x, 0 < x → g x = 0) → c < g 0 → ¬ ∃ x, Securities.GSEq g c x

theorem M102_iff (g : ℝ → ℝ) (c : ℝ) : M102 g c ↔ True :=
  iff_true_intro fun hc hrev h0 => Securities.gs_paradox hc hrev h0

def M103_2 (p g F : ℝ) : Prop := g < p * (g + F)

def M103_2_fix (p g F : ℝ) : Prop := g ≤ p * (g + F)

theorem M103_2_fix_iff (p g F : ℝ) : M103_2_fix p g F ↔ (1 - p) * g ≤ p * F :=
  Securities.ban_deters_iff

theorem M103_2_gap (p g F : ℝ) : (M103_2 p g F ↔ M103_2_fix p g F) ↔ g ≠ p * (g + F) :=
  m20_lt_iff_le_iff

def M104_1 (p p' v : ℝ) : Prop := v ≤ p → p < p' → |p - v| < |p' - v|

theorem M104_1_iff (p p' v : ℝ) : M104_1 p p' v ↔ True :=
  iff_true_intro fun hv hp => Securities.false_signal_away hv hp

def M104_2 (p p' v : ℝ) : Prop := min p v ≤ p' ∧ p' ≤ max p v → |p' - v| ≤ |p - v|

theorem M104_2_iff (p p' v : ℝ) : M104_2 p p' v ↔ True :=
  iff_true_intro fun h => Securities.toward_value h

def M105_1 (θ d Q : ℝ) : Prop := 0 < θ → 0 < d → 0 < Q → 0 < θ * d * Q

theorem M105_1_iff (θ d Q : ℝ) : M105_1 θ d Q ↔ True :=
  iff_true_intro fun hθ hd hQ => Securities.conflict_disclosure_insufficient hθ hd hQ

def M105_2 (f p L : ℝ) : Prop := f / p < L

theorem M105_2_iff {f p L : ℝ} (hp : 0 < p) : M105_2 f p L ↔ f - p * L < 0 := by
  rw [M105_2, div_lt_iff₀ hp, sub_neg, mul_comm]

def M105_3 (a b : ℝ) : Prop := a ≠ b → (a + b) / 2 < max a b

theorem M105_3_iff (a b : ℝ) : M105_3 a b ↔ True := iff_true_intro fun h => Securities.shopping_bias_pos h

def M106_1 (I : Securities.Issuer) : Prop :=
  1 ≤ I.lam → 1 < I.R → ∀ k : ℝ, 0 ≤ k → k + 1 ≤ I.N →
    Finance.early I.N (1 / I.lam) (k + 1) < Finance.late I.N I.R (1 / I.lam) k

theorem M106_1_iff (I : Securities.Issuer) : M106_1 I ↔ True :=
  iff_true_intro fun hl hR _ hk hkN => Securities.no_run_of_backed I hl hR hk hkN

def M123_2 {ι : Type*} (S : Finset ι) (δ N : ℝ) (n : ι → ℝ) : Prop :=
  ∑ i ∈ S, n i = N → ∑ i ∈ S, SecuritiesII.inflationPaid δ n i = δ * N

theorem M123_2_iff {ι : Type*} (S : Finset ι) (δ N : ℝ) (n : ι → ℝ) : M123_2 S δ N n ↔ True :=
  iff_true_intro fun hN => SecuritiesII.inflation_sum S hN

def M123_3 (g q α D : ℝ) : Prop := D = g / (q * α)

theorem M123_3_iff {g q α D : ℝ} (hq : 0 < q) (hα : 0 < α) :
    M123_3 g q α D ↔ IsLeast {D' | g ≤ q * (α * D')} D := by
  have key : ∀ D', g ≤ q * (α * D') ↔ g / (q * α) ≤ D' := fun D' => SecuritiesII.issuer_deters_iff hq hα
  constructor
  · rintro rfl
    exact ⟨(key _).2 le_rfl, fun D' hD' => (key D').1 hD'⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm (h2 ((key _).2 le_rfl)) ((key D).1 h1)

def M124_1 (V δ n : ℝ) : Prop := ∀ read : Bool, (fun _ : Bool => ((V + δ) - V) * n) read = δ * n

theorem M124_1_iff (V δ n : ℝ) : M124_1 V δ n ↔ True :=
  iff_true_intro fun read => SecuritiesII.loss_indep_of_reading V δ n read

def M124_2 (V₀ V₁ δ₀ δ₁ : ℝ) : Prop := (V₀ + δ₀) - (V₁ + δ₁) = (V₀ - V₁) + (δ₀ - δ₁)

theorem M124_2_iff (V₀ V₁ δ₀ δ₁ : ℝ) : M124_2 V₀ V₁ δ₀ δ₁ ↔ True :=
  iff_true_intro (SecuritiesII.price_drop_decomp V₀ V₁ δ₀ δ₁)

def M125_2 (J Δ cp cd cs : ℝ) : Prop :=
  Litigation.privateGain J cp - Litigation.socialValue Δ cp cd cs = J + cd + cs - Δ

theorem M125_2_iff (J Δ cp cd cs : ℝ) : M125_2 J Δ cp cd cs ↔ True :=
  iff_true_intro (SecuritiesII.private_exceeds_social J Δ cp cd cs)

def M126_1 (c ι S : ℝ) : Prop := c / ι ≤ S

theorem M126_1_iff {c ι S : ℝ} (hι : 0 < ι) : M126_1 c ι S ↔ c ≤ ι * S :=
  (SecuritiesII.register_iff hι).symm

def M126_1_fix (c ι S : ℝ) : Prop := c / ι ≤ S

theorem M126_1_fix_iff {c ι S : ℝ} (hι : 0 < ι) : M126_1_fix c ι S ↔ c ≤ ι * S :=
  M126_1_iff hι

theorem M126_1_gap (c ι S : ℝ) : M126_1 c ι S ↔ M126_1_fix c ι S := Iff.rfl

def M126_3 (x κ θ w loss : ℝ) : Prop :=
  (loss ≤ min x κ → loss ≤ κ) ∧ (loss ≤ min x (θ * w) → loss ≤ θ * w)

theorem M126_3_iff (x κ θ w loss : ℝ) : M126_3 x κ θ w loss ↔ True :=
  iff_true_intro ⟨fun h => SecuritiesII.cap_bounds_loss h, fun h => SecuritiesII.cap_share_bounds_loss h⟩

def M127_3 (a b s : ℝ) : Prop :=
  0 < b → b * s ^ 2 = a → ∀ t, 0 < t → t ≠ s → SecuritiesII.tenureError a b s < SecuritiesII.tenureError a b t

theorem M127_3_iff (a b s : ℝ) : M127_3 a b s ↔ True :=
  iff_true_intro fun hb hsa _ ht hts => SecuritiesII.rotation_strict hb ht hsa hts

def M127_4 (A N q L : ℝ) : Prop := (A + N) / q ≤ L

theorem M127_4_iff {A N q L : ℝ} (hq : 0 < q) : M127_4 A N q L ↔ ¬ 0 < A + N - q * L := by
  rw [SecuritiesII.acquiesce_pays_iff, not_lt, M127_4, div_le_iff₀ hq, mul_comm]

def M128_3 (φ : ℝ → ℝ) (a b : ℝ) : Prop := Chooser φ → (φ a + φ b) / 2 ≤ φ ((a + b) / 2)

theorem M128_3_iff (φ : ℝ → ℝ) (a b : ℝ) : M128_3 φ a b ↔ True :=
  iff_true_intro fun hφ => SecuritiesII.sure_ge_risky hφ a b

def M128_4_fix (π g d e₁ e₂ : ℝ) : Prop := (1 - π) * e₂ * d < π * (1 - e₁) * g

theorem M128_4_fix_iff (π g d e₁ e₂ : ℝ) :
    M128_4_fix π g d e₁ e₂ ↔ 0 < SecuritiesII.approvalValue π g d e₁ e₂ :=
  SecuritiesII.approval_beats_ban_iff.symm

def M128_4 (π g d e₁ e₂ : ℝ) : Prop := M128_4_fix π g d e₁ e₂

theorem M128_4_iff (π g d e₁ e₂ : ℝ) : M128_4 π g d e₁ e₂ ↔ 0 < SecuritiesII.approvalValue π g d e₁ e₂ :=
  M128_4_fix_iff π g d e₁ e₂

theorem M128_4_gap (π g d e₁ e₂ : ℝ) :
    ¬ 0 < SecuritiesII.approvalValue π g d e₁ e₂ ↔ π * (1 - e₁) * g ≤ (1 - π) * e₂ * d := by
  rw [← M128_4_fix_iff]
  exact not_lt

def M129_1 (θ Rh Rs k : ℝ) : Prop := Finance.kStar θ Rh Rs ≤ k

theorem M129_1_iff {θ Rh Rs k : ℝ} (hθ : θ < 1) : M129_1 θ Rh Rs k ↔ Finance.riskGain θ Rh Rs k ≤ 0 :=
  (SecuritiesII.funded_plan_deters hθ).symm

def M129_2 (g κ : ℝ) : Prop := g ≤ max g (-κ)

theorem M129_2_iff (g κ : ℝ) : M129_2 g κ ↔ True := iff_true_intro (SocialInsurance.optOut_ge_mandate g κ)

def M130_2 {ι κ : Type*} (J : Finset ι) (K : Finset κ) (x : ι → κ → ℝ) : Prop :=
  |∑ j ∈ J, ∑ k ∈ K, x j k| ≤ ∑ j ∈ J, |∑ k ∈ K, x j k| ∧ |∑ j ∈ J, ∑ k ∈ K, x j k| ≤ ∑ k ∈ K, |∑ j ∈ J, x j k|

theorem M130_2_iff {ι κ : Type*} (J : Finset ι) (K : Finset κ) (x : ι → κ → ℝ) : M130_2 J K x ↔ True :=
  iff_true_intro ⟨SecuritiesII.ccp_le_bilateral J K x, SecuritiesII.ccp_le_classes J K x⟩

def M130_3 (θ Rh Rs k : ℝ) : Prop := Finance.kStar θ Rh Rs ≤ k

theorem M130_3_iff {θ Rh Rs k : ℝ} (hθ : θ < 1) : M130_3 θ Rh Rs k ↔ Finance.riskGain θ Rh Rs k ≤ 0 :=
  (SecuritiesII.margin_deters_iff hθ).symm

def M131_1 {Ω ι : Type*} [Fintype Ω] [Fintype ι] [Nonempty ι] (p : Ω → ℝ) (X : Ω → ι → ℝ) (j : ι) (w L : ℝ) :
    Prop :=
  (∀ ω, 0 ≤ p ω) → (∀ i, ∀ g : ℝ → ℝ, ∑ ω, p ω * g (X ω i) = ∑ ω, p ω * g (X ω j)) →
    ∀ φ, Chooser φ → ∑ ω, p ω * φ (w - L * X ω j) ≤ ∑ ω, p ω * φ (w - L * ((∑ i, X ω i) / Fintype.card ι))

theorem M131_1_iff {Ω ι : Type*} [Fintype Ω] [Fintype ι] [Nonempty ι] (p : Ω → ℝ) (X : Ω → ι → ℝ) (j : ι)
    (w L : ℝ) : M131_1 p X j w L ↔ True :=
  iff_true_intro fun hp hsame _ hφ => ChoicesSettled.houses_prefer p hp X j hsame w L hφ

def M132_1 (lI lJ π J : ℝ) : Prop :=
  (0 < lI → 0 < lJ → 0 < π → 0 < J → 0 < SecuritiesII.bcsSpread lI lJ π J) ∧ SecuritiesII.bcsSpread lI lJ 0 J = 0

theorem M132_1_iff (lI lJ π J : ℝ) : M132_1 lI lJ π J ↔ True :=
  iff_true_intro ⟨fun hI hJ hπ hJump => SecuritiesII.bcs_spread_pos hI hJ hπ hJump, SecuritiesII.batch_spread_zero lI lJ J⟩

end Market
end Clauses
end Lex
