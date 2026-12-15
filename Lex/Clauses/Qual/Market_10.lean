import Lex.Clauses.Qual.FeaturesMarket
import Lex.SocialInsurance
import Lex.Insurance

open Finset Filter Topology

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

section PartVI

variable {W : World} {C : Contract W}

def M55_1 (lA lM : C.Law) : Prop := C.Superior lM lA ∧ Void lA

theorem M55_1_iff {G : Finset W.Being} {lA lM : C.Law} {v : ℝ} (hP : Pool C G lA lM v) {s₀ : C.State}
    {b₀ : W.Being} (hb₀ : b₀ ∈ G) (hlow : C.welfare lA s₀ b₀ < v) (hf : lM ∈ C.feasible) :
    M55_1 lA lM ↔ True :=
  iff_true_intro (Insurance.mandate_superior hP hb₀ hlow hf)

def M59_1 (lA lM : C.Law) : Prop := C.Superior lM lA ∧ Void lA

theorem M59_1_iff {G : Finset W.Being} {lA lM : C.Law} {v : ℝ} (hP : Pool C G lA lM v) {s₀ : C.State}
    {b₀ : W.Being} (hb₀ : b₀ ∈ G) (hlow : C.welfare lA s₀ b₀ < v) (hf : lM ∈ C.feasible) :
    M59_1 lA lM ↔ True :=
  iff_true_intro (Insurance.mandate_superior hP hb₀ hlow hf)

end PartVI

section BailyChetty

def M55_4 (u ψ e t : ℝ → ℝ) (y h b0 : ℝ) : Prop := HasDerivAt (SocialInsurance.bcW u ψ e t y h) 0 b0

theorem M55_4_iff {u ψ e t : ℝ → ℝ} {y h b0 e' t' ue uu ψ' : ℝ}
    (he : HasDerivAt e e' b0) (ht : HasDerivAt t t' b0)
    (hue : HasDerivAt u ue (y - t b0)) (huu : HasDerivAt u uu (h + b0)) (hψ : HasDerivAt ψ ψ' (e b0))
    (hfoc : u (y - t b0) - u (h + b0) = ψ') (hbud : ∀ b, e b * t b = (1 - e b) * b) (hnomh : e' = 0)
    (he1 : e b0 ≠ 1) : M55_4 u ψ e t y h b0 ↔ uu = ue := by
  have hd := SocialInsurance.bc_no_moral_hazard he ht hue huu hψ hfoc hbud hnomh
  constructor
  · intro h0
    have h1 : (1 - e b0) * (uu - ue) = 0 := hd.unique h0
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd (by linarith) he1
    · linarith
  · intro heq
    have h1 : (1 - e b0) * (uu - ue) = 0 := by rw [heq]; ring
    rw [h1] at hd
    exact hd

def M59_2 (u ψ e t : ℝ → ℝ) (y h bF : ℝ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), SocialInsurance.bcW u ψ e t y h bF < SocialInsurance.bcW u ψ e t y h (bF - ε)

theorem M59_2_iff {u ψ e t : ℝ → ℝ} {y h bF e' t' ue uu ψ' : ℝ}
    (he : HasDerivAt e e' bF) (ht : HasDerivAt t t' bF)
    (hue : HasDerivAt u ue (y - t bF)) (huu : HasDerivAt u uu (h + bF)) (hψ : HasDerivAt ψ ψ' (e bF))
    (hfoc : u (y - t bF) - u (h + bF) = ψ') (hbud : ∀ b, e b * t b = (1 - e b) * b)
    (hfull : y - t bF = h + bF) (hmh : e' < 0) (hue0 : 0 < ue) (hpos : 0 < bF + t bF) :
    M59_2 u ψ e t y h bF ↔ True :=
  iff_true_intro (SocialInsurance.bc_below_full he ht hue huu hψ hfoc hbud hfull hmh hue0 hpos)

end BailyChetty

section M60

variable {X : Type*}

def M60_1 (c π : X → ℝ) (H A : ℝ) (x : X) : Prop := Lex.Minimizes (fun y => c y + π y * (H + A)) x

theorem M60_1_iff (c π : X → ℝ) (H A : ℝ) (x : X) : M60_1 c π H A x ↔ Torts.EfficientCare c π (H + A) x :=
  SocialInsurance.rated_noFault_efficient

end M60

section M61

variable {W : World} {C : Contract W}

def M61_2 (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) : Prop :=
  ¬ PrefersP C (judged C compt l l' b) (C.welfare l)

theorem M61_2_iff {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being}
    (h : ∀ᶠ T in atTop, valueP C T id (judged C compt l l' b) < C.value T id l) : M61_2 compt l l' b ↔ True :=
  iff_true_intro (SocialInsurance.samaritan_stands h)

end M61

def M64_1 (F u t : ℝ) : Prop := ∀ y, 0 ≤ y → F ≤ u + y + max (F - u - t * y) 0

theorem M64_1_iff {F u t : ℝ} (ht : t ≤ 1) : M64_1 F u t ↔ True := by
  refine iff_true_intro fun y hy => ?_
  have h1 : F - u - t * y ≤ max (F - u - t * y) 0 := le_max_left _ _
  nlinarith

theorem M64_1_trap {e f k : ℝ} (he : e ≤ f) (hk : 0 < k) : max e f - k < max 0 f :=
  SocialInsurance.topUp_trap he hk

end Market
end Qual
end Clauses
end Lex
