import Lex.Insurance
import Lex.CopiesPair

open Finset

namespace Lex
namespace Clauses
namespace Market

variable {W : World}

section M39

def M39_1 (C : Contract W) (G : Finset W.Being) (lA lM : C.Law) (v : ℝ) : Prop :=
  Contract.Pool C G lA lM v → ∀ s₀, ∀ b₀ ∈ G, C.welfare lA s₀ b₀ < v → lM ∈ C.feasible →
    C.Superior lM lA ∧ ¬ C.Justified lA

theorem M39_1_iff (C : Contract W) (G : Finset W.Being) (lA lM : C.Law) (v : ℝ) : M39_1 C G lA lM v ↔ True :=
  iff_true_intro fun hP _ _ hb₀ hlow hf => Insurance.mandate_superior hP hb₀ hlow hf

def M39_2L (C : Contract W) (G : Finset W.Being) (lR : C.Law) (v : ℝ) : Prop :=
  0 < ∑ b ∈ G, C.chance b * CopiesPair.margin C lR v b

theorem M39_2L_iff {C : Contract W} {G : Finset W.Being} {lR lP : C.Law} {v : ℝ} (h : CopiesPair.PerPolicy C G lR lP v) :
    M39_2L C G lR v ↔ ¬ Contract.Pool C G lR lP v := by
  rw [CopiesPair.perPolicy_pool_iff h, not_le]; rfl

def M39_4 (C : Contract W) (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) (t : ℝ) : Prop :=
  (∀ s c, t ≤ C.welfare l s c) → (∃ s c, c ≠ b ∧ C.welfare l' s c < t) →
    ¬ C.PrefersP (C.judged compt l l' b) (C.welfare l)

theorem M39_4_iff (C : Contract W) (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) (t : ℝ) :
    M39_4 C compt l l' b t ↔ True :=
  iff_true_intro fun hfl hlow => Contract.mandate_stands hfl hlow

def M39_4s (C : Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (l : C.Law) (b : W.Being) (x : W.Liberty) : Prop :=
  ¬ C.free l b x → lift l b x ∈ C.feasible → (∀ s, compt s b) →
    (∀ s c, c ≠ b → C.welfare (lift l b x) s c = C.welfare l s c) → ¬ C.ExAnteFreedomStrict compt lift l

theorem M39_4s_iff (C : Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (l : C.Law) (b : W.Being) (x : W.Liberty) : M39_4s C compt lift l b x ↔ True :=
  iff_true_intro fun hx hf hc ho => Contract.selfMandate_breaks_rule hx hf hc ho

end M39

section M40

def M40_1 (C : Contract W) (G : Finset W.Being) (lT lC : C.Law) (a q : ℝ) (π : W.Being → ℝ) : Prop :=
  ∀ [Nonempty C.State], (∀ s, ∀ b ∈ G, C.welfare lT s b = a - π b) → (∀ s, ∀ b ∈ G, C.welfare lC s b = a - q) →
    ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * π b → (∀ s b, b ∉ G → C.welfare lT s b = C.welfare lC s b) →
    ∀ b₀ ∈ G, q < π b₀ → lC ∈ C.feasible → C.Superior lC lT ∧ ¬ C.Justified lT

theorem M40_1_iff (C : Contract W) (G : Finset W.Being) (lT lC : C.Law) (a q : ℝ) (π : W.Being → ℝ) :
    M40_1 C G lT lC a q π ↔ True :=
  iff_true_intro fun hT hC hbud hout _ hb₀ hd hf => Insurance.testPricing_not_justified hT hC hbud hout hb₀ hd hf

def M40_2 (C : Contract W) (G : Finset W.Being) (lT lN : C.Law) (a q : ℝ) (π : W.Being → ℝ) : Prop :=
  ∀ [Nonempty C.State], (∀ s, ∀ b ∈ G, C.welfare lT s b = a - π b) → (∀ s, ∀ b ∈ G, C.welfare lN s b = a - q) →
    ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * π b → (∀ s b, b ∉ G → C.welfare lT s b = C.welfare lN s b) →
    ∀ b₀ ∈ G, q < π b₀ → C.Superior lN lT

theorem M40_2_iff (C : Contract W) (G : Finset W.Being) (lT lN : C.Law) (a q : ℝ) (π : W.Being → ℝ) :
    M40_2 C G lT lN a q π ↔ True :=
  iff_true_intro fun hT hN hbud hout _ hb₀ hd => Insurance.noDutyToTest_superior hT hN hbud hout hb₀ hd

def M40_h (φ : ℝ → ℝ) (w d pL pH lam : ℝ) : Prop :=
  ConcaveOn ℝ Set.univ φ → 0 ≤ lam → lam ≤ 1 →
    lam * φ (w - pH * d) + (1 - lam) * φ (w - pL * d) ≤ φ (w - (lam * pH + (1 - lam) * pL) * d)

theorem M40_h_iff (φ : ℝ → ℝ) (w d pL pH lam : ℝ) : M40_h φ w d pL pH lam ↔ True :=
  iff_true_intro fun hφ h0 h1 => Insurance.hirshleifer hφ h0 h1

end M40

section M41

def M41_1 (C : Contract W) (G : Finset W.Being) (lF lR : C.Law) (xF xR : ℝ) : Prop :=
  (∀ s, ∀ b ∈ G, C.welfare lF s b = xF) → (∀ s, ∀ b ∈ G, C.welfare lR s b = xR) → xF < xR →
    (∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lR s b) → G.Nonempty → Nonempty C.State → lR ∈ C.feasible →
    ¬ C.Justified lF

theorem M41_1_iff (C : Contract W) (G : Finset W.Being) (lF lR : C.Law) (xF xR : ℝ) : M41_1 C G lF lR xF xR ↔ True :=
  iff_true_intro fun hF hR hx hout hG ⟨s₀⟩ hf => Insurance.flat_not_justified hF hR hx hout hG.choose_spec s₀ hf

end M41

section M42

def M42_1 {α : Type*} (C : Contract W) (G : Finset W.Being) (lT lB : C.Law) (a q : ℝ) (τ : W.Being → α)
    (ρ : α → ℝ) : Prop :=
  ∀ [Nonempty C.State], (∀ s, ∀ b ∈ G, C.welfare lT s b = a - ρ (τ b)) → (∀ s, ∀ b ∈ G, C.welfare lB s b = a - q) →
    ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (τ b) → (∀ s b, b ∉ G → C.welfare lT s b = C.welfare lB s b) →
    ∀ b₀ ∈ G, q < ρ (τ b₀) → lB ∈ C.feasible → C.Superior lB lT ∧ ¬ C.Justified lT

theorem M42_1_iff {α : Type*} (C : Contract W) (G : Finset W.Being) (lT lB : C.Law) (a q : ℝ) (τ : W.Being → α)
    (ρ : α → ℝ) : M42_1 C G lT lB a q τ ρ ↔ True :=
  iff_true_intro fun hT hB hbud hout _ hb₀ hd hf =>
    Insurance.traitRating_not_justified τ ρ hT hB hbud hout hb₀ hd hf

open Classical in

def M42_2 (C : Contract W) (x y : W.Being) (F : ℝ) : Prop :=
  W.actor x → W.actor y →
    ∑ s ∈ C.states, C.prob s * (if C.bad s x then F else 0) = ∑ s ∈ C.states, C.prob s * (if C.bad s y then F else 0)

open Classical in

theorem M42_2_iff (C : Contract W) (hE : C.EqualBadChance) (x y : W.Being) (F : ℝ) : M42_2 C x y F ↔ True :=
  iff_true_intro fun hx hy => Insurance.fraud_cost_eq hE hx hy F

end M42

section M43

def M43_1 (C : Contract W) (G : Finset W.Being) (lD lR : C.Law) (v : W.Being → ℝ) : Prop :=
  Contract.Fair C G lD lR v → ∀ b₀ ∈ G, ∀ s₀, C.welfare lD s₀ b₀ < v b₀ → lR ∈ C.feasible →
    C.Superior lR lD ∧ ¬ C.Justified lD

theorem M43_1_iff (C : Contract W) (G : Finset W.Being) (lD lR : C.Law) (v : W.Being → ℝ) : M43_1 C G lD lR v ↔ True :=
  iff_true_intro fun h _ hb₀ _ hlow hf => Insurance.deductible_not_justified_of_observable h hb₀ hlow hf

def M43_R (p0 p1 c D : ℝ) : Prop := c < (p0 - p1) * D

theorem M43_R_iff (w P D p0 p1 c : ℝ) : M43_R p0 p1 c D ↔ Insurance.net w P D p0 0 < Insurance.net w P D p1 c :=
  Insurance.deductible_deters_iff.symm

def M43_2 (φ : ℝ → ℝ) (w d p c D D' : ℝ) : Prop :=
  Chooser φ → 0 ≤ p → p ≤ 1 → 0 ≤ D → D ≤ D' →
    p * φ (w - p * (d - D') - c - D') + (1 - p) * φ (w - p * (d - D') - c) ≤
      p * φ (w - p * (d - D) - c - D) + (1 - p) * φ (w - p * (d - D) - c)

theorem M43_2_iff (φ : ℝ → ℝ) (w d p c D D' : ℝ) : M43_2 φ w d p c D D' ↔ True :=
  iff_true_intro fun hφ hp0 hp1 hD hDD => Insurance.least_deductible hφ hp0 hp1 hD hDD

def M43_2b (C : Contract W) (G : Finset W.Being) (lF lD : C.Law) (xF lo hi : ℝ) : Prop :=
  (∀ s, ∀ b ∈ G, C.welfare lF s b = xF) → (∀ s, ∀ b ∈ G, C.welfare lD s b = lo ∨ C.welfare lD s b = hi) →
    xF ≤ lo → xF < hi → (∃ s, ∃ b ∈ G, C.welfare lD s b = hi) →
    (∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lD s b) → lD ∈ C.feasible → ¬ C.Justified lF

theorem M43_2b_iff (C : Contract W) (G : Finset W.Being) (lF lD : C.Law) (xF lo hi : ℝ) :
    M43_2b C G lF lD xF lo hi ↔ True :=
  iff_true_intro fun hF hD hlo hhi hsome hout hf => Insurance.flat_not_justified_of_band hF hD hlo hhi hsome hout hf

end M43

end Market
end Clauses
end Lex
