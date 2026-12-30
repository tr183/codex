import Lex.Corporations
import Lex.Concentration
import Lex.Utilities

open Finset Filter

namespace Lex
namespace Clauses
namespace Market

section M9

open Classical

variable {W : World} {C : Contract W}

def M9_1 (C : Contract W) (owner : W.Being ⊕ W.Entity → W.Being) (H : Finset (W.Being ⊕ W.Entity))
    (l l' : C.Law) : Prop :=
  (∀ s d c, Contract.ctrlPower C owner H l' s d c = Contract.ctrlPower C owner H l s d c) →
    (C.Justified l ↔ C.Justified l')

theorem M9_1_iff {owner : W.Being ⊕ W.Entity → W.Being} {H : Finset (W.Being ⊕ W.Entity)}
    {F : C.State → W.Being → (Domain → ℝ) → ℝ} (hB : Corporations.BadHands C owner H F) {l l' : C.Law}
    (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible) : M9_1 C owner H l l' ↔ True :=
  iff_true_intro fun hagg => hB.commonControl_justified_iff hf hf' hagg

def M9_2 (C : Contract W) (owner : W.Being ⊕ W.Entity → W.Being) (H : Finset (W.Being ⊕ W.Entity))
    (l l' : C.Law) : Prop :=
  (∀ s d L, Contract.ctrlPower C (fun h => W.lineage (owner h)) H l' s d L =
      Contract.ctrlPower C (fun h => W.lineage (owner h)) H l s d L) →
    (C.Justified l ↔ C.Justified l')

theorem M9_2_iff {owner : W.Being ⊕ W.Entity → W.Being} {H : Finset (W.Being ⊕ W.Entity)}
    {F : C.State → W.Being → (Domain → ℝ) → ℝ} (hB : Corporations.BadHands C owner H F)
    (hL : Corporations.LineageControl C) {l l' : C.Law} (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible) :
    M9_2 C owner H l l' ↔ True :=
  iff_true_intro fun hagg => Corporations.lineage_justified_iff hB hL hf hf' hagg

end M9

section M10

open Concentration

def M10_1 (B₁ r Bₘ D₁ Dₘ : ℝ) : Prop := D₁ - Dₘ ≤ B₁ - r - Bₘ

theorem M10_1_iff {p B₁ r Bₘ D₁ Dₘ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hDm : 0 ≤ Dₘ) (hDD : Dₘ ≤ D₁) :
    M10_1 B₁ r Bₘ D₁ Dₘ ↔ ∀ φ, Chooser φ → lv φ p Bₘ (Bₘ - Dₘ) ≤ lv φ p (B₁ - r) (B₁ - r - D₁) :=
  (monopoly_unanimous_iff hp hp1 hDm hDD).symm

def M10_2 (p B₁ r Bₘ D₁ Dₘ : ℝ) : Prop := B₁ - r - Bₘ ≤ p * (D₁ - Dₘ)

def M10_2_fix (p B₁ r Bₘ D₁ Dₘ : ℝ) : Prop := B₁ - r - Bₘ ≤ p * (D₁ - Dₘ)

theorem M10_2_fix_iff {p B₁ r Bₘ D₁ Dₘ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hDm : 0 ≤ Dₘ) (hDD : Dₘ ≤ D₁)
    (hgain : 0 ≤ B₁ - r - Bₘ) :
    M10_2_fix p B₁ r Bₘ D₁ Dₘ ↔ ∀ φ, Chooser φ → lv φ p (B₁ - r) (B₁ - r - D₁) ≤ lv φ p Bₘ (Bₘ - Dₘ) := by
  refine ⟨fun h => many_every_chooser hp0 hp1 hDm hDD hgain h, fun h => ?_⟩
  have := h id chooser_id
  simp only [lv, id] at this
  unfold M10_2_fix
  nlinarith

theorem M10_2_iff {p B₁ r Bₘ D₁ Dₘ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hDm : 0 ≤ Dₘ) (hDD : Dₘ ≤ D₁)
    (hgain : 0 ≤ B₁ - r - Bₘ) :
    M10_2 p B₁ r Bₘ D₁ Dₘ ↔ ∀ φ, Chooser φ → lv φ p (B₁ - r) (B₁ - r - D₁) ≤ lv φ p Bₘ (Bₘ - Dₘ) :=
  M10_2_fix_iff hp0 hp1 hDm hDD hgain

theorem M10_2_gap (p B₁ r Bₘ D₁ Dₘ : ℝ) : M10_2 p B₁ r Bₘ D₁ Dₘ ↔ M10_2_fix p B₁ r Bₘ D₁ Dₘ :=
  Iff.rfl

theorem M10_2_edge_util {p B₁ r Bₘ D₁ Dₘ : ℝ} (he : B₁ - r - Bₘ = p * (D₁ - Dₘ)) :
    lv id p Bₘ (Bₘ - Dₘ) = lv id p (B₁ - r) (B₁ - r - D₁) := by
  simp only [lv, id]
  nlinarith

end M10

section M107

def M107_3 (σq π f : ℝ) : Prop := σq < π * f

def M107_3_fix (σq π f : ℝ) : Prop := σq ≤ π * f

theorem M107_3_fix_iff (σq π f : ℝ) : M107_3_fix σq π f ↔ ¬ (0 < σq - π * f) := by
  rw [Utilities.quality_cut_iff, not_lt]
  rfl

theorem M107_3_iff (σq π f : ℝ) : M107_3 σq π f ↔ σq - π * f < 0 := sub_neg.symm

theorem M107_3_gap (σq π f : ℝ) : (M107_3_fix σq π f ∧ ¬ M107_3 σq π f) ↔ σq = π * f := by
  unfold M107_3_fix M107_3
  rw [not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

end M107

section M109

def M109_1 (a P cI a0 : ℝ) : Prop := a = a0 + (P - cI - a0)

theorem M109_1_iff (a P cI a0 : ℝ) : M109_1 a P cI a0 ↔ ∀ cE : ℝ, (0 ≤ P - a - cE ↔ cE ≤ cI) := by
  unfold M109_1
  constructor
  · intro h cE
    rw [h, Utilities.ecpr_margin]
    exact Utilities.ecpr_admits_iff
  · intro h
    have h1 := (h cI).2 le_rfl
    have h2 := (h (P - a)).1 (by linarith)
    linarith

end M109

section M110

variable {ι : Type*}

def M110_1a (U : Finset ι) (F : ℝ) (cs : ι → ℝ) : Prop := ∀ i ∈ U, F / U.card ≤ cs i

theorem M110_1a_iff {U : Finset ι} (hU : U.Nonempty) (F : ℝ) (cs : ι → ℝ) :
    M110_1a U F cs ↔ ∑ _i ∈ U, F / U.card = F ∧ ∀ i ∈ U, 0 ≤ cs i - F / U.card := by
  refine ⟨Utilities.two_part_covers hU, fun ⟨_, h⟩ i hi => ?_⟩
  have := h i hi
  linarith

end M110

end Market
end Clauses
end Lex
