import Lex.CoreAPG
import Lex.NIProjection
import Lex.APGRowsII

open Finset Filter

namespace Lex
namespace CoreAPGBridge

open Classical HybridRisk APCommonFactor

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem conductPart_eq_cmean (w : C.State → W.Being → ℝ) (s : C.State) (b : W.Being) :
    C.conductPart w s b = cmean C (kG C) w s b := rfl

theorem apgProfile_eq_flatF (w : C.State → W.Being → ℝ) : C.apgProfile cap w = flatF C cap (kG C) w := rfl

theorem valueAPG_eq_valueF (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.valueAPG cap T φ l = valueF C cap (kG C) T φ (C.welfare l) :=
  (valueF_eq_flat (cap := cap) (κ := kG C) T φ (C.welfare l)).symm

theorem prefersAPG_iff_prefersFL {l l' : C.Law} : C.PrefersAPG cap l l' ↔ PrefersFL C cap (kG C) l l' := by
  unfold Contract.PrefersAPG PrefersFL PrefersF
  simp only [valueAPG_eq_valueF]

theorem superiorAPG_iff_superiorFL {l l' : C.Law} : C.SuperiorAPG cap l l' ↔ SuperiorFL C cap (kG C) l l' := by
  unfold Contract.SuperiorAPG SuperiorFL SuperiorF
  simp only [prefersAPG_iff_prefersFL, valueAPG_eq_valueF]
  exact Iff.rfl

theorem justifiedAPG_iff_justifiedF {l : C.Law} : C.JustifiedAPG cap l ↔ JustifiedF C cap (kG C) l :=
  and_congr Iff.rfl (forall₂_congr fun _ _ => not_congr superiorAPG_iff_superiorFL)

theorem natureFree_iff_CO {l : C.Law} : C.NatureFree cap l ↔ APGRows.CO C cap l := by
  constructor
  · intro h b hb s s' hs
    exact h b hb s s' (Contract.conduct_eq_of_bad hs)
  · intro h b hb s s' hs
    exact h b hb s s' (Contract.bad_iff_of_conduct hs)

theorem separating_iff_sep : C.Separating ↔ APGRows.Sep C := by
  constructor
  · intro h s s' hs; exact h s s' (Contract.conduct_eq_of_bad hs)
  · intro h s s' hs; exact h s s' (Contract.bad_iff_of_conduct hs)

theorem superiorAPG_of_superiorFL {l l' : C.Law} (h : SuperiorFL C cap (kG C) l l') : C.SuperiorAPG cap l l' :=
  superiorAPG_iff_superiorFL.2 h

theorem not_justifiedAPG_of_not_justifiedF {l : C.Law} (h : ¬ JustifiedF C cap (kG C) l) :
    ¬ C.JustifiedAPG cap l := fun hj => h (justifiedAPG_iff_justifiedF.1 hj)

theorem justifiedAPG_of_justifiedF {l : C.Law} (h : JustifiedF C cap (kG C) l) : C.JustifiedAPG cap l :=
  justifiedAPG_iff_justifiedF.2 h

theorem naturePart_eq_natPart (w : C.State → W.Being → ℝ) (s : C.State) (b : W.Being) :
    C.naturePart w s b = NIProjection.natPart C (kG C) w s b := rfl

theorem conductPart_of_NI {w : C.State → W.Being → ℝ} {b : W.Being} {c n : C.State → ℝ} {μ : ℝ}
    (h : NIProjection.NICoded C (kG C) w b c n μ) (s : C.State) : C.conductPart w s b = c s + μ :=
  NIProjection.cmean_of_NI h s

theorem prefersAPG_unique (R : (C.State → W.Being → ℝ) → (C.State → W.Being → ℝ) → Prop) (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (h1 : ∀ b, cap b → ∀ w w', OwnPair C b w w' → (∀ s, cmean C (kG C) w s b = cmean C (kG C) w' s b) → R w w')
    (h2 : ∀ w w', AllOnFactor C cap (kG C) w → AllOnFactor C cap (kG C) w' → (R w w' ↔ Contract.PrefersP C w w'))
    {l l' : C.Law} {F F' : Finset W.Being} (hw : RiskyInF C cap (kG C) F (C.welfare l))
    (hw' : RiskyInF C cap (kG C) F' (C.welfare l')) : R (C.welfare l) (C.welfare l') ↔ C.PrefersAPG cap l l' := by
  exact (uniqueF R hrefl htrans h1 h2 hw hw').trans prefersAPG_iff_prefersFL.symm

theorem noMoreNature_of_conductOnly_or_same {l l' : C.Law}
    (h : ∀ b, cap b → ConductOnly C (C.welfare l') b ∨ ∀ s, C.welfare l' s b = C.welfare l s b) :
    C.NoMoreNature cap l l' :=
  Contract.noMoreNature_of_beings fun b hb φ hφ => by
    rcases h b hb with h' | h'
    · exact Contract.beingGap_le_of_natureFree hφ fun s s' hs => h' s s' (Contract.bad_iff_of_conduct hs)
    · exact Contract.beingGap_le_of_same h'

theorem noMoreNature_of_noOwnRiskF {l l' : C.Law} (h : NoOwnRiskF C cap (kG C) (C.welfare l) (C.welfare l')) :
    C.NoMoreNature cap l l' ∧ C.NoMoreNature cap l' l := by
  have hc : ∀ {w : C.State → W.Being → ℝ} {b : W.Being}, OnFactor C (kG C) w b →
      ∀ s s', C.conduct s = C.conduct s' → w s b = w s' b := fun hw s s' hs => hw s s' hs
  constructor
  · exact Contract.noMoreNature_of_beings fun b hb φ hφ => by
      rcases h b hb with e | ⟨_, h2⟩
      · exact Contract.beingGap_le_of_same fun s => (e s).symm
      · exact Contract.beingGap_le_of_natureFree hφ (hc h2)
  · exact Contract.noMoreNature_of_beings fun b hb φ hφ => by
      rcases h b hb with e | ⟨h1, _⟩
      · exact Contract.beingGap_le_of_same e
      · exact Contract.beingGap_le_of_natureFree hφ (hc h1)

theorem superiorFL_of_superior_gap {l l' : C.Law} (h : C.Superior l l') (hg : C.NoMoreNature cap l l') :
    SuperiorFL C cap (kG C) l l' :=
  superiorAPG_iff_superiorFL.1 (Contract.superiorAPG_of_superior_gap h hg)

end CoreAPGBridge
end Lex
