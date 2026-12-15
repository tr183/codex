import Lex.CoreAPGBridge

open Finset Filter

namespace Lex
namespace Contract

open Classical

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem prefersAPG_of_prefers_gap {l l' : C.Law} (h : C.Prefers l l') (hg : C.NoMoreNature cap l l') :
    C.PrefersAPG cap l l' :=
  (h.and hg).mono fun T hT ψ hψ => by
    have := hT.1 ψ hψ; have := hT.2 ψ hψ; unfold natureGap at *; linarith

theorem prefers_of_prefersAPG_gap {l l' : C.Law} (h : C.PrefersAPG cap l l') (hg : C.NoMoreNature cap l' l) :
    C.Prefers l l' :=
  (h.and hg).mono fun T hT ψ hψ => by
    have := hT.1 ψ hψ; have := hT.2 ψ hψ; unfold natureGap at *; linarith

theorem not_prefersAPG_of_not_prefers_gap {l l' : C.Law} (h : ¬ C.Prefers l l') (hg : C.NoMoreNature cap l' l) :
    ¬ C.PrefersAPG cap l l' :=
  fun hp => h (prefers_of_prefersAPG_gap hp hg)

theorem not_superiorAPG_of_not_superior_gap {l l' : C.Law} (h : ¬ C.Superior l l') (hg : C.NoMoreNature cap l' l) :
    ¬ C.SuperiorAPG cap l l' :=
  fun hs => h (superior_of_superiorAPG_gap hs hg)

theorem not_justifiedAPG_of_not_justified_gap {l : C.Law} (hl : l ∈ C.feasible) (h : ¬ C.Justified l)
    (hg : ∀ l' ∈ C.feasible, C.NoMoreNature cap l' l) : ¬ C.JustifiedAPG cap l := by
  intro hj
  apply h
  refine ⟨hl, fun l' hl' hs => hj.2 l' hl' (superiorAPG_of_superior_gap hs (hg l' hl'))⟩

theorem justified_of_justifiedAPG_gap {l : C.Law} (h : C.JustifiedAPG cap l)
    (hg : ∀ l' ∈ C.feasible, C.NoMoreNature cap l' l) : C.Justified l :=
  ⟨h.1, fun l' hl' hs => h.2 l' hl' (superiorAPG_of_superior_gap hs (hg l' hl'))⟩

theorem superiorAPG_iff_of_gap {l l' : C.Law} (hg : C.NoMoreNature cap l l') (hg' : C.NoMoreNature cap l' l) :
    C.SuperiorAPG cap l l' ↔ C.Superior l l' :=
  ⟨fun h => superior_of_superiorAPG_gap h hg', fun h => superiorAPG_of_superior_gap h hg⟩

theorem prefersAPG_iff_of_gap {l l' : C.Law} (hg : C.NoMoreNature cap l l') (hg' : C.NoMoreNature cap l' l) :
    C.PrefersAPG cap l l' ↔ C.Prefers l l' :=
  ⟨fun h => prefers_of_prefersAPG_gap h hg', fun h => prefersAPG_of_prefers_gap h hg⟩

theorem justifiedAPG_iff_of_gap {l : C.Law} (hg : ∀ l' ∈ C.feasible, C.NoMoreNature cap l l')
    (hg' : ∀ l' ∈ C.feasible, C.NoMoreNature cap l' l) : C.JustifiedAPG cap l ↔ C.Justified l :=
  ⟨fun h => justified_of_justifiedAPG_gap h hg', fun h => justifiedAPG_of_justified_gap h hg⟩

theorem superiorAPG_iff_of_superior_iff_gap {l l' : C.Law} {P : Prop} (h : C.Superior l l' ↔ P)
    (hg : C.NoMoreNature cap l l') (hg' : C.NoMoreNature cap l' l) : C.SuperiorAPG cap l l' ↔ P :=
  (superiorAPG_iff_of_gap hg hg').trans h

theorem prefersAPG_iff_of_prefers_iff_gap {l l' : C.Law} {P : Prop} (h : C.Prefers l l' ↔ P)
    (hg : C.NoMoreNature cap l l') (hg' : C.NoMoreNature cap l' l) : C.PrefersAPG cap l l' ↔ P :=
  (prefersAPG_iff_of_gap hg hg').trans h

theorem justifiedAPG_iff_of_justified_iff_gap {l : C.Law} {P : Prop} (h : C.Justified l ↔ P)
    (hg : ∀ l' ∈ C.feasible, C.NoMoreNature cap l l') (hg' : ∀ l' ∈ C.feasible, C.NoMoreNature cap l' l) :
    C.JustifiedAPG cap l ↔ P :=
  (justifiedAPG_iff_of_gap hg hg').trans h

end Contract

namespace CoreAPGGap

open Classical HybridRisk APCommonFactor CoreAPGBridge

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem prefersFL_of_prefers_gap {l l' : C.Law} (h : C.Prefers l l') (hg : C.NoMoreNature cap l l') :
    PrefersFL C cap (kG C) l l' :=
  prefersAPG_iff_prefersFL.1 (Contract.prefersAPG_of_prefers_gap h hg)

theorem not_superiorFL_of_not_superior_gap {l l' : C.Law} (h : ¬ C.Superior l l') (hg : C.NoMoreNature cap l' l) :
    ¬ SuperiorFL C cap (kG C) l l' :=
  fun hs => Contract.not_superiorAPG_of_not_superior_gap h hg (superiorAPG_iff_superiorFL.2 hs)

theorem justifiedF_of_justified_gap {l : C.Law} (h : C.Justified l)
    (hg : ∀ l' ∈ C.feasible, C.NoMoreNature cap l l') : JustifiedF C cap (kG C) l :=
  justifiedAPG_iff_justifiedF.1 (Contract.justifiedAPG_of_justified_gap h hg)

theorem justifiedWithinG_of_justifiedWithin_gap {S : Set C.Law} {l : C.Law} (h : C.JustifiedWithin S l)
    (hg : ∀ l' ∈ C.feasible, l' ∈ S → C.NoMoreNature cap l l') : APGRowsII.JustifiedWithinG C cap S l :=
  ⟨h.1, h.2.1, fun l' hl' hS hs =>
    h.2.2 l' hl' hS (Contract.superior_of_superiorAPG_gap (superiorAPG_iff_superiorFL.2 hs) (hg l' hl' hS))⟩

theorem justifiedWithin_of_justifiedWithinG_gap {S : Set C.Law} {l : C.Law} (h : APGRowsII.JustifiedWithinG C cap S l)
    (hg : ∀ l' ∈ C.feasible, l' ∈ S → C.NoMoreNature cap l' l) : C.JustifiedWithin S l :=
  ⟨h.1, h.2.1, fun l' hl' hS hs =>
    h.2.2 l' hl' hS (superiorAPG_iff_superiorFL.1 (Contract.superiorAPG_of_superior_gap hs (hg l' hl' hS)))⟩

end CoreAPGGap
end Lex
