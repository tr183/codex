import Lex.Axioms

namespace Lex
namespace Clauses
namespace Qual

open Contract

variable {W : World} {C : Contract W}

theorem within_pair_iff {a b l : C.Law} (ha : a ∈ C.feasible) (hb : b ∈ C.feasible) (h : C.Superior a b)
    (hl : l = a ∨ l = b) : C.JustifiedWithin {a, b} l ↔ l = a := by
  constructor
  · intro hw
    rcases hl with rfl | rfl
    · rfl
    · exact absurd h (hw.2.2 a ha (Set.mem_insert _ _))
  · rintro rfl
    refine ⟨ha, Set.mem_insert _ _, fun l' _ hl' hs => ?_⟩
    rcases hl' with rfl | hl'
    · exact superior_irrefl _ hs
    · rw [Set.mem_singleton_iff] at hl'
      subst hl'
      exact superior_asymm h hs

theorem feature_iff_within {F : C.Law → Prop} {a b l : C.Law} (ha : a ∈ C.feasible) (hb : b ∈ C.feasible)
    (h : C.Superior a b) (hFa : F a) (hFb : ¬ F b) (hl : l = a ∨ l = b) :
    F l ↔ C.JustifiedWithin {a, b} l := by
  rw [within_pair_iff ha hb h hl]
  rcases hl with rfl | rfl
  · exact ⟨fun _ => rfl, fun _ => hFa⟩
  · exact ⟨fun hF => absurd hF hFb, fun e => e ▸ hFa⟩

theorem nofeature_iff_within {F : C.Law → Prop} {a b l : C.Law} (ha : a ∈ C.feasible) (hb : b ∈ C.feasible)
    (h : C.Superior a b) (hFa : ¬ F a) (hFb : F b) (hl : l = a ∨ l = b) :
    ¬ F l ↔ C.JustifiedWithin {a, b} l :=
  feature_iff_within (F := fun k => ¬ F k) ha hb h hFa (not_not.2 hFb) hl

theorem within_family_iff {ι : Type*} (L : ι → C.Law) {i₀ : ι} (hf : ∀ i, L i ∈ C.feasible)
    (h : ∀ i, i ≠ i₀ → C.Superior (L i₀) (L i)) (i : ι) :
    C.JustifiedWithin (Set.range L) (L i) ↔ i = i₀ := by
  constructor
  · intro hw
    by_contra hne
    exact hw.2.2 (L i₀) (hf i₀) ⟨i₀, rfl⟩ (h i hne)
  · rintro rfl
    refine ⟨hf i, ⟨i, rfl⟩, ?_⟩
    rintro l' - ⟨j, rfl⟩ hs
    by_cases hj : j = i
    · subst hj
      exact superior_irrefl _ hs
    · exact superior_asymm (h j hj) hs

theorem kept_of_prefers {ι : Type*} (L : ι → C.Law) {i₀ : ι} (hf : L i₀ ∈ C.feasible)
    (h : ∀ i, C.Prefers (L i₀) (L i)) : C.JustifiedWithin (Set.range L) (L i₀) := by
  refine ⟨hf, ⟨i₀, rfl⟩, ?_⟩
  rintro l' - ⟨j, rfl⟩ hs
  exact not_prefers_of_superior hs (h j)

theorem within_iff_justified {S : Set C.Law} (hS : C.feasible ⊆ S) {l : C.Law} :
    C.JustifiedWithin S l ↔ C.Justified l ∧ l ∈ S :=
  ⟨fun h => ⟨⟨h.1, fun l' hl' => h.2.2 l' hl' (hS hl')⟩, h.2.1⟩,
    fun h => ⟨h.1.1, h.2, fun l' hl' _ => h.1.2 l' hl'⟩⟩

end Qual
end Clauses
end Lex
