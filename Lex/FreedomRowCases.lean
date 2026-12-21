import Lex.OrdinalSuffering

namespace Lex.FreedomRowCases

open Contract MinCascade OrdinalSuffering

variable {W : World} {C : Contract W}
variable {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ} {a b : C.Law}

theorem freedom_row_cases {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : lift a p x = b)
    (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b) (hfl : Floor C t a → Floor C t b) :
    (¬ (SuperiorP C (negS C a) (negS C b) ∧ ¬ PrefersP C (C.welfare b) (C.welfare a)) →
        OrderOfDecision C id {a, b} compt lift t = {b}) ∧
      (SuperiorP C (negS C a) (negS C b) → ¬ PrefersP C (C.welfare b) (C.welfare a) →
        OrderOfDecision C id {a, b} compt lift t = {a, b}) := by
  refine ⟨fun hn => ?_, fun hS hnx => curb_protect_conflict_sup hx hl hf hfb hS hnx hu⟩

  have sb : SufferingTest C id {a, b} b := by
    intro l' hl' hsup
    rcases hl' with rfl | hl'
    · by_contra hne
      exact hn ⟨hsup, hne⟩
    · rw [Set.mem_singleton_iff.1 hl'] at hsup
      exact absurd hsup (not_superiorP_self _)
  have fb := PairModels.freedom_free compt lift hfb
  have fa : ¬ WeighedFreedomStrict C compt lift a := PairModels.freedom_fail hx hl hf hu
  have hS : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
  have key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt lift t, P a → P b := by
    intro P hP hPa
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact sb
    · exact fb
    · exact hR.1 hPa
    · exact hfl hPa
  rw [hS] at key ⊢
  exact PairModels.od_left ⟨key, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)), fb, fa⟩

theorem freedom_row_same {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : lift a p x = b)
    (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hw : C.welfare a = C.welfare b) (hs : negS C a = negS C b) :
    OrderOfDecision C id {a, b} compt lift t = {b} := by
  have hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b :=
    Filter.Eventually.of_forall fun T => by
      rw [PairModels.value_eq_valueP, PairModels.value_eq_valueP, hw]
  refine (freedom_row_cases hx hl hf hfb hR hu ?_).1 ?_
  · intro h; unfold Floor at h ⊢; simpa [hw] using h
  · rintro ⟨hsup, -⟩
    rw [hs] at hsup
    exact not_superiorP_self _ hsup

end Lex.FreedomRowCases
