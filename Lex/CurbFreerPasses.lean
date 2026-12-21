import Lex.PlainIndifferent

namespace Lex.OrdinalSuffering

open Contract MinCascade

variable {W : World} {C : Contract W}
variable {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ} {a b : C.Law}

theorem curb_of_free_pass {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : lift a p x = b)
    (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (sb : SufferingTest C id {a, b} b)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b) :
    ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b}) := by
  have fa : ¬ WeighedFreedomStrict C compt lift a := PairModels.freedom_fail hx hl hf hu
  have fb := PairModels.freedom_free compt lift hfb
  have hS' : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
  refine ⟨fun hfl => ?_, fun h1 h2 => PairModels.od_conflict
      ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))))
      ((PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl))) h1 h2 fb fa⟩
  have key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt lift t, P a → P b := by
    intro P hP hPa
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact sb
    · exact absurd hPa fa
    · exact hR.1 hPa
    · rcases hfl with h | h
      · exact h
      · exact absurd hPa h
  rw [hS'] at key ⊢
  exact PairModels.od_left ⟨key, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)), fb, fa⟩

theorem curb_harm_free {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : lift a p x = b)
    (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hS : SuperiorP C (negS C b) (negS C a))
    (hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b) :
    ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b}) := by
  have sb : SufferingTest C id {a, b} b := by rw [Set.pair_comm]; exact suff_pass_pref hS.1
  exact curb_of_free_pass hx hl hf hfb hR sb hu

theorem curb_free_preferred {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : lift a p x = b)
    (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hba : PrefersP C (C.welfare b) (C.welfare a)) :
    ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b}) := by
  have sb : SufferingTest C id {a, b} b := by rw [Set.pair_comm]; exact suff_pass_excused hba
  have hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b := hba.mono fun _ h => h id chooser_id
  exact curb_of_free_pass hx hl hf hfb hR sb hu

end Lex.OrdinalSuffering
