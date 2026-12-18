import Lex.OrdinalSuffering

namespace Lex.CrossingLottery

open Finset Contract MinCascade OrdinalSuffering

section Contract

variable {W : World} {C : Contract W}
variable {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ} {a b : C.Law}

theorem superiorP_asymm {w w' : C.State → W.Being → ℝ} (h : SuperiorP C w w') : ¬ SuperiorP C w' w := by
  rintro ⟨h', -⟩
  obtain ⟨φ, hφ, hlt⟩ := h.2
  obtain ⟨T, h1, h2⟩ := ((h'.apply φ hφ).and hlt).exists
  linarith

theorem neither_of_eq (h : negS C a = negS C b) :
    ¬ SuperiorP C (negS C a) (negS C b) ∧ ¬ SuperiorP C (negS C b) (negS C a) := by
  rw [h]; exact ⟨not_superiorP_self _, not_superiorP_self _⟩

theorem lottery_trichotomy (a b : C.Law) :
    (SuperiorP C (negS C a) (negS C b) ∧ ¬ SuperiorP C (negS C b) (negS C a)) ∨
      (SuperiorP C (negS C b) (negS C a) ∧ ¬ SuperiorP C (negS C a) (negS C b)) ∨
      (¬ SuperiorP C (negS C a) (negS C b) ∧ ¬ SuperiorP C (negS C b) (negS C a)) := by
  by_cases hab : SuperiorP C (negS C a) (negS C b)
  · exact Or.inl ⟨hab, superiorP_asymm hab⟩
  · by_cases hba : SuperiorP C (negS C b) (negS C a)
    · exact Or.inr (Or.inl ⟨hba, hab⟩)
    · exact Or.inr (Or.inr ⟨hab, hba⟩)

theorem plain_lottery (hfa : ∀ x y, C.free a x y) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b) :
    (SuperiorP C (negS C a) (negS C b) → ¬ PrefersP C (C.welfare b) (C.welfare a) →
      ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
        (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {a, b})) ∧
    (SuperiorP C (negS C b) (negS C a) → ¬ PrefersP C (C.welfare a) (C.welfare b) →
      ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b})) ∧
    (¬ SuperiorP C (negS C a) (negS C b) → ¬ SuperiorP C (negS C b) (negS C a) →
      ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
        (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {b})) := by
  have hS : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
  refine ⟨fun hs hx => plain_sup hfa hR hs hx, fun hs hx => ?_, fun h1 h2 => ?_⟩
  · have := plain_sup (C := C) (compt := compt) (lift := lift) (t := t) hfb hR.symm hs hx
    rw [hS]; exact this
  · obtain ⟨e1, e2⟩ := plain_neither (C := C) (compt := compt) (lift := lift) (t := t) hfa hfb hR h1 h2
    obtain ⟨-, e3⟩ := plain_neither (C := C) (compt := compt) (lift := lift) (t := t) hfb hfa hR.symm h2 h1
    exact ⟨e1, e2, fun hb ha => by rw [hS]; exact e3 hb ha⟩

theorem curb_lottery_free {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : lift a p x = b)
    (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b) :
    (SuperiorP C (negS C a) (negS C b) → ¬ PrefersP C (C.welfare b) (C.welfare a) →
      OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
    (¬ SuperiorP C (negS C a) (negS C b) →
      (SuperiorP C (negS C b) (negS C a) → ¬ PrefersP C (C.welfare a) (C.welfare b)) →
      ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b})) := by
  refine ⟨fun hs hnx => curb_protect_conflict_sup hx hl hf hfb hs hnx hu, fun hna hsplit => ?_⟩
  by_cases hba : SuperiorP C (negS C b) (negS C a)
  · exact curb_harm_sup hfb hR hba (hsplit hba)
  · exact curb_neither_free hx hl hf hfb hR hna hba hu

theorem curb_lottery_util (hl : ∀ p x, ¬ C.free a p x → lift a p x ∈ C.feasible → lift a p x = b)
    (hh : ∀ p x, ¬ C.free a p x → ∀ s, C.welfare a s p ≤ C.welfare b s p)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id b < C.value T id a) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b) :
    (SuperiorP C (negS C a) (negS C b) →
      ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
        (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {a, b})) ∧
    (SuperiorP C (negS C b) (negS C a) → ¬ PrefersP C (C.welfare a) (C.welfare b) →
      ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b})) ∧
    (¬ SuperiorP C (negS C a) (negS C b) → ¬ SuperiorP C (negS C b) (negS C a) →
      ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
        (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {b})) :=
  ⟨fun hs => curb_protect_util_sup hl hh hu hR hs, fun hs hnx => curb_harm_sup hfb hR hs hnx,
    fun h1 h2 => curb_neither_util hl hh hu hfb hR h1 h2⟩

theorem curb_freedom_fails (hF : ¬ WeighedFreedomStrict C compt lift a) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b) :
    (SuperiorP C (negS C a) (negS C b) → ¬ PrefersP C (C.welfare b) (C.welfare a) →
      OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
    (¬ SuperiorP C (negS C a) (negS C b) →
      (SuperiorP C (negS C b) (negS C a) → ¬ PrefersP C (C.welfare a) (C.welfare b)) →
      ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b})) := by
  have fb := PairModels.freedom_free compt lift hfb
  have hS : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
  refine ⟨fun hs hnx => PairModels.od_conflict ((PairModels.mem_odTests C).2 (Or.inl rfl))
    ((PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl))) (suff_pass_pref hs.1) (suff_fail_sup hs hnx) fb hF,
    fun hna hsplit => ?_⟩
  by_cases hba : SuperiorP C (negS C b) (negS C a)
  · exact curb_harm_sup hfb hR hba (hsplit hba)
  obtain ⟨sa, sb⟩ := suff_both_of_neither hna hba
  refine ⟨fun hfl => ?_, fun h1 h2 => PairModels.od_conflict
      ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))))
      ((PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl))) h1 h2 fb hF⟩
  have key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt lift t, P a → P b := by
    intro P hP hPa
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact sb
    · exact absurd hPa hF
    · exact hR.1 hPa
    · rcases hfl with h | h
      · exact h
      · exact absurd hPa h
  rw [hS] at key ⊢
  exact PairModels.od_left ⟨key, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)), fb, hF⟩

theorem curb_freedom_passes (hF : WeighedFreedomStrict C compt lift a) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b) :
    (SuperiorP C (negS C a) (negS C b) → ¬ PrefersP C (C.welfare b) (C.welfare a) →
      ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
        (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {a, b})) ∧
    (SuperiorP C (negS C b) (negS C a) → ¬ PrefersP C (C.welfare a) (C.welfare b) →
      ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b})) ∧
    (¬ SuperiorP C (negS C a) (negS C b) → ¬ SuperiorP C (negS C b) (negS C a) →
      ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
        (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {b})) := by
  have fb := PairModels.freedom_free compt lift hfb
  have hS : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
  refine ⟨fun hs hnx => ?_, fun hs hnx => curb_harm_sup hfb hR hs hnx, fun hab hba => ?_⟩
  · have sa : SufferingTest C id {a, b} a := suff_pass_pref hs.1
    have sb : ¬ SufferingTest C id {a, b} b := suff_fail_sup hs hnx
    refine ⟨fun hfl => PairModels.od_left ⟨fun P hP hPb => ?_, _, (PairModels.mem_odTests C).2 (Or.inl rfl), sa, sb⟩,
      fun h1 h2 => PairModels.od_conflict ((PairModels.mem_odTests C).2 (Or.inl rfl))
        ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl)))) sa sb h1 h2⟩
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact absurd hPb sb
    · exact hF
    · exact hR.2 hPb
    · rcases hfl with h | h
      · exact h
      · exact absurd hPb h
  · obtain ⟨sa, sb⟩ := suff_both_of_neither hab hba
    refine ⟨fun hfl => PairModels.od_tie fun P hP => ?_, fun h1 h2 => PairModels.od_left ⟨fun P hP hPb => ?_,
      Floor C t, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, h2⟩, fun h1 h2 => ?_⟩
    · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      · exact iff_of_true sa sb
      · exact iff_of_true hF fb
      · exact hR
      · exact hfl
    · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      · exact sa
      · exact hF
      · exact hR.2 hPb
      · exact h1
    · have key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt lift t, P a → P b := by
        intro P hP hPa
        rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
        · exact sb
        · exact fb
        · exact hR.1 hPa
        · exact absurd hPa h2
      rw [hS] at key ⊢
      exact PairModels.od_left ⟨key, Floor C t, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, h2⟩

theorem idle_plain (sa : SufferingTest C id {a, b} a) (sb : SufferingTest C id {a, b} b)
    (hfa : ∀ x y, C.free a x y) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b) :
    ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
      (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {b}) := by
  have fa := PairModels.freedom_free compt lift hfa
  have fb := PairModels.freedom_free compt lift hfb
  have hS : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
  refine ⟨fun hfl => PairModels.od_tie fun P hP => ?_, fun h1 h2 => PairModels.od_left ⟨fun P hP hPb => ?_,
    Floor C t, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, h2⟩, fun h1 h2 => ?_⟩
  · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact iff_of_true sa sb
    · exact iff_of_true fa fb
    · exact hR
    · exact hfl
  · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact sa
    · exact fa
    · exact hR.2 hPb
    · exact h1
  · have key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt lift t, P a → P b := by
      intro P hP hPa
      rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      · exact sb
      · exact fb
      · exact hR.1 hPa
      · exact absurd hPa h2
    rw [hS] at key ⊢
    exact PairModels.od_left ⟨key, Floor C t, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, h2⟩

theorem idle_curb (sa : SufferingTest C id {a, b} a) (sb : SufferingTest C id {a, b} b)
    (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b) :
    (¬ WeighedFreedomStrict C compt lift a →
      ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b})) ∧
    (WeighedFreedomStrict C compt lift a →
      ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
        (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {b})) := by
  have fb := PairModels.freedom_free compt lift hfb
  have hS : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
  refine ⟨fun hF => ⟨fun hfl => ?_, fun h1 h2 => PairModels.od_conflict
      ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))))
      ((PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl))) h1 h2 fb hF⟩, fun hF => ?_⟩
  · have key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt lift t, P a → P b := by
      intro P hP hPa
      rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      · exact sb
      · exact absurd hPa hF
      · exact hR.1 hPa
      · rcases hfl with h | h
        · exact h
        · exact absurd hPa h
    rw [hS] at key ⊢
    exact PairModels.od_left ⟨key, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)), fb, hF⟩
  · refine ⟨fun hfl => PairModels.od_tie fun P hP => ?_, fun h1 h2 => PairModels.od_left ⟨fun P hP hPb => ?_,
      Floor C t, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, h2⟩, fun h1 h2 => ?_⟩
    · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      · exact iff_of_true sa sb
      · exact iff_of_true hF fb
      · exact hR
      · exact hfl
    · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      · exact sa
      · exact hF
      · exact hR.2 hPb
      · exact h1
    · have key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt lift t, P a → P b := by
        intro P hP hPa
        rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
        · exact sb
        · exact fb
        · exact hR.1 hPa
        · exact absurd hPa h2
      rw [hS] at key ⊢
      exact PairModels.od_left ⟨key, Floor C t, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, h2⟩

end Contract

section Examples

noncomputable def half : Fin 2 → ℝ := fun _ => 1 / 2

def xSpread : Fin 2 → ℝ := ![0, -2]

def xEven : Fin 2 → ℝ := ![-1, -1]

def xWide : Fin 2 → ℝ := ![0, -3]

def xEven2 : Fin 2 → ℝ := ![-2, -2]

theorem shortfall_two (x : Fin 2 → ℝ) (k : ℝ) :
    shortfall Finset.univ half x k = (max (k - x 0) 0 + max (k - x 1) 0) / 2 := by
  simp only [shortfall, half, Fin.sum_univ_two]
  ring

theorem crossing_superior_example :
    (xEven 0 < xSpread 0 ∧ xSpread 1 < xEven 1) ∧
      (∀ k, shortfall Finset.univ half xEven k ≤ shortfall Finset.univ half xSpread k) ∧
      shortfall Finset.univ half xEven (-1) < shortfall Finset.univ half xSpread (-1) := by
  refine ⟨⟨by norm_num [xEven, xSpread], by norm_num [xEven, xSpread]⟩, fun k => ?_, ?_⟩
  · rw [shortfall_two, shortfall_two]
    simp only [xEven, xSpread, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases le_total k (-2) with h | h
    · rw [max_eq_right (by linarith : k - -1 ≤ 0), max_eq_right (by linarith : k - 0 ≤ 0),
        max_eq_right (by linarith : k - -2 ≤ 0)]
    rcases le_total k 0 with h' | h'
    · rw [max_eq_right (by linarith : k - 0 ≤ 0), max_eq_left (by linarith : 0 ≤ k - -2)]
      have : max (k - -1) 0 ≤ (k + 2) / 2 := max_le (by linarith) (by linarith)
      linarith
    · rw [max_eq_left (by linarith : 0 ≤ k - -1), max_eq_left (by linarith : 0 ≤ k - 0),
        max_eq_left (by linarith : 0 ≤ k - -2)]
      linarith
  · rw [shortfall_two, shortfall_two]
    norm_num [xEven, xSpread]

theorem crossing_neither_example :
    (xEven2 0 < xWide 0 ∧ xWide 1 < xEven2 1) ∧
      shortfall Finset.univ half xWide 0 < shortfall Finset.univ half xEven2 0 ∧
      shortfall Finset.univ half xEven2 (-2) < shortfall Finset.univ half xWide (-2) := by
  refine ⟨⟨by norm_num [xEven2, xWide], by norm_num [xEven2, xWide]⟩, ?_, ?_⟩ <;>
  · rw [shortfall_two, shortfall_two]
    norm_num [xEven2, xWide]

end Examples

end Lex.CrossingLottery
