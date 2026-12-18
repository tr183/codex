import Lex.CrossingLottery
import Lex.GeneralTheorems

namespace Lex.NoSplit

open Contract MinCascade OrdinalSuffering

variable {W : World} {C : Contract W}
variable {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ} {a b : C.Law}

theorem prefersP_welfare_iff : PrefersP C (C.welfare a) (C.welfare b) ↔ C.Prefers a b := Iff.rfl

theorem not_superior_of_prefers (h : C.Prefers a b) : ¬ C.Superior b a := by
  rintro ⟨-, φ, hφ, hlt⟩
  obtain ⟨T, h1, h2⟩ := ((h.apply φ hφ).and hlt).exists
  linarith

theorem superior_alone (hfeas : C.feasible = {a, b}) (h : C.Superior a b) :
    C.Justified a ∧ ¬ C.Justified b := by
  obtain ⟨h1, h2⟩ := General.justified_iff_of_eq_pair (C := C) hfeas
  exact ⟨h1.2 (not_superior_of_prefers h.1), fun hj => h2.1 hj h⟩

theorem both_justified (hfeas : C.feasible = {a, b}) (h : C.Prefers a b) (hn : ¬ C.Superior a b) :
    C.Justified a ∧ C.Justified b := by
  obtain ⟨h1, h2⟩ := General.justified_iff_of_eq_pair (C := C) hfeas
  exact ⟨h1.2 (not_superior_of_prefers h), h2.2 hn⟩

theorem both_justified_of_indiff (hfeas : C.feasible = {a, b}) (hab : C.Prefers a b) (hba : C.Prefers b a) :
    C.Justified a ∧ C.Justified b :=
  both_justified hfeas hab (not_superior_of_prefers hba)

theorem od_singleton (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) (a : C.Law) :
    OrderOfDecision C A {a} compt lift t = {a} := by
  unfold OrderOfDecision
  ext l
  simp only [undom, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · exact fun h => h.1
  · rintro rfl
    refine ⟨rfl, fun c hc => ?_⟩
    rw [hc]
    rintro ⟨-, P, -, hP, hn⟩
    exact hn hP

theorem kept_of_superior (hfeas : C.feasible = {a, b}) (h : C.Superior a b)
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) :
    {l | C.Justified l} = {a} ∧ OrderOfDecision C A {a} compt lift t = {a} := by
  obtain ⟨ja, jb⟩ := superior_alone hfeas h
  refine ⟨?_, od_singleton A compt lift t a⟩
  ext l
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hl
    have hm : l ∈ C.feasible := hl.1
    rw [hfeas] at hm
    rcases hm with rfl | hm
    · rfl
    · rw [Set.mem_singleton_iff.1 hm] at hl; exact absurd hl jb
  · rintro rfl; exact ja

theorem suff_pass_of_prefers (h : C.Prefers a b) : SufferingTest C id {a, b} a := by
  intro l' hl' _
  rcases hl' with rfl | hl'
  · exact Filter.Eventually.of_forall fun T φ _ => le_refl _
  · rw [Set.mem_singleton_iff.1 hl']; exact h

theorem step1_idle (h : C.Prefers a b) (hc : ¬ SuperiorP C (negS C a) (negS C b) ∨ C.Prefers b a) :
    SufferingTest C id {a, b} a ∧ SufferingTest C id {a, b} b := by
  refine ⟨suff_pass_of_prefers h, ?_⟩
  rw [Set.pair_comm]
  rcases hc with hc | hc
  · exact suff_pass_not hc
  · exact suff_pass_of_prefers hc

theorem other_fails (hS : SuperiorP C (negS C a) (negS C b)) (hx : ¬ C.Prefers b a) :
    ¬ SufferingTest C id {a, b} b :=
  suff_fail_sup hS hx

theorem nosplit_plain (hfeas : C.feasible = {a, b}) (h : C.Prefers a b) (hfa : ∀ x y, C.free a x y)
    (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b) :
    (C.Superior a b → {l | C.Justified l} = {a} ∧ OrderOfDecision C id {a} compt lift t = {a}) ∧
    (¬ C.Superior a b → C.Justified a ∧ C.Justified b ∧
      ((¬ SuperiorP C (negS C a) (negS C b) ∨ C.Prefers b a) →
        ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
          (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
          (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {b})) ∧
      (SuperiorP C (negS C a) (negS C b) → ¬ C.Prefers b a →
        ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
          (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {a, b}))) := by
  refine ⟨fun hs => kept_of_superior hfeas hs id, fun hn => ?_⟩
  obtain ⟨ja, jb⟩ := both_justified hfeas h hn
  refine ⟨ja, jb, fun hc => ?_, fun hS hx => plain_sup hfa hR hS hx⟩
  obtain ⟨sa, sb⟩ := step1_idle h hc
  exact CrossingLottery.idle_plain sa sb hfa hfb hR

theorem nosplit_curb_left (hfeas : C.feasible = {a, b}) (h : C.Prefers a b) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b) :
    (C.Superior a b → {l | C.Justified l} = {a} ∧ OrderOfDecision C id {a} compt lift t = {a}) ∧
    (¬ C.Superior a b → C.Justified a ∧ C.Justified b ∧
      ((¬ SuperiorP C (negS C a) (negS C b) ∨ C.Prefers b a) →
        (¬ WeighedFreedomStrict C compt lift a →
          ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
            (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b})) ∧
        (WeighedFreedomStrict C compt lift a →
          ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
            (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
            (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {b})))) := by
  refine ⟨fun hs => kept_of_superior hfeas hs id, fun hn => ?_⟩
  obtain ⟨ja, jb⟩ := both_justified hfeas h hn
  refine ⟨ja, jb, fun hc => ?_⟩
  obtain ⟨sa, sb⟩ := step1_idle h hc
  exact CrossingLottery.idle_curb sa sb hfb hR

theorem nosplit_curb_right (hfeas : C.feasible = {a, b}) (h : C.Prefers b a) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b) :
    (C.Superior b a → {l | C.Justified l} = {b} ∧ OrderOfDecision C id {b} compt lift t = {b}) ∧
    (¬ C.Superior b a → C.Justified a ∧ C.Justified b ∧
      ((¬ SuperiorP C (negS C b) (negS C a) ∨ C.Prefers a b) →
        (¬ WeighedFreedomStrict C compt lift a →
          ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
            (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b})) ∧
        (WeighedFreedomStrict C compt lift a →
          ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
            (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
            (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {b})))) := by
  have hfeas' : C.feasible = {b, a} := by rw [hfeas, Set.pair_comm]
  refine ⟨fun hs => kept_of_superior hfeas' hs id, fun hn => ?_⟩
  obtain ⟨jb, ja⟩ := both_justified hfeas' h hn
  refine ⟨ja, jb, fun hc => ?_⟩
  obtain ⟨sb, sa⟩ := step1_idle h hc
  rw [Set.pair_comm] at sa sb
  exact CrossingLottery.idle_curb sa sb hfb hR

end Lex.NoSplit
