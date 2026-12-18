import Lex.OrdinalSuffering

namespace Lex.CrossingDeprivation

open Contract MinCascade

variable {W : World} {C : Contract W}

theorem superiorP_trans {w₁ w₂ w₃ : C.State → W.Being → ℝ} (h₁₂ : SuperiorP C w₁ w₂) (h₂₃ : SuperiorP C w₂ w₃) :
    SuperiorP C w₁ w₃ := by
  refine ⟨(h₁₂.1.and h₂₃.1).mono fun T hT φ hφ => (hT.2 φ hφ).trans (hT.1 φ hφ), ?_⟩
  obtain ⟨φ, hφ, hlt⟩ := h₁₂.2
  exact ⟨φ, hφ, (hlt.and (h₂₃.1.apply φ hφ)).mono fun T hT => lt_of_le_of_lt hT.2 hT.1⟩

theorem exists_suff_pass (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) {S : Set C.Law} (hS : S.Finite)
    (hne : S.Nonempty) : ∃ m ∈ S, SufferingTest C A S m := by
  have : Finite S := hS.to_subtype
  let r : S → S → Prop := fun x y => SuperiorP C (A (negS C x.1)) (A (negS C y.1))
  have : IsTrans S r := ⟨fun _ _ _ h₁ h₂ => superiorP_trans h₁ h₂⟩
  have : Std.Irrefl r := ⟨fun x => OrdinalSuffering.not_superiorP_self (C := C) _⟩
  have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨m, -, hm⟩ := wf.has_min Set.univ ⟨⟨x₀, hx₀⟩, Set.mem_univ _⟩
  refine ⟨m.1, m.2, fun l' hl' hsup => absurd hsup ?_⟩
  exact hm ⟨l', hl'⟩ (Set.mem_univ _)

section Menu

variable {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law}
  {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ}

theorem menu_plain_iff (hfree : ∀ l ∈ S, ∀ x y, C.free l x y)
    (hR : ∀ a ∈ S, ∀ b ∈ S, (RightsTest C a ↔ RightsTest C b)) (l : C.Law) :
    l ∈ OrderOfDecision C A S compt lift t ↔
      l ∈ S ∧ ((SufferingTest C A S l ∧ Floor C t l) ∨
        ((¬ ∃ m ∈ S, SufferingTest C A S m ∧ Floor C t m) ∧
          (SufferingTest C A S l ∨ Floor C t l ∨ ¬ ∃ m ∈ S, SufferingTest C A S m ∨ Floor C t m))) := by
  rw [MenuModels.od_eq_of_results (SufferingTest C A S) (fun _ => True) (RightsTest C) (Floor C t)
    (fun _ _ => Iff.rfl) (fun l hl => iff_true_intro (PairModels.freedom_free compt lift (hfree l hl)))
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)]
  simp only [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  set s := SufferingTest C A S
  set fl := Floor C t
  constructor
  · rintro ⟨hl, hn⟩
    refine ⟨hl, ?_⟩
    by_cases hb : s l ∧ fl l
    · exact Or.inl hb
    · right
      refine ⟨?_, ?_⟩
      · rintro ⟨m, hm, hsm, hfm⟩
        refine hn m hm ⟨⟨fun _ => hsm, fun _ => trivial, (hR l hl m hm).1, fun _ => hfm⟩, ?_⟩
        by_cases hsl : s l
        · exact Or.inr (Or.inr (Or.inr ⟨hfm, fun h => hb ⟨hsl, h⟩⟩))
        · exact Or.inl ⟨hsm, hsl⟩
      · by_contra hc
        have hsl : ¬ s l := fun h => hc (Or.inl h)
        have hfl : ¬ fl l := fun h => hc (Or.inr (Or.inl h))
        obtain ⟨m, hm, hm'⟩ := not_not.1 fun h => hc (Or.inr (Or.inr h))
        refine hn m hm ⟨⟨fun h => absurd h hsl, fun _ => trivial, (hR l hl m hm).1, fun h => absurd h hfl⟩, ?_⟩
        rcases hm' with h | h
        · exact Or.inl ⟨h, hsl⟩
        · exact Or.inr (Or.inr (Or.inr ⟨h, hfl⟩))
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun m hm hout => ?_⟩
    obtain ⟨⟨hs, -, -, hf⟩, hstr⟩ := hout
    have hr : ¬ (RightsTest C m ∧ ¬ RightsTest C l) := fun ⟨h1, h2⟩ => h2 ((hR l hl m hm).2 h1)
    have hfr : ¬ (True ∧ ¬ True) := fun ⟨_, h2⟩ => h2 trivial
    rcases h with ⟨hsl, hfl⟩ | ⟨hno, hor⟩
    · rcases hstr with ⟨-, h⟩ | h | h | ⟨-, h⟩
      · exact h hsl
      · exact hfr h
      · exact hr h
      · exact h hfl
    · rcases hor with hsl | hfl | hnone
      · rcases hstr with ⟨-, h⟩ | h | h | ⟨hfm, -⟩
        · exact h hsl
        · exact hfr h
        · exact hr h
        · exact hno ⟨m, hm, hs hsl, hfm⟩
      · rcases hstr with ⟨hsm, -⟩ | h | h | ⟨-, h⟩
        · exact hno ⟨m, hm, hsm, hf hfl⟩
        · exact hfr h
        · exact hr h
        · exact h hfl
      · rcases hstr with ⟨hsm, -⟩ | h | h | ⟨hfm, -⟩
        · exact hnone ⟨m, hm, Or.inl hsm⟩
        · exact hfr h
        · exact hr h
        · exact hnone ⟨m, hm, Or.inr hfm⟩

theorem menu_plain_finite (hS : S.Finite) (hne : S.Nonempty) (hfree : ∀ l ∈ S, ∀ x y, C.free l x y)
    (hR : ∀ a ∈ S, ∀ b ∈ S, (RightsTest C a ↔ RightsTest C b)) :
    ((∃ m ∈ S, SufferingTest C A S m ∧ Floor C t m) →
        OrderOfDecision C A S compt lift t = {l | l ∈ S ∧ SufferingTest C A S l ∧ Floor C t l}) ∧
      ((¬ ∃ m ∈ S, SufferingTest C A S m ∧ Floor C t m) →
        OrderOfDecision C A S compt lift t = {l | l ∈ S ∧ (SufferingTest C A S l ∨ Floor C t l)}) := by
  obtain ⟨m₀, hm₀, hs₀⟩ := exists_suff_pass A hS hne
  have hsome : ∃ m ∈ S, SufferingTest C A S m ∨ Floor C t m := ⟨m₀, hm₀, Or.inl hs₀⟩
  refine ⟨fun htop => ?_, fun hno => ?_⟩
  · ext l
    rw [menu_plain_iff hfree hR l]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hl, h | ⟨h, -⟩⟩
      · exact ⟨hl, h⟩
      · exact absurd htop h
    · rintro ⟨hl, h⟩
      exact ⟨hl, Or.inl h⟩
  · ext l
    rw [menu_plain_iff hfree hR l]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hl, h | ⟨-, h | h | h⟩⟩
      · exact ⟨hl, Or.inl h.1⟩
      · exact ⟨hl, Or.inl h⟩
      · exact ⟨hl, Or.inr h⟩
      · exact absurd hsome h
    · rintro ⟨hl, h⟩
      refine ⟨hl, Or.inr ⟨hno, ?_⟩⟩
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

end Menu

section Pair

variable {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ} {a b : C.Law}

private theorem odt_suff : SufferingTest C id {a, b} ∈ odTests C id ({a, b} : Set C.Law) compt lift t :=
  (PairModels.mem_odTests C).2 (Or.inl rfl)

private theorem odt_free : WeighedFreedomStrict C compt lift ∈ odTests C id ({a, b} : Set C.Law) compt lift t :=
  (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl))

private theorem odt_floor : Floor C t ∈ odTests C id ({a, b} : Set C.Law) compt lift t :=
  (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl)))

private theorem od_right {P₀ : C.Law → Prop} (hP₀ : P₀ ∈ odTests C id ({a, b} : Set C.Law) compt lift t)
    (hb : P₀ b) (ha : ¬ P₀ a) (key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt lift t, P a → P b) :
    OrderOfDecision C id {a, b} compt lift t = {b} := by
  have hS : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
  rw [hS] at key hP₀ ⊢
  exact PairModels.od_left ⟨key, P₀, hP₀, hb, ha⟩

theorem cross_a_sup_pass (hR : RightsTest C a ↔ RightsTest C b)
    (hS : SuperiorP C (negS C a) (negS C b)) (hx : ¬ PrefersP C (C.welfare b) (C.welfare a))
    (hF : WeighedFreedomStrict C compt lift a) :
    ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
      (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {a, b}) := by
  have sa : SufferingTest C id {a, b} a := OrdinalSuffering.suff_pass_pref hS.1
  have sb : ¬ SufferingTest C id {a, b} b := OrdinalSuffering.suff_fail_sup hS hx
  refine ⟨fun hfl => PairModels.od_left ⟨fun P hP hPb => ?_, _, odt_suff, sa, sb⟩,
    fun h1 h2 => PairModels.od_conflict odt_suff odt_floor sa sb h1 h2⟩
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact absurd hPb sb
  · exact hF
  · exact hR.2 hPb
  · rcases hfl with h | h
    · exact h
    · exact absurd hPb h

theorem cross_a_sup_fail (hFb : WeighedFreedomStrict C compt lift b)
    (hS : SuperiorP C (negS C a) (negS C b)) (hx : ¬ PrefersP C (C.welfare b) (C.welfare a))
    (hF : ¬ WeighedFreedomStrict C compt lift a) :
    OrderOfDecision C id {a, b} compt lift t = {a, b} :=
  PairModels.od_conflict odt_suff odt_free (OrdinalSuffering.suff_pass_pref hS.1)
    (OrdinalSuffering.suff_fail_sup hS hx) hFb hF

theorem cross_b_sup (hFb : WeighedFreedomStrict C compt lift b) (hR : RightsTest C a ↔ RightsTest C b)
    (hS : SuperiorP C (negS C b) (negS C a)) (hy : ¬ PrefersP C (C.welfare a) (C.welfare b)) :
    ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b}) := by
  have hS' : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
  have sb : SufferingTest C id {a, b} b := by rw [hS']; exact OrdinalSuffering.suff_pass_pref hS.1
  have sa : ¬ SufferingTest C id {a, b} a := by rw [hS']; exact OrdinalSuffering.suff_fail_sup hS hy
  have fb := hFb
  refine ⟨fun hfl => od_right odt_suff sb sa fun P hP hPa => ?_,
    fun h1 h2 => PairModels.od_conflict odt_floor odt_suff h1 h2 sb sa⟩
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact absurd hPa sa
  · exact fb
  · exact hR.1 hPa
  · rcases hfl with h | h
    · exact h
    · exact absurd hPa h

theorem cross_neither_pass (hFb : WeighedFreedomStrict C compt lift b) (hR : RightsTest C a ↔ RightsTest C b)
    (hab : ¬ SuperiorP C (negS C a) (negS C b)) (hba : ¬ SuperiorP C (negS C b) (negS C a))
    (hF : WeighedFreedomStrict C compt lift a) :
    ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
      (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {b}) := by
  obtain ⟨sa, sb⟩ := OrdinalSuffering.suff_both_of_neither (C := C) hab hba
  have fb := hFb
  refine ⟨fun hfl => PairModels.od_tie fun P hP => ?_,
    fun h1 h2 => PairModels.od_left ⟨fun P hP hPb => ?_, _, odt_floor, h1, h2⟩,
    fun h1 h2 => od_right odt_floor h1 h2 fun P hP hPa => ?_⟩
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
  · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact sb
    · exact fb
    · exact hR.1 hPa
    · exact absurd hPa h2

theorem cross_neither_fail (hFb : WeighedFreedomStrict C compt lift b) (hR : RightsTest C a ↔ RightsTest C b)
    (hab : ¬ SuperiorP C (negS C a) (negS C b)) (hba : ¬ SuperiorP C (negS C b) (negS C a))
    (hF : ¬ WeighedFreedomStrict C compt lift a) :
    ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b}) := by
  obtain ⟨-, sb⟩ := OrdinalSuffering.suff_both_of_neither (C := C) hab hba
  have fb := hFb
  refine ⟨fun hfl => od_right odt_free fb hF fun P hP hPa => ?_,
    fun h1 h2 => PairModels.od_conflict odt_floor odt_free h1 h2 fb hF⟩
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact sb
  · exact fb
  · exact hR.1 hPa
  · rcases hfl with h | h
    · exact h
    · exact absurd hPa h

theorem cross_trichotomy :
    (SuperiorP C (negS C a) (negS C b) ∧ ¬ SuperiorP C (negS C b) (negS C a)) ∨
      (SuperiorP C (negS C b) (negS C a) ∧ ¬ SuperiorP C (negS C a) (negS C b)) ∨
      (¬ SuperiorP C (negS C a) (negS C b) ∧ ¬ SuperiorP C (negS C b) (negS C a)) := by
  by_cases h1 : SuperiorP C (negS C a) (negS C b)
  · exact Or.inl ⟨h1, fun h2 => OrdinalSuffering.not_superiorP_self (C := C) _ (superiorP_trans h1 h2)⟩
  · by_cases h2 : SuperiorP C (negS C b) (negS C a)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

open Classical in

theorem cross_cases (hFb : WeighedFreedomStrict C compt lift b) (hR : RightsTest C a ↔ RightsTest C b)
    (hx : ¬ PrefersP C (C.welfare b) (C.welfare a)) (hy : ¬ PrefersP C (C.welfare a) (C.welfare b)) :
    OrderOfDecision C id {a, b} compt lift t =
      if SuperiorP C (negS C a) (negS C b) then
        (if WeighedFreedomStrict C compt lift a then
          (if Floor C t b ∧ ¬ Floor C t a then {a, b} else {a}) else {a, b})
      else if SuperiorP C (negS C b) (negS C a) then
        (if Floor C t a ∧ ¬ Floor C t b then {a, b} else {b})
      else if WeighedFreedomStrict C compt lift a then
        (if Floor C t a ∧ ¬ Floor C t b then {a} else if Floor C t b ∧ ¬ Floor C t a then {b} else {a, b})
      else (if Floor C t a ∧ ¬ Floor C t b then {a, b} else {b}) := by
  classical
  by_cases hab : SuperiorP C (negS C a) (negS C b)
  · rw [ite_eq_left hab]
    by_cases hF : WeighedFreedomStrict C compt lift a
    · rw [ite_eq_left hF]
      have h := cross_a_sup_pass (t := t) hR hab hx hF
      by_cases hc : Floor C t b ∧ ¬ Floor C t a
      · rw [ite_eq_left hc]; exact h.2 hc.1 hc.2
      · rw [ite_eq_right hc]
        exact h.1 (by by_cases ha : Floor C t a
                      · exact Or.inl ha
                      · exact Or.inr fun hb => hc ⟨hb, ha⟩)
    · rw [ite_eq_right hF]; exact cross_a_sup_fail hFb hab hx hF
  · rw [ite_eq_right hab]
    by_cases hba : SuperiorP C (negS C b) (negS C a)
    · rw [ite_eq_left hba]
      have h := cross_b_sup (t := t) hFb hR hba hy
      by_cases hc : Floor C t a ∧ ¬ Floor C t b
      · rw [ite_eq_left hc]; exact h.2 hc.1 hc.2
      · rw [ite_eq_right hc]
        exact h.1 (by by_cases hb : Floor C t b
                      · exact Or.inl hb
                      · exact Or.inr fun ha => hc ⟨ha, hb⟩)
    · rw [ite_eq_right hba]
      by_cases hF : WeighedFreedomStrict C compt lift a
      · rw [ite_eq_left hF]
        have h := cross_neither_pass (t := t) hFb hR hab hba hF
        by_cases h1 : Floor C t a ∧ ¬ Floor C t b
        · rw [ite_eq_left h1]; exact h.2.1 h1.1 h1.2
        · rw [ite_eq_right h1]
          by_cases h2 : Floor C t b ∧ ¬ Floor C t a
          · rw [ite_eq_left h2]; exact h.2.2 h2.1 h2.2
          · rw [ite_eq_right h2]
            exact h.1 ⟨fun ha => by_contra fun hb => h1 ⟨ha, hb⟩, fun hb => by_contra fun ha => h2 ⟨hb, ha⟩⟩
      · rw [ite_eq_right hF]
        have h := cross_neither_fail (t := t) hFb hR hab hba hF
        by_cases hc : Floor C t a ∧ ¬ Floor C t b
        · rw [ite_eq_left hc]; exact h.2 hc.1 hc.2
        · rw [ite_eq_right hc]
          exact h.1 (by by_cases hb : Floor C t b
                        · exact Or.inl hb
                        · exact Or.inr fun ha => hc ⟨ha, hb⟩)

open Classical in

theorem plain_cross_pass (hFa : WeighedFreedomStrict C compt lift a) (hFb : WeighedFreedomStrict C compt lift b)
    (hR : RightsTest C a ↔ RightsTest C b)
    (hx : ¬ PrefersP C (C.welfare b) (C.welfare a)) (hy : ¬ PrefersP C (C.welfare a) (C.welfare b)) :
    OrderOfDecision C id {a, b} compt lift t =
      if SuperiorP C (negS C a) (negS C b) then
        (if Floor C t b ∧ ¬ Floor C t a then {a, b} else {a})
      else if SuperiorP C (negS C b) (negS C a) then
        (if Floor C t a ∧ ¬ Floor C t b then {a, b} else {b})
      else
        (if Floor C t a ∧ ¬ Floor C t b then {a} else if Floor C t b ∧ ¬ Floor C t a then {b} else {a, b}) := by
  rw [cross_cases hFb hR hx hy]
  simp only [ite_eq_left hFa]

open Classical in

theorem plain_cross (hfa : ∀ x y, C.free a x y) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hx : ¬ PrefersP C (C.welfare b) (C.welfare a)) (hy : ¬ PrefersP C (C.welfare a) (C.welfare b)) :
    OrderOfDecision C id {a, b} compt lift t =
      if SuperiorP C (negS C a) (negS C b) then
        (if Floor C t b ∧ ¬ Floor C t a then {a, b} else {a})
      else if SuperiorP C (negS C b) (negS C a) then
        (if Floor C t a ∧ ¬ Floor C t b then {a, b} else {b})
      else
        (if Floor C t a ∧ ¬ Floor C t b then {a} else if Floor C t b ∧ ¬ Floor C t a then {b} else {a, b}) :=
  plain_cross_pass (PairModels.freedom_free compt lift hfa) (PairModels.freedom_free compt lift hfb) hR hx hy

theorem suff_pair_iff :
    SufferingTest C id {a, b} a ↔
      (SuperiorP C (negS C b) (negS C a) → PrefersP C (C.welfare a) (C.welfare b)) := by
  constructor
  · intro h hS
    exact h b (Or.inr rfl) hS
  · intro h l' hl' hS
    rcases hl' with rfl | hl'
    · exact absurd hS (OrdinalSuffering.not_superiorP_self _)
    · rw [Set.mem_singleton_iff.1 hl'] at hS ⊢
      exact h hS

theorem rights_cases (hFa : WeighedFreedomStrict C compt lift a) (hRa : RightsTest C a) (hRb : ¬ RightsTest C b)
    (hy : ¬ PrefersP C (C.welfare a) (C.welfare b)) :
    ((¬ SuperiorP C (negS C b) (negS C a) ∧ (Floor C t a ∨ ¬ Floor C t b)) →
        OrderOfDecision C id {a, b} compt lift t = {a}) ∧
      ((SuperiorP C (negS C b) (negS C a) ∨ (Floor C t b ∧ ¬ Floor C t a)) →
        OrderOfDecision C id {a, b} compt lift t = {a, b}) := by
  have odt_rights : RightsTest C ∈ odTests C id ({a, b} : Set C.Law) compt lift t :=
    (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inl rfl)))
  refine ⟨fun ⟨hns, hfl⟩ => PairModels.od_left ⟨fun P hP hPb => ?_, _, odt_rights, hRa, hRb⟩, fun h => ?_⟩
  · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact OrdinalSuffering.suff_pass_not hns
    · exact hFa
    · exact absurd hPb hRb
    · rcases hfl with h | h
      · exact h
      · exact absurd hPb h
  · rcases h with hS | ⟨h1, h2⟩
    · have hS' : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
      have sb : SufferingTest C id {a, b} b := by rw [hS']; exact OrdinalSuffering.suff_pass_pref hS.1
      have sa : ¬ SufferingTest C id {a, b} a := by rw [hS']; exact OrdinalSuffering.suff_fail_sup hS hy
      exact PairModels.od_conflict odt_rights odt_suff hRa hRb sb sa
    · exact PairModels.od_conflict odt_rights odt_floor hRa hRb h1 h2

end Pair

section Reward

variable {k : ℕ}

noncomputable def rewardValue (φ : ℝ → ℝ) (f : ℝ) (b : Fin k → ℝ) (r : ℝ) : ℝ :=
  φ (f + r) + ∑ i, φ (b i - r / k)

theorem reward_lower_preferred (hk : 0 < k) {f r r' : ℝ} {b : Fin k → ℝ} (hr : r < r')
    {i : Fin k} (hi : b i - r / k ≤ f + r) :
    rewardValue (fun x => min x (b i - r / k)) f b r' < rewardValue (fun x => min x (b i - r / k)) f b r := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hdiv : r / k < r' / k := div_lt_div_of_pos_right hr hk'
  simp only [rewardValue]
  have h1 : min (f + r') (b i - r / k) = min (f + r) (b i - r / k) := by
    rw [min_eq_right (by linarith), min_eq_right hi]
  rw [h1]
  have hlt : ∑ j, min (b j - r' / k) (b i - r / k) < ∑ j, min (b j - r / k) (b i - r / k) := by
    refine Finset.sum_lt_sum (fun j _ => min_le_min_right _ (by linarith)) ⟨i, Finset.mem_univ _, ?_⟩
    rw [min_eq_left (by linarith), min_eq_left le_rfl]
    linarith
  linarith

theorem reward_higher_preferred (hk : 0 < k) {f r r' : ℝ} {b : Fin k → ℝ} (hr : r' < r)
    {j₀ : Fin k} (hj : f + r ≤ b j₀ - r / k) :
    rewardValue (fun x => min x (f + r)) f b r' < rewardValue (fun x => min x (f + r)) f b r := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set d := r - r' with hd
  have hdpos : 0 < d := by rw [hd]; linarith
  have hshift : ∀ j : Fin k, b j - r' / k = b j - r / k + d / k := fun j => by
    rw [hd]; field_simp; ring
  have hstep : ∀ j : Fin k, min (b j - r' / k) (f + r) + (if j = j₀ then d / k else 0) ≤
      min (b j - r / k) (f + r) + d / k := by
    intro j
    by_cases hj0 : j = j₀
    · subst hj0
      rw [ite_eq_left rfl, min_eq_right (by rw [hshift]; have := div_pos hdpos hk'; linarith), min_eq_right hj]
    · rw [ite_eq_right hj0, add_zero, hshift]
      rcases le_total (b j - r / k) (f + r) with h | h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans le_rfl
      · rw [min_eq_right h]
        linarith [min_le_right (b j - r / k + d / k) (f + r), div_pos hdpos hk']
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin k))) => hstep j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j₀ (fun _ => d / k),
    ite_eq_left (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hkd : (k : ℝ) * (d / k) = d := by field_simp
  rw [hkd] at hsum
  simp only [rewardValue]
  rw [min_eq_left (by linarith : f + r' ≤ f + r), min_eq_left le_rfl]
  have := div_pos hdpos hk'
  linarith

theorem reward_undominated (hk : 0 < k) {f r : ℝ} {b : Fin k → ℝ}
    (hlo : ∃ i, b i - r / k ≤ f + r) (hhi : ∃ j, f + r ≤ b j - r / k) (r' : ℝ) (hne : r' ≠ r) :
    ∃ φ, Chooser φ ∧ rewardValue φ f b r' < rewardValue φ f b r := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨j, hj⟩ := hhi
    exact ⟨_, chooser_min _, reward_higher_preferred hk h hj⟩
  · obtain ⟨i, hi⟩ := hlo
    exact ⟨_, chooser_min _, reward_lower_preferred hk h hi⟩

end Reward

end Lex.CrossingDeprivation
