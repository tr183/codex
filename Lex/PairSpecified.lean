import Lex.ConstRangesPairs

namespace Lex.PairSpecified

open Contract MinCascade

variable {W : World} {C : Contract W}

theorem rightsTest_of_factor {l : C.Law} {Ty : Type*}
    (f : ℝ → Ty → W.Right → Prop) (pw : W.Being → Ty)
    (hpw : ∀ b b', (∀ s d, C.power l s d (.inl b) = C.power l s d (.inl b')) → pw b = pw b')
    (h : ∀ b r, C.holds l b r ↔ f (C.chance b) (pw b) r) : RightsTest C l := by
  intro r b b' _ _ hal
  rw [h b r, h b' r, hal.1, hpw b b' hal.2]

theorem rightsTest_of_const {l : C.Law} (f : W.Right → Prop) (h : ∀ b r, W.capable b r → (C.holds l b r ↔ f r)) :
    RightsTest C l := by
  intro r b b' cb cb' _
  rw [h b r cb, h b' r cb']

theorem rights_tie_of_factor {a b : C.Law} (ha : RightsTest C a) (hb : RightsTest C b) :
    RightsTest C a ↔ RightsTest C b :=
  iff_of_true ha hb

section Pair

variable {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {compt : C.State → W.Being → Prop}
  {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ}

theorem pair_kept_of_rights_tie {a b : C.Law} (hr : RightsTest C a ↔ RightsTest C b) :
    a ∈ OrderOfDecision C A {a, b} compt lift t ↔
      ¬ ((SufferingTest C A {a, b} a → SufferingTest C A {a, b} b) ∧
        (WeighedFreedomStrict C compt lift a → WeighedFreedomStrict C compt lift b) ∧
        (Floor C t a → Floor C t b) ∧
        ((SufferingTest C A {a, b} b ∧ ¬ SufferingTest C A {a, b} a) ∨
          (WeighedFreedomStrict C compt lift b ∧ ¬ WeighedFreedomStrict C compt lift a) ∨
          (Floor C t b ∧ ¬ Floor C t a))) := by
  rw [MenuModels.od_eq_of_results (SufferingTest C A {a, b}) (WeighedFreedomStrict C compt lift) (RightsTest C)
    (Floor C t) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)]
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, MenuModels.Outdoes, true_or, true_and]
  constructor
  · intro h ⟨h1, h2, h3, h4⟩
    refine h b (Or.inr rfl) ⟨⟨h1, h2, hr.1, h3⟩, ?_⟩
    rcases h4 with h4 | h4 | h4
    · exact Or.inl h4
    · exact Or.inr (Or.inl h4)
    · exact Or.inr (Or.inr (Or.inr h4))
  · rintro h c (rfl | rfl) ⟨⟨h1, h2, -, h4⟩, h5⟩
    · rcases h5 with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ <;> exact y x
    · refine h ⟨h1, h2, h4, ?_⟩
      rcases h5 with h5 | h5 | ⟨x, y⟩ | h5
      · exact Or.inl h5
      · exact Or.inr (Or.inl h5)
      · exact absurd (hr.2 x) y
      · exact Or.inr (Or.inr h5)

theorem pair_kept_of_rights_fail {a b : C.Law} (hb : RightsTest C b) (ha : ¬ RightsTest C a) :
    a ∈ OrderOfDecision C A {a, b} compt lift t ↔
      ((SufferingTest C A {a, b} a ∧ ¬ SufferingTest C A {a, b} b) ∨
        (WeighedFreedomStrict C compt lift a ∧ ¬ WeighedFreedomStrict C compt lift b) ∨
        (Floor C t a ∧ ¬ Floor C t b)) := by
  rw [MenuModels.od_eq_of_results (SufferingTest C A {a, b}) (WeighedFreedomStrict C compt lift) (RightsTest C)
    (Floor C t) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)]
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, MenuModels.Outdoes, true_or, true_and]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨c1, c2, c3⟩ := hc
    exact h b (Or.inr rfl) ⟨⟨c1, c2, fun _ => hb, c3⟩, Or.inr (Or.inr (Or.inl ⟨hb, ha⟩))⟩
  · rintro hk c (rfl | rfl) ⟨⟨h1, h2, -, h4⟩, h5⟩
    · rcases h5 with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ <;> exact y x
    · rcases hk with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
      · exact y (h1 x)
      · exact y (h2 x)
      · exact y (h4 x)

theorem curb_pair_kept_of_rights {a b : C.Law} (hne : a ≠ b) {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x)
    (hl : lift a p x = b) (hfb : b ∈ C.feasible) (hfree : ∀ q y, C.free b q y)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b) (hr : RightsTest C a ↔ RightsTest C b) :
    OrderOfDecision C A {a, b} compt lift t =
      {l | l = b ∨ (l = a ∧ ((SufferingTest C A {a, b} a ∧ ¬ SufferingTest C A {a, b} b) ∨
        (Floor C t a ∧ ¬ Floor C t b)))} := by
  have fa : ¬ WeighedFreedomStrict C compt lift a := PairModels.freedom_fail hx hl hfb hu
  have fb : WeighedFreedomStrict C compt lift b := PairModels.freedom_free compt lift hfree
  ext l
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hl'
    have hmem : l ∈ ({a, b} : Set C.Law) := hl'.1
    rcases hmem with rfl | hmem
    · right
      refine ⟨rfl, ?_⟩
      have := (pair_kept_of_rights_tie (A := A) (compt := compt) (lift := lift) (t := t) hr).1 hl'
      by_contra hc
      push Not at hc
      exact this ⟨hc.1, fun h => absurd h fa, hc.2, Or.inr (Or.inl ⟨fb, fa⟩)⟩
    · exact Or.inl (Set.mem_singleton_iff.1 hmem)
  · rintro (rfl | ⟨rfl, hk⟩)
    · have hr' : RightsTest C l ↔ RightsTest C a := hr.symm
      have := (pair_kept_of_rights_tie (A := A) (compt := compt) (lift := lift) (t := t) (a := l) (b := a) hr').2
      rw [Set.pair_comm] at this
      refine this ?_
      rintro ⟨-, h2, -, -⟩
      exact fa (h2 fb)
    · refine (pair_kept_of_rights_tie (A := A) (compt := compt) (lift := lift) (t := t) hr).2 ?_
      rintro ⟨h1, -, h3, -⟩
      rcases hk with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact k2 (h1 k1)
      · exact k2 (h3 k1)

theorem curb_pair_sustainable_of_rights {a b : C.Law} (hne : a ≠ b) {p : W.Being} {x : W.Liberty}
    (hx : ¬ C.free a p x) (hl : lift a p x = b) (hfb : b ∈ C.feasible) (hfree : ∀ q y, C.free b q y)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b) (hr : RightsTest C a ↔ RightsTest C b)
    {ma mb : ℝ} (hfa : ∀ t, Floor C t a ↔ t ≤ ma) (hfb' : ∀ t, Floor C t b ↔ t ≤ mb) :
    a ∈ OrderOfDecision C A {a, b} compt lift (max ma mb) ↔
      ((SufferingTest C A {a, b} a ∧ ¬ SufferingTest C A {a, b} b) ∨ mb < ma) := by
  rw [curb_pair_kept_of_rights hne hx hl hfb hfree hu hr]
  simp only [Set.mem_ofPred_eq, hfa, hfb']
  constructor
  · rintro (h | ⟨-, h | ⟨-, h2⟩⟩)
    · exact absurd h hne
    · exact Or.inl h
    · exact Or.inr (by by_contra hc; push Not at hc; exact h2 (max_le hc le_rfl))
  · rintro (h | h)
    · exact Or.inr ⟨trivial, Or.inl h⟩
    · exact Or.inr ⟨trivial, Or.inr ⟨max_le le_rfl h.le,
        fun h' => absurd (le_trans (le_max_left _ _) h') (not_le.2 h)⟩⟩

theorem free_pair_kept_of_rights {a b : C.Law} (fa : WeighedFreedomStrict C compt lift a)
    (fb : WeighedFreedomStrict C compt lift b) (hr : RightsTest C a ↔ RightsTest C b) :
    a ∈ OrderOfDecision C A {a, b} compt lift t ↔
      ¬ ((SufferingTest C A {a, b} a → SufferingTest C A {a, b} b) ∧ (Floor C t a → Floor C t b) ∧
        ((SufferingTest C A {a, b} b ∧ ¬ SufferingTest C A {a, b} a) ∨ (Floor C t b ∧ ¬ Floor C t a))) := by
  rw [pair_kept_of_rights_tie hr]
  constructor
  · intro h ⟨h1, h2, h3⟩
    refine h ⟨h1, fun _ => fb, h2, ?_⟩
    rcases h3 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inr h3)
  · rintro h ⟨h1, -, h3, h4⟩
    refine h ⟨h1, h3, ?_⟩
    rcases h4 with h4 | ⟨-, y⟩ | h4
    · exact Or.inl h4
    · exact absurd fa y
    · exact Or.inr h4

theorem sanction_pair_kept {a b : C.Law} (fa : WeighedFreedomStrict C compt lift a)
    (fb : WeighedFreedomStrict C compt lift b) (hr : RightsTest C a ↔ RightsTest C b)
    (h0 : ∀ s x, C.suffering b s x = 0) (hpos : ∀ s x, 0 ≤ C.suffering a s x)
    (hlt : ∃ s x, 0 < C.suffering a s x) (hx : ¬ PrefersP C (C.welfare a) (C.welfare b)) :
    a ∈ OrderOfDecision C id {a, b} compt lift t ↔ (Floor C t a ∧ ¬ Floor C t b) := by
  have sb : SufferingTest C id {a, b} b :=
    PairModels.suff_pass fun l' hl' s x => by
      rcases hl' with rfl | hl'
      · rw [h0]; exact hpos s x
      · rw [Set.mem_singleton_iff.1 hl']
  have sa : ¬ SufferingTest C id {a, b} a :=
    PairModels.suff_fail (Or.inr rfl) (fun s x => by rw [h0]; exact hpos s x)
      (let ⟨s, x, h⟩ := hlt; ⟨s, x, by rw [h0]; exact h⟩) hx
  rw [free_pair_kept_of_rights fa fb hr]
  constructor
  · intro h
    by_contra hc
    exact h ⟨fun h' => absurd h' sa, fun h' => by by_contra hb; exact hc ⟨h', hb⟩, Or.inl ⟨sb, sa⟩⟩
  · rintro ⟨k1, k2⟩ ⟨-, h2, -⟩
    exact k2 (h2 k1)

end Pair

section Menu

variable {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {compt : C.State → W.Being → Prop}
  {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ}

theorem menu_kept_of_rights {S : Set C.Law} (hr : ∀ l ∈ S, RightsTest C l) :
    OrderOfDecision C A S compt lift t =
      {a | a ∈ S ∧ ∀ b ∈ S, ¬ MenuModels.Outdoes (SufferingTest C A S) (WeighedFreedomStrict C compt lift)
        (fun _ => True) (Floor C t) a b} :=
  MenuModels.od_eq_of_results _ _ _ _ (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun l hl => iff_of_true (hr l hl) trivial) (fun _ _ => Iff.rfl)

theorem menu_at_sustainable_of_rights {S : Set C.Law} (ht : Sustainable.SustainableOn C S t)
    (hs : ∀ a ∈ S, ∀ b ∈ S, negS C a = negS C b) (hfree : ∀ l ∈ S, ∀ x y, C.free l x y)
    (hr : ∀ l ∈ S, RightsTest C l) :
    OrderOfDecision C A S compt lift t = {l | l ∈ S ∧ Floor C t l} := by
  rw [MenuModels.menu_floor_only
    (fun a ha b hb => iff_of_true (MenuModels.suff_const hs ha) (MenuModels.suff_const hs hb))
    (fun a ha b hb => iff_of_true (PairModels.freedom_free compt lift (hfree a ha))
      (PairModels.freedom_free compt lift (hfree b hb)))
    (fun a ha b hb => iff_of_true (hr a ha) (hr b hb))]
  obtain ⟨l₀, hl₀, hf₀⟩ := ht.1
  ext l
  simp only [step, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hl, hfl | hno⟩
    · exact ⟨hl, hfl⟩
    · exact absurd hf₀ (hno l₀ hl₀)
  · rintro ⟨hl, hfl⟩
    exact ⟨hl, Or.inl hfl⟩

end Menu

end Lex.PairSpecified
