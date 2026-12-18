import Lex.MenuModels
import Lex.Sustainable
import Lex.CopiesPair
import Lex.Reversals

namespace Lex.ConstRangesPairs

open Contract MinCascade

variable {W : World} {C : Contract W}

section Range

variable {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {compt : C.State → W.Being → Prop}
  {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ}

theorem menu_at_sustainable {S : Set C.Law} (ht : Sustainable.SustainableOn C S t)
    (hs : ∀ a ∈ S, ∀ b ∈ S, negS C a = negS C b) (hfree : ∀ l ∈ S, ∀ x y, C.free l x y)
    (hh : ∀ a ∈ S, ∀ b ∈ S, ∀ x r, C.holds a x r ↔ C.holds b x r)
    (hp : ∀ a ∈ S, ∀ b ∈ S, ∀ s dm x, C.power a s dm (.inl x) = C.power b s dm (.inl x)) :
    OrderOfDecision C A S compt lift t = {l | l ∈ S ∧ Floor C t l} := by
  rw [MenuModels.menu_floor_only_of hs hfree hh hp]
  obtain ⟨l₀, hl₀, hf₀⟩ := ht.1
  ext l
  simp only [step, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hl, hfl | hno⟩
    · exact ⟨hl, hfl⟩
    · exact absurd hf₀ (hno l₀ hl₀)
  · rintro ⟨hl, hfl⟩
    exact ⟨hl, Or.inl hfl⟩

theorem menu_all_iff {S : Set C.Law} (ht : Sustainable.SustainableOn C S t)
    (hs : ∀ a ∈ S, ∀ b ∈ S, negS C a = negS C b) (hfree : ∀ l ∈ S, ∀ x y, C.free l x y)
    (hh : ∀ a ∈ S, ∀ b ∈ S, ∀ x r, C.holds a x r ↔ C.holds b x r)
    (hp : ∀ a ∈ S, ∀ b ∈ S, ∀ s dm x, C.power a s dm (.inl x) = C.power b s dm (.inl x)) :
    OrderOfDecision C A S compt lift t = S ↔ ∀ l ∈ S, Floor C t l := by
  rw [menu_at_sustainable ht hs hfree hh hp]
  constructor
  · intro h l hl
    have : l ∈ {l | l ∈ S ∧ Floor C t l} := by rw [h]; exact hl
    exact this.2
  · intro h
    ext l
    exact ⟨fun hl => hl.1, fun hl => ⟨hl, h l hl⟩⟩

theorem range_at_sustainable (hfin : C.feasible.Finite) (ht : Sustainable.SustainableLevel C t)
    (hs : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k}, negS C a = negS C b)
    (hfree : ∀ l ∈ {k | C.Justified k}, ∀ x y, C.free l x y)
    (hh : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k}, ∀ x r, C.holds a x r ↔ C.holds b x r)
    (hp : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k}, ∀ s dm x,
      C.power a s dm (.inl x) = C.power b s dm (.inl x)) :
    OrderOfDecision C A {k | C.Justified k} compt lift t = {l | C.Justified l ∧ Floor C t l} := by
  rw [MenuModels.menu_floor_only_of hs hfree hh hp]
  obtain ⟨l₀, hj₀, hf₀⟩ := Sustainable.exists_justified_floor hfin ht.1
  ext l
  simp only [step, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hl, hfl | hno⟩
    · exact ⟨hl, hfl⟩
    · exact absurd hf₀ (hno l₀ hj₀)
  · rintro ⟨hl, hfl⟩
    exact ⟨hl, Or.inl hfl⟩

theorem range_kept_highest (hfin : C.feasible.Finite) (ht : Sustainable.SustainableLevel C t)
    (hs : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k}, negS C a = negS C b)
    (hfree : ∀ l ∈ {k | C.Justified k}, ∀ x y, C.free l x y)
    (hh : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k}, ∀ x r, C.holds a x r ↔ C.holds b x r)
    (hp : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k}, ∀ s dm x,
      C.power a s dm (.inl x) = C.power b s dm (.inl x))
    {l : C.Law} (hl : l ∈ OrderOfDecision C A {k | C.Justified k} compt lift t) :
    ∀ l' ∈ C.feasible, ∀ t', Floor C t' l' → Floor C t' l := by
  rw [range_at_sustainable hfin ht hs hfree hh hp] at hl
  exact ht.highest hl.2

theorem range_all_iff (hfin : C.feasible.Finite) (ht : Sustainable.SustainableLevel C t)
    (hs : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k}, negS C a = negS C b)
    (hfree : ∀ l ∈ {k | C.Justified k}, ∀ x y, C.free l x y)
    (hh : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k}, ∀ x r, C.holds a x r ↔ C.holds b x r)
    (hp : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k}, ∀ s dm x,
      C.power a s dm (.inl x) = C.power b s dm (.inl x)) :
    OrderOfDecision C A {k | C.Justified k} compt lift t = {k | C.Justified k} ↔
      ∀ l, C.Justified l → Floor C t l := by
  rw [range_at_sustainable hfin ht hs hfree hh hp]
  constructor
  · intro h l hl
    have : l ∈ {l | C.Justified l ∧ Floor C t l} := by rw [h]; exact hl
    exact this.2
  · intro h
    ext l
    exact ⟨fun hl => hl.1, fun hl => ⟨hl, h l hl⟩⟩

theorem range_drops_lower (hfin : C.feasible.Finite) (ht : Sustainable.SustainableLevel C t)
    (hs : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k}, negS C a = negS C b)
    (hfree : ∀ l ∈ {k | C.Justified k}, ∀ x y, C.free l x y)
    (hh : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k}, ∀ x r, C.holds a x r ↔ C.holds b x r)
    (hp : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k}, ∀ s dm x,
      C.power a s dm (.inl x) = C.power b s dm (.inl x))
    {l : C.Law} {s : C.State} {x : W.Being} (hlow : C.welfare l s x < t) :
    l ∉ OrderOfDecision C A {k | C.Justified k} compt lift t := by
  rw [range_at_sustainable hfin ht hs hfree hh hp]
  exact fun h => absurd (h.2 s x) (not_le.2 hlow)

theorem range_money_above {g d : C.Law → C.State → W.Being → ℝ} {σ : ℝ → ℝ} {θ : ℝ}
    (hD : Step1Goods.Deprivation C g d σ θ) (hfin : C.feasible.Finite) (ht : Sustainable.SustainableLevel C t)
    (hd : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k}, ∀ s x, d a s x = d b s x)
    (hg : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k}, ∀ s x,
      g a s x = g b s x ∨ (θ ≤ g a s x ∧ θ ≤ g b s x))
    (hfree : ∀ l ∈ {k | C.Justified k}, ∀ x y, C.free l x y)
    (hh : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k}, ∀ x r, C.holds a x r ↔ C.holds b x r)
    (hp : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k}, ∀ s dm x,
      C.power a s dm (.inl x) = C.power b s dm (.inl x)) :
    OrderOfDecision C A {k | C.Justified k} compt lift t = {l | C.Justified l ∧ Floor C t l} :=
  range_at_sustainable hfin ht (fun a ha b hb => PairModels.dep_negS_eq hD (hd a ha b hb) (hg a ha b hb))
    hfree hh hp

end Range

section Pair

variable {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {compt : C.State → W.Being → Prop}
  {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ}

theorem superiorP_irrefl (w : C.State → W.Being → ℝ) : ¬ SuperiorP C w w := by
  rintro ⟨-, φ, -, h⟩
  obtain ⟨T, hT⟩ := h.exists
  exact lt_irrefl _ hT

theorem superiorP_asymm {w w' : C.State → W.Being → ℝ} (h : SuperiorP C w w') : ¬ SuperiorP C w' w := by
  rintro ⟨-, φ, hφ, hlt⟩
  obtain ⟨T, hT, hT'⟩ := ((h.1.apply φ hφ).and hlt).exists
  linarith

theorem suff_pair_iff (a b : C.Law) :
    SufferingTest C A {a, b} a ↔ (SuperiorP C (A (negS C b)) (A (negS C a)) → ExcusedV C A a b) := by
  constructor
  · intro h hs
    exact h b (Or.inr rfl) hs
  · rintro h l' (rfl | hl') hs
    · exact absurd hs (superiorP_irrefl _)
    · rw [Set.mem_singleton_iff.1 hl'] at hs ⊢
      exact h hs

theorem suff_pair_sep {a b : C.Law} (hsup : SuperiorP C (A (negS C a)) (A (negS C b)))
    (hx : ¬ ExcusedV C A b a) : SufferingTest C A {a, b} a ∧ ¬ SufferingTest C A {a, b} b := by
  refine ⟨(suff_pair_iff a b).2 fun h => absurd h (superiorP_asymm hsup), fun h => hx ?_⟩
  have h' : SufferingTest C A {b, a} b := by rw [Set.pair_comm]; exact h
  exact (suff_pair_iff b a).1 h' hsup

theorem suff_pair_neither {a b : C.Law} (hab : ¬ SuperiorP C (A (negS C a)) (A (negS C b)))
    (hba : ¬ SuperiorP C (A (negS C b)) (A (negS C a))) :
    SufferingTest C A {a, b} a ∧ SufferingTest C A {a, b} b := by
  refine ⟨(suff_pair_iff a b).2 fun h => absurd h hba, ?_⟩
  have : SufferingTest C A {b, a} b := (suff_pair_iff b a).2 fun h => absurd h hab
  rwa [Set.pair_comm] at this

theorem curb_pair_kept {a b : C.Law} (hne : a ≠ b) {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x)
    (hl : lift a p x = b) (hfb : b ∈ C.feasible) (hfree : ∀ q y, C.free b q y)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b)
    (hh : ∀ x r, C.holds a x r ↔ C.holds b x r)
    (hp : ∀ s dm x, C.power a s dm (.inl x) = C.power b s dm (.inl x)) :
    OrderOfDecision C A {a, b} compt lift t =
      {l | l = b ∨ (l = a ∧ ((SufferingTest C A {a, b} a ∧ ¬ SufferingTest C A {a, b} b) ∨
        (Floor C t a ∧ ¬ Floor C t b)))} := by
  have fa : ¬ WeighedFreedomStrict C compt lift a := PairModels.freedom_fail hx hl hfb hu
  have fb : WeighedFreedomStrict C compt lift b := PairModels.freedom_free compt lift hfree
  have hr : RightsTest C a ↔ RightsTest C b := PairModels.rights_iff_of_same hh hp
  rw [MenuModels.od_eq_of_results (SufferingTest C A {a, b}) (WeighedFreedomStrict C compt lift) (RightsTest C)
    (Floor C t) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)]
  ext l
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, MenuModels.Outdoes]
  constructor
  · rintro ⟨rfl | rfl, hnd⟩
    · right
      refine ⟨rfl, ?_⟩
      by_contra hc
      have hc1 : ¬ (SufferingTest C A {l, b} l ∧ ¬ SufferingTest C A {l, b} b) := fun h => hc (Or.inl h)
      have hc2 : ¬ (Floor C t l ∧ ¬ Floor C t b) := fun h => hc (Or.inr h)
      apply hnd b (Or.inr rfl)
      refine ⟨⟨fun h => ?_, fun h => absurd h fa, hr.1, fun h => ?_⟩, Or.inr (Or.inl ⟨fb, fa⟩)⟩
      · by_contra hb; exact hc1 ⟨h, hb⟩
      · by_contra hb; exact hc2 ⟨h, hb⟩
    · left; rfl
  · rintro (rfl | ⟨rfl, hk⟩)
    · refine ⟨Or.inr rfl, ?_⟩
      rintro c (rfl | rfl) ⟨⟨-, hf, -, -⟩, hstr⟩
      · exact fa (hf fb)
      · rcases hstr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
    · refine ⟨Or.inl rfl, ?_⟩
      rintro c (rfl | rfl) ⟨⟨hs, -, -, hfl⟩, hstrict⟩
      · rcases hstrict with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
      · rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 (hs h1)
        · exact h2 (hfl h1)

theorem curb_pair_sustainable {a b : C.Law} (hne : a ≠ b) {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x)
    (hl : lift a p x = b) (hfb : b ∈ C.feasible) (hfree : ∀ q y, C.free b q y)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b)
    (hh : ∀ x r, C.holds a x r ↔ C.holds b x r)
    (hp : ∀ s dm x, C.power a s dm (.inl x) = C.power b s dm (.inl x))
    {ma mb : ℝ} (hfa : ∀ t, Floor C t a ↔ t ≤ ma) (hfb' : ∀ t, Floor C t b ↔ t ≤ mb) :
    a ∈ OrderOfDecision C A {a, b} compt lift (max ma mb) ↔
      ((SufferingTest C A {a, b} a ∧ ¬ SufferingTest C A {a, b} b) ∨ mb < ma) := by
  rw [curb_pair_kept hne hx hl hfb hfree hu hh hp]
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

theorem free_pair_kept {a b : C.Law} (fa : WeighedFreedomStrict C compt lift a)
    (fb : WeighedFreedomStrict C compt lift b) (hh : ∀ x r, C.holds a x r ↔ C.holds b x r)
    (hp : ∀ s dm x, C.power a s dm (.inl x) = C.power b s dm (.inl x)) :
    a ∈ OrderOfDecision C A {a, b} compt lift t ↔
      ¬ ((SufferingTest C A {a, b} a → SufferingTest C A {a, b} b) ∧ (Floor C t a → Floor C t b) ∧
        ((SufferingTest C A {a, b} b ∧ ¬ SufferingTest C A {a, b} a) ∨ (Floor C t b ∧ ¬ Floor C t a))) := by
  have hr : RightsTest C a ↔ RightsTest C b := PairModels.rights_iff_of_same hh hp
  rw [MenuModels.od_eq_of_results (SufferingTest C A {a, b}) (WeighedFreedomStrict C compt lift) (RightsTest C)
    (Floor C t) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)]
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, MenuModels.Outdoes, true_or, true_and]
  constructor
  · intro h ⟨h1, h2, h3⟩
    refine h b (Or.inr rfl) ⟨⟨h1, fun _ => fb, hr.1, h2⟩, ?_⟩
    rcases h3 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inr (Or.inr h3))
  · rintro h c (rfl | rfl) ⟨⟨h1, -, -, h4⟩, h5⟩
    · rcases h5 with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ <;> exact y x
    · refine h ⟨h1, h4, ?_⟩
      rcases h5 with h5 | ⟨x, y⟩ | ⟨x, y⟩ | h5
      · exact Or.inl h5
      · exact absurd fa y
      · exact absurd (hr.2 x) y
      · exact Or.inr h5

end Pair

section Tie

variable {α : Type*}

theorem tie_kept_both (Ps : List (α → Prop)) {a b : α} (ha : ∀ P ∈ Ps, P a) (hb : ∀ P ∈ Ps, P b) :
    undom Ps {a, b} = {a, b} := by
  refine Set.Subset.antisymm (fun _ h => h.1) fun x hx => ⟨hx, fun y _ hd => ?_⟩
  obtain ⟨-, P, hP, -, hn⟩ := hd
  apply hn
  rcases hx with rfl | hx
  · exact ha P hP
  · rw [Set.mem_singleton_iff.1 hx]; exact hb P hP

theorem art18_tie :
    Reversals.Beats2 ((4 : ℝ), 2) (4, 1) ∧ Reversals.Beats2 ((2 : ℝ), 4) (4, 1) ∧
      ¬ Reversals.Beats2 ((4 : ℝ), 2) (2, 4) ∧ ¬ Reversals.Beats2 ((2 : ℝ), 4) (4, 2) ∧
      Reversals.Weak2 ((4 : ℝ), 2) (2, 4) ∧ Reversals.Weak2 ((2 : ℝ), 4) (4, 2) ∧
      max (4 : ℝ) 2 = 4 ∧ (4 : ℝ) + 1 < 2 + 4 ∧
      min (2 : ℝ) 4 = 2 ∧ min (4 : ℝ) 2 = 2 ∧ min (4 : ℝ) 1 < 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [Reversals.beats2_iff]; norm_num
  · rw [Reversals.beats2_iff]; norm_num
  · rw [Reversals.beats2_iff]; norm_num
  · rw [Reversals.beats2_iff]; norm_num
  · rw [Reversals.weak2_iff]; norm_num
  · rw [Reversals.weak2_iff]; norm_num

end Tie

section Draws

open Set

theorem R_ban_preferred_ex_post (φ : ℝ → ℝ) (hφ : Monotone φ) :
    3 * φ 0 + φ (-2) + 2 * φ (-3) ≤ 4 * φ 0 + 2 * φ (-2) := by
  have h1 : φ (-3) ≤ φ (-2) := hφ (by norm_num)
  have h2 : φ (-3) ≤ φ 0 := hφ (by norm_num)
  linarith

theorem nv3_ban_preferred_ex_post (φ : ℝ → ℝ) (hφ : Monotone φ) (hc : ConcaveOn ℝ univ φ) :
    φ (-3) + 2 * φ 0 ≤ φ 0 + 2 * φ (-1) := by
  have key : φ (-1) ≥ (1 / 3) * φ (-3) + (2 / 3) * φ 0 := by
    have := hc.2 (Set.mem_univ (-3 : ℝ)) (Set.mem_univ (0 : ℝ)) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      (show (0 : ℝ) ≤ 2 / 3 by norm_num) (show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num)
    simp only [smul_eq_mul] at this
    have e : (1 / 3 : ℝ) * -3 + 2 / 3 * 0 = -1 := by norm_num
    rw [e] at this
    linarith
  have hm : φ (-1) ≤ φ 0 := hφ (by norm_num)
  linarith

theorem R_ban_alone_of_top {Ps : List (ℝ → Prop)} (hF : Reversals.MeetsFloor Reversals.permR Reversals.banR (-2) ∈ Ps)
    (h0 : ∀ Q ∈ Ps, Q 0) : Reversals.undom Ps (Icc 0 (1 / 2)) = {0} :=
  (Reversals.R_ban_alone_iff hF).2 fun _ _ Q hQ _ => h0 Q hQ

theorem nv3_ban_alone_of_top {Ps : List (ℝ → Prop)}
    (hF : Reversals.MeetsFloor Reversals.permNV Reversals.banNV (-1) ∈ Ps) (h0 : ∀ Q ∈ Ps, Q 0) :
    Reversals.undom Ps (Reversals.jNV 3) = {0} :=
  (Reversals.nv3_ban_alone_iff hF).2 fun _ _ Q hQ _ => h0 Q hQ

end Draws

section Division

variable {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {compt : C.State → W.Being → Prop}
  {lift : C.Law → W.Being → W.Liberty → C.Law}

theorem division_equal_alone [Nonempty C.State] {L : ℝ → C.Law} {a d : W.Being} {u e : ℝ}
    (h : CopiesPair.Division C L a d u u e) (he : 0 < e)
    (hrest : ∀ x, e / 2 ≤ x → x ≤ e → ∀ s b, b ≠ a → b ≠ d → u + e / 2 ≤ C.welfare (L x) s b)
    (hs : ∀ l ∈ L '' Set.Icc (e / 2) e, ∀ l' ∈ L '' Set.Icc (e / 2) e, negS C l = negS C l')
    (hfree : ∀ l ∈ L '' Set.Icc (e / 2) e, ∀ x y, C.free l x y)
    (hh : ∀ l ∈ L '' Set.Icc (e / 2) e, ∀ l' ∈ L '' Set.Icc (e / 2) e, ∀ x r, C.holds l x r ↔ C.holds l' x r)
    (hp : ∀ l ∈ L '' Set.Icc (e / 2) e, ∀ l' ∈ L '' Set.Icc (e / 2) e, ∀ s dm x,
      C.power l s dm (.inl x) = C.power l' s dm (.inl x)) :
    Sustainable.SustainableOn C (L '' Set.Icc (e / 2) e) (u + e / 2) ∧
      OrderOfDecision C A (L '' Set.Icc (e / 2) e) compt lift (u + e / 2) = {L (e / 2)} := by
  obtain ⟨s₀⟩ := (inferInstance : Nonempty C.State)
  have floor_iff : ∀ x, e / 2 ≤ x → x ≤ e → (Floor C (u + e / 2) (L x) ↔ x = e / 2) := by
    intro x h1 h2
    constructor
    · intro hf
      have := hf s₀ d
      rw [h.d_gets x (by linarith) h2 s₀] at this
      linarith
    · rintro rfl s b
      by_cases hba : b = a
      · subst hba; rw [h.a_gets _ (by linarith) h2 s]
      · by_cases hbd : b = d
        · subst hbd; rw [h.d_gets _ (by linarith) h2 s]; linarith
        · exact hrest _ h1 h2 s b hba hbd
  have hS : Sustainable.SustainableOn C (L '' Set.Icc (e / 2) e) (u + e / 2) := by
    refine ⟨⟨L (e / 2), ⟨e / 2, ⟨le_rfl, by linarith⟩, rfl⟩, (floor_iff _ le_rfl (by linarith)).2 rfl⟩, ?_⟩
    rintro l ⟨x, ⟨h1, h2⟩, rfl⟩ t' hf
    have := hf s₀ d
    rw [h.d_gets x (by linarith) h2 s₀] at this
    linarith
  refine ⟨hS, ?_⟩
  rw [menu_at_sustainable hS hs hfree hh hp]
  ext l
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨x, ⟨h1, h2⟩, rfl⟩, hf⟩
    rw [(floor_iff x h1 h2).1 hf]
  · rintro rfl
    exact ⟨⟨e / 2, ⟨le_rfl, by linarith⟩, rfl⟩, (floor_iff _ le_rfl (by linarith)).2 rfl⟩

end Division

end Lex.ConstRangesPairs
