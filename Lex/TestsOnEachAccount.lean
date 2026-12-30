import Lex.VeilAsPrinted

namespace Lex.TestsOnEachAccount

open Finset Filter Contract MinCascade OrderInForce VeilAsPrinted BareOrderDoubt

section Tests

variable {α Θ : Type*} {n : ℕ} {t T : Fin n → α → Prop} {tests : Θ → Fin n → α → Prop} {A : Set Θ} {S : Set α} {a b l : α} {θ : Θ}

theorem dom_iff : Dom (List.ofFn t) a b ↔ (∀ i, t i a → t i b) ∧ ∃ i, t i b ∧ ¬ t i a := by
  simp only [Dom, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, exists_exists_eq_and]

theorem not_dom_self : ¬ Dom (List.ofFn t) a a := fun h => by
  obtain ⟨i, h1, h2⟩ := (dom_iff.1 h).2
  exact h2 h1

theorem dom_asymm (h : Dom (List.ofFn t) a b) : ¬ Dom (List.ofFn t) b a := fun h' => by
  obtain ⟨i, h1, h2⟩ := (dom_iff.1 h).2
  exact h2 ((dom_iff.1 h').1 i h1)

theorem pair_iff : a ∈ keptOnEach (fun θ => List.ofFn (tests θ)) A {a, b} ↔ ∃ θ ∈ A, ¬ Dom (List.ofFn (tests θ)) a b := by
  rw [mem_keptOnEach]
  refine exists_congr fun θ => and_congr_right fun _ => ⟨fun h => h.2 b (Or.inr rfl), fun h => ⟨Or.inl rfl, ?_⟩⟩
  rintro c (rfl | hc)
  · exact not_dom_self
  · rw [Set.mem_singleton_iff.1 hc]; exact h

theorem alone_iff (hA : A.Nonempty) (hne : a ≠ b) :
    keptOnEach (fun θ => List.ofFn (tests θ)) A {a, b} = {a} ↔ ∀ θ ∈ A, Dom (List.ofFn (tests θ)) b a := by
  have hb : b ∈ keptOnEach (fun θ => List.ofFn (tests θ)) A {a, b} ↔ ∃ θ ∈ A, ¬ Dom (List.ofFn (tests θ)) b a := by
    rw [Set.pair_comm]; exact pair_iff
  constructor
  · intro h θ hθ
    by_contra hd
    have := hb.2 ⟨θ, hθ, hd⟩
    rw [h] at this
    exact hne (Set.mem_singleton_iff.1 this).symm
  · intro h
    refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun c hc => ?_⟩
    · obtain ⟨θ, hθ⟩ := hA
      exact pair_iff.2 ⟨θ, hθ, dom_asymm (h θ hθ)⟩
    · rcases hc.1 with h1 | h1
      · exact h1
      · rw [Set.mem_singleton_iff.1 h1] at hc
        obtain ⟨θ, hθ, hd⟩ := hb.1 hc
        exact absurd (h θ hθ) hd

theorem kept_of_all (hθ : θ ∈ A) (hS : a ∈ S) (h : ∀ i, tests θ i a) : a ∈ keptOnEach (fun θ => List.ofFn (tests θ)) A S :=
  mem_keptOnEach.2 ⟨θ, hθ, hS, fun _ _ hd => by obtain ⟨i, -, h2⟩ := (dom_iff.1 hd).2; exact h2 (h i)⟩

theorem kept_of_older (hl : l ∈ undom (List.ofFn T) S) (hθ : θ ∈ A) (h1 : ∀ i, tests θ i l ↔ T i l) (h2 : ∀ i, ∀ a ∈ S, tests θ i a → T i a) :
    l ∈ keptOnEach (fun θ => List.ofFn (tests θ)) A S :=
  mem_keptOnEach.2 ⟨θ, hθ, hl.1, fun b hb hd => hl.2 b hb (by
    obtain ⟨h3, i, h4, h5⟩ := dom_iff.1 hd
    exact dom_iff.2 ⟨fun j hj => h2 j b hb (h3 j ((h1 j).2 hj)), i, h2 i b hb h4, fun h => h5 ((h1 i).2 h)⟩)⟩

theorem older_subset (hθ : θ ∈ A) (h : ∀ i, ∀ a ∈ S, (tests θ i a ↔ T i a)) : undom (List.ofFn T) S ⊆ keptOnEach (fun θ => List.ofFn (tests θ)) A S :=
  fun l hl => kept_of_older hl hθ (fun i => h i l hl.1) fun i a ha => (h i a ha).1

end Tests

section Pair

variable {α Θ : Type*} {tests : Θ → Fin 4 → α → Prop} {A : Set Θ} {perm ban : α}

theorem all4 {q : Fin 4 → Prop} : (∀ i, q i) ↔ q 0 ∧ q 1 ∧ q 2 ∧ q 3 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨a, b, c, d⟩ i => by fin_cases i <;> assumption⟩

theorem ex4 {q : Fin 4 → Prop} : (∃ i, q i) ↔ q 0 ∨ q 1 ∨ q 2 ∨ q 3 :=
  ⟨fun ⟨i, h⟩ => by fin_cases i <;> tauto, fun h => by rcases h with h | h | h | h <;> exact ⟨_, h⟩⟩

abbrev keptPair (tests : Θ → Fin 4 → α → Prop) (A : Set Θ) (a b : α) : Set α := keptOnEach (fun θ => List.ofFn (tests θ)) A {a, b}

theorem permission_kept (h : ∃ θ ∈ A, tests θ 1 perm ∧ ¬ tests θ 1 ban) : perm ∈ keptPair tests A perm ban := by
  obtain ⟨θ, hθ, h1, h2⟩ := h
  exact pair_iff.2 ⟨θ, hθ, fun hd => h2 ((dom_iff.1 hd).1 1 h1)⟩

theorem ban_beside_iff (hF : ∀ θ ∈ A, tests θ 1 perm) (hR : ∀ θ ∈ A, (tests θ 2 perm ↔ tests θ 2 ban)) :
    ban ∈ keptPair tests A perm ban ↔ ∃ θ ∈ A, (tests θ 0 ban ∧ ¬ tests θ 0 perm) ∨ (tests θ 3 ban ∧ ¬ tests θ 3 perm) ∨
      (tests θ 1 ban ∧ (tests θ 0 perm → tests θ 0 ban) ∧ (tests θ 3 perm → tests θ 3 ban)) := by
  unfold keptPair
  rw [Set.pair_comm, pair_iff]
  refine exists_congr fun θ => and_congr_right fun hθ => ?_
  rw [dom_iff, all4, ex4]
  have f := hF θ hθ
  have r := hR θ hθ
  tauto

theorem ban_beside_iff_of_unfree (hF : ∀ θ ∈ A, tests θ 1 perm) (hF' : ∀ θ ∈ A, ¬ tests θ 1 ban) (hR : ∀ θ ∈ A, (tests θ 2 perm ↔ tests θ 2 ban)) :
    ban ∈ keptPair tests A perm ban ↔ ∃ θ ∈ A, (tests θ 0 ban ∧ ¬ tests θ 0 perm) ∨ (tests θ 3 ban ∧ ¬ tests θ 3 perm) := by
  rw [ban_beside_iff hF hR]
  refine exists_congr fun θ => and_congr_right fun hθ => ?_
  have := hF' θ hθ
  tauto

theorem both_where_divided {θ₁ θ₂ : Θ} (h₁ : θ₁ ∈ A) (h₂ : θ₂ ∈ A) (hF : ∀ θ ∈ A, tests θ 1 perm) (hR : ∀ θ ∈ A, (tests θ 2 perm ↔ tests θ 2 ban))
    (hb : tests θ₁ 1 ban) (hn : ¬ tests θ₂ 1 ban) (h0 : tests θ₁ 0 perm → tests θ₁ 0 ban) (h3 : tests θ₁ 3 perm → tests θ₁ 3 ban) :
    keptPair tests A perm ban = {perm, ban} := by
  refine Set.Subset.antisymm (fun _ h => h.1) ?_
  rintro l (rfl | hl)
  · exact permission_kept ⟨θ₂, h₂, hF _ h₂, hn⟩
  · rw [Set.mem_singleton_iff.1 hl]
    exact (ban_beside_iff hF hR).2 ⟨θ₁, h₁, Or.inr (Or.inr ⟨hb, h0, h3⟩)⟩

theorem both_free (h0 : ∀ θ ∈ A, tests θ 0 perm ∧ tests θ 0 ban) (hF : ∀ θ ∈ A, tests θ 1 perm ∧ tests θ 1 ban) (hR : ∀ θ ∈ A, (tests θ 2 perm ↔ tests θ 2 ban)) :
    (perm ∈ keptPair tests A perm ban ↔ ∃ θ ∈ A, (tests θ 3 ban → tests θ 3 perm)) ∧ (ban ∈ keptPair tests A perm ban ↔ ∃ θ ∈ A, (tests θ 3 perm → tests θ 3 ban)) := by
  have key : ∀ x y : α, (∀ θ ∈ A, tests θ 0 x ∧ tests θ 0 y) → (∀ θ ∈ A, tests θ 1 x ∧ tests θ 1 y) → (∀ θ ∈ A, (tests θ 2 x ↔ tests θ 2 y)) →
      (y ∈ keptPair tests A x y ↔ ∃ θ ∈ A, (tests θ 3 x → tests θ 3 y)) := fun x y a b c => by
    rw [ban_beside_iff (fun θ h => (b θ h).1) c]
    refine exists_congr fun θ => and_congr_right fun hθ => ?_
    have h1 := a θ hθ
    have h2 := b θ hθ
    tauto
  refine ⟨?_, key perm ban h0 hF hR⟩
  have := key ban perm (fun θ h => (h0 θ h).symm) (fun θ h => (hF θ h).symm) fun θ h => (hR θ h).symm
  rwa [keptPair, Set.pair_comm] at this

end Pair

section Menu

variable {W : World} {C : Contract W} {Θ : Type*} {A : Set Θ} {p : Θ → C.State → ℝ} {F R : Θ → C.Law → Prop} {t : ℝ} {S : Set C.Law} {prot bare : C.Law} {θ : Θ}

def testsX (C : Contract W) (A : Set Θ) (p : Θ → C.State → ℝ) (F R : Θ → C.Law → Prop) (t : ℝ) (S : Set C.Law) (θ : Θ) : Fin 4 → C.Law → Prop :=
  ![SufferingX C p S θ, F θ, R θ, FloorAcross C A p t]

def eachX (C : Contract W) (A : Set Θ) (p : Θ → C.State → ℝ) (F R : Θ → C.Law → Prop) (t : ℝ) (S : Set C.Law) : Set C.Law :=
  keptOnEach (fun θ => List.ofFn (testsX C A p F R t S θ)) A S

theorem eachX_eq : eachX C A p F R t S = printedX C A p F R t S := by
  unfold eachX printedX testsX
  congr 1

structure Spares (C : Contract W) (p : Θ → C.State → ℝ) (prot bare : C.Law) (θ : Θ) (k : ℝ) : Prop where
  none_more : ∀ s, 0 < p θ s → ∀ b, C.suffering prot s b ≤ C.suffering bare s b
  some_less : ∃ s, 0 < p θ s ∧ ∃ b, C.suffering prot s b < C.suffering bare s b
  payer : ∀ s, 0 < p θ s → ∀ b, C.welfare prot s b < C.welfare bare s b → k ≤ C.welfare prot s b
  spared : ∃ s, 0 < p θ s ∧ ∃ b, C.welfare bare s b < k ∧ C.welfare bare s b < C.welfare prot s b

theorem supX_suffering {x y : C.Law} (hp : ∀ s, 0 ≤ p θ s) (h1 : ∀ s, 0 < p θ s → ∀ b, C.suffering x s b ≤ C.suffering y s b)
    (h2 : ∃ s, 0 < p θ s ∧ ∃ b, C.suffering x s b < C.suffering y s b) : SupX C {θ} p (negS C x) (negS C y) := by
  obtain ⟨s, hs, b, hb⟩ := h2
  refine ⟨Eventually.of_forall fun T θ' hθ' φ hφ => ?_, θ, mem_singleton_self _, id, chooser_id, (eventually_ge_atTop (W.gen b)).mono fun T hT =>
    val_lt hp (fun s h0 b => neg_le_neg (h1 s h0 b)) hs (neg_lt_neg hb) hT⟩
  obtain rfl := mem_singleton.1 hθ'
  exact val_le hp (fun s h0 b => hφ.1 (neg_le_neg (h1 s h0 b))) T

theorem not_supX_suffering {x y : C.Law} (hp : ∀ s, 0 ≤ p θ s) (h1 : ∀ s, 0 < p θ s → ∀ b, C.suffering x s b ≤ C.suffering y s b) :
    ¬ SupX C {θ} p (negS C y) (negS C x) := fun h => by
  obtain ⟨θ', hθ', φ, hφ, hT⟩ := h.2
  obtain rfl := mem_singleton.1 hθ'
  obtain ⟨T, hT⟩ := hT.exists
  exact absurd (val_le (w := negS C x) (w' := negS C y) hp (fun s h0 b => hφ.1 (neg_le_neg (h1 s h0 b))) T) (not_le.2 hT)

theorem suffering_pair {x y : C.Law} (hp : ∀ s, 0 ≤ p θ s) (h1 : ∀ s, 0 < p θ s → ∀ b, C.suffering x s b ≤ C.suffering y s b) : SufferingX C p {x, y} θ x := fun l' hl' hs => by
  rcases hl' with rfl | hl'
  · exact absurd hs (not_supX_self _)
  · rw [Set.mem_singleton_iff.1 hl'] at hs; exact absurd hs (not_supX_suffering hp h1)

structure Lessens (C : Contract W) (p : Θ → C.State → ℝ) (prot bare : C.Law) (θ : Θ) : Prop where
  none_more : ∀ s, 0 < p θ s → ∀ b, C.suffering prot s b ≤ C.suffering bare s b
  some_less : ∃ s, 0 < p θ s ∧ ∃ b, C.suffering prot s b < C.suffering bare s b
  not_as_good : ¬ (WeakX C {θ} p (C.welfare bare) (C.welfare prot) ∧ WeakX C {θ} p (C.welfare prot) (C.welfare bare))

theorem Lessens.bare_fails (h : Lessens C p prot bare θ) (hp : ∀ s, 0 ≤ p θ s) (hS : prot ∈ S) : ¬ SufferingX C p S θ bare :=
  fun hb => h.not_as_good (hb prot hS (supX_suffering hp h.none_more h.some_less))

theorem floor_of_weak {x y : C.Law} (hp : ∀ s, 0 ≤ p θ s) (h : WeakX C {θ} p (C.welfare x) (C.welfare y)) {t : ℝ} (hf : FloorX C {θ} p t y) : FloorX C {θ} p t x := fun θ' hθ' s h0 b => by
  obtain rfl := mem_singleton.1 hθ'
  by_contra hc
  have hc := not_le.1 hc
  refine not_weakX (fun θ' hθ' => by obtain rfl := mem_singleton.1 hθ'; exact hp) t (mem_singleton_self θ') (fun s h0 b => ?_) h0 ?_ h (b₀ := b)
  · rw [min_eq_right (hf θ' hθ' s h0 b)]; exact min_le_right _ _
  · rw [min_eq_right (hf θ' hθ' s h0 b), min_eq_left hc.le]; exact hc

theorem floorAcross_of_weak {x y : C.Law} (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (h : ∀ θ ∈ A, WeakX C {θ} p (C.welfare x) (C.welfare y)) (hf : FloorAcross C A p t y) : FloorAcross C A p t x :=
  fun θ hθ => floor_of_weak (hp θ hθ) (h θ hθ) (hf θ hθ)

theorem Lessens.passes (h : Lessens C p prot bare θ) (hp : ∀ s, 0 ≤ p θ s) (hS : prot ∈ S) (hF : F θ bare → F θ prot) (hR : R θ bare → R θ prot)
    (hf : FloorAcross C A p t bare → FloorAcross C A p t prot) (i : Fin 4) : testsX C A p F R t S θ i bare → testsX C A p F R t S θ i prot := by
  fin_cases i
  exacts [fun hb => absurd hb (h.bare_fails hp hS), hF, hR, hf]

theorem Lessens.dom (h : Lessens C p prot bare θ) (hp : ∀ s, 0 ≤ p θ s) (hS : prot ∈ S) (hF : F θ bare → F θ prot) (hR : R θ bare → R θ prot)
    (hf : FloorAcross C A p t bare → FloorAcross C A p t prot) (hs : SufferingX C p S θ prot) : Dom (List.ofFn (testsX C A p F R t S θ)) bare prot :=
  dom_iff.2 ⟨h.passes hp hS hF hR hf, 0, hs, h.bare_fails hp hS⟩

theorem protection_kept_wide (hθ : θ ∈ A) (hp : ∀ s, 0 ≤ p θ s) (h : Lessens C p prot bare θ) : prot ∈ eachX C A p F R t {prot, bare} :=
  pair_iff.2 ⟨θ, hθ, fun hd => h.bare_fails hp (Or.inl rfl) ((dom_iff.1 hd).1 0 (suffering_pair hp h.none_more))⟩

theorem protection_alone_wide (hA : A.Nonempty) (hne : prot ≠ bare) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hF : ∀ θ ∈ A, F θ bare → F θ prot) (hR : ∀ θ ∈ A, R θ bare → R θ prot)
    (h : ∀ θ ∈ A, Lessens C p prot bare θ) (hf : FloorAcross C A p t bare → FloorAcross C A p t prot) : eachX C A p F R t {prot, bare} = {prot} :=
  (alone_iff (tests := testsX C A p F R t {prot, bare}) hA hne).2 fun θ hθ =>
    (h θ hθ).dom (hp θ hθ) (Or.inl rfl) (hF θ hθ) (hR θ hθ) hf (suffering_pair (hp θ hθ) (h θ hθ).none_more)

theorem protection_alone_by_floor (hA : A.Nonempty) (hne : prot ≠ bare) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hF : ∀ θ ∈ A, F θ bare → F θ prot) (hR : ∀ θ ∈ A, R θ bare → R θ prot)
    (h1 : ∀ θ ∈ A, ∀ s, 0 < p θ s → ∀ b, C.suffering prot s b ≤ C.suffering bare s b) (hf : FloorAcross C A p t prot) (hn : ¬ FloorAcross C A p t bare) : eachX C A p F R t {prot, bare} = {prot} :=
  (alone_iff (tests := testsX C A p F R t {prot, bare}) hA hne).2 fun θ hθ => dom_iff.2 ⟨fun i => by
    fin_cases i
    exacts [fun _ => suffering_pair (hp θ hθ) (h1 θ hθ), hF θ hθ, hR θ hθ, fun _ => hf], 3, hf, hn⟩

theorem protection_alone_wide_iff (hA : A.Nonempty) (hne : prot ≠ bare) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hF : ∀ θ ∈ A, (F θ bare ↔ F θ prot)) (hR : ∀ θ ∈ A, (R θ bare ↔ R θ prot))
    (h1 : ∀ θ ∈ A, ∀ s, 0 < p θ s → ∀ b, C.suffering prot s b ≤ C.suffering bare s b) (h2 : ∀ θ ∈ A, ∃ s, 0 < p θ s ∧ ∃ b, C.suffering prot s b < C.suffering bare s b) :
    eachX C A p F R t {prot, bare} = {prot} ↔ (FloorAcross C A p t bare → FloorAcross C A p t prot) ∧
      ((FloorAcross C A p t prot ∧ ¬ FloorAcross C A p t bare) ∨ ∀ θ ∈ A, ¬ (WeakX C {θ} p (C.welfare bare) (C.welfare prot) ∧ WeakX C {θ} p (C.welfare prot) (C.welfare bare))) := by
  constructor
  · intro h
    have hd := (alone_iff (tests := testsX C A p F R t {prot, bare}) hA hne).1 h
    refine ⟨?_, or_iff_not_imp_left.2 fun hn θ hθ hg => ?_⟩
    · obtain ⟨θ, hθ⟩ := hA
      exact (dom_iff.1 (hd θ hθ)).1 3
    · obtain ⟨-, i, h4, h5⟩ := dom_iff.1 (hd θ hθ)
      fin_cases i
      · refine h5 fun l' hl' hs => ?_
        rcases hl' with rfl | hl'
        · exact hg
        · rw [Set.mem_singleton_iff.1 hl'] at hs; exact absurd hs (not_supX_self _)
      · exact h5 ((hF θ hθ).2 h4)
      · exact h5 ((hR θ hθ).2 h4)
      · exact hn ⟨h4, h5⟩
  · rintro ⟨hf, ⟨ha, hn⟩ | h⟩
    · exact protection_alone_by_floor hA hne hp (fun θ hθ => (hF θ hθ).1) (fun θ hθ => (hR θ hθ).1) h1 ha hn
    · exact protection_alone_wide hA hne hp (fun θ hθ => (hF θ hθ).1) (fun θ hθ => (hR θ hθ).1) (fun θ hθ => ⟨h1 θ hθ, h2 θ hθ, h θ hθ⟩) hf

variable {k : ℝ}

theorem Spares.not_weak (h : Spares C p prot bare θ k) (hp : ∀ s, 0 ≤ p θ s) : ¬ WeakX C {θ} p (C.welfare bare) (C.welfare prot) := by
  obtain ⟨s, hs, b, h1, h2⟩ := h.spared
  refine not_weakX (fun θ' hθ' => by obtain rfl := mem_singleton.1 hθ'; exact hp) k (mem_singleton_self θ) (fun s h0 b => ?_) hs ?_ (b₀ := b)
  · rcases lt_or_ge (C.welfare prot s b) (C.welfare bare s b) with h3 | h3
    · rw [min_eq_right (h.payer s h0 b h3), min_eq_right ((h.payer s h0 b h3).trans h3.le)]
    · exact min_le_min_right k h3
  · rw [min_eq_left h1.le]; exact lt_min h2 h1

theorem Spares.lessens (h : Spares C p prot bare θ k) (hp : ∀ s, 0 ≤ p θ s) : Lessens C p prot bare θ := ⟨h.none_more, h.some_less, fun hg => h.not_weak hp hg.1⟩

theorem Spares.floor (h : Spares C p prot bare θ k) {t : ℝ} (hf : FloorX C {θ} p t bare) : FloorX C {θ} p t prot := fun θ' hθ' s h0 b => by
  obtain rfl := mem_singleton.1 hθ'
  rcases lt_or_ge (C.welfare prot s b) (C.welfare bare s b) with h1 | h1
  · obtain ⟨s', hs', b', h2, -⟩ := h.spared
    exact (hf θ' hθ' s' hs' b').trans (h2.le.trans (h.payer s h0 b h1))
  · exact (hf θ' hθ' s h0 b).trans h1

theorem floor_of_spares (h : ∀ θ ∈ A, ∃ k, Spares C p prot bare θ k) (hf : FloorAcross C A p t bare) : FloorAcross C A p t prot := fun θ hθ => by
  obtain ⟨k, hk⟩ := h θ hθ
  exact hk.floor (hf θ hθ)

theorem protection_kept (hθ : θ ∈ A) (hp : ∀ s, 0 ≤ p θ s) (h : Spares C p prot bare θ k) : prot ∈ eachX C A p F R t {prot, bare} :=
  protection_kept_wide hθ hp (h.lessens hp)

theorem protection_alone_iff (hA : A.Nonempty) (hne : prot ≠ bare) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hF : ∀ θ ∈ A, F θ bare → F θ prot) (hR : ∀ θ ∈ A, R θ bare → R θ prot) :
    eachX C A p F R t {prot, bare} = {prot} ↔ ∀ θ ∈ A, (¬ ∃ k, Spares C p prot bare θ k) → Dom (List.ofFn (testsX C A p F R t {prot, bare} θ)) bare prot := by
  unfold eachX
  have e := alone_iff (tests := testsX C A p F R t {prot, bare}) hA hne
  rw [e]
  refine ⟨fun h θ hθ _ => h θ hθ, fun h θ hθ => ?_⟩
  by_cases hs : ∃ k, Spares C p prot bare θ k
  · obtain ⟨k, hk⟩ := hs
    refine (hk.lessens (hp θ hθ)).dom (hp θ hθ) (Or.inl rfl) (hF θ hθ) (hR θ hθ) ?_ (suffering_pair (hp θ hθ) hk.none_more)
    by_cases ha : ∀ θ ∈ A, ∃ k, Spares C p prot bare θ k
    · exact floor_of_spares ha
    · push Not at ha
      obtain ⟨θ', hθ', hn⟩ := ha
      exact (dom_iff.1 (h θ' hθ' (not_exists.2 hn))).1 3
  · exact h θ hθ hs

theorem protection_alone (hA : A.Nonempty) (hne : prot ≠ bare) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hF : ∀ θ ∈ A, F θ bare → F θ prot) (hR : ∀ θ ∈ A, R θ bare → R θ prot)
    (h : ∀ θ ∈ A, ∃ k, Spares C p prot bare θ k) : eachX C A p F R t {prot, bare} = {prot} :=
  (protection_alone_iff hA hne hp hF hR).2 fun θ hθ hn => absurd (h θ hθ) hn

theorem old_law_stays (hθ : θ ∈ A) (hp : ∀ s, 0 ≤ p θ s) (hs : ∀ s, 0 < p θ s → ∀ b, C.suffering bare s b ≤ C.suffering prot s b)
    (hF : F θ prot → F θ bare) (hR : R θ prot → R θ bare) (hf : FloorAcross C A p t prot → FloorAcross C A p t bare) : bare ∈ eachX C A p F R t {prot, bare} := by
  unfold eachX
  rw [Set.pair_comm]
  refine pair_iff.2 ⟨θ, hθ, fun hd => ?_⟩
  obtain ⟨i, h1, h2⟩ := (dom_iff.1 hd).2
  fin_cases i
  exacts [h2 (suffering_pair hp hs), h2 (hF h1), h2 (hR h1), h2 (hf h1)]

theorem menu_on_account_wide (h : Lessens C p prot bare θ) (hp : ∀ s, 0 ≤ p θ s) (hS : prot ∈ S) (hS' : bare ∈ S) (hF : F θ bare → F θ prot) (hR : R θ bare → R θ prot)
    (hf : FloorAcross C A p t bare → FloorAcross C A p t prot) :
    bare ∈ undom (List.ofFn (testsX C A p F R t S θ)) S ↔ prot ∈ undom (List.ofFn (testsX C A p F R t S θ)) S ∧ ¬ SufferingX C p S θ prot ∧ (F θ prot → F θ bare) ∧
      (R θ prot → R θ bare) ∧ (FloorAcross C A p t prot → FloorAcross C A p t bare) := by
  have up := h.passes (F := F) (R := R) (t := t) hp hS hF hR hf
  have carry : ∀ x y : C.Law, y ∈ S → (∀ i, testsX C A p F R t S θ i x ↔ testsX C A p F R t S θ i y) →
      x ∈ undom (List.ofFn (testsX C A p F R t S θ)) S → y ∈ undom (List.ofFn (testsX C A p F R t S θ)) S := fun x y hy e hx =>
    ⟨hy, fun c hc hd => hx.2 c hc (dom_iff.2 (by
      obtain ⟨h1, i, h2, h3⟩ := dom_iff.1 hd
      exact ⟨fun j hj => h1 j ((e j).1 hj), i, h2, fun h4 => h3 ((e i).1 h4)⟩))⟩
  constructor
  · intro hb
    have dn : ∀ i, testsX C A p F R t S θ i prot → testsX C A p F R t S θ i bare := fun i hi => by
      by_contra hn
      exact hb.2 prot hS (dom_iff.2 ⟨up, i, hi, hn⟩)
    exact ⟨carry _ _ hS (fun i => ⟨up i, dn i⟩) hb, fun h0 => h.bare_fails hp hS (dn 0 h0), dn 1, dn 2, dn 3⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine carry _ _ hS' (fun i => ⟨fun hi => ?_, up i⟩) h1
    fin_cases i
    exacts [absurd hi h2, h3 hi, h4 hi, h5 hi]

theorem menu_wide (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hS : prot ∈ S) (hF : ∀ θ ∈ A, F θ bare → F θ prot) (hR : ∀ θ ∈ A, R θ bare → R θ prot) (hf : FloorAcross C A p t bare → FloorAcross C A p t prot)
    (h : ∀ θ ∈ A, Lessens C p prot bare θ) :
    (bare ∈ eachX C A p F R t S → prot ∈ eachX C A p F R t S) ∧ ((∀ θ ∈ A, SufferingX C p S θ prot) → bare ∉ eachX C A p F R t S) := by
  constructor
  · intro hb
    obtain ⟨θ, hθ, hu⟩ := mem_keptOnEach.1 hb
    exact mem_keptOnEach.2 ⟨θ, hθ, ((menu_on_account_wide (h θ hθ) (hp θ hθ) hS hb.1 (hF θ hθ) (hR θ hθ) hf).1 hu).1⟩
  · intro hs hb
    obtain ⟨θ, hθ, hu⟩ := mem_keptOnEach.1 hb
    exact hu.2 prot hS ((h θ hθ).dom (hp θ hθ) hS (hF θ hθ) (hR θ hθ) hf (hs θ hθ))

theorem menu (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hS : prot ∈ S) (hF : ∀ θ ∈ A, F θ bare → F θ prot) (hR : ∀ θ ∈ A, R θ bare → R θ prot) (h : ∀ θ ∈ A, ∃ k, Spares C p prot bare θ k) :
    (bare ∈ eachX C A p F R t S → prot ∈ eachX C A p F R t S) ∧ ((∀ θ ∈ A, SufferingX C p S θ prot) → bare ∉ eachX C A p F R t S) :=
  menu_wide hp hS hF hR (floor_of_spares h) fun θ hθ => by obtain ⟨k, hk⟩ := h θ hθ; exact hk.lessens (hp θ hθ)

theorem old_law_falls_iff (hS : bare ∈ S) : bare ∉ eachX C A p F R t S ↔ ∀ θ ∈ A, ∃ c ∈ S, Dom (List.ofFn (testsX C A p F R t S θ)) bare c :=
  ⟨fun h => by by_contra hc; exact h ⟨hS, hc⟩, fun h hb => hb.2 h⟩

theorem further_law_wide (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hS : prot ∈ S) (hF : ∀ θ ∈ A, F θ bare → F θ prot) (hR : ∀ θ ∈ A, R θ bare → R θ prot)
    (hf : FloorAcross C A p t bare → FloorAcross C A p t prot) (h : ∀ θ ∈ A, (Lessens C p prot bare θ ∧ SufferingX C p S θ prot) ∨ ∃ c ∈ S, Dom (List.ofFn (testsX C A p F R t S θ)) bare c) :
    bare ∉ eachX C A p F R t S :=
  fun hb => hb.2 fun θ hθ => by
    rcases h θ hθ with ⟨hk, hs⟩ | hc
    · exact ⟨prot, hS, hk.dom (hp θ hθ) hS (hF θ hθ) (hR θ hθ) hf hs⟩
    · exact hc

variable {bar power : C.Law}

theorem bar_kept (hθ : θ ∈ A) (hp : ∀ s, 0 ≤ p θ s) (hs : ∀ s, 0 < p θ s → ∀ b, C.suffering bar s b ≤ C.suffering power s b)
    (hF : F θ power → F θ bar) (hR : R θ power → R θ bar) (hf : FloorAcross C A p t power → FloorAcross C A p t bar) : bar ∈ eachX C A p F R t {bar, power} := by
  refine pair_iff.2 ⟨θ, hθ, fun hd => ?_⟩
  obtain ⟨i, h1, h2⟩ := (dom_iff.1 hd).2
  fin_cases i
  exacts [h2 (suffering_pair hp hs), h2 (hF h1), h2 (hR h1), h2 (hf h1)]

theorem bar_kept_whatever (hθ : θ ∈ A) (hp : ∀ s, 0 ≤ p θ s) (hs : ∀ s, 0 < p θ s → ∀ b, C.suffering bar s b ≤ C.suffering power s b)
    (hlt : ∃ s, 0 < p θ s ∧ ∃ b, C.suffering bar s b < C.suffering power s b) (hw : ¬ (WeakX C {θ} p (C.welfare power) (C.welfare bar) ∧ WeakX C {θ} p (C.welfare bar) (C.welfare power))) : bar ∈ eachX C A p F R t {bar, power} :=
  protection_kept_wide hθ hp ⟨hs, hlt, hw⟩

theorem bar_kept_where_useless (hθ : θ ∈ A) (hp : ∀ s, 0 ≤ p θ s) (hs : ∀ s, 0 < p θ s → ∀ b, C.suffering bar s b ≤ C.suffering power s b)
    (hlt : ∃ s, 0 < p θ s ∧ ∃ b, C.suffering bar s b < C.suffering power s b) (hw : ∀ s, 0 < p θ s → ∀ b, C.welfare power s b ≤ C.welfare bar s b)
    (hwlt : ∃ s, 0 < p θ s ∧ ∃ b, C.welfare power s b < C.welfare bar s b) : bar ∈ eachX C A p F R t {bar, power} := by
  refine bar_kept_whatever hθ hp hs hlt fun h => ?_
  obtain ⟨s, h0, b, hb⟩ := hwlt
  obtain ⟨T, h1, h2⟩ := (h.1.and (eventually_ge_atTop (W.gen b))).exists
  exact absurd (h1 θ (mem_singleton_self _) id chooser_id) (not_le.2 (val_lt hp (fun s h0 b => hw s h0 b) h0 hb h2))

theorem bar_on_menu (hθ : θ ∈ A) (hS : bar ∈ S) (hs : ∀ l' ∈ S, ¬ SupX C {θ} p (negS C l') (negS C bar)) (hF : F θ bar) (hR : R θ bar) (hf : FloorAcross C A p t bar) :
    bar ∈ eachX C A p F R t S :=
  kept_of_all (tests := testsX C A p F R t S) hθ hS fun i => by
    fin_cases i
    exacts [fun l' hl' h => absurd h (hs l' hl'), hF, hR, hf]

end Menu

section InContracts

variable {W : World} {L Θ : Type*} {M : Family W L Θ} {A : Set Θ} {cap : W.Being → Prop} {compt : ∀ θ, (M.C θ).State → W.Being → Prop} {t : ℝ} {perm ban bar power : L}

theorem printedOrder_pair (hJ : M.J A cap = {perm, ban}) : printedOrder M A cap compt t = keptPair (testsAt M A cap compt t) A perm ban := by
  unfold printedOrder keptPair
  rw [hJ]

theorem bar_kept_in_contracts (hJ : M.J A cap = {bar, power}) {θ : Θ} (hθ : θ ∈ A)
    (hs : ¬ SuperiorP (M.C θ) ((M.C θ).apgProfile cap (negS (M.C θ) (M.law θ power))) ((M.C θ).apgProfile cap (negS (M.C θ) (M.law θ bar))))
    (h : ∀ i : Fin 4, i ≠ 0 → testsAt M A cap compt t θ i power → testsAt M A cap compt t θ i bar) : bar ∈ printedOrder M A cap compt t := by
  rw [printedOrder_pair hJ]
  refine pair_iff.2 ⟨θ, hθ, fun hd => ?_⟩
  obtain ⟨i, h1, h2⟩ := (dom_iff.1 hd).2
  by_cases hi : i = 0
  · subst hi
    refine h2 ?_
    rintro _ ⟨l', hl', rfl⟩ hb
    rw [hJ] at hl'
    rcases hl' with rfl | hl'
    · exact absurd hb (CoreOD.superiorP_irrefl _)
    · rw [Set.mem_singleton_iff.1 hl'] at hb; exact absurd hb hs
  · exact h2 (h i hi h1)

end InContracts

namespace Example

open BareOrderDoubt.Model

theorem alone_iff_every_account {Θ : Type*} {A : Set Θ} (hA : A.Nonempty) {p : Θ → Fin 3 → ℝ} (hp : ∀ θ s, 0 ≤ p θ s) {t : ℝ} (ht : t ≤ 1) :
    eachX (cG le_rfl) A p (fun _ _ => True) (fun _ _ => True) t {true, false} = {true} ↔ ∀ θ ∈ A, 0 < p θ 0 := by
  constructor
  · intro h θ hθ
    by_contra hn
    have h0 : ∀ s : Fin 3, 0 < p θ s → s ≠ 0 := fun s hs e => hn (e ▸ hs)
    have := old_law_stays (C := cG le_rfl) (A := A) (p := p) (F := fun _ _ => True) (R := fun _ _ => True) (t := t) (prot := true) (bare := false) hθ (hp θ)
      (fun s hs b => by
        show dG 0 false s b ≤ dG 0 true s b
        simp [dG, h0 s hs])
      (fun _ => trivial) (fun _ => trivial) fun _ _ _ _ _ s _ b => ht.trans (by
        show 1 ≤ gG false s b - dG 0 false s b
        fin_cases s <;> fin_cases b <;> norm_num [gG, dG])
    rw [h] at this
    exact Bool.false_ne_true (Set.mem_singleton_iff.1 this)
  · intro h
    refine protection_alone (C := cG le_rfl) hA (by decide) (fun θ _ => hp θ) (fun _ _ _ => trivial) (fun _ _ _ => trivial) fun θ hθ => ⟨8, fun s _ b => ?_, ⟨(0 : Fin 3), h θ hθ, (0 : Fin 5), ?_⟩, fun s _ b h1 => ?_, ⟨(0 : Fin 3), h θ hθ, (0 : Fin 5), ?_, ?_⟩⟩
    · show dG 0 true s b ≤ dG 0 false s b
      have e : dG 0 true s b = 0 := by simp [dG]
      rw [e]; unfold dG; split_ifs <;> norm_num
    · show dG 0 true 0 0 < dG 0 false 0 0
      norm_num [dG]
    · change gG true s b - dG 0 true s b < gG false s b - dG 0 false s b at h1
      show 8 ≤ gG true s b - dG 0 true s b
      by_cases h2 : b = 0
      · subst h2; by_cases h3 : s = 0 <;> norm_num [gG, dG, h3] at h1
      · by_cases h3 : b = 1 <;> norm_num [gG, dG, h2, h3]
    · show gG false 0 0 - dG 0 false 0 0 < 8
      norm_num [gG, dG]
    · show gG false 0 0 - dG 0 false 0 0 < gG true 0 0 - dG 0 true 0 0
      norm_num [gG, dG]

theorem alone_iff_some_account {Θ : Type*} {A : Set Θ} (hA : A.Nonempty) {p : Θ → Fin 3 → ℝ} (hp : ∀ θ s, 0 ≤ p θ s) {t : ℝ} (h1 : 1 < t) (h5 : t ≤ 5) :
    eachX (cG le_rfl) A p (fun _ _ => True) (fun _ _ => True) t {true, false} = {true} ↔ ∃ θ ∈ A, 0 < p θ 0 := by
  have le : ∀ (s : Fin 3) (b : Fin 5), dG 0 true s b ≤ dG 0 false s b := fun s b => by
    have e : dG 0 true s b = 0 := by simp [dG]
    rw [e]; unfold dG; split_ifs <;> norm_num
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have h0 : ∀ θ ∈ A, ∀ s : Fin 3, 0 < p θ s → s ≠ 0 := fun θ hθ s hs e => (hn θ hθ).not_gt (e ▸ hs)
    obtain ⟨θ, hθ⟩ := hA
    have := old_law_stays (C := cG le_rfl) (A := A) (p := p) (F := fun _ _ => True) (R := fun _ _ => True) (t := t) (prot := true) (bare := false) hθ (hp θ)
      (fun s hs b => by
        show dG 0 false s b ≤ dG 0 true s b
        simp [dG, h0 θ hθ s hs])
      (fun _ => trivial) (fun _ => trivial) fun _ θ' hθ' θ'' hθ'' s hs b => h5.trans (by
        obtain rfl := mem_singleton.1 hθ''
        show 5 ≤ gG false s b - dG 0 false s b
        have := h0 _ hθ' s hs
        fin_cases b <;> norm_num [gG, dG, this])
    rw [h] at this
    exact Bool.false_ne_true (Set.mem_singleton_iff.1 this)
  · rintro ⟨θ, hθ, h0⟩
    refine protection_alone_by_floor (C := cG le_rfl) hA (by decide) (fun θ _ => hp θ) (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ s _ b => le s b) (fun _ _ _ _ s _ b => h5.trans ?_) fun hf => ?_
    · show 5 ≤ gG true s b - dG 0 true s b
      fin_cases s <;> fin_cases b <;> norm_num [gG, dG]
    · have h2 : t ≤ gG false 0 0 - dG 0 false 0 0 := hf θ hθ θ (mem_singleton_self θ) (0 : Fin 3) h0 (0 : Fin 5)
      norm_num [gG, dG] at h2
      linarith

end Example

end Lex.TestsOnEachAccount
