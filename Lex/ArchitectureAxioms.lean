import Lex.Characterization

open Finset

namespace Lex.ArchitectureAxioms

open Lex.Characterization

section Choice

variable {β : Type*} [DecidableEq β] (R : β → β → Prop)

def best (M : Finset β) : Set β := {a | a ∈ M ∧ ∀ b ∈ M, R a b}

def Decides : Prop := ∀ M : Finset β, M.Nonempty → (best R M).Nonempty

def ExpansionConsistent : Prop :=
  ∀ M M' : Finset β, M ⊆ M' → ∀ a ∈ best R M, ∀ b ∈ best R M, a ∈ best R M' → b ∈ best R M'

variable {R}

theorem total_of_decides (hD : Decides R) (a b : β) : R a b ∨ R b a := by
  obtain ⟨x, hxM, hx⟩ := hD {a, b} (insert_nonempty _ _)
  rcases mem_insert.1 hxM with h | h
  · subst h; exact Or.inl (hx b (by simp))
  · rw [mem_singleton] at h; subst h; exact Or.inr (hx a (by simp))

theorem trans_of_decides (hD : Decides R) (hE : ExpansionConsistent R) (a b c : β) (hab : R a b) (hbc : R b c) :
    R a c := by
  have refl : ∀ x, R x x := fun x => (total_of_decides hD x x).elim id id
  set M' : Finset β := {a, b, c}
  have ha : a ∈ M' := by simp [M']
  have hb : b ∈ M' := by simp [M']
  have hc : c ∈ M' := by simp [M']

  have hba : b ∈ best R M' → R b a → R a c := by
    intro hbM hba
    have hsub : ({a, b} : Finset β) ⊆ M' := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [M']
    have haB : a ∈ best R {a, b} := ⟨by simp, fun y hy => by
      simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl
      · exact refl _
      · exact hab⟩
    have hbB : b ∈ best R {a, b} := ⟨by simp, fun y hy => by
      simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl
      · exact hba
      · exact refl _⟩
    exact (hE _ _ hsub b hbB a haB hbM).2 c hc
  obtain ⟨x, hxM, hx⟩ := hD M' ⟨a, ha⟩
  have hxM' : x = a ∨ x = b ∨ x = c := by simpa [M'] using hxM
  rcases hxM' with h | h | h
  · rw [h] at hx; exact hx c hc
  · rw [h] at hx; exact hba ⟨hb, hx⟩ (hx a ha)
  · rw [h] at hx

    have hsub : ({b, c} : Finset β) ⊆ M' := by
      intro y hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> simp [M']
    have hbB : b ∈ best R {b, c} := ⟨by simp, fun y hy => by
      simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl
      · exact refl _
      · exact hbc⟩
    have hcB : c ∈ best R {b, c} := ⟨by simp, fun y hy => by
      simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl
      · exact hx _ hb
      · exact refl _⟩
    have hbM : b ∈ best R M' := hE _ _ hsub c hcB b hbB ⟨hc, hx⟩
    exact hba hbM (hbM.2 a ha)

theorem decides_of_order (htot : ∀ a b, R a b ∨ R b a) (htr : ∀ a b c, R a b → R b c → R a c) : Decides R := by
  intro M hM
  induction M using Finset.induction_on with
  | empty => exact absurd hM (by simp)
  | @insert x M hx ih =>
    rcases M.eq_empty_or_nonempty with h | h
    · subst h
      exact ⟨x, by simp, fun y hy => by
        have hy' : y = x := by simpa using hy
        rw [hy']; exact (htot x x).elim id id⟩
    · obtain ⟨m, hmM, hm⟩ := ih h
      rcases htot m x with hmx | hxm
      · exact ⟨m, mem_insert_of_mem hmM, fun y hy => by
          rcases mem_insert.1 hy with rfl | hy
          · exact hmx
          · exact hm y hy⟩
      · exact ⟨x, mem_insert_self _ _, fun y hy => by
          rcases mem_insert.1 hy with rfl | hy
          · exact (htot y y).elim id id
          · exact htr _ _ _ hxm (hm y hy)⟩

omit [DecidableEq β] in

theorem expansionConsistent_of_trans (htr : ∀ a b c, R a b → R b c → R a c) : ExpansionConsistent R := by
  intro M M' hMM a haM b hbM haM'
  exact ⟨hMM hbM.1, fun c hc => htr _ _ _ (hbM.2 a haM.1) (haM'.2 c hc)⟩

theorem order_iff_decides :
    ((∀ a b, R a b ∨ R b a) ∧ ∀ a b c, R a b → R b c → R a c) ↔ Decides R ∧ ExpansionConsistent R :=
  ⟨fun h => ⟨decides_of_order h.1 h.2, expansionConsistent_of_trans h.2⟩,
    fun h => ⟨total_of_decides h.1, trans_of_decides h.1 h.2⟩⟩

end Choice

variable {n : ℕ}

theorem ordering_iff_decides (R : Ranking n) : Ordering R ↔ Decides R ∧ ExpansionConsistent R := by
  rw [← order_iff_decides]
  exact ⟨fun h => ⟨h.total, h.trans⟩, fun h => ⟨h.1, h.2⟩⟩

theorem unanimous_lex_iff (A B : Finset (Fin n)) :
    (∀ p : Fin n → ℕ, Function.Injective p → lexP p A B) ↔ B ⊆ A := by
  constructor
  · intro h i hiB
    by_contra hiA
    let p : Fin n → ℕ := fun j => if j = i then n else j.val
    have hp : Function.Injective p := by
      intro j k hjk
      simp only [p] at hjk
      split_ifs at hjk with h1 h2 h2
      · rw [h1, h2]
      · exact absurd hjk (by have := k.isLt; omega)
      · exact absurd hjk (by have := j.isLt; omega)
      · exact Fin.ext hjk
    obtain ⟨j, hj, hlt⟩ := h p hp i (mem_sdiff.2 ⟨hiB, hiA⟩)
    have hji : j ≠ i := fun e => hiA (e ▸ (mem_sdiff.1 hj).1)
    simp only [p, if_pos rfl, if_neg hji] at hlt
    have := j.isLt
    omega
  · intro h p _ i hi
    exact absurd (h (mem_sdiff.1 hi).1) (mem_sdiff.1 hi).2

def addR (w : Fin n → ℝ) : Ranking n := fun A B => ∑ i ∈ B, w i ≤ ∑ i ∈ A, w i

theorem unanimous_add_iff (A B : Finset (Fin n)) :
    (∀ w : Fin n → ℝ, (∀ i, 0 < w i) → addR w A B) ↔ B ⊆ A := by
  constructor
  · intro h i hiB
    by_contra hiA
    let w : Fin n → ℝ := fun j => if j = i then (A.card : ℝ) + 1 else 1
    have hw : ∀ j, 0 < w j := fun j => by
      simp only [w]; split_ifs
      · positivity
      · exact one_pos
    have h1 := h w hw
    have hA : ∑ j ∈ A, w j = A.card := by
      rw [Finset.sum_congr rfl (fun j hj => show w j = 1 from if_neg (fun e : j = i => hiA (e ▸ hj)))]
      simp
    have hB : w i ≤ ∑ j ∈ B, w j :=
      Finset.single_le_sum (fun j _ => (hw j).le) hiB
    have : w i = (A.card : ℝ) + 1 := if_pos rfl
    unfold addR at h1
    linarith
  · intro h w hw
    exact Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => (hw i).le

theorem unanimous_strict {A B : Finset (Fin n)} (h : A ⊂ B) {p : Fin n → ℕ} : SP (lexP p) B A :=
  ⟨fun i hi => absurd (h.1 (mem_sdiff.1 hi).1) (mem_sdiff.1 hi).2, lexP_pareto A B h⟩

theorem pareto_of_family (F : Set (Ranking n)) (hF : ∀ Q ∈ F, Ordering Q ∧ Pareto Q) {R : Ranking n}
    (hR : ∀ A B, (∀ Q ∈ F, SP Q A B) → SP R A B) : Pareto R := by
  intro A B hAB hR'
  have : SP R B A := hR B A fun Q hQ =>
    ⟨((hF Q hQ).1.total A B).resolve_left ((hF Q hQ).2 A B hAB), (hF Q hQ).2 A B hAB⟩
  exact this.2 hR'

theorem dominance_not_total (hn : 2 ≤ n) :
    ¬ ∀ A B : Finset (Fin n), (B ⊆ A ∨ A ⊆ B) := by
  intro h
  rcases h {⟨0, by omega⟩} {⟨1, by omega⟩} with h1 | h1
  · have := h1 (mem_singleton_self _); simp [Fin.ext_iff] at this
  · have := h1 (mem_singleton_self _); simp [Fin.ext_iff] at this

def countLex (p : Fin n → ℕ) : Ranking n := fun A B => B.card < A.card ∨ (A.card = B.card ∧ lexP p A B)

instance (p : Fin n → ℕ) : DecidableRel (countLex p) := fun A B => by unfold countLex; infer_instance

variable {p : Fin n → ℕ}

theorem countLex_ordering (hp : Function.Injective p) : Ordering (countLex p) where
  total A B := by
    rcases lt_trichotomy A.card B.card with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases lexP_total hp A B with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inl (Or.inl h)
  trans A B C h1 h2 := by
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e1.trans e2, lexP_trans hp A B C l1 l2⟩

theorem countLex_pareto : Pareto (countLex p) := by
  intro A B h hR
  have hc := Finset.card_lt_card h
  rcases hR with h' | ⟨e, _⟩ <;> omega

theorem card_lt_iff_sdiff (A B : Finset (Fin n)) : B.card < A.card ↔ (B \ A).card < (A \ B).card := by
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  omega

theorem card_eq_iff_sdiff (A B : Finset (Fin n)) : A.card = B.card ↔ (A \ B).card = (B \ A).card := by
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  omega

theorem countLex_separable : Separable (countLex p) := by
  intro A B
  have hs := lexP_separable (p := p) A B
  unfold countLex
  rw [card_lt_iff_sdiff A B, card_eq_iff_sdiff A B, hs]

theorem countLex_decisive : Decisive (countLex p) := by
  intro A B h1 h2
  rcases h1 with h1 | ⟨_, l1⟩ <;> rcases h2 with h2 | ⟨_, l2⟩
  · omega
  · omega
  · omega
  · exact lexP_decisive A B l1 l2

theorem countLex_priority : Priority p (countLex p) := by
  intro i j hij
  have h := lexP_priority (p := p) i j hij
  refine ⟨Or.inr ⟨by simp, h.1⟩, fun h' => ?_⟩
  rcases h' with h' | ⟨_, h'⟩
  · simp at h'
  · exact h.2 h'

theorem countLex_not_noCompensation : ¬ NoCompensation (countLex (pIdx 3)) := by
  intro h
  have := h 0 {1, 2} (by decide) (by decide) (by unfold SP; decide)
  revert this
  unfold SP
  decide

theorem addR_noCompensation_iff (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    NoCompensation (addR w) ↔
      ∀ i, (univ.filter fun j => w j < w i).Nonempty → ∑ j ∈ univ.filter (fun j => w j < w i), w j < w i := by
  have sp1 : ∀ i j, SP (addR w) {i} {j} ↔ w j < w i := fun i j => by
    simp only [SP, addR, sum_singleton, not_le]
    exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
  have spB : ∀ i B, SP (addR w) {i} B ↔ ∑ j ∈ B, w j < w i := fun i B => by
    simp only [SP, addR, sum_singleton, not_le]
    exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
  constructor
  · intro h i hne
    refine (spB i _).1 (h i _ (by simp) hne fun j hj => (sp1 i j).2 (mem_filter.1 hj).2)
  · intro h i B _ hBne hB
    have hsub : B ⊆ univ.filter fun j => w j < w i := fun j hj => mem_filter.2 ⟨mem_univ _, (sp1 i j).1 (hB j hj)⟩
    refine (spB i B).2 (lt_of_le_of_lt ?_ (h i (hBne.mono hsub)))
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => (hw j).le

theorem right_outweighed (a ε : ℝ) (hε : 0 < ε) : ∃ k : ℕ, ∀ g : Fin k → ℝ, (∀ j, ε ≤ g j) → a < ∑ j, g j := by
  obtain ⟨k, hk⟩ := Archimedean.arch a hε
  refine ⟨k + 1, fun g hg => ?_⟩
  have h1 : ∑ _j : Fin (k + 1), ε ≤ ∑ j, g j := Finset.sum_le_sum fun j _ => hg j
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 hk
  push_cast at h1
  have e : ((k : ℝ) + 1) * ε = k * ε + ε := by ring
  linarith

section Undominated

variable {α : Type*} (prof : α → Finset (Fin n))

def undominated (S : Set α) : Set α := {a | a ∈ S ∧ ∀ b ∈ S, ¬ prof a ⊂ prof b}

theorem top_subset_undominated (p : Fin n → ℕ) (S : Set α) : top prof (lexP p) S ⊆ undominated prof S :=
  fun _ ha => ⟨ha.1, fun b hb hab => lexP_pareto _ _ hab (ha.2 b hb)⟩

theorem undominated_nonempty {S : Set α} (hS : S.Finite) (hne : S.Nonempty) : (undominated prof S).Nonempty := by
  obtain ⟨a, ha, hmax⟩ := Set.exists_max_image S (fun a => (prof a).card) hS hne
  exact ⟨a, ha, fun b hb hab => absurd (hmax b hb) (not_le.2 (Finset.card_lt_card hab))⟩

theorem undominated_testPareto (M : Set α → Set α) (hM : ∀ X, M X ⊆ X) :
    TestPareto prof (fun S => M (undominated prof S)) := by
  intro S a b _ hb hba hbF
  exact ((hM _ hbF).2 a ‹a ∈ S›) hba

theorem undominated_eq_iUnion_lex (S : Set α) :
    undominated prof S = ⋃ (p : Fin n → ℕ) (_ : Function.Injective p), top prof (lexP p) S := by
  ext a
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨haS, hund⟩
    let p : Fin n → ℕ := fun i => if i ∈ prof a then n + i.val else i.val
    have hp : Function.Injective p := by
      intro i j hij
      have hi' := i.isLt
      have hj' := j.isLt
      simp only [p] at hij
      by_cases hi : i ∈ prof a
      · by_cases hj : j ∈ prof a
        · rw [if_pos hi, if_pos hj] at hij; exact Fin.ext (by omega)
        · rw [if_pos hi, if_neg hj] at hij; omega
      · by_cases hj : j ∈ prof a
        · rw [if_neg hi, if_pos hj] at hij; omega
        · rw [if_neg hi, if_neg hj] at hij; exact Fin.ext hij
    refine ⟨p, hp, haS, fun b hb i hi => ?_⟩
    rw [mem_sdiff] at hi
    have hne : ¬ prof a ⊆ prof b := fun hsub =>
      hund b hb (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun e => hi.2 (by rw [e]; exact hi.1)⟩)
    obtain ⟨j, hja, hjb⟩ := Finset.not_subset.1 hne
    refine ⟨j, mem_sdiff.2 ⟨hja, hjb⟩, ?_⟩
    show (if i ∈ prof a then n + i.val else i.val) < (if j ∈ prof a then n + j.val else j.val)
    rw [if_neg hi.2, if_pos hja]
    have := i.isLt
    omega
  · rintro ⟨p, -, ha⟩
    exact top_subset_undominated prof p S ha

theorem mem_undominated_iff_priority (S : Set α) (a : α) :
    a ∈ undominated prof S ↔ ∃ p : Fin n → ℕ, Function.Injective p ∧ a ∈ top prof (lexP p) S := by
  rw [undominated_eq_iUnion_lex]
  simp only [Set.mem_iUnion, exists_prop]

end Undominated

theorem runG_perm_eq_top {α : Type*} (t : Fin n → α → Prop) (σ : Equiv.Perm (Fin n)) (S : Set α) :
    runG S (List.ofFn (t ∘ σ)) = top (prof t) (lexP (pIdx n ∘ σ.symm)) S := by
  rw [run_ofFn]
  ext a
  simp only [top, Set.mem_setOf_eq]
  exact and_congr Iff.rfl (forall₂_congr fun b _ => lexP_prof_perm (pIdx n) σ t a b)

theorem undominated_eq_iUnion_perm {α : Type*} (t : Fin n → α → Prop) (S : Set α) :
    undominated (prof t) S = ⋃ σ : Equiv.Perm (Fin n), runG S (List.ofFn (t ∘ σ)) := by
  ext a
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨haS, hund⟩
    let f : Fin n → ℕ := fun i => if i ∈ prof t a then 0 else 1
    let σ : Equiv.Perm (Fin n) := Tuple.sort f
    have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
    refine ⟨σ, ?_⟩
    rw [runG_perm_eq_top]
    refine ⟨haS, fun b hb i hi => ?_⟩
    rw [mem_sdiff] at hi
    have hne : ¬ prof t a ⊆ prof t b := fun hsub =>
      hund b hb (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun e => hi.2 (by rw [e]; exact hi.1)⟩)
    obtain ⟨j, hja, hjb⟩ := Finset.not_subset.1 hne
    refine ⟨j, mem_sdiff.2 ⟨hja, hjb⟩, ?_⟩
    show pIdx n (σ.symm i) < pIdx n (σ.symm j)
    rw [pIdx_lt_iff]
    by_contra hle
    have hle' := hmono (not_lt.1 hle)
    have e1 : (f ∘ σ) (σ.symm i) = 1 := by
      show f (σ (σ.symm i)) = 1
      rw [Equiv.apply_symm_apply]
      exact if_neg hi.2
    have e0 : (f ∘ σ) (σ.symm j) = 0 := by
      show f (σ (σ.symm j)) = 0
      rw [Equiv.apply_symm_apply]
      exact if_pos hja
    rw [e1, e0] at hle'
    exact absurd hle' (by norm_num)
  · rintro ⟨σ, ha⟩
    rw [runG_perm_eq_top] at ha
    exact top_subset_undominated (prof t) _ S ha

end Lex.ArchitectureAxioms
