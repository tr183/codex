import Mathlib

open Finset

namespace Lex.Characterization

section Ranking

variable {n : ℕ}

abbrev Ranking (n : ℕ) := Finset (Fin n) → Finset (Fin n) → Prop

def SP (R : Ranking n) (A B : Finset (Fin n)) : Prop := R A B ∧ ¬ R B A

structure Ordering (R : Ranking n) : Prop where
  total : ∀ A B, R A B ∨ R B A
  trans : ∀ A B C, R A B → R B C → R A C

theorem Ordering.refl {R : Ranking n} (h : Ordering R) (A : Finset (Fin n)) : R A A := (h.total A A).elim id id

def Pareto (R : Ranking n) : Prop := ∀ A B, A ⊂ B → ¬ R A B

def Separable (R : Ranking n) : Prop := ∀ A B, R A B ↔ R (A \ B) (B \ A)

def Decisive (R : Ranking n) : Prop := ∀ A B, R A B → R B A → A = B

def NoCompensation (R : Ranking n) : Prop :=
  ∀ (i : Fin n) (B : Finset (Fin n)), i ∉ B → B.Nonempty → (∀ j ∈ B, SP R {i} {j}) → SP R {i} B

def Outranks (R : Ranking n) (i j : Fin n) : Prop := SP R {i} {j}

def Priority (p : Fin n → ℕ) (R : Ranking n) : Prop := ∀ i j, p i < p j → Outranks R j i

def lexP (p : Fin n → ℕ) : Ranking n := fun A B => ∀ i ∈ B \ A, ∃ j ∈ A \ B, p i < p j

instance (p : Fin n → ℕ) : DecidableRel (lexP p) := fun A B => by unfold lexP; infer_instance

variable {p : Fin n → ℕ}

theorem lexP_refl (A : Finset (Fin n)) : lexP p A A := by
  intro i hi
  simp at hi

theorem lexP_total (hp : Function.Injective p) (A B : Finset (Fin n)) : lexP p A B ∨ lexP p B A := by
  by_contra h
  rw [not_or] at h
  obtain ⟨h1, h2⟩ := h
  simp only [lexP, not_forall, not_exists, not_and, not_lt, exists_prop] at h1 h2
  obtain ⟨i, hi, hi'⟩ := h1
  obtain ⟨k, hk, hk'⟩ := h2
  have e1 := hi' k hk
  have e2 := hk' i hi
  have : i = k := hp (le_antisymm e2 e1)
  subst this
  rw [mem_sdiff] at hi hk
  exact hi.2 hk.1

theorem lexP_trans (hp : Function.Injective p) (A B C : Finset (Fin n)) (h1 : lexP p A B) (h2 : lexP p B C) :
    lexP p A C := by
  intro i hi
  rw [mem_sdiff] at hi
  have hiU : i ∈ (A \ B ∪ B \ A) ∪ (B \ C ∪ C \ B) := by
    by_cases hb : i ∈ B
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.2 ⟨hb, hi.2⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_sdiff.2 ⟨hi.1, hb⟩))
  obtain ⟨m, hmU, hmax⟩ := exists_max_image ((A \ B ∪ B \ A) ∪ (B \ C ∪ C \ B)) p ⟨i, hiU⟩
  have hA : ¬ (m ∈ B ∧ m ∉ A) := fun hm => by
    obtain ⟨j, hj, hlt⟩ := h1 m (mem_sdiff.2 hm)
    have := hmax j (mem_union_left _ (mem_union_left _ hj))
    omega
  have hC : ¬ (m ∈ C ∧ m ∉ B) := fun hm => by
    obtain ⟨j, hj, hlt⟩ := h2 m (mem_sdiff.2 hm)
    have := hmax j (mem_union_right _ (mem_union_left _ hj))
    omega
  have hmA : m ∈ A ∧ m ∉ C := by
    simp only [mem_union, mem_sdiff] at hmU
    tauto
  refine ⟨m, mem_sdiff.2 hmA, ?_⟩
  have hle := hmax i hiU
  have hne : i ≠ m := fun h => hi.2 (h ▸ hmA.1)
  have : p i ≠ p m := fun h => hne (hp h)
  omega

theorem lexP_ordering (hp : Function.Injective p) : Ordering (lexP p) :=
  ⟨lexP_total hp, lexP_trans hp⟩

theorem lexP_pareto : Pareto (lexP p) := by
  intro A B hAB h
  obtain ⟨i, hi⟩ := sdiff_nonempty.2 (not_subset_of_ssubset hAB)
  obtain ⟨j, hj, _⟩ := h i hi
  rw [sdiff_eq_empty_iff_subset.2 hAB.subset] at hj
  simp at hj

theorem lexP_congr {A B A' B' : Finset (Fin n)} (h1 : A \ B = A' \ B') (h2 : B \ A = B' \ A') :
    lexP p A B ↔ lexP p A' B' := by
  unfold lexP
  rw [h1, h2]

theorem sdiff_sdiff_sdiff (A B : Finset (Fin n)) : (A \ B) \ (B \ A) = A \ B := by
  ext x
  simp only [mem_sdiff]
  tauto

theorem lexP_separable : Separable (lexP p) := fun A B =>
  lexP_congr (sdiff_sdiff_sdiff A B).symm (sdiff_sdiff_sdiff B A).symm

theorem lexP_decisive : Decisive (lexP p) := by
  intro A B h1 h2
  by_contra hne
  have hU : (A \ B ∪ B \ A).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    apply hne
    ext x
    have hx : x ∉ A \ B ∪ B \ A := by simp [h0]
    simp only [mem_union, mem_sdiff] at hx
    tauto
  obtain ⟨m, hm, hmax⟩ := exists_max_image _ p hU
  rcases mem_union.1 hm with hm | hm
  · obtain ⟨j, hj, hlt⟩ := h2 m hm
    have := hmax j (mem_union_right _ hj)
    omega
  · obtain ⟨j, hj, hlt⟩ := h1 m hm
    have := hmax j (mem_union_left _ hj)
    omega

theorem lexP_noCompensation : NoCompensation (lexP p) := by
  intro i B hiB _ hB
  have hlt : ∀ j ∈ B, p j < p i := by
    intro j hj
    have hji : j ≠ i := fun h => hiB (h ▸ hj)
    obtain ⟨k, hk, hlt⟩ := (hB j hj).1 j (by simp [hji])
    simp only [mem_sdiff, mem_singleton] at hk
    rw [hk.1] at hlt
    exact hlt
  constructor
  · intro j hj
    rw [mem_sdiff] at hj
    exact ⟨i, by simp [hiB], hlt j hj.1⟩
  · intro h
    obtain ⟨k, hk, hlt'⟩ := h i (by simp [hiB])
    rw [mem_sdiff] at hk
    have := hlt k hk.1
    omega

theorem lexP_priority : Priority p (lexP p) := by
  intro i j hij
  have hne : j ≠ i := fun h => by subst h; omega
  constructor
  · intro x hx
    simp only [mem_sdiff, mem_singleton] at hx
    exact ⟨j, by simp [hne], by rw [hx.1]; exact hij⟩
  · intro h
    obtain ⟨y, hy, hlt⟩ := h j (by simp [hne])
    simp only [mem_sdiff, mem_singleton] at hy
    rw [hy.1] at hlt
    omega

theorem lexP_ne {q : Fin n → ℕ} {i j : Fin n} (h1 : p i < p j) (h2 : q j < q i) : lexP p ≠ lexP q := by
  intro e
  have a := (lexP_priority (p := p) i j h1).1
  have b := (lexP_priority (p := q) j i h2).2
  rw [e] at a
  exact b a

section Char

variable {R : Ranking n}

theorem ge_of_subset (hO : Ordering R) (hP : Pareto R) {X Y : Finset (Fin n)} (h : Y ⊆ X) : R X Y := by
  by_cases e : Y = X
  · subst e
    exact hO.refl _
  · exact (hO.total X Y).resolve_right (hP Y X (Finset.ssubset_iff_subset_ne.2 ⟨h, e⟩))

theorem sp_of_top (hO : Ordering R) (hP : Pareto R) (hN : NoCompensation R) {X Y : Finset (Fin n)} {m : Fin n}
    (hmX : m ∈ X) (hmY : m ∉ Y) (hY : ∀ y ∈ Y, SP R {m} {y}) : SP R X Y := by
  have h1 : R X {m} := ge_of_subset hO hP (singleton_subset_iff.2 hmX)
  have h2 : SP R {m} Y := by
    rcases Y.eq_empty_or_nonempty with e | e
    · subst e
      exact ⟨ge_of_subset hO hP (empty_subset _), hP _ _ (empty_ssubset.2 (singleton_nonempty m))⟩
    · exact hN m Y hmY e hY
  exact ⟨hO.trans _ _ _ h1 h2.1, fun h => h2.2 (hO.trans _ _ _ h h1)⟩

theorem char_priority (hp : Function.Injective p) (hO : Ordering R) (hP : Pareto R) (hS : Separable R)
    (hN : NoCompensation R) (hPr : Priority p R) (A B : Finset (Fin n)) : R A B ↔ lexP p A B := by
  rw [hS A B]
  have hd : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  constructor
  · intro h i hi
    by_contra hc
    push Not at hc
    have hiX : i ∉ A \ B := fun h' => disjoint_left.1 hd h' hi
    have : SP R (B \ A) (A \ B) := sp_of_top hO hP hN hi hiX fun j hj =>
      hPr _ _ (lt_of_le_of_ne (hc j hj) (fun e => hiX (by rw [← hp e]; exact hj)))
    exact this.2 h
  · intro h
    rcases (B \ A).eq_empty_or_nonempty with e | e
    · rw [e]
      exact ge_of_subset hO hP (empty_subset _)
    · obtain ⟨m, hm, hmax⟩ := exists_max_image (A \ B ∪ B \ A) p (e.mono subset_union_right)
      have hmX : m ∈ A \ B := by
        rcases mem_union.1 hm with hm | hm
        · exact hm
        · obtain ⟨j, hj, hlt⟩ := h m hm
          have := hmax j (mem_union_left _ hj)
          omega
      have hmY : m ∉ B \ A := fun h' => disjoint_left.1 hd hmX h'
      exact (sp_of_top hO hP hN hmX hmY fun y hy =>
        hPr _ _ (lt_of_le_of_ne (hmax y (mem_union_right _ hy)) (fun e => hmY (by rw [← hp e]; exact hy)))).1

theorem decisive_of_priority (hp : Function.Injective p) (hO : Ordering R) (hP : Pareto R) (hS : Separable R)
    (hN : NoCompensation R) (hPr : Priority p R) : Decisive R := fun A B h1 h2 =>
  lexP_decisive A B ((char_priority hp hO hP hS hN hPr A B).1 h1) ((char_priority hp hO hP hS hN hPr B A).1 h2)

theorem exists_priority (hO : Ordering R) (hD : Decisive R) : ∃ q : Fin n → ℕ, Function.Injective q ∧ Priority q R := by
  classical
  let q : Fin n → ℕ := fun i => (univ.filter fun j => SP R {i} {j}).card
  have key : ∀ i j, SP R {i} {j} → q j < q i := by
    intro i j hij
    apply card_lt_card
    have hsub : (univ.filter fun k => SP R {j} {k}) ⊆ univ.filter fun k => SP R {i} {k} := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact ⟨hO.trans _ _ _ hij.1 hk.1, fun h => hk.2 (hO.trans _ _ _ h hij.1)⟩
    refine (ssubset_iff_of_subset hsub).2 ⟨j, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      exact hij
    · rw [mem_filter]
      exact fun h => h.2.2 h.2.1
  have hsp : ∀ i j, i ≠ j → SP R {i} {j} ∨ SP R {j} {i} := by
    intro i j hne
    rcases hO.total {i} {j} with h | h
    · by_cases h' : R {j} {i}
      · exact absurd (singleton_inj.1 (hD _ _ h h')) hne
      · exact Or.inl ⟨h, h'⟩
    · by_cases h' : R {i} {j}
      · exact absurd (singleton_inj.1 (hD _ _ h' h)) hne
      · exact Or.inr ⟨h, h'⟩
  refine ⟨q, fun i j e => ?_, fun i j hij => ?_⟩
  · by_contra hne
    rcases hsp i j hne with h | h
    · have := key i j h
      omega
    · have := key j i h
      omega
  · have hne : i ≠ j := fun h => by subst h; omega
    rcases hsp i j hne with h | h
    · have := key i j h
      omega
    · exact h

theorem char_free (hO : Ordering R) (hP : Pareto R) (hS : Separable R) (hD : Decisive R) (hN : NoCompensation R) :
    ∃ q : Fin n → ℕ, Function.Injective q ∧ ∀ A B, R A B ↔ lexP q A B := by
  obtain ⟨q, hq, hPr⟩ := exists_priority hO hD
  exact ⟨q, hq, char_priority hq hO hP hS hN hPr⟩

end Char

end Ranking

section Rules

variable {n : ℕ} {α : Type*} (prof : α → Finset (Fin n))

def top (R : Ranking n) (S : Set α) : Set α := {a | a ∈ S ∧ ∀ b ∈ S, R (prof a) (prof b)}

theorem top_subset (R : Ranking n) (S : Set α) : top prof R S ⊆ S := fun _ h => h.1

theorem mem_top_univ (R : Ranking n) (a : α) : a ∈ top prof R Set.univ ↔ ∀ b, R (prof a) (prof b) := by
  simp [top]

theorem top_singleton {R : Ranking n} (hR : ∀ A, R A A) (a : α) : top prof R {a} = {a} := by
  ext x
  constructor
  · exact fun h => h.1
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨rfl, fun b hb => by rw [Set.mem_singleton_iff] at hb; rw [hb]; exact hR _⟩

theorem top_top (R : Ranking n) (S : Set α) : top prof R (top prof R S) = top prof R S := by
  ext a
  exact ⟨fun h => h.1, fun h => ⟨h, fun b hb => h.2 b hb.1⟩⟩

theorem top_of_equal {R : Ranking n} (hR : ∀ A, R A A) {S : Set α} (h : ∀ a ∈ S, ∀ b ∈ S, prof a = prof b) :
    top prof R S = S := by
  ext a
  exact ⟨fun h' => h'.1, fun ha => ⟨ha, fun b hb => by rw [h a ha b hb]; exact hR _⟩⟩

def IndepRejected (R : Ranking n) (F : Set α → Set α) : Prop := ∀ S, F S = F (top prof R S)

def CountsAmongEquals (M F : Set α → Set α) : Prop :=
  ∀ S, (∀ a ∈ S, ∀ b ∈ S, prof a = prof b) → F S = M S

def TestPareto (F : Set α → Set α) : Prop := ∀ S a b, a ∈ S → b ∈ S → prof b ⊂ prof a → b ∉ F S

structure Axioms (p : Fin n → ℕ) (M F : Set α → Set α) (R : Ranking n) : Prop where
  ordering : Ordering R
  pareto : Pareto R
  separable : Separable R
  noCompensation : NoCompensation R
  priority : Priority p R
  indep : IndepRejected prof R F
  counts : CountsAmongEquals prof M F

def orderRule (p : Fin n → ℕ) (M : Set α → Set α) (S : Set α) : Set α := M (top prof (lexP p) S)

theorem orderRule_axioms {p : Fin n → ℕ} (hp : Function.Injective p) (M : Set α → Set α) :
    Axioms prof p M (orderRule prof p M) (lexP p) where
  ordering := lexP_ordering hp
  pareto := lexP_pareto
  separable := lexP_separable
  noCompensation := lexP_noCompensation
  priority := lexP_priority
  indep S := by unfold orderRule; rw [top_top]
  counts S h := by unfold orderRule; rw [top_of_equal prof lexP_refl h]

theorem unique {p : Fin n → ℕ} (hp : Function.Injective p) {M F : Set α → Set α} {R : Ranking n}
    (h : Axioms prof p M F R) (S : Set α) : F S = orderRule prof p M S := by
  have hR : R = lexP p := funext fun A => funext fun B => propext
    (char_priority hp h.ordering h.pareto h.separable h.noCompensation h.priority A B)
  have hD := decisive_of_priority hp h.ordering h.pareto h.separable h.noCompensation h.priority
  rw [h.indep S, h.counts _ fun a (ha : a ∈ top prof R S) b (hb : b ∈ top prof R S) =>
    hD _ _ (ha.2 b hb.1) (hb.2 a ha.1), hR]
  rfl

theorem characterization {p : Fin n → ℕ} (hp : Function.Injective p) (M F : Set α → Set α) :
    (∃ R, Axioms prof p M F R) ↔ F = orderRule prof p M :=
  ⟨fun ⟨_, h⟩ => funext (unique prof hp h), fun e => ⟨lexP p, by rw [e]; exact orderRule_axioms prof hp M⟩⟩

theorem orderRule_testPareto {p : Fin n → ℕ} {M : Set α → Set α} (hM : ∀ X, M X ⊆ X) :
    TestPareto prof (orderRule prof p M) := by
  intro S a b ha _ hab hb
  exact lexP_pareto _ _ hab ((hM _ hb).2 a ha)

theorem topRule_indep_counts {R : Ranking n} (hR : ∀ A, R A A) (M : Set α → Set α) :
    IndepRejected prof R (fun S => M (top prof R S)) ∧ CountsAmongEquals prof M (fun S => M (top prof R S)) :=
  ⟨fun S => by simp only [top_top], fun S h => by simp only [top_of_equal prof hR h]⟩

end Rules

section Run

variable {α : Type*}

def fo (S : Set α) (P : α → Prop) : Set α := {l | l ∈ S ∧ (P l ∨ ∀ l' ∈ S, ¬ P l')}

def runG (S : Set α) : List (α → Prop) → Set α
  | [] => S
  | P :: Ps => runG (fo S P) Ps

def lexGe : List (α → Prop) → α → α → Prop
  | [], _, _ => True
  | P :: Ps, a, b => (P a ∧ ¬ P b) ∨ ((P a ↔ P b) ∧ lexGe Ps a b)

theorem runG_eq (Ps : List (α → Prop)) : ∀ S, runG S Ps = {a | a ∈ S ∧ ∀ b ∈ S, lexGe Ps a b} := by
  induction Ps with
  | nil =>
    intro S
    ext a
    simp [runG, lexGe]
  | cons P Ps ih =>
    intro S
    rw [runG, ih]
    ext a
    simp only [Set.mem_setOf_eq, fo, lexGe]
    by_cases hex : ∃ l ∈ S, P l
    · obtain ⟨l0, hl0, hp0⟩ := hex
      constructor
      · rintro ⟨⟨haS, hPa⟩, hall⟩
        have hPa : P a := hPa.resolve_right (fun h => h l0 hl0 hp0)
        refine ⟨haS, fun b hb => ?_⟩
        by_cases hPb : P b
        · exact Or.inr ⟨iff_of_true hPa hPb, hall b ⟨hb, Or.inl hPb⟩⟩
        · exact Or.inl ⟨hPa, hPb⟩
      · rintro ⟨haS, hall⟩
        have hPa : P a := by
          rcases hall l0 hl0 with h | h
          · exact h.1
          · exact h.1.2 hp0
        refine ⟨⟨haS, Or.inl hPa⟩, fun b hb => ?_⟩
        rcases hall b hb.1 with h | h
        · exact absurd (hb.2.resolve_right (fun h' => h' l0 hl0 hp0)) h.2
        · exact h.2
    · push Not at hex
      constructor
      · rintro ⟨⟨haS, _⟩, hall⟩
        exact ⟨haS, fun b hb => Or.inr ⟨iff_of_false (hex a haS) (hex b hb), hall b ⟨hb, Or.inr hex⟩⟩⟩
      · rintro ⟨haS, hall⟩
        refine ⟨⟨haS, Or.inr hex⟩, fun b hb => ?_⟩
        rcases hall b hb.1 with h | h
        · exact absurd h.1 (hex a haS)
        · exact h.2

theorem lexGe_ofFn {n : ℕ} (t : Fin n → α → Prop) (a b : α) :
    lexGe (List.ofFn t) a b ↔ ∀ i, t i b → ¬ t i a → ∃ j, t j a ∧ ¬ t j b ∧ j < i := by
  induction n with
  | zero => simp [lexGe]
  | succ n ih =>
    rw [List.ofFn_succ, lexGe, ih (fun i => t i.succ)]
    constructor
    · rintro (⟨ha, hb⟩ | ⟨hab, h⟩) i hib hia
      · refine ⟨0, ha, hb, ?_⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
        · exact absurd hib hb
        · exact Fin.succ_pos k
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
        · exact absurd (hab.2 hib) hia
        · obtain ⟨j, hja, hjb, hjk⟩ := h k hib hia
          exact ⟨j.succ, hja, hjb, Fin.succ_lt_succ_iff.2 hjk⟩
    · intro h
      by_cases ha : t 0 a
      · by_cases hb : t 0 b
        · refine Or.inr ⟨iff_of_true ha hb, fun k hkb hka => ?_⟩
          obtain ⟨j, hja, hjb, hjk⟩ := h k.succ hkb hka
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · exact absurd hb hjb
          · exact ⟨j', hja, hjb, Fin.succ_lt_succ_iff.1 hjk⟩
        · exact Or.inl ⟨ha, hb⟩
      · have hb : ¬ t 0 b := fun hb => by
          obtain ⟨j, _, _, hj⟩ := h 0 hb ha
          exact absurd hj (Fin.not_lt_zero j)
        refine Or.inr ⟨iff_of_false ha hb, fun k hkb hka => ?_⟩
        obtain ⟨j, hja, hjb, hjk⟩ := h k.succ hkb hka
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact absurd hja ha
        · exact ⟨j', hja, hjb, Fin.succ_lt_succ_iff.1 hjk⟩

noncomputable def prof {n : ℕ} (t : Fin n → α → Prop) (a : α) : Finset (Fin n) := by
  classical exact univ.filter fun i => t i a

theorem mem_prof {n : ℕ} {t : Fin n → α → Prop} {a : α} {i : Fin n} : i ∈ prof t a ↔ t i a := by
  unfold prof
  simp

def pIdx (n : ℕ) (i : Fin n) : ℕ := n - i.val

theorem pIdx_injective (n : ℕ) : Function.Injective (pIdx n) := by
  intro i j h
  unfold pIdx at h
  have := i.isLt
  have := j.isLt
  exact Fin.ext (by omega)

theorem pIdx_lt_iff {n : ℕ} (i j : Fin n) : pIdx n i < pIdx n j ↔ j < i := by
  unfold pIdx
  have := i.isLt
  have := j.isLt
  rw [Fin.lt_iff_val_lt_val]
  omega

theorem lexP_prof {n : ℕ} (q : Fin n → ℕ) (t : Fin n → α → Prop) (a b : α) :
    lexP q (prof t a) (prof t b) ↔ ∀ i, t i b → ¬ t i a → ∃ j, t j a ∧ ¬ t j b ∧ q i < q j := by
  unfold lexP
  constructor
  · intro h i hib hia
    obtain ⟨j, hj, hlt⟩ := h i (mem_sdiff.2 ⟨mem_prof.2 hib, fun h' => hia (mem_prof.1 h')⟩)
    rw [mem_sdiff, mem_prof, mem_prof] at hj
    exact ⟨j, hj.1, hj.2, hlt⟩
  · intro h i hi
    rw [mem_sdiff, mem_prof, mem_prof] at hi
    obtain ⟨j, hja, hjb, hlt⟩ := h i hi.1 hi.2
    exact ⟨j, mem_sdiff.2 ⟨mem_prof.2 hja, fun h' => hjb (mem_prof.1 h')⟩, hlt⟩

theorem run_ofFn {n : ℕ} (t : Fin n → α → Prop) (S : Set α) :
    runG S (List.ofFn t) = top (prof t) (lexP (pIdx n)) S := by
  rw [runG_eq]
  ext a
  simp only [Set.mem_setOf_eq, top]
  refine and_congr Iff.rfl (forall₂_congr fun b _ => ?_)
  rw [lexGe_ofFn, lexP_prof]
  refine forall_congr' fun i => imp_congr_right fun _ => imp_congr_right fun _ => exists_congr fun j => ?_
  rw [pIdx_lt_iff]

theorem lexP_prof_perm {n : ℕ} (q : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (t : Fin n → α → Prop) (a b : α) :
    lexP q (prof (t ∘ σ) a) (prof (t ∘ σ) b) ↔ lexP (q ∘ σ.symm) (prof t a) (prof t b) := by
  rw [lexP_prof, lexP_prof]
  constructor
  · intro h i hib hia
    obtain ⟨j, hja, hjb, hlt⟩ := h (σ.symm i) (by simpa using hib) (by simpa using hia)
    exact ⟨σ j, hja, hjb, by simpa using hlt⟩
  · intro h i hib hia
    obtain ⟨j, hja, hjb, hlt⟩ := h (σ i) hib hia
    exact ⟨σ.symm j, by simpa using hja, by simpa using hjb, by simpa using hlt⟩

theorem runG_pair_of_agree {a b : α} : ∀ (Ps : List (α → Prop)), (∀ P ∈ Ps, (P a ↔ P b)) →
    runG ({a, b} : Set α) Ps = {a, b}
  | [], _ => rfl
  | P :: Ps, h => by
    have hP := h P List.mem_cons_self
    have e : fo ({a, b} : Set α) P = {a, b} := by
      ext x
      simp only [fo, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · exact fun hx => hx.1
      · intro hx
        refine ⟨hx, ?_⟩
        by_cases hpa : P a
        · rcases hx with rfl | rfl
          · exact Or.inl hpa
          · exact Or.inl (hP.1 hpa)
        · refine Or.inr fun l hl => ?_
          rcases hl with rfl | rfl
          · exact hpa
          · exact fun hb => hpa (hP.2 hb)
    rw [runG, e]
    exact runG_pair_of_agree Ps fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)

theorem runG_singleton (b : α) : ∀ Ps : List (α → Prop), runG ({b} : Set α) Ps = {b}
  | [] => rfl
  | P :: Ps => by
    have e : fo ({b} : Set α) P = {b} := by
      ext x
      simp only [fo, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · exact fun hx => hx.1
      · rintro rfl
        by_cases h : P x
        · exact ⟨rfl, Or.inl h⟩
        · exact ⟨rfl, Or.inr fun l hl => hl ▸ h⟩
    rw [runG, e]
    exact runG_singleton b Ps

end Run

section Count

variable {α : Type*}

def unbG (beats : α → α → Prop) (S : Set α) (l : α) : Prop := ∀ l' ∈ S, ¬ beats l' l

def majG (beats : α → α → Prop) (S : Set α) : Set α := fo S (unbG beats S)

theorem majG_subset (beats : α → α → Prop) (S : Set α) : majG beats S ⊆ S := fun _ h => h.1

theorem majG_pair {beats : α → α → Prop} {a b : α} (hba : beats b a) (hab : ¬ beats a b) (hbb : ¬ beats b b) :
    majG beats {a, b} = {b} := by
  have hunb : unbG beats {a, b} b := by
    intro l hl
    rcases hl with rfl | rfl
    · exact hab
    · exact hbb
  ext x
  constructor
  · rintro ⟨hx, h⟩
    rcases hx with rfl | hx
    · rcases h with h | h
      · exact absurd hba (h b (Or.inr rfl))
      · exact absurd hunb (h b (Or.inr rfl))
    · exact hx
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨Or.inr rfl, Or.inl hunb⟩

theorem fo_singleton (P : α → Prop) (b : α) : fo ({b} : Set α) P = {b} := by
  ext x
  simp only [fo, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · exact fun hx => hx.1
  · rintro rfl
    by_cases h : P x
    · exact ⟨rfl, Or.inl h⟩
    · exact ⟨rfl, Or.inr fun l hl => hl ▸ h⟩

theorem unbG_univ {beats : α → α → Prop} {x : α} : unbG beats Set.univ x ↔ ∀ l, ¬ beats l x := by
  simp [unbG]

theorem count_before_overrides (pre post : List (α → Prop)) {beats : α → α → Prop} {a b : α}
    (hagree : ∀ P ∈ pre, (P a ↔ P b)) (hba : beats b a) (hab : ¬ beats a b) (hbb : ¬ beats b b) :
    runG (majG beats (runG ({a, b} : Set α) pre)) post = {b} := by
  rw [runG_pair_of_agree pre hagree, majG_pair hba hab hbb, runG_singleton]

end Count

namespace Rivals

def prof2 : Fin 2 → Finset (Fin 1) := ![{0}, ∅]

def beats2 (a b : Fin 2) : Prop := a = 1 ∧ b = 0

def majFirst (S : Set (Fin 2)) : Set (Fin 2) := top prof2 (lexP (pIdx 1)) (majG beats2 S)

instance : DecidableRel beats2 := fun a b => by unfold beats2; infer_instance

theorem prof2_ssubset : prof2 1 ⊂ prof2 0 := by decide

theorem maj2_univ : majG beats2 Set.univ = {1} := by
  ext x
  simp only [majG, fo, Set.mem_setOf_eq, Set.mem_univ, true_and, unbG_univ, Set.mem_singleton_iff]
  revert x
  decide

theorem top2_univ : top prof2 (lexP (pIdx 1)) Set.univ = {0} := by
  ext x
  rw [mem_top_univ, Set.mem_singleton_iff]
  revert x
  decide

theorem majFirst_differs :
    majFirst Set.univ = {1} ∧ orderRule prof2 (pIdx 1) (majG beats2) Set.univ = {0} ∧
      ¬ TestPareto prof2 majFirst := by
  have hm1 : majFirst Set.univ = {1} := by
    unfold majFirst
    rw [maj2_univ, top_singleton prof2 lexP_refl]
  refine ⟨hm1, by unfold orderRule majG; rw [top2_univ, fo_singleton], fun h => ?_⟩
  have := h Set.univ 0 1 trivial trivial prof2_ssubset
  rw [hm1] at this
  exact this rfl

theorem majFirst_counts : CountsAmongEquals prof2 (majG beats2) majFirst := by
  intro S h
  unfold majFirst
  exact top_of_equal prof2 lexP_refl fun a ha b hb => h a (majG_subset _ _ ha) b (majG_subset _ _ hb)

theorem majFirst_not_axioms : ¬ ∃ R, Axioms prof2 (pIdx 1) (majG beats2) majFirst R := by
  rintro ⟨R, h⟩
  have := unique prof2 (pIdx_injective 1) h Set.univ
  rw [majFirst_differs.1, majFirst_differs.2.1] at this
  have h0 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := by rw [← this]; rfl
  exact absurd (Set.mem_singleton_iff.1 h0) (by decide)

def prof3 : Fin 3 → Finset (Fin 1) := ![{0}, {0}, ∅]

def beats3 (a b : Fin 3) : Prop := a = 2 ∧ b = 0

instance : DecidableRel beats3 := fun a b => by unfold beats3; infer_instance

def wholeCount (S : Set (Fin 3)) : Set (Fin 3) :=
  fo (top prof3 (lexP (pIdx 1)) S) (unbG beats3 S)

theorem top3_univ : top prof3 (lexP (pIdx 1)) Set.univ = {0, 1} := by
  ext x
  rw [mem_top_univ, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x
  decide

theorem wholeCount_props :
    CountsAmongEquals prof3 (majG beats3) wholeCount ∧ TestPareto prof3 wholeCount ∧
      wholeCount Set.univ = {1} ∧ orderRule prof3 (pIdx 1) (majG beats3) Set.univ = {0, 1} := by
  refine ⟨fun S h => ?_, fun S a b ha hb hab hbF => ?_, ?_, ?_⟩
  · unfold wholeCount majG
    rw [top_of_equal prof3 lexP_refl h]
  · exact lexP_pareto _ _ hab (hbF.1.2 a ha)
  · unfold wholeCount
    rw [top3_univ]
    ext x
    simp only [fo, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, unbG_univ]
    revert x
    decide
  · unfold orderRule
    rw [top3_univ]
    ext x
    simp only [majG, fo, unbG, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    revert x
    decide

theorem wholeCount_not_axioms : ¬ ∃ R, Axioms prof3 (pIdx 1) (majG beats3) wholeCount R := by
  rintro ⟨R, h⟩
  have := unique prof3 (pIdx_injective 1) h Set.univ
  rw [wholeCount_props.2.2.1, wholeCount_props.2.2.2] at this
  have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := by rw [this]; exact Or.inl rfl
  exact absurd (Set.mem_singleton_iff.1 h0) (by decide)

def profC : Fin 2 → Finset (Fin 1) := fun _ => ∅

def topRule (S : Set (Fin 2)) : Set (Fin 2) := top profC (lexP (pIdx 1)) S

theorem topRule_props : IndepRejected profC (lexP (pIdx 1)) topRule ∧ topRule Set.univ = Set.univ ∧
    orderRule profC (pIdx 1) (majG beats2) Set.univ = {1} := by
  have ht : top profC (lexP (pIdx 1)) Set.univ = Set.univ := top_of_equal profC lexP_refl fun _ _ _ _ => rfl
  refine ⟨fun S => by unfold topRule; rw [top_top], ht, ?_⟩
  unfold orderRule
  rw [ht, maj2_univ]

theorem topRule_not_axioms : ¬ ∃ R, Axioms profC (pIdx 1) (majG beats2) topRule R := by
  rintro ⟨R, h⟩
  have := unique profC (pIdx_injective 1) h Set.univ
  rw [topRule_props.2.1, topRule_props.2.2] at this
  have h0 : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := by rw [← this]; trivial
  exact absurd (Set.mem_singleton_iff.1 h0) (by decide)

end Rivals

namespace Witness

theorem pair_reveals {n : ℕ} {R : Ranking n} (hR : ∀ A, R A A) (A B : Finset (Fin n)) :
    A ∈ top id R ({A, B} : Set (Finset (Fin n))) ↔ R A B := by
  constructor
  · intro h
    exact h.2 B (Or.inr rfl)
  · intro h
    refine ⟨Or.inl rfl, fun C hC => ?_⟩
    rcases hC with rfl | rfl
    · exact hR _
    · exact h

instance : DecidableRel (SP (lexP (pIdx 3))) := fun A B => by unfold SP; infer_instance

def rO : Ranking 3 := fun A B =>
  if A \ B = {1} ∧ B \ A = {0, 2} then True else if A \ B = {0, 2} ∧ B \ A = {1} then False else lexP (pIdx 3) A B

instance : DecidableRel rO := fun A B => by unfold rO; infer_instance
instance : DecidableRel (SP rO) := fun A B => by unfold SP; infer_instance

theorem rO_props : (∀ A B, rO A B ∨ rO B A) ∧ ¬ (∀ A B C, rO A B → rO B C → rO A C) ∧ Pareto rO ∧ Separable rO ∧
    NoCompensation rO ∧ Priority (pIdx 3) rO ∧ (∀ A, rO A A) ∧ rO {1} {0, 2} ∧ ¬ lexP (pIdx 3) {1} {0, 2} := by
  refine ⟨by decide, fun h => ?_, by unfold Pareto; decide, by unfold Separable; decide,
    by unfold NoCompensation; decide, by unfold Priority Outranks; decide, by decide, by decide, by decide⟩
  exact absurd (h {0, 2} {0} {1} (by decide) (by decide)) (by decide)

def rP : Ranking 3 := fun A B => lexP (pIdx 3) (symmDiff A {2}) (symmDiff B {2})

instance : DecidableRel rP := fun A B => by unfold rP; infer_instance
instance : DecidableRel (SP rP) := fun A B => by unfold SP; infer_instance

theorem rP_ordering : Ordering rP :=
  ⟨fun A B => lexP_total (pIdx_injective 3) _ _, fun A B C => lexP_trans (pIdx_injective 3) _ _ _⟩

theorem rP_props : ¬ Pareto rP ∧ Separable rP ∧ NoCompensation rP ∧ Priority (pIdx 3) rP ∧ rP ∅ {2} ∧
    ¬ lexP (pIdx 3) ∅ {2} := by
  refine ⟨fun h => h ∅ {2} (by decide) (by decide), by unfold Separable; decide, by unfold NoCompensation; decide,
    by unfold Priority Outranks; decide, by decide, by decide⟩

theorem score_ordering {n : ℕ} (r : Finset (Fin n) → ℕ) : Ordering (fun A B => r B ≤ r A) :=
  ⟨fun A B => le_total _ _, fun _ _ _ h1 h2 => le_trans h2 h1⟩

def lexScore (A : Finset (Fin 3)) : ℕ := ∑ i ∈ A, ![4, 2, 1] i

def sS (A : Finset (Fin 3)) : ℕ := if A = {0, 2} then 6 else if A = {0, 1} then 5 else lexScore A

def rS : Ranking 3 := fun A B => sS B ≤ sS A

instance : DecidableRel rS := fun A B => by unfold rS; infer_instance
instance : DecidableRel (SP rS) := fun A B => by unfold SP; infer_instance

theorem rS_props : Ordering rS ∧ Pareto rS ∧ ¬ Separable rS ∧ NoCompensation rS ∧ Priority (pIdx 3) rS ∧
    rS {0, 2} {0, 1} ∧ ¬ lexP (pIdx 3) {0, 2} {0, 1} := by
  refine ⟨score_ordering sS, by unfold Pareto; decide, fun h => ?_, by unfold NoCompensation; decide,
    by unfold Priority Outranks; decide, by decide, by decide⟩
  exact absurd ((h {0, 2} {0, 1}).1 (by decide)) (by decide)

def sN (A : Finset (Fin 3)) : ℕ := ∑ i ∈ A, ![4, 3, 2] i

def rN : Ranking 3 := fun A B => sN B ≤ sN A

instance : DecidableRel rN := fun A B => by unfold rN; infer_instance
instance : DecidableRel (SP rN) := fun A B => by unfold SP; infer_instance

theorem rN_props : Ordering rN ∧ Pareto rN ∧ Separable rN ∧ ¬ NoCompensation rN ∧ Priority (pIdx 3) rN ∧
    rN {1, 2} {0} ∧ ¬ lexP (pIdx 3) {1, 2} {0} := by
  refine ⟨score_ordering sN, by unfold Pareto; decide, by unfold Separable; decide, fun h => ?_,
    by unfold Priority Outranks; decide, by decide, by decide⟩
  exact absurd (h 0 {1, 2} (by decide) (by decide) (by decide)) (by decide)

theorem swap_props :
    Ordering (lexP (pIdx 3 ∘ Equiv.swap 0 1)) ∧ Outranks (lexP (pIdx 3 ∘ Equiv.swap 0 1)) 1 0 ∧
      (∀ i j : Fin 3, i < j → (i, j) ≠ (0, 1) → Outranks (lexP (pIdx 3 ∘ Equiv.swap 0 1)) i j) := by
  have hinj : Function.Injective (pIdx 3 ∘ Equiv.swap 0 1) := (pIdx_injective 3).comp (Equiv.injective _)
  refine ⟨lexP_ordering hinj, lexP_priority _ _ (by decide), fun i j hij hne => lexP_priority _ _ ?_⟩
  revert i j
  decide

end Witness

end Lex.Characterization
