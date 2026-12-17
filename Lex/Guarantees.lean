import Lex.Axioms
import Mathlib.Combinatorics.SetFamily.LYM

noncomputable section

open Classical

namespace Lex

namespace Guarantees

open MinCascade

variable {α : Type*}

def prof (Q : Fin 3 → α → Prop) (l : α) : Finset (Fin 3) := Finset.univ.filter (fun i => Q i l)

def tests (Q : Fin 3 → α → Prop) (P : α → Prop) : List (α → Prop) := [Q 0, Q 1, Q 2, P]

def MaxComb (Q : Fin 3 → α → Prop) (S : Set α) (B : Finset (Fin 3)) : Prop :=
  (∃ l ∈ S, prof Q l = B) ∧ ∀ l ∈ S, B ⊆ prof Q l → prof Q l = B

def group (Q : Fin 3 → α → Prop) (S : Set α) (B : Finset (Fin 3)) : Set α := {l | l ∈ S ∧ prof Q l = B}

theorem prof_eq_iff (Q : Fin 3 → α → Prop) (a b : α) :
    prof Q a = prof Q b ↔ ∀ i, (Q i a ↔ Q i b) := by
  simp [prof, Finset.ext_iff]

theorem prof_subset_iff (Q : Fin 3 → α → Prop) (a b : α) :
    prof Q a ⊆ prof Q b ↔ ∀ i, Q i a → Q i b := by
  simp [prof, Finset.subset_iff]

theorem forall_fin3 {p : Fin 3 → Prop} : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

theorem exists_fin3 {p : Fin 3 → Prop} : (∃ i, p i) ↔ p 0 ∨ p 1 ∨ p 2 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

theorem dom_iff (Q : Fin 3 → α → Prop) (P : α → Prop) (a b : α) :
    Dom (tests Q P) a b ↔
      prof Q a ⊆ prof Q b ∧ (P a → P b) ∧ (prof Q a ≠ prof Q b ∨ (P b ∧ ¬ P a)) := by
  have hne : prof Q a ⊆ prof Q b → (prof Q a ≠ prof Q b ↔ ∃ i, Q i b ∧ ¬ Q i a) := by
    intro hs
    rw [prof_subset_iff] at hs
    constructor
    · intro h
      by_contra hc
      push Not at hc
      apply h
      ext i
      simp only [prof, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hs i, hc i⟩
    · rintro ⟨i, hb, ha⟩ h
      have : i ∈ prof Q b := by simp [prof, hb]
      rw [← h] at this
      simp [prof] at this
      exact ha this
  simp only [Dom, tests, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro ⟨⟨h0, h1, h2, hp⟩, hx⟩
    have hs : prof Q a ⊆ prof Q b := (prof_subset_iff Q a b).2 (forall_fin3.2 ⟨h0, h1, h2⟩)
    refine ⟨hs, hp, ?_⟩
    rw [hne hs, exists_fin3]
    rcases hx with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr h
  · rintro ⟨hs, hp, hx⟩
    have h3 := forall_fin3.1 ((prof_subset_iff Q a b).1 hs)
    refine ⟨⟨h3.1, h3.2.1, h3.2.2, hp⟩, ?_⟩
    rcases hx with h | h
    · rw [hne hs, exists_fin3] at h
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem exists_maxComb_above (Q : Fin 3 → α → Prop) {S : Set α} {l : α} (hl : l ∈ S) :
    ∃ B, MaxComb Q S B ∧ prof Q l ⊆ B := by
  have hfin : ({B | ∃ l ∈ S, prof Q l = B} : Set (Finset (Fin 3))).Finite := Set.toFinite _
  obtain ⟨B, hle, hmax⟩ := hfin.exists_le_maximal (a := prof Q l) ⟨l, hl, rfl⟩
  refine ⟨B, ⟨hmax.1, fun l' hl' hB => ?_⟩, hle⟩
  exact le_antisymm (hmax.2 ⟨l', hl', rfl⟩ hB) hB

theorem dom_of_maxComb {Q : Fin 3 → α → Prop} {P : α → Prop} {S : Set α} {B : Finset (Fin 3)}
    (hB : MaxComb Q S B) {a b : α} (ha : a ∈ group Q S B) (hb : b ∈ S) (hd : Dom (tests Q P) a b) :
    prof Q b = B ∧ P b ∧ ¬ P a := by
  rw [dom_iff] at hd
  obtain ⟨hs, _, hx⟩ := hd
  have hbB : prof Q b = B := hB.2 b hb (ha.2 ▸ hs)
  refine ⟨hbB, ?_⟩
  rcases hx with h | h
  · exact absurd (ha.2.trans hbB.symm) h
  · exact h

theorem mem_undom_of_maxComb {Q : Fin 3 → α → Prop} {P : α → Prop} {S : Set α} {B : Finset (Fin 3)}
    (hB : MaxComb Q S B) {a : α} (ha : a ∈ group Q S B) (h : P a ∨ ∀ l ∈ group Q S B, ¬ P l) :
    a ∈ undom (tests Q P) S := by
  refine ⟨ha.1, fun b hb hd => ?_⟩
  obtain ⟨hbB, hPb, hPa⟩ := dom_of_maxComb hB ha hb hd
  rcases h with h | h
  · exact hPa h
  · exact h b ⟨hb, hbB⟩ hPb

theorem exists_permitted_in_group {Q : Fin 3 → α → Prop} (P : α → Prop) {S : Set α} {B : Finset (Fin 3)}
    (hB : MaxComb Q S B) : ∃ a ∈ group Q S B, a ∈ undom (tests Q P) S := by
  by_cases h : ∃ l ∈ group Q S B, P l
  · obtain ⟨l, hl, hP⟩ := h
    exact ⟨l, hl, mem_undom_of_maxComb hB hl (Or.inl hP)⟩
  · push Not at h
    obtain ⟨l, hlS, hlB⟩ := hB.1
    exact ⟨l, ⟨hlS, hlB⟩, mem_undom_of_maxComb hB ⟨hlS, hlB⟩ (Or.inr h)⟩

theorem group_permitted_of_no_witness {Q : Fin 3 → α → Prop} {P : α → Prop} {S : Set α} {B : Finset (Fin 3)}
    (hB : MaxComb Q S B) (h : ∀ l ∈ group Q S B, ¬ P l) : group Q S B ⊆ undom (tests Q P) S :=
  fun _ ha => mem_undom_of_maxComb hB ha (Or.inr h)

theorem coverage (Q : Fin 3 → α → Prop) (P : α → Prop) (S : Set α) :
    (∀ a ∈ undom (tests Q P) S, P a) ↔ ∀ B, MaxComb Q S B → ∃ l ∈ group Q S B, P l := by
  constructor
  · intro hall B hB
    by_contra h
    push Not at h
    obtain ⟨a, ha, hperm⟩ := exists_permitted_in_group P hB
    exact h a ha (hall a hperm)
  · intro hw a ha
    by_contra hPa
    obtain ⟨B, hB, hsub⟩ := exists_maxComb_above Q ha.1
    obtain ⟨w, ⟨hwS, hwB⟩, hPw⟩ := hw B hB
    apply ha.2 w hwS
    rw [dom_iff]
    refine ⟨hwB ▸ hsub, fun h => absurd h hPa, ?_⟩
    exact Or.inr ⟨hPw, hPa⟩

theorem maxComb_card_le_three (Q : Fin 3 → α → Prop) (S : Set α) :
    (Finset.univ.filter (MaxComb Q S)).card ≤ 3 := by
  have hanti : IsAntichain (· ⊆ ·) (SetLike.coe (Finset.univ.filter (MaxComb Q S))) := by
    intro B hB B' hB' hne hsub
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hB hB'
    obtain ⟨l, hl, hlB⟩ := hB'.1
    exact hne (hlB ▸ hB.2 l hl (hlB ▸ hsub)).symm
  have := hanti.sperner
  simpa using this

def Perm (Q : Fin 3 → α → Prop) (Fl : ℝ → α → Prop) (S : Set α) (h : ℝ) : Set α := undom (tests Q (Fl h)) S

def supG (g : α → ℝ) (Q : Fin 3 → α → Prop) (S : Set α) (B : Finset (Fin 3)) : ℝ := sSup (g '' group Q S B)

def Fv (g : α → ℝ) (Q : Fin 3 → α → Prop) (S : Set α) : ℝ := sInf (supG g Q S '' {B | MaxComb Q S B})

def Wv (g : α → ℝ) (Q : Fin 3 → α → Prop) (Fl : ℝ → α → Prop) (S : Set α) (h : ℝ) : ℝ := sInf (g '' Perm Q Fl S h)

def best (g : α → ℝ) (S : Set α) : ℝ := sSup (g '' S)

structure Setup (g : α → ℝ) (Fl : ℝ → α → Prop) (S : Set α) : Prop where
  floor : ∀ l ∈ S, ∀ t, Fl t l ↔ t ≤ g l
  nonempty : S.Nonempty
  bddAbove : BddAbove (g '' S)
  bddBelow : BddBelow (g '' S)

variable {g : α → ℝ} {Q : Fin 3 → α → Prop} {Fl : ℝ → α → Prop} {S : Set α}

theorem group_subset (B : Finset (Fin 3)) : group Q S B ⊆ S := fun _ h => h.1

theorem le_supG (hs : Setup g Fl S) {B : Finset (Fin 3)} {l : α} (hl : l ∈ group Q S B) : g l ≤ supG g Q S B :=
  le_csSup (hs.bddAbove.mono (Set.image_mono (f := g) (group_subset B))) ⟨l, hl, rfl⟩

theorem group_nonempty {B : Finset (Fin 3)} (hB : MaxComb Q S B) : (group Q S B).Nonempty := by
  obtain ⟨l, hl, hlB⟩ := hB.1
  exact ⟨l, hl, hlB⟩

theorem maxComb_nonempty (hs : Setup g Fl S) : {B | MaxComb Q S B}.Nonempty := by
  obtain ⟨l, hl⟩ := hs.nonempty
  obtain ⟨B, hB, _⟩ := exists_maxComb_above Q hl
  exact ⟨B, hB⟩

theorem Fv_le {B : Finset (Fin 3)} (hB : MaxComb Q S B) : Fv g Q S ≤ supG g Q S B :=
  csInf_le ((Set.toFinite _).image _).bddBelow ⟨B, hB, rfl⟩

theorem Fv_mem (hs : Setup g Fl S) : ∃ B, MaxComb Q S B ∧ supG g Q S B = Fv g Q S := by
  have hmem := ((maxComb_nonempty (Q := Q) hs).image (supG g Q S)).csInf_mem ((Set.toFinite _).image _)
  obtain ⟨B, hB, hBe⟩ := hmem
  exact ⟨B, hB, hBe⟩

theorem Perm_subset (h : ℝ) : Perm Q Fl S h ⊆ S := fun _ ha => ha.1

theorem Perm_nonempty (hs : Setup g Fl S) (h : ℝ) : (Perm Q Fl S h).Nonempty := by
  obtain ⟨B, hB⟩ := maxComb_nonempty (Q := Q) hs
  obtain ⟨a, _, ha⟩ := exists_permitted_in_group (Fl h) hB
  exact ⟨a, ha⟩

theorem W_le_F (hs : Setup g Fl S) (h : ℝ) : Wv g Q Fl S h ≤ Fv g Q S := by
  obtain ⟨B, hB, hBe⟩ := Fv_mem (Q := Q) hs
  obtain ⟨a, haB, ha⟩ := exists_permitted_in_group (Fl h) hB
  calc Wv g Q Fl S h ≤ g a :=
        csInf_le (hs.bddBelow.mono (Set.image_mono (f := g) (Perm_subset h))) ⟨a, ha, rfl⟩
    _ ≤ supG g Q S B := le_supG hs haB
    _ = Fv g Q S := hBe

theorem coverage_level (hs : Setup g Fl S) (h : ℝ) :
    (∀ a ∈ Perm Q Fl S h, h ≤ g a) ↔ ∀ B, MaxComb Q S B → ∃ l ∈ group Q S B, h ≤ g l := by
  have e1 : (∀ a ∈ Perm Q Fl S h, h ≤ g a) ↔ ∀ a ∈ Perm Q Fl S h, Fl h a :=
    forall₂_congr fun a ha => (hs.floor a ha.1 h).symm
  have e2 : (∀ B, MaxComb Q S B → ∃ l ∈ group Q S B, h ≤ g l) ↔
      ∀ B, MaxComb Q S B → ∃ l ∈ group Q S B, Fl h l := by
    refine forall₂_congr fun B _ => ?_
    exact ⟨fun ⟨l, hl, h'⟩ => ⟨l, hl, (hs.floor l hl.1 h).2 h'⟩,
      fun ⟨l, hl, h'⟩ => ⟨l, hl, (hs.floor l hl.1 h).1 h'⟩⟩
  rw [e1, e2]
  exact coverage Q (Fl h) S

theorem le_W_of_lt_F (hs : Setup g Fl S) {h : ℝ} (hh : h < Fv g Q S) : h ≤ Wv g Q Fl S h := by
  have hcov : ∀ a ∈ Perm Q Fl S h, h ≤ g a := by
    rw [coverage_level hs]
    intro B hB
    have hlt : h < supG g Q S B := lt_of_lt_of_le hh (Fv_le hB)
    obtain ⟨_, ⟨l, hl, rfl⟩, hlt'⟩ := exists_lt_of_lt_csSup ((group_nonempty hB).image g) hlt
    exact ⟨l, hl, hlt'.le⟩
  exact le_csInf ((Perm_nonempty hs h).image g) (by rintro _ ⟨a, ha, rfl⟩; exact hcov a ha)

theorem sSup_W (hs : Setup g Fl S) : sSup (Set.range (Wv g Q Fl S)) = Fv g Q S := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (Set.range_nonempty _) ?_ ?_
  · rintro _ ⟨h, rfl⟩; exact W_le_F hs h
  · intro w hw
    refine ⟨Wv g Q Fl S ((w + Fv g Q S) / 2), ⟨_, rfl⟩, ?_⟩
    have h1 : (w + Fv g Q S) / 2 < Fv g Q S := by linarith
    have h2 := le_W_of_lt_F (Fl := Fl) hs h1
    linarith

theorem W_F_eq (hs : Setup g Fl S)
    (hatt : ∀ B, MaxComb Q S B → supG g Q S B = Fv g Q S → ∃ l ∈ group Q S B, g l = Fv g Q S) :
    Wv g Q Fl S (Fv g Q S) = Fv g Q S := by
  refine le_antisymm (W_le_F hs _) ?_
  have hcov : ∀ a ∈ Perm Q Fl S (Fv g Q S), Fv g Q S ≤ g a := by
    rw [coverage_level hs]
    intro B hB
    rcases (Fv_le hB).lt_or_eq with hlt | heq
    · obtain ⟨_, ⟨l, hl, rfl⟩, hlt'⟩ := exists_lt_of_lt_csSup ((group_nonempty hB).image g) hlt
      exact ⟨l, hl, hlt'.le⟩
    · obtain ⟨l, hl, hle⟩ := hatt B hB heq.symm
      exact ⟨l, hl, hle.ge⟩
  exact le_csInf ((Perm_nonempty hs _).image g) (by rintro _ ⟨a, ha, rfl⟩; exact hcov a ha)

theorem W_attained_iff (hs : Setup g Fl S) :
    (∃ h, Wv g Q Fl S h = Fv g Q S) ↔
      ∀ B, MaxComb Q S B → supG g Q S B = Fv g Q S → ∃ l ∈ group Q S B, g l = Fv g Q S := by
  constructor
  · rintro ⟨h, hW⟩ B hB hBF
    by_contra hno
    push Not at hno
    obtain ⟨a, haB, ha⟩ := exists_permitted_in_group (Fl h) hB
    have hlt : g a < Fv g Q S := lt_of_le_of_ne (hBF ▸ le_supG hs haB) (hno a haB)
    have : Wv g Q Fl S h ≤ g a :=
      csInf_le (hs.bddBelow.mono (Set.image_mono (f := g) (Perm_subset h))) ⟨a, ha, rfl⟩
    linarith
  · intro hatt
    exact ⟨_, W_F_eq hs hatt⟩

theorem W_F_of_finite (hs : Setup g Fl S) (hfin : S.Finite) : Wv g Q Fl S (Fv g Q S) = Fv g Q S := by
  refine W_F_eq hs fun B hB hBF => ?_
  have hmem := ((group_nonempty hB).image g).csSup_mem ((hfin.subset (group_subset B)).image g)
  obtain ⟨l, hl, hle⟩ := hmem
  exact ⟨l, hl, hle.trans hBF⟩

theorem F_le_G (hs : Setup g Fl S) : Fv g Q S ≤ best g S := by
  obtain ⟨B, hB, hBe⟩ := Fv_mem (Q := Q) hs
  rw [← hBe]
  exact csSup_le_csSup hs.bddAbove ((group_nonempty hB).image g) (Set.image_mono (f := g) (group_subset B))

theorem G_le_H (hs : Setup g Fl S) {M : Set α} (hSM : S ⊆ M) (hM : BddAbove (g '' M)) : best g S ≤ best g M :=
  csSup_le_csSup hM (hs.nonempty.image g) (Set.image_mono (f := g) hSM)

theorem chain (hs : Setup g Fl S) {M : Set α} (hSM : S ⊆ M) (hM : BddAbove (g '' M)) (h : ℝ) :
    Wv g Q Fl S h ≤ Fv g Q S ∧ Fv g Q S ≤ best g S ∧ best g S ≤ best g M :=
  ⟨W_le_F hs h, F_le_G hs, G_le_H hs hSM hM⟩

theorem entrants_cover (Q : Fin 3 → α → Prop) (P : α → Prop) (S E : Set α) (hE : ∀ e ∈ E, P e) :
    (∀ a ∈ undom (tests Q P) (S ∪ E), P a) ↔
      ∀ B, MaxComb Q S B → (∀ l ∈ group Q S B, ¬ P l) → ∃ e ∈ E, B ⊆ prof Q e := by
  rw [coverage]
  constructor
  · intro hc B hB hno
    by_contra hne
    push Not at hne

    have hB' : MaxComb Q (S ∪ E) B := by
      refine ⟨?_, fun l hl hsub => ?_⟩
      · obtain ⟨l, hl, hlB⟩ := hB.1; exact ⟨l, Or.inl hl, hlB⟩
      · rcases hl with hl | hl
        · exact hB.2 l hl hsub
        · exact absurd hsub (hne l hl)
    obtain ⟨w, ⟨hwS, hwB⟩, hPw⟩ := hc B hB'
    rcases hwS with hwS | hwE
    · exact hno w ⟨hwS, hwB⟩ hPw
    · exact hne w hwE (hwB ▸ subset_refl _)
  · intro hcov B hB'
    obtain ⟨l, hl, hlB⟩ := hB'.1
    rcases hl with hlS | hlE
    ·
      have hB : MaxComb Q S B := ⟨⟨l, hlS, hlB⟩, fun l' hl' hs => hB'.2 l' (Or.inl hl') hs⟩
      by_cases hw : ∃ l ∈ group Q S B, P l
      · obtain ⟨w, ⟨hwS, hwB⟩, hPw⟩ := hw
        exact ⟨w, ⟨Or.inl hwS, hwB⟩, hPw⟩
      · push Not at hw
        obtain ⟨e, he, hsub⟩ := hcov B hB hw
        exact ⟨e, ⟨Or.inr he, hB'.2 e (Or.inr he) hsub⟩, hE e he⟩
    · exact ⟨l, ⟨Or.inr hlE, hlB⟩, hE l hlE⟩

namespace Example

def Q4 : Fin 3 → Fin 4 → Prop := ![fun l => l ≠ 0, fun l => l ≠ 3, fun l => l = 0 ∨ l = 3]

def g4 : Fin 4 → ℝ := ![1, 0, 4 / 5, 9 / 10]

def Fl4 (t : ℝ) (l : Fin 4) : Prop := t ≤ g4 l

theorem setup4 : Setup g4 Fl4 Set.univ :=
  ⟨fun _ _ _ => Iff.rfl, Set.univ_nonempty, (Set.toFinite _).bddAbove, (Set.toFinite _).bddBelow⟩

theorem perm_one : Perm Q4 Fl4 Set.univ 1 = Set.univ := by
  ext a
  simp only [Perm, undom, Set.mem_univ, true_and, Set.mem_ofPred_eq, iff_true]
  intro b _ hd
  rw [dom_iff, prof_subset_iff, forall_fin3, ne_eq, prof_eq_iff, forall_fin3] at hd
  simp only [Q4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fl4] at hd
  fin_cases a <;> fin_cases b <;> norm_num [g4] at hd

theorem perm_four_fifths : Perm Q4 Fl4 Set.univ (4 / 5) = {0, 2, 3} := by
  ext a
  simp only [Perm, undom, Set.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hne
    have ha : a = 1 := by fin_cases a <;> simp_all
    subst ha
    apply h 2 trivial
    rw [dom_iff, prof_subset_iff, forall_fin3, ne_eq, prof_eq_iff, forall_fin3]
    simp only [Q4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fl4]
    norm_num [g4]
  · intro ha b _ hd
    rw [dom_iff, prof_subset_iff, forall_fin3, ne_eq, prof_eq_iff, forall_fin3] at hd
    simp only [Q4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fl4] at hd
    rcases ha with rfl | rfl | rfl <;> fin_cases b <;> norm_num [g4] at hd

theorem W_one : Wv g4 Q4 Fl4 Set.univ 1 = 0 := by
  rw [Wv, perm_one, Set.image_univ]
  apply le_antisymm
  · exact csInf_le (Set.finite_range g4).bddBelow ⟨1, by simp [g4]⟩
  · apply le_csInf (Set.range_nonempty g4)
    rintro _ ⟨l, rfl⟩
    fin_cases l <;> simp [g4] <;> norm_num

theorem W_four_fifths : Wv g4 Q4 Fl4 Set.univ (4 / 5) = 4 / 5 := by
  rw [Wv, perm_four_fifths]
  apply le_antisymm
  · exact csInf_le ((Set.toFinite _).image _).bddBelow ⟨2, by simp, by simp [g4]⟩
  · apply le_csInf (Set.Nonempty.image _ ⟨0, by simp⟩)
    rintro _ ⟨l, hl, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
    rcases hl with rfl | rfl | rfl <;> simp [g4] <;> norm_num

theorem best_univ : best g4 Set.univ = 1 := by
  rw [best, Set.image_univ]
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty g4)
    rintro _ ⟨l, rfl⟩
    fin_cases l <;> simp [g4] <;> norm_num
  · exact le_csSup (Set.finite_range g4).bddAbove ⟨0, by simp [g4]⟩

theorem F_four_fifths : Fv g4 Q4 Set.univ = 4 / 5 := by
  apply le_antisymm
  · have hB : MaxComb Q4 Set.univ (prof Q4 2) := by
      refine ⟨⟨2, trivial, rfl⟩, fun l _ hs => ?_⟩
      rw [prof_subset_iff, forall_fin3] at hs
      rw [prof_eq_iff, forall_fin3]
      simp only [Q4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hs ⊢
      fin_cases l <;> simp_all
    have hgrp : g4 '' group Q4 Set.univ (prof Q4 2) = {0, 4 / 5} := by
      ext x
      simp only [Set.mem_image, group, Set.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, prof_eq_iff, forall_fin3, Q4, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      constructor
      · rintro ⟨l, hl, rfl⟩
        fin_cases l <;> simp_all [g4]
      · rintro (rfl | rfl)
        · exact ⟨1, by simp, by simp [g4]⟩
        · exact ⟨2, by simp, by simp [g4]⟩
    calc Fv g4 Q4 Set.univ ≤ supG g4 Q4 Set.univ (prof Q4 2) := Fv_le hB
      _ = 4 / 5 := by
        rw [supG, hgrp]
        apply le_antisymm
        · apply csSup_le (by simp)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro x (rfl | rfl) <;> norm_num
        · exact le_csSup (Set.toFinite _).bddAbove (by simp)
  · calc (4 / 5 : ℝ) = Wv g4 Q4 Fl4 Set.univ (4 / 5) := W_four_fifths.symm
      _ ≤ Fv g4 Q4 Set.univ := W_le_F setup4 _

theorem stricter_floor_example :
    best g4 Set.univ = 1 ∧ Fv g4 Q4 Set.univ = 4 / 5 ∧ Wv g4 Q4 Fl4 Set.univ 1 = 0 ∧
      Wv g4 Q4 Fl4 Set.univ (4 / 5) = 4 / 5 ∧ Perm Q4 Fl4 Set.univ 1 = Set.univ ∧
      Perm Q4 Fl4 Set.univ (4 / 5) = {0, 2, 3} :=
  ⟨best_univ, F_four_fifths, W_one, W_four_fifths, perm_one, perm_four_fifths⟩

end Example

end Guarantees

namespace Contract

variable {W : World} (C : Contract W)

def odQ (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) : Fin 3 → C.Law → Prop :=
  ![SufferingTest C A S, WeighedFreedomStrict C compt lift, RightsTest C]

theorem orderOfDecision_eq (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    OrderOfDecision C A S compt lift t = Guarantees.Perm (odQ C A S compt lift) (Floor C) S t := rfl

theorem coverage_order (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    (∀ l ∈ OrderOfDecision C A S compt lift t, Floor C t l) ↔
      ∀ B, Guarantees.MaxComb (odQ C A S compt lift) S B →
        ∃ l ∈ Guarantees.group (odQ C A S compt lift) S B, Floor C t l :=
  Guarantees.coverage (C.odQ A S compt lift) (C.Floor t) S

noncomputable def guarantee (l : C.Law) : ℝ := ⨅ p : C.State × W.Being, C.welfare l p.1 p.2

theorem floor_iff_guarantee [Nonempty C.State] [Nonempty W.Being] {l : C.Law}
    (hb : BddBelow (Set.range fun p : C.State × W.Being => C.welfare l p.1 p.2)) (t : ℝ) :
    Floor C t l ↔ t ≤ C.guarantee l := by
  rw [guarantee, le_ciInf_iff hb, Prod.forall]
  rfl

theorem setup_order [Nonempty C.State] [Nonempty W.Being] (S : Set C.Law)
    (hb : ∀ l ∈ S, BddBelow (Set.range fun p : C.State × W.Being => C.welfare l p.1 p.2))
    (hne : S.Nonempty) (hA : BddAbove (C.guarantee '' S)) (hB : BddBelow (C.guarantee '' S)) :
    Guarantees.Setup C.guarantee (Floor C) S :=
  ⟨fun l hl t => C.floor_iff_guarantee (hb l hl) t, hne, hA, hB⟩

theorem levels_order (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S M : Set C.Law)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (hs : Guarantees.Setup C.guarantee (Floor C) S) (hSM : S ⊆ M) (hM : BddAbove (C.guarantee '' M)) (t : ℝ) :
    Guarantees.Wv C.guarantee (odQ C A S compt lift) (Floor C) S t ≤ Guarantees.Fv C.guarantee (odQ C A S compt lift) S ∧
      Guarantees.Fv C.guarantee (odQ C A S compt lift) S ≤ Guarantees.best C.guarantee S ∧
      Guarantees.best C.guarantee S ≤ Guarantees.best C.guarantee M ∧
      sSup (Set.range (Guarantees.Wv C.guarantee (odQ C A S compt lift) (Floor C) S)) =
        Guarantees.Fv C.guarantee (odQ C A S compt lift) S :=
  let hc := Guarantees.chain (Q := C.odQ A S compt lift) hs hSM hM t
  ⟨hc.1, hc.2.1, hc.2.2, Guarantees.sSup_W hs⟩

end Contract

end Lex
