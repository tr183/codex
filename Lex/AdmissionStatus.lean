import Lex.Admission

open Set

namespace AdmissionStatus

open Lex Admission

variable {Θ L : Type*}

def Rejected (A : Set Θ) (F : Set L) (v : L → Θ → (ℝ → ℝ) → ℝ) (l : L) : Prop :=
  ∃ l' ∈ F, Beats A (v l') (v l)

def JustifiedAt (θ : Θ) (F : Set L) (v : L → Θ → (ℝ → ℝ) → ℝ) (l : L) : Prop :=
  ¬ Rejected {θ} F v l

def RobustDerived (A : Set Θ) (F : Set L) (v : L → Θ → (ℝ → ℝ) → ℝ) (l : L) : Prop :=
  ∀ θ ∈ A, JustifiedAt θ F v l

def RobustRejected (A : Set Θ) (F : Set L) (v : L → Θ → (ℝ → ℝ) → ℝ) (l : L) : Prop :=
  Rejected A F v l

def Open (A : Set Θ) (F : Set L) (v : L → Θ → (ℝ → ℝ) → ℝ) (l : L) : Prop :=
  ¬ RobustDerived A F v l ∧ ¬ RobustRejected A F v l

variable {A B : Set Θ} {F : Set L} {v : L → Θ → (ℝ → ℝ) → ℝ} {l : L}

theorem beats_point_of_beats {a b : Θ → (ℝ → ℝ) → ℝ} (h : Beats A a b) :
    ∃ θ ∈ A, Beats {θ} a b := by
  obtain ⟨hw, θ, hθ, φ, hφ, hlt⟩ := h
  refine ⟨θ, hθ, fun θ' hθ' ψ hψ => ?_, θ, mem_singleton θ, φ, hφ, hlt⟩
  rw [mem_singleton_iff] at hθ'
  rw [hθ']
  exact hw θ hθ ψ hψ

theorem not_derived_and_rejected : ¬ (RobustDerived A F v l ∧ RobustRejected A F v l) := by
  rintro ⟨hd, l', hl', hb⟩
  obtain ⟨θ, hθ, hb1⟩ := beats_point_of_beats hb
  exact hd θ hθ ⟨l', hl', hb1⟩

theorem not_rejected_of_derived (h : RobustDerived A F v l) : ¬ RobustRejected A F v l :=
  fun h' => not_derived_and_rejected ⟨h, h'⟩

theorem status_trichotomy : RobustDerived A F v l ∨ RobustRejected A F v l ∨ Open A F v l := by
  by_cases h1 : RobustDerived A F v l
  · exact Or.inl h1
  · by_cases h2 : RobustRejected A F v l
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

theorem status_exclusive :
    ¬ (RobustDerived A F v l ∧ RobustRejected A F v l) ∧ ¬ (RobustDerived A F v l ∧ Open A F v l) ∧
      ¬ (RobustRejected A F v l ∧ Open A F v l) :=
  ⟨not_derived_and_rejected, fun h => h.2.1 h.1, fun h => h.2.2 h.1⟩

theorem open_iff : Open A F v l ↔ (∃ θ ∈ A, ¬ JustifiedAt θ F v l) ∧ ¬ RobustRejected A F v l := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    by_contra hc
    exact h1 fun θ hθ => by
      by_contra hj
      exact hc ⟨θ, hθ, hj⟩
  · rintro ⟨⟨θ, hθ, hj⟩, h2⟩
    exact ⟨fun hd => hj (hd θ hθ), h2⟩

theorem rejected_of_every_model (hA : A.Nonempty) {l' : L} (hl' : l' ∈ F)
    (h : ∀ θ ∈ A, Beats {θ} (v l') (v l)) : RobustRejected A F v l := by
  obtain ⟨θ₀, hθ₀⟩ := hA
  refine ⟨l', hl', fun θ hθ φ hφ => (h θ hθ).1 θ (mem_singleton θ) φ hφ, ?_⟩
  obtain ⟨-, θ, hθ, φ, hφ, hlt⟩ := h θ₀ hθ₀
  rw [mem_singleton_iff] at hθ
  rw [hθ] at hlt
  exact ⟨θ₀, hθ₀, φ, hφ, hlt⟩

theorem derived_anti (hBA : B ⊆ A) (h : RobustDerived A F v l) : RobustDerived B F v l :=
  fun θ hθ => h θ (hBA hθ)

theorem rejected_anti (hBA : B ⊆ A) {l' : L} (hl' : l' ∈ F) (hb : Beats A (v l') (v l))
    (hs : StrictSome B (v l') (v l)) : RobustRejected B F v l :=
  ⟨l', hl', ⟨WeakOn.mono hBA hb.1, hs⟩⟩

def Holds (A : Set Θ) (P : Θ → Prop) : Prop := ∀ θ ∈ A, P θ

def Fails (A : Set Θ) (P : Θ → Prop) : Prop := ∀ θ ∈ A, ¬ P θ

def Switches (A : Set Θ) (P : Θ → Prop) : Prop := (∃ θ ∈ A, P θ) ∧ ∃ θ ∈ A, ¬ P θ

theorem verdict_trichotomy (A : Set Θ) (P : Θ → Prop) : Holds A P ∨ Fails A P ∨ Switches A P := by
  by_cases h1 : ∀ θ ∈ A, P θ
  · exact Or.inl h1
  · by_cases h2 : ∀ θ ∈ A, ¬ P θ
    · exact Or.inr (Or.inl h2)
    · push Not at h1 h2
      exact Or.inr (Or.inr ⟨h2, h1⟩)

theorem verdict_exclusive {P : Θ → Prop} (hA : A.Nonempty) :
    ¬ (Holds A P ∧ Fails A P) ∧ ¬ (Holds A P ∧ Switches A P) ∧ ¬ (Fails A P ∧ Switches A P) := by
  obtain ⟨θ₀, h₀⟩ := hA
  refine ⟨fun ⟨h, f⟩ => f θ₀ h₀ (h θ₀ h₀), fun ⟨h, _, θ, hθ, hn⟩ => hn (h θ hθ),
    fun ⟨f, ⟨θ, hθ, hp⟩, _⟩ => f θ hθ hp⟩

theorem derived_iff_holds : RobustDerived A F v l ↔ Holds A (fun θ => JustifiedAt θ F v l) := Iff.rfl

section Side

variable {P : Θ → Prop} {x b : Θ → ℝ}

theorem holds_iff_side (hP : ∀ θ, P θ ↔ x θ < b θ) : Holds A P ↔ ∀ θ ∈ A, x θ < b θ :=
  forall₂_congr fun θ _ => hP θ

theorem fails_iff_side (hP : ∀ θ, P θ ↔ x θ < b θ) : Fails A P ↔ ∀ θ ∈ A, b θ ≤ x θ :=
  forall₂_congr fun θ _ => by rw [hP θ, not_lt]

theorem switches_iff_side (hP : ∀ θ, P θ ↔ x θ < b θ) :
    Switches A P ↔ (∃ θ ∈ A, x θ < b θ) ∧ ∃ θ ∈ A, b θ ≤ x θ := by
  unfold Switches
  simp only [hP, not_lt]

end Side

section Interval

variable {P : ℝ → Prop} {c lo hi : ℝ}

theorem holds_Icc_iff (hP : ∀ θ, P θ ↔ θ < c) (hlh : lo ≤ hi) : Holds (Icc lo hi) P ↔ hi < c := by
  rw [holds_iff_side (x := id) (b := fun _ => c) hP]
  exact ⟨fun h => h hi ⟨hlh, le_rfl⟩, fun h θ hθ => lt_of_le_of_lt hθ.2 h⟩

theorem fails_Icc_iff (hP : ∀ θ, P θ ↔ θ < c) (hlh : lo ≤ hi) : Fails (Icc lo hi) P ↔ c ≤ lo := by
  rw [fails_iff_side (x := id) (b := fun _ => c) hP]
  exact ⟨fun h => h lo ⟨le_rfl, hlh⟩, fun h θ hθ => le_trans h hθ.1⟩

theorem switches_Icc_iff (hP : ∀ θ, P θ ↔ θ < c) (hlh : lo ≤ hi) :
    Switches (Icc lo hi) P ↔ lo < c ∧ c ≤ hi := by
  rw [switches_iff_side (x := id) (b := fun _ => c) hP]
  constructor
  · rintro ⟨⟨θ, hθ, h1⟩, θ', hθ', h2⟩
    exact ⟨lt_of_le_of_lt hθ.1 h1, le_trans h2 hθ'.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨lo, ⟨le_rfl, hlh⟩, h1⟩, hi, ⟨hlh, le_rfl⟩, h2⟩

theorem holds_Icc_iff' (hP : ∀ θ, P θ ↔ c < θ) (hlh : lo ≤ hi) : Holds (Icc lo hi) P ↔ c < lo :=
  ⟨fun h => (hP lo).1 (h lo ⟨le_rfl, hlh⟩), fun h θ hθ => (hP θ).2 (lt_of_lt_of_le h hθ.1)⟩

theorem fails_Icc_iff' (hP : ∀ θ, P θ ↔ c < θ) (hlh : lo ≤ hi) : Fails (Icc lo hi) P ↔ hi ≤ c :=
  ⟨fun h => not_lt.1 fun h' => h hi ⟨hlh, le_rfl⟩ ((hP hi).2 h'),
    fun h θ hθ hp => absurd (lt_of_lt_of_le ((hP θ).1 hp) hθ.2) (not_lt.2 h)⟩

theorem switches_Icc_iff' (hP : ∀ θ, P θ ↔ c < θ) (hlh : lo ≤ hi) :
    Switches (Icc lo hi) P ↔ lo ≤ c ∧ c < hi := by
  constructor
  · rintro ⟨⟨θ, hθ, h1⟩, θ', hθ', h2⟩
    rw [hP] at h1 h2
    exact ⟨le_trans hθ'.1 (not_lt.1 h2), lt_of_lt_of_le h1 hθ.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨hi, ⟨hlh, le_rfl⟩, (hP hi).2 h2⟩, lo, ⟨le_rfl, hlh⟩, fun h => absurd ((hP lo).1 h) (not_lt.2 h1)⟩

end Interval

section Box

variable {V : Type*} {Vs : Set V} {P : ℝ × V → Prop} {c : V → ℝ} {lo hi : ℝ}

def box (lo hi : ℝ) (Vs : Set V) : Set (ℝ × V) := Icc lo hi ×ˢ Vs

theorem mem_box {θ : ℝ × V} : θ ∈ box lo hi Vs ↔ θ.1 ∈ Icc lo hi ∧ θ.2 ∈ Vs := Iff.rfl

theorem holds_box_iff (hP : ∀ θ, P θ ↔ θ.1 < c θ.2) (hlh : lo ≤ hi) :
    Holds (box lo hi Vs) P ↔ ∀ p ∈ Vs, hi < c p := by
  constructor
  · intro h p hp
    exact (hP (hi, p)).1 (h (hi, p) (mem_box.2 ⟨⟨hlh, le_rfl⟩, hp⟩))
  · rintro h ⟨θ, p⟩ hm
    obtain ⟨hθ, hp⟩ := mem_box.1 hm
    exact (hP (θ, p)).2 (lt_of_le_of_lt hθ.2 (h p hp))

theorem fails_box_iff (hP : ∀ θ, P θ ↔ θ.1 < c θ.2) (hlh : lo ≤ hi) :
    Fails (box lo hi Vs) P ↔ ∀ p ∈ Vs, c p ≤ lo := by
  constructor
  · intro h p hp
    exact not_lt.1 fun h' => h (lo, p) (mem_box.2 ⟨⟨le_rfl, hlh⟩, hp⟩) ((hP (lo, p)).2 h')
  · rintro h ⟨θ, p⟩ hm hP'
    obtain ⟨hθ, hp⟩ := mem_box.1 hm
    exact absurd (lt_of_le_of_lt (le_trans (h p hp) hθ.1) ((hP (θ, p)).1 hP')) (lt_irrefl _)

theorem switches_box_iff (hP : ∀ θ, P θ ↔ θ.1 < c θ.2) (hlh : lo ≤ hi) :
    Switches (box lo hi Vs) P ↔ (∃ p ∈ Vs, lo < c p) ∧ ∃ p ∈ Vs, c p ≤ hi := by
  constructor
  · rintro ⟨⟨⟨θ, p⟩, hm, h1⟩, ⟨θ', p'⟩, hm', h2⟩
    obtain ⟨hθ, hp⟩ := mem_box.1 hm
    obtain ⟨hθ', hp'⟩ := mem_box.1 hm'
    rw [hP] at h1 h2
    exact ⟨⟨p, hp, lt_of_le_of_lt hθ.1 h1⟩, p', hp', le_trans (not_lt.1 h2) hθ'.2⟩
  · rintro ⟨⟨p, hp, h1⟩, p', hp', h2⟩
    exact ⟨⟨(lo, p), mem_box.2 ⟨⟨le_rfl, hlh⟩, hp⟩, (hP _).2 h1⟩, (hi, p'), mem_box.2 ⟨⟨hlh, le_rfl⟩, hp'⟩,
      fun h => absurd ((hP _).1 h) (not_lt.2 h2)⟩

end Box

structure Breakpoint (a b : Θ → (ℝ → ℝ) → ℝ) (D : Θ → ℝ) : Prop where
  pos : ∀ θ, 0 < D θ → Beats {θ} a b
  neg : ∀ θ, D θ < 0 → Beats {θ} b a
  zero : ∀ θ, D θ = 0 → ∀ φ, Chooser φ → a θ φ = b θ φ

namespace Breakpoint

variable {a b : Θ → (ℝ → ℝ) → ℝ} {D : Θ → ℝ}

theorem symm (h : Breakpoint a b D) : Breakpoint b a (fun θ => - D θ) :=
  ⟨fun θ hθ => h.neg θ (by linarith), fun θ hθ => h.pos θ (by linarith),
    fun θ hθ φ hφ => (h.zero θ (by linarith) φ hφ).symm⟩

theorem beats_point_rev_iff (h : Breakpoint a b D) (θ : Θ) : Beats {θ} b a ↔ D θ < 0 := by
  refine ⟨fun hb => ?_, h.neg θ⟩
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with hpos | hz
  · exact beats_asymm (h.pos θ hpos) hb
  · obtain ⟨-, θ', hθ', φ, hφ, hlt⟩ := hb
    rw [mem_singleton_iff] at hθ'
    rw [hθ', h.zero θ hz.symm φ hφ] at hlt
    exact lt_irrefl _ hlt

theorem beats_point_iff (h : Breakpoint a b D) (θ : Θ) : Beats {θ} a b ↔ 0 < D θ := by
  rw [h.symm.beats_point_rev_iff θ]
  exact neg_lt_zero

theorem beats_iff (h : Breakpoint a b D) : Beats A a b ↔ (∀ θ ∈ A, 0 ≤ D θ) ∧ ∃ θ ∈ A, 0 < D θ := by
  constructor
  · intro hb
    refine ⟨fun θ hθ => not_lt.1 fun hneg => ?_, ?_⟩
    · obtain ⟨-, θ', hθ', φ, hφ, hlt⟩ := h.neg θ hneg
      rw [mem_singleton_iff] at hθ'
      rw [hθ'] at hlt
      exact absurd (hb.1 θ hθ φ hφ) (not_le.2 hlt)
    · obtain ⟨θ, hθ, hb1⟩ := beats_point_of_beats hb
      exact ⟨θ, hθ, (h.beats_point_iff θ).1 hb1⟩
  · rintro ⟨hnn, θ₀, hθ₀, hpos⟩
    refine ⟨fun θ hθ φ hφ => ?_, ?_⟩
    · rcases (hnn θ hθ).lt_or_eq with hp | hz
      · exact (h.pos θ hp).1 θ (mem_singleton θ) φ hφ
      · exact (h.zero θ hz.symm φ hφ).ge
    · obtain ⟨-, θ, hθ, φ, hφ, hlt⟩ := h.pos θ₀ hpos
      rw [mem_singleton_iff] at hθ
      rw [hθ] at hlt
      exact ⟨θ₀, hθ₀, φ, hφ, hlt⟩

theorem beats_rev_iff (h : Breakpoint a b D) : Beats A b a ↔ (∀ θ ∈ A, D θ ≤ 0) ∧ ∃ θ ∈ A, D θ < 0 := by
  rw [h.symm.beats_iff]
  simp only [neg_nonneg, neg_pos]

theorem split_iff (h : Breakpoint a b D) :
    Split A a b ↔ ((∃ θ ∈ A, D θ < 0) ∧ ∃ θ ∈ A, 0 < D θ) ∨ ∀ θ ∈ A, D θ = 0 := by
  unfold Split
  rw [h.beats_iff, h.beats_rev_iff]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hn : ∃ θ ∈ A, D θ < 0
    · by_cases hp : ∃ θ ∈ A, 0 < D θ
      · exact Or.inl ⟨hn, hp⟩
      · push Not at hp
        exact absurd ⟨hp, hn⟩ h2
    · push Not at hn
      by_cases hp : ∃ θ ∈ A, 0 < D θ
      · exact absurd ⟨hn, hp⟩ h1
      · push Not at hp
        exact Or.inr fun θ hθ => le_antisymm (hp θ hθ) (hn θ hθ)
  · rintro (⟨⟨θ, hθ, hn⟩, θ', hθ', hp⟩ | hz)
    · exact ⟨fun ⟨hnn, _⟩ => absurd (hnn θ hθ) (not_le.2 hn),
        fun ⟨hnp, _⟩ => absurd (hnp θ' hθ') (not_le.2 hp)⟩
    · exact ⟨fun ⟨_, θ, hθ, hp⟩ => by rw [hz θ hθ] at hp; exact lt_irrefl _ hp,
        fun ⟨_, θ, hθ, hn⟩ => by rw [hz θ hθ] at hn; exact lt_irrefl _ hn⟩

end Breakpoint

section Pair

variable {a b : Θ → (ℝ → ℝ) → ℝ} {D : Θ → ℝ} {x y : L}

def pairVal [DecidableEq L] (x : L) (a b : Θ → (ℝ → ℝ) → ℝ) : L → Θ → (ℝ → ℝ) → ℝ :=
  fun l => if l = x then a else b

theorem pairVal_x (x : L) (a b : Θ → (ℝ → ℝ) → ℝ) [DecidableEq L] : pairVal x a b x = a := by
  simp [pairVal]

theorem pairVal_y [DecidableEq L] {x y : L} (a b : Θ → (ℝ → ℝ) → ℝ) (hxy : x ≠ y) : pairVal x a b y = b := by
  simp [pairVal, hxy.symm]

theorem beats_self_false {c : Θ → (ℝ → ℝ) → ℝ} : ¬ Beats A c c := by
  rintro ⟨-, θ, -, φ, -, hlt⟩
  exact lt_irrefl _ hlt

theorem pair_justifiedAt_iff [DecidableEq L] (hxy : x ≠ y) (h : Breakpoint a b D) (θ : Θ) :
    JustifiedAt θ ({x, y} : Set L) (pairVal x a b) x ↔ 0 ≤ D θ := by
  unfold JustifiedAt Rejected
  constructor
  · intro hj
    by_contra hn
    refine hj ⟨y, mem_insert_of_mem x (mem_singleton y), ?_⟩
    rw [pairVal_y a b hxy, pairVal_x]
    exact h.neg θ (not_le.1 hn)
  · rintro hnn ⟨l', hl', hb⟩
    rcases hl' with rfl | rfl
    · exact beats_self_false hb
    · rw [pairVal_y a b hxy, pairVal_x] at hb
      exact absurd hnn (not_le.2 ((h.beats_point_rev_iff θ).1 hb))

theorem pair_derived_iff [DecidableEq L] (hxy : x ≠ y) (h : Breakpoint a b D) :
    RobustDerived A ({x, y} : Set L) (pairVal x a b) x ↔ ∀ θ ∈ A, 0 ≤ D θ :=
  forall₂_congr fun θ _ => pair_justifiedAt_iff hxy h θ

theorem pair_rejected_iff [DecidableEq L] (hxy : x ≠ y) (h : Breakpoint a b D) :
    RobustRejected A ({x, y} : Set L) (pairVal x a b) x ↔ (∀ θ ∈ A, D θ ≤ 0) ∧ ∃ θ ∈ A, D θ < 0 := by
  unfold RobustRejected Rejected
  constructor
  · rintro ⟨l', hl', hb⟩
    rcases hl' with rfl | rfl
    · exact absurd hb beats_self_false
    · rw [pairVal_y a b hxy, pairVal_x] at hb
      exact h.beats_rev_iff.1 hb
  · intro hc
    refine ⟨y, mem_insert_of_mem x (mem_singleton y), ?_⟩
    rw [pairVal_y a b hxy, pairVal_x]
    exact h.beats_rev_iff.2 hc

theorem pair_open_iff [DecidableEq L] (hxy : x ≠ y) (h : Breakpoint a b D) :
    Open A ({x, y} : Set L) (pairVal x a b) x ↔ (∃ θ ∈ A, D θ < 0) ∧ ∃ θ ∈ A, 0 < D θ := by
  unfold Open
  rw [pair_derived_iff hxy h, pair_rejected_iff hxy h]
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h1
    obtain ⟨θ, hθ, hn⟩ := h1
    refine ⟨⟨θ, hθ, hn⟩, ?_⟩
    by_contra hp
    push Not at hp
    exact h2 ⟨hp, θ, hθ, hn⟩
  · rintro ⟨⟨θ, hθ, hn⟩, θ', hθ', hp⟩
    exact ⟨fun hnn => absurd (hnn θ hθ) (not_le.2 hn), fun ⟨hnp, _⟩ => absurd (hnp θ' hθ') (not_le.2 hp)⟩

theorem derived_iff_worst [DecidableEq L] (hxy : x ≠ y) (h : Breakpoint a b D) {θ₀ : Θ} (h₀ : θ₀ ∈ A)
    (hmin : ∀ θ ∈ A, D θ₀ ≤ D θ) :
    RobustDerived A ({x, y} : Set L) (pairVal x a b) x ↔ 0 ≤ D θ₀ := by
  rw [pair_derived_iff hxy h]
  exact ⟨fun hh => hh θ₀ h₀, fun hh θ hθ => le_trans hh (hmin θ hθ)⟩

theorem open_iff_corners [DecidableEq L] (hxy : x ≠ y) (h : Breakpoint a b D) {θ₀ θ₁ : Θ} (h₀ : θ₀ ∈ A)
    (h₁ : θ₁ ∈ A) (hmin : ∀ θ ∈ A, D θ₀ ≤ D θ) (hmax : ∀ θ ∈ A, D θ ≤ D θ₁) :
    Open A ({x, y} : Set L) (pairVal x a b) x ↔ D θ₀ < 0 ∧ 0 < D θ₁ := by
  rw [pair_open_iff hxy h]
  constructor
  · rintro ⟨⟨θ, hθ, hn⟩, θ', hθ', hp⟩
    exact ⟨lt_of_le_of_lt (hmin θ hθ) hn, lt_of_lt_of_le hp (hmax θ' hθ')⟩
  · rintro ⟨hn, hp⟩
    exact ⟨⟨θ₀, h₀, hn⟩, θ₁, h₁, hp⟩

theorem rejected_iff_corners [DecidableEq L] (hxy : x ≠ y) (h : Breakpoint a b D) {θ₀ θ₁ : Θ} (h₀ : θ₀ ∈ A)
    (h₁ : θ₁ ∈ A) (hmin : ∀ θ ∈ A, D θ₀ ≤ D θ) (hmax : ∀ θ ∈ A, D θ ≤ D θ₁) :
    RobustRejected A ({x, y} : Set L) (pairVal x a b) x ↔ D θ₁ ≤ 0 ∧ D θ₀ < 0 := by
  rw [pair_rejected_iff hxy h]
  constructor
  · rintro ⟨hnp, θ, hθ, hn⟩
    exact ⟨hnp θ₁ h₁, lt_of_le_of_lt (hmin θ hθ) hn⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun θ hθ => le_trans (hmax θ hθ) h1, θ₀, h₀, h2⟩

theorem pair_side_iff [DecidableEq L] (hxy : x ≠ y) {p bp : Θ → ℝ}
    (h : Breakpoint a b (fun θ => bp θ - p θ)) :
    (RobustDerived A ({x, y} : Set L) (pairVal x a b) x ↔ ∀ θ ∈ A, p θ ≤ bp θ) ∧
      (Open A ({x, y} : Set L) (pairVal x a b) x ↔ (∃ θ ∈ A, bp θ < p θ) ∧ ∃ θ ∈ A, p θ < bp θ) := by
  refine ⟨?_, ?_⟩
  · rw [pair_derived_iff hxy h]
    exact forall₂_congr fun θ _ => sub_nonneg
  · rw [pair_open_iff hxy h]
    simp only [sub_neg, sub_pos]

end Pair

structure Threshold (a b : Θ → (ℝ → ℝ) → ℝ) (D : Θ → ℝ) : Prop where
  pos : ∀ θ, 0 < D θ → Beats {θ} a b
  nonpos : ∀ θ, D θ ≤ 0 → ∃ φ, Chooser φ ∧ a θ φ < b θ φ

namespace Threshold

variable {a b : Θ → (ℝ → ℝ) → ℝ} {D : Θ → ℝ}

theorem of_breakpoint (h : Breakpoint a b D) (hz : ∀ θ, D θ ≠ 0) : Threshold a b D :=
  ⟨h.pos, fun θ hθ => by
    obtain ⟨-, θ', hθ', φ, hφ, hlt⟩ := h.neg θ (lt_of_le_of_ne hθ (hz θ))
    rw [mem_singleton_iff] at hθ'
    rw [hθ'] at hlt
    exact ⟨φ, hφ, hlt⟩⟩

theorem beats_point_iff (h : Threshold a b D) (θ : Θ) : Beats {θ} a b ↔ 0 < D θ := by
  refine ⟨fun hb => not_le.1 fun hle => ?_, h.pos θ⟩
  obtain ⟨φ, hφ, hlt⟩ := h.nonpos θ hle
  exact absurd (hb.1 θ (mem_singleton θ) φ hφ) (not_le.2 hlt)

theorem beats_iff (h : Threshold a b D) (hA : A.Nonempty) : Beats A a b ↔ ∀ θ ∈ A, 0 < D θ := by
  constructor
  · intro hb θ hθ
    by_contra hle
    obtain ⟨φ, hφ, hlt⟩ := h.nonpos θ (not_lt.1 hle)
    exact absurd (hb.1 θ hθ φ hφ) (not_le.2 hlt)
  · intro hp
    obtain ⟨θ₀, h₀⟩ := hA
    refine ⟨fun θ hθ φ hφ => (h.pos θ (hp θ hθ)).1 θ (mem_singleton θ) φ hφ, ?_⟩
    obtain ⟨-, θ, hθ, φ, hφ, hlt⟩ := h.pos θ₀ (hp θ₀ h₀)
    rw [mem_singleton_iff] at hθ
    rw [hθ] at hlt
    exact ⟨θ₀, h₀, φ, hφ, hlt⟩

end Threshold

section ThresholdPair

variable {a b : Θ → (ℝ → ℝ) → ℝ} {D : Θ → ℝ} {x y : L}

theorem thr_justifiedAt_iff [DecidableEq L] (hxy : x ≠ y) (h : Threshold a b D) (θ : Θ) :
    JustifiedAt θ ({x, y} : Set L) (pairVal x a b) y ↔ D θ ≤ 0 := by
  unfold JustifiedAt Rejected
  constructor
  · intro hj
    by_contra hn
    refine hj ⟨x, mem_insert x _, ?_⟩
    rw [pairVal_y a b hxy, pairVal_x]
    exact h.pos θ (not_le.1 hn)
  · rintro hle ⟨l', hl', hb⟩
    rcases hl' with rfl | rfl
    · rw [pairVal_y a b hxy, pairVal_x] at hb
      exact absurd hle (not_le.2 ((h.beats_point_iff θ).1 hb))
    · exact beats_self_false hb

theorem thr_derived_iff [DecidableEq L] (hxy : x ≠ y) (h : Threshold a b D) :
    RobustDerived A ({x, y} : Set L) (pairVal x a b) y ↔ ∀ θ ∈ A, D θ ≤ 0 :=
  forall₂_congr fun θ _ => thr_justifiedAt_iff hxy h θ

theorem thr_rejected_iff [DecidableEq L] (hxy : x ≠ y) (h : Threshold a b D) (hA : A.Nonempty) :
    RobustRejected A ({x, y} : Set L) (pairVal x a b) y ↔ ∀ θ ∈ A, 0 < D θ := by
  unfold RobustRejected Rejected
  constructor
  · rintro ⟨l', hl', hb⟩
    rcases hl' with rfl | rfl
    · rw [pairVal_y a b hxy, pairVal_x] at hb
      exact (h.beats_iff hA).1 hb
    · exact absurd hb beats_self_false
  · intro hp
    refine ⟨x, mem_insert x _, ?_⟩
    rw [pairVal_y a b hxy, pairVal_x]
    exact (h.beats_iff hA).2 hp

theorem thr_open_iff [DecidableEq L] (hxy : x ≠ y) (h : Threshold a b D) (hA : A.Nonempty) :
    Open A ({x, y} : Set L) (pairVal x a b) y ↔ (∃ θ ∈ A, 0 < D θ) ∧ ∃ θ ∈ A, D θ ≤ 0 := by
  unfold Open
  rw [thr_derived_iff hxy h, thr_rejected_iff hxy h hA]
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨⟨θ, hθ, hp⟩, θ', hθ', hn⟩
    exact ⟨fun hh => absurd (hh θ hθ) (not_le.2 hp), fun hh => absurd (hh θ' hθ') (not_lt.2 hn)⟩

theorem thr_Icc [DecidableEq L] (hxy : x ≠ y) {c lo hi : ℝ} {a b : ℝ → (ℝ → ℝ) → ℝ}
    (h : Threshold a b (fun θ => c - θ)) (hlh : lo ≤ hi) :
    (RobustRejected (Icc lo hi) ({x, y} : Set L) (pairVal x a b) y ↔ hi < c) ∧
      (RobustDerived (Icc lo hi) ({x, y} : Set L) (pairVal x a b) y ↔ c ≤ lo) ∧
      (Open (Icc lo hi) ({x, y} : Set L) (pairVal x a b) y ↔ lo < c ∧ c ≤ hi) := by
  have hA : (Icc lo hi).Nonempty := ⟨lo, le_rfl, hlh⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [thr_rejected_iff hxy h hA]
    exact ⟨fun hh => sub_pos.1 (hh hi ⟨hlh, le_rfl⟩), fun hh θ hθ => sub_pos.2 (lt_of_le_of_lt hθ.2 hh)⟩
  · rw [thr_derived_iff hxy h]
    exact ⟨fun hh => sub_nonpos.1 (hh lo ⟨le_rfl, hlh⟩), fun hh θ hθ => sub_nonpos.2 (le_trans hh hθ.1)⟩
  · rw [thr_open_iff hxy h hA]
    constructor
    · rintro ⟨⟨θ, hθ, hp⟩, θ', hθ', hn⟩
      exact ⟨lt_of_le_of_lt hθ.1 (sub_pos.1 hp), le_trans (sub_nonpos.1 hn) hθ'.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨lo, ⟨le_rfl, hlh⟩, sub_pos.2 h1⟩, hi, ⟨hlh, le_rfl⟩, sub_nonpos.2 h2⟩

end ThresholdPair

def step (S : Set L) (P : L → Prop) : Set L := {l | l ∈ S ∧ (P l ∨ ∀ l' ∈ S, ¬ P l')}

def order (S : Set L) (Ps : List (L → Prop)) : Set L := Ps.foldl step S

theorem step_subset (S : Set L) (P : L → Prop) : step S P ⊆ S := fun _ h => h.1

theorem order_subset (S : Set L) (Ps : List (L → Prop)) : order S Ps ⊆ S := by
  induction Ps generalizing S with
  | nil => exact le_rfl
  | cons P Ps ih => exact (ih (step S P)).trans (step_subset S P)

theorem step_nonempty {S : Set L} (P : L → Prop) (h : S.Nonempty) : (step S P).Nonempty := by
  by_cases hP : ∃ l ∈ S, P l
  · obtain ⟨l, hl, hp⟩ := hP
    exact ⟨l, hl, Or.inl hp⟩
  · push Not at hP
    obtain ⟨l, hl⟩ := h
    exact ⟨l, hl, Or.inr hP⟩

theorem order_nonempty' {S : Set L} (Ps : List (L → Prop)) (h : S.Nonempty) : (order S Ps).Nonempty := by
  induction Ps generalizing S with
  | nil => exact h
  | cons P Ps ih => exact ih (step_nonempty P h)

def Admissible (A : Set Θ) (F : Set L) (v : L → Θ → (ℝ → ℝ) → ℝ) : Set L :=
  {l | l ∈ F ∧ ¬ RobustRejected A F v l}

theorem mem_admissible_iff :
    l ∈ Admissible A F v ↔ l ∈ F ∧ (RobustDerived A F v l ∨ Open A F v l) := by
  constructor
  · rintro ⟨hF, hr⟩
    refine ⟨hF, ?_⟩
    by_cases hd : RobustDerived A F v l
    · exact Or.inl hd
    · exact Or.inr ⟨hd, hr⟩
  · rintro ⟨hF, hd | ho⟩
    · exact ⟨hF, not_rejected_of_derived hd⟩
    · exact ⟨hF, ho.2⟩

theorem derived_admissible (hF : l ∈ F) (h : RobustDerived A F v l) : l ∈ Admissible A F v :=
  ⟨hF, not_rejected_of_derived h⟩

theorem step_status {S : Set L} (hS : S ⊆ Admissible A F v) (P : L → Prop) {l : L} (hl : l ∈ step S P) :
    RobustDerived A F v l ∨ Open A F v l :=
  (mem_admissible_iff.1 (hS (step_subset S P hl))).2

theorem order_status (Ps : List (L → Prop)) (hl : l ∈ order (Admissible A F v) Ps) :
    l ∈ F ∧ (RobustDerived A F v l ∨ Open A F v l) ∧ ¬ RobustRejected A F v l := by
  have h := order_subset _ Ps hl
  exact ⟨h.1, (mem_admissible_iff.1 h).2, h.2⟩

theorem beats_trans {a b c : Θ → (ℝ → ℝ) → ℝ} (hab : Beats A a b) (hbc : Beats A b c) : Beats A a c := by
  refine ⟨fun θ hθ φ hφ => le_trans (hbc.1 θ hθ φ hφ) (hab.1 θ hθ φ hφ), ?_⟩
  obtain ⟨θ, hθ, φ, hφ, hlt⟩ := hab.2
  exact ⟨θ, hθ, φ, hφ, lt_of_le_of_lt (hbc.1 θ hθ φ hφ) hlt⟩

theorem beats_irrefl {a : Θ → (ℝ → ℝ) → ℝ} : ¬ Beats A a a := beats_self_false

theorem admissible_nonempty (hfin : F.Finite) (hne : F.Nonempty) : (Admissible A F v).Nonempty := by
  classical
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty

  have hrej : ∀ l ∈ F, ∃ l' ∈ F, Beats A (v l') (v l) := by
    intro l hl
    by_contra hn
    have hmem : l ∈ Admissible A F v := ⟨hl, fun ⟨l', hl', hb⟩ => hn ⟨l', hl', hb⟩⟩
    rw [hempty] at hmem
    exact hmem
  obtain ⟨l₀, hl₀⟩ := hne
  have : Nonempty L := ⟨l₀⟩
  choose! nxt hnxt hbeat using hrej

  obtain ⟨seq, h0, hs⟩ : ∃ seq : ℕ → L, seq 0 = l₀ ∧ ∀ n, seq (n + 1) = nxt (seq n) :=
    ⟨fun n => nxt^[n] l₀, rfl, fun n => Function.iterate_succ_apply' nxt n l₀⟩
  have hmem : ∀ n, seq n ∈ F := by
    intro n
    induction n with
    | zero => rw [h0]; exact hl₀
    | succ n ih => rw [hs]; exact hnxt _ ih
  have hchain : ∀ n k, Beats A (v (seq (n + k + 1))) (v (seq n)) := by
    intro n k
    induction k with
    | zero => rw [Nat.add_zero, hs]; exact hbeat _ (hmem n)
    | succ k ih =>
      have h1 : Beats A (v (seq (n + k + 1 + 1))) (v (seq (n + k + 1))) := by
        rw [hs (n + k + 1)]; exact hbeat _ (hmem _)
      have e : n + (k + 1) + 1 = n + k + 1 + 1 := by omega
      rw [e]
      exact beats_trans h1 ih
  have : Finite F := hfin.to_subtype
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨seq n, hmem n⟩ : F))
  have heq' : seq i = seq j := congrArg Subtype.val heq
  rcases lt_or_gt_of_ne hij with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have hc := hchain i k
    rw [← heq'] at hc
    exact beats_irrefl hc
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have hc := hchain j k
    rw [heq'] at hc
    exact beats_irrefl hc

theorem order_nonempty (Ps : List (L → Prop)) (hfin : F.Finite) (hne : F.Nonempty) :
    (order (Admissible A F v) Ps).Nonempty :=
  order_nonempty' Ps (admissible_nonempty hfin hne)

theorem split_pair_admissible [DecidableEq L] {x y : L} {a b : Θ → (ℝ → ℝ) → ℝ} (hxy : x ≠ y) (hs : Split A a b) :
    x ∈ Admissible A ({x, y} : Set L) (pairVal x a b) ∧ y ∈ Admissible A ({x, y} : Set L) (pairVal x a b) := by
  refine ⟨⟨mem_insert x _, ?_⟩, ⟨mem_insert_of_mem x (mem_singleton y), ?_⟩⟩
  · rintro ⟨l', hl', hb⟩
    rcases hl' with rfl | rfl
    · exact beats_irrefl hb
    · rw [pairVal_y a b hxy, pairVal_x] at hb
      exact hs.2 hb
  · rintro ⟨l', hl', hb⟩
    rcases hl' with rfl | rfl
    · rw [pairVal_y a b hxy, pairVal_x] at hb
      exact hs.1 hb
    · exact beats_irrefl hb

end AdmissionStatus
