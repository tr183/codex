import Mathlib

namespace Lex.RobustJudgment

structure Case (L F H : Type*) where
  kept : Set L
  consistent : Set F
  admits : L → Set F
  outcome : L → F → Option H

namespace Case

variable {L F H : Type*}

def W (c : Case L F H) : Set (L × F) :=
  {p | p.1 ∈ c.kept ∧ p.2 ∈ c.consistent ∧ p.2 ∈ c.admits p.1 ∧ (c.outcome p.1 p.2).isSome}

def Robust (c : Case L F H) (h : H) : Prop :=
  (W c).Nonempty ∧ ∀ p ∈ W c, c.outcome p.1 p.2 = some h

theorem robust_unique {c : Case L F H} {h h' : H} (hr : Robust c h) (hr' : Robust c h') : h = h' := by
  obtain ⟨p, hp⟩ := hr.1
  have h1 := hr.2 p hp
  have h2 := hr'.2 p hp
  rw [h1] at h2
  exact Option.some.inj h2

def Le (c' c : Case L F H) : Prop :=
  c'.kept ⊆ c.kept ∧ c'.consistent ⊆ c.consistent ∧ (∀ l, c'.admits l ⊆ c.admits l) ∧ c'.outcome = c.outcome

theorem W_mono {c' c : Case L F H} (h : Le c' c) : W c' ⊆ W c := by
  rintro ⟨l, f⟩ ⟨hl, hf, ha, hs⟩
  obtain ⟨hk, hc, hA, ho⟩ := h
  refine ⟨hk hl, hc hf, hA l ha, ?_⟩
  simpa [ho] using hs

theorem robust_of_le {c' c : Case L F H} {h : H} (hle : Le c' c) (hr : Robust c h) (hne : (W c').Nonempty) :
    Robust c' h := by
  refine ⟨hne, fun p hp => ?_⟩
  have := hr.2 p (W_mono hle hp)
  rw [hle.2.2.2]
  exact this

theorem not_robust_of_empty {c : Case L F H} {h : H} (he : W c = ∅) : ¬ Robust c h := by
  intro hr
  obtain ⟨p, hp⟩ := hr.1
  rw [he] at hp
  exact hp

theorem robust_shrink_kept {c : Case L F H} {K : Set L} {h : H} (hK : K ⊆ c.kept) (hr : Robust c h)
    (hne : (W { c with kept := K }).Nonempty) : Robust { c with kept := K } h :=
  robust_of_le ⟨hK, subset_rfl, fun _ => subset_rfl, rfl⟩ hr hne

def consistentWith {Φ : Type*} (sat : F → Φ → Prop) (E : Set Φ) : Set F := {f | ∀ e ∈ E, sat f e}

theorem consistentWith_anti {Φ : Type*} (sat : F → Φ → Prop) {E E' : Set Φ} (h : E ⊆ E') :
    consistentWith sat E' ⊆ consistentWith sat E :=
  fun _ hf e he => hf e (h he)

theorem robust_add_facts {Φ : Type*} (sat : F → Φ → Prop) (K : Set L) (A : L → Set F) (o : L → F → Option H)
    {E E' : Set Φ} (hE : E ⊆ E') {h : H}
    (hr : Robust ⟨K, consistentWith sat E, A, o⟩ h)
    (hne : (W ⟨K, consistentWith sat E', A, o⟩).Nonempty) :
    Robust ⟨K, consistentWith sat E', A, o⟩ h :=
  robust_of_le (c := ⟨K, consistentWith sat E, A, o⟩)
    ⟨subset_rfl, consistentWith_anti sat hE, fun _ => subset_rfl, rfl⟩ hr hne

def MissingAuthority (c : Case L F H) : Prop := c.kept = ∅

def InconsistentInput (c : Case L F H) : Prop :=
  c.kept.Nonempty ∧ ∀ l ∈ c.kept, ∀ f ∈ c.consistent, f ∉ c.admits l

def NoCoverage (c : Case L F H) : Prop :=
  (∃ l ∈ c.kept, ∃ f ∈ c.consistent, f ∈ c.admits l) ∧
    ∀ l ∈ c.kept, ∀ f ∈ c.consistent, f ∈ c.admits l → c.outcome l f = none

theorem W_eq_empty_iff (c : Case L F H) :
    W c = ∅ ↔ MissingAuthority c ∨ InconsistentInput c ∨ NoCoverage c := by
  constructor
  · intro he
    have hno : ∀ l ∈ c.kept, ∀ f ∈ c.consistent, f ∈ c.admits l → c.outcome l f = none := by
      intro l hl f hf ha
      by_contra hs
      have hmem : (l, f) ∈ W c := ⟨hl, hf, ha, Option.isSome_iff_ne_none.mpr hs⟩
      rw [he] at hmem
      exact hmem
    by_cases hk : c.kept = ∅
    · exact Or.inl hk
    · right
      by_cases hx : ∃ l ∈ c.kept, ∃ f ∈ c.consistent, f ∈ c.admits l
      · exact Or.inr ⟨hx, hno⟩
      · left
        refine ⟨Set.nonempty_iff_ne_empty.mpr hk, fun l hl f hf ha => hx ⟨l, hl, f, hf, ha⟩⟩
  · rintro (hk | ⟨_, hi⟩ | ⟨_, hn⟩)
    · ext ⟨l, f⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hl, -⟩
      rw [hk] at hl
      exact hl
    · ext ⟨l, f⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hl, hf, ha, -⟩
      exact hi l hl f hf ha
    · ext ⟨l, f⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hl, hf, ha, hs⟩
      rw [hn l hl f hf ha] at hs
      exact Bool.false_ne_true hs

theorem diagnosis_exclusive (c : Case L F H) :
    ¬ (MissingAuthority c ∧ InconsistentInput c) ∧ ¬ (MissingAuthority c ∧ NoCoverage c) ∧
      ¬ (InconsistentInput c ∧ NoCoverage c) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hk, ⟨l, hl⟩, -⟩
    rw [hk] at hl
    exact hl
  · rintro ⟨hk, ⟨l, hl, -⟩, -⟩
    rw [hk] at hl
    exact hl
  · rintro ⟨⟨-, hi⟩, ⟨l, hl, f, hf, ha⟩, -⟩
    exact hi l hl f hf ha

end Case

open Case

theorem band_common {Θ H : Type*} [Preorder Θ] [PartialOrder H] {g : Θ → H} (hg : Monotone g) {a b : Θ}
    {h : H} (ha : g a = h) (hb : g b = h) : ∀ θ ∈ Set.Icc a b, g θ = h := by
  intro θ hθ
  apply le_antisymm
  · rw [← hb]; exact hg hθ.2
  · rw [← ha]; exact hg hθ.1

theorem band_common_anti {Θ H : Type*} [Preorder Θ] [PartialOrder H] {g : Θ → H} (hg : Antitone g) {a b : Θ}
    {h : H} (ha : g a = h) (hb : g b = h) : ∀ θ ∈ Set.Icc a b, g θ = h := by
  intro θ hθ
  apply le_antisymm
  · rw [← ha]; exact hg hθ.1
  · rw [← hb]; exact hg hθ.2

def bandCase {Θ F H : Type*} [Preorder Θ] (a b : Θ) (Fs : Set F) (out : Θ → F → H) : Case Θ F H :=
  ⟨Set.Icc a b, Fs, fun _ => Set.univ, fun θ f => some (out θ f)⟩

theorem band_robust {Θ F H : Type*} [Preorder Θ] [PartialOrder H] {a b : Θ} (hab : a ≤ b) {Fs : Set F}
    (hF : Fs.Nonempty) {out : Θ → F → H} (hmono : ∀ f ∈ Fs, Monotone (fun θ => out θ f)) {h : H}
    (ha : ∀ f ∈ Fs, out a f = h) (hb : ∀ f ∈ Fs, out b f = h) : Robust (bandCase a b Fs out) h := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨⟨(a, f), ⟨le_rfl, hab⟩, hf, Set.mem_univ _, rfl⟩, ?_⟩
  rintro ⟨θ, f'⟩ ⟨hθ, hf', -, -⟩
  simp only [bandCase, Option.some.injEq]
  exact band_common (hmono f' hf') (ha f' hf') (hb f' hf') θ hθ

theorem band_robust_iff {Θ F H : Type*} [Preorder Θ] [PartialOrder H] {a b : Θ} (hab : a ≤ b) {Fs : Set F}
    (hF : Fs.Nonempty) {out : Θ → F → H} (hmono : ∀ f ∈ Fs, Monotone (fun θ => out θ f)) {h : H} :
    Robust (bandCase a b Fs out) h ↔ (∀ f ∈ Fs, out a f = h) ∧ (∀ f ∈ Fs, out b f = h) := by
  constructor
  · intro hr
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · have := hr.2 (a, f) ⟨⟨le_rfl, hab⟩, hf, Set.mem_univ _, rfl⟩
      simpa [bandCase] using this
    · have := hr.2 (b, f) ⟨⟨hab, le_rfl⟩, hf, Set.mem_univ _, rfl⟩
      simpa [bandCase] using this
  · rintro ⟨ha, hb⟩
    exact band_robust hab hF hmono ha hb

noncomputable def offGrid (θ : ℝ) : Bool := decide (θ ≠ 1 / 3)

theorem dyadic_ne_third (n k : ℕ) : (k : ℝ) / 2 ^ n ≠ 1 / 3 := by
  intro h
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h3 : (3 * k : ℝ) = 2 ^ n := by
    field_simp at h
    linarith
  have h4 : 3 * k = 2 ^ n := by exact_mod_cast h3
  have h5 : (3 : ℕ) ∣ 2 ^ n := ⟨k, h4.symm⟩
  have h6 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h5
  omega

theorem grid_not_band :
    (∀ n k : ℕ, k ≤ 2 ^ n → offGrid ((k : ℝ) / 2 ^ n) = true) ∧ offGrid 0 = true ∧ offGrid 1 = true ∧
      ∃ θ ∈ Set.Icc (0 : ℝ) 1, offGrid θ = false := by
  refine ⟨fun n k _ => ?_, ?_, ?_, ⟨1 / 3, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
  · simp only [offGrid, decide_eq_true_eq]; exact dyadic_ne_third n k
  · simp [offGrid]
  · simp only [offGrid, decide_eq_true_eq]; norm_num
  · simp [offGrid]

theorem grid_band_not_robust (h : Bool) : ¬ Robust (bandCase (0 : ℝ) 1 ({()} : Set Unit) (fun θ _ => offGrid θ)) h := by
  rintro ⟨-, hr⟩
  have h0 := hr ((0 : ℝ), ()) ⟨⟨le_rfl, zero_le_one⟩, rfl, Set.mem_univ _, rfl⟩
  have h1 := hr ((1 / 3 : ℝ), ()) ⟨⟨by norm_num, by norm_num⟩, rfl, Set.mem_univ _, rfl⟩
  simp only [bandCase, offGrid, Option.some.injEq] at h0 h1
  rw [← h0] at h1
  norm_num at h1

theorem offGrid_not_monotone : ¬ Monotone offGrid := by
  intro hm
  have := hm (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have h1 : offGrid (1 / 3) = false := by simp [offGrid]
  have h2 : offGrid 0 = true := by simp [offGrid]
  have h3 := hm (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  rw [h1, h2] at h3
  exact absurd h3 (by decide)

def maxFromA (joint : Bool) : ℕ := if joint then 100 else 60

def twoProducers (K : Set Bool) (q : ℕ → Bool) : Case Bool Unit Bool :=
  ⟨K, {()}, fun _ => Set.univ, fun l _ => some (q (maxFromA l))⟩

theorem twoProducers_owes : Robust (twoProducers Set.univ (fun x => decide (0 < x))) true := by
  refine ⟨⟨(false, ()), Set.mem_univ _, rfl, Set.mem_univ _, rfl⟩, ?_⟩
  rintro ⟨l, u⟩ -
  cases l <;> simp [twoProducers, maxFromA]

theorem twoProducers_more_not_robust (h : Bool) :
    ¬ Robust (twoProducers Set.univ (fun x => decide (60 < x))) h := by
  rintro ⟨-, hr⟩
  have h0 := hr (false, ()) ⟨Set.mem_univ _, rfl, Set.mem_univ _, rfl⟩
  have h1 := hr (true, ()) ⟨Set.mem_univ _, rfl, Set.mem_univ _, rfl⟩
  simp [twoProducers, maxFromA] at h0 h1
  rw [h0] at h1
  exact Bool.false_ne_true h1

theorem twoProducers_more_several : Robust (twoProducers {false} (fun x => decide (60 < x))) false := by
  refine ⟨⟨(false, ()), rfl, rfl, Set.mem_univ _, rfl⟩, ?_⟩
  rintro ⟨l, u⟩ ⟨hl, -⟩
  have hl' : l = false := hl
  subst hl'
  simp [twoProducers, maxFromA]

end Lex.RobustJudgment
