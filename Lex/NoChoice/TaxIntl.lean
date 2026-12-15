import Mathlib

namespace NoChoiceTaxIntl

open Finset

section Dominance

variable {α : Type*}

def Dom (Ps : List (α → Prop)) (a b : α) : Prop :=
  (∀ P ∈ Ps, P a → P b) ∧ ∃ P ∈ Ps, P b ∧ ¬ P a

def undom (Ps : List (α → Prop)) (S : Set α) : Set α := {a | a ∈ S ∧ ∀ b ∈ S, ¬ Dom Ps a b}

theorem not_dom_self (Ps : List (α → Prop)) (a : α) : ¬ Dom Ps a a := fun ⟨_, _, _, h1, h2⟩ => h2 h1

theorem pair_dom (Ps : List (α → Prop)) {a b : α} (h : Dom Ps b a) : undom Ps {a, b} = {a} := by
  ext x
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hnd⟩
    have hx' : x = a ∨ x = b := by simpa using hx
    rcases hx' with hxa | hxb
    · exact hxa
    · rw [hxb] at hnd
      exact absurd h (hnd a (by simp))
  · intro hxa
    rw [hxa]
    refine ⟨by simp, fun y hy hd => ?_⟩
    have hy' : y = a ∨ y = b := by simpa using hy
    rcases hy' with hya | hyb
    · rw [hya] at hd; exact not_dom_self Ps _ hd
    · rw [hyb] at hd
      obtain ⟨P, hP, hPa, hPb⟩ := h.2
      exact hPb (hd.1 P hP hPa)

theorem pair_neither (Ps : List (α → Prop)) {a b : α} (hab : ¬ Dom Ps a b) (hba : ¬ Dom Ps b a) :
    undom Ps {a, b} = {a, b} := by
  refine Set.Subset.antisymm (fun _ h => h.1) fun x hx => ⟨hx, fun y hy hd => ?_⟩
  have hx' : x = a ∨ x = b := by simpa using hx
  have hy' : y = a ∨ y = b := by simpa using hy
  rcases hx' with hxa | hxb <;> rcases hy' with hya | hyb
  · rw [hxa, hya] at hd; exact not_dom_self Ps _ hd
  · rw [hxa, hyb] at hd; exact hab hd
  · rw [hxb, hya] at hd; exact hba hd
  · rw [hxb, hyb] at hd; exact not_dom_self Ps _ hd

theorem pair_conflict (Ps : List (α → Prop)) {a b : α} {P Q : α → Prop} (hP : P ∈ Ps) (hQ : Q ∈ Ps)
    (ha : P a) (hb : ¬ P b) (hb' : Q b) (ha' : ¬ Q a) : undom Ps {a, b} = {a, b} :=
  pair_neither Ps (fun hd => hb (hd.1 P hP ha)) (fun hd => ha' (hd.1 Q hQ hb'))

theorem pair_tie (Ps : List (α → Prop)) {a b : α} (h : ∀ P ∈ Ps, (P a ↔ P b)) : undom Ps {a, b} = {a, b} :=
  pair_neither Ps (fun ⟨_, P, hP, h1, h2⟩ => h2 ((h P hP).2 h1)) (fun ⟨_, P, hP, h1, h2⟩ => h2 ((h P hP).1 h1))

theorem pair_verdict (P Q : α → Prop) (a b : α) :
    (Dom [P, Q] b a ∧ undom [P, Q] {a, b} = {a}) ∨ (Dom [P, Q] a b ∧ undom [P, Q] {a, b} = {b}) ∨
      (¬ Dom [P, Q] a b ∧ ¬ Dom [P, Q] b a ∧ undom [P, Q] {a, b} = {a, b}) := by
  by_cases h1 : Dom [P, Q] b a
  · exact Or.inl ⟨h1, pair_dom _ h1⟩
  · by_cases h2 : Dom [P, Q] a b
    · refine Or.inr (Or.inl ⟨h2, ?_⟩)
      rw [Set.pair_comm]; exact pair_dom _ h2
    · exact Or.inr (Or.inr ⟨h2, h1, pair_neither _ h2 h1⟩)

end Dominance

section StrictBest

variable {α : Type*}

def Rejected (F : Set (α → ℝ)) (S : Set α) (x : α) : Prop :=
  ∃ y ∈ S, (∀ W ∈ F, W x ≤ W y) ∧ ∃ W ∈ F, W x < W y

theorem strict_best_not_rejected {F : Set (α → ℝ)} {S : Set α} {x : α} {W₀ : α → ℝ} (hW₀ : W₀ ∈ F)
    (hbest : ∀ y ∈ S, y ≠ x → W₀ y < W₀ x) : ¬ Rejected F S x := by
  rintro ⟨y, hy, hle, W, -, hlt⟩
  by_cases hyx : y = x
  · subst hyx; exact lt_irrefl _ hlt
  · exact absurd (hle W₀ hW₀) (not_le.2 (hbest y hy hyx))

theorem two_bests_permitted {F : Set (α → ℝ)} {S : Set α} {x x' : α} {W₁ W₂ : α → ℝ} (h₁ : W₁ ∈ F) (h₂ : W₂ ∈ F)
    (hx : ∀ y ∈ S, y ≠ x → W₁ y < W₁ x) (hx' : ∀ y ∈ S, y ≠ x' → W₂ y < W₂ x') :
    ¬ Rejected F S x ∧ ¬ Rejected F S x' :=
  ⟨strict_best_not_rejected h₁ hx, strict_best_not_rejected h₂ hx'⟩

end StrictBest

section Fund

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def noTop (v : ι) (u : ℝ) (i : ι) : ℝ := if i = v then -u else 0

noncomputable def top (lam u : ℝ) (_i : ι) : ℝ := -(lam * u) / Fintype.card ι

omit [DecidableEq ι] in
theorem card_pos_of (v : ι) : (0 : ℝ) < Fintype.card ι := by
  have : Nonempty ι := ⟨v⟩
  exact_mod_cast Fintype.card_pos

theorem sum_noTop (v : ι) (u : ℝ) : ∑ i : ι, noTop v u i = -u := by
  simp [noTop]

omit [DecidableEq ι] in
theorem sum_top (v : ι) (lam u : ℝ) : ∑ i : ι, top lam u i = -(lam * u) := by
  have hm := card_pos_of v
  simp only [top, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem topup_every_chooser (v : ι) (u : ℝ) (φ : ℝ → ℝ) (hφ : ConcaveOn ℝ Set.univ φ) :
    ∑ i : ι, φ (noTop v u i) ≤ ∑ i : ι, φ (top 1 u i) := by
  have hm := card_pos_of v
  set m : ℝ := (Fintype.card ι : ℝ) with hmdef
  have key := hφ.le_map_sum (t := Finset.univ) (w := fun _ => 1 / m) (p := noTop v u)
    (fun _ _ => by positivity)
    (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hmdef]; field_simp)
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at key
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_noTop] at key
  have htop : ∀ i : ι, top 1 u i = 1 / m * -u := by
    intro i; simp only [top]; ring
  simp_rw [htop]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left key hm.le
  rwa [← mul_assoc, mul_one_div_cancel hm.ne', one_mul] at this

omit [Fintype ι] in
theorem noTop_self (v : ι) (u : ℝ) : noTop v u v = -u := by simp [noTop]

theorem topup_victim_gains_iff (v : ι) {u : ℝ} (hu : 0 < u) (lam : ℝ) (i : ι) :
    noTop v u v < top lam u i ↔ lam < Fintype.card ι := by
  have hm := card_pos_of v
  rw [noTop_self]
  unfold top
  rw [lt_div_iff₀ hm]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hu.le]
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h hu]

theorem topup_min (v : ι) {u : ℝ} (hu : 0 < u) {lam : ℝ} (hlam : lam < Fintype.card ι) (i : ι) :
    noTop v u v < top lam u i :=
  (topup_victim_gains_iff v hu lam i).2 hlam

theorem topup_util_rejects (v : ι) {u : ℝ} (hu : 0 < u) {lam : ℝ} (hlam : 1 < lam) :
    ∑ i : ι, top lam u i < ∑ i : ι, noTop v u i := by
  rw [sum_top v, sum_noTop]; nlinarith

theorem topup_util_equal (v : ι) (u : ℝ) : ∑ i : ι, top 1 u i = ∑ i : ι, noTop v u i := by
  rw [sum_top v, sum_noTop]; ring

theorem topup_split (v : ι) {u : ℝ} (hu : 0 < u) {lam : ℝ} (h1 : 1 < lam) (hm : lam < Fintype.card ι) :
    ∑ i : ι, top lam u i < ∑ i : ι, noTop v u i ∧ ∀ i : ι, noTop v u v < top lam u i :=
  ⟨topup_util_rejects v hu h1, topup_min v hu hm⟩

theorem topup_pareto_worse (v : ι) {u : ℝ} (hu : 0 < u) {lam : ℝ} (hlam : (Fintype.card ι : ℝ) < lam) (i : ι) :
    top lam u i < noTop v u i := by
  have hm := card_pos_of v
  unfold top
  by_cases hi : i = v
  · rw [hi, noTop_self, div_lt_iff₀ hm]
    nlinarith [mul_lt_mul_of_pos_left hlam hu]
  · simp only [noTop, hi, ite_false]
    apply div_neg_of_neg_of_pos _ hm
    have : 0 < lam := lt_trans hm hlam
    nlinarith [mul_pos this hu]

theorem topup_at_one (v : ι) {u : ℝ} (hu : 0 < u) (h2 : 2 ≤ Fintype.card ι) :
    (∀ φ : ℝ → ℝ, ConcaveOn ℝ Set.univ φ → ∑ i : ι, φ (noTop v u i) ≤ ∑ i : ι, φ (top 1 u i)) ∧
      ∑ i : ι, top 1 u i = ∑ i : ι, noTop v u i ∧ ∀ i : ι, noTop v u v < top 1 u i := by
  refine ⟨fun φ hφ => topup_every_chooser v u φ hφ, topup_util_equal v u, topup_min v hu ?_⟩
  have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h2
  linarith

end Fund

end NoChoiceTaxIntl
