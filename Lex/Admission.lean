import Lex.ModelCertify
import Lex.ChooserFacts
import Lex.General.Thresholds

open Finset Set

namespace Admission

open Lex ModelCertify

variable {Θ : Type*}

def WeakOn (A : Set Θ) (a b : Θ → (ℝ → ℝ) → ℝ) : Prop :=
  ∀ θ ∈ A, ∀ φ, Chooser φ → b θ φ ≤ a θ φ

def StrictSome (A : Set Θ) (a b : Θ → (ℝ → ℝ) → ℝ) : Prop :=
  ∃ θ ∈ A, ∃ φ, Chooser φ ∧ b θ φ < a θ φ

def Beats (A : Set Θ) (a b : Θ → (ℝ → ℝ) → ℝ) : Prop := WeakOn A a b ∧ StrictSome A a b

def Split (A : Set Θ) (a b : Θ → (ℝ → ℝ) → ℝ) : Prop := ¬ Beats A a b ∧ ¬ Beats A b a

theorem beats_univ_iff_certified {n : ℕ} (a b : Fin n → (ℝ → ℝ) → ℝ) :
    Beats Set.univ a b ↔ Certified a b := by
  rw [certified_iff]
  constructor
  · rintro ⟨hw, θ, -, φ, hφ, hlt⟩
    exact ⟨fun m φ hφ => hw m (mem_univ m) φ hφ, θ, φ, hφ, hlt⟩
  · rintro ⟨hw, m, φ, hφ, hlt⟩
    exact ⟨fun θ _ φ hφ => hw θ φ hφ, m, mem_univ m, φ, hφ, hlt⟩

theorem eventually_all_models [Finite Θ] {P : Θ → ℕ → Prop} :
    (∀ θ, ∀ᶠ T in Filter.atTop, P θ T) ↔ ∀ᶠ T in Filter.atTop, ∀ θ, P θ T :=
  Filter.eventually_all.symm

theorem WeakOn.mono {A B : Set Θ} {a b : Θ → (ℝ → ℝ) → ℝ} (hAB : A ⊆ B) (h : WeakOn B a b) : WeakOn A a b :=
  fun θ hθ φ hφ => h θ (hAB hθ) φ hφ

theorem beats_of_subset {A B : Set Θ} {a b : Θ → (ℝ → ℝ) → ℝ} (hAB : A ⊆ B) (hw : WeakOn B a b)
    (hs : StrictSome A a b) : Beats B a b := by
  obtain ⟨θ, hθ, φ, hφ, hlt⟩ := hs
  exact ⟨hw, θ, hAB hθ, φ, hφ, hlt⟩

theorem beats_of_premise {P : Θ → Prop} {A : Set Θ} {a b : Θ → (ℝ → ℝ) → ℝ} (hA : A ⊆ {θ | P θ})
    (hweak : ∀ θ, P θ → ∀ φ, Chooser φ → b θ φ ≤ a θ φ) (hs : StrictSome A a b) : Beats A a b :=
  ⟨fun θ hθ φ hφ => hweak θ (hA hθ) φ hφ, hs⟩

theorem not_beats_of_reverse {A : Set Θ} {a b : Θ → (ℝ → ℝ) → ℝ}
    (h : ∃ θ ∈ A, ∃ φ, Chooser φ ∧ a θ φ < b θ φ) : ¬ Beats A a b := by
  rintro ⟨hw, -⟩
  obtain ⟨θ, hθ, φ, hφ, hlt⟩ := h
  exact absurd (hw θ hθ φ hφ) (not_le.2 hlt)

theorem beats_asymm {A : Set Θ} {a b : Θ → (ℝ → ℝ) → ℝ} (h : Beats A a b) : ¬ Beats A b a :=
  not_beats_of_reverse (by obtain ⟨θ, hθ, φ, hφ, hlt⟩ := h.2; exact ⟨θ, hθ, φ, hφ, hlt⟩)

theorem split_of_opposed {A : Set Θ} {a b : Θ → (ℝ → ℝ) → ℝ}
    (h1 : ∃ θ ∈ A, ∃ φ, Chooser φ ∧ a θ φ < b θ φ) (h2 : ∃ θ ∈ A, ∃ φ, Chooser φ ∧ b θ φ < a θ φ) :
    Split A a b :=
  ⟨not_beats_of_reverse h1, not_beats_of_reverse h2⟩

theorem point_beats_range_split {A : Set Θ} {a b : Θ → (ℝ → ℝ) → ℝ} {θ₀ θ₁ : Θ} (h₀ : θ₀ ∈ A) (h₁ : θ₁ ∈ A)
    (hpt : Beats {θ₀} a b) {ψ : ℝ → ℝ} (hψ : Chooser ψ) (hrev : a θ₁ ψ < b θ₁ ψ) : Split A a b := by
  obtain ⟨-, θ, hθ, φ, hφ, hlt⟩ := hpt
  rw [mem_singleton_iff] at hθ
  subst hθ
  exact split_of_opposed ⟨θ₁, h₁, ψ, hψ, hrev⟩ ⟨θ, h₀, φ, hφ, hlt⟩

theorem affine_nonneg_Icc {lo hi α β : ℝ} (hlh : lo ≤ hi) :
    (∀ θ ∈ Icc lo hi, 0 ≤ α + β * θ) ↔ 0 ≤ α + β * lo ∧ 0 ≤ α + β * hi :=
  Chooser.affine_nonneg_Icc hlh

def affineLot {k : ℕ} (p x y : Fin k → ℝ) : ℝ → (ℝ → ℝ) → ℝ :=
  fun θ φ => ∑ i, p i * φ (x i + y i * θ)

theorem weakOn_Icc_of_corners {k : ℕ} {p xa ya xb yb : Fin k → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi)
    (hp : ∀ i, 0 ≤ p i) (hlo : ∀ i, xb i + yb i * lo ≤ xa i + ya i * lo)
    (hhi : ∀ i, xb i + yb i * hi ≤ xa i + ya i * hi) :
    WeakOn (Icc lo hi) (affineLot p xa ya) (affineLot p xb yb) := by
  intro θ hθ φ hφ
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hφ.1 ?_) (hp i)
  have := (affine_nonneg_Icc (α := xa i - xb i) (β := ya i - yb i) hlh).2
    ⟨by linarith [hlo i], by linarith [hhi i]⟩ θ hθ
  linarith

noncomputable def drop (φ : ℝ → ℝ) (w L : ℝ) : ℝ := φ w - φ (w - L)

theorem drop_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) (w : ℝ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ drop φ w L :=
  sub_nonneg.2 (hφ.1 (by linarith))

theorem drop_id (w L : ℝ) : drop id w L = L := by simp [drop]

theorem drop_zero (φ : ℝ → ℝ) (w : ℝ) : drop φ w 0 = 0 := by simp [drop]

theorem chord {φ : ℝ → ℝ} (hφ : Chooser φ) (w : ℝ) {L H : ℝ} (hL : 0 ≤ L) (hH : 0 < H) (hLH : L ≤ H) :
    H * drop φ w L ≤ L * drop φ w H :=
  Chooser.drop_ratio hφ w hL hLH

theorem every_le_iff {a b c H : ℝ} (w : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hH : 0 ≤ H) :
    (∀ φ : ℝ → ℝ, Chooser φ → a * drop φ w c ≤ b * drop φ w H) ↔ a = 0 ∨ (c ≤ H ∧ a * c ≤ b * H) :=
  Lex.General.Thresholds.weighted_drops_iff ha hb hc hH

noncomputable def lossLaw (q : ℝ → ℝ) (L w : ℝ) : ℝ → (ℝ → ℝ) → ℝ := fun θ φ => φ w - q θ * drop φ w L

theorem lossLaw_eq (q : ℝ → ℝ) (L w θ : ℝ) (φ : ℝ → ℝ) :
    lossLaw q L w θ φ = (1 - q θ) * φ w + q θ * φ (w - L) := by
  simp only [lossLaw, drop]; ring

def aff (q₀ q₁ : ℝ) : ℝ → ℝ := fun θ => q₀ + q₁ * θ

theorem range_every_iff {lo hi x₀ x₁ y₀ y₁ Lx Ly w : ℝ} (hlh : lo ≤ hi)
    (hx : ∀ θ ∈ Icc lo hi, 0 < aff x₀ x₁ θ) (hy : ∀ θ ∈ Icc lo hi, 0 ≤ aff y₀ y₁ θ)
    (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    WeakOn (Icc lo hi) (lossLaw (aff x₀ x₁) Lx w) (lossLaw (aff y₀ y₁) Ly w) ↔
      Lx ≤ Ly ∧ aff x₀ x₁ lo * Lx ≤ aff y₀ y₁ lo * Ly ∧ aff x₀ x₁ hi * Lx ≤ aff y₀ y₁ hi * Ly := by
  have hlo : lo ∈ Icc lo hi := ⟨le_rfl, hlh⟩
  have hhi : hi ∈ Icc lo hi := ⟨hlh, le_rfl⟩
  have pt : ∀ θ ∈ Icc lo hi, (∀ φ, Chooser φ → lossLaw (aff y₀ y₁) Ly w θ φ ≤ lossLaw (aff x₀ x₁) Lx w θ φ) ↔
      (Lx ≤ Ly ∧ aff x₀ x₁ θ * Lx ≤ aff y₀ y₁ θ * Ly) := by
    intro θ hθ
    have e := every_le_iff w (hx θ hθ).le (hy θ hθ) hLx hLy
    simp only [lossLaw]
    constructor
    · intro h
      rcases e.1 (fun φ hφ => by have := h φ hφ; linarith) with h0 | h1
      · exact absurd h0 (hx θ hθ).ne'
      · exact h1
    · intro h φ hφ
      have := e.2 (Or.inr h) φ hφ
      linarith
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (pt lo hlo).1 (h lo hlo)
    exact ⟨h1, h2, ((pt hi hhi).1 (h hi hhi)).2⟩
  · rintro ⟨h1, h2, h3⟩ θ hθ
    refine (pt θ hθ).2 ⟨h1, ?_⟩
    have := (affine_nonneg_Icc (α := y₀ * Ly - x₀ * Lx) (β := y₁ * Ly - x₁ * Lx) hlh).2
      ⟨by simp only [aff] at h2; linarith, by simp only [aff] at h3; linarith⟩ θ hθ
    simp only [aff]; linarith

theorem util_lt {q r : ℝ → ℝ} {Lx Ly w θ : ℝ} (h : q θ * Lx < r θ * Ly) :
    lossLaw r Ly w θ id < lossLaw q Lx w θ id := by
  simp only [lossLaw, drop_id]; linarith

theorem range_split {lo hi x₀ x₁ y₀ y₁ Lx Ly w : ℝ} (hlh : lo ≤ hi)
    (hlo : aff x₀ x₁ lo * Lx < aff y₀ y₁ lo * Ly) (hhi : aff y₀ y₁ hi * Ly < aff x₀ x₁ hi * Lx) :
    Split (Icc lo hi) (lossLaw (aff x₀ x₁) Lx w) (lossLaw (aff y₀ y₁) Ly w) :=
  split_of_opposed ⟨hi, ⟨hlh, le_rfl⟩, id, chooser_id, util_lt hhi⟩
    ⟨lo, ⟨le_rfl, hlh⟩, id, chooser_id, util_lt hlo⟩

theorem range_trichotomy (A : Set ℝ) (a b : ℝ → (ℝ → ℝ) → ℝ) :
    Beats A a b ∨ Beats A b a ∨ Split A a b := by
  by_cases h1 : Beats A a b
  · exact Or.inl h1
  · by_cases h2 : Beats A b a
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

theorem strict_on_subinterval {lo hi α β θ₀ : ℝ} (hlt : lo < hi) (h0 : θ₀ ∈ Icc lo hi) (hpos : 0 < α + β * θ₀) :
    ∃ u v, lo ≤ u ∧ u < v ∧ v ≤ hi ∧ ∀ θ ∈ Icc u v, 0 < α + β * θ := by
  obtain ⟨hl, hh⟩ := h0
  set d := |β| + 1 with hd
  have hdpos : 0 < d := by positivity
  set ε := (α + β * θ₀) / (2 * d) with hε
  have hεpos : 0 < ε := by positivity
  have key : ∀ θ, |θ - θ₀| ≤ ε → 0 < α + β * θ := by
    intro θ hθ
    have h1 : |β * (θ - θ₀)| ≤ |β| * ε := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hθ (abs_nonneg _)
    have h2 : |β| * ε < α + β * θ₀ := by
      rw [hε]
      have : |β| < 2 * d := by rw [hd]; linarith [abs_nonneg β]
      calc |β| * ((α + β * θ₀) / (2 * d)) = (α + β * θ₀) * (|β| / (2 * d)) := by ring
        _ < (α + β * θ₀) * 1 := by
          apply mul_lt_mul_of_pos_left _ hpos
          rw [div_lt_one (by positivity)]; exact this
        _ = α + β * θ₀ := mul_one _
    have h3 := neg_abs_le (β * (θ - θ₀))
    nlinarith
  rcases lt_or_ge θ₀ hi with hθhi | hθhi
  · refine ⟨θ₀, min hi (θ₀ + ε), hl, lt_min hθhi (by linarith), min_le_left _ _, fun θ ⟨h1, h2⟩ => key θ ?_⟩
    rw [abs_le]; constructor <;> linarith [min_le_right hi (θ₀ + ε)]
  · have hθ : θ₀ = hi := le_antisymm hh hθhi
    refine ⟨max lo (θ₀ - ε), θ₀, le_max_left _ _, max_lt (by linarith) (by linarith), hh,
      fun θ ⟨h1, h2⟩ => key θ ?_⟩
    rw [abs_le]; constructor <;> linarith [le_max_right lo (θ₀ - ε)]

theorem consistency_model :
    Beats {0} (lossLaw (aff 0 1) 1 0) (lossLaw (aff (1 / 4) 0) 2 0) ∧
      Split (Icc 0 1) (lossLaw (aff 0 1) 1 0) (lossLaw (aff (1 / 4) 0) 2 0) ∧
      WeakOn (Icc 0 (1 / 4)) (lossLaw (aff 0 1) 1 0) (lossLaw (aff (1 / 4) 0) 2 0) := by
  have hpt : Beats {0} (lossLaw (aff 0 1) 1 0) (lossLaw (aff (1 / 4) 0) 2 0) := by
    refine ⟨fun θ hθ φ hφ => ?_, 0, rfl, id, chooser_id, ?_⟩
    · rw [mem_singleton_iff] at hθ; subst hθ
      have := drop_nonneg hφ 0 (by norm_num : (0 : ℝ) ≤ 2)
      simp only [lossLaw, aff]; nlinarith
    · simp only [lossLaw, aff, drop_id]; norm_num
  refine ⟨hpt, point_beats_range_split (θ₀ := 0) (θ₁ := 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ hpt
    chooser_id ?_, ?_⟩
  · simp only [lossLaw, aff, drop_id]; norm_num
  · intro θ ⟨h0, h1⟩ φ hφ
    have hd1 := drop_nonneg hφ 0 (by norm_num : (0 : ℝ) ≤ 1)
    have hc := chord hφ 0 (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 2) (by norm_num)
    simp only [lossLaw, aff]
    nlinarith

end Admission
