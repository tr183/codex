import Lex.CareErrors

open Finset

namespace Lex.CareErrorsShips

open CareErrors

section Clean

variable {Y₁ Y₂ : Type*}

def sc1 (c₁ : Y₁ → ℝ) (N₁ G : Y₁ → Y₂ → ℝ) (y₁ : Y₁) (y₂ : Y₂) : ℝ := c₁ y₁ + N₁ y₁ y₂ + G y₁ y₂

def sc2 (c₂ : Y₂ → ℝ) (N₂ F G : Y₁ → Y₂ → ℝ) (y₁ : Y₁) (y₂ : Y₂) : ℝ := c₂ y₂ + N₂ y₁ y₂ + (F y₁ y₂ - G y₁ y₂)

def social (c₁ : Y₁ → ℝ) (c₂ : Y₂ → ℝ) (N₁ N₂ F : Y₁ → Y₂ → ℝ) (y₁ : Y₁) (y₂ : Y₂) : ℝ :=
  c₁ y₁ + c₂ y₂ + N₁ y₁ y₂ + N₂ y₁ y₂ + F y₁ y₂

def ShipsEfficient (c₁ : Y₁ → ℝ) (c₂ : Y₂ → ℝ) (N₁ N₂ F : Y₁ → Y₂ → ℝ) (a : Y₁) (b : Y₂) : Prop :=
  ∀ y₁ y₂, social c₁ c₂ N₁ N₂ F a b ≤ social c₁ c₂ N₁ N₂ F y₁ y₂

def constSplit (α : ℝ) (F : Y₁ → Y₂ → ℝ) : Y₁ → Y₂ → ℝ := fun y₁ y₂ => α * F y₁ y₂

theorem ships_sum (c₁ : Y₁ → ℝ) (c₂ : Y₂ → ℝ) (N₁ N₂ F G : Y₁ → Y₂ → ℝ) (y₁ : Y₁) (y₂ : Y₂) :
    sc1 c₁ N₁ G y₁ y₂ + sc2 c₂ N₂ F G y₁ y₂ = social c₁ c₂ N₁ N₂ F y₁ y₂ := by
  unfold sc1 sc2 social; ring

def Ship1OK (c₁ : Y₁ → ℝ) (N₁ G : Y₁ → Y₂ → ℝ) (a : Y₁) (b : Y₂) : Prop :=
  ∀ y, c₁ a - c₁ y ≤ (N₁ y b - N₁ a b) + (G y b - G a b)

def Ship2OK (c₂ : Y₂ → ℝ) (N₂ F G : Y₁ → Y₂ → ℝ) (a : Y₁) (b : Y₂) : Prop :=
  ∀ y, c₂ b - c₂ y ≤ (N₂ a y - N₂ a b) + ((F a y - G a y) - (F a b - G a b))

theorem ships_nash_iff {c₁ : Y₁ → ℝ} {c₂ : Y₂ → ℝ} {N₁ N₂ F G : Y₁ → Y₂ → ℝ} {a : Y₁} {b : Y₂} :
    Torts.Nash (sc1 c₁ N₁ G) (sc2 c₂ N₂ F G) a b ↔ Ship1OK c₁ N₁ G a b ∧ Ship2OK c₂ N₂ F G a b := by
  unfold Torts.Nash sc1 sc2 Ship1OK Ship2OK
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun y => by have := h1 y; linarith, fun y => by have := h2 y; linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun y => by have := h1 y; linarith, fun y => by have := h2 y; linarith⟩

theorem rules_convex {c₁ : Y₁ → ℝ} {c₂ : Y₂ → ℝ} {N₁ N₂ F G G' : Y₁ → Y₂ → ℝ} {a : Y₁} {b : Y₂} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : Torts.Nash (sc1 c₁ N₁ G) (sc2 c₂ N₂ F G) a b)
    (h' : Torts.Nash (sc1 c₁ N₁ G') (sc2 c₂ N₂ F G') a b) :
    Torts.Nash (sc1 c₁ N₁ (fun y₁ y₂ => t * G y₁ y₂ + (1 - t) * G' y₁ y₂))
      (sc2 c₂ N₂ F (fun y₁ y₂ => t * G y₁ y₂ + (1 - t) * G' y₁ y₂)) a b := by
  rw [ships_nash_iff] at h h' ⊢
  have ht' : 0 ≤ 1 - t := by linarith
  refine ⟨fun y => ?_, fun y => ?_⟩
  · have e1 := mul_le_mul_of_nonneg_left (h.1 y) ht0
    have e2 := mul_le_mul_of_nonneg_left (h'.1 y) ht'
    nlinarith
  · have e1 := mul_le_mul_of_nonneg_left (h.2 y) ht0
    have e2 := mul_le_mul_of_nonneg_left (h'.2 y) ht'
    nlinarith

theorem ship1_mono {c₁ : Y₁ → ℝ} {N₁ F : Y₁ → Y₂ → ℝ} {a : Y₁} {b : Y₂} (hF : ∀ y, F a b ≤ F y b) {α α' : ℝ}
    (hα : α ≤ α') (h : Ship1OK c₁ N₁ (constSplit α F) a b) : Ship1OK c₁ N₁ (constSplit α' F) a b := fun y => by
  have h1 := h y
  have h2 := mul_le_mul_of_nonneg_right hα (sub_nonneg.2 (hF y))
  unfold constSplit at h1 ⊢
  nlinarith

theorem ship2_anti {c₂ : Y₂ → ℝ} {N₂ F : Y₁ → Y₂ → ℝ} {a : Y₁} {b : Y₂} (hF : ∀ y, F a b ≤ F a y) {α α' : ℝ}
    (hα : α' ≤ α) (h : Ship2OK c₂ N₂ F (constSplit α F) a b) : Ship2OK c₂ N₂ F (constSplit α' F) a b := fun y => by
  have h1 := h y
  have h2 := mul_le_mul_of_nonneg_right hα (sub_nonneg.2 (hF y))
  unfold constSplit at h1 ⊢
  nlinarith

theorem split_interval {c₁ : Y₁ → ℝ} {c₂ : Y₂ → ℝ} {N₁ N₂ F : Y₁ → Y₂ → ℝ} {a : Y₁} {b : Y₂}
    (hF1 : ∀ y, F a b ≤ F y b) (hF2 : ∀ y, F a b ≤ F a y) {α₁ α α₂ : ℝ} (h1 : α₁ ≤ α) (h2 : α ≤ α₂)
    (hN1 : Torts.Nash (sc1 c₁ N₁ (constSplit α₁ F)) (sc2 c₂ N₂ F (constSplit α₁ F)) a b)
    (hN2 : Torts.Nash (sc1 c₁ N₁ (constSplit α₂ F)) (sc2 c₂ N₂ F (constSplit α₂ F)) a b) :
    Torts.Nash (sc1 c₁ N₁ (constSplit α F)) (sc2 c₂ N₂ F (constSplit α F)) a b :=
  ships_nash_iff.2 ⟨ship1_mono hF1 h1 (ships_nash_iff.1 hN1).1, ship2_anti hF2 h2 (ships_nash_iff.1 hN2).2⟩

theorem ships_errorFree {c₁ : Y₁ → ℝ} {c₂ : Y₂ → ℝ} {N₁ N₂ F : Y₁ → Y₂ → ℝ} {a : Y₁} {b : Y₂}
    (h1 : ∀ y, F y b = 0) (h2 : ∀ y, F a y = 0) (α α' : ℝ) :
    Torts.Nash (sc1 c₁ N₁ (constSplit α F)) (sc2 c₂ N₂ F (constSplit α F)) a b ↔
      Torts.Nash (sc1 c₁ N₁ (constSplit α' F)) (sc2 c₂ N₂ F (constSplit α' F)) a b := by
  rw [ships_nash_iff, ships_nash_iff]
  unfold Ship1OK Ship2OK constSplit
  simp only [h1, h2, mul_zero]

def sh (ε : ℝ) (y : Bool) : ℝ := if y then ε else 1

structure Bin where
  ε₁ : ℝ
  ε₂ : ℝ
  p₀₀ : ℝ
  p₁ : ℝ
  p₂ : ℝ
  p₁₂ : ℝ
  β : ℝ
  L : ℝ
  k₁ : ℝ
  k₂ : ℝ

namespace Bin

variable (M : Bin)

def F (y₁ y₂ : Bool) : ℝ := sh M.ε₁ y₁ * sh M.ε₂ y₂ * (M.p₁₂ * M.L)

def N₁ (y₁ y₂ : Bool) : ℝ :=
  (1 - sh M.ε₁ y₁) * (1 - sh M.ε₂ y₂) * (M.p₀₀ * M.β * M.L) + sh M.ε₁ y₁ * (1 - sh M.ε₂ y₂) * (M.p₁ * M.L)

def N₂ (y₁ y₂ : Bool) : ℝ :=
  (1 - sh M.ε₁ y₁) * (1 - sh M.ε₂ y₂) * (M.p₀₀ * (1 - M.β) * M.L) + (1 - sh M.ε₁ y₁) * sh M.ε₂ y₂ * (M.p₂ * M.L)

def c₁ (y : Bool) : ℝ := if y then M.k₁ else 0

def c₂ (y : Bool) : ℝ := if y then M.k₂ else 0

def Keeps (α : ℝ) : Prop :=
  Torts.Nash (sc1 M.c₁ M.N₁ (constSplit α M.F)) (sc2 M.c₂ M.N₂ M.F (constSplit α M.F)) true true

theorem bothFault_eq : M.F true true = M.ε₁ * M.ε₂ * (M.p₁₂ * M.L) := by
  simp [F, sh]

theorem bothFault_pos (h1 : 0 < M.ε₁) (h2 : 0 < M.ε₂) (hp : 0 < M.p₁₂) (hL : 0 < M.L) : 0 < M.F true true := by
  rw [bothFault_eq]; positivity

theorem ship1_iff {α : ℝ} : Ship1OK M.c₁ M.N₁ (constSplit α M.F) true true ↔
    M.k₁ ≤ (1 - M.ε₁) * M.L * ((1 - M.ε₂) * (M.p₁ - M.β * M.p₀₀) + M.ε₂ * α * M.p₁₂) := by
  have e : (M.N₁ false true - M.N₁ true true) + (constSplit α M.F false true - constSplit α M.F true true) =
      (1 - M.ε₁) * M.L * ((1 - M.ε₂) * (M.p₁ - M.β * M.p₀₀) + M.ε₂ * α * M.p₁₂) := by
    simp only [N₁, F, constSplit, sh, Bool.false_eq_true, ite_false, ite_true]; ring
  constructor
  · intro h
    have := h false
    simp only [c₁, Bool.false_eq_true, ite_false, ite_true, sub_zero] at this
    linarith
  · intro H y
    cases y
    · simp only [c₁, Bool.false_eq_true, ite_false, ite_true, sub_zero]; linarith
    · simp

theorem ship2_iff {α : ℝ} : Ship2OK M.c₂ M.N₂ M.F (constSplit α M.F) true true ↔
    M.k₂ ≤ (1 - M.ε₂) * M.L * ((1 - M.ε₁) * (M.p₂ - (1 - M.β) * M.p₀₀) + M.ε₁ * (1 - α) * M.p₁₂) := by
  have e : (M.N₂ true false - M.N₂ true true) + ((M.F true false - constSplit α M.F true false) -
      (M.F true true - constSplit α M.F true true)) =
      (1 - M.ε₂) * M.L * ((1 - M.ε₁) * (M.p₂ - (1 - M.β) * M.p₀₀) + M.ε₁ * (1 - α) * M.p₁₂) := by
    simp only [N₂, F, constSplit, sh, Bool.false_eq_true, ite_false, ite_true]; ring
  constructor
  · intro h
    have := h false
    simp only [c₂, Bool.false_eq_true, ite_false, ite_true, sub_zero] at this
    linarith
  · intro H y
    cases y
    · simp only [c₂, Bool.false_eq_true, ite_false, ite_true, sub_zero]; linarith
    · simp

theorem keeps_iff {α : ℝ} : M.Keeps α ↔
    M.k₁ ≤ (1 - M.ε₁) * M.L * ((1 - M.ε₂) * (M.p₁ - M.β * M.p₀₀) + M.ε₂ * α * M.p₁₂) ∧
      M.k₂ ≤ (1 - M.ε₂) * M.L * ((1 - M.ε₁) * (M.p₂ - (1 - M.β) * M.p₀₀) + M.ε₁ * (1 - α) * M.p₁₂) := by
  unfold Keeps
  rw [ships_nash_iff, ship1_iff, ship2_iff]

noncomputable def lo : ℝ :=
  (M.k₁ - (1 - M.ε₁) * M.L * ((1 - M.ε₂) * (M.p₁ - M.β * M.p₀₀))) / ((1 - M.ε₁) * M.ε₂ * M.p₁₂ * M.L)

noncomputable def hi : ℝ :=
  1 - (M.k₂ - (1 - M.ε₂) * M.L * ((1 - M.ε₁) * (M.p₂ - (1 - M.β) * M.p₀₀))) / ((1 - M.ε₂) * M.ε₁ * M.p₁₂ * M.L)

theorem keeps_iff_interval (hP1 : 0 < (1 - M.ε₁) * M.ε₂ * M.p₁₂ * M.L) (hP2 : 0 < (1 - M.ε₂) * M.ε₁ * M.p₁₂ * M.L)
    {α : ℝ} : M.Keeps α ↔ M.lo ≤ α ∧ α ≤ M.hi := by
  rw [keeps_iff]
  unfold lo hi
  have e1 : (1 - M.ε₁) * M.L * ((1 - M.ε₂) * (M.p₁ - M.β * M.p₀₀) + M.ε₂ * α * M.p₁₂) =
      (1 - M.ε₁) * M.L * ((1 - M.ε₂) * (M.p₁ - M.β * M.p₀₀)) + α * ((1 - M.ε₁) * M.ε₂ * M.p₁₂ * M.L) := by ring
  have e2 : (1 - M.ε₂) * M.L * ((1 - M.ε₁) * (M.p₂ - (1 - M.β) * M.p₀₀) + M.ε₁ * (1 - α) * M.p₁₂) =
      (1 - M.ε₂) * M.L * ((1 - M.ε₁) * (M.p₂ - (1 - M.β) * M.p₀₀)) +
        (1 - α) * ((1 - M.ε₂) * M.ε₁ * M.p₁₂ * M.L) := by ring
  rw [e1, e2, div_le_iff₀ hP1, le_sub_comm, div_le_iff₀ hP2]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem eff_ship1 (hE : ShipsEfficient M.c₁ M.c₂ M.N₁ M.N₂ M.F true true) :
    M.k₁ ≤ (1 - M.ε₁) * M.L * ((1 - M.ε₂) * (M.p₁ - M.p₀₀) + M.ε₂ * (M.p₁₂ - M.p₂)) := by
  have h := hE false true
  simp only [social, c₁, c₂, N₁, N₂, F, sh, Bool.false_eq_true, ite_false, ite_true] at h
  nlinarith

theorem eff_ship2 (hE : ShipsEfficient M.c₁ M.c₂ M.N₁ M.N₂ M.F true true) :
    M.k₂ ≤ (1 - M.ε₂) * M.L * ((1 - M.ε₁) * (M.p₂ - M.p₀₀) + M.ε₁ * (M.p₁₂ - M.p₁)) := by
  have h := hE true false
  simp only [social, c₁, c₂, N₁, N₂, F, sh, Bool.false_eq_true, ite_false, ite_true] at h
  nlinarith

theorem causal_keeps (hE : ShipsEfficient M.c₁ M.c₂ M.N₁ M.N₂ M.F true true) (hβ0 : 0 ≤ M.β) (hβ1 : M.β ≤ 1)
    (hp : 0 ≤ M.p₀₀) (h10 : 0 ≤ M.ε₁) (h11 : M.ε₁ ≤ 1) (h20 : 0 ≤ M.ε₂) (h21 : M.ε₂ ≤ 1) (hL : 0 ≤ M.L) {α : ℝ}
    (hα1 : M.p₁₂ - M.p₂ ≤ α * M.p₁₂) (hα2 : M.p₁₂ - M.p₁ ≤ (1 - α) * M.p₁₂) : M.Keeps α := by
  rw [keeps_iff]
  have k1 := M.eff_ship1 hE
  have k2 := M.eff_ship2 hE
  have hX1 : (1 - M.ε₂) * (M.p₁ - M.p₀₀) + M.ε₂ * (M.p₁₂ - M.p₂) ≤
      (1 - M.ε₂) * (M.p₁ - M.β * M.p₀₀) + M.ε₂ * α * M.p₁₂ := by
    nlinarith [mul_nonneg (sub_nonneg.2 h21) (mul_nonneg (sub_nonneg.2 hβ1) hp),
      mul_nonneg h20 (sub_nonneg.2 hα1)]
  have hX2 : (1 - M.ε₁) * (M.p₂ - M.p₀₀) + M.ε₁ * (M.p₁₂ - M.p₁) ≤
      (1 - M.ε₁) * (M.p₂ - (1 - M.β) * M.p₀₀) + M.ε₁ * (1 - α) * M.p₁₂ := by
    nlinarith [mul_nonneg (sub_nonneg.2 h11) (mul_nonneg hβ0 hp), mul_nonneg h10 (sub_nonneg.2 hα2)]
  exact ⟨k1.trans (mul_le_mul_of_nonneg_left hX1 (mul_nonneg (sub_nonneg.2 h11) hL)),
    k2.trans (mul_le_mul_of_nonneg_left hX2 (mul_nonneg (sub_nonneg.2 h21) hL))⟩

theorem equal_keeps (hE : ShipsEfficient M.c₁ M.c₂ M.N₁ M.N₂ M.F true true) (hβ0 : 0 ≤ M.β) (hβ1 : M.β ≤ 1)
    (hp : 0 ≤ M.p₀₀) (h10 : 0 ≤ M.ε₁) (h11 : M.ε₁ ≤ 1) (h20 : 0 ≤ M.ε₂) (h21 : M.ε₂ ≤ 1) (hL : 0 ≤ M.L)
    (hq1 : M.p₁₂ ≤ 2 * M.p₁) (hq2 : M.p₁₂ ≤ 2 * M.p₂) : M.Keeps (1 / 2) :=
  M.causal_keeps hE hβ0 hβ1 hp h10 h11 h20 h21 hL (by linarith) (by linarith)

theorem all_splits_keep (h11 : M.ε₁ ≤ 1) (h20 : 0 ≤ M.ε₂) (h21 : M.ε₂ ≤ 1) (h10 : 0 ≤ M.ε₁) (hL : 0 ≤ M.L)
    (hp : 0 ≤ M.p₁₂) (hs1 : M.k₁ ≤ (1 - M.ε₁) * M.L * ((1 - M.ε₂) * (M.p₁ - M.β * M.p₀₀)))
    (hs2 : M.k₂ ≤ (1 - M.ε₂) * M.L * ((1 - M.ε₁) * (M.p₂ - (1 - M.β) * M.p₀₀))) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) : M.Keeps α := by
  rw [keeps_iff]
  have a1 : 0 ≤ (1 - M.ε₁) * M.L * (M.ε₂ * α * M.p₁₂) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 h11) hL) (mul_nonneg (mul_nonneg h20 hα0) hp)
  have a2 : 0 ≤ (1 - M.ε₂) * M.L * (M.ε₁ * (1 - α) * M.p₁₂) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 h21) hL) (mul_nonneg (mul_nonneg h10 (sub_nonneg.2 hα1)) hp)
  constructor <;> nlinarith

theorem keeps_errorFree (h1 : M.ε₁ = 0) (h2 : M.ε₂ = 0) (α α' : ℝ) : M.Keeps α ↔ M.Keeps α' := by
  unfold Keeps
  exact ships_errorFree (fun y => by simp [F, sh, h2]) (fun y => by simp [F, sh, h1]) α α'

end Bin

end Clean

theorem proj_mem {lo hi : ℝ} (h : lo ≤ hi) : lo ≤ max lo (min hi (1 / 2)) ∧ max lo (min hi (1 / 2)) ≤ hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem proj_closest {lo hi a : ℝ} (h1 : lo ≤ a) (h2 : a ≤ hi) :
    |max lo (min hi (1 / 2)) - 1 / 2| ≤ |a - 1 / 2| := by
  rcases lt_or_ge (1 / 2 : ℝ) lo with h | h
  · rw [min_eq_right (by linarith), max_eq_left h.le, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith
  · rcases lt_or_ge hi (1 / 2 : ℝ) with h' | h'
    · rw [min_eq_left h'.le, max_eq_right (h1.trans h2), abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
    · rw [min_eq_right h', max_eq_right h, sub_self, abs_zero]
      exact abs_nonneg _

theorem proj_closest_strict {lo hi a : ℝ} (h1 : lo ≤ a) (h2 : a ≤ hi) (hne : a ≠ max lo (min hi (1 / 2))) :
    |max lo (min hi (1 / 2)) - 1 / 2| < |a - 1 / 2| := by
  rcases lt_or_ge (1 / 2 : ℝ) lo with h | h
  · rw [min_eq_right (by linarith), max_eq_left h.le] at hne ⊢
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    exact sub_lt_sub_right (lt_of_le_of_ne h1 (Ne.symm hne)) _
  · rcases lt_or_ge hi (1 / 2 : ℝ) with h' | h'
    · rw [min_eq_left h'.le, max_eq_right (h1.trans h2)] at hne ⊢
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      have : a < hi := lt_of_le_of_ne h2 hne
      linarith
    · rw [min_eq_right h', max_eq_right h] at hne ⊢
      rw [sub_self, abs_zero]
      exact abs_pos.2 (sub_ne_zero.2 hne)

theorem two_point_le {φ : ℝ → ℝ} (hφ : Chooser φ) {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (h1 : b₁ ≤ a₁)
    (h2 : b₁ + b₂ ≤ a₁ + a₂) : φ b₁ + φ b₂ ≤ φ a₁ + φ a₂ :=
  Chooser.two_point_spread hφ h1 (h1.trans ha) h2

section Veil

variable {W : World} {C : Contract W}

def SplitLaw (C : Contract W) (l : C.Law) (w0 : C.State → W.Being → ℝ) (v j : C.State → W.Being)
    (L a : C.State → ℝ) : Prop :=
  ∀ s, C.welfare l s (v s) = w0 s (v s) - a s * L s ∧ C.welfare l s (j s) = w0 s (j s) - (1 - a s) * L s ∧
    ∀ b, b ≠ v s → b ≠ j s → C.welfare l s b = w0 s b

theorem closer_prefers (S : Finset W.Being) {lA lB : C.Law} {w0 : C.State → W.Being → ℝ}
    {v j : C.State → W.Being} {L a a' : C.State → ℝ} (hv : ∀ s, v s ∈ S) (hj : ∀ s, j s ∈ S)
    (hvj : ∀ s, v s ≠ j s) (hch : ∀ s, C.chance (v s) = C.chance (j s)) (hbase : ∀ s, w0 s (v s) = w0 s (j s))
    (hL : ∀ s, 0 ≤ L s) (hA : SplitLaw C lA w0 v j L a) (hB : SplitLaw C lB w0 v j L a')
    (hc : ∀ s, |a' s - 1 / 2| ≤ |a s - 1 / 2|) : C.Prefers lB lA := by
  classical
  let v' : C.State → W.Being := fun s => if 1 / 2 ≤ a s then v s else j s
  let j' : C.State → W.Being := fun s => if 1 / 2 ≤ a s then j s else v s
  let t : C.State → ℝ := fun s => if 1 / 2 ≤ a s then (a s - a' s) * L s else (a' s - a s) * L s
  have hrng : ∀ s, (1 / 2 ≤ a s → 1 - a s ≤ a' s ∧ a' s ≤ a s) ∧ (a s < 1 / 2 → a s ≤ a' s ∧ a' s ≤ 1 - a s) :=
    fun s => by
      constructor
      · intro h
        have hh := hc s
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ a s - 1 / 2)] at hh
        have := abs_le.1 hh
        constructor <;> linarith [this.1, this.2]
      · intro h
        have hh := hc s
        rw [abs_of_neg (by linarith : a s - 1 / 2 < 0)] at hh
        have := abs_le.1 hh
        constructor <;> linarith [this.1, this.2]
  refine transfer_prefers S v' j' t (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_)
    (fun s => ?_) (fun s b h1 h2 => ?_) (fun s => ?_) (fun s => ?_)
  · by_cases h : 1 / 2 ≤ a s <;> simp only [v', h, ite_true, ite_false] <;> first | exact hv s | exact hj s
  · by_cases h : 1 / 2 ≤ a s <;> simp only [j', h, ite_true, ite_false] <;> first | exact hv s | exact hj s
  · by_cases h : 1 / 2 ≤ a s <;> simp only [v', j', h, ite_true, ite_false]
    · exact hvj s
    · exact (hvj s).symm
  · by_cases h : 1 / 2 ≤ a s <;> simp only [v', j', h, ite_true, ite_false]
    · exact hch s
    · exact (hch s).symm
  · by_cases h : 1 / 2 ≤ a s <;> simp only [v', t, h, ite_true, ite_false]
    · rw [(hB s).1, (hA s).1]; ring
    · rw [(hB s).2.1, (hA s).2.1]; ring
  · by_cases h : 1 / 2 ≤ a s <;> simp only [j', t, h, ite_true, ite_false]
    · rw [(hB s).2.1, (hA s).2.1]; ring
    · rw [(hB s).1, (hA s).1]; ring
  · have hb : b ≠ v s ∧ b ≠ j s := by
      by_cases h : 1 / 2 ≤ a s <;> simp only [v', j', h, ite_true, ite_false] at h1 h2
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
    rw [(hB s).2.2 b hb.1 hb.2, (hA s).2.2 b hb.1 hb.2]
  · by_cases h : 1 / 2 ≤ a s <;> simp only [t, h, ite_true, ite_false]
    · exact mul_nonneg (by linarith [((hrng s).1 h).2]) (hL s)
    · exact mul_nonneg (by linarith [((hrng s).2 (not_le.1 h)).1]) (hL s)
  · by_cases h : 1 / 2 ≤ a s <;> simp only [v', j', t, h, ite_true, ite_false]
    · rw [(hA s).1, (hA s).2.1, hbase s]
      have := ((hrng s).1 h).1
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a s + a' s - 1) (hL s)]
    · rw [(hA s).1, (hA s).2.1, hbase s]
      have := ((hrng s).2 (not_le.1 h)).2
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - a s - a' s) (hL s)]

theorem closer_superior (S : Finset W.Being) {lA lB : C.Law} {w0 : C.State → W.Being → ℝ}
    {v j : C.State → W.Being} {L a a' : C.State → ℝ} (hv : ∀ s, v s ∈ S) (hj : ∀ s, j s ∈ S)
    (hvj : ∀ s, v s ≠ j s) (hch : ∀ s, C.chance (v s) = C.chance (j s)) (hbase : ∀ s, w0 s (v s) = w0 s (j s))
    (hL : ∀ s, 0 ≤ L s) (hA : SplitLaw C lA w0 v j L a) (hB : SplitLaw C lB w0 v j L a')
    (hc : ∀ s, |a' s - 1 / 2| ≤ |a s - 1 / 2|) {s0 : C.State} (hL0 : 0 < L s0)
    (hc0 : |a' s0 - 1 / 2| < |a s0 - 1 / 2|) (hf : lB ∈ C.feasible) : C.Superior lB lA ∧ ¬ C.Justified lA := by
  classical
  let v' : C.State → W.Being := fun s => if 1 / 2 ≤ a s then v s else j s
  let j' : C.State → W.Being := fun s => if 1 / 2 ≤ a s then j s else v s
  let t : C.State → ℝ := fun s => if 1 / 2 ≤ a s then (a s - a' s) * L s else (a' s - a s) * L s
  have hrng : ∀ s, (1 / 2 ≤ a s → 1 - a s ≤ a' s ∧ a' s ≤ a s) ∧ (a s < 1 / 2 → a s ≤ a' s ∧ a' s ≤ 1 - a s) :=
    fun s => by
      constructor
      · intro h
        have hh := hc s
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ a s - 1 / 2)] at hh
        have := abs_le.1 hh
        constructor <;> linarith [this.1, this.2]
      · intro h
        have hh := hc s
        rw [abs_of_neg (by linarith : a s - 1 / 2 < 0)] at hh
        have := abs_le.1 hh
        constructor <;> linarith [this.1, this.2]
  refine transfer_superior S v' j' t (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_)
    (fun s => ?_) (fun s b h1 h2 => ?_) (fun s => ?_) (fun s => ?_) (s0 := s0) ?_ ?_ hf
  · by_cases h : 1 / 2 ≤ a s <;> simp only [v', h, ite_true, ite_false] <;> first | exact hv s | exact hj s
  · by_cases h : 1 / 2 ≤ a s <;> simp only [j', h, ite_true, ite_false] <;> first | exact hv s | exact hj s
  · by_cases h : 1 / 2 ≤ a s <;> simp only [v', j', h, ite_true, ite_false]
    · exact hvj s
    · exact (hvj s).symm
  · by_cases h : 1 / 2 ≤ a s <;> simp only [v', j', h, ite_true, ite_false]
    · exact hch s
    · exact (hch s).symm
  · by_cases h : 1 / 2 ≤ a s <;> simp only [v', t, h, ite_true, ite_false]
    · rw [(hB s).1, (hA s).1]; ring
    · rw [(hB s).2.1, (hA s).2.1]; ring
  · by_cases h : 1 / 2 ≤ a s <;> simp only [j', t, h, ite_true, ite_false]
    · rw [(hB s).2.1, (hA s).2.1]; ring
    · rw [(hB s).1, (hA s).1]; ring
  · have hb : b ≠ v s ∧ b ≠ j s := by
      by_cases h : 1 / 2 ≤ a s <;> simp only [v', j', h, ite_true, ite_false] at h1 h2
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
    rw [(hB s).2.2 b hb.1 hb.2, (hA s).2.2 b hb.1 hb.2]
  · by_cases h : 1 / 2 ≤ a s <;> simp only [t, h, ite_true, ite_false]
    · exact mul_nonneg (by linarith [((hrng s).1 h).2]) (hL s)
    · exact mul_nonneg (by linarith [((hrng s).2 (not_le.1 h)).1]) (hL s)
  · by_cases h : 1 / 2 ≤ a s <;> simp only [v', j', t, h, ite_true, ite_false]
    · rw [(hA s).1, (hA s).2.1, hbase s]
      have := ((hrng s).1 h).1
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a s + a' s - 1) (hL s)]
    · rw [(hA s).1, (hA s).2.1, hbase s]
      have := ((hrng s).2 (not_le.1 h)).2
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - a s - a' s) (hL s)]
  · by_cases h : 1 / 2 ≤ a s0 <;> simp only [t, h, ite_true, ite_false]
    · have hh := hc0
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ a s0 - 1 / 2)] at hh
      have := abs_lt.1 hh
      exact mul_pos (by linarith [this.2]) hL0
    · have hh := hc0
      rw [abs_of_neg (by linarith : a s0 - 1 / 2 < 0)] at hh
      have := abs_lt.1 hh
      exact mul_pos (by linarith [this.1]) hL0
  · by_cases h : 1 / 2 ≤ a s0 <;> simp only [v', j', t, h, ite_true, ite_false]
    · rw [(hA s0).1, (hA s0).2.1, hbase s0]
      have hh := hc0
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ a s0 - 1 / 2)] at hh
      have := abs_lt.1 hh
      nlinarith [mul_pos (by linarith [this.1] : (0 : ℝ) < a s0 + a' s0 - 1) hL0]
    · rw [(hA s0).1, (hA s0).2.1, hbase s0]
      have hh := hc0
      rw [abs_of_neg (by linarith : a s0 - 1 / 2 < 0)] at hh
      have := abs_lt.1 hh
      nlinarith [mul_pos (by linarith [this.2] : (0 : ℝ) < 1 - a s0 - a' s0) hL0]

theorem equal_superior (S : Finset W.Being) {lA lB : C.Law} {w0 : C.State → W.Being → ℝ}
    {v j : C.State → W.Being} {L a : C.State → ℝ} (hv : ∀ s, v s ∈ S) (hj : ∀ s, j s ∈ S)
    (hvj : ∀ s, v s ≠ j s) (hch : ∀ s, C.chance (v s) = C.chance (j s)) (hbase : ∀ s, w0 s (v s) = w0 s (j s))
    (hL : ∀ s, 0 ≤ L s) (hA : SplitLaw C lA w0 v j L a) (hB : SplitLaw C lB w0 v j L fun _ => 1 / 2)
    {s0 : C.State} (hL0 : 0 < L s0) (ha0 : a s0 ≠ 1 / 2) (hf : lB ∈ C.feasible) :
    C.Superior lB lA ∧ ¬ C.Justified lA :=
  closer_superior S hv hj hvj hch hbase hL hA hB (fun s => by simp only [sub_self, abs_zero]; exact abs_nonneg _)
    hL0 (by simp only [sub_self, abs_zero]; exact abs_pos.2 (sub_ne_zero.2 ha0)) hf

theorem split_errorFree_tie {lA lB : C.Law} {w0 : C.State → W.Being → ℝ} {v j : C.State → W.Being}
    {L a a' : C.State → ℝ} (hA : SplitLaw C lA w0 v j L a) (hB : SplitLaw C lB w0 v j L a') (h0 : ∀ s, L s = 0) :
    ¬ C.Superior lA lB ∧ ¬ C.Superior lB lA := by
  classical
  refine BenchmarkGaps.samePath_tie fun s b => ?_
  by_cases h1 : b = v s
  · subst h1; rw [(hA s).1, (hB s).1, h0 s]; ring
  · by_cases h2 : b = j s
    · subst h2; rw [(hA s).2.1, (hB s).2.1, h0 s]; ring
    · rw [(hA s).2.2 b h1 h2, (hB s).2.2 b h1 h2]

def RoleSplit (C : Contract W) (l : C.Law) (m : W.Being → ℝ) (D : C.State → W.Being → ℝ) (a : ℝ) : Prop :=
  ∀ s b, C.welfare l s b = m b + (a - 1 / 2) * D s b

theorem role_meanW (hne : C.states.Nonempty) {l : C.Law} {m : W.Being → ℝ} {D : C.State → W.Being → ℝ} {a : ℝ}
    (hl : RoleSplit C l m D a) (hR : ∀ b, ∑ s ∈ C.states, C.prob s * D s b = 0) (b : W.Being) :
    meanW C l b = m b := by
  have hP : 0 < Contract.mass C := Finset.sum_pos (fun s _ => C.prob_pos s) hne
  unfold meanW
  have e : ∑ t ∈ C.states, C.prob t * C.welfare l t b =
      m b * Contract.mass C + (a - 1 / 2) * ∑ s ∈ C.states, C.prob s * D s b := by
    rw [Contract.mass, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [hl s b]; ring
  rw [e, hR b, mul_zero, add_zero, mul_div_assoc, div_self hP.ne', mul_one]

theorem role_contraction (hne : C.states.Nonempty) {lA lB : C.Law} {m : W.Being → ℝ} {D : C.State → W.Being → ℝ}
    {a θ : ℝ} (hR : ∀ b, ∑ s ∈ C.states, C.prob s * D s b = 0) (hA : RoleSplit C lA m D a)
    (hB : RoleSplit C lB m D (1 / 2 + θ * (a - 1 / 2))) : Contraction C θ lA lB := fun s b => by
  rw [hB s b, hA s b, role_meanW hne hA hR b]; ring

theorem insured_prefers (hne : C.states.Nonempty) {lA lB : C.Law} {m : W.Being → ℝ} {D : C.State → W.Being → ℝ}
    {a θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hR : ∀ b, ∑ s ∈ C.states, C.prob s * D s b = 0)
    (hA : RoleSplit C lA m D a) (hB : RoleSplit C lB m D (1 / 2 + θ * (a - 1 / 2))) : C.Prefers lB lA :=
  contraction_prefers h0 h1 (role_contraction hne hR hA hB)

theorem insured_closer_superior (hne : C.states.Nonempty) {lA lB : C.Law} {m : W.Being → ℝ}
    {D : C.State → W.Being → ℝ} {a θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (hR : ∀ b, ∑ s ∈ C.states, C.prob s * D s b = 0)
    (hA : RoleSplit C lA m D a) (hB : RoleSplit C lB m D (1 / 2 + θ * (a - 1 / 2))) (ha : a ≠ 1 / 2)
    {s0 : C.State} {b0 : W.Being} (hD : D s0 b0 ≠ 0) (hf : lB ∈ C.feasible) :
    C.Superior lB lA ∧ ¬ C.Justified lA := by
  have hneg : ∃ s, (a - 1 / 2) * D s b0 < 0 := by
    by_contra hcon
    push Not at hcon
    have hsum : ∑ s ∈ C.states, C.prob s * ((a - 1 / 2) * D s b0) = 0 := by
      have : ∑ s ∈ C.states, C.prob s * ((a - 1 / 2) * D s b0) =
          (a - 1 / 2) * ∑ s ∈ C.states, C.prob s * D s b0 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [this, hR b0, mul_zero]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (hcon s)).1 hsum s0
      (C.mem_states s0)
    rcases mul_eq_zero.1 hz with h | h
    · exact (C.prob_pos s0).ne' h
    · exact mul_ne_zero (sub_ne_zero.2 ha) hD h
  obtain ⟨s1, hs1⟩ := hneg
  have hc := role_contraction hne hR hA hB
  have hr : C.welfare lA s1 b0 < meanW C lA b0 := by
    rw [role_meanW hne hA hR b0, hA s1 b0]; linarith
  exact ⟨contraction_superior h0 h1 hc hr, contraction_not_justified h0 h1 hc hr hf⟩

theorem role_errorFree_tie {lA lB : C.Law} {m : W.Being → ℝ} {D : C.State → W.Being → ℝ} {a a' : ℝ}
    (hA : RoleSplit C lA m D a) (hB : RoleSplit C lB m D a') (h0 : ∀ s b, D s b = 0) :
    ¬ C.Superior lA lB ∧ ¬ C.Superior lB lA :=
  BenchmarkGaps.samePath_tie fun s b => by rw [hA s b, hB s b, h0 s b]; ring

end Veil

noncomputable def Ex : Bin :=
  { ε₁ := 1 / 2, ε₂ := 1 / 2, p₀₀ := 0, p₁ := 0, p₂ := 1 / 4, p₁₂ := 1, β := 1 / 2, L := 1, k₁ := 1 / 6, k₂ := 1 / 8 }

namespace Ex

theorem efficient : ShipsEfficient Ex.c₁ Ex.c₂ Ex.N₁ Ex.N₂ Ex.F true true := fun y₁ y₂ => by
  cases y₁ <;> cases y₂ <;> simp [social, Bin.c₁, Bin.c₂, Bin.N₁, Bin.N₂, Bin.F, sh, Ex] <;> norm_num

theorem lo_eq : Ex.lo = 2 / 3 := by simp [Bin.lo, Ex]; norm_num

theorem hi_eq : Ex.hi = 3 / 4 := by simp [Bin.hi, Ex]; norm_num

theorem keeps_iff' {α : ℝ} : Ex.Keeps α ↔ 2 / 3 ≤ α ∧ α ≤ 3 / 4 := by
  rw [Bin.keeps_iff_interval _ (by simp [Ex]; norm_num) (by simp [Ex]; norm_num), lo_eq, hi_eq]

theorem keeps_two_thirds : Ex.Keeps (2 / 3) := keeps_iff'.2 ⟨le_rfl, by norm_num⟩

theorem equal_loses : ¬ Ex.Keeps (1 / 2) := fun h => by have := (keeps_iff'.1 h).1; norm_num at this

theorem degree_loses : ¬ Ex.Keeps 0 := fun h => by have := (keeps_iff'.1 h).1; norm_num at this

theorem derived_eq : max Ex.lo (min Ex.hi (1 / 2)) = 2 / 3 := by
  rw [lo_eq, hi_eq]; norm_num

theorem equal_equilibrium :
    Torts.Nash (sc1 Ex.c₁ Ex.N₁ (constSplit (1 / 2) Ex.F)) (sc2 Ex.c₂ Ex.N₂ Ex.F (constSplit (1 / 2) Ex.F))
        false true ∧
      ∀ y₁ y₂, Torts.Nash (sc1 Ex.c₁ Ex.N₁ (constSplit (1 / 2) Ex.F))
        (sc2 Ex.c₂ Ex.N₂ Ex.F (constSplit (1 / 2) Ex.F)) y₁ y₂ → y₁ = false ∧ y₂ = true := by
  refine ⟨⟨fun y => ?_, fun y => ?_⟩, fun y₁ y₂ hN => ?_⟩
  · cases y <;> simp [sc1, constSplit, Bin.c₁, Bin.N₁, Bin.F, sh, Ex] <;> norm_num
  · cases y <;> simp [sc2, constSplit, Bin.c₂, Bin.N₂, Bin.F, sh, Ex] <;> norm_num
  · cases y₁ <;> cases y₂
    · have := hN.2 true
      simp [sc2, constSplit, Bin.c₂, Bin.N₂, Bin.F, sh, Ex] at this; norm_num at this
    · exact ⟨rfl, rfl⟩
    · have := hN.2 true
      simp [sc2, constSplit, Bin.c₂, Bin.N₂, Bin.F, sh, Ex] at this; norm_num at this
    · have := hN.1 false
      simp [sc1, constSplit, Bin.c₁, Bin.N₁, Bin.F, sh, Ex] at this; norm_num at this

theorem costs :
    sc1 Ex.c₁ Ex.N₁ (constSplit (2 / 3) Ex.F) true true = 1 / 3 ∧
      sc2 Ex.c₂ Ex.N₂ Ex.F (constSplit (2 / 3) Ex.F) true true = 13 / 48 ∧
      sc1 Ex.c₁ Ex.N₁ (constSplit (1 / 2) Ex.F) false true = 1 / 4 ∧
      sc2 Ex.c₂ Ex.N₂ Ex.F (constSplit (1 / 2) Ex.F) false true = 3 / 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sc1, sc2, constSplit, Bin.c₁, Bin.c₂, Bin.N₁, Bin.N₂, Bin.F, sh, Ex] <;> norm_num

noncomputable def wX (l : Bool) (s b : Fin 3) : ℝ :=
  if b = s then (if l then -1 / 3 else -1 / 4) else if b = s + 1 then (if l then -13 / 48 else -3 / 8) else 0

theorem wX_nonpos (l : Bool) (s b : Fin 3) : wX l s b ≤ 0 := by
  unfold wX; split_ifs <;> norm_num

theorem wX_sum (l : Bool) (φ : ℝ → ℝ) (s : Fin 3) :
    ∑ b : Fin 3, φ (wX l s b) = φ (if l then -1 / 3 else -1 / 4) + φ (if l then -13 / 48 else -3 / 8) + φ 0 := by
  fin_cases s <;> simp [wX, Fin.sum_univ_three] <;> (try ring)

open Worlds Tab3 in
theorem derived_superior : (mk3 Bool wX wX_nonpos).Superior true false ∧
    ¬ (mk3 Bool wX wX_nonpos).Justified false := by
  have hle : ∀ φ, Chooser φ → φ (-1 / 4) + φ (-3 / 8) ≤ φ (-1 / 3) + φ (-13 / 48) := fun φ hφ => by
    have := two_point_le hφ (a₁ := -1 / 3) (a₂ := -13 / 48) (b₁ := -3 / 8) (b₂ := -1 / 4) (by norm_num) (by norm_num)
      (by norm_num)
    linarith
  have hsup : (mk3 Bool wX wX_nonpos).Superior true false := by
    refine ⟨Contract.Prefers.of_forall fun T φ hφ => ?_, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
    · rw [value_mk3, value_mk3]
      simp only [wX_sum, Bool.false_eq_true, ite_false, ite_true]
      have := hle φ hφ
      simp only [Fin.sum_univ_three]
      linarith
    · rw [value_mk3, value_mk3]
      simp only [Fin.sum_univ_three, id]
      simp [wX]
      norm_num
  exact ⟨hsup, Contract.not_justified_of_superior (Set.mem_univ _) hsup⟩

end Ex

namespace Models

open Worlds Tab3

noncomputable def wN (l : Bool) (s b : Fin 3) : ℝ :=
  if b = s then (if l then -9 / 5 else -1) else if b = s + 1 then (if l then -1 / 5 else -1) else 0

theorem wN_nonpos (l : Bool) (s b : Fin 3) : wN l s b ≤ 0 := by
  unfold wN; split_ifs <;> norm_num

theorem wN_sum (l : Bool) (φ : ℝ → ℝ) (s : Fin 3) :
    ∑ b : Fin 3, φ (wN l s b) = φ (if l then -9 / 5 else -1) + φ (if l then -1 / 5 else -1) + φ 0 := by
  fin_cases s <;> simp [wN, Fin.sum_univ_three] <;> (try ring)

theorem equal_beats_ninety : (mk3 Bool wN wN_nonpos).Superior false true ∧
    ¬ (mk3 Bool wN wN_nonpos).Justified true ∧ BadMinority (mk3 Bool wN wN_nonpos) := by
  have hle : ∀ φ, Chooser φ → φ (-9 / 5) + φ (-1 / 5) ≤ φ (-1) + φ (-1) := fun φ hφ =>
    two_point_le hφ (a₁ := -1) (a₂ := -1) (b₁ := -9 / 5) (b₂ := -1 / 5) le_rfl (by norm_num) (by norm_num)
  have hsup : (mk3 Bool wN wN_nonpos).Superior false true := by
    refine ⟨Contract.Prefers.of_forall fun T φ hφ => ?_, fun x => min x (-1), chooser_min (-1),
      Filter.Eventually.of_forall fun T => ?_⟩
    · rw [value_mk3, value_mk3]
      simp only [wN_sum, Bool.false_eq_true, ite_false, ite_true]
      have := hle φ hφ
      simp only [Fin.sum_univ_three]
      linarith
    · rw [value_mk3, value_mk3]
      simp only [Fin.sum_univ_three]
      simp [wN]
      norm_num
  exact ⟨hsup, Contract.not_justified_of_superior (Set.mem_univ _) hsup, badMinority_mk3⟩

end Models

end Lex.CareErrorsShips
