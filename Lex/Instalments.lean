import Lex.LossForLoss

namespace Lex.Instalments

open Finset Contract FiniteLots

variable {D k a b y e x X G π u q s v : ℝ}

theorem deters_alike : 0 < G - π * D ↔ 0 < G - π * (k * D + (1 - k) * D) := by
  rw [show k * D + (1 - k) * D = D by ring]

theorem instalments_iff_free (hq : 0 < q) (hk : 0 < k) :
    (∀ φ, Chooser φ → s * φ (a - D) + q * φ b ≤
        s * (k * φ (a - D) + (1 - k) * φ (a - D)) + q * (k * φ (b + D) + (1 - k) * φ b)) ↔ 0 ≤ D := by
  have hqk := mul_pos hq hk
  constructor
  · intro H
    have := H id chooser_id
    simp only [id] at this
    have h : 0 ≤ q * k * D := by linarith
    exact nonneg_of_mul_nonneg_right h hqk
  · intro H φ hφ
    linarith [mul_nonneg hqk.le (sub_nonneg.2 (hφ.1 (by linarith : b ≤ b + D)))]

theorem instalments_iff (hu : 0 < u) (hq : 0 ≤ q) (hk : 0 ≤ k) (he : 0 < e) (hD : 0 ≤ D) :
    (∀ φ, Chooser φ → s * φ (a - D) + q * φ b + u * φ y ≤
        s * (k * φ (a - D) + (1 - k) * φ (a - D)) + q * (k * φ (b + D) + (1 - k) * φ b) + u * φ (y - e)) ↔
      b ≤ y - e ∧ u * e ≤ q * k * D ∧ u * e ≤ q * k * (y - b) := by
  have key := LossForLoss.loss_iff (p := u) (q := q * k) (a := y) (b := b + D) (c := e) (h := D) hu (mul_nonneg hq hk) he hD
  rw [add_sub_cancel_right] at key
  rw [← key]
  exact forall₂_congr fun φ _ => by constructor <;> intro h <;> linarith

theorem more_paid {x' : ℝ} (hq : 0 ≤ q) (hk : 0 ≤ k) (more : x ≤ x') :
    ∀ φ, Chooser φ → s * φ (a - (x + (D - x))) + q * (k * φ (b + x) + (1 - k) * φ b) ≤
      s * φ (a - (x' + (D - x'))) + q * (k * φ (b + x') + (1 - k) * φ b) := fun φ hφ => by
  rw [show x + (D - x) = D by ring, show x' + (D - x') = D by ring]
  linarith [mul_nonneg (mul_nonneg hq hk) (sub_nonneg.2 (hφ.1 (by linarith : b + x ≤ b + x')))]

theorem harder_default_iff (hs : 0 < s) (hk1 : k < 1) (hq : 0 ≤ q) (hk : 0 ≤ k) (hx : 0 < x) (hD : 0 ≤ D) :
    (∀ φ, Chooser φ → s * φ (a - D) + q * φ b ≤
        s * (k * φ (a - D) + (1 - k) * φ (a - D - x)) + q * (k * φ (b + D) + (1 - k) * φ b)) ↔
      b ≤ a - D - x ∧ s * (1 - k) * x ≤ q * k * D ∧ s * (1 - k) * x ≤ q * k * (a - D - b) := by
  have key := LossForLoss.loss_iff (p := s * (1 - k)) (q := q * k) (a := a - D) (b := b + D) (c := x) (h := D)
    (mul_pos hs (by linarith)) (mul_nonneg hq hk) hx hD
  rw [add_sub_cancel_right] at key
  rw [← key]
  exact forall₂_congr fun φ _ => by constructor <;> intro h <;> linarith

theorem no_default_sanction_iff (hk : 0 < k) (hk1 : k < 1) (hX : 0 < X) :
    (∀ φ, Chooser φ → φ (a - k * X) + φ b ≤ k * φ (a - X) + (1 - k) * φ a + (k * φ (b + X) + (1 - k) * φ b)) ↔
      b ≤ a - X := by
  have hkX : 0 < k * X := mul_pos hk hX
  have hlt : k * X < X := by nlinarith
  constructor
  · intro H
    by_contra hlt'
    rw [not_le] at hlt'
    have hm : a - X < min b (a - k * X) := lt_min hlt' (by linarith)
    have h := H _ (chooser_min (min b (a - k * X)))
    rw [min_eq_right (min_le_right _ _), min_eq_right (min_le_left _ _), min_eq_left hm.le,
      min_eq_right ((min_le_right _ _).trans (by linarith : a - k * X ≤ a)),
      min_eq_right ((min_le_left _ _).trans (by linarith : b ≤ b + X))] at h
    nlinarith [mul_pos hk (sub_pos.2 hm)]
  · intro H φ hφ
    have h1 := Chooser.secant_le' hφ (x₁ := b) (y₁ := b + X) (x₂ := a - X) (y₂ := a) (by linarith) (by linarith) H
      (by linarith)
    have h2 : φ a - φ (a - X) ≤ φ (b + X) - φ b := by
      rw [show b + X - b = X by ring, show a - (a - X) = X by ring] at h1
      exact le_of_mul_le_mul_right h1 hX
    have h3 := hφ.1 (by linarith : a - k * X ≤ a)
    nlinarith [mul_le_mul_of_nonneg_left h2 hk.le]

theorem averaged (hk : 0 ≤ k) (hX : 0 ≤ X) (hq : 0 ≤ q) :
    ∀ φ, Chooser φ → s * φ (a - k * X) + q * φ b ≤ s * φ (a - (k * X + (1 - k) * 0)) + q * φ (b + k * X) := fun φ hφ => by
  rw [mul_zero, add_zero]
  linarith [mul_nonneg hq (sub_nonneg.2 (hφ.1 (by linarith [mul_nonneg hk hX] : b ≤ b + k * X)))]

theorem instalments_superior {W : World} {C : Contract W} {inst prison : C.Law} {off vic : W.Being} {paid : C.State → Prop}
    {s₀ : C.State} (hD : 0 < D)
    (offender : ∀ s, C.welfare inst s off = C.welfare prison s off)
    (victim : ∀ s, paid s → C.welfare inst s vic = C.welfare prison s vic + D)
    (unpaid : ∀ s, ¬ paid s → C.welfare inst s vic = C.welfare prison s vic)
    (others : ∀ s x, x ≠ off → x ≠ vic → C.welfare prison s x ≤ C.welfare inst s x) (some_paid : paid s₀) :
    C.Superior inst prison ∧ (inst ∈ C.feasible → ¬ C.Justified prison) := by
  have h : C.Superior inst prison := by
    refine Contract.superior_of_paretoBetter ⟨fun s x => ?_, s₀, vic, by rw [victim s₀ some_paid]; linarith⟩
    by_cases h1 : x = off
    · rw [h1, offender]
    by_cases h2 : x = vic
    · rw [h2]
      by_cases h3 : paid s
      · rw [victim s h3]; linarith
      · rw [unpaid s h3]
    · exact others s x h1 h2
  exact ⟨h, fun hf hJ => hJ.2 inst hf h⟩

example : (∀ φ, Chooser φ → 1 * φ (8 - 6) + 1 * φ 3 ≤
      1 * (1 / 3 * φ (8 - 6) + (1 - 1 / 3) * φ (8 - 6)) + 1 * (1 / 3 * φ (3 + 6) + (1 - 1 / 3) * φ 3)) ∧
    ∀ φ, Chooser φ → 1 * φ (8 - (2 + (6 - 2))) + 1 * (1 / 3 * φ (3 + 2) + (1 - 1 / 3) * φ 3) ≤
      1 * φ (8 - (5 + (6 - 5))) + 1 * (1 / 3 * φ (3 + 5) + (1 - 1 / 3) * φ 3) :=
  ⟨(instalments_iff_free (by norm_num) (by norm_num)).2 (by norm_num), more_paid (by norm_num) (by norm_num) (by norm_num)⟩

example : ∀ φ, Chooser φ → 1 * φ (8 - 6) + 1 * φ 3 + 1 * φ 9 ≤
    1 * (1 / 3 * φ (8 - 6) + (1 - 1 / 3) * φ (8 - 6)) + 1 * (1 / 3 * φ (3 + 6) + (1 - 1 / 3) * φ 3) + 1 * φ (9 - 1) :=
  (instalments_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example : (∀ φ, Chooser φ → 1 * φ (8 - 6) + 1 * φ 0 ≤
      1 * (1 / 2 * φ (8 - 6) + (1 - 1 / 2) * φ (8 - 6 - 1)) + 1 * (1 / 2 * φ (0 + 6) + (1 - 1 / 2) * φ 0)) ∧
    ¬ ∀ φ, Chooser φ → 1 * φ (8 - 6) + 1 * φ 3 ≤
      1 * (1 / 2 * φ (8 - 6) + (1 - 1 / 2) * φ (8 - 6 - 1)) + 1 * (1 / 2 * φ (3 + 6) + (1 - 1 / 2) * φ 3) :=
  ⟨(harder_default_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    fun h => by
      have := ((harder_default_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).1 h).1
      norm_num at this⟩

example : (∀ φ, Chooser φ → φ (14 - 1 / 2 * 12) + φ 1 ≤
      1 / 2 * φ (14 - 12) + (1 - 1 / 2) * φ 14 + (1 / 2 * φ (1 + 12) + (1 - 1 / 2) * φ 1)) ∧
    ∀ φ, Chooser φ → 1 * φ (8 - 1 / 2 * 12) + 1 * φ 3 ≤ 1 * φ (8 - (1 / 2 * 12 + (1 - 1 / 2) * 0)) + 1 * φ (3 + 1 / 2 * 12) :=
  ⟨(no_default_sanction_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    averaged (by norm_num) (by norm_num) (by norm_num)⟩

def exInst (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then 2 else if b = 1 then (if l ∧ s = 0 then 9 else 3) else 7

example : (SmallTable.mk exInst).Superior true false ∧ ¬ (SmallTable.mk exInst).Justified false := by
  have h := instalments_superior (C := SmallTable.mk exInst) (inst := true) (prison := false) (off := (0 : Fin 5))
    (vic := (1 : Fin 5)) (paid := fun s : Fin 3 => s = 0) (s₀ := (0 : Fin 3)) (D := 6) (by norm_num) (fun s => rfl)
    (fun s hs => by
      show exInst true s 1 = exInst false s 1 + 6
      have : s = (0 : Fin 3) := hs
      rw [this]; norm_num [exInst])
    (fun s hs => by
      show exInst true s 1 = exInst false s 1
      have : ¬ s = (0 : Fin 3) := hs
      simp [exInst, this])
    (fun s x h0 h1 => by
      show exInst false s x ≤ exInst true s x
      have h0' : ¬ x = (0 : Fin 5) := h0
      have h1' : ¬ x = (1 : Fin 5) := h1
      simp [exInst, h0', h1']) rfl
  exact ⟨h.1, h.2 (Set.mem_univ _)⟩

end Lex.Instalments
