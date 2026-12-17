import Mathlib

namespace Lex.CommitmentFamily

def f (x : ℤ) : ℤ := -(x + 1) ^ 2

theorem welfare_rise (n j : ℤ) :
    (4 + 2 * n * (j + 1) - (j + 1) ^ 2) - (4 + 2 * n * j - j ^ 2) = 2 * n - 2 * j - 1 := by ring

theorem welfare_concave (k j : ℤ) (hj : j ≤ 2 * k + 1) :
    0 < 2 * (2 * k + 2) - 2 * j - 1 ∧
      2 * (2 * k + 2) - 2 * (j + 1) - 1 < 2 * (2 * k + 2) - 2 * j - 1 := by
  constructor <;> omega

theorem margin_eq (m q : ℤ) :
    ((2 * m + 4) * m + (f m - 2)) - ((2 * m + 4) * q + f q) = (q - m) ^ 2 - 2 * (q - m) - 2 := by
  unfold f; ring

theorem margin_pos (d : ℤ) (h : d ≤ -1 ∨ 3 ≤ d) : 0 < d ^ 2 - 2 * d - 2 := by
  rcases h with h | h <;> nlinarith

theorem margin_D (i r : ℤ) : 0 < (4 * r - (4 * i - 3)) ^ 2 - 2 * (4 * r - (4 * i - 3)) - 2 :=
  margin_pos _ (by omega)

theorem margin_X (i j : ℤ) (hij : j ≠ i) :
    0 < ((4 * j - 2) - (4 * i - 3)) ^ 2 - 2 * ((4 * j - 2) - (4 * i - 3)) - 2 :=
  margin_pos _ (by omega)

theorem margin_U (i j : ℤ) (hij : j ≠ i) :
    0 < ((2 * (4 * i - 3) + 4) * (4 * i - 3) + (f (4 * i - 3) - 2)) -
      ((2 * (4 * i - 3) + 4) * (4 * j - 3) + (f (4 * j - 3) - 2)) := by
  have h := margin_eq (4 * i - 3) (4 * j - 3)
  have hp : 0 < ((4 * j - 3) - (4 * i - 3)) ^ 2 - 2 * ((4 * j - 3) - (4 * i - 3)) := by
    have : (4 * j - 3) - (4 * i - 3) ≤ -4 ∨ 4 ≤ (4 * j - 3) - (4 * i - 3) := by omega
    rcases this with h | h <;> nlinarith
  linarith

theorem not_D_dom_U (i r : ℤ) (hi : 1 ≤ i) (hr : 0 ≤ r) :
    ¬ (4 * i - 3 ≤ 4 * r ∧ f (4 * i - 3) - 2 ≤ f (4 * r)) := by
  unfold f; rintro ⟨h1, h2⟩
  have : i ≤ r := by omega
  nlinarith

theorem not_R_dom_U (i j : ℤ) (hi : 1 ≤ i) :
    ¬ (4 * i - 3 ≤ 4 * j - 2 ∧ f (4 * i - 3) - 2 ≤ f (4 * j - 2) + 1) := by
  unfold f; rintro ⟨h1, h2⟩
  have : i ≤ j := by omega
  nlinarith

theorem G_below (k x : ℤ) (hx0 : 0 ≤ x) (hx : x ≤ 4 * k) :
    -1 ≤ x ∧ f (4 * k + 1) < f x - 2 := by
  unfold f; constructor
  · omega
  · nlinarith

theorem mid_DX (m : ℤ) : f (m - 1) + f (m + 1) = 2 * (f m - 1) ∧ f m - 2 < f m - 1 := by
  unfold f; constructor
  · ring
  · omega

theorem f_concave_step (x : ℤ) : f (x - 2) + f (x + 2) < 2 * f x := by
  unfold f; nlinarith

theorem R_dom_X (m : ℤ) : f (m + 1) < f (m + 1) + 1 := by omega

end Lex.CommitmentFamily
