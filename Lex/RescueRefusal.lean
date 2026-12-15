import Lex.Basic

namespace Lex
namespace RescueRefusal

def net (t g ℓ b ℓp δ a : ℝ) : ℝ := t * g - (1 - t) * ℓ - b * ℓp - δ * (1 + b) - a

theorem survives_iff (t g ℓ b ℓp δ a : ℝ) :
    0 < net t g ℓ b ℓp δ a ↔ (1 - t) * ℓ + b * ℓp + δ * (1 + b) + a < t * g := by
  unfold net; constructor <;> intro h <;> linarith

theorem bare_case (g ℓ ℓp : ℝ) : net 1 g ℓ 0 ℓp 0 0 = g := by unfold net; ring

theorem bare_iff (ρ D Δ r ℓ ℓp : ℝ) : 0 < net 1 (ρ * (D - Δ) - r) ℓ 0 ℓp 0 0 ↔ ρ * Δ + r < ρ * D := by
  rw [bare_case]; constructor <;> intro h <;> nlinarith

theorem binds_of_error {t g ℓ b ℓp δ a : ℝ} (h : t * g ≤ (1 - t) * ℓ) (hb : 0 ≤ b) (hp : 0 ≤ ℓp) (hδ : 0 ≤ δ)
    (ha : 0 ≤ a) : net t g ℓ b ℓp δ a ≤ 0 := by
  unfold net
  have : 0 ≤ b * ℓp := mul_nonneg hb hp
  have : 0 ≤ δ * (1 + b) := mul_nonneg hδ (by linarith)
  linarith

theorem binds_of_dread {t g ℓ b ℓp δ a : ℝ} (h : t * g ≤ δ * (1 + b)) (ht : t ≤ 1) (hℓ : 0 ≤ ℓ) (hb : 0 ≤ b)
    (hp : 0 ≤ ℓp) (ha : 0 ≤ a) : net t g ℓ b ℓp δ a ≤ 0 := by
  unfold net
  have : 0 ≤ (1 - t) * ℓ := mul_nonneg (by linarith) hℓ
  have : 0 ≤ b * ℓp := mul_nonneg hb hp
  linarith

def UG (t π : ℝ) : Prop := t = π

theorem binds_of_uninformative {t π g ℓ b ℓp δ a : ℝ} (hUG : UG t π) (h : π * g ≤ (1 - π) * ℓ) (hb : 0 ≤ b)
    (hp : 0 ≤ ℓp) (hδ : 0 ≤ δ) (ha : 0 ≤ a) : net t g ℓ b ℓp δ a ≤ 0 := by
  unfold UG at hUG; subst hUG; exact binds_of_error h hb hp hδ ha

theorem t_threshold {t g ℓ b ℓp δ a : ℝ} (hgl : 0 < g + ℓ) :
    0 < net t g ℓ b ℓp δ a ↔ (ℓ + b * ℓp + δ * (1 + b) + a) / (g + ℓ) < t := by
  rw [div_lt_iff₀ hgl]; unfold net; constructor <;> intro h <;> nlinarith

theorem mono_b {t g ℓ b b' ℓp δ a : ℝ} (hbb : b ≤ b') (hp : 0 ≤ ℓp) (hδ : 0 ≤ δ) :
    net t g ℓ b' ℓp δ a ≤ net t g ℓ b ℓp δ a := by
  unfold net; nlinarith

theorem mono_δ {t g ℓ b ℓp δ δ' a : ℝ} (hδδ : δ ≤ δ') (hb : 0 ≤ b) :
    net t g ℓ b ℓp δ' a ≤ net t g ℓ b ℓp δ a := by
  unfold net; nlinarith

theorem mono_a {t g ℓ b ℓp δ a a' : ℝ} (haa : a ≤ a') : net t g ℓ b ℓp δ a' ≤ net t g ℓ b ℓp δ a := by
  unfold net; linarith

theorem mono_t {t t' g ℓ b ℓp δ a : ℝ} (htt : t ≤ t') (hgl : 0 ≤ g + ℓ) :
    net t g ℓ b ℓp δ a ≤ net t' g ℓ b ℓp δ a := by
  unfold net; nlinarith

def keepOr {α : Type*} (S : Set α) (P : α → Prop) : Set α := {l | l ∈ S ∧ (P l ∨ ∀ l' ∈ S, ¬ P l')}

def step2Test (n : ℝ) : Bool → Prop
  | true => 0 < n
  | false => n < 0

theorem step2_pair (n : ℝ) :
    keepOr (Set.univ : Set Bool) (step2Test n) =
      if 0 < n then {true} else if n < 0 then {false} else Set.univ := by
  ext x
  simp only [keepOr, Set.mem_univ, true_and, forall_const]
  split_ifs with h1 h2
  · cases x <;> simp [step2Test, h1, not_lt.2 h1.le]
  · cases x <;> simp [step2Test, h1, h2]
  · have h3 : n = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    cases x <;> simp [step2Test, h3]

end RescueRefusal
end Lex
