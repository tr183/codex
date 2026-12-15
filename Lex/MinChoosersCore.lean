import Lex.MinChoosers
import Lex.Axioms

open Finset

namespace Lex.MinChoosers

theorem chooser_mix {κ : Type*} (S : Finset κ) (w : κ → ℝ) (φ : κ → ℝ → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hφ : ∀ i ∈ S, Chooser (φ i)) : Chooser fun x => ∑ i ∈ S, w i * φ i x := by
  refine ⟨fun x y h => sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ((hφ i hi).1 h) (hw i hi),
    convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have h := (hφ i hi).2.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h
  have := mul_le_mul_of_nonneg_left h (hw i hi)
  linarith

namespace Core

variable {W : World} (C : Contract W)

theorem value_mix {κ : Type*} (T : ℕ) (S : Finset κ) (w : κ → ℝ) (φ : κ → ℝ → ℝ) (l : C.Law) :
    C.value T (fun x => ∑ i ∈ S, w i * φ i x) l = ∑ i ∈ S, w i * C.value T (φ i) l := by
  simp only [Contract.value, mul_sum]
  symm
  rw [Finset.sum_comm (s := S) (t := C.states)]
  refine sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm (s := S) (t := W.upto T)]
  refine sum_congr rfl fun b _ => ?_
  refine sum_congr rfl fun i _ => ?_
  ring

theorem prefersAt_iff_mix (T : ℕ) (l l' : C.Law) :
    (∀ φ, Chooser φ → C.value T φ l' ≤ C.value T φ l) ↔
    ∀ (S : Finset (ℝ → ℝ)) (w : (ℝ → ℝ) → ℝ), (∀ φ ∈ S, Chooser φ) → (∀ φ ∈ S, 0 ≤ w φ) →
      ∑ φ ∈ S, w φ * C.value T φ l' ≤ ∑ φ ∈ S, w φ * C.value T φ l := by
  constructor
  · intro h S w hS hw
    have hc := chooser_mix S w (fun φ => φ) hw hS
    have := h _ hc
    rwa [value_mix, value_mix] at this
  · intro h φ hφ
    have := h {φ} (fun _ => 1) (by simpa using hφ) (by simp)
    simpa using this

theorem prefers_iff_mix (l l' : C.Law) :
    C.Prefers l l' ↔ ∀ᶠ T in Filter.atTop,
      ∀ (S : Finset (ℝ → ℝ)) (w : (ℝ → ℝ) → ℝ), (∀ φ ∈ S, Chooser φ) → (∀ φ ∈ S, 0 ≤ w φ) →
        ∑ φ ∈ S, w φ * C.value T φ l' ≤ ∑ φ ∈ S, w φ * C.value T φ l := by
  unfold Contract.Prefers
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun T => prefersAt_iff_mix C T l l')

theorem superior_iff_mix (l l' : C.Law) :
    C.Superior l l' ↔ C.Prefers l l' ∧ ∃ φ₀, Chooser φ₀ ∧
      ∀ (S : Finset (ℝ → ℝ)) (w : (ℝ → ℝ) → ℝ), φ₀ ∈ S → (∀ φ ∈ S, Chooser φ ∧ 0 < w φ) →
        ∀ᶠ T in Filter.atTop, ∑ φ ∈ S, w φ * C.value T φ l' < ∑ φ ∈ S, w φ * C.value T φ l := by
  constructor
  · rintro ⟨hp, φ₀, hφ₀, hs⟩
    refine ⟨hp, φ₀, hφ₀, fun S w h₀ hS => ?_⟩
    filter_upwards [hp, hs] with T hT hsT
    exact sum_lt_sum (fun φ hφ => mul_le_mul_of_nonneg_left (hT φ (hS φ hφ).1) (hS φ hφ).2.le)
      ⟨φ₀, h₀, mul_lt_mul_of_pos_left hsT (hS φ₀ h₀).2⟩
  · rintro ⟨hp, φ₀, hφ₀, h⟩
    refine ⟨hp, φ₀, hφ₀, ?_⟩
    have := h {φ₀} (fun _ => 1) (mem_singleton_self _) (by simpa using hφ₀)
    simpa using this

end Core

end Lex.MinChoosers
