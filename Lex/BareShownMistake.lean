import Lex.BareDoubtRange
import Lex.BareDoubtBans

namespace Lex.BareShownMistake

open Finset BareDoubt BareDoubtRange

theorem kind_not_decided {j m : ℕ} {α there : ℝ} (h1 : α ≤ 1) (h0 : 0 ≤ there) (h2 : there ≤ 1) :
    let likely : ℝ × ℝ → ℝ := fun a => record j m a.1
    ∀ here, α * likely (there, here) ≤ likely (there, 0) := by
  intro likely here
  have : 0 ≤ record j m there := mul_nonneg (pow_nonneg h0 j) (pow_nonneg (by linarith) m)
  show α * record j m there ≤ record j m there
  nlinarith

theorem error_keeps_never {m : ℕ} {e α u : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hα : α ≤ m * (e * (1 - e) ^ m)) (hu : 0 ≤ u)
    (hu1 : u ≤ 1) : α * (u * (1 - u) ^ m) ≤ e * (1 - e) ^ m := by
  have h1 : 0 ≤ u * (1 - u) ^ m := mul_nonneg hu (pow_nonneg (by linarith) m)
  have h2 : (m : ℝ) * u ≤ (1 + u) ^ m := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ u by linarith) m
    linarith
  have h3 : (m : ℝ) * (u * (1 - u) ^ m) ≤ 1 := by
    calc (m : ℝ) * (u * (1 - u) ^ m) = (m * u) * (1 - u) ^ m := by ring
      _ ≤ (1 + u) ^ m * (1 - u) ^ m := mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith) m)
      _ = (1 - u ^ 2) ^ m := by rw [← mul_pow]; congr 1; ring
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  have h4 : 0 ≤ e * (1 - e) ^ m := mul_nonneg he (pow_nonneg (by linarith) m)
  calc α * (u * (1 - u) ^ m) ≤ m * (e * (1 - e) ^ m) * (u * (1 - u) ^ m) := mul_le_mul_of_nonneg_right hα h1
    _ = e * (1 - e) ^ m * (m * (u * (1 - u) ^ m)) := by ring
    _ ≤ e * (1 - e) ^ m * 1 := mul_le_mul_of_nonneg_left h3 h4
    _ = _ := mul_one _

theorem error_numbers {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    1 / 32 * (u * (1 - u) ^ 9) ≤ 1 / 100 * (1 - 1 / 100) ^ 9 :=
  error_keeps_never (by norm_num) (by norm_num) (by norm_num) hu hu1

theorem threshold_others_iff {ι : Type*} {P : Finset ι} {v c b : ι → ℝ} {w a H q r : ℝ} (hv : ∀ i ∈ P, 0 ≤ v i)
    (hc : ∀ i ∈ P, 0 ≤ c i) (hH : 0 < H) (hstart : ∀ i ∈ P, a ≤ b i) (hend : ∀ i ∈ P, a - H ≤ b i - c i) :
    (∀ t, ∑ i ∈ P, v i * (min (b i) t - min (b i - c i) t) ≤ w * (q * r) * (min a t - min (a - H) t)) ↔
      ∑ i ∈ P, v i * c i ≤ w * (q * r) * H := by
  refine ⟨fun h => ?_, fun h t => start_high_enough hv hc hH hstart hend h t⟩
  have h1 := h (max a (∑ i ∈ P, |b i|))
  have h2 : ∀ i ∈ P, b i ≤ max a (∑ i ∈ P, |b i|) := fun i hi =>
    (le_abs_self _).trans ((single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _) hi).trans (le_max_right _ _))
  rw [min_eq_left (le_max_left a _), min_eq_left (show a - H ≤ max a _ by linarith [le_max_left a (∑ i ∈ P, |b i|)])] at h1
  refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) (h1.trans (le_of_eq (by ring)))
  rw [min_eq_left (h2 i hi), min_eq_left (show b i - c i ≤ _ by linarith [h2 i hi, hc i hi])]
  ring

theorem threshold_averaged {b c a H q : ℝ} (hc : 0 ≤ c) (hH : 0 < H) (hq : 0 < q) (hab : a ≤ b) (h : c ≤ q * H) (t : ℝ) :
    min b t - min (b - c) t ≤ min a t - min (a - q * H) t := by
  have hm : 0 < q * H := mul_pos hq hH
  refine (loss_share hc hm hab (by linarith) t).trans ?_
  have h0 : 0 ≤ min a t - min (a - q * H) t := sub_nonneg.2 (min_le_min_right t (by linarith))
  calc c / (q * H) * (min a t - min (a - q * H) t) ≤ 1 * (min a t - min (a - q * H) t) :=
        mul_le_mul_of_nonneg_right ((div_le_one hm).2 h) h0
    _ = _ := one_mul _

theorem half_too_strict_others {v w b c a H : ℝ} (hv : 0 < v) (hw : 0 < w) (hc : 0 < c) (hH : 0 < H) (hend : a - H ≤ b - c)
    (h : 2 * (v * c) < w * min H (b - (a - H))) :
    ∃ q, 0 < q ∧ q < 1 / 2 ∧ ∀ t, v * (min b t - min (b - c) t) ≤ w * q * (min a t - min (a - H) t) := by
  have hM : 0 < w * min H (b - (a - H)) := by nlinarith [mul_pos hv hc]
  refine ⟨v * c / (w * min H (b - (a - H))), div_pos (mul_pos hv hc) hM, ?_, ?_⟩
  · rw [div_lt_iff₀ hM]; linarith
  · set q := v * c / (w * min H (b - (a - H))) with hq
    have hq0 : 0 < q := div_pos (mul_pos hv hc) hM
    refine (two_losers_iff hv (mul_pos hw hq0) hc hH).2 ⟨hend, le_of_eq ?_⟩
    have : q * (w * min H (b - (a - H))) = v * c := div_mul_cancel₀ _ hM.ne'
    linarith

end Lex.BareShownMistake
