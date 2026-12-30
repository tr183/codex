import Lex.BareExposure
import Lex.BareAtLeast
import Lex.BareShapes

namespace Lex.BareTwoBounds

open Finset Contract Filter Classical BareExposure BareAtLeast

variable {W : World} {C : Contract W} {l l' : C.Law} {X X' : C.State → W.Being → Prop} {g w g' w' : ℝ}

theorem safer_enough (hl : ∀ s b, (if X s b then w else g) ≤ C.welfare l s b) (hl' : ∀ s b, C.welfare l' s b ≤ if X' s b then w' else g')
    (hS : Nonempty C.State) (hg : w' ≤ g ∧ g ≤ g') (hw : w' ≤ w ∧ w ≤ g')
    (h : ∀ᶠ T in atTop, (g' - g) + mean C X T * (g - w) < mean C X' T * (g' - w')) :
    C.Superior l l' ∧ (l ∈ C.feasible → ¬ C.Justified l') := by
  have hs : C.Superior l l' := superiorP_mono (pair_superior.1 (safer_superior
    (C := pair C l l' (fun s b => if X s b then w else g) fun s b => if X' s b then w' else g') (l := (true : Bool)) (l' := (false : Bool))
    (X := X) (X' := X') (fun _ _ => rfl) (fun _ _ => rfl) hS hg hw h)) hl hl'
  exact ⟨hs, fun hf => not_justified_of_superior hf hs⟩

theorem split_enough {G D Ds κ : ℝ} (hC : ∀ s b, C.welfare l' s b ≤ if X s b then G - D else G)
    (hP : ∀ s b, (if X s b then G - κ - Ds else G - κ) ≤ C.welfare l s b) (hS : Nonempty C.State) (hf : l ∈ C.feasible) (hDs : 0 ≤ Ds)
    (hκ0 : 0 ≤ κ) (hκD : κ + Ds ≤ D) (h : ∀ᶠ T in atTop, κ < mean C X T * (D - Ds)) : ¬ C.Justified l' :=
  (safer_enough hP hC hS ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (h.mono fun T hT => by nlinarith)).2 hf

theorem fewer_enough (hl : ∀ s b, (if X s b then w else g) ≤ C.welfare l s b) (hl' : ∀ s b, C.welfare l' s b ≤ if X' s b then w' else g')
    (hS : Nonempty C.State) (hwg : w ≤ g) (hg : g' ≤ g) (hw : w' ≤ w) (hp : ∀ᶠ T in atTop, mean C X T ≤ mean C X' T)
    (h : ∀ᶠ T in atTop, g' - mean C X' T * (g' - w') < g - mean C X T * (g - w)) : C.Superior l l' :=
  superiorP_mono (pair_superior.1 (superior_of_fewer
    (C := pair C l l' (fun s b => if X s b then w else g) fun s b => if X' s b then w' else g') (l := (true : Bool)) (l' := (false : Bool))
    (X := X) (X' := X') (fun _ _ => rfl) (fun _ _ => rfl) hS hwg hg hw hp h)) hl hl'

theorem fewer_errors_enough (hl : ∀ s b, (if X s b then w else g) ≤ C.welfare l s b) (hl' : ∀ s b, C.welfare l' s b ≤ if X' s b then w else g)
    (hS : Nonempty C.State) (hwg : w < g) (hp : ∀ᶠ T in atTop, mean C X T < mean C X' T) : C.Superior l l' :=
  superiorP_mono (pair_superior.1 (superior_of_fewer_errors
    (C := pair C l l' (fun s b => if X s b then w else g) fun s b => if X' s b then w else g) (l := (true : Bool)) (l' := (false : Bool))
    (X := X) (X' := X') (fun _ _ => rfl) (fun _ _ => rfl) hS hwg hp)) hl hl'

theorem lower_cap_enough {gx hx gy hy : ℝ} (hx' : ∀ s b, C.welfare l' s b ≤ if X s b then gx - hx else gx)
    (hy' : ∀ s b, (if X s b then gy - hy else gy) ≤ C.welfare l s b) (hS : Nonempty C.State) (hf : l ∈ C.feasible) (hg : gy ≤ gx) (hh : 0 ≤ hy)
    (h : ∀ᶠ T in atTop, gx - mean C X T * hx < gy - mean C X T * hy) : ¬ C.Justified l' := by
  obtain ⟨T, hT, hw⟩ := (h.and (wt_pos hS)).exists
  obtain ⟨h0, h1⟩ := mean_mem (X := X) hw
  have hL : gx - hx ≤ gy - hy := by
    by_contra hn
    push Not at hn
    nlinarith [mul_le_mul_of_nonneg_left hn.le h0, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hg)]
  refine (safer_enough hy' hx' hS ⟨by linarith, hg⟩ ⟨hL, by linarith⟩ (h.mono fun T hT => ?_)).2 hf
  have e1 : gx - (gx - hx) = hx := by ring
  have e2 : gy - (gy - hy) = hy := by ring
  rw [e1, e2]; linarith

theorem sure_enough {v H c a : ℝ} (hL : ∀ s b, C.welfare l' s b ≤ if X s b then v - H else v) (hK : ∀ s b, v - c ≤ C.welfare l s b)
    (hS : Nonempty C.State) (hc0 : 0 ≤ c) (hH : 0 ≤ H) (ha : ∀ᶠ T in atTop, a ≤ mean C X T) (h : c < a * H) :
    C.Superior l l' ∧ (l ∈ C.feasible → ¬ C.Justified l') := by
  have hm : ∀ᶠ T in atTop, c < mean C X T * H := ha.mono fun T hT => h.trans_le (mul_le_mul_of_nonneg_right hT hH)
  obtain ⟨T, hT, hw⟩ := (hm.and (wt_pos hS)).exists
  have hcH : c ≤ H := by nlinarith [(mean_mem (X := X) hw).2]
  refine safer_enough (X := fun _ _ => False) (g := v - c) (w := v - c) (fun s b => by simpa using hK s b) hL hS ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (hm.mono fun T hT => ?_)
  have e1 : v - (v - H) = H := by ring
  rw [e1, sub_self, mul_zero]; linarith

theorem sure_fails {v H c a : ℝ} (hL : ∀ s b, (if X s b then v - H else v) ≤ C.welfare l' s b) (hK : ∀ s b, C.welfare l s b ≤ v - c)
    (hS : Nonempty C.State) (hH : 0 ≤ H) (ha : ∀ᶠ T in atTop, mean C X T ≤ a) (h : a * H < c) : ¬ C.Superior l l' := fun hs => by
  refine not_superior_of_less (C := pair C l l' (fun _ _ => v - c) fun s b => if X s b then v - H else v) (l := (true : Bool)) (l' := (false : Bool))
    (X := fun _ _ => False) (X' := X) (g := v - c) (w := v - c) (fun s b => by simp; rfl) (fun _ _ => rfl) hS ?_
    (pair_superior.2 (superiorP_mono (C := C) hs hK hL))
  refine (ha.mono fun T hT => ?_).frequently
  have h1 : mean C X T * H ≤ a * H := mul_le_mul_of_nonneg_right hT hH
  show v - c - mean C _ T * (v - c - (v - c)) < v - mean C X T * (v - (v - H))
  have e1 : v - (v - H) = H := by ring
  rw [e1, sub_self, mul_zero]; linarith

theorem blocked_by_less (hl : ∀ s b, C.welfare l s b ≤ if X s b then w else g) (hl' : ∀ s b, (if X' s b then w' else g') ≤ C.welfare l' s b)
    (hS : Nonempty C.State) (h : ∃ᶠ T in atTop, g - mean C X T * (g - w) < g' - mean C X' T * (g' - w')) : ¬ C.Superior l l' := fun hs =>
  not_superior_of_less (C := pair C l l' (fun s b => if X s b then w else g) fun s b => if X' s b then w' else g') (l := (true : Bool))
    (l' := (false : Bool)) (X := X) (X' := X') (fun _ _ => rfl) (fun _ _ => rfl) hS h (pair_superior.2 (superiorP_mono (C := C) hs hl hl'))

theorem blocked_by_struck {k : ℝ} {s : C.State} {b : W.Being} (hl : C.welfare l s b < k) (hl' : ∀ s b, k ≤ C.welfare l' s b) : ¬ C.Superior l l' :=
  BareShapes.not_superior_of_loser (hl.trans_le (hl' s b)) hl fun s' b' _ => hl' s' b'

open SmallTable

noncomputable def uneven (l : Fin 2) (s : Fin 3) (b : Fin 5) : ℝ := if l = 0 then (if hit s b then 40 - (b : ℝ) else 100 - (b : ℝ)) else 95 + (b : ℝ)

theorem numbers : (mk uneven).Superior (1 : Fin 2) (0 : Fin 2) ∧ ∀ g w, ¬ Two (C := mk uneven) (1 : Fin 2) hit g w := by
  constructor
  · refine (sure_enough (C := mk uneven) (X := hit) (v := 100) (H := 60) (c := 5) (a := 1 / 5) (fun s b => ?_) (fun s b => ?_) ⟨(0 : Fin 3)⟩ (by norm_num)
      (by norm_num) (Eventually.of_forall fun T => (mean_tab T).ge) (by norm_num)).1
    · have : (0 : ℝ) ≤ (b : Fin 5) := Nat.cast_nonneg _
      show uneven 0 s b ≤ _
      unfold uneven
      rw [ite_eq_left rfl]
      split_ifs <;> linarith
    · have : (0 : ℝ) ≤ (b : Fin 5) := Nat.cast_nonneg _
      show _ ≤ uneven 1 s b
      unfold uneven
      rw [ite_eq_right (by decide)]
      linarith
  · intro g w h
    have h2 : uneven 1 0 2 = if hit 0 2 then w else g := h (0 : Fin 3) (2 : Fin 5)
    have h3 : uneven 1 0 3 = if hit 0 3 then w else g := h (0 : Fin 3) (3 : Fin 5)
    have n2 : ¬ hit 0 2 := by unfold hit; decide
    have n3 : ¬ hit 0 3 := by unfold hit; decide
    rw [ite_eq_right n2] at h2
    rw [ite_eq_right n3] at h3
    have : uneven 1 0 2 = uneven 1 0 3 := h2.trans h3.symm
    norm_num [uneven] at this

end Lex.BareTwoBounds

#print axioms Lex.BareTwoBounds.safer_enough
#print axioms Lex.BareTwoBounds.split_enough
#print axioms Lex.BareTwoBounds.fewer_enough
#print axioms Lex.BareTwoBounds.fewer_errors_enough
#print axioms Lex.BareTwoBounds.lower_cap_enough
#print axioms Lex.BareTwoBounds.sure_enough
#print axioms Lex.BareTwoBounds.sure_fails
#print axioms Lex.BareTwoBounds.blocked_by_less
#print axioms Lex.BareTwoBounds.blocked_by_struck
#print axioms Lex.BareTwoBounds.numbers
