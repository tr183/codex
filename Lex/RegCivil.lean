import Lex.CoreAPG
import Lex.SettledFamilies

open Finset Filter

namespace Lex.RegCivil

open Lex.Contract

section Reciprocal

variable {W : World} {C : Contract W}

theorem superiorAPG_of_classMeans {cap : W.Being → Prop} {l l' : C.Law}
    (hc : ∀ b, cap b → ∀ s, C.conductPart (C.welfare l') s b ≤ C.conductPart (C.welfare l) s b)
    (hn : ∀ b, ¬ cap b → ∀ s, C.welfare l' s b ≤ C.welfare l s b)
    (hlt : ∃ s b, C.apgProfile cap (C.welfare l') s b < C.apgProfile cap (C.welfare l) s b) :
    C.SuperiorAPG cap l l' := by
  rw [superiorAPG_iff]
  refine Contract.superiorP_of_le (fun s b => ?_) hlt
  unfold apgProfile
  by_cases h : cap b
  · simp only [h, if_true]; exact hc b h s
  · simp only [h, if_false]; exact hn b h s

theorem conductPart_le_of_classSum_diff {w w' : C.State → W.Being → ℝ} {b : W.Being} {s : C.State}
    (h : 0 ≤ C.classSum (fun x => w x b - w' x b) s) : C.conductPart w' s b ≤ C.conductPart w s b := by
  rw [conductPart_eq, conductPart_eq]
  apply div_le_div_of_nonneg_right _ (C.classWeight_pos s).le
  have e : C.classSum (fun x => w x b - w' x b) s =
      C.classSum (fun x => w x b) s - C.classSum (fun x => w' x b) s := by
    unfold classSum; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  linarith [e ▸ h]

theorem reciprocal_superiorAPG {cap : W.Being → Prop} {l l' : C.Law}
    (hc : ∀ b, cap b → ∀ s, 0 ≤ C.classSum (fun x => C.welfare l x b - C.welfare l' x b) s)
    (hn : ∀ b, ¬ cap b → ∀ s, C.welfare l' s b = C.welfare l s b)
    (hlt : ∃ s b, cap b ∧ 0 < C.classSum (fun x => C.welfare l x b - C.welfare l' x b) s) :
    C.SuperiorAPG cap l l' := by
  refine superiorAPG_of_classMeans (fun b hb s => conductPart_le_of_classSum_diff (hc b hb s))
    (fun b hb s => (hn b hb s).le) ?_
  obtain ⟨s, b, hb, hpos⟩ := hlt
  refine ⟨s, b, ?_⟩
  unfold apgProfile
  simp only [hb, if_true]
  rw [conductPart_eq, conductPart_eq]
  apply div_lt_div_of_pos_right _ (C.classWeight_pos s)
  have e : C.classSum (fun x => C.welfare l x b - C.welfare l' x b) s =
      C.classSum (fun x => C.welfare l x b) s - C.classSum (fun x => C.welfare l' x b) s := by
    unfold classSum; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  linarith [e ▸ hpos]

end Reciprocal

theorem two_role_mean_nonneg_iff {a c π : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    0 ≤ π * a - (1 - π) * c ↔ c / (a + c) ≤ π := by
  have hac : 0 < a + c := by linarith
  rw [div_le_iff₀ hac]; constructor <;> intro h <;> nlinarith

theorem split_then_unanimous {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    min a 0 + min (-c) 0 < min 0 0 + min 0 0 ∧
      min 0 0 + min 0 0 ≤ min ((a - c) / 2) 0 + min ((a - c) / 2) 0 ∧ (0:ℝ) < (a - c) / 2 + (a - c) / 2 := by
  refine ⟨?_, ?_, by linarith⟩
  · rw [min_eq_right (by linarith : (0:ℝ) ≤ a), min_eq_left (by linarith : -c ≤ 0), min_self]; linarith
  · rw [min_self, min_eq_right (by linarith : (0:ℝ) ≤ (a - c) / 2)]

theorem cap_beats_lift {φ : ℝ → ℝ} (hφ : Chooser φ) {P c : ℝ} (hc : 0 ≤ c) (hcP : c ≤ P) :
    φ (P - c) + φ 0 ≤ φ (P / 2) + φ (P / 2) := by
  have h1 : φ (P - c) + φ 0 ≤ φ (P - c - (P - c) / 2) + φ (0 + (P - c) / 2) :=
    SettledFamilies.concave_pull hφ.2 (by linarith) (by linarith)
  have e1 : P - c - (P - c) / 2 = (P - c) / 2 := by ring
  have e2 : (0 : ℝ) + (P - c) / 2 = (P - c) / 2 := by ring
  rw [e1, e2] at h1
  have h2 : φ ((P - c) / 2) ≤ φ (P / 2) := hφ.1 (by linarith)
  linarith

theorem cap_beats_lift_util {P c : ℝ} (hc : 0 < c) : (P - c) + 0 < P / 2 + P / 2 := by linarith

theorem level_first_best {φ : ℝ → ℝ} (hφ : Chooser φ) {x y m : ℝ} (h : x + y ≤ 2 * m) :
    φ x + φ y ≤ φ m + φ m := by
  rcases le_total y x with hyx | hxy
  · have h1 : φ x + φ y ≤ φ (x - (x - y) / 2) + φ (y + (x - y) / 2) :=
      SettledFamilies.concave_pull hφ.2 (by linarith) (by linarith)
    have e1 : x - (x - y) / 2 = (x + y) / 2 := by ring
    have e2 : y + (x - y) / 2 = (x + y) / 2 := by ring
    rw [e1, e2] at h1
    have h2 : φ ((x + y) / 2) ≤ φ m := hφ.1 (by linarith)
    linarith
  · have h1 : φ y + φ x ≤ φ (y - (y - x) / 2) + φ (x + (y - x) / 2) :=
      SettledFamilies.concave_pull hφ.2 (by linarith) (by linarith)
    have e1 : y - (y - x) / 2 = (x + y) / 2 := by ring
    have e2 : x + (y - x) / 2 = (x + y) / 2 := by ring
    rw [e1, e2] at h1
    have h2 : φ ((x + y) / 2) ≤ φ m := hφ.1 (by linarith)
    linarith

theorem effort_example {φ : ℝ → ℝ} (hφ : Chooser φ) :
    φ (-3 / 40) + φ (1 / 20) ≤ φ (1 / 20) + φ (1 / 20) :=
  level_first_best hφ (by norm_num)

end Lex.RegCivil
