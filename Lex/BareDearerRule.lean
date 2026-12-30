import Lex.BareTax
import Lex.BareAnySchedule

namespace Lex.BareDearerRule

open Finset Contract
open Lex.SmallTable (mk)

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}

theorem rule_corrected_any [Nonempty C.State] {Θ : Type*} [Fintype Θ] {tyT : W.Being → Θ} {v : Θ → ℝ → ℝ} {Y : Set ℝ} {w : Θ → ℝ} {base : C.State → W.Being → ℝ}
    {R : DoubleDistortion.Regime Θ} {bₑ : ℝ → ℝ} (hw : 0 < ∑ θ, w θ) (hG : G.Nonempty) {E : ℝ} (hS : DoubleDistortion.SelfSelects v Y R) (hB : DoubleDistortion.Budget w E R)
    (hΔ : DoubleDistortion.burden w bₑ R.y < DoubleDistortion.burden w R.b R.y)
    (h : ∀ s, ∀ b ∈ G, C.welfare l s b = base s b + DoubleDistortion.util v R (tyT b) (R.y (tyT b))) :
    ∃ R', R'.b = bₑ ∧ DoubleDistortion.SelfSelects v Y R' ∧ DoubleDistortion.Budget w E R' ∧
      ∀ l', (∀ s, ∀ b ∈ G, C.welfare l' s b = base s b + DoubleDistortion.util v R' (tyT b) (R'.y (tyT b))) →
        (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) → C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨hS', hB', -, hgain⟩ := DoubleDistortion.kaplow_shavell hw hS hB hΔ
  obtain ⟨b₀, hb₀⟩ := hG
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact ⟨DoubleDistortion.ksReplace w R bₑ, rfl, hS', hB', fun l' h' hout =>
    BareAnySchedule.nobody_loses hout (fun s b hb => by rw [h s b hb, h' s b hb]; linarith [hgain (tyT b)])
      ⟨s₀, b₀, hb₀, by rw [h s₀ b₀ hb₀, h' s₀ b₀ hb₀]; linarith [hgain (tyT b₀)]⟩⟩

theorem base_of_sure {Θ : Type*} {tyT : W.Being → Θ} {v : Θ → ℝ → ℝ} {R : DoubleDistortion.Regime Θ}
    (h : ∀ s, ∀ b ∈ G, C.welfare l s b = DoubleDistortion.util v R (tyT b) (R.y (tyT b))) :
    ∀ s, ∀ b ∈ G, C.welfare l s b = (0 : ℝ) + DoubleDistortion.util v R (tyT b) (R.y (tyT b)) := fun s b hb => by rw [h s b hb, zero_add]

noncomputable def baseR (s : Fin 3) (b : Fin 5) : ℝ := if s = 1 ∧ b = 1 then 5 else if s = 2 ∧ b = 0 then 1 else 0

noncomputable def wR (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ := if b = 0 ∨ b = 1 then baseR s b + (if l then 5 / 4 + 1 / 8 else 5 / 4) else 0

theorem numbers_levels (s : Fin 3) (b : Fin 5) (hb : b = 0 ∨ b = 1) :
    wR false s b = baseR s b + DoubleDistortion.util DoubleDistortion.Models.vM DoubleDistortion.Models.R₀ (decide (b = 1)) (DoubleDistortion.Models.R₀.y (decide (b = 1))) := by
  rw [DoubleDistortion.Models.ks_instance.1]
  simp [wR, hb]

example : ∃ R', R'.b = DoubleDistortion.Models.bE ∧ DoubleDistortion.SelfSelects DoubleDistortion.Models.vM {1, 2} R' ∧ DoubleDistortion.Budget (fun _ : Bool => (1 : ℝ)) 0 R' ∧
    ∀ l', (∀ s, ∀ b ∈ ({0, 1} : Finset (Fin 5)), (mk wR).welfare l' s b = baseR s b + DoubleDistortion.util DoubleDistortion.Models.vM R' (decide (b = 1)) (R'.y (decide (b = 1)))) →
      (∀ s b, b ∉ ({0, 1} : Finset (Fin 5)) → (mk wR).welfare false s b ≤ (mk wR).welfare l' s b) → (mk wR).Superior l' false ∧ (l' ∈ (mk wR).feasible → ¬ (mk wR).Justified false) :=
  rule_corrected_any (C := mk wR) (G := ({0, 1} : Finset (Fin 5))) (l := false) (tyT := fun b : Fin 5 => decide (b = 1)) (v := DoubleDistortion.Models.vM)
    (Y := {1, 2}) (w := fun _ : Bool => (1 : ℝ)) (base := baseR) (R := DoubleDistortion.Models.R₀) (bₑ := DoubleDistortion.Models.bE) (by norm_num [Fintype.sum_bool]) ⟨0, by simp⟩ (E := 0)
    DoubleDistortion.Models.R₀_selfSelects DoubleDistortion.Models.R₀_budget DoubleDistortion.Models.R₀_burden (fun s b hb => numbers_levels s b (by simpa using hb))

example : ¬ (mk wR).Justified false :=
  (BareAnySchedule.nobody_loses (C := mk wR) (G := ({0, 1} : Finset (Fin 5))) (l := false) (l' := true)
    (fun s b hb => by
      show wR false s b ≤ wR true s b
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      simp [wR, hb])
    (fun s b hb => by
      show wR false s b ≤ wR true s b
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      simp [wR, hb])
    ⟨(0 : Fin 3), (0 : Fin 5), by simp, by show wR false 0 0 < wR true 0 0; simp [wR]⟩).2 (Set.mem_univ _)

end Lex.BareDearerRule

#print axioms Lex.BareDearerRule.rule_corrected_any
#print axioms Lex.BareDearerRule.base_of_sure
