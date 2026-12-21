import Lex.PremiseFacts
import Lex.Torts
import Lex.Corporations
import Lex.Proportionality

open Finset

namespace Lex.ReciprocityBands

variable {W : World} {C : Contract W}

theorem torts_of_corporations {G : Finset W.Being} {l : C.Law} {base : W.Being → ℝ} {K : ℝ}
    (h : Corporations.Reciprocal C G l base K) : Torts.Reciprocal C G l base (fun _ => K) :=
  ⟨h.mean⟩

theorem likeStart_of_reciprocal {G : Finset W.Being} {l : C.Law} {β : ℝ} {k : C.State → ℝ}
    (hm : 0 < Contract.mass C) (h : Torts.Reciprocal C G l (fun _ => β) k) :
    PremiseFacts.LikeStart C G l β ((∑ s ∈ C.states, C.prob s * k s) / Contract.mass C) (fun _ => 0) where
  mean b hb := by
    rw [h.mean b hb]
    have hm' : Contract.mass C ≠ 0 := hm.ne'
    have e : ∑ s ∈ C.states, C.prob s * (β - k s) =
        Contract.mass C * β - ∑ s ∈ C.states, C.prob s * k s := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    rw [e]
    field_simp
    ring
  cancel := by simp

open Classical in

theorem prefers_of_band2 {E E' : C.State → W.Being → Prop} {l l' : C.Law} {g w g' w' : W.Being → ℝ}
    (hl : ∀ s b, C.welfare l s b = if E s b then w b else g b)
    (hl' : ∀ s b, C.welfare l' s b = if E' s b then w' b else g' b) (hm : 0 < Contract.mass C)
    {a a' c c' : ℝ}
    (hband : ∀ b, PremiseFacts.expChance E b ∈ Set.Icc a a')
    (hband' : ∀ b, PremiseFacts.expChance E' b ∈ Set.Icc c c')
    (hcmp : ∀ p ∈ Set.Icc a a', ∀ p' ∈ Set.Icc c c', ∀ b, ∀ φ, Chooser φ →
      Concentration.lv φ p' (g' b) (w' b) ≤ Concentration.lv φ p (g b) (w b)) :
    C.Prefers l l' :=
  Contract.prefers_of_expect fun φ hφ b => by
    rw [PremiseFacts.expect_eq_exposure hl hm, PremiseFacts.expect_eq_exposure hl' hm]
    exact mul_le_mul_of_nonneg_left (hcmp _ (hband b) _ (hband' b) b φ hφ) hm.le

theorem proportionate_of_not_idle {l : C.Law} (h : C.Justified l) {m : C.Measure} (hm : C.inForce l m)
    (hni : ¬ Proportionality.Idle C l m) :
    Contract.Suitable C l m ∧ Contract.NotRejected C l m :=
  ⟨(Proportionality.suitable_or_idle h hm).resolve_right hni, Proportionality.notRejected_of_justified h hm⟩

end Lex.ReciprocityBands
