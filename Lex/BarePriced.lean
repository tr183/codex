import Lex.BareByClass
import Lex.BareAtCost

namespace Lex.BarePriced

open Finset Contract BareExchange HybridRisk APGRowsIINature
open Lex.SmallTable (mk)

variable {W : World} {C : Contract W} {I : Finset W.Being} {l l' : C.Law} {cap : W.Being → Prop} {w c k : W.Being → ℝ} {r : C.State → W.Being → ℝ}

theorem priced_each [DecidableEq W.Being] (hU : ∀ s, ∀ b ∈ I, C.welfare l s b = w b + r s b) (hL : ∀ s, ∀ b ∈ I, C.welfare l' s b = w b + max (r s b) (-c b) - k b) (h0 : ∀ b ∈ I, 0 ≤ k b)
    (hk : ∀ b ∈ I, k b * ∑ s ∈ C.states, C.prob s ≤ ∑ s ∈ C.states, C.prob s * Corporations.shortfall (c b) (r s b)) (hout : ∀ s b, b ∉ I → C.welfare l s b ≤ C.welfare l' s b)
    (hs : ∃ s, ∃ b ∈ I, k b < Corporations.shortfall (c b) (r s b)) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hd : ∀ s, ∀ b ∈ I, C.welfare l' s b = C.welfare l s b - k b + Corporations.shortfall (c b) (r s b) := fun s b hb => by
    rw [hL s b hb, hU s b hb, Corporations.max_eq_add_shortfall]; ring
  refine BareByClass.as_often (g := fun _ b => k b) (c := fun s b => Corporations.shortfall (c b) (r s b)) ⟨hd, fun s b hb => ⟨h0 b hb, le_max_right _ _⟩⟩ hout (fun b hb s s' h1 h2 => ?_)
    (fun b hb => ?_) (hs.imp fun s => Exists.imp fun b ⟨hb, h⟩ => ⟨hb, by rw [hd s b hb]; linarith⟩)
  · rw [hU s b hb, hL s b hb] at h1
    rw [hU s' b hb, hL s' b hb] at h2
    rw [hU s b hb, hU s' b hb, hL s b hb, hL s' b hb]
    have hk0 := h0 b hb
    have a1 := le_max_right (r s' b) (-c b)
    rcases max_cases (r s b) (-c b) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e] at h1; linarith
    · rw [e] at h1 ⊢; constructor <;> linarith
  · show ∑ s ∈ C.states, C.prob s * k b ≤ _
    rw [← Finset.sum_mul, mul_comm]; exact hk b hb

theorem price_averaged_each [Nonempty C.State] (hU : ∀ b ∈ I, cap b → ∀ s, C.welfare l s b = w b + r s b) (hL : ∀ b ∈ I, cap b → ∀ s, C.welfare l' s b = w b + max (r s b) (-c b) - k b)
    (hn : ∀ b ∈ I, cap b → NatureRisk C l b) (hn' : ∀ b ∈ I, cap b → NatureRisk C l' b) (hsame : ∀ b, ¬ (b ∈ I ∧ cap b) → ∀ s, C.welfare l' s b = C.welfare l s b)
    (hk : ∀ b ∈ I, cap b → k b * ∑ s ∈ C.states, C.prob s ≤ ∑ s ∈ C.states, C.prob s * Corporations.shortfall (c b) (r s b)) :
    (C.SuperiorAPG cap l' l ↔ ∃ b ∈ I, cap b ∧ k b * ∑ s ∈ C.states, C.prob s < ∑ s ∈ C.states, C.prob s * Corporations.shortfall (c b) (r s b)) ∧ ¬ C.SuperiorAPG cap l l' := by
  have e : ∀ b ∈ I, cap b → ex C (C.welfare l') b = ex C (C.welfare l) b + (∑ s ∈ C.states, C.prob s * Corporations.shortfall (c b) (r s b) - k b * ∑ s ∈ C.states, C.prob s) := fun b hb hc => by
    unfold ex
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [hU b hb hc s, hL b hb hc s, Corporations.max_eq_add_shortfall]; ring
  obtain ⟨h1, h2⟩ := BareAveraged.nature_iff (cap := cap) hn hn' hsame fun b hb hc => by rw [e b hb hc]; have := hk b hb hc; linarith
  refine ⟨h1.trans ⟨fun ⟨b, hb, hc, hlt⟩ => ⟨b, hb, hc, ?_⟩, fun ⟨b, hb, hc, hlt⟩ => ⟨b, hb, hc, ?_⟩⟩, h2⟩
  · rw [e b hb hc] at hlt; linarith
  · rw [e b hb hc]; linarith

noncomputable def rP : Fin 3 → Fin 5 → ℝ := fun s b => if b = 0 then (if s = 0 then -6 else 2) else if b = 1 then (if s = 1 then -9 else 3) else 0
noncomputable def meansP : Fin 5 → ℝ := fun b => if b = 0 then 10 else if b = 1 then 20 else 0
noncomputable def limP : Fin 5 → ℝ := fun b => if b = 0 then 3 else 6
noncomputable def wP : Bool → Fin 3 → Fin 5 → ℝ := fun l s b => if b = 0 ∨ b = 1 then (if l then meansP b + max (rP s b) (-limP b) - 1 else meansP b + rP s b) else 0

theorem numbers_priced : (mk wP).Superior true false ∧ ¬ (mk wP).Justified false := by
  have r := priced_each (C := mk wP) (I := ({0, 1} : Finset (Fin 5))) (l := false) (l' := true) (w := meansP) (c := limP) (k := fun _ => 1) (r := rP)
    (fun s b hb => by
      show wP false s b = _
      have : b = 0 ∨ b = 1 := by simpa using hb
      simp [wP, this])
    (fun s b hb => by
      show wP true s b = _
      have : b = 0 ∨ b = 1 := by simpa using hb
      simp [wP, this])
    (fun _ _ => zero_le_one)
    (fun b hb => by
      show (1 : ℝ) * ∑ s : Fin 3, (1 : ℝ) ≤ ∑ s : Fin 3, (1 : ℝ) * Corporations.shortfall (limP b) (rP s b)
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      fin_cases hb <;> norm_num [Corporations.shortfall, limP, rP])
    (fun s b hb => by
      show wP false s b ≤ wP true s b
      have : ¬ (b = 0 ∨ b = 1) := by simpa using hb
      simp [wP, this])
    ⟨(0 : Fin 3), (0 : Fin 5), by decide, by norm_num [Corporations.shortfall, limP, rP]⟩
  exact ⟨r.1, r.2 (Set.mem_univ _)⟩

end Lex.BarePriced

#print axioms Lex.BarePriced.priced_each
#print axioms Lex.BarePriced.price_averaged_each
#print axioms Lex.BarePriced.numbers_priced
