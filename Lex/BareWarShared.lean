import Lex.BareWarFacts

namespace Lex.BareWarShared

open Finset Contract BareAnyTwo BareEnds BareRemedy

variable {W : World} {C : Contract W} {G : Finset W.Being} {lW : C.Law}

theorem war_worse_for_nobody {T : C.State → ℝ} (hG : G.Nonempty) (less : ∀ s, ∑ b ∈ G, C.welfare lW s b ≤ T s)
    (destroys : ∃ s, ∑ b ∈ G, C.welfare lW s b < T s)
    (divide : ∀ x : C.State → W.Being → ℝ, (∀ s, ∑ b ∈ G, x s b = T s) → (∀ s, ∀ b ∈ G, C.welfare lW s b ≤ x s b) →
      ∃ l ∈ C.feasible, (∀ s, ∀ b ∈ G, C.welfare l s b = x s b) ∧ ∀ s b, b ∉ G → C.welfare lW s b ≤ C.welfare l s b) :
    ∃ l ∈ C.feasible, C.ParetoBetter l lW := by
  have hc : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  obtain ⟨l, hl, hin, hout⟩ := divide (fun s b => C.welfare lW s b + (T s - ∑ b ∈ G, C.welfare lW s b) / G.card)
    (fun s => by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']; ring)
    (fun s b _ => le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 (less s)) hc.le))
  refine ⟨l, hl, fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ G
    · rw [hin s b hb]; exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 (less s)) hc.le)
    · exact hout s b hb
  · obtain ⟨s, hs⟩ := destroys
    obtain ⟨b, hb⟩ := hG
    exact ⟨s, b, by rw [hin s b hb]; exact lt_add_of_pos_right _ (div_pos (sub_pos.2 hs) hc)⟩

theorem war_not_justified {T : C.State → ℝ} (hG : G.Nonempty) (less : ∀ s, ∑ b ∈ G, C.welfare lW s b ≤ T s)
    (destroys : ∃ s, ∑ b ∈ G, C.welfare lW s b < T s)
    (divide : ∀ x : C.State → W.Being → ℝ, (∀ s, ∑ b ∈ G, x s b = T s) → (∀ s, ∀ b ∈ G, C.welfare lW s b ≤ x s b) →
      ∃ l ∈ C.feasible, (∀ s, ∀ b ∈ G, C.welfare l s b = x s b) ∧ ∀ s b, b ∉ G → C.welfare lW s b ≤ C.welfare l s b) :
    ¬ C.Justified lW := by
  obtain ⟨l, hl, h⟩ := war_worse_for_nobody hG less destroys divide
  exact not_justified_of_superior hl (superior_of_paretoBetter h)

open SmallTable BareWarFacts

example : ∃ l ∈ anyDivision.feasible, anyDivision.ParetoBetter l (fun s b => if s = 0 then (if b = 0 then 14 else if b = 1 then 2 else 10) else 10) := by
  refine war_worse_for_nobody (C := anyDivision) (G := ({0, 1} : Finset (Fin 5))) (T := fun _ => 20) ⟨(0 : Fin 5), by decide⟩ (fun s => ?_) ⟨(0 : Fin 3), ?_⟩
    fun x hx _ => ⟨fun s b => if b ∈ ({0, 1} : Finset (Fin 5)) then x s b else 10, trivial, fun s b hb => ?_, fun s b hb => ?_⟩
  · show ∑ b ∈ ({0, 1} : Finset (Fin 5)), (if s = (0 : Fin 3) then (if b = 0 then (14 : ℝ) else if b = 1 then 2 else 10) else 10) ≤ 20
    rw [Finset.sum_pair (by decide)]
    by_cases h : s = (0 : Fin 3) <;> simp [h] <;> norm_num
  · show ∑ b ∈ ({0, 1} : Finset (Fin 5)), (if (0 : Fin 3) = 0 then (if b = 0 then (14 : ℝ) else if b = 1 then 2 else 10) else 10) < 20
    rw [Finset.sum_pair (by decide)]
    norm_num
  · show (if b ∈ ({0, 1} : Finset (Fin 5)) then x s b else 10) = x s b
    rw [ite_eq_left hb]
  · show (if s = (0 : Fin 3) then (if b = 0 then (14 : ℝ) else if b = 1 then 2 else 10) else 10) ≤ if b ∈ ({0, 1} : Finset (Fin 5)) then x s b else 10
    have h0 : b ≠ (0 : Fin 5) := fun e => hb (by rw [e]; decide)
    have h1 : b ≠ (1 : Fin 5) := fun e => hb (by rw [e]; decide)
    rw [ite_eq_right hb, ite_eq_right h0, ite_eq_right h1, ite_self]

end Lex.BareWarShared

#print axioms Lex.BareWarShared.war_worse_for_nobody
#print axioms Lex.BareWarShared.war_not_justified
