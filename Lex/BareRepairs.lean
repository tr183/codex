import Lex.BareCivilCases
import Lex.BareCredit

namespace Lex.BareRepairs

open Finset Contract FiniteLots BareExchange

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}

theorem priced_superior {I : Finset W.Being} {w c k : ℝ} {r : C.State → ℝ} (hU : ∀ s, ∀ b ∈ I, C.welfare l s b = w + r s)
    (hL : ∀ s, ∀ b ∈ I, C.welfare l' s b = w + max (r s) (-c) - k)
    (hk : k * ∑ s ∈ C.states, C.prob s ≤ ∑ s ∈ C.states, C.prob s * Corporations.shortfall c (r s))
    (hout : ∀ s b, b ∉ I → C.welfare l s b ≤ C.welfare l' s b) {b0 : W.Being} (hb0 : b0 ∈ I) {s0 : C.State}
    (hs0 : k < Corporations.shortfall c (r s0)) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hW : Weak (posG C I) (wtP C) (lev C l') (lev C l) := fun φ hφ => by
    rw [Finset.sum_product_right, Finset.sum_product_right]
    refine Finset.sum_le_sum fun b hb => ?_
    have := mul_le_mul_of_nonneg_left (BareCivilCases.priced_expect (fun s => hU s b hb) (fun s => hL s b hb) hk hφ) (C.chance_pos b).le
    unfold Contract.expect at this
    rw [Finset.mul_sum, Finset.mul_sum] at this
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> exact Finset.sum_congr rfl fun s _ => by simp only [wtP, lev]; ring
  have hS : C.Superior l' l := by
    rcases le_or_gt 0 k with h0 | h0
    · refine superior_of_table hout ⟨hW, fun x => min x (w - c - k), chooser_min _, ?_⟩
      have hr : r s0 < -c - k := by
        unfold Corporations.shortfall at hs0
        rcases lt_max_iff.1 hs0 with h | h <;> linarith
      refine Finset.sum_lt_sum (fun q hq => mul_le_mul_of_nonneg_left ?_ (wtP_nonneg q))
        ⟨(s0, b0), Finset.mem_product.2 ⟨C.mem_states s0, hb0⟩, mul_lt_mul_of_pos_left ?_ (C.weight_pos s0 b0)⟩
      · have hb := (Finset.mem_product.1 hq).2
        simp only [lev]
        rw [hL q.1 q.2 hb, min_eq_right (a := w + max (r q.1) (-c) - k) (by linarith [le_max_right (r q.1) (-c)])]
        exact min_le_right _ _
      · simp only [lev]
        rw [hL s0 b0 hb0, hU s0 b0 hb0, min_eq_right (a := w + max (r s0) (-c) - k) (by linarith [le_max_right (r s0) (-c)])]
        exact (min_le_left _ _).trans_lt (by linarith)
    · have hlt : ∀ s, ∀ b ∈ I, C.welfare l s b < C.welfare l' s b := fun s b hb => by
        rw [hL s b hb, hU s b hb]; linarith [le_max_left (r s) (-c)]
      exact superior_of_paretoBetter ⟨fun s b => by
        by_cases hb : b ∈ I
        · exact (hlt s b hb).le
        · exact hout s b hb, s0, b0, hlt s0 b0 hb0⟩
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

theorem floor_counted (t : ℝ) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hpay : ∀ s, ∀ b ∈ G, C.welfare l' s b < C.welfare l s b → t ≤ C.welfare l' s b)
    (hsum : ∑ q ∈ posG C G, wtP C q * max (lev C l q - lev C l' q) 0 ≤
      ∑ q ∈ posG C G, wtP C q * (min (lev C l' q) t - min (lev C l q) t))
    (hs : ∃ s, ∃ b ∈ G, C.welfare l s b < t ∧ C.welfare l s b < C.welfare l' s b) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hp : ∀ q ∈ posG C G, lev C l' q < lev C l q → t ≤ lev C l' q := fun q hq h => hpay q.1 q.2 (Finset.mem_product.1 hq).2 h
  have low : ∀ k ≤ t, ∀ q ∈ posG C G, min (lev C l q) k ≤ min (lev C l' q) k := fun k hk q hq => by
    rcases lt_or_ge (lev C l' q) (lev C l q) with h | h
    · rw [min_eq_right (hk.trans (hp q hq h))]; exact min_le_right _ _
    · exact min_le_min h le_rfl
  have hW : Weak (posG C G) (wtP C) (lev C l') (lev C l) := weak_iff_caps.2 fun k => by
    rcases le_or_gt k t with hk | hk
    · exact Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (low k hk q hq) (wtP_nonneg q)
    · have key : ∑ q ∈ posG C G, wtP C q * min (lev C l q) k ≤ ∑ q ∈ posG C G, (wtP C q * min (lev C l' q) k +
          (wtP C q * max (lev C l q - lev C l' q) 0 - wtP C q * (min (lev C l' q) t - min (lev C l q) t))) :=
        Finset.sum_le_sum fun q hq => by
          have h : min (lev C l q) k ≤ min (lev C l' q) k + (max (lev C l q - lev C l' q) 0 - (min (lev C l' q) t - min (lev C l q) t)) := by
            rcases lt_or_ge (lev C l' q) (lev C l q) with h | h
            · have h1 := hp q hq h
              rw [max_eq_left (by linarith), min_eq_right h1, min_eq_right (h1.trans h.le)]
              rcases le_total (lev C l' q) k with h2 | h2
              · rw [min_eq_left h2]; linarith [min_le_left (lev C l q) k]
              · rw [min_eq_right h2]; linarith [min_le_right (lev C l q) k]
            · rw [max_eq_right (by linarith)]
              simp only [min_def]; split_ifs <;> linarith
          calc _ ≤ wtP C q * (min (lev C l' q) k + (max (lev C l q - lev C l' q) 0 - (min (lev C l' q) t - min (lev C l q) t))) :=
                mul_le_mul_of_nonneg_left h (wtP_nonneg q)
            _ = _ := by ring
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at key
      linarith
  obtain ⟨s, b, hb, h1, h2⟩ := hs
  have hS : C.Superior l' l := superior_of_table hout ⟨hW, fun x => min x t, chooser_min t,
    Finset.sum_lt_sum (fun q hq => mul_le_mul_of_nonneg_left (low t le_rfl q hq) (wtP_nonneg q))
      ⟨(s, b), Finset.mem_product.2 ⟨C.mem_states s, hb⟩, mul_lt_mul_of_pos_left (by
        show min (C.welfare l s b) t < min (C.welfare l' s b) t
        rw [min_eq_left h1.le]; exact lt_min h2 h1) (C.weight_pos s b)⟩⟩
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

end Lex.BareRepairs
