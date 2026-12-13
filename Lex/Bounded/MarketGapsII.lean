/-
Lex.Bounded.MarketGapsII: the results of `Lex.MarketGapsII` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.MarketGapsII` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) with the remaining hypotheses stated explicitly in each declaration; some results add a target-reach hypothesis (`hreach`). The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.MarketGapsII
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.MarketGapsII.Bounded
open Contract

variable {W : World} {C : Contract W}

variable {G : Finset W.Being}

open Lex.Contract (BoundedTransfers)

/-- **The equal split of the largest total is justified, given transfers within reach (Part VII).** Under the core's transfers
premise for `G` (nonempty, one chance for its beings), let `lmax` be a feasible law whose total for `G` is in each
state at least that of every feasible law, and which gives every being outside `G` at least what any feasible law
gives it. Assume also that this equal-share target is `WithinReach` for every member in every state (`hreach`). Then some feasible law gives each being of `G` exactly the equal share `total / |G|` of `lmax`'s total in
every state, and every such law is justified. -/
theorem equal_split_of_largest_justified {lmax : C.Law} {w0 : ℝ} (hT : Contract.BoundedTransfers C G)
    (hG : G.Nonempty) (hch : ∀ b ∈ G, C.chance b = w0) (hmax : lmax ∈ C.feasible)
    (htot : ∀ l' ∈ C.feasible, ∀ s, Contract.total C G l' s ≤ Contract.total C G lmax s)
    (hout : ∀ l' ∈ C.feasible, ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare lmax s b)
    (hreach : ∀ s, ∀ b ∈ G, Contract.WithinReach C s b (Contract.total C G lmax s / G.card)) :
    ∃ l ∈ C.feasible, (∀ s, ∀ b ∈ G, C.welfare l s b = Contract.total C G lmax s / G.card) ∧
      (∀ s b, b ∉ G → C.welfare l s b = C.welfare lmax s b) ∧ C.Justified l := by
  classical
  have hn : (G.card : ℝ) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
  set τ : C.State → W.Being → ℝ := fun s b => Contract.total C G lmax s / G.card - C.welfare lmax s b with hτ
  have hbal : ∀ s, ∑ b ∈ G, τ s b = 0 := by
    intro s
    simp only [hτ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    unfold Contract.total
    field_simp
    ring
  obtain ⟨l, hl, hw⟩ := hT lmax hmax τ hbal fun s b hb => by
    rw [show C.welfare lmax s b + τ s b = Contract.total C G lmax s / G.card by simp only [hτ]; ring]
    exact hreach s b hb
  have heq : ∀ s, ∀ b ∈ G, C.welfare l s b = Contract.total C G lmax s / G.card := by
    intro s b hb
    rw [hw s b, ite_eq_left hb, hτ]
    ring
  have hsame : ∀ s b, b ∉ G → C.welfare l s b = C.welfare lmax s b := by
    intro s b hb
    rw [hw s b, ite_eq_right hb, add_zero]
  refine ⟨l, hl, heq, hsame, justified_of_equal_split hl hch heq (fun l' hl' s => ?_) fun l' hl' s b hb => ?_⟩
  · rw [mul_div_cancel₀ _ hn]
    exact htot l' hl' s
  · rw [hsame s b hb]
    exact hout l' hl' s b hb

end Lex.MarketGapsII.Bounded

