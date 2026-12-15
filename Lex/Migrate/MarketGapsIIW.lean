import Lex.MarketGapsII
import Lex.Migrate.ReachA

namespace Lex.Migrate.MarketGapsIIW

open Contract Lex.Migrate.ReachA

variable {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ}

theorem equal_split_of_largest_fails (hlam : lam ≠ 1) (hG : G.Nonempty) {lmax : C.Law}
    (hpaid : ∀ s, paid C G (fun s b => total C G lmax s / G.card - C.welfare lmax s b) s =
      lam * received C G (fun s b => total C G lmax s / G.card - C.welfare lmax s b) s) :
    ∀ s, ∀ b ∈ G, C.welfare lmax s b = total C G lmax s / G.card := fun s b hb =>
  (split_needs_equal hlam hG hpaid (fun s b _ => by
    show C.welfare lmax s b + (total C G lmax s / G.card - C.welfare lmax s b) = _; ring) s b hb).2

theorem equal_split_of_largest_reach {lmax : C.Law} {w0 : ℝ} (hG : G.Nonempty) (hch : ∀ b ∈ G, C.chance b = w0)
    (hmax : lmax ∈ C.feasible) (heq : ∀ s, ∀ b ∈ G, C.welfare lmax s b = total C G lmax s / G.card)
    (htot : ∀ l' ∈ C.feasible, ∀ s, total C G l' s ≤ total C G lmax s)
    (hout : ∀ l' ∈ C.feasible, ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare lmax s b) : C.Justified lmax := by
  have hn : (G.card : ℝ) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
  refine MarketGapsII.justified_of_equal_split hmax hch heq (fun l' hl' s => ?_) hout
  rw [mul_div_cancel₀ _ hn]
  exact htot l' hl' s

end Lex.Migrate.MarketGapsIIW
