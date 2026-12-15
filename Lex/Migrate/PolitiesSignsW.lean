import Lex.Migrate.PremisesW
import Lex.Polities

namespace Lex.Migrate.PolitiesSignsW

open Contract Migrate.AxiomsW Migrate.PremisesW Classical

variable {W : World} {C : Contract W} {lam : ℝ}

theorem secession_by_part_rejected_signs_W [Nonempty C.State] {S R : Finset W.Being} {gS rL : ℝ} (hd : Disjoint S R)
    (hS : S.Nonempty) (hT : CostlyTransfers C (S ∪ R) lam) (hlam : 0 ≤ lam) {lU lX : C.Law} (hU : lU ∈ C.feasible)
    (hgain : ∀ b ∈ S, C.expWelfare lU b < C.expWelfare lX b)
    (hout : ∀ s b, b ∉ S ∪ R → C.welfare lX s b ≤ C.welfare lU s b)
    (hSs : ∀ s, ∀ b ∈ S, C.welfare lU s b ≤ C.welfare lX s b) (hRs : ∀ s, ∀ b ∈ R, C.welfare lX s b ≤ C.welfare lU s b)
    (hgS : ∀ s, total C S lX s - total C S lU s = gS) (hrL : ∀ s, total C R lU s - total C R lX s = rL)
    (hc : CoverW lam gS (rL - gS)) : 0 < margin C S lX lU ∧ ¬ C.Justified lX :=
  ⟨margin_pos_of_all hS hgain, not_justified_signs_W hd hT hlam hU hout hSs hRs hgS hrL hc⟩

theorem veto_by_remainder_rejected_signs_W [Nonempty C.State] {S R : Finset W.Being} {gS rL : ℝ} (hd : Disjoint R S)
    (hR : R.Nonempty) (hT : CostlyTransfers C (R ∪ S) lam) (hlam : 0 ≤ lam) {lU lX : C.Law} (hX : lX ∈ C.feasible)
    (hkeep : ∀ b ∈ R, C.expWelfare lX b < C.expWelfare lU b)
    (hout : ∀ s b, b ∉ R ∪ S → C.welfare lU s b ≤ C.welfare lX s b)
    (hRs : ∀ s, ∀ b ∈ R, C.welfare lX s b ≤ C.welfare lU s b) (hSs : ∀ s, ∀ b ∈ S, C.welfare lU s b ≤ C.welfare lX s b)
    (hrL : ∀ s, total C R lU s - total C R lX s = rL) (hgS : ∀ s, total C S lX s - total C S lU s = gS)
    (hc : CoverW lam rL (gS - rL)) : 0 < margin C R lU lX ∧ ¬ C.Justified lU :=
  ⟨margin_pos_of_all hR hkeep, not_justified_signs_W hd hT hlam hX hout hRs hSs hrL hgS hc⟩

end Lex.Migrate.PolitiesSignsW
