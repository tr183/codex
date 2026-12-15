import Lex.Migrate.AxiomsW
import Lex.Polities

namespace Lex.Migrate.PolitiesW

open Contract Migrate.AxiomsW Classical

variable {W : World} {C : Contract W}

theorem border_change_rejected_W {G : Finset W.Being} {lam : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    {l l' : C.Law} (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G l l' s ≤ total C G l' s - total C G l s)
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G l l' s < total C G l' s - total C G l s) : ¬ C.Justified l :=
  not_justified_states_W hT hlam hl' hout hc hgt

theorem secession_by_part_rejected_W [Nonempty C.State] {S R : Finset W.Being} {lam : ℝ} (hS : S.Nonempty)
    (hT : CostlyTransfers C (S ∪ R) lam) (hlam : 0 ≤ lam) {lU lX : C.Law} (hU : lU ∈ C.feasible)
    (hgain : ∀ b ∈ S, C.expWelfare lU b < C.expWelfare lX b)
    (hout : ∀ s b, b ∉ S ∪ R → C.welfare lX s b ≤ C.welfare lU s b)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C (S ∪ R) lX lU s < total C (S ∪ R) lU s - total C (S ∪ R) lX s) :
    0 < margin C S lX lU ∧ ¬ C.Justified lX :=
  ⟨margin_pos_of_all hS hgain, not_justified_states_W hT hlam hU hout (fun s => (hc s).le)
    ⟨Classical.arbitrary _, hc _⟩⟩

theorem veto_by_remainder_rejected_W [Nonempty C.State] {S R : Finset W.Being} {lam : ℝ} (hR : R.Nonempty)
    (hT : CostlyTransfers C (S ∪ R) lam) (hlam : 0 ≤ lam) {lU lX : C.Law} (hX : lX ∈ C.feasible)
    (hkeep : ∀ b ∈ R, C.expWelfare lX b < C.expWelfare lU b)
    (hout : ∀ s b, b ∉ S ∪ R → C.welfare lU s b ≤ C.welfare lX s b)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C (S ∪ R) lU lX s < total C (S ∪ R) lX s - total C (S ∪ R) lU s) :
    0 < margin C R lU lX ∧ ¬ C.Justified lU :=
  ⟨margin_pos_of_all hR hkeep, not_justified_states_W hT hlam hX hout (fun s => (hc s).le)
    ⟨Classical.arbitrary _, hc _⟩⟩

end Lex.Migrate.PolitiesW
