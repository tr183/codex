import Lex.PropertyII
import Lex.Migrate.CommonB

namespace Lex.Migrate.PropertyIIW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

theorem dearerAvoider_not_justified_W [Nonempty C.State] [DecidableEq W.Being] {o bu : W.Being} {lD lC : C.Law}
    {κ : C.State → ℝ} {a b L lam M : ℝ} (hT : CostlyTransfers C {o, bu} lam) (hlam : 0 ≤ lam)
    (hC : lC ∈ C.feasible) (hout : ∀ s c, c ∉ ({o, bu} : Finset W.Being) → C.welfare lD s c ≤ C.welfare lC s c)
    (hD : ∀ s, total C {o, bu} lD s = κ s - PropertyII.borne b L)
    (hCt : ∀ s, total C {o, bu} lC s = κ s - PropertyII.borne a L) (hM : ∀ s, lossOf C {o, bu} lD lC s ≤ M)
    (hcov : max (lam - 1) 0 * M < PropertyII.borne b L - PropertyII.borne a L) : ¬ C.Justified lD :=
  not_justified_of_gap hT hlam hC hout (fun s => by rw [hCt s, hD s]; ring) hM hcov

theorem rentControl_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lc lm : C.Law} {κ : C.State → ℝ}
    {dw lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hm : lm ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lc s b ≤ C.welfare lm s b) (hc : ∀ s, total C G lc s = κ s - dw)
    (hmk : ∀ s, total C G lm s = κ s) (hM : ∀ s, lossOf C G lc lm s ≤ M) (hcov : max (lam - 1) 0 * M < dw) :
    ¬ C.Justified lc :=
  not_justified_of_gap hT hlam hm hout (fun s => by rw [hmk s, hc s]; ring) hM hcov

end Lex.Migrate.PropertyIIW
