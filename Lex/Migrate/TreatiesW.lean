import Lex.Treaties
import Lex.Migrate.CommonB

namespace Lex.Migrate.TreatiesW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

theorem change_of_circumstances_W {G : Finset W.Being} {lY lX : C.Law} {τ lam : ℝ} {y : W.Being}
    {c : W.Being → ℝ} (hT : WastefulTransfers C G lam) (hf : lX ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lY s b ≤ C.welfare lX s b) (hsure : ∀ s, Contract.total C G lX s = τ)
    (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (c b))
    (hpay : ∀ s, (lam - 1) * ∑ b ∈ G, max (c b - C.welfare lX s b) 0 ≤ τ - ∑ b ∈ G, c b)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lY s b ≤ mass C * c b) (hy : y ∈ G)
    {s₁ s₂ : C.State} (hrisk : C.welfare lY s₁ y ≠ C.welfare lY s₂ y) : ¬ C.Justified lY :=
  risk_not_justified hT hf hout hreach (fun s => by rw [hsure s]; exact hpay s) hmean hy hrisk

end Lex.Migrate.TreatiesW
