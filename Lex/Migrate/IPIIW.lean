import Lex.IPII
import Lex.Migrate.ReachA

namespace Lex.Migrate.IPIIW

open Contract Lex.IPII Lex.Migrate.ReachA

variable {W : World} {C : Contract W} {G : Finset W.Being} {κ : C.State → ℝ} {lam M : ℝ}

theorem design_not_justified_reach [Nonempty C.State] (D : Design) {l₁ l₂ : C.Law} {b₁ b₂ x₁ x₂ : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hl₂ : l₂ ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l₁ s b ≤ C.welfare l₂ s b)
    (h₁ : ∀ s, total C G l₁ s = κ s + -(D.dwl b₁ * x₁)) (h₂ : ∀ s, total C G l₂ s = κ s + -(D.dwl b₂ * x₂))
    (hM : ∀ s, lossOf C G l₁ l₂ s ≤ M) (hcov : (lam - 1) * M < D.dwl b₁ * x₁ - D.dwl b₂ * x₂) :
    ¬ C.Justified l₁ :=
  not_justified_of_total_costly hT hlam hl₂ hout h₁ h₂ hM (by linarith)

theorem lost_pair_not_justified_reach [Nonempty C.State] {lL lB : C.Law} {v₁ v₂ c₁ c₂ : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hlB : lB ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lL s b ≤ C.welfare lB s b) (hL : ∀ s, total C G lL s = κ s + 0)
    (hB : ∀ s, total C G lB s = κ s + (v₁ + v₂ - c₁ - c₂)) (hM : ∀ s, lossOf C G lL lB s ≤ M)
    (hcov : (lam - 1) * M < v₁ + v₂ - c₁ - c₂) : ¬ C.Justified lL :=
  not_justified_of_total_costly hT hlam hlB hout hL hB hM (by linarith)

theorem frand_not_justified_reach [Nonempty C.State] {lI lF : C.Law} {V K : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hlF : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lF s b) (hI : ∀ s, total C G lI s = κ s + 0)
    (hF : ∀ s, total C G lF s = κ s + (V - K)) (hM : ∀ s, lossOf C G lI lF s ≤ M) (hcov : (lam - 1) * M < V - K) :
    ¬ C.Justified lI :=
  not_justified_of_total_costly hT hlam hlF hout hI hF hM (by linarith)

theorem funding_not_justified_reach [Nonempty C.State] {lU lF : C.Law} {μ V c ex : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hlF : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lF s b) (hU : ∀ s, total C G lU s = κ s + 0)
    (hF : ∀ s, total C G lF s = κ s + (μ * V - (1 + ex) * c)) (hM : ∀ s, lossOf C G lU lF s ≤ M)
    (hcov : (lam - 1) * M < μ * V - (1 + ex) * c) : ¬ C.Justified lU :=
  not_justified_of_total_costly hT hlam hlF hout hU hF hM (by linarith)

theorem term_not_justified_reach [Nonempty C.State] {lX lH : C.Law} {a c X : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hlH : lH ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lH s b)
    (hlX : ∀ s, total C G lX s = κ s + worldWelfare a c X)
    (hlH' : ∀ s, total C G lH s = κ s + worldWelfare a c (a - c)) (hM : ∀ s, lossOf C G lX lH s ≤ M)
    (hcov : (lam - 1) * M < worldWelfare a c (a - c) - worldWelfare a c X) : ¬ C.Justified lX :=
  not_justified_of_total_costly hT hlam hlH hout hlX hlH' hM hcov

end Lex.Migrate.IPIIW
