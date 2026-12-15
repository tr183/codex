import Lex.Employment
import Lex.Migrate.ReachA

namespace Lex.Migrate.EmploymentW

open Contract Lex.Employment Lex.Migrate.ReachA

variable {W : World} {C : Contract W} {G : Finset W.Being} {k0 : C.State → ℝ} {lam M : ℝ}

theorem atWill_not_justified_reach [Nonempty C.State] {lA lP : C.Law} {β g k D x0 : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hlP : lP ∈ C.feasible)
    (hA : Contract.Surplus C G k0 lA (x0 + gainAt β g k 0)) (hP : Contract.Surplus C G k0 lP (x0 + (gainAt β g k ((1 - β) * g) - D)))
    (hout : ∀ s b, b ∉ G → C.welfare lA s b ≤ C.welfare lP s b) (hM : ∀ s, lossOf C G lA lP s ≤ M)
    (hcov : (lam - 1) * M < x0 + (gainAt β g k ((1 - β) * g) - D) - (x0 + gainAt β g k 0)) :
    ¬ C.Justified lA :=
  not_justified_of_surplus_reach hT hlam hlP hA hP hout hM hcov

theorem protection_not_justified_reach [Nonempty C.State] {lA lP : C.Law} {β g k D x0 : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hlA : lA ∈ C.feasible)
    (hA : Contract.Surplus C G k0 lA (x0 + gainAt β g k 0)) (hP : Contract.Surplus C G k0 lP (x0 + (gainAt β g k ((1 - β) * g) - D)))
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lA s b) (hM : ∀ s, lossOf C G lP lA s ≤ M)
    (hcov : (lam - 1) * M < x0 + gainAt β g k 0 - (x0 + (gainAt β g k ((1 - β) * g) - D))) :
    ¬ C.Justified lP :=
  not_justified_of_surplus_reach hT hlam hlA hP hA hout hM hcov

theorem noRepayment_not_justified_reach [Nonempty C.State] {lN lR : C.Law} {a t x0 : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hlR : lR ∈ C.feasible) (hN : Contract.Surplus C G k0 lN x0)
    (hR : Contract.Surplus C G k0 lR (x0 + (a - t))) (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lR s b)
    (hM : ∀ s, lossOf C G lN lR s ≤ M) (hcov : (lam - 1) * M < a - t) : ¬ C.Justified lN :=
  not_justified_of_surplus_reach hT hlam hlR hN hR hout hM (by linarith)

theorem groupRule_not_justified_reach [Nonempty C.State] {lG lI : C.Law} {ι : Type*} {I : Finset ι} {θ : ι → ℝ}
    {c x0 : ℝ} {d : ι → Bool} (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hlI : lI ∈ C.feasible)
    (hG : Contract.Surplus C G k0 lG (x0 + matchSurplus I θ c d))
    (hI : Contract.Surplus C G k0 lI (x0 + matchSurplus I θ c (fun i => decide (c ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lG s b ≤ C.welfare lI s b) (hM : ∀ s, lossOf C G lG lI s ≤ M)
    (hcov : (lam - 1) * M < matchSurplus I θ c (fun i => decide (c ≤ θ i)) - matchSurplus I θ c d) :
    ¬ C.Justified lG :=
  not_justified_of_surplus_reach hT hlam hlI hG hI hout hM (by linarith)

open Classical in

theorem unpaid_not_justified_reach [Nonempty C.State] {o a : W.Being} {lU lP : C.Law} {x y : ℝ}
    (hT : CostlyTransfers C {o, a} lam) (hlam : 1 ≤ lam) (hlP : lP ∈ C.feasible) (hU : Contract.Surplus C {o, a} k0 lU x)
    (hP : Contract.Surplus C {o, a} k0 lP y)
    (hout : ∀ s b, b ∉ ({o, a} : Finset W.Being) → C.welfare lU s b ≤ C.welfare lP s b)
    (hM : ∀ s, lossOf C {o, a} lU lP s ≤ M) (hcov : (lam - 1) * M < y - x) : ¬ C.Justified lU :=
  not_justified_of_surplus_reach hT hlam hlP hU hP hout hM hcov

theorem monopsony_not_justified_reach [Nonempty C.State] {lM lW : C.Law} {a b p Lm LM : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hlW : lW ∈ C.feasible)
    (hMs : Contract.Surplus C G k0 lM ((p - a) * LM - b * LM ^ 2 / 2)) (hW : Contract.Surplus C G k0 lW ((p - a) * Lm - b * Lm ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lM s x ≤ C.welfare lW s x) (hM : ∀ s, lossOf C G lM lW s ≤ M)
    (hcov : (lam - 1) * M < (p - a) * Lm - b * Lm ^ 2 / 2 - ((p - a) * LM - b * LM ^ 2 / 2)) :
    ¬ C.Justified lM :=
  not_justified_of_surplus_reach hT hlam hlW hMs hW hout hM hcov

theorem minimumWage_not_justified_reach [Nonempty C.State] {lF lW : C.Law} {a b c p Ls Ld : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hlF : lF ∈ C.feasible)
    (hW : Contract.Surplus C G k0 lW ((p - a) * Ld - (b + c) * Ld ^ 2 / 2))
    (hF : Contract.Surplus C G k0 lF ((p - a) * Ls - (b + c) * Ls ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lW s x ≤ C.welfare lF s x) (hM : ∀ s, lossOf C G lW lF s ≤ M)
    (hcov : (lam - 1) * M < (p - a) * Ls - (b + c) * Ls ^ 2 / 2 - ((p - a) * Ld - (b + c) * Ld ^ 2 / 2)) :
    ¬ C.Justified lW :=
  not_justified_of_surplus_reach hT hlam hlF hW hF hout hM hcov

theorem cartel_not_justified_reach [Nonempty C.State] {lU lB : C.Law} {a c p LU Lstar : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hlB : lB ∈ C.feasible)
    (hU : Contract.Surplus C G k0 lU ((p - a) * LU - c * LU ^ 2 / 2))
    (hB : Contract.Surplus C G k0 lB ((p - a) * Lstar - c * Lstar ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lU s x ≤ C.welfare lB s x) (hM : ∀ s, lossOf C G lU lB s ≤ M)
    (hcov : (lam - 1) * M < (p - a) * Lstar - c * Lstar ^ 2 / 2 - ((p - a) * LU - c * LU ^ 2 / 2)) :
    ¬ C.Justified lU :=
  not_justified_of_surplus_reach hT hlam hlB hU hB hout hM hcov

theorem unionBan_not_justified_reach [Nonempty C.State] {lB lU : C.Law} {a b p Lw LM : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hlU : lU ∈ C.feasible)
    (hB : Contract.Surplus C G k0 lB ((p - a) * LM - b * LM ^ 2 / 2)) (hU : Contract.Surplus C G k0 lU ((p - a) * Lw - b * Lw ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lB s x ≤ C.welfare lU s x) (hM : ∀ s, lossOf C G lB lU s ≤ M)
    (hcov : (lam - 1) * M < (p - a) * Lw - b * Lw ^ 2 / 2 - ((p - a) * LM - b * LM ^ 2 / 2)) :
    ¬ C.Justified lB :=
  not_justified_of_surplus_reach hT hlam hlU hB hU hout hM hcov

theorem nondisclosure_not_justified_reach [Nonempty C.State] {lN lD : C.Law} {X : Type*} {cs π : X → ℝ}
    {H x0 : ℝ} {x xs : X} (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hlD : lD ∈ C.feasible)
    (hN : Contract.Surplus C G k0 lN (x0 - (cs x + π x * H))) (hDs : Contract.Surplus C G k0 lD (x0 - (cs xs + π xs * H)))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lD s b) (hM : ∀ s, lossOf C G lN lD s ≤ M)
    (hcov : (lam - 1) * M < (cs x + π x * H) - (cs xs + π xs * H)) : ¬ C.Justified lN :=
  not_justified_of_surplus_reach hT hlam hlD hN hDs hout hM (by linarith)

theorem standard_not_justified_reach [Nonempty C.State] {lS lD : C.Law} {X ι : Type*} {E : Finset ι}
    {cs π : ι → X → ℝ} {H x0 : ℝ} {xbar : X} {xo : ι → X} (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hlD : lD ∈ C.feasible) (hS : Contract.Surplus C G k0 lS (x0 - ∑ i ∈ E, (cs i xbar + π i xbar * H)))
    (hDs : Contract.Surplus C G k0 lD (x0 - ∑ i ∈ E, (cs i (xo i) + π i (xo i) * H)))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lD s b) (hM : ∀ s, lossOf C G lS lD s ≤ M)
    (hcov : (lam - 1) * M < ∑ i ∈ E, (cs i xbar + π i xbar * H) - ∑ i ∈ E, (cs i (xo i) + π i (xo i) * H)) :
    ¬ C.Justified lS :=
  not_justified_of_surplus_reach hT hlam hlD hS hDs hout hM (by linarith)

end Lex.Migrate.EmploymentW
