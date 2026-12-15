import Lex.BenchmarkGapsII
import Lex.Migrate.CommonB

namespace Lex.Migrate.BenchmarkGapsIIW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

section Terms

variable {J : Type*} [Fintype J]

theorem profile_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law} {κ : C.State → ℝ}
    {a lam M : ℝ} {m e x xs : J → ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlo : lo ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lx s = κ s + BenchmarkGapsII.wW a m e x)
    (ho : ∀ s, Contract.total C G lo s = κ s + BenchmarkGapsII.wW a m e xs) (hM : ∀ s, lossOf C G lx lo s ≤ M)
    (hcov : max (lam - 1) 0 * M < BenchmarkGapsII.wW a m e xs - BenchmarkGapsII.wW a m e x) : ¬ C.Justified lx :=
  not_justified_of_gap hT hlam hlo hout (fun s => by rw [ho s, hx s]; ring) hM hcov

theorem nash_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law} {κ : C.State → ℝ}
    {a lam M : ℝ} {m e x xs : J → ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlo : lo ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lx s = κ s + BenchmarkGapsII.wW a m e x)
    (ho : ∀ s, Contract.total C G lo s = κ s + BenchmarkGapsII.wW a m e xs) (hM : ∀ s, lossOf C G lx lo s ≤ M)
    (hcov : max (lam - 1) 0 * M < BenchmarkGapsII.wW a m e xs - BenchmarkGapsII.wW a m e x) : ¬ C.Justified lx :=
  profile_not_justified_W hT hlam hlo hout hx ho hM hcov

theorem uniform_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lu lo : C.Law} {κ : C.State → ℝ}
    {a u lam M : ℝ} {m e xs : J → ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlo : lo ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lu s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lu s = κ s + BenchmarkGapsII.wW a m e (fun _ => u))
    (ho : ∀ s, Contract.total C G lo s = κ s + BenchmarkGapsII.wW a m e xs) (hM : ∀ s, lossOf C G lu lo s ≤ M)
    (hcov : max (lam - 1) 0 * M < BenchmarkGapsII.wW a m e xs - BenchmarkGapsII.wW a m e (fun _ => u)) :
    ¬ C.Justified lu :=
  not_justified_of_gap hT hlam hlo hout (fun s => by rw [ho s, hx s]; ring) hM hcov

end Terms

section Bequests

theorem rate_not_justified_W [Nonempty C.State] {ι : Type*} [Fintype ι] {k : ι → ℝ} {η ω β lam M : ℝ}
    {G : Finset W.Being} {inhL : ℝ → C.Law} {κ : C.State → ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hf : inhL (BenchmarkGapsII.tauStar η ω β) ∈ C.feasible)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s + ∑ i, BenchmarkGapsII.famTot η ω β (k i) τ) {τ : ℝ}
    (hM : ∀ s, lossOf C G (inhL τ) (inhL (BenchmarkGapsII.tauStar η ω β)) s ≤ M)
    (hcov : max (lam - 1) 0 * M < ∑ i, BenchmarkGapsII.famTot η ω β (k i) (BenchmarkGapsII.tauStar η ω β) -
      ∑ i, BenchmarkGapsII.famTot η ω β (k i) τ) : ¬ C.Justified (inhL τ) :=
  not_justified_of_gap hT hlam hf (fun s b hb => (hout _ _ s b hb).le)
    (fun s => by rw [htot, htot]; ring) hM hcov

theorem zero_rate_not_justified_W [Nonempty C.State] {ι : Type*} [Fintype ι] {k : ι → ℝ} {β lam M : ℝ}
    {G : Finset W.Being} {inhL : ℝ → C.Law} {κ : C.State → ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hf : inhL (BenchmarkGapsII.tauStar 1 1 β) ∈ C.feasible)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s + ∑ i, BenchmarkGapsII.famTot 1 1 β (k i) τ)
    (hM : ∀ s, lossOf C G (inhL 0) (inhL (BenchmarkGapsII.tauStar 1 1 β)) s ≤ M)
    (hcov : max (lam - 1) 0 * M < ∑ i, BenchmarkGapsII.famTot 1 1 β (k i) (BenchmarkGapsII.tauStar 1 1 β) -
      ∑ i, BenchmarkGapsII.famTot 1 1 β (k i) 0) : ¬ C.Justified (inhL 0) :=
  rate_not_justified_W hT hlam hf hout htot hM hcov

end Bequests

end Lex.Migrate.BenchmarkGapsIIW
