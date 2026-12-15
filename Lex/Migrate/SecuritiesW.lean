import Lex.Securities
import Lex.Migrate.CommonB

namespace Lex.Migrate.SecuritiesW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

open Contract (Alloc gated)

theorem voluntary_not_justified_W {G : Finset W.Being} {ln ld : C.Law} {lam sG bG bB sB N κ lf M : ℝ}
    [Nonempty C.State] (hT : CostlyTransfers C G lf) (hlf : 0 ≤ lf) (hld : ld ∈ C.feasible)
    (hno : ∀ s, Contract.total C G ln s = N * ((1 - lam) * (bB - sB)) + κ)
    (hdis : ∀ s, Contract.total C G ld s = N * (lam * (bG - sG) + (1 - lam) * (bB - sB)) + κ)
    (hout : ∀ s c, c ∉ G → C.welfare ln s c ≤ C.welfare ld s c) (hM : ∀ s, lossOf C G ln ld s ≤ M)
    (hcov : max (lf - 1) 0 * M < N * (lam * (bG - sG))) : ¬ C.Justified ln :=
  not_justified_of_gap hT hlf hld hout (fun s => by rw [hdis s, hno s]; ring) hM hcov

section Alloc

variable {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {lam : ℝ}

theorem merit_not_justified_W {lM lD : C.Law} {v : C.State → ι → ℝ} {A : Finset ι}
    (hM : Alloc C G lM I base v fun s i => i ∈ A ∧ 0 < v s i) (hD : Alloc C G lD I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lD s b) (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hf : lD ∈ C.feasible)
    (hcov : ∀ s, (lam - 1) * lossOf C G lM lD s ≤
      ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (i ∈ A ∧ 0 < v s i) (v s i))
    (hgt : ∃ s, (lam - 1) * lossOf C G lM lD s <
      ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (i ∈ A ∧ 0 < v s i) (v s i)) : ¬ C.Justified lM :=
  alloc_not_justified hM hD hT hlam hf hout hcov hgt

theorem defence_not_justified_W {lD lN : C.Law} {v : C.State → ι → ℝ} {allow : C.State → ι → Prop}
    (hD : Alloc C G lD I base v fun s i => allow s i ∧ 0 < v s i) (hN : Alloc C G lN I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lN s b) (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hf : lN ∈ C.feasible)
    (hcov : ∀ s, (lam - 1) * lossOf C G lD lN s ≤
      ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (allow s i ∧ 0 < v s i) (v s i))
    (hgt : ∃ s, (lam - 1) * lossOf C G lD lN s <
      ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (allow s i ∧ 0 < v s i) (v s i)) :
    ¬ C.Justified lD :=
  alloc_not_justified hD hN hT hlam hf hout hcov hgt

theorem freeRider_not_justified_W {lF lR : C.Law} {v : C.State → ι → ℝ}
    (hF : Alloc C G lF I base v fun _ _ => False) (hR : Alloc C G lR I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lR s b) (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hf : lR ∈ C.feasible)
    (hcov : ∀ s, (lam - 1) * lossOf C G lF lR s ≤
      ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated False (v s i))
    (hgt : ∃ s, (lam - 1) * lossOf C G lF lR s <
      ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated False (v s i)) : ¬ C.Justified lF :=
  alloc_not_justified hF hR hT hlam hf hout hcov hgt

theorem single_procedure_not_justified_W {lT lS : C.Law} {v : C.State → ι → ℝ}
    (hTr : Alloc C G lT I base v fun _ _ => False) (hS : Alloc C G lS I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lS s b) (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hf : lS ∈ C.feasible)
    (hcov : ∀ s, (lam - 1) * lossOf C G lT lS s ≤
      ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated False (v s i))
    (hgt : ∃ s, (lam - 1) * lossOf C G lT lS s <
      ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated False (v s i)) : ¬ C.Justified lT :=
  alloc_not_justified hTr hS hT hlam hf hout hcov hgt

theorem mr_not_justified_W {lM lX : C.Law} {deal : C.State → ι → Securities.Deal}
    (hM : Alloc C G lM I base (fun s i => (deal s i).gain)
      fun s i => Securities.MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hX : Alloc C G lX I base (fun s i => (deal s i).gain)
      fun s i => Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hout : ∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lX s b) (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hf : lX ∈ C.feasible)
    (hcov : ∀ s, (lam - 1) * lossOf C G lM lX s ≤
      ∑ i ∈ I, gated (Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
          (deal s i).gain -
        ∑ i ∈ I, gated (Securities.MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
          (deal s i).gain)
    (hgt : ∃ s, (lam - 1) * lossOf C G lM lX s <
      ∑ i ∈ I, gated (Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
          (deal s i).gain -
        ∑ i ∈ I, gated (Securities.MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
          (deal s i).gain) : ¬ C.Justified lM :=
  alloc_not_justified hM hX hT hlam hf hout hcov hgt

theorem eor_not_justified_W {lE lX : C.Law} {deal : C.State → ι → Securities.Deal}
    (hE : Alloc C G lE I base (fun s i => (deal s i).gain)
      fun s i => Securities.EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hX : Alloc C G lX I base (fun s i => (deal s i).gain)
      fun s i => Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hout : ∀ s b, b ∉ G → C.welfare lE s b ≤ C.welfare lX s b) (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hf : lX ∈ C.feasible)
    (hcov : ∀ s, (lam - 1) * lossOf C G lE lX s ≤
      ∑ i ∈ I, gated (Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
          (deal s i).gain -
        ∑ i ∈ I, gated (Securities.EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
          (deal s i).gain)
    (hgt : ∃ s, (lam - 1) * lossOf C G lE lX s <
      ∑ i ∈ I, gated (Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
          (deal s i).gain -
        ∑ i ∈ I, gated (Securities.EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
          (deal s i).gain) : ¬ C.Justified lE :=
  alloc_not_justified hE hX hT hlam hf hout hcov hgt

end Alloc

end Lex.Migrate.SecuritiesW
