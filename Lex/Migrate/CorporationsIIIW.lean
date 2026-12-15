import Lex.CorporationsIII
import Lex.Migrate.CommonB

namespace Lex.Migrate.CorporationsIIIW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

open Contract (Alloc gated)

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {lam : ℝ}

theorem outcomeLiability_not_justified_W {go : C.State → ι → Prop} (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v fun s i => 0 < v s i) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lE ∈ C.feasible)
    (hcov : ∀ s, (lam - 1) * lossOf C G lX lE s ≤
      ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i))
    (hgt : ∃ s, (lam - 1) * lossOf C G lX lE s <
      ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i)) : ¬ C.Justified lX :=
  alloc_not_justified hX hE hT hlam hf hout hcov hgt

theorem deferConflicted_not_justified_W {go : C.State → ι → Prop} (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v fun s i => 0 < v s i) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lE ∈ C.feasible)
    (hcov : ∀ s, (lam - 1) * lossOf C G lX lE s ≤
      ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i))
    (hgt : ∃ s, (lam - 1) * lossOf C G lX lE s <
      ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i)) : ¬ C.Justified lX :=
  alloc_not_justified hX hE hT hlam hf hout hcov hgt

theorem boardAlways_not_justified_W {go ok : C.State → ι → Prop} (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lE ∈ C.feasible)
    (hcov : ∀ s, (lam - 1) * lossOf C G lX lE s ≤
      ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i))
    (hgt : ∃ s, (lam - 1) * lossOf C G lX lE s <
      ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i)) : ¬ C.Justified lX :=
  alloc_not_justified hX hE hT hlam hf hout hcov hgt

theorem anyHolder_not_justified_W {go ok : C.State → ι → Prop} (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lE ∈ C.feasible)
    (hcov : ∀ s, (lam - 1) * lossOf C G lX lE s ≤
      ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i))
    (hgt : ∃ s, (lam - 1) * lossOf C G lX lE s <
      ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i)) : ¬ C.Justified lX :=
  alloc_not_justified hX hE hT hlam hf hout hcov hgt

theorem freezeoutBan_not_justified_W {ok : C.State → ι → Prop} (hX : Alloc C G lX I base v fun _ _ => False)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lE ∈ C.feasible)
    (hcov : ∀ s, (lam - 1) * lossOf C G lX lE s ≤
      ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated False (v s i))
    (hgt : ∃ s, (lam - 1) * lossOf C G lX lE s <
      ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated False (v s i)) : ¬ C.Justified lX :=
  alloc_not_justified hX hE hT hlam hf hout hcov hgt

theorem payCap_not_justified_W {go ok : C.State → ι → Prop} (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lE ∈ C.feasible)
    (hcov : ∀ s, (lam - 1) * lossOf C G lX lE s ≤
      ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i))
    (hgt : ∃ s, (lam - 1) * lossOf C G lX lE s <
      ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i)) : ¬ C.Justified lX :=
  alloc_not_justified hX hE hT hlam hf hout hcov hgt

theorem managerReincorporation_not_justified_W {go : C.State → ι → Prop} (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v fun s i => 0 < v s i) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lE ∈ C.feasible)
    (hcov : ∀ s, (lam - 1) * lossOf C G lX lE s ≤
      ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i))
    (hgt : ∃ s, (lam - 1) * lossOf C G lX lE s <
      ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i)) : ¬ C.Justified lX :=
  alloc_not_justified hX hE hT hlam hf hout hcov hgt

end Lex.Migrate.CorporationsIIIW
