import Lex.CorporationsII
import Lex.Migrate.ReachA

namespace Lex.Migrate.CorporationsIIW

open Contract Lex.Migrate.ReachA

variable {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ} {goX ok : C.State → ι → Prop} {lam : ℝ} {L : C.State → ℝ}

theorem not_justified_of_overshoot_reach (hX : Alloc C G lX I base v (goX))
    (hE : Alloc C G lE I base v (fun s i => 0 < v s i))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hf : lE ∈ C.feasible) (hL : ∀ s, lossOf C G lX lE s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ allocGain I v (goX) (fun s i => 0 < v s i) s)
    (hstr : ∃ s, (lam - 1) * L s < allocGain I v (goX) (fun s i => 0 < v s i) s) : ¬ C.Justified lX :=
  alloc_reach hX hE hout hT hlam hf hL hcov hstr

theorem not_justified_of_undershoot_reach (hX : Alloc C G lX I base v (goX))
    (hE : Alloc C G lE I base v (fun s i => 0 < v s i))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hf : lE ∈ C.feasible) (hL : ∀ s, lossOf C G lX lE s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ allocGain I v (goX) (fun s i => 0 < v s i) s)
    (hstr : ∃ s, (lam - 1) * L s < allocGain I v (goX) (fun s i => 0 < v s i) s) : ¬ C.Justified lX :=
  alloc_reach hX hE hout hT hlam hf hL hcov hstr

theorem sorting_not_justified_of_overshoot_reach (hX : Alloc C G lX I base v (goX))
    (hE : Alloc C G lE I base v (ok))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hf : lE ∈ C.feasible) (hL : ∀ s, lossOf C G lX lE s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ allocGain I v (goX) (ok) s)
    (hstr : ∃ s, (lam - 1) * L s < allocGain I v (goX) (ok) s) : ¬ C.Justified lX :=
  alloc_reach hX hE hout hT hlam hf hL hcov hstr

theorem sorting_not_justified_of_undershoot_reach (hX : Alloc C G lX I base v (goX))
    (hE : Alloc C G lE I base v (ok))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hf : lE ∈ C.feasible) (hL : ∀ s, lossOf C G lX lE s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ allocGain I v (goX) (ok) s)
    (hstr : ∃ s, (lam - 1) * L s < allocGain I v (goX) (ok) s) : ¬ C.Justified lX :=
  alloc_reach hX hE hout hT hlam hf hL hcov hstr

theorem majorityFundamental_not_justified_reach {lM lU : C.Law} {g : C.State → ι → ℝ} {maj : C.State → ι → Prop} (hX : Alloc C G lM I base g (maj))
    (hE : Alloc C G lU I base g (fun s i => 0 < g s i))
    (hout : ∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lU s b) (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hf : lU ∈ C.feasible) (hL : ∀ s, lossOf C G lM lU s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ allocGain I g (maj) (fun s i => 0 < g s i) s)
    (hstr : ∃ s, (lam - 1) * L s < allocGain I g (maj) (fun s i => 0 < g s i) s) : ¬ C.Justified lM :=
  alloc_reach hX hE hout hT hlam hf hL hcov hstr

theorem noTest_not_justified_reach {lN lS : C.Law} {d : C.State → ι → ℝ} {slack : C.State → ℝ} (hX : Alloc C G lN I base v (fun _ _ => True))
    (hE : Alloc C G lS I base v (fun s i => d s i ≤ slack s))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lS s b) (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hf : lS ∈ C.feasible) (hL : ∀ s, lossOf C G lN lS s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ allocGain I v (fun _ _ => True) (fun s i => d s i ≤ slack s) s)
    (hstr : ∃ s, (lam - 1) * L s < allocGain I v (fun _ _ => True) (fun s i => d s i ≤ slack s) s) : ¬ C.Justified lN :=
  alloc_reach hX hE hout hT hlam hf hL hcov hstr

theorem capitalRule_not_justified_reach {lK lS : C.Law} {d : C.State → ι → ℝ} {slack : C.State → ℝ} {K : ℝ} (hX : Alloc C G lK I base v (fun s i => d s i ≤ slack s - K))
    (hE : Alloc C G lS I base v (fun s i => d s i ≤ slack s))
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lS s b) (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hf : lS ∈ C.feasible) (hL : ∀ s, lossOf C G lK lS s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ allocGain I v (fun s i => d s i ≤ slack s - K) (fun s i => d s i ≤ slack s) s)
    (hstr : ∃ s, (lam - 1) * L s < allocGain I v (fun s i => d s i ≤ slack s - K) (fun s i => d s i ≤ slack s) s) : ¬ C.Justified lK :=
  alloc_reach hX hE hout hT hlam hf hL hcov hstr

theorem noAvoidance_not_justified_reach {lN lS : C.Law} {t val assets debt : C.State → ι → ℝ} (hX : Alloc C G lN I base v (fun _ _ => True))
    (hE : Alloc C G lS I base v (fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i)))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lS s b) (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hf : lS ∈ C.feasible) (hL : ∀ s, lossOf C G lN lS s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ allocGain I v (fun _ _ => True) (fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i)) s)
    (hstr : ∃ s, (lam - 1) * L s < allocGain I v (fun _ _ => True) (fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i)) s) : ¬ C.Justified lN :=
  alloc_reach hX hE hout hT hlam hf hL hcov hstr

theorem overAvoidance_not_justified_reach {lK lS : C.Law} {t val assets debt : C.State → ι → ℝ} (hX : Alloc C G lK I base v (fun _ _ => False))
    (hE : Alloc C G lS I base v (fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i)))
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lS s b) (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hf : lS ∈ C.feasible) (hL : ∀ s, lossOf C G lK lS s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ allocGain I v (fun _ _ => False) (fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i)) s)
    (hstr : ∃ s, (lam - 1) * L s < allocGain I v (fun _ _ => False) (fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i)) s) : ¬ C.Justified lK :=
  alloc_reach hX hE hout hT hlam hf hL hcov hstr

theorem nonprofitBan_not_justified_reach {unver : C.State → ι → Prop} (hX : Alloc C G lX I base v (fun _ _ => False))
    (hE : Alloc C G lE I base v (unver))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hf : lE ∈ C.feasible) (hL : ∀ s, lossOf C G lX lE s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ allocGain I v (fun _ _ => False) (unver) s)
    (hstr : ∃ s, (lam - 1) * L s < allocGain I v (fun _ _ => False) (unver) s) : ¬ C.Justified lX :=
  alloc_reach hX hE hout hT hlam hf hL hcov hstr

theorem nonprofitMandate_not_justified_reach {unver : C.State → ι → Prop} (hX : Alloc C G lX I base v (fun _ _ => True))
    (hE : Alloc C G lE I base v (unver))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hf : lE ∈ C.feasible) (hL : ∀ s, lossOf C G lX lE s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ allocGain I v (fun _ _ => True) (unver) s)
    (hstr : ∃ s, (lam - 1) * L s < allocGain I v (fun _ _ => True) (unver) s) : ¬ C.Justified lX :=
  alloc_reach hX hE hout hT hlam hf hL hcov hstr

theorem investorOnly_not_justified_reach {cheaper : C.State → ι → Prop} (hX : Alloc C G lX I base v (fun _ _ => False))
    (hE : Alloc C G lE I base v (cheaper))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hf : lE ∈ C.feasible) (hL : ∀ s, lossOf C G lX lE s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ allocGain I v (fun _ _ => False) (cheaper) s)
    (hstr : ∃ s, (lam - 1) * L s < allocGain I v (fun _ _ => False) (cheaper) s) : ¬ C.Justified lX :=
  alloc_reach hX hE hout hT hlam hf hL hcov hstr

theorem codeterminationMandate_not_justified_reach {passes : C.State → ι → Prop} (hX : Alloc C G lX I base v (fun _ _ => True))
    (hE : Alloc C G lE I base v (passes))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hf : lE ∈ C.feasible) (hL : ∀ s, lossOf C G lX lE s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ allocGain I v (fun _ _ => True) (passes) s)
    (hstr : ∃ s, (lam - 1) * L s < allocGain I v (fun _ _ => True) (passes) s) : ¬ C.Justified lX :=
  alloc_reach hX hE hout hT hlam hf hL hcov hstr

theorem codeterminationBan_not_justified_reach {passes : C.State → ι → Prop} (hX : Alloc C G lX I base v (fun _ _ => False))
    (hE : Alloc C G lE I base v (passes))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hf : lE ∈ C.feasible) (hL : ∀ s, lossOf C G lX lE s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ allocGain I v (fun _ _ => False) (passes) s)
    (hstr : ∃ s, (lam - 1) * L s < allocGain I v (fun _ _ => False) (passes) s) : ¬ C.Justified lX :=
  alloc_reach hX hE hout hT hlam hf hL hcov hstr

end Lex.Migrate.CorporationsIIW
