import Lex.Migrate.AxiomsW
import Lex.SecuritiesII

namespace Lex.Migrate.SecuritiesIIW

open Contract Migrate.AxiomsW

section Burnt

variable {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ}

theorem circular_not_justified_W {lX lE : C.Law} {L : C.State → ℝ} (h : Burns C G lX lE L)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lE ∈ C.feasible)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G lX lE s ≤ L s)
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G lX lE s < L s) : ¬ C.Justified lX :=
  Burns.not_justified_W h hT hlam hf hc hgt

theorem race_not_justified_W {lC lB : C.Law} {L : C.State → ℝ} (h : Burns C G lC lB L)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lB ∈ C.feasible)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G lC lB s ≤ L s)
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G lC lB s < L s) : ¬ C.Justified lC :=
  Burns.not_justified_W h hT hlam hf hc hgt

end Burnt

section Allocations

variable {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {lam : ℝ}

theorem proxy_not_justified_W {lP lT : C.Law} {v : C.State → ι → ℝ} {Rich Able : ι → Prop}
    (hP : Alloc C G lP I base v fun _ i => Rich i) (hTt : Alloc C G lT I base v fun _ i => Able i)
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lT s b)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lT ∈ C.feasible)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G lP lT s ≤
      ∑ i ∈ I, gated (Able i) (v s i) - ∑ i ∈ I, gated (Rich i) (v s i))
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G lP lT s <
      ∑ i ∈ I, gated (Able i) (v s i) - ∑ i ∈ I, gated (Rich i) (v s i)) : ¬ C.Justified lP :=
  Alloc.not_justified_of_W hP hTt hout hT hlam hf hc hgt

theorem captured_audit_not_justified_W {lK lI : C.Law} {v : C.State → ι → ℝ} {Made Missed : C.State → ι → Prop}
    (hK : Alloc C G lK I base v fun s i => Made s i) (hI : Alloc C G lI I base v fun s i => Made s i ∧ Missed s i)
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lI s b)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lI ∈ C.feasible)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G lK lI s ≤
      ∑ i ∈ I, gated (Made s i ∧ Missed s i) (v s i) - ∑ i ∈ I, gated (Made s i) (v s i))
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G lK lI s <
      ∑ i ∈ I, gated (Made s i ∧ Missed s i) (v s i) - ∑ i ∈ I, gated (Made s i) (v s i)) : ¬ C.Justified lK :=
  Alloc.not_justified_of_W hK hI hout hT hlam hf hc hgt

theorem voluntary_clearing_not_justified_W {lV lM : C.Law} {priv ext cost : C.State → ι → ℝ}
    (hV : Alloc C G lV I base (fun s i => priv s i + ext s i - cost s i) fun s i => cost s i < priv s i)
    (hM : Alloc C G lM I base (fun s i => priv s i + ext s i - cost s i)
      fun s i => 0 < priv s i + ext s i - cost s i)
    (hout : ∀ s b, b ∉ G → C.welfare lV s b ≤ C.welfare lM s b)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lM ∈ C.feasible)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G lV lM s ≤
      ∑ i ∈ I, gated (0 < priv s i + ext s i - cost s i) (priv s i + ext s i - cost s i) -
        ∑ i ∈ I, gated (cost s i < priv s i) (priv s i + ext s i - cost s i))
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G lV lM s <
      ∑ i ∈ I, gated (0 < priv s i + ext s i - cost s i) (priv s i + ext s i - cost s i) -
        ∑ i ∈ I, gated (cost s i < priv s i) (priv s i + ext s i - cost s i)) : ¬ C.Justified lV :=
  Alloc.not_justified_of_W hV hM hout hT hlam hf hc hgt

theorem blanket_mandate_not_justified_W {lB lM : C.Law} {v : C.State → ι → ℝ}
    (hB : Alloc C G lB I base v fun _ _ => True) (hM : Alloc C G lM I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lM s b)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lM ∈ C.feasible)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G lB lM s ≤
      ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated True (v s i))
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G lB lM s <
      ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated True (v s i)) : ¬ C.Justified lB :=
  Alloc.not_justified_of_W hB hM hout hT hlam hf hc hgt

end Allocations

end Lex.Migrate.SecuritiesIIW
