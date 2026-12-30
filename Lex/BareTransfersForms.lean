import Lex.BareTransfersTool
import Lex.CostlyTransfers
import Lex.General.CostlyCover
import Lex.Migrate.AxiomsW
import Lex.Migrate.PremisesW

namespace Lex.BareTransfers

open Finset Lex.Contract

theorem Alloc.not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ} {ι : Type*} {I : Finset ι}
    {base : C.State → ℝ} {v : C.State → ι → ℝ} {goX : C.State → ι → Prop} {lX lE : C.Law}
    (hX : C.Alloc G lX I base v goX) (hE : C.Alloc G lE I base v fun s i ↦ 0 < v s i)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) (hP : Repaid C G lam lX lE)

    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (0 < v s i) (v s i)
      - ∑ i ∈ I, gated (goX s i) (v s i))
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lX lE s < ∑ i ∈ I, gated (0 < v s i) (v s i)
      - ∑ i ∈ I, gated (goX s i) (v s i))
    : ¬C.Justified lX :=
  bare% Migrate.AxiomsW.Alloc.not_justified_W

theorem Costlier.not_justified {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}
    {κ : C.State → ℝ} (h : C.Costlier G l l' κ) (hP : Repaid C G lam l l')
    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G l l' s ≤ κ s)
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G l l' s < κ s) : ¬C.Justified l :=
  bare% Migrate.AxiomsW.Costlier.not_justified_W

theorem JointCost.not_justified {W : World} {C : Contract W} {l l' : C.Law} {lam : ℝ} [DecidableEq W.Being]
    {x y : W.Being} {κ c c' : C.State → ℝ} (h : C.JointCost x y l l' κ c c') (hxy : x ≠ y)
    (hP : Repaid C {x, y} lam l l')
    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf {x, y} l l' s ≤ c s - c' s)
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf {x, y} l l' s < c s - c' s) : ¬C.Justified l :=
  bare% Migrate.AxiomsW.JointCost.not_justified_W

theorem JointCost.not_justified_costly {W : World} {C : Contract W} {l l' : C.Law} {lam : ℝ} [DecidableEq W.Being]
    {x y : W.Being} {κ c c' : C.State → ℝ} (h : C.JointCost x y l l' κ c c') (hxy : x ≠ y)
    (hP : Repaid C {x, y} lam l l')
    (hcover : ∀ (s : C.State), (lam - 1) * C.lossOf {x, y} l l' s ≤ c s - c' s)
    (hgt : ∃ s, (lam - 1) * C.lossOf {x, y} l l' s < c s - c' s) : ¬C.Justified l :=
  bare% Contract.JointCost.not_justified_costly

theorem JointCost.not_justified_of_mean {W : World} {C : Contract W} {l l' : C.Law} [DecidableEq W.Being]
    {x y : W.Being} {κ c c' : C.State → ℝ} (h : C.JointCost x y l l' κ c c') {p : W.Being → ℝ}
    (hP : PaidSure C {x, y} l' p) (hmean : ∀ b ∈ ({x, y} : Finset W.Being), ∑ s ∈ C.states, C.prob s
      * C.welfare l s b ≤ C.mass * p b)
    {s₁ s₂ : C.State} (hrisk : C.welfare l s₁ x ≠ C.welfare l s₂ x) : ¬C.Justified l :=
  bare% Migrate.AxiomsW.JointCost.not_justified_of_mean_W

theorem Selects.not_justified {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}
    {ι : Type*} {I : Finset ι} {w v : ι → ℝ} {κ : C.State → ℝ} {d : ι → Bool} (h : C.Selects G I w v κ l d)
    (h' : C.Selects G I w v κ l' (Selection.best v))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) (hP : Repaid C G lam l l')
    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G l l' s ≤ Selection.gain I w v (Selection.best v)
      - Selection.gain I w v d)
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G l l' s < Selection.gain I w v (Selection.best v)
      - Selection.gain I w v d)
    : ¬C.Justified l :=
  bare% Migrate.AxiomsW.Selects.not_justified_W

theorem Sorting.all_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ} {ι : Type*}
    {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {ok : C.State → ι → Prop} {lX lE : C.Law}
    (hX : C.Alloc G lX I base v fun _ _ ↦ True) (hE : C.Alloc G lE I base v ok)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) (hP : Repaid C G lam lX lE)

    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (ok s i) (v s i)
      - ∑ i ∈ I, gated True (v s i))
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lX lE s < ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated True (v s i))
    : ¬C.Justified lX :=
  bare% Migrate.AxiomsW.Sorting.all_not_justified_W

theorem Sorting.none_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ} {ι : Type*}
    {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {ok : C.State → ι → Prop} {lX lE : C.Law}
    (hX : C.Alloc G lX I base v fun _ _ ↦ False) (hE : C.Alloc G lE I base v ok)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) (hP : Repaid C G lam lX lE)

    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (ok s i) (v s i)
      - ∑ i ∈ I, gated False (v s i))
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lX lE s < ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated False (v s i))
    : ¬C.Justified lX :=
  bare% Migrate.AxiomsW.Sorting.none_not_justified_W

theorem Sorting.not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ} {ι : Type*}
    {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {goX ok : C.State → ι → Prop} {lX lE : C.Law}
    (hX : C.Alloc G lX I base v goX) (hE : C.Alloc G lE I base v ok)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) (hP : Repaid C G lam lX lE)

    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (ok s i) (v s i)
      - ∑ i ∈ I, gated (goX s i) (v s i))
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lX lE s < ∑ i ∈ I, gated (ok s i) (v s i)
      - ∑ i ∈ I, gated (goX s i) (v s i))
    : ¬C.Justified lX :=
  bare% Migrate.AxiomsW.Sorting.not_justified_W

theorem Waste.not_justified {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}
    (h : C.Waste G l l') (hP : Repaid C G lam l l')
    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G l l' s ≤ C.total G l' s - C.total G l s)
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G l l' s < C.total G l' s - C.total G l s) : ¬C.Justified l :=
  bare% Migrate.AxiomsW.Waste.not_justified_W

theorem Waste.not_justified_costly {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}
    (h : C.Waste G l l') (hP : Repaid C G lam l l')
    (hcover : ∀ (s : C.State), (lam - 1) * C.lossOf G l l' s ≤ C.total G l' s - C.total G l s)
    (hgt : ∃ s, (lam - 1) * C.lossOf G l l' s < C.total G l' s - C.total G l s) : ¬C.Justified l :=
  bare% Contract.Waste.not_justified_costly

theorem costlier_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}
    [Nonempty C.State] {κ : C.State → ℝ} {x y L : ℝ} (hP : Repaid C G lam l l')
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ (s : C.State), C.total G l s = κ s - x) (hlc : ∀ (s : C.State), C.total G l' s = κ s - y)
    (hL : ∀ (s : C.State), C.lossOf G l l' s ≤ L) (hc : Migrate.AxiomsW.CoverW lam L (x - y)) : ¬C.Justified l :=
  bare% Migrate.AxiomsW.costlier_not_justified_W

theorem not_justified_of_per_item {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}
    [Nonempty C.State] {k0 : C.State → ℝ} {x n w w' L : ℝ} (hP : Repaid C G lam l l')
    (hl : C.Surplus G k0 l (x + n * w)) (hlS : C.Surplus G k0 l' (x + n * w'))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hL : ∀ (s : C.State), C.lossOf G l l' s ≤ L) (hc : Migrate.AxiomsW.CoverW lam L (n * (w' - w)))
    : ¬C.Justified l :=
  bare% Migrate.AxiomsW.Transfers.not_justified_of_per_item_W

theorem not_justified_of_redistribution {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}
    (hP : Repaid C G lam l l') (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G l l' s ≤ C.total G l' s - C.total G l s)
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G l l' s < C.total G l' s - C.total G l s) : ¬C.Justified l :=
  bare% Migrate.PremisesW.not_justified_of_redistribution_W

theorem not_justified_of_risk {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) {c : W.Being → ℝ} (hP : PaidSure C G l' c)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ C.mass * c b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    {s₁ s₂ : C.State} (hrisk : C.welfare l s₁ b₀ ≠ C.welfare l s₂ b₀) : ¬C.Justified l :=
  bare% Migrate.AxiomsW.not_justified_of_risk_W

theorem not_justified_of_sure {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) {c : W.Being → ℝ} (hP : PaidSure C G l' c)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ C.mass * c b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hstrict : ∑ s ∈ C.states, C.prob s * C.welfare l s b₀ < C.mass * c b₀) : ¬C.Justified l :=
  bare% Migrate.PremisesW.not_justified_of_sure_W

theorem not_justified_of_surplus {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}
    [Nonempty C.State] {k0 : C.State → ℝ} {x y L : ℝ} (hP : Repaid C G lam l l')
    (hx : C.Surplus G k0 l x) (hy : C.Surplus G k0 l' y)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hL : ∀ (s : C.State), C.lossOf G l l' s ≤ L) (hc : Migrate.AxiomsW.CoverW lam L (y - x)) : ¬C.Justified l :=
  bare% Migrate.AxiomsW.Transfers.not_justified_of_surplus_W

theorem not_justified_of_surplus_R {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}
    [Nonempty C.State] {κ : C.State → ℝ} {x y L : ℝ} (hP : Repaid C G lam l l')
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ (s : C.State), C.total G l s = κ s + x) (hl'' : ∀ (s : C.State), C.total G l' s = κ s + y)
    (hL : ∀ (s : C.State), C.lossOf G l l' s ≤ L) (hc : Migrate.AxiomsW.CoverW lam L (y - x)) : ¬C.Justified l :=
  bare% Migrate.PremisesW.not_justified_of_surplus_R_W

theorem not_justified_of_total {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}
    [Nonempty C.State] {κ : C.State → ℝ} {x y L : ℝ} (hP : Repaid C G lam l l')
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ (s : C.State), C.total G l s = κ s + x) (hl'' : ∀ (s : C.State), C.total G l' s = κ s + y)
    (hL : ∀ (s : C.State), C.lossOf G l l' s ≤ L) (hc : Migrate.AxiomsW.CoverW lam L (y - x)) : ¬C.Justified l :=
  bare% Migrate.AxiomsW.Transfers.not_justified_of_total_W

theorem not_justified_of_total_costly {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}
    [Nonempty C.State] {κ : C.State → ℝ} {x y M : ℝ} (hP : Repaid C G lam l l') (hlam : 1 ≤ lam)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ (s : C.State), C.total G l s = κ s + x) (hl'' : ∀ (s : C.State), C.total G l' s = κ s + y)
    (hM : ∀ (s : C.State), C.lossOf G l l' s ≤ M) (hxy : (lam - 1) * M < y - x) : ¬C.Justified l :=
  bare% Contract.not_justified_of_total_costly

theorem not_justified_pair {W : World} {C : Contract W} {l l' : C.Law} {lam : ℝ} [DecidableEq W.Being] {x y : W.Being}
    {Δ L : C.State → ℝ} (hxy : x ≠ y) (hP : Repaid C {x, y} lam l l')
    (hrest : ∀ (s : C.State) (b : W.Being), b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hΔ : ∀ (s : C.State), C.welfare l' s x + C.welfare l' s y - (C.welfare l s x + C.welfare l s y) = Δ s)
    (hL : ∀ (s : C.State), C.lossOf {x, y} l l' s ≤ L s) (hcov : ∀ (s : C.State), max (lam - 1) 0 * L s ≤ Δ s)
    (hgt : ∃ s, max (lam - 1) 0 * L s < Δ s) : ¬C.Justified l :=
  bare% General.CostlyCover.not_justified_pair

end Lex.BareTransfers
