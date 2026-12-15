import Lex.NydMxiMarkets
import Lex.Migrate.MarketGapsIIW

namespace Lex.Migrate.NydMxiMarketsW

open Contract Lex.NydMxiMarkets

variable {W : World} {C : Contract W} {G : Finset W.Being}

theorem split_of_max_reach {X : Type*} (law : X → C.Law) (f : X → ℝ) (κ : C.State → ℝ)
    (htot : ∀ x s, total C G (law x) s = f x + κ s) (hG : G.Nonempty) {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) {xs : X} (hf : law xs ∈ C.feasible)
    (heq : ∀ s, ∀ b ∈ G, C.welfare (law xs) s b = (f xs + κ s) / G.card)
    (hbound : ∀ l' ∈ C.feasible, ∀ s, total C G l' s ≤ f xs + κ s)
    (hout : ∀ l' ∈ C.feasible, ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare (law xs) s b) :
    C.Justified (law xs) :=
  MarketGapsIIW.equal_split_of_largest_reach hG hch hf (fun s b hb => by rw [heq s b hb, htot])
    (fun l' hl' s => by rw [htot]; exact hbound l' hl' s) hout

theorem efficient_split_reach (X : ExternalityMPG C G) (hG : G.Nonempty) {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) {qs ts : ℝ} (hts : X.resp ts = qs) (hf : X.law ts ∈ C.feasible)
    (heq : ∀ s, ∀ b ∈ G, C.welfare (X.law ts) s b = (X.S qs + X.κ s) / G.card)
    (hbound : ∀ l' ∈ C.feasible, ∀ s, total C G l' s ≤ X.S qs + X.κ s)
    (hout : ∀ l' ∈ C.feasible, ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare (X.law ts) s b) :
    C.Justified (X.law ts) :=
  split_of_max_reach X.law (fun t => X.S (X.resp t)) X.κ X.total_eq hG hch hf
    (fun s b hb => by rw [heq s b hb, hts]) (fun l' hl' s => by rw [hts]; exact hbound l' hl' s) hout

theorem best_package_reach {T : Type*} (law : Finset T → C.Law) (B : Finset T → ℝ) (c : T → ℝ) (θ : ℝ)
    (κ : C.State → ℝ) (htot : ∀ P s, total C G (law P) s = net B c θ P + κ s) (hG : G.Nonempty) {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) {Ps : Finset T} (hf : law Ps ∈ C.feasible)
    (heq : ∀ s, ∀ b ∈ G, C.welfare (law Ps) s b = (net B c θ Ps + κ s) / G.card)
    (hbound : ∀ l' ∈ C.feasible, ∀ s, total C G l' s ≤ net B c θ Ps + κ s)
    (hout : ∀ l' ∈ C.feasible, ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare (law Ps) s b) :
    C.Justified (law Ps) :=
  split_of_max_reach law (net B c θ) κ htot hG hch hf heq hbound hout

end Lex.Migrate.NydMxiMarketsW
