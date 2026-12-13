/-
Lex.Bounded.Intermediaries: the results of `Lex.Intermediaries` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Intermediaries` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Intermediaries
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.Intermediaries.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Immunity is not justified where notice is worth its cost** (004.91; every chooser, given transfers within reach). Over `n`
items, the law of immunity (worth `x + n immW`) is beaten by notice and takedown (worth `x + n ntW`) wherever
`(1 − q) v φ (1 − κ) + c < q H ν`. Full immunity for hosts is not the veil's. -/
theorem immunity_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lI lN : C.Law}
    {x n q v H ν φ κ c : ℝ} (hT : Contract.BoundedTransfers C G) (hN : lN ∈ C.feasible)
    (hI : Contract.Surplus C G k0 lI (x + n * immW q v H))
    (hNS : Contract.Surplus C G k0 lN (x + n * ntW q v H ν φ κ c))
    (hout : ∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lN s b) (hn : 0 < n)
    (hlt : (1 - q) * v * φ * (1 - κ) + c < q * H * ν) : ¬ C.Justified lI :=
  Contract.BoundedTransfers.not_justified_of_per_item hT hN hI hNS hout hn ((nt_beats_immunity_iff _ _ _ _ _ _ _).2 hlt)

end Lex.Intermediaries.Bounded

namespace Lex.Intermediaries.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Notice and takedown is not justified where it costs more than it removes** (004.91; every chooser, given
transfers): the converse, so neither regime is the veil's everywhere. -/
theorem nt_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lI lN : C.Law}
    {x n q v H ν φ κ c : ℝ} (hT : Contract.BoundedTransfers C G) (hI : lI ∈ C.feasible)
    (hNS : Contract.Surplus C G k0 lN (x + n * ntW q v H ν φ κ c))
    (hIS : Contract.Surplus C G k0 lI (x + n * immW q v H))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lI s b) (hn : 0 < n)
    (hlt : q * H * ν < (1 - q) * v * φ * (1 - κ) + c) : ¬ C.Justified lN := by
  refine Contract.BoundedTransfers.not_justified_of_per_item hT hI hNS hIS hout hn ?_
  have h := nt_sub_imm q v H ν φ κ c
  linarith

end Lex.Intermediaries.Bounded

namespace Lex.Intermediaries.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Strict liability is not justified in the collateral band** (004.91; every chooser, given transfers within reach): where the
host's share is below the expected liability and the item is worth more than its expected harm, the law of strict
liability is beaten by any feasible law that carries the item (immunity, or notice where nobody notifies). -/
theorem strict_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lS lI : C.Law}
    {x n α q v H : ℝ} (hT : Contract.BoundedTransfers C G) (hI : lI ∈ C.feasible)
    (hSS : Contract.Surplus C G k0 lS (x + n * strictW α q v H))
    (hIS : Contract.Surplus C G k0 lI (x + n * immW q v H))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lI s b) (hn : 0 < n)
    (h1 : α * ((1 - q) * v) < q * H) (h2 : q * H < (1 - q) * v) : ¬ C.Justified lS :=
  Contract.BoundedTransfers.not_justified_of_per_item hT hI hSS hIS hout hn (collateral_censorship h1 h2)

end Lex.Intermediaries.Bounded

namespace Lex.Intermediaries.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Must-carry is not justified where freedom to moderate, or interoperability, loses less** (006.70; every chooser,
given transfers within reach). Against the intuitive absolute of a duty to carry every lawful item. -/
theorem mustcarry_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lMC lF : C.Law}
    {x u L : ℝ} (hT : Contract.BoundedTransfers C G) (hF : lF ∈ C.feasible)
    (hMC : Contract.Surplus C G k0 lMC (x - u)) (hFS : Contract.Surplus C G k0 lF (x - L))
    (hout : ∀ s b, b ∉ G → C.welfare lMC s b ≤ C.welfare lF s b) (hlt : L < u) : ¬ C.Justified lMC :=
  Contract.BoundedTransfers.not_justified_of_loss hT hF hMC hFS hout hlt

end Lex.Intermediaries.Bounded

namespace Lex.Intermediaries.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Unchecked freedom to moderate is not justified where the removed speaker loses more than carrying costs and
nothing cheaper is feasible** (006.70; every chooser, given transfers within reach). Against the intuitive absolute of a platform's
unlimited right to remove: a dominant platform without interoperable rivals may be ordered to carry. -/
theorem moderation_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lF lMC : C.Law}
    {x u L : ℝ} (hT : Contract.BoundedTransfers C G) (hMCf : lMC ∈ C.feasible)
    (hFS : Contract.Surplus C G k0 lF (x - L)) (hMC : Contract.Surplus C G k0 lMC (x - u))
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lMC s b) (hlt : u < L) : ¬ C.Justified lF :=
  Contract.BoundedTransfers.not_justified_of_loss hT hMCf hFS hMC hout hlt

end Lex.Intermediaries.Bounded

namespace Lex.Intermediaries.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A lottery or beauty contest is not justified where the auction loses less** (006.71; every chooser, given
transfers): the band's value under the lottery is the bidders' mean (`lottery_lt_max`), less any resale loss; under
the auction it is the highest value less the auction's cost `e`. Where `e` is below the gap, the lottery is not the
veil's. -/
theorem lottery_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lL lA : C.Law}
    {x mean vmax e : ℝ} (hT : Contract.BoundedTransfers C G) (hA : lA ∈ C.feasible)
    (hLS : Contract.Surplus C G k0 lL (x + mean)) (hAS : Contract.Surplus C G k0 lA (x + (vmax - e)))
    (hout : ∀ s b, b ∉ G → C.welfare lL s b ≤ C.welfare lA s b) (hlt : e < vmax - mean) : ¬ C.Justified lL :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hA hLS hAS hout (by linarith)

end Lex.Intermediaries.Bounded

namespace Lex.Intermediaries.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Blocking is not justified where non-discrimination costs less than the users' loss** (006.71; every chooser,
given transfers within reach). The margin moved to the network is a transfer; the subscribers' loss `Δ` per blocked use is not. -/
theorem blocking_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lB lN : C.Law}
    {x Δ e : ℝ} (hT : Contract.BoundedTransfers C G) (hN : lN ∈ C.feasible)
    (hB : Contract.Surplus C G k0 lB (x - Δ)) (hNS : Contract.Surplus C G k0 lN (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lN s b) (hlt : e < Δ) : ¬ C.Justified lB :=
  Contract.BoundedTransfers.not_justified_of_loss hT hN hB hNS hout hlt

end Lex.Intermediaries.Bounded

namespace Lex.Intermediaries.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A ban on all priority is not justified where priority with a floor costs less than it saves** (006.71; every
chooser, given transfers within reach). Against the intuitive absolute "every packet alike". Under the ban, `n` contentions cost
`fifoCost` each; with priority classes open to all and a floor on basic access (enforced at the cost `e`),
`prioCost` each. -/
theorem priority_ban_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lBan lP : C.Law}
    {x n c₁ c₂ e : ℝ} (hT : Contract.BoundedTransfers C G) (hP : lP ∈ C.feasible)
    (hBan : Contract.Surplus C G k0 lBan (x - n * fifoCost c₁ c₂))
    (hPS : Contract.Surplus C G k0 lP (x - (n * prioCost c₁ c₂ + e)))
    (hout : ∀ s b, b ∉ G → C.welfare lBan s b ≤ C.welfare lP s b) (hlt : e < n * ((c₁ - c₂) / 2)) :
    ¬ C.Justified lBan := by
  refine Contract.BoundedTransfers.not_justified_of_loss hT hP hBan hPS hout ?_
  have := priority_saves c₁ c₂
  have e2 : n * fifoCost c₁ c₂ = n * prioCost c₁ c₂ + n * ((c₁ - c₂) / 2) := by rw [← this]; ring
  linarith

end Lex.Intermediaries.Bounded

namespace Lex.Intermediaries.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Priority without a floor is not justified where the degradation it invites costs more than priority saves**
(006.71; every chooser, given transfers within reach): the alternative absolute, "any priority the network sells", is rejected too. -/
theorem priority_without_floor_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lU lBan : C.Law} {x n c₁ c₂ D : ℝ} (hT : Contract.BoundedTransfers C G) (hBanf : lBan ∈ C.feasible)
    (hU : Contract.Surplus C G k0 lU (x - (n * prioCost c₁ c₂ + D)))
    (hBan : Contract.Surplus C G k0 lBan (x - n * fifoCost c₁ c₂))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lBan s b) (hlt : n * ((c₁ - c₂) / 2) < D) :
    ¬ C.Justified lU := by
  refine Contract.BoundedTransfers.not_justified_of_loss hT hBanf hU hBan hout ?_
  have := priority_saves c₁ c₂
  have e2 : n * fifoCost c₁ c₂ = n * prioCost c₁ c₂ + n * ((c₁ - c₂) / 2) := by rw [← this]; ring
  linarith

end Lex.Intermediaries.Bounded

