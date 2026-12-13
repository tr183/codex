/-
Lex.Bounded.IPII: the results of `Lex.IPII` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.IPII` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.IPII
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.IPII.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(004.59(a)) The costlier design is rejected (every chooser, given transfers within reach).** Where the beings of `G` get
`κ s` less the welfare cost of the design, two designs give the same reward (so the same works are made), and the
first has the higher cost per unit of reward, the law with the first design is not justified. -/
theorem design_not_justified [Nonempty C.State] (D : Design) {G : Finset W.Being} {l₁ l₂ : C.Law} {κ : C.State → ℝ}
    {b₁ b₂ x₁ x₂ R : ℝ} (hT : Contract.BoundedTransfers C G) (hl₂ : l₂ ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l₁ s b ≤ C.welfare l₂ s b)
    (h₁ : ∀ s, Contract.total C G l₁ s = κ s + -(D.dwl b₁ * x₁))
    (h₂ : ∀ s, Contract.total C G l₂ s = κ s + -(D.dwl b₂ * x₂))
    (hp1 : D.prof b₁ ≠ 0) (hp2 : D.prof b₂ ≠ 0) (hR : 0 < R) (e1 : D.prof b₁ * x₁ = R) (e2 : D.prof b₂ * x₂ = R)
    (hr : D.ratio b₂ < D.ratio b₁) : ¬ C.Justified l₁ :=
  Contract.BoundedTransfers.not_justified_of_total hT hl₂ hout h₁ h₂ (by linarith [(D.cheaper_iff hp2 hp1 hR e2 e1).2 hr])

end Lex.IPII.Bounded

namespace Lex.IPII.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(004.59(b)) A law that loses a valuable pair is rejected (every chooser, given transfers within reach).** Where the beings
of `G` get `κ s` under a law under which the pair is not made (a right too narrow, or hold-up) and `κ s` plus the
pair's net value under the law with a licence in the band, and the pair is worth more than its cost, the first law
is not justified. -/
theorem lost_pair_not_justified [Nonempty C.State] {G : Finset W.Being} {lL lB : C.Law} {κ : C.State → ℝ}
    {v₁ v₂ c₁ c₂ : ℝ} (hT : Contract.BoundedTransfers C G) (hlB : lB ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lL s b ≤ C.welfare lB s b)
    (hL : ∀ s, Contract.total C G lL s = κ s + 0)
    (hB : ∀ s, Contract.total C G lB s = κ s + (v₁ + v₂ - c₁ - c₂)) (hw : c₁ + c₂ < v₁ + v₂) :
    ¬ C.Justified lL :=
  Contract.BoundedTransfers.not_justified_of_total hT hlB hout hL hB (by linarith)

end Lex.IPII.Bounded

namespace Lex.IPII.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(004.59(c)) Injunctions that permit hold-up are rejected: FRAND (every chooser, given transfers within reach).** Where the
beings of `G` get `κ s` under the law that lets a holder enjoin a product designed in (the product, deterred by
`holdup_deters`, is not built) and `κ s + (V - K)` under the FRAND law (it is built), and the product is worth more
than its cost, the first law is not justified. -/
theorem frand_not_justified [Nonempty C.State] {G : Finset W.Being} {lI lF : C.Law} {κ : C.State → ℝ}
    {V K : ℝ} (hT : Contract.BoundedTransfers C G) (hlF : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lF s b)
    (hI : ∀ s, Contract.total C G lI s = κ s + 0) (hF : ∀ s, Contract.total C G lF s = κ s + (V - K))
    (hK : K < V) : ¬ C.Justified lI :=
  Contract.BoundedTransfers.not_justified_of_total hT hlF hout hI hF (by linarith)

end Lex.IPII.Bounded

namespace Lex.IPII.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(006.57) Public funding of basic research (every chooser, given transfers within reach).** Where the beings of `G` get `κ s`
without the project and `κ s + (μ V - (1 + ex) c)` with it funded from general revenue (`ex` the excess burden), and
the expected return exceeds the cost with its excess burden, the law that leaves it unfunded is not justified. -/
theorem funding_not_justified [Nonempty C.State] {G : Finset W.Being} {lU lF : C.Law} {κ : C.State → ℝ}
    {μ V c ex : ℝ} (hT : Contract.BoundedTransfers C G) (hlF : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lF s b)
    (hU : ∀ s, Contract.total C G lU s = κ s + 0) (hF : ∀ s, Contract.total C G lF s = κ s + (μ * V - (1 + ex) * c))
    (hw : (1 + ex) * c < μ * V) : ¬ C.Justified lU :=
  Contract.BoundedTransfers.not_justified_of_total hT hlF hout hU hF (by linarith)

end Lex.IPII.Bounded

namespace Lex.IPII.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(008.23) Harmonized minimum and maximum terms (every chooser, given transfers within reach).** Under the one veil (polities
have no standing of their own: `International.justified_iff_of_welfare`), where the beings of `G` get `κ s` plus the
world's welfare at the world term, every law whose world term differs from `a - c` (too short by free riding, or too
long by a polity extending beyond the least sufficient term at others' cost) is not justified. -/
theorem term_not_justified [Nonempty C.State] {G : Finset W.Being} {lX lH : C.Law} {κ : C.State → ℝ}
    {a c X : ℝ} (hT : Contract.BoundedTransfers C G) (hlH : lH ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lH s b)
    (hlX : ∀ s, Contract.total C G lX s = κ s + worldWelfare a c X)
    (hlH' : ∀ s, Contract.total C G lH s = κ s + worldWelfare a c (a - c)) (hne : X ≠ a - c) :
    ¬ C.Justified lX := by
  have h := world_term_unique a c X
  exact Contract.BoundedTransfers.not_justified_of_total hT hlH hout hlX hlH' (lt_of_le_of_ne h.1 fun he => hne (h.2.1 he))

end Lex.IPII.Bounded

