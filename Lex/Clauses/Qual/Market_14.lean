import Lex.Clauses.Qual.FeaturesMarket
import Lex.Finance
import Lex.PremiseBreakpointsII
import Lex.CoreInstances
import Lex.VeilRanked
import Lex.Corporations
import Lex.SettledFamilies

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

section M22

variable {W : World} {C : Contract W} {G : Finset W.Being} {imp : C.State → W.Being → Prop} {π : ℝ}

def M22_1 (la : C.Law) : Prop := Void la

theorem M22_1_iff (hLS : Finance.LiquidityShocks C G imp π) {la lb : C.Law} {u : ℝ → ℝ} {R c₁ c₂ : ℝ}
    (ha : Finance.Pays C la G imp (u 1) (u R)) (hb : Finance.Pays C lb G imp (u c₁) (u c₂))
    (hout : ∀ s b, b ∉ G → C.welfare lb s b = C.welfare la s b) (hu : Monotone u)
    (h1 : 1 ≤ c₁) (h12 : c₁ ≤ c₂) (h2 : c₂ ≤ R)
    (hgain : π * u 1 + (1 - π) * u R < π * u c₁ + (1 - π) * u c₂) (hG : G.Nonempty) (s₀ : C.State)
    (hlb : lb ∈ C.feasible) : M22_1 la ↔ True :=
  iff_true_intro (Finance.autarky_not_justified hLS ha hb hout hu h1 h12 h2 hgain hG s₀ hlb)

variable {run : C.State → Prop} {banker : W.Being} {safe risky : C.Action} {base : W.Being → ℝ} {u : ℝ → ℝ}
  {c₁ c₂ Rs m θ Rh kG kK : ℝ} {μ : C.State → ℝ} {lu lG lK : C.Law}

def M22_3 (lG : C.Law) : Prop := Void lG

theorem M22_3_iff (hB : Finance.BankSystem C G imp run banker safe risky base u c₁ c₂ Rs m lu lG lK)
    (hI : Finance.BankIncentives C banker safe risky θ Rh Rs kG kK μ lu lG lK) (hb : W.actor banker) (hθ : θ < 1)
    (hkG : kG < Finance.kStar θ Rh Rs) (hkK : Finance.kStar θ Rh Rs < kK) (hm : m < Rs)
    (hgood : ∃ s, C.selfish s banker ∧ ¬ C.bad s banker) (hG : G.Nonempty) (hlK : lK ∈ C.feasible) :
    M22_3 lG ↔ True :=
  iff_true_intro (Finance.guarantee_alone_not_justified hB hI hb hθ hkG hkK hm hgood hG hlK)

end M22

section M23

def M23_2 (E : ℝ → ℝ) (γ ks : ℝ) : Prop :=
  ∀ k, ks < k → PremiseBreakpointsII.capCost E γ ks ≤ PremiseBreakpointsII.capCost E γ k

theorem M23_2_iff {E : ℝ → ℝ} {γ ks : ℝ} (hE : ∀ k, ks ≤ k → E k = 0) : M23_2 E γ ks ↔ 0 ≤ γ := by
  unfold M23_2 PremiseBreakpointsII.capCost
  constructor
  · intro h
    have := h (ks + 1) (by linarith)
    rw [hE ks le_rfl, hE (ks + 1) (by linarith)] at this
    linarith
  · intro hγ k hk
    rw [hE ks le_rfl, hE k hk.le]
    nlinarith

theorem M23_2_strict {E : ℝ → ℝ} {γ ks k : ℝ} (hE : ∀ k, ks ≤ k → E k = 0) (hγ : 0 < γ) (hk : ks < k) :
    PremiseBreakpointsII.capCost E γ ks < PremiseBreakpointsII.capCost E γ k :=
  PremiseBreakpointsII.costly_equity_point hE hγ hk

end M23

section M24

open Classical

variable {W : World} {C : Contract W} {G : Finset W.Being} {lK lS : C.Law} {sup : W.Being} {κ Δ : ℝ}
  {caught : C.State → Prop}

def M24_2 (lK lS : C.Law) : Prop := ¬ C.Superior lS lK ∧ ¬ C.Superior lK lS

theorem M24_2_iff (h : Finance.Supervision C G lK lS sup κ Δ caught) (hκ : 0 < κ)
    (hgain : κ * mass C < (∑ s ∈ C.states with caught s, C.prob s) * Δ) (hG : G.Nonempty)
    {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G) (hmiss : ¬ caught s₀)
    (hworst : ∀ s b, b ∈ G → C.welfare lK s₀ b₀ ≤ C.welfare lK s b) : M24_2 lK lS ↔ True :=
  iff_true_intro (h.open_choice hκ hgain hG hb₀ hmiss hworst)

end M24

section M26

open Classical

variable {W : World} {C : Contract W}

def M26_1 (lU lE : C.Law) : Prop := C.Superior lE lU ∧ Void lU

theorem M26_1_iff {G : Finset W.Being} {lU lE : C.Law} {fail : C.State → Prop} {g gE lam : ℝ}
    {K xU xE E : ℕ → ℝ} {n : ℕ} {ℓ : ℝ}
    (hU : ∀ s b, b ∈ G → C.welfare lU s b = g - (if fail s then lam * CoreInstances.failed K xU n else 0))
    (hEl : ∀ s b, b ∈ G → C.welfare lE s b = gE - (if fail s then lam * CoreInstances.failed K xE n else 0))
    (hout : ∀ s b, b ∉ G → C.welfare lE s b = C.welfare lU s b) (hspr : ∀ i, K (i + 1) < xU i)
    (hℓ : ℓ ≤ 1) (hK : ∀ i, 0 ≤ K (i + 1)) (hE : ∀ i, E i ≤ ℓ * K (i + 1)) (hx : ∀ i, xE i ≤ E i)
    (hlam : 0 ≤ lam) (hgE : gE ≤ g) (hcost : g - gE ≤ lam * n)
    (hmean : Contract.mass C * (g - gE) < (∑ s ∈ C.states with fail s, C.prob s) * (lam * n))
    (hG : G.Nonempty) (hlE : lE ∈ C.feasible) : M26_1 lU lE ↔ True :=
  iff_true_intro (VeilRanked.superior_of_large_exposure hU hEl hout hspr hℓ hK hE hx hlam hgE hcost hmean hG hlE)

def M26_4 {σ : Type*} (S : Finset σ) (π : σ → ℝ) (v k : ℝ) (sf : σ → ℝ) : Prop :=
  lot S π (fun z => min z v) (fun s => v + k - sf s) < lot S π (fun z => min z v) (fun _ => v)

theorem M26_4_iff {σ : Type*} {S : Finset σ} {π : σ → ℝ} (hπ : ∀ s ∈ S, 0 ≤ π s) {v k : ℝ} {sf : σ → ℝ}
    (hs : ∃ s ∈ S, 0 < π s ∧ k < sf s) : M26_4 S π v k sf ↔ True :=
  iff_true_intro (Corporations.undiversified_creditor_worse hπ hs)

def M26_5 (I : Institutions C) (t : ℝ) (lA : C.Law) : Prop := KeptAlone I t lA

theorem M26_5_iff {I : Institutions C} {t : ℝ} {lA lR : C.Law} {a : C.Act}
    (h2 : stepFreedom C I {l | C.Justified l} = {lA, lR}) (hA : Independent I lA) (ha : C.coercive a)
    (hR : ∀ o o', o ∈ C.needs lR a → o' ∈ C.needs lR a → I.toControl.Same (I.holder o) (I.holder o')) :
    M26_5 I t lA ↔ True :=
  iff_true_intro (SettledFamilies.checks_settle_unilateral h2 hA ha hR)

end M26

end Market
end Qual
end Clauses
end Lex
