import Lex.Clauses.Qual.FeaturesMarket
import Lex.Employment
import Lex.Associations
import Lex.SettledFamilies
import Lex.MarketFailures

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

def M66_3 (GN GS : ℝ) : Prop := GN ≤ GS

theorem M66_3_iff {v : ℝ → ℝ} {n GN GS g : ℝ} (hn : 1 < n) (hv : StrictMono v)
    (hc : ConcaveOn ℝ Set.univ v) (hg : 0 < g) (hN : ∀ x, GN - g ≤ x → v x - x ≤ v GN - GN)
    (hGN : 0 ≤ GN) (hS : ∀ x, 0 ≤ x → n * v x - x ≤ n * v GS - GS) : M66_3 GN GS ↔ True :=
  iff_true_intro (MarketFailures.publicGood_underprovision hn hv hc hg hN hGN hS)

section Votes

variable {V : Type*} [Fintype V] [DecidableEq V]

def M66_4 (w : V → ℝ) (E : Finset V) (μ : Finset V → ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ f : Majority.Decision V, Majority.veilValue w μ φ f ≤ Majority.veilValue w μ φ (Majority.majorityOn w E)

theorem M66_4_iff {w : V → ℝ} (E : Finset V) (hE : ∀ v, v ∉ E → w v = 0) {μ : Finset V → ℝ}
    (hμ : ∀ S, 0 ≤ μ S) {φ : ℝ → ℝ} (hφ : Monotone φ) : M66_4 w E μ φ ↔ True :=
  iff_true_intro fun f => Associations.votes_by_stake_best E hE hμ hφ f

def M135_1 (E : Finset V) (μ : Finset V → ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ f : Majority.Decision V,
    Majority.veilValue (fun v => if v ∈ E then (1 : ℝ) else 0) μ φ f ≤
      Majority.veilValue (fun v => if v ∈ E then (1 : ℝ) else 0) μ φ
        (Majority.majorityOn (fun v => if v ∈ E then (1 : ℝ) else 0) E)

theorem M135_1_iff (E : Finset V) {μ : Finset V → ℝ} (hμ : ∀ S, 0 ≤ μ S) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    M135_1 E μ φ ↔ True :=
  iff_true_intro fun f => Associations.votes_by_stake_best E (fun v hv => by simp [hv]) hμ hφ f

end Votes

section Contracts

variable {W : World} {C : Contract W}

def M66_6c (lM : C.Law) : Prop := Void lM

theorem M66_6c_iff {lM lF : C.Law} {u : W.Being} (hF : lF ∈ C.feasible)
    (hle : ∀ s b, C.welfare lM s b ≤ C.welfare lF s b) (hlt : ∃ s, C.welfare lM s u < C.welfare lF s u) :
    M66_6c lM ↔ True :=
  iff_true_intro (Associations.closedShop_not_justified hF hle hlt)

def M66_6f (I : Institutions C) (t : ℝ) (lF : C.Law) : Prop := KeptAlone I t lF

theorem M66_6f_iff {I : Institutions C} {t : ℝ} {lK lF : C.Law} {b : W.Being} {x : W.Liberty}
    (hJ : {l | C.Justified l} = {lK, lF}) (hx : ¬ C.free lK b x) (hlift : I.lift lK b x = lF)
    (hfeas : lF ∈ C.feasible) (hu : ∀ᶠ T in atTop, C.value T id lK ≤ C.value T id lF)
    (hF : WeighedFreedomStrict C I.competent I.lift lF)
    (h1 : ¬ (VeiledProtects C lK ∧ ¬ VeiledProtects C lF)) : M66_6f I t lF ↔ True :=
  iff_true_intro ((SettledFamilies.freedom_settles hJ hx hlift hfeas hu hF).2 h1)

def M66_6s (I : Institutions C) (t : ℝ) (lE : C.Law) : Prop := KeptAlone I t lE

theorem M66_6s_iff {I : Institutions C} {t : ℝ} {lE lU : C.Law}
    (h3 : stepChecks C I {l | C.Justified l} = {lE, lU}) (hE : EqualRightsAmong C (Alike C lE) lE)
    (hU : ¬ EqualRightsAmong C (Alike C lU) lU) : M66_6s I t lE ↔ True :=
  iff_true_intro (SettledFamilies.rights_settles h3 hE hU)

def M67_4 (I : Institutions C) (t : ℝ) (lI : C.Law) : Prop := KeptAlone I t lI

theorem M67_4_iff {I : Institutions C} {t : ℝ} {lI lP : C.Law} {a : C.Act}
    (h2 : stepFreedom C I {l | C.Justified l} = {lI, lP}) (hI : Independent I lI) (ha : C.coercive a)
    (hU : ∀ o o', o ∈ C.needs lP a → o' ∈ C.needs lP a → I.toControl.Same (I.holder o) (I.holder o')) :
    M67_4 I t lI ↔ True :=
  iff_true_intro (SettledFamilies.checks_settles h2 hI (SettledFamilies.not_checkedC_of_common_control ha hU))

def M68_2 (lS : C.Law) : Prop := Void lS

theorem M68_2_iff [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lS lD : C.Law} {X ι : Type*} {E : Finset ι} {cs π : ι → X → ℝ} {H x0 : ℝ} {xbar : X} {xo : ι → X}
    (hS : SharesGain C G lS lD)
    (hSs : Surplus C G k0 lS (x0 - ∑ i ∈ E, (cs i xbar + π i xbar * H)))
    (hDs : Surplus C G k0 lD (x0 - ∑ i ∈ E, (cs i (xo i) + π i (xo i) * H)))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lD s b)
    (heff : ∑ i ∈ E, (cs i (xo i) + π i (xo i) * H) < ∑ i ∈ E, (cs i xbar + π i xbar * H)) :
    M68_2 lS ↔ True :=
  iff_true_intro (Employment.standard_not_justified_of_sharesGain hS hSs hDs hout heff)

def M69_1 (lX : C.Law) : Prop := Void lX

theorem M69_1_iff (D : Disapproval C) {lX lF : C.Law} {b : W.Being} (hF : lF ∈ C.feasible)
    (honly : D.Only lX lF b) (hb : ∀ s, C.welfare lX s b ≤ C.welfare lF s b)
    (hgain : ∃ s, C.welfare lX s b < C.welfare lF s b) : M69_1 lX ↔ True :=
  iff_true_intro (Employment.exclusion_not_justified D hF honly hb hgain)

end Contracts

end Market
end Qual
end Clauses
end Lex
