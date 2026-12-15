import Lex.Clauses.Qual.FeaturesMarket
import Lex.Property
import Lex.PropertyII
import Lex.Intermediaries
import Lex.Environment
import Lex.CostBenefit
import Lex.Transitions

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

variable {W : World} {C : Contract W}

def M13_1 (lo lq : C.Law) : Prop := C.Superior lq lo ∧ Void lo

theorem M13_1_iff {G : Finset W.Being} {lo lq : C.Law} {A : ℝ → ℝ} {c Xs d : ℝ} {e : W.Being → ℝ}
    {κ : C.State → W.Being → ℝ} (hC : Property.Commons C G lo lq A c Xs d e κ) (hq : lq ∈ C.feasible) :
    M13_1 lo lq ↔ True :=
  iff_true_intro ⟨Property.quotas_superior hC, Property.openAccess_not_justified hC hq⟩

def M84_1v (lU : C.Law) : Prop := Void lU

theorem M84_1v_iff [Nonempty C.State] {G : Finset W.Being} {lU lV : C.Law} {n : ℕ}
    {a1 a2 h1 h2 t : ℝ} (hV : lV ∈ C.feasible) (hn : (n : ℝ) ≠ 1) (hh : h1 ≠ h2) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hU : ∀ s b, b ∈ G → C.welfare lU s b =
      CostBenefit.commonsW n a1 h1 (a1 - t) + CostBenefit.commonsW n a2 h2 (a2 - t))
    (hVw : ∀ s b, b ∈ G → C.welfare lV s b =
      CostBenefit.commonsW n a1 h1 (a1 - ((n : ℝ) - 1) * h1) +
        CostBenefit.commonsW n a2 h2 (a2 - ((n : ℝ) - 1) * h2))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lV s b) : M84_1v lU ↔ True :=
  iff_true_intro (PropertyII.uniform_charge_not_justified hV hn hh hb₀ hU hVw hout)

def M121_1 {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (v : ι → ℝ) : Prop :=
  (∑ i ∈ s, v i) / s.card < s.sup' hs v

theorem M121_1_iff {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (v : ι → ℝ) (h : ∃ i ∈ s, v i < s.sup' hs v) :
    M121_1 s hs v ↔ True :=
  iff_true_intro (Intermediaries.lottery_lt_max s hs v h)

def M121_2 (γ K : ℝ) (n : ℕ) : Prop := Intermediaries.congestion γ n < K

theorem M121_2_iff (b γ K : ℝ) (n : ℕ) :
    M121_2 γ K n ↔ (n : ℝ) * b - K < n * b - Intermediaries.congestion γ n :=
  (Intermediaries.commons_better_iff b γ K n).symm

def M14_1 (C : Contract W) : Prop := ∀ l, C.Justified l → ProtectsEnvForGood C l

theorem M14_1_iff (hE : Environment.OneEarth C) {e0 t a c ρ : ℝ}
    (hpres : ∀ l s, C.env l s .earth 0 = e0) (hM : Environment.MattersEnough C e0 t a c ρ)
    {lS : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) : M14_1 C ↔ True :=
  iff_true_intro fun _ h => Environment.justified_protectsEnvForGood hE hpres hM hSf hS h

def M15 (C : Contract W) (p : Place) : Prop :=
  ∀ l, C.Justified l → ∀ s n, C.use l s p n = taken C l s p n

theorem M15_iff (hF : Environment.Frugal C) {p : Place} (hG : Environment.LaterGain C p) : M15 C p ↔ True :=
  iff_true_intro fun _ h s n => Environment.no_waste h hF hG s n

def M16_1 (lp lt : C.Law) : Prop := C.Superior lt lp ∧ Void lp

theorem M16_1_iff {lp lt : C.Law} {owner later : W.Being} {u p : ℝ → ℝ} {R : ℝ} {lvl : C.Action → ℝ}
    (hP : Property.PresentOwnership C lp lt owner later u p R lvl) (ht : lt ∈ C.feasible) : M16_1 lp lt ↔ True :=
  iff_true_intro ⟨Property.trusteeship_superior hP, Property.presentOwnership_not_justified hP ht⟩

section M51

variable {Θ X A : Type*} [Fintype Θ] [Fintype X] [Fintype A] [Nonempty A]

def M51_1n (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) (k : ℝ) : Prop :=
  Speech.value π u (CostBenefit.noInfo P) ≤ Speech.value π u P - k → k ≤ 0

theorem M51_1n_iff {π : Θ → ℝ} {u : A → Θ → ℝ} {P : Θ → X → ℝ} (a₀ : A)
    (h : ∀ x a, Speech.gain π u P a x ≤ Speech.gain π u P a₀ x) (k : ℝ) : M51_1n π u P k ↔ True := by
  refine iff_true_intro fun hk => ?_
  have := (CostBenefit.eia_worth_iff π u P k).1 hk
  rwa [CostBenefit.voi_zero_of_common_best a₀ h] at this

end M51

def M52_1 (c t h : ℝ) : Prop :=
  CostBenefit.choice c t 0 0 = false ∧
    CostBenefit.socialCost c h (CostBenefit.choice c 0 0 h) = min c h

theorem M52_1_iff {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (h : ℝ) : M52_1 c t h ↔ True :=
  iff_true_intro ⟨CostBenefit.charge_invites_dumping hc ht, CostBenefit.deposit_cost c h⟩

def M114_1 (φ : ℝ → ℝ) (n : ℕ) (w g m kr k' : ℝ) : Prop :=
  n * φ (w - (kr + k')) + φ (w + g - (kr + k')) ≤ n * φ (w - kr) + φ (w + g - m - kr)

theorem M114_1_iff {φ : ℝ → ℝ} (hφ : Chooser φ) {n : ℕ} {w g m kr k' : ℝ} (hk' : 0 ≤ k')
    (hmk : m ≤ (n + 1) * k') (hg : m ≤ g) : M114_1 φ n w g m kr k' ↔ True :=
  iff_true_intro (Transitions.legacy_capped hφ hk' hmk hg)

end Market
end Qual
end Clauses
end Lex
