import Lex.Clauses.Qual.FeaturesMarket
import Lex.Securities
import Lex.SecuritiesII
import Lex.ResidueMarkets

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

section M101

variable {W : World} {C : Contract W} {G : Finset W.Being}

def M101_1 (ln : C.Law) : Prop := Void ln

theorem M101_1_iff [Nonempty C.State] {ln ld : C.Law} {lam sG bG bB sB N κ : ℝ}
    (hS : Contract.SharesGain C G ln ld)
    (hno : ∀ s, Contract.total C G ln s = N * ((1 - lam) * (bB - sB)) + κ)
    (hdis : ∀ s, Contract.total C G ld s = N * (lam * (bG - sG) + (1 - lam) * (bB - sB)) + κ)
    (hout : ∀ s c, c ∉ G → C.welfare ln s c ≤ C.welfare ld s c) (hN : 0 < N) (hlam : 0 < lam)
    (hG : sG < bG) : M101_1 ln ↔ True :=
  iff_true_intro (Securities.voluntary_not_justified_of_sharesGain hS hno hdis hout hN hlam hG)

variable {ι : Type*} {I : Finset ι} {base : C.State → ℝ}

def M101_3 (lM : C.Law) : Prop := Void lM

theorem M101_3_iff {lM lD : C.Law} {v : C.State → ι → ℝ} {A : Finset ι}
    (hM : Contract.Alloc C G lM I base v fun s i => i ∈ A ∧ 0 < v s i)
    (hD : Contract.Alloc C G lD I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lD s b)
    (hstop : ∃ s, ∃ i ∈ I, i ∉ A ∧ 0 < v s i) (hS : Contract.SharesGain C G lM lD) : M101_3 lM ↔ True :=
  iff_true_intro (Securities.merit_not_justified_of_sharesGain hM hD hout hstop hS)

end M101

section M103

variable {W : World} {C : Contract W} {G : Finset W.Being}

def M103_1 (lA lB : C.Law) : Prop := C.Superior lB lA ∧ Void lA

theorem M103_1_iff {lA lB : C.Law} {m : ℝ} (h : RegressiveTransfer C G lA lB m) (hB : lB ∈ C.feasible) :
    M103_1 lA lB ↔ True :=
  iff_true_intro ⟨h.superior, h.not_justified hB⟩

end M103

section M123

variable {W : World} {C : Contract W} {G : Finset W.Being}

def M123_1 (lX : C.Law) : Prop := Void lX

theorem M123_1_iff {lX lE : C.Law} {L : C.State → ℝ} (h : Contract.Burns C G lX lE L)
    (hS : Contract.SharesGain C G lX lE) : M123_1 lX ↔ True :=
  iff_true_intro (SecuritiesII.circular_not_justified_of_sharesGain h hS)

def M123_4 (φ : ℝ → ℝ) (p r c c' : ℝ) : Prop := φ (r + c) - φ r ≤ φ p - φ (p - c')

theorem M123_4_iff {φ : ℝ → ℝ} (hφ : Chooser φ) {p r c c' : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') (hc' : 0 < c')
    (hpr : p ≤ r) : M123_4 φ p r c c' ↔ True :=
  iff_true_intro (ResidueMarkets.costly_regressive_le hφ hc hcc hc' hpr)

end M123

end Market
end Qual
end Clauses
end Lex
