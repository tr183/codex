import Lex.Clauses.Qual.FeaturesMarket
import Lex.Simplicity
import Lex.Intermediaries
import Lex.Regulation
import Lex.Administration
import Lex.Profession
import Lex.SettledFamilies

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

variable {W : World} {C : Contract W}

def M79_3 (K : Simplicity.Complexity C) (l : C.Law) : Prop := Simplicity.UnnecessarilyComplex K l → Void l

theorem M79_3_iff (K : Simplicity.Complexity C) (l : C.Law) : M79_3 K l ↔ True :=
  iff_true_intro Simplicity.unnecessary_complexity_never_justified

def M119_2 (p ε r : ℝ) : Prop := Regulation.indepRate p ε r < Regulation.sameRate p ε r

theorem M119_2_iff {p ε r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hε : ε < 1) : M119_2 p ε r ↔ True :=
  iff_true_intro (Intermediaries.independent_appeal_better hp0 hp1 hr hε)

def M119_2m (e₀ e₁ h : ℝ) : Prop := ∀ L L', L ≤ L' → h < (e₀ - e₁) * L → h < (e₀ - e₁) * L'

theorem M119_2m_iff {e₀ e₁ h : ℝ} (he : e₁ ≤ e₀) : M119_2m e₀ e₁ h ↔ True :=
  iff_true_intro fun _ _ hL hh => Intermediaries.appeal_owed_mono he hL hh

def M119_4 (a b : ℝ) : Prop := a ≤ max a b ∧ (a < b → a < max a b)

theorem M119_4_iff (a b : ℝ) : M119_4 a b ↔ True :=
  iff_true_intro ⟨Intermediaries.choice_of_feed a b, fun h => Intermediaries.choice_of_feed_strict h⟩

def M120_1 (L u : ℝ) : Prop := L < u

theorem M120_1_iff {L s u : ℝ} (hL : L ≤ s) (hs : s < u) : M120_1 L u ↔ True :=
  iff_true_intro (Intermediaries.mustcarry_rejected_of_competition hL hs)

def M122_3 (c d₀ d₁ dF : ℝ) : Prop := Intermediaries.prioPrice c d₀ d₁ ≤ Intermediaries.prioPrice c dF d₁

theorem M122_3_iff {c d₀ d₁ dF : ℝ} (hc : 0 ≤ c) (hd : d₀ ≤ dF) : M122_3 c d₀ d₁ dF ↔ True :=
  iff_true_intro (Intermediaries.floor_caps_price hc hd)

def M122_5 (q v H ν φ κ c : ℝ) : Prop := Intermediaries.ntW q v H ν φ κ c ≤ Intermediaries.immW q v H

theorem M122_5_iff (q v H ν φ κ c : ℝ) :
    M122_5 q v H ν φ κ c ↔ q * H * ν ≤ (1 - q) * v * φ * (1 - κ) + c := by
  unfold M122_5
  rw [← not_lt, Intermediaries.nt_beats_immunity_iff, not_lt]

def M122_5c (I : Institutions C) (t : ℝ) (lCourt : C.Law) : Prop := KeptAlone I t lCourt

theorem M122_5c_iff {I : Institutions C} {t : ℝ} {lCourt lAlone : C.Law}
    (h2 : stepFreedom C I {l | C.Justified l} = {lCourt, lAlone}) (hC : Independent I lCourt)
    (hA : ¬ Independent I lAlone) : M122_5c I t lCourt ↔ True :=
  iff_true_intro (SettledFamilies.checks_settles h2 hC hA)

def M82_1 (lD lR : C.Law) : Prop := C.Superior lR lD ∧ Void lD

theorem M82_1_iff {G : Finset W.Being} {lD lR : C.Law} {w0 Δ ρ : ℝ} {o : W.Being}
    (h : PublicDebt.Audit C G lD lR w0 Δ ρ (C.bad · o)) (hlt : C.mass * ρ < Δ * Contract.pBad C o)
    (hG : G.Nonempty) (hlR : lR ∈ C.feasible) : M82_1 lD lR ↔ True :=
  iff_true_intro (Administration.rules_superior h hlt hG hlR)

def M82_2 (lD lR : C.Law) : Prop := ¬ C.Superior lR lD

theorem M82_2_iff [Nonempty C.State] {G : Finset W.Being} {lD lR : C.Law} {w0 Δ ρ : ℝ} {o : W.Being}
    (h : PublicDebt.Audit C G lD lR w0 Δ ρ (C.bad · o)) (hlt : Δ * Contract.pBad C o < C.mass * ρ)
    (hG : G.Nonempty) : M82_2 lD lR ↔ True :=
  iff_true_intro (Administration.discretion_kept h hlt hG)

def M82_3 (lS lD : C.Law) : Prop := C.Superior lD lS

theorem M82_3_iff {lS lD : C.Law} (R : Courts.Reform C lS lD) {det : C.State → Prop}
    (hdet : R.wrong' = fun s b => R.wrong s b ∧ ¬ det s) (hp : R.Progressive)
    (hlt : R.burden < ∑ b ∈ R.parties, C.chance b * R.L b * Courts.mass C (fun s b => R.wrong s b ∧ det s) b) :
    M82_3 lS lD ↔ True :=
  iff_true_intro (Administration.disclosure_superior R (fun s b => by rw [hdet]) hp hlt)

def M83_1 (lL : C.Law) : Prop := Void lL

theorem M83_1_iff {lL lC : C.Law} (h : Administration.Informed C lL lC) (hlC : lC ∈ C.feasible) :
    M83_1 lL ↔ True :=
  iff_true_intro (h.licensing_not_justified hlC)

def M83_3 (a b c : ℝ) : Prop :=
  (∀ q, (a - b * q - c) * q ≤ (a - b * ((a - c) / (2 * b)) - c) * ((a - c) / (2 * b))) ∧
    (a - c) / (2 * b) < (a - c) / b ∧ 0 < (a - c) ^ 2 / (8 * b)

theorem M83_3_iff {a b c : ℝ} (hb : 0 < b) (hac : c < a) : M83_3 a b c ↔ True :=
  iff_true_intro (Administration.board_restricts hb hac)

def M83_4 (lR : C.Law) : Prop := Void lR

theorem M83_4_iff {lR lC : C.Law} (h : Administration.Informed C lR lC) (hf : lC ∈ C.feasible) :
    M83_4 lR ↔ True :=
  iff_true_intro (Profession.reserve_not_justified h hf)

end Market
end Qual
end Clauses
end Lex
