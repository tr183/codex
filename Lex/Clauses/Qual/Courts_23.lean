import Lex.Clauses.Qual.FeaturesCourts
import Lex.Remedies
import Lex.Contracts
import Lex.CriminalGeneral
import Lex.Step1DefaultsA

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Courts

variable {W : World} {C : Contract W}

def K70_2 (q D₁ D₂ e₁ e₂ H : ℝ) : Prop := Remedies.measureCost q D₁ e₁ H ≤ Remedies.measureCost q D₂ e₂ H

theorem K70_2_imp {q D₁ D₂ e₁ e₂ H : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hH : 0 ≤ H) (hD : D₁ ≤ D₂)
    (he : e₂ ≤ e₁) : K70_2 q D₁ D₂ e₁ e₂ H :=
  Remedies.lighter_dominates hq0 hq1 hH hD he

def K70_3 (q D H : ℝ) : Prop := Remedies.errGrant q D < Remedies.errDeny q H

theorem K70_3_iff {q D H : ℝ} (hs : 0 < H + D) : K70_3 q D H ↔ D / (H + D) < q :=
  Remedies.protection_threshold hs

def K71_1 (v e : ℝ) : Prop := ∀ φ : ℝ → ℝ, Chooser φ → (φ (v + e) + φ (v - e)) / 2 ≤ φ v

theorem K71_1_imp {v e : ℝ} (he : 0 ≤ e) : K71_1 v e := fun _ hφ => Remedies.sure_beats_noisy hφ he

def K71_2 (v e : ℝ) : Prop := ∀ φ : ℝ → ℝ, Chooser φ → (φ (v + e) + φ (v - e)) / 2 ≤ φ v

theorem K71_2_imp {v e : ℝ} (he : 0 ≤ e) : K71_2 v e := fun _ hφ => Remedies.sure_beats_noisy hφ he

def K71_3payee (F ℓ : ℝ) : Prop := 0 < F - ℓ

theorem K71_3payee_iff (F ℓ : ℝ) : K71_3payee F ℓ ↔ ℓ < F := Remedies.payee_creditor_iff F ℓ

def K71_4 (uc un s : ℝ) : Prop := un - s ≤ uc

theorem K71_4_iff (uc un s : ℝ) : K71_4 uc un s ↔ un - uc ≤ s := Remedies.purgeable_coerces uc un s

def K71_5 (lS lE : C.Law) : Prop := C.ParetoBetter lE lS

theorem K71_5_imp {lS lE : C.Law} {bu se : W.Being} {v p : ℝ} {cost : C.State → ℝ}
    (hbs : bu ≠ se) (hS : Contracts.Plays C bu se v p cost lS 0 true fun _ => true)
    (hE : Contracts.ExpectationPlays C bu se v p cost lE)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lS s b ≤ C.welfare lE s b) (hc : ∃ s, v < cost s) :
    K71_5 lS lE :=
  Contracts.expectation_paretoBetter_specific hbs hS hE hrest hc

def K72_1 (q A g : ℝ) : Prop := ∀ f, ¬ g ≤ q * min f A

theorem K72_1_iff {q A g : ℝ} (hq : 0 ≤ q) : K72_1 q A g ↔ q * A < g := Remedies.fine_fails_iff hq

def K72_2 (π₀ V D : ℝ) (t : ℕ) : Prop := Remedies.post π₀ 0 t * 0 * V - D < 0

theorem K72_2_imp {π₀ V D : ℝ} (hD : 0 < D) (t : ℕ) : K72_2 π₀ V D t := Remedies.inability_never hD t

def K72_3a (uc un s : ℝ) : Prop := un - s ≤ uc

theorem K72_3a_iff (uc un s : ℝ) : K72_3a uc un s ↔ un - uc ≤ s := Remedies.purgeable_coerces uc un s

def K72_3b (π₀ ρ V D : ℝ) : Prop := ∃ T : ℕ, ∀ t, T ≤ t → Remedies.post π₀ ρ t * ρ * V < D

theorem K72_3b_imp {π₀ ρ V D : ℝ} (h0 : 0 ≤ π₀) (h1 : π₀ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hV : 0 ≤ V)
    (hD : 0 < D) : K72_3b π₀ ρ V D :=
  Remedies.coercion_ends h0 h1 hρ0 hρ1 hV hD

def K72_3c {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    (I : Institutions (Suffering.contract (Step1DefaultsA.Prot.spec .human d c hd hc))) (t : ℝ) : Prop :=
  (Suffering.contract (Step1DefaultsA.Prot.spec .human d c hd hc)).Cascade I t = {true}

theorem K72_3c_iff {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hd' : 0 < d)
    (I : Institutions (Suffering.contract (Step1DefaultsA.Prot.spec .human d c hd hc))) (t : ℝ) :
    K72_3c hd hc I t ↔ c < d :=
  (Step1DefaultsA.K72_3c_backstop hd hc hd' I t).1

def K73_1 (uc un s : ℝ) : Prop := (uc - s) - (un - s) = uc - un

theorem K73_1_imp (uc un s : ℝ) : K73_1 uc un s := Remedies.nonPurgeable_neutral uc un s

def K73_2 (uc un s : ℝ) : Prop := un - s ≤ uc

theorem K73_2_iff (uc un s : ℝ) : K73_2 uc un s ↔ un - uc ≤ s := Remedies.purgeable_coerces uc un s

def K74_3 (p J cP cD : ℝ) : Prop := p * J - cP ≤ p * J + cD

theorem K74_3_iff (p J cP cD : ℝ) : K74_3 p J cP cD ↔ 0 ≤ cP + cD :=
  ⟨fun h => by unfold K74_3 at h; linarith, fun h => by unfold K74_3; linarith⟩

end Courts
end Qual
end Clauses
end Lex
