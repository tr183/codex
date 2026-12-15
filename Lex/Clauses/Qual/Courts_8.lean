import Lex.Clauses.Qual.FeaturesCourts
import Lex.Evidence
import Lex.TortsII
import Lex.Defences
import Lex.DueProcess
import Lex.NationalSecurity

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Courts

variable {W : World} {C : Contract W}

def K47_4 {X : Type*} (c q m : X → ℝ) (h : ℝ) (x : X) : Prop := Minimizes (TortsII.propCost c q m h) x

theorem K47_4_iff {X : Type*} {c π q m : X → ℝ} {h : ℝ} (hcal : ∀ x, m x * q x = π x) {x : X} :
    K47_4 c q m h x ↔ Torts.EfficientCare c π h x :=
  TortsII.proportional_efficient hcal

section K48

def K48_2 (B : Evidence.Burden C) : Prop := C.Superior B.onClaimant B.onDefendant

theorem K48_2_imp (B : Evidence.Burden C) (hB : BadMinority C) (hc : ∀ s, B.claim s ↔ C.bad s B.defendant)
    (hact : W.actor B.defendant) : K48_2 B :=
  B.on_accusation hB hc hact

variable {E E' : Type} [DecidableEq E] [Fintype E] [DecidableEq E'] [Fintype E']

def K48_3 (T : DueProcess.Trial C E) (T' : DueProcess.Trial C E') (φ : ℝ → ℝ) : Prop :=
  T.cost₂ φ * ∑ e, T.pG e - T.cost₁ φ * ∑ e, T.pI e = T'.cost₂ φ * ∑ e, T'.pG e - T'.cost₁ φ * ∑ e, T'.pI e

theorem K48_3_iff (hE : C.EqualBadChance) (T : DueProcess.Trial C E) (T' : DueProcess.Trial C E') {φ : ℝ → ℝ}
    (h₁ : T.cost₁ φ = T'.cost₁ φ) (h₂ : T.cost₂ φ = T'.cost₂ φ) : K48_3 T T' φ ↔ True :=
  ⟨fun _ => trivial, fun _ => Evidence.presumption_kind_blind hE T T' h₁ h₂⟩

def K48_6 (d h μ : ℝ) : Prop := Defences.Defends (Defences.reasonableLiab d h μ) μ h

theorem K48_6_iff {d h μ : ℝ} (hd : 0 ≤ d) (hh : 0 < h) (hμ : 0 ≤ μ) :
    K48_6 d h μ ↔ Defences.handBelief d h ≤ μ :=
  Defences.reasonable_defends_iff hd hh hμ

end K48

section K49

variable {E E' : Type} [DecidableEq E] [Fintype E] [DecidableEq E']

def K49_1 (T : DueProcess.Trial C E) (φ : ℝ → ℝ) (e : E) : Prop :=
  0 < T.net φ e ↔ 0 < T.cost₂ φ * Criminal.PG T - T.cost₁ φ * Criminal.PI T

theorem K49_1_imp (T : DueProcess.Trial C E) (φ : ℝ → ℝ) {e : E} (h : ¬ Evidence.Relevant T e)
    (hp : 0 < T.pG e + T.pI e) (hP : 0 < Criminal.PG T + Criminal.PI T) : K49_1 T φ e :=
  Evidence.irrelevant_sign T φ h hp hP

def K49_2 (T : DueProcess.Trial C E) (φ : ℝ → ℝ) (g : E → E') (r' : Finset E') : Prop :=
  ∀ᶠ n in Filter.atTop, C.value n φ (T.law (Evidence.coarse g r')) ≤ C.value n φ (T.law (T.thr φ))

theorem K49_2_iff (T : DueProcess.Trial C E) (φ : ℝ → ℝ) (g : E → E') (r' : Finset E') : K49_2 T φ g r' ↔ True :=
  ⟨fun _ => trivial, fun _ => Evidence.exclusion_weak T φ g r'⟩

end K49

section K50

variable {E : Type} [DecidableEq E] [Fintype E]

def K50_1 {W₁ W₂ : World} {C₁ : Contract W₁} {C₂ : Contract W₂} (T₁ : DueProcess.Trial C₁ E)
    (T₂ : DueProcess.Trial C₂ E) (φ : ℝ → ℝ) (r : Finset E) : Prop :=
  T₁.gain φ r < T₁.gain φ (T₁.thr φ) ∨ T₂.gain φ r < T₂.gain φ (T₂.thr φ)

theorem K50_1_imp {W₁ W₂ : World} {C₁ : Contract W₁} {C₂ : Contract W₂} (T₁ : DueProcess.Trial C₁ E)
    (T₂ : DueProcess.Trial C₂ E) (φ : ℝ → ℝ) {e : E} (h₁ : 0 < T₁.net φ e) (h₂ : T₂.net φ e < 0) (r : Finset E) :
    K50_1 T₁ T₂ φ r :=
  Evidence.hearsay_uncalibrated T₁ T₂ φ h₁ h₂ r

def K50_2 (PG PI : ℝ) : Prop :=
  ∀ π, 0 < π → π < 1 → ∃ α β, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ Evidence.reportPost PG PI α β = π

theorem K50_2_iff {PG PI : ℝ} (hG : 0 < PG) (hI : 0 < PI) : K50_2 PG PI ↔ True :=
  ⟨fun _ => trivial, fun _ _ h0 h1 => Evidence.uncalibrated_any_posterior hG hI h0 h1⟩

def K50_3 (rate : W.Being → ℝ × ℝ) (PG PI : ℝ) (x y : W.Being) : Prop :=
  Evidence.reportPost PG PI (rate x).1 (rate x).2 = Evidence.reportPost PG PI (rate y).1 (rate y).2

theorem K50_3_imp (rate : W.Being → ℝ × ℝ) (PG PI : ℝ) {x y : W.Being} (h : rate x = rate y) :
    K50_3 rate PG PI x y :=
  Evidence.report_kind_blind rate PG PI h

end K50

section K51

variable {E : Type} [DecidableEq E] [Fintype E]

def K51_1 (T : DueProcess.Trial C E) (φ : ℝ → ℝ) (δ : ℝ) (r₀ r₁ : Finset E) : Prop :=
  ¬ (T.gain φ r₁ - T.gain φ r₀ < δ * (Criminal.margin T r₀ - Criminal.margin T r₁))

theorem K51_1_iff (T : DueProcess.Trial C E) (φ : ℝ → ℝ) (δ : ℝ) (r₀ r₁ : Finset E) :
    K51_1 T φ δ r₀ r₁ ↔
      ¬ (T.gain φ r₁ + δ * Criminal.margin T r₁ < T.gain φ r₀ + δ * Criminal.margin T r₀) := by
  rw [K51_1, Evidence.exclude_record_iff]

def K51_2 (T : DueProcess.Trial C E) (r : Finset E) (S S' : ℝ) : Prop :=
  S * Criminal.margin T r ≤ S' * Criminal.margin T r

theorem K51_2_imp (T : DueProcess.Trial C E) (r : Finset E) {S S' : ℝ} (hS : S ≤ S')
    (hm : 0 ≤ Criminal.margin T r) : K51_2 T r S S' :=
  Evidence.sentencing_margin T r hS hm

end K51

section K52

variable {l l' : C.Law}

def K52_1 (l l' : C.Law) : Prop := C.Superior l' l

theorem K52_1_imp (V : DueProcess.Verdicts C l l') (hC : 0 ≤ V.dConv) (hH : 0 ≤ V.dHarm) (hU : 0 < V.U) :
    K52_1 l l' :=
  V.privilege_superior hC hH hU

def K52_2 (l l' : C.Law) : Prop := ¬ C.Superior l' l

theorem K52_2_imp (V : DueProcess.Verdicts C l l') (hU : V.U < 0) : K52_2 l l' :=
  V.not_superior_of_U hU

end K52

end Courts
end Qual
end Clauses
end Lex
