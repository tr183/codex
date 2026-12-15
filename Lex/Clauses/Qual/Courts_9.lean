import Lex.Clauses.Qual.FeaturesCourts
import Lex.Evidence
import Lex.NationalSecurity
import Lex.SpecialPart
import Lex.Policing

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Courts

variable {W : World} {C : Contract W}

section K53

variable {E : Type} [DecidableEq E] [Fintype E]

def K53_1 (T : DueProcess.Trial C E) (φ : ℝ → ℝ) (e : E) : Prop :=
  0 < T.net φ e ↔ 0 < T.cost₂ φ * Criminal.PG T - T.cost₁ φ * Criminal.PI T

theorem K53_1_imp (T : DueProcess.Trial C E) (φ : ℝ → ℝ) {e : E}
    (hcoerce : T.pG e * Criminal.PI T = T.pI e * Criminal.PG T) (hp : 0 < T.pG e + T.pI e)
    (hP : 0 < Criminal.PG T + Criminal.PI T) : K53_1 T φ e :=
  Evidence.coerced_worthless T φ hcoerce hp hP

end K53

section K25

variable {E : Type} [DecidableEq E] [Fintype E]

def K25_4 (T : DueProcess.Trial C E) (r : Finset E) : Prop := C.Justified (T.law r) → r = ∅

theorem K25_4_imp [Subsingleton E] (T : DueProcess.Trial C E) (hS : T.Severe) (h₂ : 0 < T.cost₂ id)
    (hp : T.cost₂ id * ∑ e', T.pG e' < T.cost₁ id * ∑ e', T.pI e') (r : Finset E) : K25_4 T r :=
  fun hj => Policing.no_measure_on_prior T hS h₂ hp hj

end K25

def K53_2 (m r f : ℝ) : Prop := Policing.abusePay m r f < 0

theorem K53_2_iff (m r f : ℝ) : K53_2 m r f ↔ m < r * f := Policing.abuse_deterred_iff

def K53_3 (v c m κ : ℝ) : Prop := Evidence.searchPay v c m 0 κ = v * c + m - κ

theorem K53_3_imp (v c m κ : ℝ) : K53_3 v c m κ := Evidence.office_liability_fails v c m κ

theorem K53_3_zealous {v c κ : ℝ} (hκ : 0 < κ) (hv : κ < v * c) :
    Evidence.searchPay v 0 0 0 κ < 0 ∧ 0 < Evidence.searchPay v c 0 0 κ :=
  Evidence.exclusion_deters_zealous hκ hv

section K54

variable {l l' : C.Law}

def K54_2 (R : Lex.Courts.Transfer C l l') : Prop := R.Progressive

theorem K54_2_imp (R : Lex.Courts.Transfer C l l') (h : K54_2 R) (hl : R.levy ≤ R.relief) (hr : 0 < R.relief) :
    C.Superior l' l :=
  Evidence.witness_compensated R h hl hr

def K54_4 (lN lO : C.Law) : Prop := C.Superior lO lN

theorem K54_4_imp (F : Windfalls C) {lN lO : C.Law} {o v : W.Being} {G : C.State → ℝ}
    (hG : ∀ s, 0 ≤ G s) (hpos : ∃ s, 0 < G s)
    (hgo : ∀ s, F.gets lO s o = F.gets lN s o - G s) (hwo : ∀ s, F.windfall lO s o = F.windfall lN s o - G s)
    (hv : ∀ s, C.welfare lO s v = C.welfare lN s v + G s)
    (hrest : ∀ s b, b ≠ o → b ≠ v → C.welfare lO s b = C.welfare lN s b) : K54_4 lN lO :=
  SpecialPart.perjury_offence_superior F hG hpos hgo hwo hv hrest

end K54

section K55

variable {l l' : C.Law}

def K55_2 (l l' : C.Law) : Prop := C.Superior l' l

theorem K55_2_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p r₀ rₐ : ℝ} (hp0 : 0 ≤ p) (hr : r₀ ≤ rₐ)
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = p * (1 - r₀) * case b ∧
      Lex.Courts.mass C R.wrong' b = p * (1 - rₐ) * case b)
    (hpos : 0 < p * (rₐ - r₀) * R.stake case) :
    K55_2 l l' ↔ R.burden ≤ p * (rₐ - r₀) * R.stake case := by
  have : 0 ≤ p * (rₐ - r₀) := mul_nonneg hp0 (by linarith)
  exact reformRates_iff' R hp hc h (by nlinarith) (by ring) hpos

def K55_3 {ι : Type*} (I A : Finset ι) (f : ι → ℝ) : Prop :=
  ∑ i ∈ A, f i ≤ ∑ i ∈ I.filter (fun i => 0 < f i), f i

theorem K55_3_iff {ι : Type*} (I A : Finset ι) (hA : A ⊆ I) (f : ι → ℝ) : K55_3 I A f ↔ True :=
  ⟨fun _ => trivial, fun _ => select_optimal I A hA f⟩

def K55_4 {ι : Type*} (I A : Finset ι) (v L : ι → ℝ) : Prop :=
  ∑ i ∈ A, (v i - L i) ≤ ∑ i ∈ I.filter (fun i => L i < v i), (v i - L i)

theorem K55_4_iff {ι : Type*} (I A : Finset ι) (hA : A ⊆ I) (v L : ι → ℝ) : K55_4 I A v L ↔ True :=
  ⟨fun _ => trivial, fun _ => NationalSecurity.compensated_invocation I A hA v L⟩

end K55

end Courts
end Qual
end Clauses
end Lex
