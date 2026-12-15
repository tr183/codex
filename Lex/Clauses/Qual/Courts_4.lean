import Lex.Clauses.Qual.FeaturesCourts
import Lex.Adjudication
import Lex.Administration
import Lex.Policing
import Lex.Cyberspace
import Lex.NationalSecurity
import Lex.Evidence

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Courts

variable {W : World} {C : Contract W}

section K21

variable {l l' : C.Law}

def K21_1 (l l' : C.Law) : Prop := C.Superior l' l

theorem K21_1_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p d d' : ℝ} (hp0 : 0 ≤ p) (hd : d ≤ d')
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = p * (1 - d) * case b ∧
      Lex.Courts.mass C R.wrong' b = p * (1 - d') * case b)
    (hpos : 0 < p * (d' - d) * R.stake case) :
    K21_1 l l' ↔ R.burden ≤ p * (d' - d) * R.stake case := by
  have : 0 ≤ p * (d' - d) := mul_nonneg hp0 (by linarith)
  exact reformRates_iff' R hp hc h (by nlinarith) (by ring) hpos

theorem K21_1_deters {l : C.Law} {s : C.State} {j : W.Being} (hj : W.actor j) (hs : C.selfish s j)
    {wrong merits : C.Action} {b₀ μ d V : ℝ} (hw : C.payoffIf l s j wrong = b₀ + μ - d * V)
    (hm : C.payoffIf l s j merits = b₀) (hμ : μ < d * V) : C.act l s j ≠ wrong :=
  Adjudication.publicity_deters hj hs hw hm hμ

def K21_2 (l l' : C.Law) : Prop := C.Superior l' l

theorem K21_2_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e r r' e' e'' : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hr : r ≤ r')
    (he : e'' ≤ e')
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = Lex.Courts.errAfter e r e' 1 * case b ∧
      Lex.Courts.mass C R.wrong' b = Lex.Courts.errAfter e r' e'' 1 * case b)
    (hpos : 0 < (e * (r' - r) + (1 - e) * (e' - e'')) * R.stake case) :
    K21_2 l l' ↔ R.burden ≤ (e * (r' - r) + (1 - e) * (e' - e'')) * R.stake case := by
  have k : Lex.Courts.errAfter e r e' 1 - Lex.Courts.errAfter e r' e'' 1 =
      e * (r' - r) + (1 - e) * (e' - e'') := by
    simp only [Lex.Courts.errAfter]; ring
  have h1 := mul_le_mul_of_nonneg_left hr he0
  have h2 := mul_le_mul_of_nonneg_left he (by linarith : (0 : ℝ) ≤ 1 - e)
  exact reformRates_iff' R hp hc h (by linarith) (by rw [k]) hpos

end K21

section K22

variable {l l' : C.Law}

def K22_1 (l l' : C.Law) : Prop := (∀ s b, C.welfare l s b ≤ C.welfare l' s b) ∧ ∃ s b, C.welfare l s b < C.welfare l' s b

theorem K22_1_imp (h : K22_1 l l') : C.Superior l' l :=
  Adjudication.precedent_superior h.1 h.2

def K22_2 (l l' : C.Law) : Prop := C.Superior l' l

theorem K22_2_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {π : ℝ} (hπ : 1 / 2 ≤ π)
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = π * case b ∧
      Lex.Courts.mass C R.wrong' b = (1 - π) * case b)
    (hpos : 0 < (2 * π - 1) * R.stake case) :
    K22_2 l l' ↔ R.burden ≤ (2 * π - 1) * R.stake case :=
  reformRates_iff' R hp hc h (by linarith) (by ring) hpos

theorem K22_2_needs_doubt {π N L R : ℝ} (hNL : 0 ≤ N * L) (hR : 0 ≤ R) (h : R < (2 * π - 1) * N * L) :
    1 / 2 < π :=
  Adjudication.overrule_needs_doubt hNL hR h

def K22_2p (π L R : ℝ) : Prop := (2 * π - 1) * L < R

theorem K22_2p_iff (π N L R : ℝ) :
    K22_2p π L R ↔ (2 * π - 1) * N * L - R < (2 * π - 1) * (N - 1) * L :=
  (Adjudication.prospective_better_iff π N L R).symm

end K22

section K23

def K23_2 (eS κS β r r' : ℝ) : Prop := eS + κS * β * (1 - r') ≤ eS + κS * β * (1 - r)

theorem K23_2_iff {eS κS β r r' : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κS) (hr : r ≤ r') : K23_2 eS κS β r r' ↔ True :=
  ⟨fun _ => trivial, fun _ => Adjudication.review_widens hβ hκ hr⟩

end K23

section K24

variable {l l' : C.Law}

def K24_2 (R : Lex.Courts.Transfer C l l') : Prop := R.Progressive

theorem K24_2_imp (R : Lex.Courts.Transfer C l l') (h : K24_2 R) (hl : R.levy ≤ R.relief) (hr : 0 < R.relief) :
    C.Superior l' l :=
  Lex.Courts.public_counsel_superior R h hl hr

end K24

section K26

def K26_1 (holder : C.Office → W.Being) (K : Control C) (l : C.Law) : Prop :=
  ∀ a, C.coercive a → ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a

theorem K26_1_imp {holder : C.Office → W.Being} {K : Control C} {l : C.Law} (h : C.Justified l)
    (P : Checks.CheckPremiseC C holder K) : K26_1 holder K l :=
  fun _ ha => Policing.search_needs_concurrence h P ha

def K26_1ind {holder : C.Office → W.Being} {lP lW : C.Law} (_R : Checks.Remedy C holder lP lW) : Prop :=
  ¬ C.Superior lW lP

theorem K26_1ind_imp {holder : C.Office → W.Being} {lP lW : C.Law} (R : Checks.Remedy C holder lP lW)
    (h : ∀ s, C.bad s (holder R.acting) → C.bad s (holder R.checking)) : K26_1ind R :=
  Checks.dependent_warrant_not_superior R h

def K26_4 (m r f : ℝ) : Prop := Policing.abusePay m r f < 0

theorem K26_4_iff (m r f : ℝ) : K26_4 m r f ↔ m < r * f := Policing.abuse_deterred_iff

theorem K26_4_unborne {m r : ℝ} (hm : 0 < m) : ¬ K26_4 m r 0 :=
  fun h => absurd (Policing.unborne_undeters (r := r) hm) (not_lt.2 h.le)

def K26_5 {holder : C.Office → W.Being} {lP lW : C.Law} (_R : Checks.Remedy C holder lP lW) : Prop :=
  ¬ C.Superior lW lP

theorem K26_5_imp {holder : C.Office → W.Being} {lP lW : C.Law} (R : Checks.Remedy C holder lP lW)
    (h : ∀ s, C.bad s (holder R.acting) → C.bad s (holder R.checking)) : K26_5 R :=
  Cyberspace.host_consent_no_warrant R h

variable {l l' : C.Law}

def K26_6 (l l' : C.Law) : Prop := C.Superior l' l

theorem K26_6_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p r₀ rₐ : ℝ} (hp0 : 0 ≤ p) (hr : r₀ ≤ rₐ)
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = p * (1 - r₀) * case b ∧
      Lex.Courts.mass C R.wrong' b = p * (1 - rₐ) * case b)
    (hpos : 0 < p * (rₐ - r₀) * R.stake case) :
    K26_6 l l' ↔ R.burden ≤ p * (rₐ - r₀) * R.stake case := by
  have : 0 ≤ p * (rₐ - r₀) := mul_nonneg hp0 (by linarith)
  exact reformRates_iff' R hp hc h (by nlinarith) (by ring) hpos

def K26_7 (g ρ₀ d P : ℝ) : Prop :=
  ¬ g - ρ₀ * P < 0 ∧ g - NationalSecurity.detection ρ₀ 1 d * P < 0

theorem K26_7_imp {g ρ₀ d P : ℝ} (h0 : ρ₀ * P ≤ g) (h : g < NationalSecurity.detection ρ₀ 1 d * P) :
    K26_7 g ρ₀ d P :=
  NationalSecurity.notification_deters h0 h

def K26_8 {S : DueProcess.Sanctions C} (l : C.Law) (_hr : S.Retroactive l) : Prop := ¬ C.Justified l

theorem K26_8_imp {S : DueProcess.Sanctions C} (hA : DueProcess.Announced S) (hC : DueProcess.CostOnly S)
    {l : C.Law} (hr : S.Retroactive l) : K26_8 l hr :=
  NationalSecurity.secret_sanction_not_justified hA hC hr

end K26

section K27

def K27_1 (lS lR : C.Law) : Prop := C.Superior lR lS ∧ ¬ C.Justified lS

theorem K27_1_imp {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi)
    (hh : ∀ s, ¬ C.bad s o → hon s ≤ 0) (hA : 0 < A) (hR : lR ∈ C.feasible) : K27_1 lS lR :=
  Policing.massSurveillance_rejected hE hB hlh hh hA hR

def K29_1 (lS lR : C.Law) : Prop := C.Superior lR lS ∧ ¬ C.Justified lS

theorem K29_1_imp {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi)
    (hh : ∀ s, ¬ C.bad s o → hon s ≤ 0) (hA : 0 < A) (hR : lR ∈ C.feasible) : K29_1 lS lR :=
  Policing.coercion_rule_superior hE hB hlh hh hA hR

def K29_2 (m f : ℝ) : Prop := 0 < Policing.abusePay m 0 f

theorem K29_2_imp {m f : ℝ} (hm : 0 < m) : K29_2 m f := Policing.unrecorded_undeters hm

variable {E : Type} [DecidableEq E] [Fintype E]

def K29_3 (T : DueProcess.Trial C E) (φ : ℝ → ℝ) (e : E) : Prop :=
  0 < T.net φ e ↔ 0 < T.cost₂ φ * Criminal.PG T - T.cost₁ φ * Criminal.PI T

theorem K29_3_imp (T : DueProcess.Trial C E) (φ : ℝ → ℝ) {e : E}
    (hcoerce : T.pG e * Criminal.PI T = T.pI e * Criminal.PG T) (hp : 0 < T.pG e + T.pI e)
    (hP : 0 < Criminal.PG T + Criminal.PI T) : K29_3 T φ e :=
  Evidence.coerced_worthless T φ hcoerce hp hP

end K27

section K28

def K28_1 (l : C.Law) : Prop := ¬ C.Justified l

theorem K28_1_imp {l l' : C.Law} {a d : W.Being} (hf : l' ∈ C.feasible) (he : Speech.Exposure C l l' a d)
    (hD : Speech.DirectHarmOnly C l l' d ∅) : K28_1 l :=
  Policing.retention_rejected hf he hD

def K28_2 (lC : C.Law) : Prop := ¬ C.Justified lC

theorem K28_2_imp (E : Concentration.Exposure C) {lC lS : C.Law} {G D Ds κ : ℝ} (hC : E.Gives lC G (G - D))
    (hS : E.Gives lS (G - κ) (G - κ - Ds)) (hSf : lS ∈ C.feasible) (hDs : 0 ≤ Ds) (hDsD : Ds ≤ D) (hκ0 : 0 ≤ κ)
    (hκ : κ < E.p * (D - Ds)) : K28_2 lC :=
  Policing.dataStore_rejected E hC hS hSf hDs hDsD hκ0 hκ

end K28

end Courts
end Qual
end Clauses
end Lex
