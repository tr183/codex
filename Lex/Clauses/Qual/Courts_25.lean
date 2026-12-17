import Lex.Clauses.Qual.FeaturesCourts
import Lex.Representation
import Lex.CourtsItems
import Lex.Subsidiarity
import Lex.Cyberspace
import Lex.Space
import Lex.ConflictOfLaws
import Lex.FederalCourts
import Lex.ReadingsDerived

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Courts

variable {W : World} {C : Contract W}

section K80

open Classical

variable {P : W.Being → Prop} {τ : W.Being} {err : C.State → Prop} {p : Representation.Params}
  {lV lR lK : C.Law}

def K80_2 (lV lK : C.Law) : Prop := C.Superior lK lV

theorem K80_2_imp (hτ : W.actor τ) (hP : ∃ b, P b)
    (hV : Representation.Implements C P τ p .veto lV) (hK : Representation.Implements C P τ p .checkedVeto lK) :
    K80_2 lV lK :=
  Representation.checked_beats_veto hτ hP hV hK

def K80_2panel (T : ℕ) (lV lR : C.Law) : Prop := C.value T id lV < C.value T id lR

theorem K80_2panel_iff (hV : Representation.Implements C P τ p .veto lV)
    (hR : Representation.ReviewedShape C P τ err p lR) {e V : ℝ}
    (T : ℕ) (hB : Representation.evWeight C (fun s => C.bad s τ ∧ ¬ err s) = (1 - e) * Representation.trusteeBad C τ)
    (hG : Representation.evWeight C (fun s => ¬ C.bad s τ ∧ err s) = e * Representation.trusteeGood C τ)
    (hsG : p.G * Representation.wIn C P T = V) (hsL : p.L * Representation.wOut C P T - p.g * Representation.wIn C P T = V)
    (hV0 : 0 < V) :
    K80_2panel T lV lR ↔ e * Contract.mass C < Representation.trusteeBad C τ :=
  Representation.review_util_iff hV hR T hB hG hsG hsL hV0

def K80_4 (w r τ' : ℝ) : Prop := w - r + τ' ≤ w

theorem K80_4_iff (w r τ' : ℝ) : K80_4 w r τ' ↔ τ' ≤ r :=
  ⟨fun h => by unfold K80_4 at h; linarith, fun h => (CourtsItems.treatment_award_not_over (v := 0) h).1⟩

def K80_5 (C : Contract W) (ω : W.Being → ℝ) : Prop := Contract.ExactRule C ω

theorem K80_5_iff (ω : W.Being → ℝ) (hω : ∀ b, 0 ≤ ω b) (b₀ : W.Being) :
    K80_5 C ω ↔ ∃ κ, 0 ≤ κ ∧ ∀ b, ω b = κ * C.chance b :=
  Contract.exact_iff_proportional ω hω b₀

end K80

section K81

variable {move : C.Law → C.Task → C.Level → C.Law} {can : C.Level → C.Task → Prop}

def K81_1 (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop) (l : C.Law) : Prop :=
  C.SubsidiaryCapable move can l

theorem K81_1_imp {l : C.Law} (h : C.Justified l) (hR : Subsidiarity.Reassign C move can)
    (hH : Subsidiarity.DevolutionC C move can) (hU : Subsidiarity.UnableC C move can) : K81_1 move can l :=
  Subsidiarity.Justified.subsidiaryCapable h hR hH hU

def K81_2 {seat : C.Level → Place} {site : C.Task → Place} (l : C.Law) (t : C.Task) : Prop :=
  seat (C.assigned l t) = site t

theorem K81_2_imp {seat : C.Level → Place} {site : C.Task → Place} {resp : C.Task → ℝ}
    {dist : Place → Place → ℝ} (hD : Subsidiarity.Delay C can seat site resp dist)
    {l : C.Law} (hs : C.SubsidiaryCapable move can l) {t : C.Task}
    (hfar : ∀ j, seat j ≠ site t → resp t < dist (seat j) (site t) / Subsidiarity.lightSpeed) :
    K81_2 (seat := seat) (site := site) l t :=
  ReadingsDerived.decides_at_site_capable hD hs hfar

def K81_3 (lU : C.Law) : Prop := ¬ C.Justified lU

theorem K81_3_imp {G : Cyberspace.Geography W} {pol : G.Site → G.Polity} (hP : G.Partition pol) {k t : W.Being}
    {lU lH : C.Law} {jU : G.Polity} (hjU : ∀ y ∈ G.hw k, pol y ≠ jU) {x : G.Site} (hx : x ∈ G.hw k)
    (harm : Contract.HarmInBadHands C lU lH k t) (hf : lH ∈ C.feasible) : K81_3 lU :=
  Cyberspace.unreached_rule_rejected hP hjU hx harm hf

def K81_3court {G : Cyberspace.Geography W} (lvl : G.Polity → C.Level) (b : W.Being) : Prop :=
  ∃ j, b ∈ C.scope (lvl j)

theorem K81_3court_imp {G : Cyberspace.Geography W} {lvl : G.Polity → C.Level} (hR : Cyberspace.Reach C G lvl)
    {pol : G.Site → G.Polity} (hP : G.Partition pol) {b : W.Being} (hb : (G.hw b).Nonempty) :
    K81_3court lvl b :=
  Cyberspace.court_for_every_being hR hP hb

end K81

def K83_1 (V : Levels C) {site : C.Task → Place} (l : C.Law) (t : C.Task) : Prop :=
  V.seat (C.assigned l t) = site t

theorem K83_1_imp (V : Levels C) {delay : Place → Place → ℝ} {site : C.Task → Place}
    {response : C.Task → ℝ} (hD : International.RoundTrip C V delay site response)
    (hU : International.UnableBeaten C V) {l : C.Law} (hl : C.Justified l) {t : C.Task}
    (hfast : ∀ q, q ≠ site t → response t < delay (site t) q + delay q (site t)) :
    K83_1 V (site := site) l t :=
  Space.Justified.review_at_site V hD hU hl hfast

section K84

def K84_1 (lU : C.Law) : Prop := ¬ C.Justified lU

theorem K84_1_imp {G : Cyberspace.Geography W} {pol : G.Site → G.Polity} (hP : G.Partition pol)
    {k t : W.Being} {lU lH : C.Law} {jU : G.Polity} (hjU : ∀ y ∈ G.hw k, pol y ≠ jU) {x : G.Site} (hx : x ∈ G.hw k)
    (harm : Contract.HarmInBadHands C lU lH k t) (hf : lH ∈ C.feasible) : K84_1 lU :=
  ConflictOfLaws.unreached_forum_rejected hP hjU hx harm hf

def K84_2 {ι : Type*} (f : ι → ℝ) (d d₀ : ι) : Prop := f d < f d₀

theorem K84_2_imp {ι : Type*} {D : Set ι} {f : ι → ℝ} {d d₀ : ι} (hmin : ∀ j ∈ D, f d ≤ f j) {j : ι}
    (hj : j ∈ D) (hlax : f j < f d₀) : K84_2 f d d₀ :=
  ConflictOfLaws.registry_fixes_forum hmin hj hlax

def K84_4 (lU : C.Law) : Prop := ¬ C.Justified lU

theorem K84_4_imp {k t : W.Being} {lU lC : C.Law} (h : Contract.Harms C k t lU lC) (hk : W.actor k)
    (hf : lC ∈ C.feasible) : K84_4 lU :=
  ConflictOfLaws.unconditional_recognition_rejected h hk hf

def K84_4m (eF eD L k : ℝ) : Prop := eF * L < eD * L + k

theorem K84_4m_imp {eF eD L k : ℝ} (hk : 0 < k) (he : eF ≤ eD) (hL : 0 ≤ L) : K84_4m eF eD L k :=
  ConflictOfLaws.merits_review_waste hk he hL

def K84_4r (lA : C.Law) : Prop := ¬ C.Justified lA

theorem K84_4r_imp {x y : W.Being} {g h : ℝ} {lA lT : C.Law} (hS : ConflictOfLaws.LossyShift C x y g h lA lT)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g) (hgh : g < h) (hx : W.actor x)
    (hf : lT ∈ C.feasible) : K84_4r lA :=
  ConflictOfLaws.refusal_rejected hS hxy hch hg hgh hx hf

def K84_5 (lR : C.Law) : Prop := ¬ C.Justified lR

theorem K84_5_imp {lR lD lB : C.Law} (hB : lB ∈ C.feasible) (hsup : C.Superior lB lD)
    (hle : ∀ s b, C.welfare lR s b ≤ C.welfare lD s b) : K84_5 lR :=
  ConflictOfLaws.no_recognition_through_another hB hsup hle

def K84_6 (g h : ℝ) : Prop := ∃ ρ, h ≤ ρ ∧ ρ ≤ g

theorem K84_6_iff (g h : ℝ) : K84_6 g h ↔ h ≤ g := ConflictOfLaws.award_agreed_iff g h

def K84_6u (lA : C.Law) : Prop := ¬ C.Justified lA

theorem K84_6u_imp {x y : W.Being} {g h : ℝ} {lA lT : C.Law}
    (hT : Contracts.ExploitativeTerm C x y g h lA lT) (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g)
    (hgh : g < h) (hx : W.actor x) (hf : lT ∈ C.feasible) : K84_6u lA :=
  ConflictOfLaws.unread_award_not_justified hT hxy hch hg hgh hx hf

end K84

section K85

variable {move : C.Law → C.Task → C.Level → C.Law} {can : C.Level → C.Task → Prop}

def K85_1 (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop) (l : C.Law) (t : C.Task) :
    Prop :=
  (∀ k, C.smaller (C.assigned l t) k → can k t → ∀ l', Contract.OperatesAs C l' (move l t k) → ¬ C.Justified l') ∧
    (∀ j, C.smaller j (C.assigned l t) → can j t → ∀ l', Contract.OperatesAs C l' (move l t j) → ¬ C.Justified l')

theorem K85_1_imp (hR : Subsidiarity.Reassign C move can) (hH : Subsidiarity.DevolutionC C move can)
    (hU : Subsidiarity.UnableC C move can) {l : C.Law} (hJ : C.Justified l) (t : C.Task) : K85_1 move can l t :=
  FederalCourts.supremacy_within_task hR hH hU hJ t

def K85_2 (l' : C.Law) : Prop := ¬ C.Justified l'

theorem K85_2_imp (hR : Subsidiarity.Reassign C move can) (hU : Subsidiarity.UnableC C move can) {l : C.Law}
    (hl : l ∈ C.feasible) (hsub : C.SubsidiaryCapable move can l) {t : C.Task} {j : C.Level}
    (hj : C.smaller j (C.assigned l t)) (hcj : can j t) {l' : C.Law} (ho : Contract.OperatesAs C l' (move l t j)) :
    K85_2 l' :=
  FederalCourts.lower_yields_within_task hR hU hl hsub hj hcj ho

variable {l l' : C.Law}

def K85_3 (l l' : C.Law) : Prop := C.Superior l' l

theorem K85_3_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e a r eH : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = e * (1 - a * r) * case b ∧
      Lex.Courts.mass C R.wrong' b = eH * case b)
    (hE : eH ≤ e * (1 - a * r)) (hpos : 0 < (e * (1 - a * r) - eH) * R.stake case) :
    K85_3 l l' ↔ R.burden ≤ (e * (1 - a * r) - eH) * R.stake case :=
  reformRates_iff R hp hc h hE hpos

def K85_4 (l l' : C.Law) : Prop := C.Superior l' l

theorem K85_4_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ p : ℝ} (hp0 : 0 ≤ p) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + p * (1 - e₀)) * case b ∧
      Lex.Courts.mass C R.wrong' b = e₀ * case b)
    (hpos : 0 < p * (1 - e₀) * R.stake case) :
    K85_4 l l' ↔ R.burden ≤ p * (1 - e₀) * R.stake case :=
  reformRates_iff' R hp hc h (by nlinarith [mul_nonneg hp0 (by linarith : (0 : ℝ) ≤ 1 - e₀)]) (by ring) hpos

def K85_4judge (l : C.Law) (s : C.State) (b : W.Being) (dev : C.Action) : Prop := C.act l s b ≠ dev

theorem K85_4judge_imp {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {dev comply : C.Action} {g ρ P : ℝ}
    (hpay : C.payoffIf l s b dev = C.payoffIf l s b comply + g - ρ * P) (hlt : g < ρ * P) :
    K85_4judge l s b dev :=
  FederalCourts.audited_judge_complies hb hs hpay hlt

def K85_5 (l : C.Law) (s : C.State) (j : W.Being) (merits : C.Action) : Prop := C.act l s j ≠ merits

theorem K85_5_imp {l : C.Law} {s : C.State} {j : W.Being} {m : C.Action} (hj : W.actor j) (hs : C.selfish s j)
    (h : HasStake C l s j m) : K85_5 l s j m :=
  h.not_merits hj hs

end K85

section K86

variable {l l' : C.Law}

def K86 (l l' : C.Law) : Prop := C.Superior l' l

theorem K86_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p β q r : ℝ} (hp0 : 0 ≤ p) (hβ : 0 ≤ β) (hq : q ≤ 1) (hr : 0 ≤ r)
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = p * β * case b ∧
      Lex.Courts.mass C R.wrong' b = FederalCourts.collateralRate p β q r * case b)
    (hpos : 0 < p * β * (1 - q) * r * R.stake case) :
    K86 l l' ↔ R.burden ≤ p * β * (1 - q) * r * R.stake case := by
  have hg := FederalCourts.collateral_gap p β q r
  have hnn : 0 ≤ p * β * (1 - q) * r :=
    mul_nonneg (mul_nonneg (mul_nonneg hp0 hβ) (by linarith)) hr
  exact reformRates_iff' R hp hc h (by linarith) (by rw [hg]) hpos

end K86

end Courts
end Qual
end Clauses
end Lex
