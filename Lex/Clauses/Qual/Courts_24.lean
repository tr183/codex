import Lex.Clauses.Qual.FeaturesCourts
import Lex.Checks
import Lex.Administration
import Lex.Regulation
import Lex.Elections
import Lex.SettledFamilies

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Courts

variable {W : World} {C : Contract W}

section K75

def K75_1 (holder : C.Office → W.Being) (K : Control C) (l : C.Law) : Prop := C.CheckedC holder K l

theorem K75_1_imp {holder : C.Office → W.Being} {K : Control C} {l : C.Law} (h : C.Justified l)
    (P : Checks.CheckPremiseC C holder K) : K75_1 holder K l :=
  Checks.justified_checkedC h P

def K75_1a (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) (l : C.Law) : Prop :=
  l ∉ Contract.OrderL C I t rules

theorem K75_1a_imp {I : Institutions C} {t : ℝ} {rules : List (Set C.Law)} {l l' : C.Law}
    (hl' : l' ∈ C.feasible) (hR : ∀ R ∈ rules, l' ∈ R) (hpb : C.ParetoBetter l' l) : K75_1a I t rules l :=
  Contract.not_mem_orderL_of_better hl' hR hpb

def K75_4a (lAge : C.Law) : Prop := ¬ C.Justified lAge

theorem K75_4a_imp {lAge lTest : C.Law} (X : Elections.Proxy C lAge lTest) (hle : ∀ b, X.c b ≤ X.m b)
    {b₀ : W.Being} (hlt : X.c b₀ < X.m b₀) (hT : lTest ∈ C.feasible) [Nonempty C.State] : K75_4a lAge :=
  X.age_not_justified hle hlt hT

def K75_4b (l l' : C.Law) : Prop := C.Superior l l'

theorem K75_4b_imp {l l' : C.Law} (D : Elections.Drawing C l l') (hG : BadMinority C) {ind inc : W.Being}
    (hind : W.actor ind) (hinc : W.actor inc)
    (hE : D.E = fun s => C.bad s ind) (hE' : D.E' = fun s => C.selfish s inc) {b₀ : W.Being}
    (hb₀ : 0 < D.harm b₀) : K75_4b l l' :=
  D.independent_superior hG hind hinc hE hE' hb₀

def K75_5 (lP : C.Law) : Prop := ¬ C.Justified lP

open Classical in

theorem K75_5_imp {lA lP : C.Law} {G : Finset W.Being} {x : W.Being} {κ : ℝ}
    (hx : W.actor x) (hκ : 0 < κ) (hG : G.Nonempty) (hlA : lA ∈ C.feasible)
    (hcost : ∀ s, ∀ b ∈ G, C.welfare lP s b = C.welfare lA s b - if C.bad s x then κ else 0)
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lA s b) : K75_5 lP :=
  Administration.popular_standing_not_justified hx hκ hG hlA hcost hout

def K75_5assoc (n : ℕ) (q h F k : ℝ) : Prop := F + k * n < q * h * n

theorem K75_5assoc_imp {n : ℕ} {q h F k : ℝ} (hk : k < q * h) (hn : F / (q * h - k) < n) :
    K75_5assoc n q h F k :=
  Administration.association_sues hk hn

def K75_6 (l : C.Law) (s : C.State) (x : W.Being) (sue : C.Action) : Prop := C.act l s x ≠ sue

theorem K75_6_imp {l : C.Law} {s : C.State} {x : W.Being} (hx : W.actor x) (hs : C.selfish s x)
    (hgood : ¬ C.bad s x) {sue stay : C.Action} {a cf : ℝ}
    (hsue : C.payoffIf l s x sue = a - cf + C.malice l s x) (hstay : C.payoffIf l s x stay = a) (hcf : 0 < cf) :
    K75_6 l s x sue :=
  Administration.unaffected_good_no_suit hx hs hgood hsue hstay hcf

variable {l l' : C.Law}

def K75_7 (l l' : C.Law) : Prop := C.Superior l' l

theorem K75_7_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ e₁ : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = e₀ * case b ∧ Lex.Courts.mass C R.wrong' b = e₁ * case b)
    (he : e₁ ≤ e₀) (hpos : 0 < (e₀ - e₁) * R.stake case) :
    K75_7 l l' ↔ R.burden ≤ (e₀ - e₁) * R.stake case :=
  reformRates_iff R hp hc h he hpos

def K75_7d (l l' : C.Law) : Prop := ¬ C.Superior l' l

theorem K75_7d_imp (R : Lex.Courts.Reform C l l') {case : W.Being → ℝ} (hc : 0 ≤ R.stake case) {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = E * case b ∧ Lex.Courts.mass C R.wrong' b = E' * case b)
    (hE : E ≤ E') (hcost : 0 < R.burden) : K75_7d l l' :=
  Regulation.discretionary_inaction_not_superior R hc h hE hcost

end K75

section K76

variable {l l' : C.Law}

def K76_1 (p β eA eC : ℝ) : Prop := Lex.Courts.finalErr p eC < Lex.Courts.finalErr (p + (1 - p) * β) eA

theorem K76_1_imp {p β eA eC : ℝ} (hp1 : p < 1) (hβ : 0 < β) (heC : eC ≤ eA) (heA : eA < 1) :
    K76_1 p β eA eC :=
  Administration.own_power_de_novo hp1 hβ heC heA

def K76_2 (l l' : C.Law) : Prop := C.Superior l' l

theorem K76_2_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {pA eA pC eC : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = Lex.Courts.finalErr pA eA * case b ∧
      Lex.Courts.mass C R.wrong' b = Lex.Courts.finalErr pC eC * case b)
    (hE : Lex.Courts.finalErr pC eC ≤ Lex.Courts.finalErr pA eA)
    (hpos : 0 < (Lex.Courts.finalErr pA eA - Lex.Courts.finalErr pC eC) * R.stake case) :
    K76_2 l l' ↔ R.burden ≤ (Lex.Courts.finalErr pA eA - Lex.Courts.finalErr pC eC) * R.stake case :=
  reformRates_iff R hp hc h hE hpos

def K76_2b {ι : Type*} (t : Finset ι) (p g : ι → ℝ) (w c : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, Chooser φ → ∑ i ∈ t, p i * φ (w - c + g i) ≤ φ w

theorem K76_2b_imp {ι : Type*} (t : Finset ι) (p g : ι → ℝ) (hp : ∀ i ∈ t, 0 ≤ p i)
    (h1 : ∑ i ∈ t, p i = 1) {w c : ℝ} (hg : ∑ i ∈ t, p i * g i ≤ c) : K76_2b t p g w c :=
  fun _ hφ => SettledFamilies.unshown_condition t p g hp h1 hg hφ

def K76_3 (l l' : C.Law) : Prop := C.Superior l' l

theorem K76_3_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = E * case b ∧ Lex.Courts.mass C R.wrong' b = E' * case b)
    (hE : E' ≤ E) (hpos : 0 < (E - E') * R.stake case) :
    K76_3 l l' ↔ R.burden ≤ (E - E') * R.stake case :=
  reformRates_iff R hp hc h hE hpos

end K76

section K77

variable {l l' : C.Law}

def K77_3 (l l' : C.Law) : Prop := C.Superior l' l

theorem K77_3_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p β e : ℝ} (hp1 : p < 1) (hβ : 0 < β) (he1 : e < 1)
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = Lex.Courts.finalErr (p + (1 - p) * β) e * case b ∧
      Lex.Courts.mass C R.wrong' b = Lex.Courts.finalErr p e * case b)
    (hpos : 0 < (Lex.Courts.finalErr (p + (1 - p) * β) e - Lex.Courts.finalErr p e) * R.stake case) :
    K77_3 l l' ↔
      R.burden ≤ (Lex.Courts.finalErr (p + (1 - p) * β) e - Lex.Courts.finalErr p e) * R.stake case :=
  reformRates_iff R hp hc h (Regulation.separation_lowers_error hp1 hβ he1).le hpos

end K77

def K78_2 (c e v S cB : ℝ) : Prop := c + e * v ≤ min v (e * S + cB)

theorem K78_2_iff {c e v S cB : ℝ} (hS : v ≤ e * S + cB) : K78_2 c e v S cB ↔ c ≤ (1 - e) * v :=
  Regulation.preenforcement_of_high_sanction hS

def K78_3 (eN eL H Wt : ℝ) : Prop := eL * H + Wt < eN * H

theorem K78_3_iff (eN eL H Wt : ℝ) : K78_3 eN eL H Wt ↔ Wt < (eN - eL) * H := Regulation.ripe_iff eN eL H Wt

def K78_4 (m c d : ℝ) : Prop := (1 - m) * c + d < c

theorem K78_4_iff (m c d : ℝ) : K78_4 m c d ↔ d < m * c := Regulation.finality_iff m c d

end Courts
end Qual
end Clauses
end Lex
