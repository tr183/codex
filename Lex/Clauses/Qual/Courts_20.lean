import Lex.Clauses.Qual.FeaturesCourts
import Lex.Torts
import Lex.Litigation
import Lex.ProcedureError
import Lex.SettledFamilies

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Courts

variable {W : World} {C : Contract W}

section K56

def K56_2 (p w h : ℝ) : Prop := ∀ φ : ℝ → ℝ, Chooser φ → p * φ (w - h) + (1 - p) * φ w ≤ φ w

theorem K56_2_imp {p w h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) : K56_2 p w h :=
  fun _ hφ => Torts.full_compensation hφ hp hh

def K56_3 (lJ lM : C.Law) : Prop := C.Superior lM lJ ∧ ¬ C.Justified lJ

theorem K56_3_imp {X : Type*} [LinearOrder X] [OrderBot X] {c π : X → ℝ} {h : ℝ} (h0 : 0 ≤ h)
    (hc : StrictMono c) (hpays : ∃ y, Torts.socialCost c π h y < Torts.socialCost c π h ⊥) {lJ lM : C.Law}
    {G : Finset W.Being} {base : W.Being → ℝ}
    {i : W.Being} (hi : W.actor i) {care : C.Action → X} (hcare : Function.Surjective care) {r : C.State → ℝ}
    (hpay : ∀ s a, C.payoffIf lJ s i a = r s - Torts.cappedCost c π h 0 (care a))
    (hR : Torts.Reciprocal C G lJ base fun s => Torts.socialCost c π h (care (C.act lJ s i)))
    {xs : X} (hxs : Torts.EfficientCare c π h xs) (hI : Torts.Insured C G lM base (Torts.socialCost c π h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lM s b = C.welfare lJ s b) (hG : G.Nonempty) (hlM : lM ∈ C.feasible) :
    K56_3 lJ lM :=
  Torts.assetless_not_justified h0 hc hpays hi hcare hpay hR hxs hI hout hG hlM

def K56_3ai (l l' : C.Law) : Prop := C.Superior l' l ∧ ¬ C.Justified l

theorem K56_3ai_imp {l l' : C.Law} {k : W.Being} {R : Finset W.Being} {y d : ℝ}
    (hC : Torts.Compensation C l l' k R y d) (heq : ∀ v ∈ R, C.chance v = C.chance k)
    (hgain : Contract.mass C * d < ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * (C.welfare l' s v - C.welfare l s v))
    (hl' : l' ∈ C.feasible) : K56_3ai l l' :=
  Torts.controller_superior hC heq hgain hl'

def K56_4 (m D A : ℝ) : Prop := 0 < 0 + m - min D A

theorem K56_4_iff (m D A : ℝ) : K56_4 m D A ↔ min D A < m :=
  ⟨fun h => by unfold K56_4 at h; linarith, fun h => (Torts.malice_and_damages (g := 0) (h := 0)).2.2 h⟩

def K56_5 (lN : C.Law) : Prop := ¬ C.Justified lN

theorem K56_5_imp {u : ℝ → ℝ} {a b sN sE uN uE : ℝ} (hab : a < b) (hsE : 0 < sE)
    (hsN : 0 ≤ sN) (huE : HasDerivAt u uE sE) (huN : HasDerivAt u uN sN)
    (hN : ∀ s, 0 ≤ s → u s - s * a ≤ u sN - sN * a) (hE : ∀ s, 0 ≤ s → u s - s * b ≤ u sE - sE * b)
    {G : Finset W.Being} {base : W.Being → ℝ} {lN lS : C.Law}
    (hR : Torts.Reciprocal C G lN base fun _ => -(u sN - sN * b))
    (hI : Torts.Insured C G lS base (-(u sE - sE * b))) (hout : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lN s b)
    (hG : G.Nonempty) (hst : C.states.Nonempty) (hlS : lS ∈ C.feasible) : K56_5 lN :=
  (Torts.negligence_activity_not_justified hab hsE hsN huE huN hN hE hR hI hout hG hst hlS).2

end K56

section K57

def K57_1 (l : C.Law) (s : C.State) (p : W.Being) (stay : C.Action) : Prop := C.act l s p ≠ stay

theorem K57_1_imp {l : C.Law} {s : C.State} {p : W.Being} (hp : W.actor p) (hs : C.selfish s p)
    {sue stay : C.Action} {a J cp : ℝ} (hsue : C.payoffIf l s p sue = a + J - cp) (hstay : C.payoffIf l s p stay = a)
    (hJ : cp < J) : K57_1 l s p stay :=
  Litigation.selfish_sues hp hs hsue hstay hJ

def K57_2 (l : C.Law) : Prop := ¬ C.Justified l

theorem K57_2_imp {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w : ι → ℝ}
    {κ : C.State → ℝ} {J Δ cp cd cs : ι → ℝ} {τ : ℝ} {l l' : C.Law} [Nonempty C.State]
    (h : Contract.Selects C G I w (fun i => Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) κ l
      (Litigation.suesWith J cp τ))
    (h' : Contract.Selects C G I w (fun i => Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) κ l'
      (Selection.best fun i => Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)))
    (hw : ∀ i ∈ I, 0 ≤ w i) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {i₀ : ι} (hi : i₀ ∈ I)
    (hw₀ : 0 < w i₀)
    (hm : Selection.Mismatch (fun i => Litigation.socialValue (Δ i) (cp i) (cd i) (cs i))
      (Litigation.suesWith J cp τ) i₀)
    (hS : Contract.SharesGain C G l l') : K57_2 l :=
  Litigation.suit_fee_not_justified_of_sharesGain h h' hw hout hi hw₀ hm hS

def K57_3 {ι : Type*} (t : Finset ι) (p g : ι → ℝ) (w c : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, Chooser φ → ∑ i ∈ t, p i * φ (w - c + g i) ≤ φ w

theorem K57_3_imp {ι : Type*} (t : Finset ι) (p g : ι → ℝ) (hp : ∀ i ∈ t, 0 ≤ p i)
    (h1 : ∑ i ∈ t, p i = 1) {w c : ℝ} (hg : ∑ i ∈ t, p i * g i ≤ c) : K57_3 t p g w c :=
  fun _ hφ => SettledFamilies.unshown_condition t p g hp h1 hg hφ

end K57

section K58

open Classical

variable {p d : W.Being} {win : C.State → Prop} {ap ad x cp cd S : ℝ} {lT lS : C.Law}

def K58_1 (lT lS : C.Law) : Prop := C.Superior lS lT

theorem K58_1_imp (hT : Litigation.Trial C p d win ap ad x cp cd lT) (hS : Litigation.Settled C p d ap ad S lS)
    (hpd : p ≠ d) (hlo : Litigation.pWin C win * x - Contract.mass C * cp ≤ Contract.mass C * S)
    (hhi : Contract.mass C * S ≤ Litigation.pWin C win * x + Contract.mass C * cd)
    (hout : ∀ s b, b ≠ p → b ≠ d → C.welfare lT s b ≤ C.welfare lS s b) (hc : 0 < Contract.mass C * (cp + cd)) :
    K58_1 lT lS :=
  Litigation.settlement_superior hT hS hpd hlo hhi hout hc

def K58_2 (lT : C.Law) : Prop := ¬ C.Justified lT

theorem K58_2_imp (hT : Litigation.Trial C p d win ap ad x cp cd lT) (hS : Litigation.Settled C p d ap ad S lS)
    (hpd : p ≠ d) (hlo : Litigation.pWin C win * x - Contract.mass C * cp ≤ Contract.mass C * S)
    (hhi : Contract.mass C * S ≤ Litigation.pWin C win * x + Contract.mass C * cd)
    (hout : ∀ s b, b ≠ p → b ≠ d → C.welfare lT s b ≤ C.welfare lS s b) (hc : 0 < Contract.mass C * (cp + cd))
    (hf : lS ∈ C.feasible) : K58_2 lT :=
  Litigation.trial_not_justified hT hS hpd hlo hhi hout hc hf

def K58_3 (lB lP : C.Law) : Prop := C.Superior lP lB

theorem K58_3_imp {x t : W.Being} {k : ℝ} {dmg : C.State → ℝ} {lB lP : C.Law}
    (h : Litigation.Release C x t k dmg lB lP) (hxt : x ≠ t) (hch : C.chance x = C.chance t)
    (hk : 0 ≤ k) (hd : ∃ s, 0 < dmg s) : K58_3 lB lP :=
  h.superior hxt hch hk hd

end K58

section K59

def K59_2 (lK lE : C.Law) : Prop := ¬ C.Superior lE lK

theorem K59_2_imp {G : Finset W.Being} {lK lE : C.Law} {t : ℝ}
    (hout : ∀ s b, b ∉ G → C.welfare lE s b = C.welfare lK s b) (hfloor : ∀ s b, b ∈ G → t ≤ C.welfare lK s b)
    (hbelow : ∃ s, ∃ b ∈ G, C.welfare lE s b < t) : K59_2 lK lE :=
  Litigation.cap_not_beaten hout hfloor hbelow

def K59_3 (q x cp cd : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, Chooser φ → q * φ x + (1 - q) * φ (-(cp + cd)) ≤ q * φ (x - cp) + (1 - q) * φ (-cp)

theorem K59_3_imp {q x cp cd : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : 0 ≤ x) (hcp : 0 ≤ cp) (hcd : 0 ≤ cd)
    (hw : q * cp ≤ (1 - q) * cd) : K59_3 q x cp cd :=
  fun _ hφ => Litigation.english_riskier hφ hq0 hq1 hx hcp hcd hw

def K59_4 (p G kA F : ℝ) (abuse : Prop) [Decidable abuse] : Prop :=
  ProcedureError.Appeals p G kA (if abuse then F else 0) ↔ ProcedureError.Appeals p G kA 0

theorem K59_4_imp {p G kA F : ℝ} (abuse : Prop) [Decidable abuse] (hna : ¬ abuse) : K59_4 p G kA F abuse :=
  ProcedureError.abuse_charge_no_chill abuse hna

end K59

section K60

def K60_2 (l : C.Law) (s : C.State) (x : W.Being) (silent : C.Action) : Prop := C.act l s x ≠ silent

theorem K60_2_imp {l : C.Law} {s : C.State} {x : W.Being} (hx : W.actor x) (hs : C.selfish s x)
    {disclose silent : C.Action} {v b : ℝ} (hd : C.payoffIf l s x disclose = v) (hsil : C.payoffIf l s x silent = b)
    (hvb : b < v) : K60_2 l s x silent :=
  Litigation.selfish_discloses hx hs hd hsil hvb

def K60_3 (l l' : C.Law) (s : C.State) (b : W.Being) : Prop := C.welfare l s b = C.welfare l' s b

theorem K60_3_imp (F : Windfalls C) {l l' : C.Law} {s : C.State} {b : W.Being} {g : ℝ}
    (hgets : F.gets l s b = F.gets l' s b + g) (hwind : F.windfall l s b = F.windfall l' s b + g) :
    K60_3 l l' s b :=
  Contract.welfare_eq_of_windfall F hgets hwind

end K60

end Courts
end Qual
end Clauses
end Lex
