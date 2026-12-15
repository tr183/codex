import Lex.Clauses.Qual.FeaturesTax
import Lex.Tax
import Lex.TaxBases
import Lex.DoubleDistortion
import Lex.Subsidiarity
import Lex.Property
import Lex.SettledFamilies

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Tax

open Contract

variable {W : World} {C : Contract W}

section X1

open Lex.Tax

def X1_2 (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (vL vH : ℝ → ℝ) (E : ℝ)
    (alloc : C.Law → Alloc) : Prop :=
  ∀ l, C.Justified l → Admissible vL vH (wt C G ty false) (wt C G ty true) E (alloc l) →
    wt C G ty false * ((alloc l).cL - (alloc l).yL) + wt C G ty true * ((alloc l).cH - (alloc l).yH) + E = 0

theorem X1_2_iff [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → Bool} {vL vH : ℝ → ℝ} {E : ℝ}
    {alloc : C.Law → Alloc} {yLs yHs : ℝ} (hT : TwoTypes C G ty vL vH E alloc) (hS : Screening vL vH yLs yHs) :
    X1_2 C G ty vL vH E alloc ↔ True :=
  ⟨fun _ => trivial, fun _ _ h hA => (Justified.mirrlees hT hS h hA).2.2.1⟩

end X1

section X15

open Lex.DoubleDistortion

def X1_5 {Θ : Type*} [Fintype Θ] {G : Finset W.Being} {ty : W.Being → Θ} {v : Θ → ℝ → ℝ} {Y : Set ℝ}
    {w : Θ → ℝ} {E : ℝ} {Rules : Set (ℝ → ℝ)} (P : TaxRule C G ty v Y w E Rules) : Prop :=
  ∀ l, C.Justified l → SelfSelects v Y (P.regime l) → Budget w E (P.regime l) →
    ∀ bₑ ∈ Rules, burden w (P.regime l).b (P.regime l).y ≤ burden w bₑ (P.regime l).y

theorem X1_5_iff [Nonempty C.State] {Θ : Type*} [Fintype Θ] {G : Finset W.Being} {ty : W.Being → Θ}
    {v : Θ → ℝ → ℝ} {Y : Set ℝ} {w : Θ → ℝ} {E : ℝ} {Rules : Set (ℝ → ℝ)} (P : TaxRule C G ty v Y w E Rules)
    (hG : G.Nonempty) : X1_5 P ↔ True :=
  ⟨fun _ => trivial, fun _ _ h hS hB _ hb => Justified.efficient_rule P hG h hS hB hb⟩

end X15

def X16_1 (C : Contract W) : Prop :=
  ∀ l l' : C.Law, (l ∈ C.feasible ↔ l' ∈ C.feasible) → (∀ s b, C.welfare l s b = C.welfare l' s b) →
    (C.Justified l ↔ C.Justified l')

theorem X16_1_iff : X16_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ hf hw => SettledFamilies.justified_iff_of_welfare_eq hf hw⟩

section X3

open Lex.MarketFailures

def LeavesHarmUncharged (C : Contract W) (G : Finset W.Being) (l : C.Law) : Prop :=
  ∃ (lp : C.Law) (b : W.Being) (lvl : C.Action → ℝ) (π H : ℝ → ℝ) (κ qs : ℝ),
    Externality C G l lp b lvl π H κ qs ∧ lp ∈ C.feasible

def X3_1 (C : Contract W) (G : Finset W.Being) : Prop :=
  ∀ l, C.Justified l → ¬ LeavesHarmUncharged C G l

theorem X3_1_iff {G : Finset W.Being} (hTU : TU C G) : X3_1 C G ↔ True :=
  ⟨fun _ => trivial, fun _ _ h ⟨_, _, _, _, _, _, _, hE, hlp⟩ => hE.not_justified hTU hlp h⟩

def X3_4 (C : Contract W) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop)
    (t : C.Task) : Prop :=
  ∀ l, C.Justified l →
    Capable C move can (C.assigned l t) t ∧ ∀ j, C.smaller j (C.assigned l t) → ¬ Capable C move can j t

theorem X3_4_iff {move : C.Law → C.Task → C.Level → C.Law} {can : C.Level → C.Task → Prop} (t : C.Task)
    (hR : Subsidiarity.Reassign C move can) (hH : Subsidiarity.DevolutionC C move can)
    (hU : Subsidiarity.UnableC C move can) : X3_4 C move can t ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => Subsidiarity.Justified.subsidiaryCapable h hR hH hU t⟩

end X3

section X4

def X4_3 (τ : ℝ) : Prop := τ = 1

theorem X4_3_iff [Nonempty C.State] {G : Finset W.Being} {inh : ℝ → C.Law} {e : ℝ} {A : W.Being → ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inh τ) s b =
      e + (1 - τ) * A b + τ * ((∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c))
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inh τ) s b = C.welfare (inh τ') s b)
    (hne : ∃ b ∈ G, A b ≠ (∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c)
    (hf : ∀ τ, inh τ ∈ C.feasible) (τ : ℝ) :
    X4_3 τ ↔ C.JustifiedWithin (Set.range inh) (inh τ) :=
  (within_family_iff inh hf (fun _ hτ' => Lex.Tax.inheritance_equalize_superior hin hout hτ' hne) τ).symm

def X4_4 {C : Contract W} (lt l : C.Law) : Prop := l = lt

theorem X4_4_iff {lp lt : C.Law} {owner later : W.Being} {u p : ℝ → ℝ} {R : ℝ} {lvl : C.Action → ℝ}
    (hP : Property.PresentOwnership C lp lt owner later u p R lvl) (hlt : lt ∈ C.feasible) (hlp : lp ∈ C.feasible)
    {l : C.Law} (hl : l = lt ∨ l = lp) : X4_4 lt l ↔ C.JustifiedWithin {lt, lp} l :=
  (within_pair_iff hlt hlp (Property.trusteeship_superior hP) hl).symm

def X4_7 {C : Contract W} (lOpt l : C.Law) : Prop := l = lOpt

theorem X4_7_iff {lOpt lNone : C.Law} (h k : W.Being → ℝ)
    (hw : ∀ s b, C.welfare lOpt s b = C.welfare lNone s b + max (h b - k b) 0) {i : W.Being} (hi : k i < h i)
    (s : C.State) (hOpt : lOpt ∈ C.feasible) (hNone : lNone ∈ C.feasible) {l : C.Law} (hl : l = lOpt ∨ l = lNone) :
    X4_7 lOpt l ↔ C.JustifiedWithin {lOpt, lNone} l :=
  (within_pair_iff hOpt hNone (SettledFamilies.option_superior h k hw hi s hOpt).1 hl).symm

end X4

section X14

open Lex.TaxBases Lex.Tax

def X14_2 (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (vL vH h : ℝ → ℝ) (p E xo : ℝ)
    (alloc : C.Law → SAlloc) : Prop :=
  ∀ l, C.Justified l → SAdmissible vL vH h h (wt C G ty false) (wt C G ty true) p E (alloc l) →
    (alloc l).bL = xo ∧ (alloc l).bH = xo

theorem X14_2_iff [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → Bool} {vL vH h : ℝ → ℝ} {p E : ℝ}
    {alloc : C.Law → SAlloc} (P : TwoTypesX C G ty vL vH h p 0 E alloc) {xo : ℝ} (hxo0 : 0 ≤ xo)
    (hxo : ∀ x, x ≠ xo → h x - p * x < h xo - p * xo) : X14_2 C G ty vL vH h p E xo alloc ↔ True :=
  ⟨fun _ => trivial, fun _ _ hl hA => Justified.uniform_goods P hxo0 hxo hl hA⟩

end X14

end Tax
end Qual
end Clauses
end Lex
