import Lex.Clauses.Qual.FeaturesTax
import Lex.Tax
import Lex.RulesPresumptions
import Lex.Family
import Lex.Subsidiarity
import Lex.Cyberspace
import Lex.Polities
import Lex.Elections

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Tax

open Contract

variable {W : World} {C : Contract W}

section X8

def X8_1 (τ : ℝ) : Prop := τ = 1

theorem X8_1_iff [Nonempty C.State] {G : Finset W.Being} {inh : ℝ → C.Law} {e : ℝ} {A : W.Being → ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inh τ) s b =
      e + (1 - τ) * A b + τ * ((∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c))
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inh τ) s b = C.welfare (inh τ') s b)
    (hne : ∃ b ∈ G, A b ≠ (∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c)
    (hf : ∀ τ, inh τ ∈ C.feasible) (τ : ℝ) :
    X8_1 τ ↔ C.JustifiedWithin (Set.range inh) (inh τ) :=
  (within_family_iff inh hf (fun _ hτ' => Lex.Tax.inheritance_equalize_superior hin hout hτ' hne) τ).symm

open Lex.Tax in

def X8_4 (C : Contract W) (law : ℝ → ℝ → C.Law) : Prop :=
  ∀ t τ, 0 ≤ t → t ≤ 1 → 0 ≤ τ → τ ≤ 1 → C.Justified (law t τ) → τ = 1 ∧ t ≤ 1 / 2

open Lex.Tax in

theorem X8_4_iff [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → Bool} {xL xH AL AH : ℝ}
    {law : ℝ → ℝ → C.Law} (hT : Heirs C G ty xL xH AL AH law) (hA : AL < AH)
    (hX : 0 < wmean (wt C G ty false) (wt C G ty true) xL xH) : X8_4 C law ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ ht0 ht1 hτ0 hτ1 h => Justified.inheritance_over_income hT hA hX ht0 ht1 hτ0 hτ1 h⟩

open Lex.RulesPresumptions in

def X8_9 (w c q q' H : ℝ) : Prop := ∀ φ, Chooser φ → inq φ w c q' H ≤ lot φ w q H

open Lex.RulesPresumptions in

theorem X8_9_iff {w c q q' H : ℝ} (hc : 0 ≤ c) (hcH : c ≤ H) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hq' : 0 ≤ q')
    (hq'1 : q' ≤ 1) : X8_9 w c q q' H ↔ q * (H - c) ≤ q' * H :=
  rule_unanimous_iff hc hcH hq hq1 hq' hq'1

theorem X8_9_of_le {w c q q' H : ℝ} (hc : 0 ≤ c) (hcH : c ≤ H) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hq' : 0 ≤ q')
    (hq'1 : q' ≤ 1) (hqq : q ≤ q') : X8_9 w c q q' H :=
  (X8_9_iff hc hcH hq hq1 hq' hq'1).2 (by nlinarith)

end X8

def X13_1 {C : Contract W} (lT l : C.Law) : Prop := l = lT

theorem X13_1_iff {lD lT : C.Law} {r q : W.Being} {t : C.State → ℝ} (hrq : r ≠ q)
    (hch : C.chance r = C.chance q)
    (hr : ∀ s, C.welfare lT s r = C.welfare lD s r - t s) (hq : ∀ s, C.welfare lT s q = C.welfare lD s q + t s)
    (ht : ∀ s, 0 ≤ t s) (hmeans : ∀ s, C.welfare lD s q ≤ C.welfare lD s r - t s)
    (hrest : ∀ s b, b ≠ r → b ≠ q → C.welfare lD s b ≤ C.welfare lT s b)
    (hpos : ∃ s, 0 < t s ∧ C.welfare lD s q + t s ≤ C.welfare lD s r - t s)
    (hT : lT ∈ C.feasible) (hD : lD ∈ C.feasible) {l : C.Law} (hl : l = lT ∨ l = lD) :
    X13_1 lT l ↔ C.JustifiedWithin {lT, lD} l :=
  (within_pair_iff hT hD (Family.per_child_transfer hrq hch hr hq ht hmeans hrest hpos) hl).symm

section X10

open Lex.Tax

def UniformOnUnlike (C : Contract W) (luni : C.Law) : Prop :=
  ∃ (home : W.Being → Bool) (ν₁ ν₂ L₁ L₂ τ : ℝ) (lloc : C.Law),
    (∀ s b, C.welfare lloc s b = if home b then landW ν₁ L₁ 1 else landW ν₂ L₂ 0) ∧
    (∀ s b, C.welfare luni s b = if home b then landW ν₁ L₁ τ else landW ν₂ L₂ τ) ∧
    lloc ∈ C.feasible ∧ 1 < ν₁ ∧ ν₂ < 1 ∧ 0 < L₁ ∧ 0 < L₂ ∧ 0 ≤ τ ∧ τ ≤ 1 ∧
    Nonempty C.State ∧ (∃ b₁, home b₁ = true) ∧ ∃ b₂, home b₂ = false

def X10_2 (C : Contract W) : Prop := ∀ l, C.Justified l → ¬ UniformOnUnlike C l

theorem X10_2_iff : X10_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ h ⟨_, _, _, _, _, _, _, hloc, huni, hf, h1, h2, hL₁, hL₂, hτ0, hτ1, ⟨s₀⟩,
      ⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ =>
    uniform_land_not_justified hloc huni hf h1 h2 hL₁ hL₂ hτ0 hτ1 s₀ b₁ b₂ hb₁ hb₂ h⟩

end X10

section X11

open Lex.Tax

def IsRace (C : Contract W) (J : Type) [Fintype J] (lrace : C.Law) : Prop :=
  ∃ (home : W.Being → J) (a κ β ν tC : ℝ) (lco : C.Law),
    (∀ s b, C.welfare lrace s b = Wj a κ β ν (fun _ => tNash J κ β ν) (home b)) ∧
    (∀ s b, C.welfare lco s b = Wj a κ β ν (fun _ => tC) (home b)) ∧ lco ∈ C.feasible ∧ 0 < κ ∧ 1 < ν ∧
    tNash J κ β ν < tC ∧ Nonempty C.State ∧ Nonempty W.Being

def X11_5 (C : Contract W) (J : Type) [Fintype J] : Prop := ∀ l, C.Justified l → ¬ IsRace C J l

theorem X11_5_iff (J : Type) [Fintype J] [Nonempty J] : X11_5 C J ↔ True :=
  ⟨fun _ => trivial, fun _ _ h ⟨_, _, _, _, _, _, _, hrace, hco, hf, hκ, hν, htC, ⟨s₀⟩, ⟨b₀⟩⟩ =>
    Cyberspace.hosting_race_rejected hrace hco hf hκ hν htC s₀ b₀ h⟩

def X11_1 (C : Contract W) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop)
    (t : C.Task) : Prop :=
  ∀ l, C.Justified l →
    Capable C move can (C.assigned l t) t ∧ ∀ j, C.smaller j (C.assigned l t) → ¬ Capable C move can j t

theorem X11_1_iff {move : C.Law → C.Task → C.Level → C.Law} {can : C.Level → C.Task → Prop} (t : C.Task)
    (hR : Subsidiarity.Reassign C move can) (hH : Subsidiarity.DevolutionC C move can)
    (hU : Subsidiarity.UnableC C move can) : X11_1 C move can t ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => Subsidiarity.Justified.subsidiaryCapable h hR hH hU t⟩

end X11

section X30

def X30_1 {C : Contract W} (lC l : C.Law) : Prop := l = lC

theorem X30_1_iff {G : Finset W.Being} {w0 : ℝ} (hch : ∀ b ∈ G, C.chance b = w0)
    {l₀ lC : C.Law} (hlC : lC ∈ C.feasible) (hl₀ : l₀ ∈ C.feasible) {c0 : C.State → ℝ} {a : W.Being → ℝ}
    {e τ : C.State → W.Being → ℝ}
    (hl : ∀ s, ∀ b ∈ G, C.welfare l₀ s b = c0 s + a b + e s b - e s b ^ 2 / 2 + τ s b)
    (hτ : ∀ s, ∑ b ∈ G, τ s b = 0)
    (hC : ∀ s, ∀ b ∈ G, C.welfare lC s b = c0 s + (∑ b ∈ G, a b) / G.card + 1 / 2)
    (hout : ∀ s b, b ∉ G → C.welfare l₀ s b = C.welfare lC s b)
    (hgap : ∃ s, ∃ b ∈ G, C.welfare l₀ s b < c0 s + (∑ b ∈ G, a b) / G.card + 1 / 2)
    {l : C.Law} (hm : l = lC ∨ l = l₀) : X30_1 lC l ↔ C.JustifiedWithin {lC, l₀} l :=
  (within_pair_iff hlC hl₀ (Polities.capacity_equalization_superior hch hlC hl hτ hC hout hgap).1 hm).symm

def X30_3 {C : Contract W} (lR l : C.Law) : Prop := l = lR

theorem X30_3_iff [Nonempty C.State] {lD lR : C.Law} (K : Elections.Contest C lD lR) (hR : lR ∈ C.feasible)
    (hD : lD ∈ C.feasible) {l : C.Law} (hl : l = lR ∨ l = lD) : X30_3 lR l ↔ C.JustifiedWithin {lR, lD} l :=
  (within_pair_iff hR hD (Polities.formula_over_discretion K hR).1 hl).symm

end X30

end Tax
end Qual
end Clauses
end Lex
