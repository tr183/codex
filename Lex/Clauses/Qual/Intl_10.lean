import Lex.International
import Lex.Space
import Lex.Cyberspace
import Lex.Torts
import Lex.SettledFamilies
import Lex.Polities
import Lex.Subsidiarity
import Lex.MinCascade
import Lex.TwoRow

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Intl

open Contract

section I6

variable {W : World}

def I6_3 (C : Contract W) : Prop :=
  ∀ x y : W.Being, W.kind x = .human → W.kind y = .human → W.Single x → W.Single y → C.chance x = C.chance y

theorem I6_3_iff (C : Contract W) : I6_3 C ↔ True :=
  iff_true_intro fun _ _ hx hy hsx hsy => C.chance_eq_of_human hx hy hsx hsy

end I6

section I13

variable {W : World}

def I13_2 : Prop :=
  ∀ (K : Type) (O : OpenWorld K) (V : OpenVeil O) (l l' : V.Law), l' ∈ V.feasible → V.ParetoBetter l' l →
    ¬ V.Justified l

theorem I13_2_iff : I13_2 ↔ True :=
  iff_true_intro fun _ _ V _ _ hl h => V.not_justified_of_better hl h

def I13_6p (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (o : W.Being) (lc lp : C.Law) (g : ℝ) (ℓ : C.State → ℝ) (m : ℝ),
    Space.Contamination C G o lc lp g ℓ m → (∃ s, 0 < ℓ s) → ¬ C.Superior lc lp

theorem I13_6p_iff (C : Contract W) : I13_6p C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ h hl => h.protection_not_beaten hl

def I13_6c (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ),
    (∃ lF ∈ stepSuffering C {l | C.Justified l}, WeighedFreedomStrict C I.competent I.lift lF) →
    ∀ (l : C.Law), l ∈ C.Cascade I t → ∀ (b : W.Being) (x : W.Liberty), ¬ C.free l b x →
      I.lift l b x ∈ C.feasible →
      ∀ᶠ T in atTop, valueP C T id (judged C I.competent l (I.lift l b x) b) < C.value T id l

theorem I13_6c_iff (C : Contract W) : I13_6c C ↔ True :=
  iff_true_intro fun _ _ hF _ hl _ _ hx hf => SettledFamilies.cascade_util_keeps hF hl hx hf

end I13

section I24

variable {W : World}

def I24_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (lz lc : C.Law) (op : W.Being) (U : Finset W.Being) (R : ℝ) (h v : ι → ℝ)
    (S Z : Finset ι), (∀ k, 0 ≤ v k) → lc ∈ C.feasible →
    (∀ s, C.welfare lz s op = Space.opPay R h S Z) → (∀ s, C.welfare lc s op = Space.opPay R h S (Space.crowd Z h)) →
    (∀ s u, u ∈ U → C.welfare lz s u = Space.userPay v S Z) →
    (∀ s u, u ∈ U → C.welfare lc s u = Space.userPay v S (Space.crowd Z h)) →
    (∀ s b, b ≠ op → b ∉ U → C.welfare lz s b ≤ C.welfare lc s b) →
    ∀ (u₀ : W.Being), u₀ ∈ U → ∀ k, k ∈ S → k ∈ Z → h k = 0 → 0 < v k → ¬ C.Justified lz

theorem I24_2_iff (C : Contract W) [Nonempty C.State] : I24_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ _ hv hlc hzO hcO hzU hcU hout _ hu₀ _ hkS hkZ hk0 hvk =>
    Space.zone_not_justified hv hlc hzO hcO hzU hcU hout hu₀ hkS hkZ hk0 hvk

end I24

section I25

variable {W : World}

def I25_2s (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (base : W.Being → ℝ) (X Y : Type) [LinearOrder Y] [OrderBot Y] (c : X → ℝ) (d : Y → ℝ)
    (π : X → Y → ℝ) (h : ℝ), StrictMono d →
    (∃ x' y', ∀ x, Torts.socialCost2 c d π h x' y' < Torts.socialCost2 c d π h x ⊥) →
    ∀ (lS lN : C.Law) (x : C.State → X) (y : C.State → Y),
      Torts.Reciprocal C G lS base (fun s => Torts.socialCost2 c d π h (x s) (y s)) →
      ∀ (s0 : C.State), Torts.Nash (fun x y => c x + π x y * h) (fun _ y => d y) (x s0) (y s0) →
      ∀ (xs : X) (ys : Y), Torts.Efficient2 c d π h xs ys →
        Torts.Insured C G lN base (Torts.socialCost2 c d π h xs ys) →
        (∀ s b, b ∉ G → C.welfare lN s b = C.welfare lS s b) → G.Nonempty → lN ∈ C.feasible →
        C.Superior lN lS ∧ ¬ C.Justified lS

theorem I25_2s_iff (C : Contract W) : I25_2s C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ hd hpays _ _ _ _ hR _ hN _ _ hE hI hout hG hlN =>
    Torts.strictAlone_not_justified hd hpays hR hN hE hI hout hG hlN

def I25_2t (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (l l' : C.Law), {k | C.Justified k} = {l, l'} →
    (VeiledProtects C l ↔ VeiledProtects C l') →
    (WeighedFreedomStrict C I.competent I.lift l ↔ WeighedFreedomStrict C I.competent I.lift l') →
    (CheckedC C I.holder I.toControl l ↔ CheckedC C I.holder I.toControl l') →
    (EqualRightsAmong C (Alike C l) l ↔ EqualRightsAmong C (Alike C l') l') →
    (Floor C t l ↔ Floor C t l') → C.Cascade I t = {l, l'}

theorem I25_2t_iff (C : Contract W) : I25_2t C ↔ True :=
  iff_true_intro fun _ _ _ _ hJ h0 h1 h2 h3 h4 => SettledFamilies.tie_pair hJ h0 h1 h2 h3 h4

end I25

section I26

variable {W : World}

def I26_4 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ) (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being)
    (t : C.State → ℝ) (e : C.State → W.Being → ℝ), Space.Race C G lr base V c win t e →
    ∀ la : C.Law, la ∈ C.feasible → (∀ s b, b ∈ G → base b < C.welfare la s b) →
      (∀ s b, b ∉ G → C.welfare lr s b ≤ C.welfare la s b) → ¬ C.Justified lr

theorem I26_4_iff (C : Contract W) [Nonempty C.State] : I26_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hR _ hla hgain hout => hR.not_justified hla hgain hout

end I26

section I28

variable {W : World}

def I28 (C : Contract W) : Prop :=
  ∀ (V : Levels C) (delay : Place → Place → ℝ) (site : C.Task → Place) (response : C.Task → ℝ),
    International.LightDelay C V delay site response → International.UnableBeaten C V →
    (∀ l, C.Justified l → ∀ t₁ t₂, International.Fast delay site response t₁ →
      International.Fast delay site response t₂ → site t₁ ≠ site t₂ →
        V.seat (C.assigned l t₁) = site t₁ ∧ V.seat (C.assigned l t₂) = site t₂ ∧
          C.assigned l t₁ ≠ C.assigned l t₂) ∧
    ∀ l, C.SubsidiaryCapable V.move V.can l → ∀ t (b₁ b₂ : W.Being), b₁ ∈ C.affected t → b₂ ∈ C.affected t →
      b₁ ∈ C.scope (C.assigned l t) ∧ b₂ ∈ C.scope (C.assigned l t)

theorem I28_iff (C : Contract W) : I28 C ↔ True :=
  iff_true_intro fun V _ _ _ hD hU =>
    ⟨fun _ hl _ _ h₁ h₂ hne => Space.fast_parts_split V hD hU hl h₁ h₂ hne,
      fun _ hP4 _ _ _ h₁ h₂ => Space.shared_reaches_both V hP4 h₁ h₂⟩

end I28

section I29

variable {W : World}

def I29_1 (C : Contract W) : Prop :=
  (∀ l : C.Law, C.Justified l → Subsidiarity.Unable C → ∀ (t : C.Task) (S R : Set W.Being),
    S ⊆ C.affected t → R ⊆ C.affected t → S ∪ R ⊆ C.scope (C.assigned l t)) ∧
  (∀ (α : Type) (Ps : List (α → Prop)) (S : Set α),
    (∀ P ∈ Ps, ∀ a ∈ S, ∀ b ∈ S, (P a ↔ P b)) → MinCascade.undom Ps S = S) ∧
  (ProcedureContract.FollowsMajority ProcedureContract.ModelQ.μ (fun _ => (1 : ℝ)) ProcedureContract.ModelQ.ballot
      ProcedureContract.ModelQ.rank (fun _ => 0) ∧
    ProcedureContract.PSup ProcedureContract.ModelQ.μ (fun _ => (1 : ℝ)) ProcedureContract.ModelQ.u
      ProcedureContract.ModelQ.ballot (fun _ => 1) (fun _ => 0))

theorem I29_1_iff (C : Contract W) : I29_1 C ↔ True :=
  iff_true_intro ⟨fun _ h hU _ _ _ hS hR => Polities.Justified.secession_level h hU hS hR,
    fun _ Ps _ hc => MinCascade.undom_of_const Ps hc, TwoRow.tie_not_majority⟩

def I29_2 : Prop :=
  (Worlds.Space4.spaceC Bool Set.univ Space.Models.wInd fun _ _ => 2).Superior true false ∧
    ¬ (Worlds.Space4.spaceC Bool Set.univ Space.Models.wInd fun _ _ => 2).Justified false

theorem I29_2_iff : I29_2 ↔ True :=
  iff_true_intro ⟨Space.Models.independence_needs_treaty.1, Space.Models.independence_needs_treaty.2.1⟩

end I29

section I30

variable {W : World}

def I30_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lL lA : C.Law) (S F : Finset W.Being) (vS vF kL hL kA hA : ℝ),
    Cyberspace.Localization C lL lA S F vS vF kL hL kA hA → hA ≤ hL → kA < kL → (∃ b ∈ F, b ∉ S) →
      lA ∈ C.feasible → ¬ C.Justified lL

theorem I30_1_iff (C : Contract W) [Nonempty C.State] : I30_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ h hh hk hF hf => h.not_justified hh hk hF hf

end I30

end Intl
end Qual
end Clauses
end Lex
