import Lex.Clauses.Qual.FeaturesCivil
import Lex.Transport
import Lex.SettledFamilies

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Civil

variable {W : World} {C : Contract W}

section V188

open Transport

def V188_1 {ι : Type*} (v : ι → ℝ) (S : Finset ι) (L : ℝ) : Prop := ∑ j ∈ S, gaShare v S L j = L

theorem V188_1_iff {ι : Type*} {v : ι → ℝ} {S : Finset ι} (hV : ∑ i ∈ S, v i ≠ 0) (L : ℝ) : V188_1 v S L ↔ True :=
  iff_true_intro (gaShare_sum hV L)

def V188_1v (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lN lGA : C.Law) (m : C.State → ℝ) (w0 : ℝ), (∀ b ∈ G, C.chance b = w0) →
    (∀ s, ∀ b ∈ G, C.welfare lGA s b = m s) → (∀ s, ∑ b ∈ G, C.welfare lN s b ≤ G.card * m s) →
    (∀ s b, b ∉ G → C.welfare lN s b = C.welfare lGA s b) → (∃ s₀, ∃ b₀ ∈ G, C.welfare lN s₀ b₀ < m s₀) →
    lGA ∈ C.feasible → ¬ C.Justified lN

theorem V188_1v_iff (C : Contract W) : V188_1v C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hch hga hmean hout hloss hf => noGA_not_justified hch hga hmean hout hloss hf

theorem V188_1_aligned {ι : Type*} {v : ι → ℝ} {S : Finset ι} {j : ι} (hθ : 0 < v j / ∑ i ∈ S, v i) {L L' : ℝ} :
    gaShare v S L j ≤ gaShare v S L' j ↔ L ≤ L' := ga_aligned hθ

end V188

section V189

def V189_1 (C : Contract W) : Prop :=
  ∀ (I : Finset W.Being) (lU lL : C.Law) (w c k : ℝ) (r : C.State → ℝ), Corporations.Priced C I lU lL w c k r →
    lL ∈ C.feasible → I.Nonempty → (∃ s0, k < Corporations.shortfall c (r s0)) → ¬ C.Justified lU

theorem V189_1_iff (C : Contract W) : V189_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hV hf ⟨_, hb0⟩ ⟨_, hs0⟩ => hV.not_justified hf hb0 hs0

def V189_2 (C : Contract W) : Prop :=
  ∀ {X : Type} (c q : X → ℝ) (h : ℝ) (xA xs : X), Corporations.EfficientCare c q h xs →
    ¬ Corporations.EfficientCare c q h xA → ∀ (lG lI : C.Law) (G : Finset W.Being) (base : W.Being → ℝ),
    Corporations.Reciprocal C G lG base (Corporations.socialCost c q h xA) →
    Corporations.Insured C G lI base (Corporations.socialCost c q h xs) →
    (∀ s b, b ∉ G → C.welfare lI s b = C.welfare lG s b) → G.Nonempty → C.states.Nonempty → lI ∈ C.feasible →
    ¬ C.Justified lG

theorem V189_2_iff (C : Contract W) : V189_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hs hne _ _ _ _ hR hI hout ⟨_, hb0⟩ hst hf =>
    (Transport.globalLimitation_not_justified hs hne hR hI hout hb0 hst hf).2

def V189_2u : Prop :=
  ∀ {X : Type} (c q : X → ℝ) (h A : ℝ) (xA xs : X), A < h → Lex.Minimizes (Corporations.cappedCost c q h A) xA →
    Corporations.EfficientCare c q h xs → q xs ≤ q xA

theorem V189_2u_iff : V189_2u ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hA hxA hs => Transport.limitationFund_underdeters hA hxA hs

end V189

section V190

def V190_1c (C : Contract W) : Prop :=
  ∀ (lN lP : C.Law) (d : W.Being) (κ : C.State → ℝ), Contract.Saving C lN lP d κ → lP ∈ C.feasible →
    ¬ C.Justified lN

theorem V190_1c_iff (C : Contract W) : V190_1c C ↔ True :=
  iff_true_intro fun _ _ _ _ h hf => Transport.noPreservationPriority_not_justified h hf

theorem V190_1c_no_loss {V S D : ℝ} (hS : S ≤ V) (hD : 0 ≤ D) : min 0 D ≤ min (V - S) D :=
  Transport.salvageLien_no_loss hS hD

def V190_2 (C : Contract W) : Prop :=
  ∀ (lS lR : C.Law) (d : W.Being) (κ : C.State → ℝ), Contract.Saving C lS lR d κ → lR ∈ C.feasible →
    ¬ C.Justified lS

theorem V190_2_iff (C : Contract W) : V190_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hf => Transport.secretMaritimeLien_not_justified h hf

end V190

section V191

def V191_1e (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being), G.Nonempty → ∀ c : ℝ, (∀ b ∈ G, C.chance b = c) → ∀ lS lW : C.Law,
    (∀ s, ∀ b ∈ G, C.welfare lS s b = (∑ b' ∈ G, C.welfare lW s b') / G.card) →
    (∀ s b, b ∉ G → C.welfare lS s b = C.welfare lW s b) → C.Prefers lS lW

theorem V191_1e_iff (C : Contract W) : V191_1e C ↔ True :=
  iff_true_intro fun G hG _ hc _ _ hmean hout => SettledFamilies.equalize_prefers G hG hc hmean hout

theorem V191_1_nash {e pnd pdd L β : ℝ} (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hp : 0 ≤ pdd)
    (heff : e ≤ (pnd - pdd) * L) : e + pdd * (β * L) ≤ pnd * L :=
  Transport.collision_due_care_nash hβ1 hL hp heff

end V191

section V192

def V192 (C : Contract W) : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (home : W.Being → J) (σ : ℝ), σ ≠ 0 → 2 ≤ Fintype.card J →
    ∀ p : J → ℝ, Subsidiarity.LocalEquilibrium σ p → ∀ lown lmin : C.Law,
    (∀ s b, C.welfare lown s b = Subsidiarity.spill σ p (home b)) →
    (∀ s b, C.welfare lmin s b = Subsidiarity.spill σ (fun _ => Subsidiarity.joint (J := J) σ) (home b)) →
    lmin ∈ C.feasible → C.State → W.Being → ¬ C.Justified lown

theorem V192_iff (C : Contract W) : V192 C ↔ True :=
  iff_true_intro fun _ _ hσ hJ _ hp _ _ hown hmin hf s₀ b₀ => Transport.flagRace_rejected hσ hJ hp hown hmin hf s₀ b₀

end V192

end Civil
end Qual
end Clauses
end Lex
