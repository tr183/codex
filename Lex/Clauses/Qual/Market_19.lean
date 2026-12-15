import Lex.Clauses.Qual.FeaturesMarket
import Lex.NationalSecurity
import Lex.Peace
import Lex.Policing
import Lex.Cyberspace
import Lex.Migrate.CyberspaceW

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

variable {W : World} {C : Contract W}

def M133_1 (l : C.Law) : Prop := Void l

theorem M133_1_iff (hp : EqualRights.Premise C) {l : C.Law} {r : W.Right} {b b' : W.Being} (hb : W.capable b r)
    (hb' : W.capable b' r) (hy : C.holds l b r) (hn : ¬ C.holds l b' r) : M133_1 l ↔ True :=
  iff_true_intro (NationalSecurity.nationality_screen_not_justified hp hb hb' hy hn)

def M133_3 (l l' : C.Law) : Prop := C.Superior l' l

theorem M133_3_iff {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p r₀ rₐ : ℝ} (hp0 : 0 ≤ p) (hr : r₀ ≤ rₐ)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = p * (1 - r₀) * case b ∧
      Courts.mass C R.wrong' b = p * (1 - rₐ) * case b)
    (hlt : R.burden < p * (rₐ - r₀) * R.stake case) : M133_3 l l' ↔ True :=
  iff_true_intro (NationalSecurity.advocate_superior R hp hc hp0 hr h hlt)

def M134_3 (l l' : C.Law) : Prop := C.Superior l' l

theorem M134_3_iff {holder : C.Office → W.Being} {l l' : C.Law} (R : Checks.Remedy C holder l l')
    (hp : R.Progressive) (hw : R.Worth) : M134_3 l l' ↔ True :=
  iff_true_intro (Peace.listing_review_superior R hp hw)

def M134_3a (l l' : C.Law) : Prop := C.Superior l' l

theorem M134_3a_iff {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p r₀ rₐ : ℝ} (hp0 : 0 ≤ p) (hr : r₀ ≤ rₐ)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = p * (1 - r₀) * case b ∧
      Courts.mass C R.wrong' b = p * (1 - rₐ) * case b)
    (hlt : R.burden < p * (rₐ - r₀) * R.stake case) : M134_3a l l' ↔ True :=
  iff_true_intro (NationalSecurity.advocate_superior R hp hc hp0 hr h hlt)

open Classical in

def M70_3 (C : Contract W) (x y : W.Being) (A B : ℝ) : Prop :=
  ∑ s ∈ C.states, C.prob s * (if C.bad s x then A else B) = ∑ s ∈ C.states, C.prob s * (if C.bad s y then A else B)

open Classical in

theorem M70_3_iff (hE : C.EqualBadChance) {x y : W.Being} (hx : W.actor x) (hy : W.actor y) (A B : ℝ) :
    M70_3 C x y A B ↔ True :=
  iff_true_intro (Policing.license_kind_blind hE hx hy A B)

section M70_4

variable {K : Type*} [DecidableEq K]

def M70_4 (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity)) (l : C.Law) (s : C.State) (κ : ℝ) :
    Prop :=
  (∀ c, Contract.ctrlPower C ctrl H l s .force c ≤ κ) → ∀ h ∈ H, C.power l s .force h ≤ κ

theorem M70_4_iff (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity)) (l : C.Law) (s : C.State)
    (κ : ℝ) : M70_4 ctrl H l s κ ↔ True :=
  iff_true_intro fun h => Policing.fleet_capped h

end M70_4

def M94_2 (lL : C.Law) : Prop := Void lL

theorem M94_2_iff [Nonempty C.State] {X : Type*} {c π : X → ℝ} {H : ℝ} {xA xs : X} {G : Finset W.Being}
    {lL lS : C.Law} {κ : C.State → ℝ} {lam M : ℝ}
    (h : Contract.SocialCost C G lL lS κ (Torts.socialCost c π H xA) (Torts.socialCost c π H xs))
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lS ∈ C.feasible) (hM : ∀ s, lossOf C G lL lS s ≤ M)
    (hcov : max (lam - 1) 0 * M < Torts.socialCost c π H xA - Torts.socialCost c π H xs) : M94_2 lL ↔ True :=
  iff_true_intro (Migrate.CyberspaceW.standard_beats_liability_W h hT hlam hf hM hcov)

def M94_2l (lown : C.Law) : Prop := Void lown

theorem M94_2l_iff {J : Type*} [Fintype J] [DecidableEq J] {home : W.Being → J} {σ : ℝ} (hσ : σ ≠ 0)
    (hJ : 2 ≤ Fintype.card J) {p : J → ℝ} (hp : Subsidiarity.LocalEquilibrium σ p) {lown lmin : C.Law}
    (hown : ∀ s b, C.welfare lown s b = Subsidiarity.spill σ p (home b))
    (hmin : ∀ s b, C.welfare lmin s b = Subsidiarity.spill σ (fun _ => @Subsidiarity.joint J _ σ) (home b))
    (hf : lmin ∈ C.feasible) (s₀ : C.State) (b₀ : W.Being) : M94_2l lown ↔ True :=
  iff_true_intro (Cyberspace.standards_race_rejected hσ hJ hp hown hmin hf s₀ b₀)

end Market
end Qual
end Clauses
end Lex
