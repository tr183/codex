import Lex.AIGovernance
import Lex.Cyberspace

open Finset Filter

namespace Lex
namespace Clauses
namespace Market

def M87_1 {ι : Type*} [DecidableEq ι] (U : Finset ι) (x c h : ι → ℝ) (p : ℝ) : Prop :=
  ∃ τ : ℝ, ∀ S : Finset ι,
    Bottlenecks.ctrlLoss U (U.filter fun u => τ ≤ x u) c h p ≤ Bottlenecks.ctrlLoss U S c h p

theorem M87_1_iff {ι : Type*} [DecidableEq ι] {U : Finset ι} {x c h : ι → ℝ} {p : ℝ}
    (hK : AIGovernance.NetRises x c h p) : M87_1 U x c h p ↔ True :=
  iff_true_intro (AIGovernance.threshold_rule hK)

def M88_2 (σ : ℝ) (N : ℕ) : Prop := 1 - (1 - σ) ^ N ≤ N * σ

theorem M88_2_iff {σ : ℝ} (h1 : σ ≤ 1) (N : ℕ) : M88_2 σ N ↔ True :=
  iff_true_intro (AIGovernance.slip_le_runs h1 N)

section M90

variable {W : World} {C : Contract W}

def M90_1 (θ A m c p H : ℝ) : Prop := θ * A < m ∧ c ≤ p * H

theorem M90_1_iff (E : Concentration.Exposure C) {lPub lCh : C.Law} {v H c θ A m : ℝ}
    (hPub : E.Gives lPub v (if m ≤ θ * A then v else v - H)) (hCh : ∀ s b, C.welfare lCh s b = v - c)
    (hc : 0 < c) : M90_1 θ A m c E.p H ↔ C.Prefers lCh lPub :=
  (AIGovernance.infohazard_boundary E hPub hCh hc).symm

def M90_1_fix (θ A m c p H : ℝ) : Prop := θ * A < m ∧ c ≤ p * H

theorem M90_1_fix_iff (E : Concentration.Exposure C) {lPub lCh : C.Law} {v H c θ A m : ℝ}
    (hPub : E.Gives lPub v (if m ≤ θ * A then v else v - H)) (hCh : ∀ s b, C.welfare lCh s b = v - c)
    (hc : 0 < c) : M90_1_fix θ A m c E.p H ↔ C.Prefers lCh lPub :=
  M90_1_iff E hPub hCh hc

theorem M90_1_gap (θ A m c p H : ℝ) : M90_1 θ A m c p H ↔ M90_1_fix θ A m c p H :=
  Iff.rfl

def M90_3 (C : Contract W) (ctrl : W.Being → Prop) : Prop :=
  (∀ s b, C.bad s b → ctrl b) → ∀ x y, W.actor x → W.actor y →
    ctrl x ∧ 0 < Contract.pBad C x ∧ Contract.pBad C x = Contract.pBad C y

theorem M90_3_iff (hE : C.EqualBadChance) (ctrl : W.Being → Prop) : M90_3 C ctrl ↔ True :=
  iff_true_intro fun h _ _ hx hy => AIGovernance.restriction_general hE h hx hy

def M92_1 (C : Contract W) (ctrl : W.Being → Prop) : Prop :=
  (∀ s b, C.bad s b → ctrl b) → ∀ b, W.actor b → ctrl b

theorem M92_1_iff (ctrl : W.Being → Prop) : M92_1 C ctrl ↔ True :=
  iff_true_intro fun h _ hb => Bottlenecks.general_of_reaches_bad (C := C) h hb

def M92_2 (C : Contract W) (lS lCt : C.Law) (b : W.Being) : Prop :=
  (∀ s c, c ≠ b → C.welfare lS s c ≤ C.welfare lCt s c) → (∀ s, C.welfare lS s b ≤ C.welfare lCt s b) →
    (∃ s, C.welfare lS s b < C.welfare lCt s b) → C.Superior lCt lS

theorem M92_2_iff (lS lCt : C.Law) (b : W.Being) : M92_2 C lS lCt b ↔ True :=
  iff_true_intro fun h1 h2 h3 => AIGovernance.control_beats_suspension h1 h2 h3

end M90

def M91_2 (i₀ r : ℝ) : Prop :=
  Summable (fun n : ℕ => (1 - i₀) * r ^ n) ∧ ∑' n : ℕ, (1 - i₀) * r ^ n = (1 - i₀) / (1 - r)

theorem M91_2_iff {i₀ r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : M91_2 i₀ r ↔ True :=
  iff_true_intro (AIGovernance.inspections_tighten hr0 hr1)

def M93_1 (L : Bool → ℝ) : Prop := L false < L true

theorem M93_1_iff {θ A m s s' H : ℝ} (hθ : 0 ≤ θ) (hm : θ * A < m) (hm0 : 0 < m) (hH : 0 < H) (hs : s < s')
    (L : Bool → ℝ) :
    M93_1 L ↔ Proportionality.MarginalDeterrence (fun big => if big then s' * H else s * H) L :=
  ((AIGovernance.evasion_offence hθ hm hm0 hH hs L).2.2).symm

def M94_1 {X : Type*} [LinearOrder X] (c π : X → ℝ) (H : ℝ) (xs : X) : Prop :=
  Torts.EfficientCare c π H xs →
    Lex.Minimizes (Torts.negCost c π H xs) xs ∧ ∀ x, Lex.Minimizes (Torts.negCost c π H xs) x → Torts.EfficientCare c π H x

theorem M94_1_iff {X : Type*} [LinearOrder X] {c π : X → ℝ} {H : ℝ} (hc : Monotone c) (hπ : Antitone π) (h0 : 0 ≤ H)
    (hπ0 : ∀ x, 0 ≤ π x) (xs : X) : M94_1 c π H xs ↔ True :=
  iff_true_intro fun hs => Cyberspace.negligence_secures hc hπ h0 hπ0 hs

def M94_3 (ρ a P : ℝ) : Prop := ∀ d, Cyberspace.exposure ρ a P P ≤ Cyberspace.exposure ρ a P d

theorem M94_3_iff {ρ a P : ℝ} (hρ : 0 ≤ ρ) (hρa : ρ ≤ a) : M94_3 ρ a P ↔ True :=
  iff_true_intro fun _ => Cyberspace.cvd_optimal hρ hρa

def M94_4 (ρ a P N : ℝ) : Prop := Cyberspace.exposure ρ a P P < ρ * N

theorem M94_4_iff {ρ a P N : ℝ} (hρ : 0 < ρ) (hN : P < N) : M94_4 ρ a P N ↔ True :=
  iff_true_intro (Cyberspace.research_lowers_exposure hρ hN)

end Market
end Clauses
end Lex
