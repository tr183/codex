import Lex.MarketFailures
import Lex.MarketGaps
import Lex.Antitrust
import Lex.Sanctions

open Finset Filter

namespace Lex
namespace Clauses
namespace Market

section M6

variable {W : World} {C : Contract W}

def M6_1 (C : Contract W) (Gr : Finset W.Being) (lm lr : C.Law) (U P K : ℝ → ℝ) (qM qE κ : ℝ) : Prop :=
  lr ∈ C.feasible → (∀ s, Contract.total C Gr lm s = U qM - K qM + κ) →
    (∀ s, Contract.total C Gr lr s = U qE - K qE + κ) → (∀ s c, c ∉ Gr → C.welfare lm s c ≤ C.welfare lr s c) →
    (∀ q, 0 ≤ q → q * P q - K q ≤ qM * P qM - K qM) → (∀ q, 0 ≤ q → U q - K q ≤ U qE - K qE) →
    ¬ C.Justified lm

theorem M6_1_iff [Nonempty C.State] {Gr : Finset W.Being} (hTU : Contract.TU C Gr) (lm lr : C.Law)
    {U P K : ℝ → ℝ} {qM : ℝ} (qE κ : ℝ) (hU : HasDerivAt U (P qM) qM) (hP : DifferentiableAt ℝ P qM)
    (hK : DifferentiableAt ℝ K qM) (hslope : deriv P qM < 0) (hq : 0 < qM) :
    M6_1 C Gr lm lr U P K qM qE κ ↔ True :=
  iff_true_intro fun hlr hmon hreg hout hM hE =>
    MarketFailures.monopoly_not_justified hTU hlr hmon hreg hout hU hP hK hslope hq hM hE

def M6_2 (a b c p qc : ℝ) : Prop := ∀ q, 0 ≤ q → (min (a - b * q) p - c) * q ≤ (min (a - b * qc) p - c) * qc

theorem M6_2_iff {a b c p qc : ℝ} (hb : 0 < b) (hcp : c ≤ p) (hpM : 2 * p ≤ a + c) (hqc : b * qc = a - p) :
    M6_2 a b c p qc ↔ True :=
  iff_true_intro (MarketFailures.price_cap hb hcp hpM hqc)

def M6_R (a c p : ℝ) : Prop := 2 * p < a + c

theorem M6_R_iff {a b c p qc qM : ℝ} (hb : 0 < b) (hcp : c ≤ p) (hpM : 2 * p ≤ a + c) (hqc : b * qc = a - p)
    (hqM : 2 * b * qM = a - c) :
    M6_R a c p ↔ (a - c) * qM - b * qM ^ 2 / 2 < (a - c) * qc - b * qc ^ 2 / 2 := by
  obtain ⟨-, -, h3⟩ := MarketFailures.price_cap_surplus hb hcp hpM hqc hqM
  refine ⟨h3, fun h => ?_⟩
  by_contra hn
  have he : 2 * p = a + c := le_antisymm hpM (not_lt.1 hn)
  have hq : qc = qM := by
    have : b * qc = b * qM := by nlinarith
    exact mul_left_cancel₀ hb.ne' this
  rw [hq] at h
  exact lt_irrefl _ h

end M6

section M7

variable {W : World} {C : Contract W}

def M7_1 (C : Contract W) (Gr : Finset W.Being) (lm lr : C.Law) (U P K : ℝ → ℝ) (qM qE κ : ℝ) : Prop :=
  M6_1 C Gr lm lr U P K qM qE κ

theorem M7_1_iff [Nonempty C.State] {Gr : Finset W.Being} (hTU : Contract.TU C Gr) (lm lr : C.Law)
    {U P K : ℝ → ℝ} {qM : ℝ} (qE κ : ℝ) (hU : HasDerivAt U (P qM) qM) (hP : DifferentiableAt ℝ P qM)
    (hK : DifferentiableAt ℝ K qM) (hslope : deriv P qM < 0) (hq : 0 < qM) :
    M7_1 C Gr lm lr U P K qM qE κ ↔ True :=
  M6_1_iff hTU lm lr qE κ hU hP hK hslope hq

end M7

section M8

variable {W : World} {C : Contract W}

def M8_1 (C : Contract W) (K : Control C) (l : C.Law) : Prop :=
  C.Justified l → (∀ d, ¬ ∃ l' ∈ C.feasible, C.LessConcentrated d l' l ∧ C.Superior l' l) ∧
    (∀ d (H : Finset (W.Being ⊕ W.Entity)), ¬ ∃ l' ∈ C.feasible, Contract.LessConcentratedC C K H d l' l ∧ C.Superior l' l)

theorem M8_1_iff (K : Control C) (l : C.Law) : M8_1 C K l ↔ True :=
  iff_true_intro fun h => Contract.Justified.not_too_concentratedC (K := K) h

open Classical in

def M8_6 (xB xM : ℝ) : Prop := xM < xB

open Classical in

theorem M8_6_iff [Nonempty C.State] {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {Gr : Finset W.Being} {k0 : C.State → ℝ} {χ : ℝ} {lB lM : C.Law} {xB xM : ℝ}
    (hlift : ∀ b x, ¬ C.free lB b x → lift lB b x = lM) (hfe : lM ∈ C.feasible)
    (hg : ∀ b x, ¬ C.free lB b x → ∀ s, C.welfare lB s b ≤ C.welfare lM s b) (hcur : ∃ b x, ¬ C.free lB b x)
    (hχ0 : 0 < χ) (hχ : ∀ b ∈ Gr, C.chance b = χ) (hB : Contract.Surplus C Gr k0 lB xB)
    (hM : Contract.Surplus C Gr k0 lM xM) (hout : ∀ s b, b ∉ Gr → C.welfare lB s b = C.welfare lM s b) :
    M8_6 xB xM ↔ Contract.WeighedFreedomStrict C compt lift lB :=
  (MarketGaps.block_weighing_iff_surplus hlift hfe hg hcur hχ0 hχ hB hM hout).symm

def M8_6c (E : Concentration.Exposure C) (lMerge lBlock : C.Law) (G e D Ds : ℝ) : Prop :=
  E.Gives lMerge (G + e) (G + e - D) → E.Gives lBlock G (G - Ds) → lBlock ∈ C.feasible →
    (1 - E.p) * e < E.p * (D - e - Ds) → ¬ C.Justified lMerge

theorem M8_6c_iff (E : Concentration.Exposure C) (lMerge lBlock : C.Law) {G e D Ds : ℝ} (he : 0 ≤ e)
    (hDs : 0 ≤ Ds) (hw : e + Ds ≤ D) : M8_6c E lMerge lBlock G e D Ds ↔ True :=
  iff_true_intro fun hM hB hBf h => Antitrust.cap_backstop E hM hB hBf he hDs hw h

end M8

section M71

open Antitrust

def M71_1 (p G F : ℝ) : Prop := G / p ≤ F

theorem M71_1_iff {p G F : ℝ} (hp : 0 < p) : M71_1 p G F ↔ G ≤ p * F :=
  (Sanctions.money_deters_iff hp).symm

def M71_3 (p F rL rB : ℝ) (n : ℕ) : Prop := p * F < reportCost rL rB n

theorem M71_3_iff {p F : ℝ} {n : ℕ} (hF : 0 < F) : M71_3 p F 0 F n ↔ p < ((n : ℝ) - 1) / n :=
  leniency_deters_more_iff hF

def M71_3a (p F rL rB : ℝ) : Prop := ∀ k : ℕ, reportCost rL rB (k + 1) < silentCost p F k

theorem M71_3a_iff {p F rL rB : ℝ} (hpF : rL < p * F) (hF : rL < F) (hB : rB ≤ F) : M71_3a p F rL rB ↔ True :=
  iff_true_intro (silence_breaks hpF hF hB)

end M71

section M72

open Antitrust

def M72_2 (δ s d : ℝ) (k : ℕ) : Prop := ¬ Sustains δ s d k ∧ ∀ j < k, Sustains δ s d j

theorem M72_2_iff {δ s d : ℝ} (h1 : δ < 1) (k : ℕ) :
    M72_2 δ s d k ↔ s < d * (1 - δ ^ k) ∧ ∀ j < k, d * (1 - δ ^ j) ≤ s := by
  unfold M72_2
  rw [sustains_iff h1, not_le]
  exact and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun _ => sustains_iff h1)

theorem M72_2_exists {δ s d : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hs : 0 ≤ s) (hsd : s < d) : ∃ k, M72_2 δ s d k := by
  classical
  have hex : ∃ k, ¬ Sustains δ s d k := by
    obtain ⟨K, hK⟩ := horizon_breaks h0 h1 hs hsd
    exact ⟨K, hK K le_rfl⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => ?_⟩
  exact not_not.1 (Nat.find_min hex hj)

end M72

section M73

open Antitrust

def M73_1 (δ πP πD πM q : ℝ) : Prop := (1 - δ) * (πD - πP) < δ * q * (πM - πD)

theorem M73_1_iff {δ πP πD πM q : ℝ} (h1 : δ < 1) : M73_1 δ πP πD πM q ↔ stream δ πD < predValue δ πP πD πM q :=
  (predation_pays_iff h1).symm

def M73_2 (δ πP πD πM q : ℝ) : Prop := (q = 0 ∨ πM ≤ πD) → ¬ stream δ πD < predValue δ πP πD πM q

theorem M73_2_iff {δ πP πD πM q : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hq : 0 ≤ q) (hP : πP < 0) (hD : 0 ≤ πD) :
    M73_2 δ πP πD πM q ↔ True := by
  refine iff_true_intro fun hno h => ?_
  obtain ⟨h2, h3⟩ := predation_needs_recoupment h0 h1 hq hP hD h
  rcases hno with h | h
  · exact absurd h h2.ne'
  · exact absurd h (not_le.2 h3)

end M73

section M76

def M76_2 (a c I πO qR : ℝ) : Prop := c + (I - πO) / qR ≤ a

theorem M76_2_iff {a c I πO qR : ℝ} (hq : 0 < qR) : M76_2 a c I πO qR ↔ I ≤ πO + (a - c) * qR := by
  refine ⟨Antitrust.access_price_keeps_investment hq, fun h => ?_⟩
  unfold M76_2
  have : (I - πO) / qR ≤ a - c := by rw [div_le_iff₀ hq]; linarith
  linarith

def M76_3 (p a d : ℝ) : Prop := p - a < d

theorem M76_3_iff {p a d y : ℝ} (hy : 0 < y) : M76_3 p a d ↔ (p - a - d) * y < 0 := by
  refine ⟨fun h => Antitrust.margin_squeeze h le_rfl hy, fun h => ?_⟩
  unfold M76_3
  by_contra hn
  push Not at hn
  nlinarith

end M76

section M77

variable {ι : Type*}

def M77_2 (I : Finset ι) (u : ι → ℝ → ℝ) (c : ℝ) (q q0 : ι → ℝ) : Prop :=
  ∑ i ∈ I, q i ≤ ∑ i ∈ I, q0 i → Antitrust.tsurplus I u c q ≤ Antitrust.tsurplus I u c q0

theorem M77_2_iff {I : Finset ι} {u : ι → ℝ → ℝ} {c P : ℝ} {q q0 : ι → ℝ}
    (hsup : ∀ i ∈ I, ∀ y, u i y ≤ u i (q0 i) + P * (y - q0 i)) (hP : c ≤ P) : M77_2 I u c q q0 ↔ True :=
  iff_true_intro fun hout => Antitrust.schmalensee hsup hP hout

variable {W : World} {C : Contract W}

def M77_3 (C : Contract W) {α : Type*} (Gr : Finset W.Being) (lT lU : C.Law) (τ : W.Being → α) (ρ : α → ℝ)
    (a q : ℝ) : Prop :=
  (∀ s, ∀ b ∈ Gr, C.welfare lT s b = a - ρ (τ b)) → (∀ s, ∀ b ∈ Gr, C.welfare lU s b = a - q) →
    ∑ b ∈ Gr, C.chance b * q ≤ ∑ b ∈ Gr, C.chance b * ρ (τ b) →
    (∀ s b, b ∉ Gr → C.welfare lT s b = C.welfare lU s b) → (∃ b₀ ∈ Gr, q < ρ (τ b₀)) → lU ∈ C.feasible →
    C.Superior lU lT ∧ ¬ C.Justified lT

theorem M77_3_iff [Nonempty C.State] {α : Type*} (Gr : Finset W.Being) (lT lU : C.Law) (τ : W.Being → α)
    (ρ : α → ℝ) (a q : ℝ) : M77_3 C Gr lT lU τ ρ a q ↔ True :=
  iff_true_intro fun hT hU hbud hout ⟨_, hb₀, hdiff⟩ hf =>
    Antitrust.traitPrice_not_justified τ ρ hT hU hbud hout hb₀ hdiff hf

end M77

end Market
end Clauses
end Lex
