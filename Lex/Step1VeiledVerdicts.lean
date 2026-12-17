import Lex.Step1Veiled
import Lex.Step1Products

open Finset Filter

namespace Lex
namespace Step1VeiledVerdicts

open Contract Suffering

section Posterior

theorem two_point_iff {p₀ p₁ D H : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hD : 0 < D) (hH : 0 < H) :
    ((∀ φ, Chooser φ → p₀ * φ 0 + p₁ * φ (-H) ≤ p₀ * φ (-D) + p₁ * φ 0) ∧
        ∃ φ, Chooser φ ∧ p₀ * φ 0 + p₁ * φ (-H) < p₀ * φ (-D) + p₁ * φ 0) ↔
      D ≤ H ∧ p₀ * D ≤ p₁ * H ∧ (D < H ∨ p₀ * D < p₁ * H) := by
  constructor
  · rintro ⟨hw, φ, hφ, hs⟩
    have hDH : D ≤ H := by
      have h := hw _ (chooser_min (-H))
      have e1 : min (0 : ℝ) (-H) = -H := min_eq_right (by linarith)
      rw [e1, min_self] at h
      by_contra hc
      have e2 : min (-D) (-H) = -D := min_eq_left (by linarith)
      rw [e2] at h
      nlinarith
    have hpq : p₀ * D ≤ p₁ * H := by
      have h := hw id chooser_id
      simp only [id] at h
      linarith
    refine ⟨hDH, hpq, ?_⟩
    by_contra hc
    push_neg at hc
    obtain ⟨hc1, hc2⟩ := hc
    have e1 : H = D := le_antisymm hc1 hDH
    subst e1
    have e2 : p₀ = p₁ := by
      have h0 : (p₀ - p₁) * H = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h | h
      · linarith
      · linarith
    subst e2
    linarith
  · rintro ⟨hDH, hpq, hst⟩
    have hw : ∀ φ, Chooser φ → p₀ * φ 0 + p₁ * φ (-H) ≤ p₀ * φ (-D) + p₁ * φ 0 := by
      intro φ hφ
      have h := two_point_mix hφ (x := H) (y := D) (α := p₁) (β := p₀) (c := 0) hD.le hDH hH hp₀.le
        (by linarith)
      simp only [zero_sub] at h
      linarith
    refine ⟨hw, ?_⟩
    rcases hst with h | h
    · refine ⟨fun x => min x (-D), chooser_min _, ?_⟩
      have e1 : min (0 : ℝ) (-D) = -D := min_eq_right (by linarith)
      have e2 : min (-H) (-D) = -H := min_eq_left (by linarith)
      simp only [e1, e2, min_self]
      nlinarith
    · exact ⟨id, chooser_id, by simp only [id]; linarith⟩

open Classical

variable {W : World} {C : Contract W}

structure VPost (C : Contract W) (lA lN : C.Law) (a v : W.Being) (s₀ s₁ : C.State) (D H : ℝ) : Prop where
  two : ∀ k ∈ C.feasible, k = lA ∨ k = lN
  feasA : lA ∈ C.feasible
  feasN : lN ∈ C.feasible
  hav : a ≠ v
  hs : s₀ ≠ s₁
  states : C.states = {s₀, s₁}
  chance : C.chance a = C.chance v
  others : ∀ s b, b ≠ a → b ≠ v → C.suffering lA s b = C.suffering lN s b
  A0 : C.suffering lA s₀ a = D
  A1 : C.suffering lA s₁ a = 0
  Av : ∀ s, C.suffering lA s v = 0
  N1 : C.suffering lN s₁ v = H
  N0 : C.suffering lN s₀ v = 0
  Na : ∀ s, C.suffering lN s a = 0
  D_pos : 0 < D
  H_pos : 0 < H

  noConsent : ∀ l s b, ¬ C.consents l s b

variable {lA lN : C.Law} {a v : W.Being} {s₀ s₁ : C.State} {D H : ℝ}

theorem VPost.outside (P : VPost C lA lN a v s₀ s₁ D H) :
    ∀ s b, b ∉ ({a, v} : Finset W.Being) → C.suffering lA s b = C.suffering lN s b := by
  intro s b hb
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  exact P.others s b hb.1 hb.2

theorem VPost.aval_A (P : VPost C lA lN a v s₀ s₁ D H) (φ : ℝ → ℝ) :
    Step1Veiled.aval C {a, v} φ (Step1Veiled.negS C lA) =
      C.chance a * (C.prob s₀ * φ (-D) + C.prob s₁ * φ 0 + (C.prob s₀ + C.prob s₁) * φ 0) := by
  unfold Step1Veiled.aval Step1Veiled.negS
  rw [P.states, Finset.sum_pair P.hs, Finset.sum_pair P.hav, Finset.sum_pair P.hav, P.A0, P.A1, P.Av, P.Av,
    ← P.chance]
  simp only [neg_zero]
  ring

theorem VPost.aval_N (P : VPost C lA lN a v s₀ s₁ D H) (φ : ℝ → ℝ) :
    Step1Veiled.aval C {a, v} φ (Step1Veiled.negS C lN) =
      C.chance a * ((C.prob s₀ + C.prob s₁) * φ 0 + C.prob s₀ * φ 0 + C.prob s₁ * φ (-H)) := by
  unfold Step1Veiled.aval Step1Veiled.negS
  rw [P.states, Finset.sum_pair P.hs, Finset.sum_pair P.hav, Finset.sum_pair P.hav, P.Na, P.Na, P.N0, P.N1,
    ← P.chance]
  simp only [neg_zero]
  ring

theorem act_superior_iff (P : VPost C lA lN a v s₀ s₁ D H) :
    VSuperior C lA lN ↔ D ≤ H ∧ C.prob s₀ * D ≤ C.prob s₁ * H ∧ (D < H ∨ C.prob s₀ * D < C.prob s₁ * H) := by
  have hc := C.chance_pos a
  rw [← two_point_iff (C.prob_pos s₀) (C.prob_pos s₁) P.D_pos P.H_pos]
  refine (Step1Veiled.vSuperior_iff_aval P.outside).trans ?_
  simp only [P.aval_A, P.aval_N]
  constructor
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨fun ψ hψ => by have := h1 ψ hψ; nlinarith, φ, hφ, by nlinarith⟩
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨fun ψ hψ => by have := h1 ψ hψ; nlinarith, φ, hφ, by nlinarith⟩

theorem omit_superior_iff (P : VPost C lA lN a v s₀ s₁ D H) :
    VSuperior C lN lA ↔ H ≤ D ∧ C.prob s₁ * H ≤ C.prob s₀ * D ∧ (H < D ∨ C.prob s₁ * H < C.prob s₀ * D) := by
  have hc := C.chance_pos a
  rw [← two_point_iff (C.prob_pos s₁) (C.prob_pos s₀) P.H_pos P.D_pos]
  refine (Step1Veiled.vSuperior_iff_aval fun s b hb => (P.outside s b hb).symm).trans ?_
  simp only [P.aval_A, P.aval_N]
  constructor
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨fun ψ hψ => by have := h1 ψ hψ; nlinarith, φ, hφ, by nlinarith⟩
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨fun ψ hψ => by have := h1 ψ hψ; nlinarith, φ, hφ, by nlinarith⟩

theorem posterior_veiled (P : VPost C lA lN a v s₀ s₁ D H) (hJ : {l | C.Justified l} = {lA, lN}) :
    (D ≤ H → C.prob s₀ * D ≤ C.prob s₁ * H → (D < H ∨ C.prob s₀ * D < C.prob s₁ * H) →
        stepSuffering C {l | C.Justified l} = {lA}) ∧
      (H ≤ D → C.prob s₁ * H ≤ C.prob s₀ * D → (H < D ∨ C.prob s₁ * H < C.prob s₀ * D) →
        stepSuffering C {l | C.Justified l} = {lN}) ∧
      ((H < D ∧ C.prob s₀ * D < C.prob s₁ * H) ∨ (D < H ∧ C.prob s₁ * H < C.prob s₀ * D) ∨
          (D = H ∧ C.prob s₀ = C.prob s₁) →
        stepSuffering C {l | C.Justified l} = {lA, lN}) := by
  have pA : VeiledProtects C lA ↔ ¬ VSuperior C lN lA :=
    veiled_pair P.two P.feasN fun s b _ => P.noConsent lA s b
  have pN : VeiledProtects C lN ↔ ¬ VSuperior C lA lN :=
    veiled_pair (fun k hk => (P.two k hk).symm) P.feasA fun s b _ => P.noConsent lN s b
  refine ⟨fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_, fun h => ?_⟩
  · have hs := (act_superior_iff P).2 ⟨h1, h2, h3⟩
    show filterOr C {l | C.Justified l} (VeiledProtects C) = {lA}
    rw [hJ]
    exact General.filterOr_pair (pA.2 (vSuperior_asymm hs)) fun h => pN.1 h hs
  · have hs := (omit_superior_iff P).2 ⟨h1, h2, h3⟩
    show filterOr C {l | C.Justified l} (VeiledProtects C) = {lN}
    rw [hJ, Set.pair_comm]
    exact General.filterOr_pair (pN.2 (vSuperior_asymm hs)) fun h => pA.1 h hs
  · have nA : ¬ VSuperior C lA lN := fun hs => by
      obtain ⟨h1, h2, h3⟩ := (act_superior_iff P).1 hs
      rcases h with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · linarith
      · nlinarith [C.prob_pos s₀, C.prob_pos s₁]
      · rw [k1, k2] at h3
        rcases h3 with h3 | h3 <;> exact lt_irrefl _ h3
    have nN : ¬ VSuperior C lN lA := fun hs => by
      obtain ⟨h1, h2, h3⟩ := (omit_superior_iff P).1 hs
      rcases h with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · nlinarith [C.prob_pos s₀, C.prob_pos s₁]
      · linarith
      · rw [k1, k2] at h3
        rcases h3 with h3 | h3 <;> exact lt_irrefl _ h3
    show filterOr C {l | C.Justified l} (VeiledProtects C) = {lA, lN}
    rw [hJ]
    refine StepOrder.filterOr_idle fun l hl => ?_
    rcases hl with rfl | hl
    · exact pA.2 nN
    · rw [Set.mem_singleton_iff] at hl
      rw [hl]
      exact pN.2 nA

alias I16_4_veiled := posterior_veiled

alias I17_6_veiled := posterior_veiled

alias defence_record_veiled := posterior_veiled

end Posterior

open Step1DefaultsB in

theorem sp_veiled (M : SPData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.a < M.b → (contract M.spec).Cascade I t = {true}) ∧
      (2 * M.b ≤ M.a → (contract M.spec).Cascade I t = {false}) ∧
      (M.b < M.a → M.a < 2 * M.b →
        stepSuffering (contract M.spec) {l | (contract M.spec).Justified l} =
          {l | (contract M.spec).Justified l} ∧
        (t ≤ 0 → t ≤ M.g - M.a →
          Step1Veiled.step6 (contract M.spec) Finset.univ
            ((contract M.spec).Cascade (StepOrder.instOf M.spec) t) = {true})) :=
  ⟨(M.cascade I t).1, (M.cascade I t).2, fun h1 h2 =>
    ⟨M.band_veiled, fun ht0 hta => (Step1Veiled.cascadeV_eq_cascade (contract M.spec) (fun _ _ _ h => h) _ t) ▸ (Step1Veiled.sp_band M h1 h2 ht0 hta).2⟩⟩

open Step1DefaultsB in

theorem ex_veiled (M : EXData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.u ≤ M.r → (contract M.spec).Cascade I t = {true}) ∧
      (2 * M.r ≤ M.u → (contract M.spec).Cascade I t = {false}) ∧
      (M.r < M.u → M.u < 2 * M.r →
        stepSuffering (contract M.spec) {l | (contract M.spec).Justified l} =
          {l | (contract M.spec).Justified l} ∧
        (t ≤ 0 → t ≤ M.g - M.u →
          Step1Veiled.step6 (contract M.spec) Finset.univ
            ((contract M.spec).Cascade (StepOrder.instOf M.spec) t) = {true})) :=
  ⟨(M.cascade I t).1, (M.cascade I t).2, fun h1 h2 =>
    ⟨M.band_veiled, fun ht0 htu => (Step1Veiled.cascadeV_eq_cascade (contract M.spec) (fun _ _ _ h => h) _ t) ▸ (Step1Veiled.ex_band M h1 h2 ht0 htu).2⟩⟩

open Step1DefaultsB in

theorem aw_veiled (M : AWData) (h1 : M.α * M.e < M.h) (h2 : M.h < M.e) {t : ℝ} (ht0 : t ≤ 0)
    (hte : t ≤ M.g - M.e) :
    stepSuffering (contract M.spec) {l | (contract M.spec).Justified l} = {l | (contract M.spec).Justified l} ∧
      Step1Veiled.step6 (contract M.spec) Finset.univ
        ((contract M.spec).Cascade (StepOrder.instOf M.spec) t) = {false} :=
  ⟨M.band_veiled, (Step1Veiled.cascadeV_eq_cascade (contract M.spec) (fun _ _ _ h => h) _ t) ▸ (Step1Veiled.aw_band M h1 h2 ht0 hte).2⟩

open Step1DefaultsB in

theorem sm_veiled (M : SMData) :
    VeiledProtects (contract M.spec) true ∧ ¬ VeiledProtects (contract M.spec) false :=
  M.step1_veiled

theorem shared_veiled (r : Fin 2 → Bool) :
    VeiledProtects (contract Step1Products.Shared.spec) r ↔ ProtectsExAnte (contract Step1Products.Shared.spec) r :=
  (Step1Products.Shared.veiled_iff r).trans (Step1Products.Shared.protects_iff r).symm

end Step1VeiledVerdicts
end Lex
