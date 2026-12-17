import Lex.Clauses.Criminal_8
import Lex.Step1VeiledVerdicts
import Lex.ResidueOrder
import Lex.Defences
import Lex.ConflictOfLaws
import Lex.Rectification

open Finset Filter

namespace Lex
namespace Clauses
namespace Criminal

section PickC

variable {W : World} {C : Contract W}

theorem pickC {a b : C.Law} (hm : C.feasible = {a, b}) (I : Institutions C) (t : ℝ) (hn : b ∉ C.Cascade I t)
    (c : C.Law) : c ∈ C.Cascade I t ↔ c = a := by
  have hsub : ∀ x ∈ C.Cascade I t, x = a ∨ x = b := fun x hx => by
    have := (Contract.cascade_justified hx).1
    rw [hm] at this
    simpa using this
  obtain ⟨x, hx⟩ := Contract.cascade_nonempty I t (by rw [hm]; exact Set.toFinite _) (by rw [hm]; simp)
  constructor
  · intro hc
    rcases hsub c hc with h | h
    · exact h
    · exact absurd (h ▸ hc) hn
  · rintro rfl
    rcases hsub x hx with h | h
    · exact h ▸ hx
    · exact absurd (h ▸ hx) hn

end PickC

section R29_30

variable {W : World} {C : Contract W}

def R29_1 (I : Institutions C) (l : C.Law) (b : W.Being) (x : W.Liberty) (c : C.Law) : Prop := c = I.lift l b x

theorem R29_1_iff (I : Institutions C) (t : ℝ) {l : C.Law} {b : W.Being} {x : W.Liberty}
    (hm : C.feasible = {I.lift l b x, l})
    (hex : ∃ l' ∈ Contract.cascadeSuffering C, C.WeighedFreedomStrict I.competent I.lift l')
    (hx : ¬ C.free l b x) (hp : Lineages.ProtectsNoOne C I.competent l (I.lift l b x) b) (c : C.Law) :
    R29_1 I l b x c ↔ c ∈ C.Cascade I t :=
  (pickC hm I t (Defences.consent_ban_not_in_cascade I t hex hx (by rw [hm]; simp) hp) c).symm

def R30_1 (I : Institutions C) (l : C.Law) (b : W.Being) (x : W.Liberty) (c : C.Law) : Prop := c = I.lift l b x

theorem R30_1_iff (I : Institutions C) (t : ℝ) {l : C.Law} {b : W.Being} {x : W.Liberty}
    (hm : C.feasible = {I.lift l b x, l})
    (hex : ∃ l' ∈ Contract.cascadeSuffering C, C.WeighedFreedomStrict I.competent I.lift l')
    (hx : ¬ C.free l b x) (hp : Lineages.ProtectsNoOne C I.competent l (I.lift l b x) b) (c : C.Law) :
    R30_1 I l b x c ↔ c ∈ C.Cascade I t :=
  (pickC hm I t (Defences.consent_ban_not_in_cascade I t hex hx (by rw [hm]; simp) hp) c).symm

end R29_30

section R43

theorem sure_vs_lottery_iff {p₀ p₁ D H : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hD : 0 < D) (hH : 0 < H) :
    ((∀ φ, Chooser φ → p₀ * φ 0 + p₁ * φ (-H) ≤ (p₀ + p₁) * φ (-D)) ∧
        ∃ φ, Chooser φ ∧ p₀ * φ 0 + p₁ * φ (-H) < (p₀ + p₁) * φ (-D)) ↔
      (p₀ + p₁) * D ≤ p₁ * H := by
  constructor
  · rintro ⟨hw, -⟩
    have h := hw id chooser_id
    simp only [id] at h
    linarith
  · intro h
    have hDH : D < H := by nlinarith
    refine ⟨fun φ hφ => ?_, ?_⟩
    · have k := Suffering.two_point_mix hφ (x := H) (y := D) (α := p₁) (β := p₀ + p₁) (c := 0) hD.le hDH.le hH
        (by linarith) (by linarith)
      simp only [zero_sub] at k
      linarith
    · refine ⟨fun x => min x (-D), chooser_min _, ?_⟩
      have e1 : min (0 : ℝ) (-D) = -D := min_eq_right (by linarith)
      have e2 : min (-H) (-D) = -H := min_eq_left (by linarith)
      simp only [e1, e2, min_self]
      nlinarith

theorem lottery_vs_sure_iff {p₀ p₁ D H : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hD : 0 < D) (_hH : 0 < H) :
    ((∀ φ, Chooser φ → (p₀ + p₁) * φ (-D) ≤ p₀ * φ 0 + p₁ * φ (-H)) ∧
        ∃ φ, Chooser φ ∧ (p₀ + p₁) * φ (-D) < p₀ * φ 0 + p₁ * φ (-H)) ↔ H ≤ D := by
  constructor
  · rintro ⟨hw, -⟩
    have h := hw _ (chooser_min (-D))
    have e1 : min (0 : ℝ) (-D) = -D := min_eq_right (by linarith)
    rw [e1, min_self] at h
    by_contra hc
    have e2 : min (-H) (-D) = -H := min_eq_left (by linarith)
    rw [e2] at h
    nlinarith
  · intro h
    refine ⟨fun φ hφ => ?_, id, chooser_id, by simp only [id]; nlinarith⟩
    have a1 : φ (-D) ≤ φ 0 := hφ.1 (by linarith)
    have a2 : φ (-D) ≤ φ (-H) := hφ.1 (by linarith)
    nlinarith

variable {W : World} {C : Contract W}

open Contract Suffering

open Classical

structure R43Case (C : Contract W) (lA lN : C.Law) (a v : W.Being) (s₀ s₁ : C.State) (D H : ℝ) : Prop where
  two : ∀ k ∈ C.feasible, k = lA ∨ k = lN
  feasA : lA ∈ C.feasible
  feasN : lN ∈ C.feasible
  hav : a ≠ v
  hs : s₀ ≠ s₁
  states : C.states = {s₀, s₁}
  chance : C.chance a = C.chance v
  others : ∀ s b, b ≠ a → b ≠ v → C.suffering lA s b = C.suffering lN s b
  Aa : ∀ s, C.suffering lA s a = D
  Av : ∀ s, C.suffering lA s v = 0
  N1 : C.suffering lN s₁ v = H
  N0 : C.suffering lN s₀ v = 0
  Na : ∀ s, C.suffering lN s a = 0
  D_pos : 0 < D
  H_pos : 0 < H
  noConsent : ∀ l s b, ¬ C.consents l s b

variable {lA lN : C.Law} {a v : W.Being} {s₀ s₁ : C.State} {D H : ℝ}

theorem R43Case.outside (P : R43Case C lA lN a v s₀ s₁ D H) :
    ∀ s b, b ∉ ({a, v} : Finset W.Being) → C.suffering lA s b = C.suffering lN s b := by
  intro s b hb
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  exact P.others s b hb.1 hb.2

theorem R43Case.aval_A (P : R43Case C lA lN a v s₀ s₁ D H) (φ : ℝ → ℝ) :
    Step1Veiled.aval C {a, v} φ (Step1Veiled.negS C lA) =
      C.chance a * ((C.prob s₀ + C.prob s₁) * φ (-D) + (C.prob s₀ + C.prob s₁) * φ 0) := by
  unfold Step1Veiled.aval Step1Veiled.negS
  rw [P.states, Finset.sum_pair P.hs, Finset.sum_pair P.hav, Finset.sum_pair P.hav]
  simp only [P.Aa, P.Av, neg_zero, ← P.chance]
  ring

theorem R43Case.aval_N (P : R43Case C lA lN a v s₀ s₁ D H) (φ : ℝ → ℝ) :
    Step1Veiled.aval C {a, v} φ (Step1Veiled.negS C lN) =
      C.chance a * ((C.prob s₀ + C.prob s₁) * φ 0 + C.prob s₀ * φ 0 + C.prob s₁ * φ (-H)) := by
  unfold Step1Veiled.aval Step1Veiled.negS
  rw [P.states, Finset.sum_pair P.hs, Finset.sum_pair P.hav, Finset.sum_pair P.hav]
  simp only [P.Na, P.N0, P.N1, neg_zero, ← P.chance]
  ring

theorem R43Case.ne (P : R43Case C lA lN a v s₀ s₁ D H) : lA ≠ lN := by
  intro h
  have h1 := P.Aa s₀
  rw [h, P.Na s₀] at h1
  linarith [P.D_pos]

theorem R43_access_superior_iff (P : R43Case C lA lN a v s₀ s₁ D H) :
    VSuperior C lA lN ↔ (C.prob s₀ + C.prob s₁) * D ≤ C.prob s₁ * H := by
  have hc := C.chance_pos a
  rw [← sure_vs_lottery_iff (C.prob_pos s₀) (C.prob_pos s₁) P.D_pos P.H_pos]
  refine (Step1Veiled.vSuperior_iff_aval P.outside).trans ?_
  simp only [P.aval_A, P.aval_N]
  constructor
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨fun ψ hψ => by have := h1 ψ hψ; nlinarith, φ, hφ, by nlinarith⟩
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨fun ψ hψ => by have := h1 ψ hψ; nlinarith, φ, hφ, by nlinarith⟩

theorem R43_offence_superior_iff (P : R43Case C lA lN a v s₀ s₁ D H) : VSuperior C lN lA ↔ H ≤ D := by
  have hc := C.chance_pos a
  rw [← lottery_vs_sure_iff (C.prob_pos s₀) (C.prob_pos s₁) P.D_pos P.H_pos]
  refine (Step1Veiled.vSuperior_iff_aval fun s b hb => (P.outside s b hb).symm).trans ?_
  simp only [P.aval_A, P.aval_N]
  constructor
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨fun ψ hψ => by have := h1 ψ hψ; nlinarith, φ, hφ, by nlinarith⟩
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨fun ψ hψ => by have := h1 ψ hψ; nlinarith, φ, hφ, by nlinarith⟩

theorem R43_veiled (P : R43Case C lA lN a v s₀ s₁ D H) (hsum : C.prob s₀ + C.prob s₁ = 1)
    (hJ : {l | C.Justified l} = {lA, lN}) :
    (D ≤ C.prob s₁ * H → stepSuffering C {l | C.Justified l} = {lA}) ∧
      (H ≤ D → stepSuffering C {l | C.Justified l} = {lN}) ∧
      (C.prob s₁ * H < D → D < H → stepSuffering C {l | C.Justified l} = {lA, lN}) := by
  have pA : VeiledProtects C lA ↔ ¬ VSuperior C lN lA :=
    veiled_pair P.two P.feasN fun s b _ => P.noConsent lA s b
  have pN : VeiledProtects C lN ↔ ¬ VSuperior C lA lN :=
    veiled_pair (fun k hk => (P.two k hk).symm) P.feasA fun s b _ => P.noConsent lN s b
  have eA : VSuperior C lA lN ↔ D ≤ C.prob s₁ * H := by
    rw [R43_access_superior_iff P, hsum, one_mul]
  refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · have hs := eA.2 h
    show filterOr C {l | C.Justified l} (VeiledProtects C) = {lA}
    rw [hJ]
    exact General.filterOr_pair (pA.2 (vSuperior_asymm hs)) fun h => pN.1 h hs
  · have hs := (R43_offence_superior_iff P).2 h
    show filterOr C {l | C.Justified l} (VeiledProtects C) = {lN}
    rw [hJ, Set.pair_comm]
    exact General.filterOr_pair (pN.2 (vSuperior_asymm hs)) fun h => pA.1 h hs
  · have nA : ¬ VSuperior C lA lN := fun hs => by have := eA.1 hs; linarith
    have nN : ¬ VSuperior C lN lA := fun hs => by have := (R43_offence_superior_iff P).1 hs; linarith
    show filterOr C {l | C.Justified l} (VeiledProtects C) = {lA, lN}
    rw [hJ]
    refine StepOrder.filterOr_idle fun l hl => ?_
    rcases hl with rfl | hl
    · exact pA.2 nN
    · rw [Set.mem_singleton_iff] at hl
      subst hl
      exact pN.2 nA

def R43_2 (q D H : ℝ) : Prop := D ≤ q * H

theorem R43_2_iff (P : R43Case C lA lN a v s₀ s₁ D H) (hsum : C.prob s₀ + C.prob s₁ = 1)
    (hJ : {l | C.Justified l} = {lA, lN}) :
    R43_2 (C.prob s₁) D H ↔ stepSuffering C {l | C.Justified l} = {lA} := by
  obtain ⟨h1, h2, h3⟩ := R43_veiled P hsum hJ
  constructor
  · exact h1
  · intro h
    by_contra hn
    rw [R43_2, not_le] at hn
    rcases le_or_gt H D with hHD | hDH
    · rw [h2 hHD] at h
      exact P.ne (Set.singleton_eq_singleton_iff.1 h).symm
    · rw [h3 hn hDH] at h
      have : lN ∈ ({lA} : Set C.Law) := h ▸ Set.mem_insert_of_mem _ rfl
      exact P.ne (Set.mem_singleton_iff.1 this).symm

theorem R43_2_band (P : R43Case C lA lN a v s₀ s₁ D H) (hsum : C.prob s₀ + C.prob s₁ = 1)
    (hJ : {l | C.Justified l} = {lA, lN}) (h1 : C.prob s₁ * H < D) (h2 : D < H) :
    stepSuffering C {l | C.Justified l} = {lA, lN} ∧
      ∑ r, ResidueOrder.postπ (C.prob s₁) r * (-ResidueOrder.thrS D H true r) <
        ∑ r, ResidueOrder.postπ (C.prob s₁) r * (-ResidueOrder.thrS D H false r) :=
  ⟨(R43_veiled P hsum hJ).2.2 h1 h2, (ResidueOrder.post_regime_step6 _ D H).2 h1⟩

def R43_2_status (q D H : ℝ) : Prop := D / (D + H) < q

theorem R43_2_status_gap (P : R43Case C lA lN a v s₀ s₁ D H) (hsum : C.prob s₀ + C.prob s₁ = 1)
    (hJ : {l | C.Justified l} = {lA, lN}) (hHD : H ≤ D) (_h : R43_2_status (C.prob s₁) D H) :
    stepSuffering C {l | C.Justified l} = {lN} :=
  (R43_veiled P hsum hJ).2.1 hHD

theorem R43_2_status_example : R43_2_status (3 / 4) 1 1 ∧ ¬ R43_2 (3 / 4) 1 1 := by
  unfold R43_2_status R43_2
  norm_num

end R43

section R54_55

variable {W : World} {C : Contract W}

def R54_4 (f₁ f₂ x : ℝ) : Prop := x = max (f₂ - f₁) 0

theorem R54_4_iff (f₁ f₂ x : ℝ) : R54_4 f₁ f₂ x ↔ f₁ + x = max f₁ f₂ := by
  rw [← ConflictOfLaws.credit_restores f₁ f₂, R54_4]
  constructor
  · rintro rfl; rfl
  · intro h; linarith

def R54_6 (lC c : C.Law) : Prop := c = lC

theorem R54_6_iff {k t : W.Being} {lU lC : C.Law} (hm : C.feasible = {lC, lU}) (h : Contract.Harms C k t lU lC)
    (hk : W.actor k) (c : C.Law) : R54_6 lC c ↔ C.Justified c :=
  (pick2 hm (ConflictOfLaws.extradition_to_captured_rejected h hk (by rw [hm]; simp)) c).symm

def R55_4 (l' c : C.Law) : Prop := c = l'

theorem R55_4_iff {l l' : C.Law} {heir : W.Being} (hm : C.feasible = {l', l})
    (hc : ∀ s, C.welfare l s heir ≤ C.welfare l' s heir) (hlt : ∃ s, C.welfare l s heir < C.welfare l' s heir)
    (hout : ∀ s b, b ≠ heir → C.welfare l s b = C.welfare l' s b) (c : C.Law) : R55_4 l' c ↔ C.Justified c :=
  (pick2 hm (Rectification.heir_sanction_rejected (by rw [hm]; simp) hc hlt hout) c).symm

end R54_55

end Criminal
end Clauses
end Lex
