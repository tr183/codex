import Lex.Basic

namespace Lex
namespace ConstRegimes

open Finset

structure EL where
  q : ℝ
  t : ℝ
  g : ℝ
  ℓ : ℝ
  b : ℝ
  ℓp : ℝ
  δT : ℝ
  adm : ℝ

namespace EL

variable (R : EL)

def net : ℝ := R.q * (R.t * R.g - (1 - R.t) * R.ℓ - R.b * R.ℓp) - R.δT * (R.q * (1 + R.b)) - R.adm

theorem el_survives_iff (hq : 0 < R.q) :
    0 < R.net ↔ (1 - R.t) * R.ℓ + R.b * R.ℓp + R.δT * (1 + R.b) + R.adm / R.q < R.t * R.g := by
  unfold net
  have e : R.adm / R.q * R.q = R.adm := div_mul_cancel₀ _ hq.ne'
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have := mul_le_mul_of_nonneg_left hc hq.le
    nlinarith
  · intro h
    have := mul_lt_mul_of_pos_left h hq
    nlinarith

theorem el_old_case (h1 : R.t = 1) (h2 : R.b = 0) (h3 : R.δT = 0) (h4 : R.adm = 0) : R.net = R.q * R.g := by
  unfold net; rw [h1, h2, h3, h4]; ring

theorem el_ban_of_error (hq : 0 ≤ R.q) (hb : 0 ≤ R.b) (hℓp : 0 ≤ R.ℓp) (hδ : 0 ≤ R.δT) (hadm : 0 ≤ R.adm)
    (herr : R.t * R.g ≤ (1 - R.t) * R.ℓ) : R.net ≤ 0 := by
  unfold net
  have h1 : R.t * R.g - (1 - R.t) * R.ℓ - R.b * R.ℓp ≤ 0 := by nlinarith
  have h2 : R.q * (R.t * R.g - (1 - R.t) * R.ℓ - R.b * R.ℓp) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq h1
  have h3 : 0 ≤ R.δT * (R.q * (1 + R.b)) := mul_nonneg hδ (mul_nonneg hq (by linarith))
  linarith

theorem el_directive_raises (R' : EL) (hq : R'.q = R.q) (hg : R'.g = R.g) (hl : R'.ℓ = R.ℓ) (hlp : R'.ℓp = R.ℓp)
    (hδ : R'.δT = R.δT) (hadm : R'.adm = R.adm) (ht : R.t ≤ R'.t) (hb : R'.b ≤ R.b) (hq0 : 0 ≤ R.q)
    (hg0 : 0 ≤ R.g) (hl0 : 0 ≤ R.ℓ) (hlp0 : 0 ≤ R.ℓp) (hδ0 : 0 ≤ R.δT) : R.net ≤ R'.net := by
  unfold net
  rw [hq, hg, hl, hlp, hδ, hadm]
  have h1 : R.t * (R.g + R.ℓ) ≤ R'.t * (R.g + R.ℓ) := mul_le_mul_of_nonneg_right ht (by linarith)
  have h2 : R'.b * (R.ℓp + R.δT) ≤ R.b * (R.ℓp + R.δT) := mul_le_mul_of_nonneg_right hb (by linarith)
  have h3 : R.q * (R.t * (R.g + R.ℓ)) ≤ R.q * (R'.t * (R.g + R.ℓ)) := mul_le_mul_of_nonneg_left h1 hq0
  have h4 : R.q * (R'.b * (R.ℓp + R.δT)) ≤ R.q * (R.b * (R.ℓp + R.δT)) := mul_le_mul_of_nonneg_left h2 hq0
  nlinarith

theorem el_directive_idle (R' : EL) (hq : R'.q = R.q) (ht : R'.t = R.t) (hg : R'.g = R.g) (hl : R'.ℓ = R.ℓ)
    (hb : R'.b = R.b) (hlp : R'.ℓp = R.ℓp) (hδ : R'.δT = R.δT) (hadm : R'.adm = R.adm) : R'.net = R.net := by
  unfold net; rw [hq, ht, hg, hl, hb, hlp, hδ, hadm]

theorem el_verified_iff (hq : 0 < R.q) (h1 : R.t = 1) (h2 : R.b = 0) : 0 < R.net ↔ R.δT + R.adm / R.q < R.g := by
  rw [R.el_survives_iff hq, h1, h2]
  constructor <;> intro h <;> linarith

end EL

variable {O : Type*} [Fintype O]

def cnet (q v₀ g h δ : ℝ) (Pg Pc : O → ℝ) (S : Finset O) : ℝ :=
  q * ∑ o ∈ S, (v₀ * Pg o * (g - δ) - (1 - v₀) * Pc o * (h + δ))

def CPV (Pg Pc : O → ℝ) : Prop := ∀ o, Pg o = Pc o

theorem cpv_net {q v₀ g h δ : ℝ} {Pg Pc : O → ℝ} (hc : CPV Pg Pc) (S : Finset O) :
    cnet q v₀ g h δ Pg Pc S = q * (∑ o ∈ S, Pg o) * (v₀ * g - (1 - v₀) * h - δ) := by
  unfold cnet
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← hc o]
  ring

theorem cpv_ban {q v₀ g h δ : ℝ} {Pg Pc : O → ℝ} (hc : CPV Pg Pc) (hq : 0 ≤ q) (hP : ∀ o, 0 ≤ Pg o)
    (hCS : v₀ * g ≤ (1 - v₀) * h + δ) (S : Finset O) : cnet q v₀ g h δ Pg Pc S ≤ 0 := by
  rw [cpv_net hc]
  have h1 : 0 ≤ q * ∑ o ∈ S, Pg o := mul_nonneg hq (Finset.sum_nonneg fun o _ => hP o)
  exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)

theorem cpv_pass {q v₀ g h δ : ℝ} {Pg Pc : O → ℝ} (hc : CPV Pg Pc) (hq : 0 < q) (S : Finset O)
    (hS : 0 < ∑ o ∈ S, Pg o) (hgt : (1 - v₀) * h + δ < v₀ * g) : 0 < cnet q v₀ g h δ Pg Pc S := by
  rw [cpv_net hc]
  exact mul_pos (mul_pos hq hS) (by linarith)

theorem verified_pass {q v₀ g h δ : ℝ} {Pg Pc : O → ℝ} (S : Finset O) (hq : 0 < q) (hv : 0 < v₀)
    (hPg : ∀ o, 0 ≤ Pg o) (hS : 0 < ∑ o ∈ S, Pg o) (hPc : ∀ o ∈ S, Pc o = 0) (hg : δ < g) :
    0 < cnet q v₀ g h δ Pg Pc S := by
  unfold cnet
  have e : ∑ o ∈ S, (v₀ * Pg o * (g - δ) - (1 - v₀) * Pc o * (h + δ)) = v₀ * (g - δ) * ∑ o ∈ S, Pg o := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o ho => ?_
    rw [hPc o ho]; ring
  rw [e]
  exact mul_pos hq (mul_pos (mul_pos hv (by linarith)) hS)

end ConstRegimes
end Lex
