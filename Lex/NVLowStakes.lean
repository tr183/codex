import Lex.Unverifiable

namespace Lex.UnverifiableDerive

open Lex.Unverifiable

variable {Ω X : Type*} [Fintype Ω]

theorem breakEven_ge_one (K : Class Ω X) (hk : 0 < K.k) (hD : 0 < K.D)
    (hlow : K.k * K.D ≤ (1 + K.b) * K.h) : 1 ≤ K.breakEven := by
  unfold Class.breakEven
  rw [le_div_iff₀ (mul_pos hk hD), one_mul]
  exact hlow

theorem nv_of_low_stakes (K : Class Ω X) (hk : 0 < K.k) (hD : 0 < K.D)
    (hlow : K.k * K.D ≤ (1 + K.b) * K.h) : K.NV := fun C _ =>
  (K.T.eff_le_one C).trans (breakEven_ge_one K hk hD hlow)

theorem premiseNV_of_low_stakes {𝒦 : Set (Class Ω X)}
    (h : ∀ K ∈ 𝒦, 0 < K.k ∧ 0 < K.D ∧ K.k * K.D ≤ (1 + K.b) * K.h) : PremiseNV 𝒦 :=
  fun K hK _ _ => nv_of_low_stakes K (h K hK).1 (h K hK).2.1 (h K hK).2.2

def AdmittedByRecord (n : ℕ) (α ε : ℝ) : Prop := 0 ≤ ε ∧ ε ≤ 1 ∧ α ≤ (1 - ε) ^ n

theorem eff_lt_of_record {n : ℕ} {α ε v : ℝ} (hv1 : v ≤ 1) (hcut : (1 - v) ^ n < α)
    (hA : AdmittedByRecord n α ε) : ε < v := by
  by_contra hc
  push_neg at hc
  have h1 : (1 - ε) ^ n ≤ (1 - v) ^ n :=
    pow_le_pow_left₀ (by linarith [hA.2.1]) (by linarith) n
  linarith [hA.2.2]

theorem nv_of_record (K : Class Ω X) {n : ℕ} {α : ℝ}
    (hrep : ∀ C : X → Prop, 0 < K.T.wt C → AdmittedByRecord n α (K.T.eff C))
    (hcut : 1 ≤ K.breakEven ∨ (K.breakEven ≤ 1 ∧ (1 - K.breakEven) ^ n < α)) : K.NV := by
  intro C hC
  rcases hcut with h1 | ⟨hle, hlt⟩
  · exact (K.T.eff_le_one C).trans h1
  · exact (eff_lt_of_record hle hlt (hrep C hC)).le

theorem sec_of_low_stakes (a : Act) (hlow : a.k * a.D ≤ (1 + a.b) * a.h) {N avoid enforce dread : ℝ} (hN : 0 ≤ N)
    (havoid : 0 ≤ avoid) (henf : 0 ≤ enforce) (P : Prop) :
    (Licence.mk (N * (a.eff * (a.k * a.D))) (N * ((1 + a.b) * a.h)) avoid enforce dread P).SEC := by
  refine sec_of_nv a ?_ hN havoid henf P
  have hbe : 1 ≤ a.breakEven := by
    unfold Act.breakEven
    rw [le_div_iff₀ (mul_pos a.k_pos a.D_pos), one_mul]
    exact hlow
  have he : a.eff ≤ 1 := by
    unfold Act.eff
    exact mul_le_one₀ a.t1 a.s0 a.s1
  exact he.trans hbe

end Lex.UnverifiableDerive
