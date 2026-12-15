import Lex.Checks
import Lex.TermsEmergencies
import Lex.Accountability
import Lex.ChecksOrder

open Finset

set_option linter.unusedSectionVars false

namespace Lex
namespace Clauses
namespace Const

section A74

variable {W : World} {C : Contract W}

open Concentration

def C74_1 (Gx Gc κ : ℝ) : Prop := κ ≤ Gx - Gc

theorem C74_1_iff (E : Exposure C) {lK lX : C.Law} {Gx Gc D κ : ℝ}
    (hK : E.Gives lK (Gx - κ) (Gx - κ - D)) (hX : E.Gives lX Gc (Gc - D)) :
    C74_1 Gx Gc κ ↔ C.Prefers lK lX :=
  (ChecksOrder.harmCut_check_prefers_iff E hK hX).symm

def C74_1b (Gx Gc κ : ℝ) : Prop := Gx - Gc < κ

theorem C74_1b_iff (E : Exposure C) {lK lX : C.Law} {Gx Gc D κ : ℝ}
    (hK : E.Gives lK (Gx - κ) (Gx - κ - D)) (hX : E.Gives lX Gc (Gc - D)) :
    C74_1b Gx Gc κ ↔ C.Prefers lX lK ∧ ¬ C.Prefers lK lX := by
  have h1 := ChecksOrder.harmCut_check_prefers_iff E hK hX
  have hX' : E.Gives lX (Gc - 0) (Gc - 0 - D) := by simpa using hX
  have h2 := ChecksOrder.harmCut_check_prefers_iff (κ := 0) (Gx := Gc) (Gc := Gx - κ) E hX' hK
  unfold C74_1b
  rw [h1, h2]
  constructor
  · intro h; exact ⟨by linarith, by intro h'; linarith⟩
  · rintro ⟨_, h⟩; push_neg at h; exact h

end A74

section A77

variable {W : World} {C : Contract W} {holder : C.Office → W.Being} {l l' : C.Law}

def C77_2 (R : Checks.Chamber C holder l l') : Prop :=
  R.delayMass < (Checks.badChance C (holder R.acting) - Checks.jointBad C (holder R.acting) (holder R.checking)) *
    (R.harmMass - R.lostMass)

theorem C77_2_iff (hE : C.EqualBadChance) (R : Checks.Chamber C holder l l') (ha : W.actor (holder R.acting))
    (hc : W.actor (holder R.checking)) : C77_2 R ↔ R.Worth :=
  (R.worth_iff hE ha hc).symm

end A77

section A91

variable {W : World} {C : Contract W}

open TermsEmergencies

def C91_6 (M : Frequency C) (t : ℝ) : Prop :=
  Real.sqrt (2 * M.c / M.α) ≤ t ∧
    t ≤ Real.sqrt (2 * M.c / (M.pB / (M.pB + M.pG) * M.α))

theorem C91_6_iff (M : Frequency C) (hfeas : C.feasible = M.law '' Set.Ioi 0) {t : ℝ} (ht : 0 < t) :
    C91_6 M t ↔ C.Justified (M.law t) := by
  rw [M.justified_iff hfeas ht]
  have hB := M.pB_pos
  have hG := M.pG_pos
  have hα := M.hα
  have e : 2 * M.c / (M.pB / (M.pB + M.pG) * M.α) = 2 * M.c * (M.pB + M.pG) / (M.pB * M.α) := by
    field_simp
  unfold C91_6 Frequency.tB Frequency.tU
  rw [e]

end A91

section A98

variable {W : World} {C : Contract W}

open TermsEmergencies

def C98 (M : TermLimits C) (n : ℕ) : Prop :=
  M.m + 1 ≤ n ∧ (1 / ((M.m : ℝ) + 1) ≤ M.pB / (M.pB + M.pG) → n = M.m + 1)

theorem C98_iff (M : TermLimits C) {N : ℕ} (hfeas : C.feasible = M.law '' {n | 1 ≤ n ∧ n ≤ N}) (hN : M.m + 1 ≤ N)
    {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) : C98 M n ↔ C.Justified (M.law n) := by
  rw [M.justified_iff hfeas hN hn hnN]
  have hB := M.pB_pos
  have hG := M.pG_pos
  have hm : (0 : ℝ) < (M.m : ℝ) + 1 := by positivity
  have e : (1 / ((M.m : ℝ) + 1) ≤ M.pB / (M.pB + M.pG)) ↔ M.pG ≤ M.m * M.pB := by
    rw [div_le_div_iff₀ hm (by linarith)]
    constructor <;> intro h <;> linarith
  unfold C98
  rw [e]

end A98

section A99

variable {W : World} {C : Contract W} {E : Type} [DecidableEq E]

open Accountability

def C99_2 (R : Removal C E) (e : E) : Prop :=
  C.chance R.holder * R.L / (R.χG * R.H) < R.pB e / (R.pB e + R.pG e)

theorem C99_2_iff (R : Removal C E) (e : E) (hp : 0 < R.pB e + R.pG e) (hH : 0 < R.χG * R.H) :
    C99_2 R e ↔ 0 < R.net e :=
  (R.net_pos_iff e hp hH).symm

end A99

section A102

variable {W : World} {C : Contract W}

open TermsEmergencies

def C102_2 (M : Sunset C) (D : ℝ) : Prop :=
  D ≤ ((1 - M.pB / (M.pB + M.pG)) * M.B - M.pB / (M.pB + M.pG) * M.a) /
    ((1 - M.pB / (M.pB + M.pG)) * M.β + M.pB / (M.pB + M.pG) * M.α)

theorem C102_2_iff (M : Sunset C) (hfeas : C.feasible = M.law '' Set.Ici 0) (hA : 0 ≤ M.A) {D : ℝ} (hD : 0 ≤ D) :
    C102_2 M D ↔ C.Justified (M.law D) := by
  rw [M.justified_iff hfeas hA hD]
  have hB := M.pB_pos
  have hG := M.pG_pos
  have hS : 0 < M.pB + M.pG := by linarith
  have e : ((1 - M.pB / (M.pB + M.pG)) * M.B - M.pB / (M.pB + M.pG) * M.a) /
      ((1 - M.pB / (M.pB + M.pG)) * M.β + M.pB / (M.pB + M.pG) * M.α) = M.Dstar := by
    unfold Sunset.Dstar Sunset.A Sunset.K
    have hK : 0 < M.pG * M.β + M.pB * M.α := add_pos (mul_pos hG M.hβ) (mul_pos hB M.hα)
    rw [div_eq_div_iff (by
      have : (1 - M.pB / (M.pB + M.pG)) * M.β + M.pB / (M.pB + M.pG) * M.α =
          (M.pG * M.β + M.pB * M.α) / (M.pB + M.pG) := by field_simp; ring
      rw [this]; positivity) hK.ne']
    field_simp
    ring
  unfold C102_2
  rw [e]

def C102_3 (M : Sunset C) : Prop :=
  (1 - M.pB / (M.pB + M.pG)) * M.B ≤ M.pB / (M.pB + M.pG) * M.a

theorem C102_3_iff (M : Sunset C) (hfeas : C.feasible = M.law '' Set.Ici 0) :
    C102_3 M ↔ ∀ D, 0 < D → C.Superior (M.law 0) (M.law D) := by
  have hB := M.pB_pos
  have hG := M.pG_pos
  have hS : 0 < M.pB + M.pG := by linarith
  have e : C102_3 M ↔ M.A ≤ 0 := by
    unfold C102_3 Sunset.A
    rw [one_sub_div hS.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]
    constructor <;> intro h <;> nlinarith
  rw [e]
  constructor
  · intro hA D hD; exact M.none_superior hA hD
  · intro h
    by_contra hA
    push_neg at hA
    have hK : 0 < M.K := M.K_pos
    have hDs : 0 < M.Dstar := div_pos hA hK
    have hj := (M.justified_iff hfeas hA.le hDs.le).2 le_rfl
    exact hj.2 (M.law 0) (by rw [hfeas]; exact ⟨0, Set.mem_Ici.2 (le_refl 0), rfl⟩) (h _ hDs)

end A102

end Const
end Clauses
end Lex
