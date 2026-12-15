import Lex.JointWitnessIII

namespace Lex
namespace NYDCivilMixed

open JointWitnessIII.Mixed

theorem prefers_larger {D cS cK : ℝ} {hD : 0 ≤ D} {hS : 0 ≤ cS} {hK : 0 ≤ cK} {θ θ' : Share}
    (hθ : θ.1 ≤ θ'.1) (hlev : -cS - (1 - θ'.1) * D / 3 ≤ -cK - θ'.1 * D) :
    (MC D cS cK hD hS hK).Prefers θ' θ := by
  refine Contract.Prefers.of_forall fun T φ hφ => ?_
  rw [value_MC, value_MC]
  rcases (mul_le_mul_of_nonneg_right hθ hD).eq_or_lt with he | hlt
  · rw [show (1 - θ'.1) * D = (1 - θ.1) * D by rw [sub_mul, sub_mul, he], ← he]
  · set Δ := θ'.1 * D - θ.1 * D with hΔ
    have hd : 0 < Δ := by linarith
    have key := HybridRisk.slope_compare hφ (t := -cK - θ'.1 * D) (y := -cS - (1 - θ'.1) * D / 3) hlev
      (d := Δ) (g := Δ / 3) hd (by linarith)
    have e1 : -cK - θ'.1 * D + Δ = -cK - θ.1 * D := by rw [hΔ]; ring
    have e2 : -cS - (1 - θ'.1) * D / 3 - Δ / 3 = -cS - (1 - θ.1) * D / 3 := by rw [hΔ]; ring
    rw [e1, e2] at key
    nlinarith

noncomputable def lev (D cS cK θ : ℝ) : ℝ := (-cK - θ * D) - (-cS - (1 - θ) * D / 3)

noncomputable def hat (D cS cK : ℝ) : ℝ := (3 * (cS - cK) + D) / (4 * D)

theorem lev_eq (D cS cK θ : ℝ) : lev D cS cK θ = (3 * (cS - cK) + D - 4 * D * θ) / 3 := by
  unfold lev; ring

theorem hat_le_iff {D cS cK θ : ℝ} (hD : 0 < D) : hat D cS cK ≤ θ ↔ 3 * (cS - cK) + D ≤ 4 * D * θ := by
  unfold hat
  rw [div_le_iff₀ (by linarith), show θ * (4 * D) = 4 * D * θ by ring]

theorem le_hat_iff {D cS cK θ : ℝ} (hD : 0 < D) : θ ≤ hat D cS cK ↔ 4 * D * θ ≤ 3 * (cS - cK) + D := by
  unfold hat
  rw [le_div_iff₀ (by linarith), show θ * (4 * D) = 4 * D * θ by ring]

theorem lev_nonpos_iff {D cS cK θ : ℝ} (hD : 0 < D) : lev D cS cK θ ≤ 0 ↔ hat D cS cK ≤ θ := by
  rw [lev_eq, div_le_iff₀ (by norm_num : (0 : ℝ) < 3), zero_mul, hat_le_iff hD]
  constructor <;> intro h <;> linarith

theorem lev_nonneg_iff {D cS cK θ : ℝ} (hD : 0 < D) : 0 ≤ lev D cS cK θ ↔ θ ≤ hat D cS cK := by
  rw [lev_eq, le_div_iff₀ (by norm_num : (0 : ℝ) < 3), zero_mul, le_hat_iff hD]
  constructor <;> intro h <;> linarith

noncomputable def proj (lo hi x : ℝ) : ℝ := max lo (min hi x)

theorem proj_mem {lo hi x : ℝ} (h : lo ≤ hi) : lo ≤ proj lo hi x ∧ proj lo hi x ≤ hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem proj_prefers {D cS cK : ℝ} {hD : 0 ≤ D} {hS : 0 ≤ cS} {hK : 0 ≤ cK} (hDpos : 0 < D) {lo hi : ℝ}
    (θs θ : Share) (hθs : θs.1 = proj lo hi (hat D cS cK)) (hlo : lo ≤ θ.1) (hhi : θ.1 ≤ hi) :
    (MC D cS cK hD hS hK).Prefers θs θ := by
  by_cases hlt : θ.1 < θs.1
  · refine prefers_larger hlt.le ?_
    have hle : θs.1 ≤ hat D cS cK := by
      rcases le_total lo (min hi (hat D cS cK)) with h | h
      · rw [hθs, proj, max_eq_right h]; exact min_le_right _ _
      · exfalso
        have : θs.1 = lo := by rw [hθs, proj, max_eq_left h]
        linarith
    have := (lev_nonneg_iff (cS := cS) (cK := cK) hDpos).2 hle
    unfold lev at this
    linarith
  · have hge : θs.1 ≤ θ.1 := not_lt.1 hlt
    rcases hge.eq_or_lt with heq | hgt
    · have : θs = θ := Subtype.ext heq
      rw [this]
      exact Contract.Prefers.of_forall fun _ _ _ => le_rfl
    · refine prefers_smaller hgt.le ?_
      have hhat : hat D cS cK ≤ θs.1 := by
        rcases le_total (hat D cS cK) hi with h | h
        · rw [hθs, proj, min_eq_right h]; exact le_max_right _ _
        · exfalso
          have : hi ≤ θs.1 := by rw [hθs, proj, min_eq_left h]; exact le_max_right _ _
          linarith
      have := (lev_nonpos_iff (cS := cS) (cK := cK) hDpos).2 hhat
      unfold lev at this
      linarith

theorem fine_restores {a b πS F : ℝ} (hπ : 0 < πS) :
    (∃ θ : ℝ, a ≤ θ ∧ b - F / πS ≤ 1 - θ) ↔ πS * (a + b - 1) ≤ F := by
  rw [care_interval_iff]
  have e : a + (b - F / πS) ≤ 1 ↔ a + b - 1 ≤ F / πS := by constructor <;> intro h <;> linarith
  rw [e, le_div_iff₀ hπ]
  constructor <;> intro h <;> linarith

end NYDCivilMixed
end Lex
