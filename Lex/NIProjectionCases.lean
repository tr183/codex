import Lex.Axioms

namespace Lex
namespace NIProjectionCases

noncomputable def rnLiab (φ : ℝ → ℝ) : ℝ := (1 / 2) * φ 1 + (1 / 2) * φ 0

noncomputable def rnCtrl (φ : ℝ → ℝ) (a : ℝ) : ℝ :=
  (1 / 2) * φ (7 / 8) + (1 / 4) * φ (7 / 8 - a) + (1 / 4) * φ (a - 1 / 8)

theorem rn_control_ge {φ : ℝ → ℝ} (hφ : Chooser φ) {a : ℝ} (h1 : 1 / 2 ≤ a) (h2 : a ≤ 7 / 8) :
    rnLiab φ ≤ rnCtrl φ a := by
  have s1 : φ (3 / 4) - φ (a - 1 / 8) ≤ φ (7 / 8 - a) - φ 0 :=
    Contract.chooser_incr hφ (by linarith) (by linarith) (by ring)
  have s2 : φ 1 - φ (7 / 8) ≤ φ (1 / 8) - φ 0 :=
    Contract.chooser_incr hφ (by norm_num) (by norm_num) (by norm_num)
  have s3 : φ 1 - φ (7 / 8) ≤ φ (2 / 8) - φ (1 / 8) :=
    Contract.chooser_incr hφ (by norm_num) (by norm_num) (by norm_num)
  have s4 : φ (2 / 8) ≤ φ (3 / 4) := hφ.1 (by norm_num)
  unfold rnLiab rnCtrl
  linarith

theorem rn_control_gt_id (a : ℝ) : rnLiab id < rnCtrl id a := by
  unfold rnLiab rnCtrl; simp only [id]; linarith

theorem rn_liability_wins {a : ℝ} (h2 : 7 / 8 < a) :
    rnCtrl (fun x => min x 0) a < rnLiab (fun x => min x 0) := by
  unfold rnLiab rnCtrl
  dsimp only
  rw [min_eq_right (by norm_num : (0 : ℝ) ≤ 7 / 8), min_eq_left (by linarith : 7 / 8 - a ≤ 0),
    min_eq_right (by linarith : (0 : ℝ) ≤ a - 1 / 8), min_eq_right (by norm_num : (0 : ℝ) ≤ 1), min_self]
  linarith

noncomputable def gTrustee (φ : ℝ → ℝ) : ℝ := (1 / 3) * φ (-2) + (2 / 3) * φ 1

noncomputable def gFloor (φ : ℝ → ℝ) (x : ℝ) : ℝ := (1 / 3) * φ (-1 / 2 - 3 * x) + (2 / 3) * φ (-1 / 2 + 3 * x / 2)

theorem guard_floor_never_superior (x : ℝ) : gFloor id x < gTrustee id := by
  unfold gFloor gTrustee; simp only [id]; linarith

theorem guard_min_prefers_floor {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1 / 2) :
    gFloor (fun y => min y (-1 / 2 - 3 * x)) x - gTrustee (fun y => min y (-1 / 2 - 3 * x)) = 1 / 2 - x ∧
      0 < 1 / 2 - x := by
  unfold gFloor gTrustee
  dsimp only
  rw [min_self, min_eq_right (by linarith : -1 / 2 - 3 * x ≤ -1 / 2 + 3 * x / 2),
    min_eq_left (by linarith : (-2 : ℝ) ≤ -1 / 2 - 3 * x), min_eq_right (by linarith : -1 / 2 - 3 * x ≤ (1 : ℝ))]
  constructor <;> linarith

theorem guard_trustee_dominates {φ : ℝ → ℝ} (hφ : Chooser φ) : gFloor φ (1 / 2) ≤ gTrustee φ := by
  unfold gFloor gTrustee
  have e1 : (-1 / 2 - 3 * (1 / 2) : ℝ) = -2 := by norm_num
  have e2 : φ (-1 / 2 + 3 * (1 / 2) / 2) ≤ φ 1 := hφ.1 (by norm_num)
  rw [e1]; linarith

end NIProjectionCases
end Lex
