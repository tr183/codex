import Lex.LossAversionContract
import Lex.JointWitnessVI

open Finset

namespace Lex.LossAversion

open JointWitnessVI JointSociety JointWitnessII JointWitnessIII JointWitnessIV

variable {lam κ : ℝ}

theorem justifiedX_LA (hκ : 1 ≤ κ) :
    (refDep (CX lam) ((CX lam).welfare (cX lam (.inl lStar))) κ hκ).Justified (cX lam (.inl lStar)) :=
  justified_ref hκ justifiedX

theorem jointL_anchored_LA (hlam : 1 < lam) (hκ : 1 ≤ κ) :
    ∃ l : (CX lam).Law, (CX lam).Justified l ∧
      (refDep (CX lam) ((CX lam).welfare l) κ hκ).Justified l ∧
      (∃ l₀ : (CX lam).Law, (refDep (CX lam) ((CX lam).welfare l) κ hκ).ParetoBetter l l₀ ∧
        ¬ (refDep (CX lam) ((CX lam).welfare l) κ hκ).Justified l₀) ∧
      (∃ l₂ : (CX lam).Law, (refDep (CX lam) ((CX lam).welfare l) κ hκ).Superior l l₂) ∧
      (∃ lD : (CX lam).Law, (refDep (CX lam) ((CX lam).welfare l) κ hκ).Superior l lD ∧
        ¬ (refDep (CX lam) ((CX lam).welfare l) κ hκ).Justified lD) ∧
      (∃ lN : (CX lam).Law, (refDep (CX lam) ((CX lam).welfare l) κ hκ).Superior l lN ∧
        ¬ (refDep (CX lam) ((CX lam).welfare l) κ hκ).Justified lN) ∧
      (∃ l' : (CX lam).Law, (refDep (CX lam) ((CX lam).welfare l) κ hκ).ParetoBetter l l') := by
  obtain ⟨I, l, F, permits, kills, bansUse, h, hh, cap, w, l₀, l₁, d, G, κ', host, b, base, v', go₀, nv, gv, cv, W₂, C₂, R, D, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64, c65, c66⟩ := jointL_CX (lam := lam) hlam
  have hf : l ∈ (CX lam).feasible := c8.1
  refine ⟨l, c8, justified_ref hκ c8, ⟨l₀, paretoBetter_ref hκ c31, fun hj => hj.2 l hf
      (Contract.superior_of_paretoBetter (paretoBetter_ref hκ c31))⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨l₂, -, -, hs⟩ := c43
    exact ⟨l₂, superior_ref hκ hs⟩
  · obtain ⟨-, lD, -, -, -, -, -, hs, -⟩ := c47
    exact ⟨lD, superior_ref hκ hs, not_justified_ref hκ hf hs⟩
  · obtain ⟨lN, -, -, -, -, -, -, -, hs, -⟩ := c48
    exact ⟨lN, superior_ref hκ hs, not_justified_ref hκ hf hs⟩
  · obtain ⟨l', -, hp⟩ := c50
    exact ⟨l', paretoBetter_ref hκ hp⟩

theorem whole_consistentLA (hlam1 : 103 / 100 ≤ lam) (hlam4 : lam ≤ 4) (hκ1 : 1 ≤ κ) (hκ4 : κ ≤ 4) :
    type_of% (whole_consistentVI hlam1 hlam4) ∧
    (refDep (CX lam) ((CX lam).welfare (cX lam (.inl lStar))) κ hκ1).Justified (cX lam (.inl lStar)) ∧
    type_of% (jointL_anchored_LA (lam := lam) (by linarith) hκ1) ∧
    (1 / 2 ≤ kfrac κ ∧ kfrac κ ≤ 4 / 5) := by
  refine ⟨whole_consistentVI hlam1 hlam4, justifiedX_LA hκ1, jointL_anchored_LA (by linarith) hκ1, ?_, ?_⟩
  · rw [← kfrac_one]; exact kfrac_strictMono.monotoneOn (by simp) (by simp; linarith) hκ1
  · rw [← kfrac_four]; exact kfrac_strictMono.monotoneOn (by simp; linarith) (by simp) hκ4

end Lex.LossAversion
