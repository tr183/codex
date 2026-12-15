import Lex.PremiseUT
import Lex.DueProcess
import Lex.Supermajority

open Finset Set

namespace Lex
namespace Clauses

section C24

open Admission AdmissionPremises

def C24_3 (A : Set ℝ) : Prop := ∀ θ ∈ A, ∀ φ, Chooser φ → permit θ φ ≤ ban θ φ

theorem C24_3_iff {A : Set ℝ} (hne : A.Nonempty) : C24_3 A ↔ _root_.Admission.Beats A ban permit := by
  constructor
  · intro h
    obtain ⟨θ₀, h₀⟩ := hne
    exact ⟨h, θ₀, h₀, _, chooser_min (-1), PremiseUT.cautious_strict θ₀⟩
  · exact fun h => h.1

theorem C24_3_range {A : Set ℝ} (hne : A.Nonempty) : C24_3 A ↔ A ⊆ Iic 2 :=
  (C24_3_iff hne).trans (PremiseUT.ban_beats_iff hne)

theorem C24_3_UT : C24_3 (Icc (-1/2) (3/2)) := PremiseUT.ban_beats_policy_range.1

end C24

section C40

variable {W : World} {C : Contract W} {E : Type} [DecidableEq E]

open DueProcess

def C40_4_bl (pen harm : ℝ) : Prop := harm = 11 / 10 * pen

theorem C40_4_bl_iff (T : Trial C E) (hχ : C.chance T.accused = C.chance T.victim) :
    C40_4_bl T.pen T.harm ↔ T.tOf id = 10 / 11 := by
  rw [T.tOf_id_eq_blackstone hχ, C40_4_bl]
  constructor <;> intro h <;> linarith

def C40_4_sev (wA wV pen harm : ℝ) : Prop := harm - pen ≤ wV - wA

theorem C40_4_sev_iff (T : Trial C E) (hph : T.pen ≤ T.harm) :
    C40_4_sev T.wA T.wV T.pen T.harm ↔ T.Severe := by
  constructor
  · intro h; exact ⟨by unfold C40_4_sev at h; linarith, by unfold C40_4_sev at h; linarith⟩
  · intro h; unfold C40_4_sev; linarith [h.finish]

end C40

section C60

open Supermajority

def C60_1 (n q : ℕ) : Prop := n < 2 * q ∧ 2 * q ≤ n + 2

theorem C60_1_iff {σ : Type*} {S : Finset σ} {pr : σ → ℝ} {cnt : σ → ℕ} {n : ℕ} (hpr : ∀ s ∈ S, 0 ≤ pr s)
    (hcnt : ∀ s ∈ S, cnt s ≤ n) {a : ℝ} (ha : 0 < a) (hpos : ∀ k ≤ n, 0 < mass S pr cnt k) {q : ℕ}
    (hq : q ≤ n + 1) : C60_1 n q ↔ Optimal S pr cnt n a a 0 q ∧ n < 2 * q := by
  rw [optimal_iff hpr hcnt (by linarith) hpos hq, atThreshold_symm_iff ha, C60_1]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1.le, h2⟩, h1⟩
  · rintro ⟨⟨-, h2⟩, h1⟩; exact ⟨h1, h2⟩

end C60

end Clauses
end Lex
