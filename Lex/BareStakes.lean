import Lex.TwoRow
import Lex.BareVote

namespace Lex.BareStakes

open Finset ProcedureContract BareVote TwoRow

set_option linter.unusedSectionVars false

variable {Ω V Λ Pf : Type*} [Fintype Ω] [Fintype V] [Fintype Pf] [DecidableEq Pf]
variable {μ : Ω → ℝ} {w : V → ℝ} {u : Ω → V → Λ → ℝ} {ballot : Ω → Pf}

noncomputable def rankWorth {m : ℕ} (μ : Ω → ℝ) (ballot : Ω → Pf) (f : Ω → Fin m → ℝ) (φ : ℝ → ℝ) (p : Pf) (k : Fin m) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => ballot ω = p), μ ω * φ (f ω k)

theorem byRank_of_equal {m : ℕ} {rank : Pf → V → Λ → Fin m} {f : Ω → Fin m → ℝ} (h : EqualStakes u ballot rank f)
    (φ : ℝ → ℝ) : ByRank μ u ballot rank φ (rankWorth μ ballot f φ) := by
  intro p v x y
  unfold rankWorth
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [h ω v y, h ω v x, (Finset.mem_filter.1 hω).2, mul_sub]

theorem majority_of_equal (hμ : ∀ ω, 0 ≤ μ ω) {rank : Pf → V → Λ → Fin 2} {f : Ω → Fin 2 → ℝ}
    (h : EqualStakes u ballot rank f) (hf : ∀ ω, f ω 1 < f ω 0) (P : Pf → Λ) :
    (∀ Q, ¬ PSup μ w u ballot Q P) ↔ FollowsMajority μ w ballot rank P := by
  refine majority_iff (h := rankWorth μ ballot f) (fun φ _ => byRank_of_equal h φ) (fun φ hφ p => ?_) (fun p hp => ?_)
    (fun φ _ p hp => ?_) P
  · exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hφ.1 (hf ω).le) (hμ ω)
  · obtain ⟨ω, hω, h0⟩ := Finset.exists_lt_of_sum_lt (s := univ.filter fun ω => ballot ω = p) (f := fun _ => (0 : ℝ))
      (g := μ) (by simpa [ProcedureContract.mass] using hp)
    exact Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (hf ω).le (hμ ω)) ⟨ω, hω, mul_lt_mul_of_pos_left (hf ω) h0⟩
  · have hz : ∀ ω ∈ univ.filter (fun ω => ballot ω = p), μ ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => hμ ω).1
        (le_antisymm (not_lt.1 hp) (Finset.sum_nonneg fun ω _ => hμ ω))
    have e : ∀ k, rankWorth μ ballot f φ p k = 0 := fun k =>
      Finset.sum_eq_zero fun ω hω => by rw [hz ω hω, zero_mul]
    rw [e, e]

def stake (ω : Fin 2) (v : Fin 3) : ℝ := if v.val % 2 = ω.val then 3 else 1

def rk (_ : Unit) (v : Fin 3) (l : Fin 2) : Fin 2 := if v = 2 then 1 - l else l

def uu (ω : Fin 2) (v : Fin 3) (l : Fin 2) : ℝ := if rk () v l = 0 then stake ω v else 0

theorem not_equal (f : Fin 2 → Fin 2 → ℝ) : ¬ EqualStakes uu (fun _ => ()) rk f := fun h => by
  have h0 := h 0 0 0
  have h1 := h 0 1 0
  simp [uu, rk, stake] at h0 h1
  linarith

theorem weaker (φ : ℝ → ℝ) : ByRank (fun _ : Fin 2 => (1 : ℝ)) uu (fun _ => ()) rk φ
    fun _ k => if k = 0 then φ 3 + φ 1 else 2 * φ 0 := by
  intro p v x y
  simp only [Finset.filter_true, Fin.sum_univ_two, one_mul]
  fin_cases v <;> fin_cases x <;> fin_cases y <;> simp [uu, rk, stake] <;> ring

example : ∀ P : Unit → Fin 2, (∀ Q, ¬ PSup (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 3 => 1) uu (fun _ => ()) Q P) ↔
    FollowsMajority (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 3 => 1) (fun _ => ()) rk P := fun P => by
  refine majority_iff (h := fun φ _ k => if k = 0 then φ 3 + φ 1 else 2 * φ 0) (fun φ _ => weaker φ) (fun φ hφ _ => ?_)
    (fun _ _ => ?_) (fun φ _ p hp => absurd ?_ hp) P
  · have h1 := hφ.1 (show (0 : ℝ) ≤ 3 by norm_num)
    have h2 := hφ.1 (show (0 : ℝ) ≤ 1 by norm_num)
    simp only [one_ne_zero, ↓reduceIte]
    linarith
  · simp only [one_ne_zero, ↓reduceIte, id]
    norm_num
  · simp [ProcedureContract.mass]

end Lex.BareStakes

#print axioms Lex.BareStakes.byRank_of_equal
#print axioms Lex.BareStakes.majority_of_equal
#print axioms Lex.BareStakes.not_equal
#print axioms Lex.BareStakes.weaker
