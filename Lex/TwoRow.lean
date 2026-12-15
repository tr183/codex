import Lex.ProcedureContract

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Lex.TwoRow

open Lex.ProcedureContract

section Equal

variable {Ω V Λ Pf : Type*} [Fintype Ω] [Fintype V] [Fintype Pf] [DecidableEq Pf] {m : ℕ}

def EqualStakes (u : Ω → V → Λ → ℝ) (ballot : Ω → Pf) (rank : Pf → V → Λ → Fin m) (f : Ω → Fin m → ℝ) : Prop :=
  ∀ ω v x, u ω v x = f ω (rank (ballot ω) v x)

noncomputable def cEq (μ : Ω → ℝ) (ballot : Ω → Pf) (f : Ω → Fin m → ℝ) (φ : ℝ → ℝ) : Pf → Λ → Fin m → ℝ :=
  fun p _ k => (∑ ω ∈ univ.filter (fun ω => ballot ω = p), μ ω * φ (f ω k)) / mass μ ballot p

theorem neutral_cEq (μ : Ω → ℝ) (ballot : Ω → Pf) (f : Ω → Fin m → ℝ) (φ : ℝ → ℝ) :
    Neutral (cEq (Λ := Λ) μ ballot f φ) :=
  fun _ _ _ _ => rfl

theorem exch_of_equal {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {u : Ω → V → Λ → ℝ} {ballot : Ω → Pf}
    {rank : Pf → V → Λ → Fin m} {f : Ω → Fin m → ℝ} (h : EqualStakes u ballot rank f) (φ : ℝ → ℝ) :
    Exch μ u ballot rank φ (cEq μ ballot f φ) := by
  intro p v x
  have e : ∑ ω ∈ univ.filter (fun ω => ballot ω = p), μ ω * φ (u ω v x) =
      ∑ ω ∈ univ.filter (fun ω => ballot ω = p), μ ω * φ (f ω (rank p v x)) := by
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [h, (Finset.mem_filter.1 hω).2]
  rw [e]
  unfold cEq
  by_cases hm : mass μ ballot p = 0
  · have hz : ∀ ω ∈ univ.filter (fun ω => ballot ω = p), μ ω = 0 := by
      unfold mass at hm
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => hμ ω)).1 hm
    rw [hm, zero_mul]
    exact Finset.sum_eq_zero fun ω hω => by rw [hz ω hω, zero_mul]
  · rw [mul_div_cancel₀ _ hm]

theorem sincere_of_equal {u : Ω → V → Λ → ℝ} {ballot : Ω → Pf} {rank : Pf → V → Λ → Fin m}
    {f : Ω → Fin m → ℝ} (h : EqualStakes u ballot rank f) (hf : ∀ ω, StrictAnti (f ω)) :
    Sincere u ballot rank := by
  intro ω v x y hxy
  rw [h, h]
  exact hf ω hxy

theorem two_law_iff_equal [Nonempty V] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {w : V → ℝ} {u : Ω → V → Λ → ℝ}
    {ballot : Ω → Pf} {rank : Pf → V → Λ → Fin 2} {f : Ω → Fin 2 → ℝ} (h : EqualStakes u ballot rank f)
    (hf : ∀ ω, StrictAnti (f ω)) (hbij : ∀ p v, Function.Bijective (rank p v)) (P : Pf → Λ) :
    (∀ Q, ¬ PSup μ w u ballot Q P) ↔ FollowsMajority μ w ballot rank P :=
  two_law_iff hμ (sincere_of_equal h hf) hbij
    (fun φ _ => ⟨cEq μ ballot f φ, exch_of_equal hμ h φ, neutral_cEq μ ballot f φ⟩) P

end Equal

section Stakes

variable {V Λ : Type*} [Fintype V]

theorem util_gain (w : V → ℝ) (b : V → ℝ) (s : Λ → ℝ) (u : V → Λ → ℝ) (first : V → Λ → Prop)
    [∀ v l, Decidable (first v l)] (hu : ∀ v l, u v l = b v + if first v l then s l else 0) (x y : Λ) :
    ∑ v, w v * u v y - ∑ v, w v * u v x =
      s y * ∑ v ∈ univ.filter (fun v => first v y), w v - s x * ∑ v ∈ univ.filter (fun v => first v x), w v := by
  have key : ∀ l, ∑ v, w v * u v l = ∑ v, w v * b v + s l * ∑ v ∈ univ.filter (fun v => first v l), w v := by
    intro l
    simp only [hu, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [key, key]
  ring

theorem util_head_count_iff {sx sy : ℝ} (hx : 0 < sx) (hy : 0 < sy) :
    (∀ Sx Sy : ℝ, 0 ≤ Sx → 0 ≤ Sy → (sx * Sx ≤ sy * Sy ↔ Sx ≤ Sy)) ↔ sx = sy := by
  constructor
  · intro h
    have h1 := (h 1 1 zero_le_one zero_le_one).2 le_rfl
    have h2 := (h sy sx hy.le hx.le).1 (by rw [mul_comm])
    linarith
  · rintro rfl Sx Sy _ _
    exact mul_le_mul_iff_of_pos_left hx

end Stakes

theorem tie_not_majority :
    FollowsMajority ModelQ.μ (fun _ => (1 : ℝ)) ModelQ.ballot ModelQ.rank (fun _ => 0) ∧
      PSup ModelQ.μ (fun _ => (1 : ℝ)) ModelQ.u ModelQ.ballot (fun _ => 1) (fun _ => 0) := by
  refine ⟨fun p _ y => ?_, ModelQ.minority_superior⟩
  cases p
  fin_cases y <;> simp [stand, ModelQ.rank, ModelQ.rq, Finset.sum_filter, Fin.sum_univ_three] <;> decide

namespace CommonGain

noncomputable def u : Fin 2 → Fin 2 → Fin 2 → ℝ := fun ω v l => if l = 0 then (if v = ω then 0 else 10) else 4

noncomputable def μ : Fin 2 → ℝ := fun _ => 1 / 2

def ballot : Fin 2 → Unit := fun _ => ()

def rank : Unit → Fin 2 → Fin 2 → Fin 2 := fun _ _ l => l

theorem every_voter_expects_more (v : Fin 2) : ∑ ω, μ ω * u ω v 1 < ∑ ω, μ ω * u ω v 0 := by
  fin_cases v <;> norm_num [μ, u, Fin.sum_univ_two]

theorem not_sincere : ¬ Sincere u ballot rank := by
  intro h
  have := h 0 0 0 1 (by decide)
  norm_num [u] at this

theorem both_unrejected :
    ¬ PSup μ (fun _ => (1 : ℝ)) u ballot (fun _ => 1) (fun _ => 0) ∧
      ¬ PSup μ (fun _ => (1 : ℝ)) u ballot (fun _ => 0) (fun _ => 1) := by
  constructor
  · rintro ⟨h, -⟩
    have := h id chooser_id
    norm_num [pval, μ, u, ballot, Fin.sum_univ_two] at this
  · rintro ⟨h, -⟩
    have := h (fun z => min z 4) (chooser_min 4)
    norm_num [pval, μ, u, ballot, Fin.sum_univ_two] at this

end CommonGain

end Lex.TwoRow
