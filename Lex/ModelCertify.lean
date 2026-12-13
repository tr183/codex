/-
Lex.ModelCertify: the veil's test across admitted models of the world (Constitution Article 140(3)).

The test of `Lex.Basic` and `Contract.value`: a chooser is a nondecreasing concave valuation `φ` (`Chooser`), and the
value of a law to a chooser is the expectation of `φ` over the lottery behind the veil (states, beings), `φ` applied
to each outcome. A law is superior when every chooser weakly prefers it and some chooser strictly (Article 1(2)).

Several admitted models of the world are **unresolved** when no probability over them is agreed. Behind the veil
nobody knows which model is true either, so each party holds some prior over the admitted models. The choosers are
then the pairs (valuation `φ`, prior `π` over the models), every prior admitted. Results, for finitely many models
`Fin n` and the value `v m φ` of a law in model `m` to the valuation `φ`:

1. **Joint lottery** (`joint_value`). If model `m` is a finite lottery (weights `p m i`, outcomes `x m i`) and the
   prior is `π`, the chooser's value of the whole lottery over models and outcomes, `φ` applied to each outcome as in
   `Contract.value`, is `∑ m, π m * (value in model m)`. So the expected value over models is not a further
   convention: it is the chooser's own valuation applied to the joint lottery, the concave `φ` applying to the whole.
2. **Every prior, weakly** (`allPriors_weak_iff`). Every chooser with every prior weakly prefers `a` to `b` exactly
   when, in every model, every chooser weakly prefers `a`.
3. **Every prior, certified** (`certified_iff`). `a` is certified over `b` (every chooser with every prior weakly,
   some chooser with some prior strictly) exactly when every chooser weakly prefers `a` in every model and some
   chooser strictly in at least one model. Point priors give one direction, the expectation the other.
4. **The model-by-model convention is stronger** (`modelwise_imp_certified`, `certified_not_modelwise`). Weak for all
   and strict for some in every model (the former text of Article 140(3)) implies the derived test when there is at
   least one model; the converse fails: `(1, 0)` against `(0, 0)` is certified but no chooser strictly prefers it in
   the second model.
5. **An agreed prior** (`review_agreed_certified`, `review_not_modelwise`, `review_not_allPriors`). Where a probability
   over the models is agreed, the models with it form one lottery and Article 1(2) applies to it directly. The
   outside review's example: two equiprobable models, `A` gives `(10, −1)`, `B` gives `(−10, 1)`. Under the agreed
   prior every chooser weakly prefers `A` and the utilitarian strictly; yet neither law is weakly preferred by every
   chooser in both models, and with no agreed prior `A` is not certified (the prior on the second model rejects it).
6. **Consistency model** (`consistency_model`): the premises are jointly satisfiable and the derived test is not
   vacuous: two models, one prior, a certified law.
-/
import Lex.Basic

open Finset

namespace ModelCertify

open Lex

variable {n : ℕ}

/-- A prior over the admitted models: nonnegative weights summing to one. -/
def IsPrior (π : Fin n → ℝ) : Prop := (∀ m, 0 ≤ π m) ∧ ∑ m, π m = 1

/-- The point prior on the model `m`. -/
def point (m : Fin n) : Fin n → ℝ := fun k => if k = m then 1 else 0

theorem point_isPrior (m : Fin n) : IsPrior (point m) :=
  ⟨fun k => by unfold point; split_ifs <;> norm_num, by simp [point]⟩

theorem sum_point (m : Fin n) (f : Fin n → ℝ) : ∑ k, point m k * f k = f m := by
  simp [point]

/-- The value to the chooser `(φ, π)` of a law worth `v m φ` in model `m`. -/
def priorValue (π : Fin n → ℝ) (v : Fin n → (ℝ → ℝ) → ℝ) (φ : ℝ → ℝ) : ℝ := ∑ m, π m * v m φ

/-! ## 1. The joint lottery over models and outcomes -/

/-- The value of a finite lottery (weights `p`, outcomes `x`) to `φ`, `φ` applied to each outcome. -/
def lotteryValue {ι : Type*} [Fintype ι] (φ : ℝ → ℝ) (p x : ι → ℝ) : ℝ := ∑ i, p i * φ (x i)

/-- **The joint lottery.** The chooser `φ` with prior `π` values the whole lottery over models and outcomes (weight
`π m * p m i` on the outcome `x m i`) at the prior's expectation of the values within the models. -/
theorem joint_value {ι : Type*} [Fintype ι] (φ : ℝ → ℝ) (π : Fin n → ℝ) (p x : Fin n → ι → ℝ) :
    lotteryValue φ (fun mi : Fin n × ι => π mi.1 * p mi.1 mi.2) (fun mi => x mi.1 mi.2)
      = priorValue π (fun m ψ => lotteryValue ψ (p m) (x m)) φ := by
  simp only [lotteryValue, priorValue, Fintype.sum_prod_type, mul_sum, mul_assoc]

/-! ## 2–3. Every prior -/

/-- Every chooser with every prior weakly prefers the law worth `a` to the law worth `b`. -/
def AllPriorsWeak (a b : Fin n → (ℝ → ℝ) → ℝ) : Prop :=
  ∀ π, IsPrior π → ∀ φ, Chooser φ → priorValue π b φ ≤ priorValue π a φ

/-- Certified across unresolved models: every chooser with every prior weakly, some chooser with some prior
strictly. -/
def Certified (a b : Fin n → (ℝ → ℝ) → ℝ) : Prop :=
  AllPriorsWeak a b ∧ ∃ π, IsPrior π ∧ ∃ φ, Chooser φ ∧ priorValue π b φ < priorValue π a φ

/-- In every model, every chooser weakly prefers `a`. -/
def WeakEvery (a b : Fin n → (ℝ → ℝ) → ℝ) : Prop := ∀ m φ, Chooser φ → b m φ ≤ a m φ

/-- **Every prior, weakly.** -/
theorem allPriors_weak_iff (a b : Fin n → (ℝ → ℝ) → ℝ) : AllPriorsWeak a b ↔ WeakEvery a b := by
  constructor
  · intro h m φ hφ
    have := h (point m) (point_isPrior m) φ hφ
    simpa [priorValue, sum_point] using this
  · intro h π hπ φ hφ
    exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (h m φ hφ) (hπ.1 m)

/-- **Every prior, certified**: weakly in every model, strictly in at least one model for some chooser. -/
theorem certified_iff (a b : Fin n → (ℝ → ℝ) → ℝ) :
    Certified a b ↔ WeakEvery a b ∧ ∃ m φ, Chooser φ ∧ b m φ < a m φ := by
  rw [Certified, allPriors_weak_iff]
  constructor
  · rintro ⟨hw, π, hπ, φ, hφ, hlt⟩
    refine ⟨hw, ?_⟩
    by_contra hne
    push Not at hne
    have : priorValue π a φ ≤ priorValue π b φ :=
      sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hne m φ hφ) (hπ.1 m)
    linarith
  · rintro ⟨hw, m, φ, hφ, hlt⟩
    exact ⟨hw, point m, point_isPrior m, φ, hφ, by simpa [priorValue, sum_point] using hlt⟩

/-! ## 4. The model-by-model convention -/

/-- The former Article 140(3): within every model, every chooser weakly and some chooser strictly. -/
def Modelwise (a b : Fin n → (ℝ → ℝ) → ℝ) : Prop :=
  ∀ m, (∀ φ, Chooser φ → b m φ ≤ a m φ) ∧ ∃ φ, Chooser φ ∧ b m φ < a m φ

theorem modelwise_imp_certified (hn : 0 < n) (a b : Fin n → (ℝ → ℝ) → ℝ) (h : Modelwise a b) :
    Certified a b := by
  rw [certified_iff]
  obtain ⟨φ, hφ, hlt⟩ := (h ⟨0, hn⟩).2
  exact ⟨fun m φ hφ => (h m).1 φ hφ, ⟨0, hn⟩, φ, hφ, hlt⟩

/-- Welfare `w m` of one position in model `m`, valued by `φ`. -/
def single (w : Fin n → ℝ) : Fin n → (ℝ → ℝ) → ℝ := fun m φ => φ (w m)

/-- **The converse fails**: `(1, 0)` against `(0, 0)` is certified, yet in the second model no chooser strictly
prefers it. -/
theorem certified_not_modelwise :
    Certified (single ![1, 0]) (single ![0, 0]) ∧ ¬ Modelwise (single ![1, 0]) (single ![0, 0]) := by
  refine ⟨(certified_iff _ _).2 ⟨fun m φ hφ => ?_, 0, id, chooser_id, by simp [single]⟩, ?_⟩
  · fin_cases m
    · exact hφ.1 (by norm_num : (0 : ℝ) ≤ 1)
    · simp [single]
  · intro h
    obtain ⟨φ, -, hlt⟩ := (h 1).2
    simp [single] at hlt

/-! ## 5. An agreed prior: the outside review's example -/

/-- Law `A`: `10` in the first model, `−1` in the second. -/
noncomputable def A : Fin 2 → (ℝ → ℝ) → ℝ := single ![10, -1]

/-- Law `B`: `−10` in the first model, `1` in the second. -/
noncomputable def B : Fin 2 → (ℝ → ℝ) → ℝ := single ![-10, 1]

/-- The agreed prior: the two models equiprobable. -/
noncomputable def half : Fin 2 → ℝ := fun _ => 1 / 2

theorem half_isPrior : IsPrior half := ⟨fun _ => by norm_num [half], by simp [half]⟩

/-- **Under the agreed equiprobable prior `A` is certified over `B`** (Article 1(2) applied to the one lottery):
every chooser weakly prefers `A`, the utilitarian strictly. -/
theorem review_agreed_certified :
    (∀ φ, Chooser φ → priorValue half B φ ≤ priorValue half A φ) ∧
      ∃ φ, Chooser φ ∧ priorValue half B φ < priorValue half A φ := by
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · have h1 : φ (-10) ≤ φ (-1) := hφ.1 (by norm_num)
    have h2 : φ 1 ≤ φ 10 := hφ.1 (by norm_num)
    simp only [priorValue, A, B, half, single, Fin.sum_univ_two]
    simp
    linarith
  · simp only [priorValue, A, B, half, single, Fin.sum_univ_two]
    norm_num

/-- **Model by model, neither law is certified over the other**: in the second model the utilitarian strictly
prefers `B`, in the first `A`. -/
theorem review_not_modelwise : ¬ WeakEvery A B ∧ ¬ WeakEvery B A := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h 1 id chooser_id
    simp [A, B, single] at this
    norm_num at this
  · have := h 0 id chooser_id
    simp [A, B, single] at this
    norm_num at this

/-- **With no agreed prior, `A` is not certified over `B`** (nor `B` over `A`): the point prior on the second model
and the utilitarian reject `A`. -/
theorem review_not_allPriors : ¬ Certified A B ∧ ¬ Certified B A := by
  rw [certified_iff, certified_iff]
  exact ⟨fun h => review_not_modelwise.1 h.1, fun h => review_not_modelwise.2 h.1⟩

/-! ## 6. Consistency model -/

/-- **Consistency model.** Two models, an agreed prior, and a law certified across them by the derived test but
not by the former model-by-model convention: the premises are satisfiable and the test is not vacuous. -/
theorem consistency_model :
    IsPrior half ∧ Certified (single ![1, 0]) (single ![0, 0]) ∧
      ¬ Modelwise (single ![1, 0]) (single ![0, 0]) ∧ Certified (single ![1, 1]) (single ![0, 0]) := by
  refine ⟨half_isPrior, certified_not_modelwise.1, certified_not_modelwise.2,
    (certified_iff _ _).2 ⟨fun m φ hφ => ?_, 0, id, chooser_id, by simp [single]⟩⟩
  fin_cases m <;> exact hφ.1 (by norm_num : (0 : ℝ) ≤ 1)

end ModelCertify
