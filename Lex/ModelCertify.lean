import Lex.Basic

open Finset

namespace ModelCertify

open Lex

variable {n : ℕ}

def IsPrior (π : Fin n → ℝ) : Prop := (∀ m, 0 ≤ π m) ∧ ∑ m, π m = 1

def point (m : Fin n) : Fin n → ℝ := fun k => if k = m then 1 else 0

theorem point_isPrior (m : Fin n) : IsPrior (point m) :=
  ⟨fun k => by unfold point; split_ifs <;> norm_num, by simp [point]⟩

theorem sum_point (m : Fin n) (f : Fin n → ℝ) : ∑ k, point m k * f k = f m := by
  simp [point]

def priorValue (π : Fin n → ℝ) (v : Fin n → (ℝ → ℝ) → ℝ) (φ : ℝ → ℝ) : ℝ := ∑ m, π m * v m φ

def lotteryValue {ι : Type*} [Fintype ι] (φ : ℝ → ℝ) (p x : ι → ℝ) : ℝ := ∑ i, p i * φ (x i)

theorem joint_value {ι : Type*} [Fintype ι] (φ : ℝ → ℝ) (π : Fin n → ℝ) (p x : Fin n → ι → ℝ) :
    lotteryValue φ (fun mi : Fin n × ι => π mi.1 * p mi.1 mi.2) (fun mi => x mi.1 mi.2)
      = priorValue π (fun m ψ => lotteryValue ψ (p m) (x m)) φ := by
  simp only [lotteryValue, priorValue, Fintype.sum_prod_type, mul_sum, mul_assoc]

def AllPriorsWeak (a b : Fin n → (ℝ → ℝ) → ℝ) : Prop :=
  ∀ π, IsPrior π → ∀ φ, Chooser φ → priorValue π b φ ≤ priorValue π a φ

def Certified (a b : Fin n → (ℝ → ℝ) → ℝ) : Prop :=
  AllPriorsWeak a b ∧ ∃ π, IsPrior π ∧ ∃ φ, Chooser φ ∧ priorValue π b φ < priorValue π a φ

def WeakEvery (a b : Fin n → (ℝ → ℝ) → ℝ) : Prop := ∀ m φ, Chooser φ → b m φ ≤ a m φ

theorem allPriors_weak_iff (a b : Fin n → (ℝ → ℝ) → ℝ) : AllPriorsWeak a b ↔ WeakEvery a b := by
  constructor
  · intro h m φ hφ
    have := h (point m) (point_isPrior m) φ hφ
    simpa [priorValue, sum_point] using this
  · intro h π hπ φ hφ
    exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (h m φ hφ) (hπ.1 m)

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

def Modelwise (a b : Fin n → (ℝ → ℝ) → ℝ) : Prop :=
  ∀ m, (∀ φ, Chooser φ → b m φ ≤ a m φ) ∧ ∃ φ, Chooser φ ∧ b m φ < a m φ

theorem modelwise_imp_certified (hn : 0 < n) (a b : Fin n → (ℝ → ℝ) → ℝ) (h : Modelwise a b) :
    Certified a b := by
  rw [certified_iff]
  obtain ⟨φ, hφ, hlt⟩ := (h ⟨0, hn⟩).2
  exact ⟨fun m φ hφ => (h m).1 φ hφ, ⟨0, hn⟩, φ, hφ, hlt⟩

def single (w : Fin n → ℝ) : Fin n → (ℝ → ℝ) → ℝ := fun m φ => φ (w m)

theorem certified_not_modelwise :
    Certified (single ![1, 0]) (single ![0, 0]) ∧ ¬ Modelwise (single ![1, 0]) (single ![0, 0]) := by
  refine ⟨(certified_iff _ _).2 ⟨fun m φ hφ => ?_, 0, id, chooser_id, by simp [single]⟩, ?_⟩
  · fin_cases m
    · exact hφ.1 (by norm_num : (0 : ℝ) ≤ 1)
    · simp [single]
  · intro h
    obtain ⟨φ, -, hlt⟩ := (h 1).2
    simp [single] at hlt

noncomputable def A : Fin 2 → (ℝ → ℝ) → ℝ := single ![10, -1]

noncomputable def B : Fin 2 → (ℝ → ℝ) → ℝ := single ![-10, 1]

noncomputable def half : Fin 2 → ℝ := fun _ => 1 / 2

theorem half_isPrior : IsPrior half := ⟨fun _ => by norm_num [half], by simp [half]⟩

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

theorem review_not_modelwise : ¬ WeakEvery A B ∧ ¬ WeakEvery B A := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h 1 id chooser_id
    simp [A, B, single] at this
    norm_num at this
  · have := h 0 id chooser_id
    simp [A, B, single] at this
    norm_num at this

theorem review_not_allPriors : ¬ Certified A B ∧ ¬ Certified B A := by
  rw [certified_iff, certified_iff]
  exact ⟨fun h => review_not_modelwise.1 h.1, fun h => review_not_modelwise.2 h.1⟩

theorem consistency_model :
    IsPrior half ∧ Certified (single ![1, 0]) (single ![0, 0]) ∧
      ¬ Modelwise (single ![1, 0]) (single ![0, 0]) ∧ Certified (single ![1, 1]) (single ![0, 0]) := by
  refine ⟨half_isPrior, certified_not_modelwise.1, certified_not_modelwise.2,
    (certified_iff _ _).2 ⟨fun m φ hφ => ?_, 0, id, chooser_id, by simp [single]⟩⟩
  fin_cases m <;> exact hφ.1 (by norm_num : (0 : ℝ) ≤ 1)

end ModelCertify
