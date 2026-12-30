import Mathlib.Basic.Real.Basic
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

namespace Lex.WhoAttacks

variable {h s r k : ℝ}

open Classical in

def Consistent (h s r k : ℝ) (a : Prop) : Prop := a ↔ h + (if a then 0 else r * k) ≤ s

theorem yes_iff : Consistent h s r k True ↔ h ≤ s := by simp [Consistent]

theorem no_iff : Consistent h s r k False ↔ s < h + r * k := by simp [Consistent]

theorem some_answer (hr : 0 ≤ r * k) : Consistent h s r k True ∨ Consistent h s r k False := by
  rw [yes_iff, no_iff]
  rcases le_or_gt h s with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (by linarith)

theorem two_answers_iff : (Consistent h s r k True ∧ Consistent h s r k False) ↔ h ≤ s ∧ s < h + r * k := by rw [yes_iff, no_iff]

theorem by_itself (hr : 0 ≤ r * k) : Consistent h s r k (h ≤ s) := by
  unfold Consistent
  by_cases h1 : h ≤ s
  · simp [h1]
  · simp only [h1, ite_false, false_iff, not_le]; linarith [not_le.1 h1]

theorem seized_thief : Consistent (1 / 2) 1 (1 / 2) 3 True ∧ Consistent (1 / 2) 1 (1 / 2) 3 False := two_answers_iff.2 (by norm_num)

structure Judge where
  allows : ℕ → (ℕ → Prop) → Prop
  earlier : ∀ n T T', (∀ m < n, (T m ↔ T' m)) → (allows n T ↔ allows n T')

variable (J : Judge)

def Rightly (T : ℕ → Prop) : Prop := ∀ n, T n ↔ ¬ J.allows n T

theorem one_answer : ∃! T, Rightly J T := by
  let step : ∀ n : ℕ, (∀ m, m < n → Prop) → Prop := fun n ih => ¬ J.allows n fun m => ∃ hm : m < n, ih m hm
  let T : ℕ → Prop := (wellFounded_lt (α := ℕ)).fix step
  have eT : ∀ n, T n = ¬ J.allows n fun m => ∃ _ : m < n, T m := fun n => (wellFounded_lt (α := ℕ)).fix_eq step n
  refine ⟨T, fun n => ?_, fun T' h' => ?_⟩
  · rw [eT n]
    exact not_congr (J.earlier n _ _ fun m hm => ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩)
  · funext n
    refine propext ?_
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [h' n, eT n]
      exact not_congr (J.earlier n _ _ fun m hm => ⟨fun h => ⟨hm, (ih m hm).1 h⟩, fun h => (ih m hm).2 h.2⟩)

variable {J}

theorem exactly_one {T : ℕ → Prop} (hT : Rightly J T) {m n : ℕ} (against : T m → J.allows n T) (without : ¬ T m → ¬ J.allows n T) : T m ↔ ¬ T n := by
  rw [hT n, not_not]
  exact ⟨against, fun h => by by_contra h'; exact without h' h⟩

theorem arrest {T : ℕ → Prop} (hT : Rightly J T) {m n : ℕ} (allowed : J.allows m T) (without : ¬ T m → ¬ J.allows n T) : ¬ T m ∧ T n := by
  have h : ¬ T m := fun h => (hT m).1 h allowed
  exact ⟨h, (hT n).2 (without h)⟩

theorem unlawful_arrest {T : ℕ → Prop} (hT : Rightly J T) {m n : ℕ} (forbidden : ¬ J.allows m T) (against : T m → J.allows n T) : T m ∧ ¬ T n := by
  have h : T m := (hT m).2 forbidden
  exact ⟨h, fun h' => (hT n).1 h' (against h)⟩

theorem both_attack {T : ℕ → Prop} (hT : Rightly J T) {m n : ℕ} (h : ¬ J.allows m T) (h' : ¬ J.allows n T) : T m ∧ T n := ⟨(hT m).2 h, (hT n).2 h'⟩

structure Acts where
  harm : ℕ → ℝ
  spares : ℕ → ℝ
  answers : ℕ → Option ℕ
  before : ∀ n m, answers n = some m → m < n
  needed : ℕ → Prop

def Acts.judge (D : Acts) : Judge where
  allows n T := (∃ m, D.answers n = some m ∧ T m ∧ D.needed n) ∨ D.harm n ≤ D.spares n
  earlier n T T' h := by
    refine or_congr (exists_congr fun m => ?_) Iff.rfl
    refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, (h m (D.before n m h1)).1 h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, (h m (D.before n m h1)).2 h2, h3⟩⟩

theorem seizure (D : Acts) {T : ℕ → Prop} (hT : Rightly D.judge T) {m n : ℕ} (hm : D.answers m = none) (hn : D.answers n = some m) (hneed : D.needed n) (hharm : D.spares n < D.harm n) :
    (T m ↔ D.spares m < D.harm m) ∧ (T n ↔ ¬ T m) := by
  constructor
  · rw [hT m]
    show ¬ ((∃ i, D.answers m = some i ∧ T i ∧ D.needed m) ∨ _) ↔ _
    rw [hm, not_or, not_le]
    exact ⟨fun h => h.2, fun h => ⟨fun ⟨_, h1, _⟩ => (Option.some_ne_none _ h1.symm).elim, h⟩⟩
  · have := exactly_one hT (m := m) (n := n) (fun h => Or.inl ⟨m, hn, h, hneed⟩) (fun h h' => by
      rcases h' with ⟨i, h1, h2, -⟩ | h'
      · rw [hn, Option.some_inj] at h1; exact h (h1 ▸ h2)
      · exact absurd hharm (not_lt.2 h'))
    rw [this, not_not]

theorem same_instant (a b : Prop) : ((a ↔ ¬ b) ∧ (b ↔ ¬ a)) ↔ (a ∧ ¬ b) ∨ (¬ a ∧ b) := by tauto

theorem both_by_themselves (D : Acts) {T : ℕ → Prop} (hT : Rightly D.judge T) {m n : ℕ} (hm : D.answers m = none) (hn : D.answers n = none) (h1 : D.spares m < D.harm m) (h2 : D.spares n < D.harm n) : T m ∧ T n := by
  have key : ∀ {i}, D.answers i = none → D.spares i < D.harm i → ¬ D.judge.allows i T := fun hi h => by
    rintro (⟨j, h3, -⟩ | h3)
    · rw [hi] at h3; exact (Option.some_ne_none _ h3.symm).elim
    · exact absurd h (not_lt.2 h3)
  exact both_attack hT (key hm h1) (key hn h2)

end Lex.WhoAttacks
