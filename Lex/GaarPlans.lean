import Lex.Identify

namespace Lex.GaarPlans

open Set Identify

inductive Law
  | rule
  | specific
  deriving DecidableEq

instance : Nonempty Law := ⟨.rule⟩

inductive Fact
  | loss
  | floor
  deriving DecidableEq

abbrev Completion := Bool × Bool

def obs : Fact → Completion → Bool
  | .loss, ω => ω.1
  | .floor, ω => ω.2

def P : Completion → Set Law
  | (false, false) => {.rule, .specific}
  | (false, true) => {.rule}
  | (true, _) => {.rule}

theorem implements_rule : Implements univ obs (taskChoose P) ∅ := by
  rw [implements_empty_iff ⟨(false, false), mem_univ _⟩]
  refine ⟨.rule, mem_iInter₂.2 fun ω _ => ?_⟩
  rcases ω with ⟨_ | _, _ | _⟩ <;> simp [P, taskChoose]

theorem P_ne_ff_ft : P (false, false) ≠ P (false, true) := by
  intro h
  have : Law.specific ∈ P (false, true) := by rw [← h]; simp [P]
  simp [P] at this

theorem P_ne_ff_tf : P (false, false) ≠ P (true, false) := by
  intro h
  have : Law.specific ∈ P (true, false) := by rw [← h]; simp [P]
  simp [P] at this

theorem settles_iff (T : Set Fact) : Settles univ obs P T ↔ T = univ := by
  constructor
  · intro h
    ext f
    simp only [mem_univ, iff_true]
    by_contra hf
    cases f
    · refine not_settles_of_missed (mem_univ (false, false)) (mem_univ (true, false)) P_ne_ff_tf ?_ h
      ext f; cases f <;> simp [differ, obs, hf]
    · refine not_settles_of_missed (mem_univ (false, false)) (mem_univ (false, true)) P_ne_ff_ft ?_ h
      ext f; cases f <;> simp [differ, obs, hf]
  · rintro rfl ω₁ _ ω₂ _ hag
    have h1 := hag .loss (mem_univ _)
    have h2 := hag .floor (mem_univ _)
    simp only [obs] at h1 h2
    rw [Prod.ext h1 h2]

theorem whole_iff (T : Set Fact) : Implements univ obs (taskWhole P) T ↔ T = univ := by
  exact implements_singleton_iff_settles.trans (settles_iff T)

def hiddenP : Bool → Set Law
  | false => {.rule, .specific}
  | true => {.rule}

def hiddenObs : Empty → Bool → Bool := fun f => f.elim

theorem hidden_not_settles (T : Set Empty) : ¬ Settles univ hiddenObs hiddenP T := by
  refine no_settling_of_indistinct (mem_univ false) (mem_univ true) ?_ ?_ T
  · intro h
    have : Law.specific ∈ hiddenP true := by rw [← h]; simp [hiddenP]
    simp [hiddenP] at this
  · ext f; exact f.elim

theorem hidden_implements : Implements univ hiddenObs (taskChoose hiddenP) ∅ := by
  rw [implements_empty_iff ⟨false, mem_univ _⟩]
  refine ⟨.rule, mem_iInter₂.2 fun ω _ => ?_⟩
  cases ω <;> simp [hiddenP, taskChoose]

end Lex.GaarPlans
