import Lex.Identify

namespace Lex.IdentifyPlans

open Lex.Identify Set

namespace C_16_support__identify_P

def Af : Fin 2 → Finset (Fin 2) := ![{1}, {0}]
def obs : Fin 1 → Fin 2 → ℕ := ![![0, 1]]
def cost : Fin 1 → ℕ := ![1]
def best : Finset (Fin 1) := {0}
def policy : Fin 2 → Fin 2 := ![1, 0]
theorem implements_best : Implements (univ : Set (Fin 2)) obs (fun ω => (Af ω : Set (Fin 2))) (best : Set (Fin 1)) := by
  refine ⟨policy, ?_, ?_⟩
  · simp only [mem_univ, true_implies, Finset.mem_coe]; decide
  · unfold ReadsOnly; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
def witTable : List (Finset (Fin 1) × Finset (Fin 2)) := [(∅, {0, 1})]
def wit (T : Finset (Fin 1)) : Finset (Fin 2) := ((witTable.find? (·.1 = T)).map (·.2)).getD ∅
theorem wit_ok : ∀ T : Finset (Fin 1), ∑ f ∈ T, cost f < 1 → (wit T).Nonempty ∧
    (∀ a, ∃ ω ∈ wit T, a ∉ Af ω) ∧ ∀ ω₁ ∈ wit T, ∀ ω₂ ∈ wit T, ∀ f ∈ T, obs f ω₁ = obs f ω₂ := by
  decide +kernel
theorem cheaper_fail : ∀ T : Finset (Fin 1), ∑ f ∈ T, cost f < 1 →
    ¬ Implements (univ : Set (Fin 2)) obs (fun ω => (Af ω : Set (Fin 2))) (T : Set (Fin 1)) := by
  intro T hT
  obtain ⟨h1, h2, h3⟩ := wit_ok T hT
  exact not_implements_of_finset (by simp) h1 h2 fun ω₁ h₁ ω₂ h₂ f hf => h3 ω₁ h₁ ω₂ h₂ f (by simpa using hf)
def tree : Strategy (Fin 1) (Fin 2) := (.ask 0 (fun v => (if v = 1 then (.stop 0) else (if v = 0 then (.stop 1) else (.stop 0)))))
theorem tree_correct : Correct obs Af tree Finset.univ := by decide +kernel
theorem tree_cost : wcost obs cost tree Finset.univ = 1 := by decide +kernel
theorem least : leastCost obs cost Af 2 Finset.univ = 1 := by decide +kernel
theorem tree_optimal (s : Strategy (Fin 1) (Fin 2)) (hs : Correct obs Af s Finset.univ) :
    (1 : WithTop ℕ) ≤ wcost obs cost s Finset.univ := by
  have := leastCost_le obs cost Af s 2 Finset.univ (by simp) hs
  rwa [least] at this
end C_16_support__identify_P

namespace C_17_1__implement

def Af : Fin 24 → Finset (Fin 2) := ![{1}, {0, 1}, {0, 1}, {0}, {1}, {1}, {1}, {0, 1}, {0, 1}, {0}, {0, 1}, {0}, {0, 1}, {0, 1}, {0, 1}, {0}, {1}, {1}, {0, 1}, {0, 1}, {1}, {1}, {1}, {1}]
def obs : Fin 3 → Fin 24 → ℕ := ![![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3], ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]]
def cost : Fin 3 → ℕ := ![1, 1, 1]
def best : Finset (Fin 3) := {1, 0}
def policy : Fin 24 → Fin 2 := ![1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1]
theorem implements_best : Implements (univ : Set (Fin 24)) obs (fun ω => (Af ω : Set (Fin 2))) (best : Set (Fin 3)) := by
  refine ⟨policy, ?_, ?_⟩
  · simp only [mem_univ, true_implies, Finset.mem_coe]; decide
  · unfold ReadsOnly; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
def witTable : List (Finset (Fin 3) × Finset (Fin 24)) := [(∅, {0, 3}), ({1}, {0, 9}), ({0}, {0, 3}), ({2}, {3, 5})]
def wit (T : Finset (Fin 3)) : Finset (Fin 24) := ((witTable.find? (·.1 = T)).map (·.2)).getD ∅
theorem wit_ok : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < 2 → (wit T).Nonempty ∧
    (∀ a, ∃ ω ∈ wit T, a ∉ Af ω) ∧ ∀ ω₁ ∈ wit T, ∀ ω₂ ∈ wit T, ∀ f ∈ T, obs f ω₁ = obs f ω₂ := by
  decide +kernel
theorem cheaper_fail : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < 2 →
    ¬ Implements (univ : Set (Fin 24)) obs (fun ω => (Af ω : Set (Fin 2))) (T : Set (Fin 3)) := by
  intro T hT
  obtain ⟨h1, h2, h3⟩ := wit_ok T hT
  exact not_implements_of_finset (by simp) h1 h2 fun ω₁ h₁ ω₂ h₂ f hf => h3 ω₁ h₁ ω₂ h₂ f (by simpa using hf)
def tree : Strategy (Fin 3) (Fin 2) := (.ask 0 (fun v => (if v = 1 then (.stop 0) else (if v = 2 then (.stop 1) else (if v = 0 then (.ask 1 (fun v => (if v = 1 then (.stop 0) else (if v = 0 then (.stop 1) else (if v = 2 then (.stop 1) else (if v = 3 then (.stop 1) else (.stop 0))))))) else (.stop 0))))))
theorem tree_correct : Correct obs Af tree Finset.univ := by decide +kernel
theorem tree_cost : wcost obs cost tree Finset.univ = 2 := by decide +kernel
end C_17_1__implement

namespace C_17_1__identify_P

def Af : Fin 24 → Finset (Fin 3) := ![{2}, {0}, {0}, {1}, {2}, {2}, {2}, {0}, {0}, {1}, {0}, {1}, {0}, {0}, {0}, {1}, {2}, {2}, {0}, {0}, {2}, {2}, {2}, {2}]
def obs : Fin 3 → Fin 24 → ℕ := ![![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3], ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]]
def cost : Fin 3 → ℕ := ![1, 1, 1]
def best : Finset (Fin 3) := {1, 0, 2}
def policy : Fin 24 → Fin 3 := ![2, 0, 0, 1, 2, 2, 2, 0, 0, 1, 0, 1, 0, 0, 0, 1, 2, 2, 0, 0, 2, 2, 2, 2]
theorem implements_best : Implements (univ : Set (Fin 24)) obs (fun ω => (Af ω : Set (Fin 3))) (best : Set (Fin 3)) := by
  refine ⟨policy, ?_, ?_⟩
  · simp only [mem_univ, true_implies, Finset.mem_coe]; decide
  · unfold ReadsOnly; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
def witTable : List (Finset (Fin 3) × Finset (Fin 24)) := [(∅, {0, 1}), ({1}, {0, 1}), ({0}, {0, 1}), ({2}, {0, 2}), ({1, 0}, {0, 1}), ({1, 2}, {0, 8}), ({0, 2}, {0, 2})]
def wit (T : Finset (Fin 3)) : Finset (Fin 24) := ((witTable.find? (·.1 = T)).map (·.2)).getD ∅
theorem wit_ok : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < 3 → (wit T).Nonempty ∧
    (∀ a, ∃ ω ∈ wit T, a ∉ Af ω) ∧ ∀ ω₁ ∈ wit T, ∀ ω₂ ∈ wit T, ∀ f ∈ T, obs f ω₁ = obs f ω₂ := by
  decide +kernel
theorem cheaper_fail : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < 3 →
    ¬ Implements (univ : Set (Fin 24)) obs (fun ω => (Af ω : Set (Fin 3))) (T : Set (Fin 3)) := by
  intro T hT
  obtain ⟨h1, h2, h3⟩ := wit_ok T hT
  exact not_implements_of_finset (by simp) h1 h2 fun ω₁ h₁ ω₂ h₂ f hf => h3 ω₁ h₁ ω₂ h₂ f (by simpa using hf)
def tree : Strategy (Fin 3) (Fin 3) := (.ask 0 (fun v => (if v = 1 then (.ask 1 (fun v => (if v = 1 then (.ask 2 (fun v => (if v = 0 then (.stop 0) else (if v = 1 then (.stop 1) else (.stop 0))))) else (if v = 0 then (.ask 2 (fun v => (if v = 0 then (.stop 0) else (if v = 1 then (.stop 1) else (.stop 0))))) else (if v = 2 then (.stop 0) else (if v = 3 then (.ask 2 (fun v => (if v = 0 then (.stop 0) else (if v = 1 then (.stop 1) else (.stop 0))))) else (.stop 0))))))) else (if v = 2 then (.ask 1 (fun v => (if v = 1 then (.stop 0) else (if v = 0 then (.stop 2) else (if v = 2 then (.stop 2) else (if v = 3 then (.stop 2) else (.stop 0))))))) else (if v = 0 then (.ask 1 (fun v => (if v = 1 then (.ask 2 (fun v => (if v = 0 then (.stop 0) else (if v = 1 then (.stop 1) else (.stop 0))))) else (if v = 0 then (.ask 2 (fun v => (if v = 0 then (.stop 2) else (if v = 1 then (.stop 0) else (.stop 0))))) else (if v = 2 then (.stop 2) else (if v = 3 then (.ask 2 (fun v => (if v = 0 then (.stop 2) else (if v = 1 then (.stop 0) else (.stop 0))))) else (.stop 0))))))) else (.stop 0))))))
theorem tree_correct : Correct obs Af tree Finset.univ := by decide +kernel
theorem tree_cost : wcost obs cost tree Finset.univ = 3 := by decide +kernel
end C_17_1__identify_P

namespace C_30_3__implement

def Af : Fin 24 → Finset (Fin 2) := ![{1}, {0, 1}, {0, 1}, {0}, {1}, {1}, {1}, {0, 1}, {0, 1}, {0}, {0, 1}, {0}, {0, 1}, {0, 1}, {0, 1}, {0}, {1}, {1}, {0, 1}, {0, 1}, {1}, {1}, {1}, {1}]
def obs : Fin 3 → Fin 24 → ℕ := ![![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3], ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]]
def cost : Fin 3 → ℕ := ![1, 1, 1]
def best : Finset (Fin 3) := {1, 0}
def policy : Fin 24 → Fin 2 := ![1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1]
theorem implements_best : Implements (univ : Set (Fin 24)) obs (fun ω => (Af ω : Set (Fin 2))) (best : Set (Fin 3)) := by
  refine ⟨policy, ?_, ?_⟩
  · simp only [mem_univ, true_implies, Finset.mem_coe]; decide
  · unfold ReadsOnly; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
def witTable : List (Finset (Fin 3) × Finset (Fin 24)) := [(∅, {0, 3}), ({1}, {0, 9}), ({0}, {0, 3}), ({2}, {3, 5})]
def wit (T : Finset (Fin 3)) : Finset (Fin 24) := ((witTable.find? (·.1 = T)).map (·.2)).getD ∅
theorem wit_ok : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < 2 → (wit T).Nonempty ∧
    (∀ a, ∃ ω ∈ wit T, a ∉ Af ω) ∧ ∀ ω₁ ∈ wit T, ∀ ω₂ ∈ wit T, ∀ f ∈ T, obs f ω₁ = obs f ω₂ := by
  decide +kernel
theorem cheaper_fail : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < 2 →
    ¬ Implements (univ : Set (Fin 24)) obs (fun ω => (Af ω : Set (Fin 2))) (T : Set (Fin 3)) := by
  intro T hT
  obtain ⟨h1, h2, h3⟩ := wit_ok T hT
  exact not_implements_of_finset (by simp) h1 h2 fun ω₁ h₁ ω₂ h₂ f hf => h3 ω₁ h₁ ω₂ h₂ f (by simpa using hf)
def tree : Strategy (Fin 3) (Fin 2) := (.ask 0 (fun v => (if v = 0 then (.ask 1 (fun v => (if v = 0 then (.stop 1) else (if v = 3 then (.stop 1) else (if v = 1 then (.stop 0) else (if v = 2 then (.stop 1) else (.stop 0))))))) else (if v = 1 then (.stop 0) else (if v = 2 then (.stop 1) else (.stop 0))))))
theorem tree_correct : Correct obs Af tree Finset.univ := by decide +kernel
theorem tree_cost : wcost obs cost tree Finset.univ = 2 := by decide +kernel
end C_30_3__implement

namespace C_30_3__identify_P

def Af : Fin 24 → Finset (Fin 3) := ![{2}, {0}, {0}, {1}, {2}, {2}, {2}, {0}, {0}, {1}, {0}, {1}, {0}, {0}, {0}, {1}, {2}, {2}, {0}, {0}, {2}, {2}, {2}, {2}]
def obs : Fin 3 → Fin 24 → ℕ := ![![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3], ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]]
def cost : Fin 3 → ℕ := ![1, 1, 1]
def best : Finset (Fin 3) := {1, 0, 2}
def policy : Fin 24 → Fin 3 := ![2, 0, 0, 1, 2, 2, 2, 0, 0, 1, 0, 1, 0, 0, 0, 1, 2, 2, 0, 0, 2, 2, 2, 2]
theorem implements_best : Implements (univ : Set (Fin 24)) obs (fun ω => (Af ω : Set (Fin 3))) (best : Set (Fin 3)) := by
  refine ⟨policy, ?_, ?_⟩
  · simp only [mem_univ, true_implies, Finset.mem_coe]; decide
  · unfold ReadsOnly; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
def witTable : List (Finset (Fin 3) × Finset (Fin 24)) := [(∅, {0, 1}), ({1}, {0, 1}), ({0}, {0, 1}), ({2}, {0, 2}), ({1, 0}, {0, 1}), ({1, 2}, {0, 8}), ({0, 2}, {0, 2})]
def wit (T : Finset (Fin 3)) : Finset (Fin 24) := ((witTable.find? (·.1 = T)).map (·.2)).getD ∅
theorem wit_ok : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < 3 → (wit T).Nonempty ∧
    (∀ a, ∃ ω ∈ wit T, a ∉ Af ω) ∧ ∀ ω₁ ∈ wit T, ∀ ω₂ ∈ wit T, ∀ f ∈ T, obs f ω₁ = obs f ω₂ := by
  decide +kernel
theorem cheaper_fail : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < 3 →
    ¬ Implements (univ : Set (Fin 24)) obs (fun ω => (Af ω : Set (Fin 3))) (T : Set (Fin 3)) := by
  intro T hT
  obtain ⟨h1, h2, h3⟩ := wit_ok T hT
  exact not_implements_of_finset (by simp) h1 h2 fun ω₁ h₁ ω₂ h₂ f hf => h3 ω₁ h₁ ω₂ h₂ f (by simpa using hf)
def tree : Strategy (Fin 3) (Fin 3) := (.ask 0 (fun v => (if v = 0 then (.ask 1 (fun v => (if v = 0 then (.ask 2 (fun v => (if v = 0 then (.stop 2) else (if v = 1 then (.stop 0) else (.stop 0))))) else (if v = 3 then (.ask 2 (fun v => (if v = 0 then (.stop 2) else (if v = 1 then (.stop 0) else (.stop 0))))) else (if v = 1 then (.ask 2 (fun v => (if v = 0 then (.stop 0) else (if v = 1 then (.stop 1) else (.stop 0))))) else (if v = 2 then (.stop 2) else (.stop 0))))))) else (if v = 1 then (.ask 1 (fun v => (if v = 0 then (.ask 2 (fun v => (if v = 0 then (.stop 0) else (if v = 1 then (.stop 1) else (.stop 0))))) else (if v = 3 then (.ask 2 (fun v => (if v = 0 then (.stop 0) else (if v = 1 then (.stop 1) else (.stop 0))))) else (if v = 1 then (.ask 2 (fun v => (if v = 0 then (.stop 0) else (if v = 1 then (.stop 1) else (.stop 0))))) else (if v = 2 then (.stop 0) else (.stop 0))))))) else (if v = 2 then (.ask 1 (fun v => (if v = 0 then (.stop 2) else (if v = 3 then (.stop 2) else (if v = 1 then (.stop 0) else (if v = 2 then (.stop 2) else (.stop 0))))))) else (.stop 0))))))
theorem tree_correct : Correct obs Af tree Finset.univ := by decide +kernel
theorem tree_cost : wcost obs cost tree Finset.univ = 3 := by decide +kernel
end C_30_3__identify_P

namespace C_49_disclosure__identify_P

def Af : Fin 2 → Finset (Fin 2) := ![{1}, {0}]
def obs : Fin 1 → Fin 2 → ℕ := ![![0, 1]]
def cost : Fin 1 → ℕ := ![1]
def best : Finset (Fin 1) := {0}
def policy : Fin 2 → Fin 2 := ![1, 0]
theorem implements_best : Implements (univ : Set (Fin 2)) obs (fun ω => (Af ω : Set (Fin 2))) (best : Set (Fin 1)) := by
  refine ⟨policy, ?_, ?_⟩
  · simp only [mem_univ, true_implies, Finset.mem_coe]; decide
  · unfold ReadsOnly; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
def witTable : List (Finset (Fin 1) × Finset (Fin 2)) := [(∅, {0, 1})]
def wit (T : Finset (Fin 1)) : Finset (Fin 2) := ((witTable.find? (·.1 = T)).map (·.2)).getD ∅
theorem wit_ok : ∀ T : Finset (Fin 1), ∑ f ∈ T, cost f < 1 → (wit T).Nonempty ∧
    (∀ a, ∃ ω ∈ wit T, a ∉ Af ω) ∧ ∀ ω₁ ∈ wit T, ∀ ω₂ ∈ wit T, ∀ f ∈ T, obs f ω₁ = obs f ω₂ := by
  decide +kernel
theorem cheaper_fail : ∀ T : Finset (Fin 1), ∑ f ∈ T, cost f < 1 →
    ¬ Implements (univ : Set (Fin 2)) obs (fun ω => (Af ω : Set (Fin 2))) (T : Set (Fin 1)) := by
  intro T hT
  obtain ⟨h1, h2, h3⟩ := wit_ok T hT
  exact not_implements_of_finset (by simp) h1 h2 fun ω₁ h₁ ω₂ h₂ f hf => h3 ω₁ h₁ ω₂ h₂ f (by simpa using hf)
def tree : Strategy (Fin 1) (Fin 2) := (.ask 0 (fun v => (if v = 1 then (.stop 0) else (if v = 0 then (.stop 1) else (.stop 0)))))
theorem tree_correct : Correct obs Af tree Finset.univ := by decide +kernel
theorem tree_cost : wcost obs cost tree Finset.univ = 1 := by decide +kernel
theorem least : leastCost obs cost Af 2 Finset.univ = 1 := by decide +kernel
theorem tree_optimal (s : Strategy (Fin 1) (Fin 2)) (hs : Correct obs Af s Finset.univ) :
    (1 : WithTop ℕ) ≤ wcost obs cost s Finset.univ := by
  have := leastCost_le obs cost Af s 2 Finset.univ (by simp) hs
  rwa [least] at this
end C_49_disclosure__identify_P

namespace C_72_4__implement

def Af : Fin 24 → Finset (Fin 2) := ![{0}, {0, 1}, {0, 1}, {1}, {0}, {0}, {0}, {0, 1}, {0, 1}, {1}, {0, 1}, {1}, {0, 1}, {0, 1}, {0, 1}, {1}, {0}, {0}, {0, 1}, {0, 1}, {0}, {0}, {0}, {0}]
def obs : Fin 3 → Fin 24 → ℕ := ![![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3], ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]]
def cost : Fin 3 → ℕ := ![1, 1, 1]
def best : Finset (Fin 3) := {1, 0}
def policy : Fin 24 → Fin 2 := ![0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
theorem implements_best : Implements (univ : Set (Fin 24)) obs (fun ω => (Af ω : Set (Fin 2))) (best : Set (Fin 3)) := by
  refine ⟨policy, ?_, ?_⟩
  · simp only [mem_univ, true_implies, Finset.mem_coe]; decide
  · unfold ReadsOnly; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
def witTable : List (Finset (Fin 3) × Finset (Fin 24)) := [(∅, {0, 3}), ({1}, {0, 9}), ({0}, {0, 3}), ({2}, {3, 5})]
def wit (T : Finset (Fin 3)) : Finset (Fin 24) := ((witTable.find? (·.1 = T)).map (·.2)).getD ∅
theorem wit_ok : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < 2 → (wit T).Nonempty ∧
    (∀ a, ∃ ω ∈ wit T, a ∉ Af ω) ∧ ∀ ω₁ ∈ wit T, ∀ ω₂ ∈ wit T, ∀ f ∈ T, obs f ω₁ = obs f ω₂ := by
  decide +kernel
theorem cheaper_fail : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < 2 →
    ¬ Implements (univ : Set (Fin 24)) obs (fun ω => (Af ω : Set (Fin 2))) (T : Set (Fin 3)) := by
  intro T hT
  obtain ⟨h1, h2, h3⟩ := wit_ok T hT
  exact not_implements_of_finset (by simp) h1 h2 fun ω₁ h₁ ω₂ h₂ f hf => h3 ω₁ h₁ ω₂ h₂ f (by simpa using hf)
def tree : Strategy (Fin 3) (Fin 2) := (.ask 0 (fun v => (if v = 2 then (.stop 0) else (if v = 1 then (.stop 1) else (if v = 0 then (.ask 1 (fun v => (if v = 0 then (.stop 0) else (if v = 2 then (.stop 0) else (if v = 1 then (.stop 1) else (if v = 3 then (.stop 0) else (.stop 0))))))) else (.stop 0))))))
theorem tree_correct : Correct obs Af tree Finset.univ := by decide +kernel
theorem tree_cost : wcost obs cost tree Finset.univ = 2 := by decide +kernel
end C_72_4__implement

namespace C_72_4__identify_P

def Af : Fin 24 → Finset (Fin 3) := ![{1}, {0}, {0}, {2}, {1}, {1}, {1}, {0}, {0}, {2}, {0}, {2}, {0}, {0}, {0}, {2}, {1}, {1}, {0}, {0}, {1}, {1}, {1}, {1}]
def obs : Fin 3 → Fin 24 → ℕ := ![![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3], ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]]
def cost : Fin 3 → ℕ := ![1, 1, 1]
def best : Finset (Fin 3) := {1, 0, 2}
def policy : Fin 24 → Fin 3 := ![1, 0, 0, 2, 1, 1, 1, 0, 0, 2, 0, 2, 0, 0, 0, 2, 1, 1, 0, 0, 1, 1, 1, 1]
theorem implements_best : Implements (univ : Set (Fin 24)) obs (fun ω => (Af ω : Set (Fin 3))) (best : Set (Fin 3)) := by
  refine ⟨policy, ?_, ?_⟩
  · simp only [mem_univ, true_implies, Finset.mem_coe]; decide
  · unfold ReadsOnly; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
def witTable : List (Finset (Fin 3) × Finset (Fin 24)) := [(∅, {0, 1}), ({1}, {0, 1}), ({0}, {0, 1}), ({2}, {0, 2}), ({1, 0}, {0, 1}), ({1, 2}, {0, 8}), ({0, 2}, {0, 2})]
def wit (T : Finset (Fin 3)) : Finset (Fin 24) := ((witTable.find? (·.1 = T)).map (·.2)).getD ∅
theorem wit_ok : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < 3 → (wit T).Nonempty ∧
    (∀ a, ∃ ω ∈ wit T, a ∉ Af ω) ∧ ∀ ω₁ ∈ wit T, ∀ ω₂ ∈ wit T, ∀ f ∈ T, obs f ω₁ = obs f ω₂ := by
  decide +kernel
theorem cheaper_fail : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < 3 →
    ¬ Implements (univ : Set (Fin 24)) obs (fun ω => (Af ω : Set (Fin 3))) (T : Set (Fin 3)) := by
  intro T hT
  obtain ⟨h1, h2, h3⟩ := wit_ok T hT
  exact not_implements_of_finset (by simp) h1 h2 fun ω₁ h₁ ω₂ h₂ f hf => h3 ω₁ h₁ ω₂ h₂ f (by simpa using hf)
def tree : Strategy (Fin 3) (Fin 3) := (.ask 0 (fun v => (if v = 2 then (.ask 1 (fun v => (if v = 0 then (.stop 1) else (if v = 2 then (.stop 1) else (if v = 1 then (.stop 0) else (if v = 3 then (.stop 1) else (.stop 0))))))) else (if v = 1 then (.ask 1 (fun v => (if v = 0 then (.ask 2 (fun v => (if v = 0 then (.stop 0) else (if v = 1 then (.stop 2) else (.stop 0))))) else (if v = 2 then (.stop 0) else (if v = 1 then (.ask 2 (fun v => (if v = 0 then (.stop 0) else (if v = 1 then (.stop 2) else (.stop 0))))) else (if v = 3 then (.ask 2 (fun v => (if v = 0 then (.stop 0) else (if v = 1 then (.stop 2) else (.stop 0))))) else (.stop 0))))))) else (if v = 0 then (.ask 1 (fun v => (if v = 0 then (.ask 2 (fun v => (if v = 0 then (.stop 1) else (if v = 1 then (.stop 0) else (.stop 0))))) else (if v = 2 then (.stop 1) else (if v = 1 then (.ask 2 (fun v => (if v = 0 then (.stop 0) else (if v = 1 then (.stop 2) else (.stop 0))))) else (if v = 3 then (.ask 2 (fun v => (if v = 0 then (.stop 1) else (if v = 1 then (.stop 0) else (.stop 0))))) else (.stop 0))))))) else (.stop 0))))))
theorem tree_correct : Correct obs Af tree Finset.univ := by decide +kernel
theorem tree_cost : wcost obs cost tree Finset.univ = 3 := by decide +kernel
end C_72_4__identify_P

namespace C_I13_3__implement

def Af : Fin 4 → Finset (Fin 2) := ![{0}, {0, 1}, {0, 1}, {1}]
def obs : Fin 2 → Fin 4 → ℕ := ![![0, 0, 1, 1], ![0, 1, 0, 1]]
def cost : Fin 2 → ℕ := ![4, 1]
def best : Finset (Fin 2) := {1}
def policy : Fin 4 → Fin 2 := ![0, 1, 0, 1]
theorem implements_best : Implements (univ : Set (Fin 4)) obs (fun ω => (Af ω : Set (Fin 2))) (best : Set (Fin 2)) := by
  refine ⟨policy, ?_, ?_⟩
  · simp only [mem_univ, true_implies, Finset.mem_coe]; decide
  · unfold ReadsOnly; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
def witTable : List (Finset (Fin 2) × Finset (Fin 4)) := [(∅, {0, 3})]
def wit (T : Finset (Fin 2)) : Finset (Fin 4) := ((witTable.find? (·.1 = T)).map (·.2)).getD ∅
theorem wit_ok : ∀ T : Finset (Fin 2), ∑ f ∈ T, cost f < 1 → (wit T).Nonempty ∧
    (∀ a, ∃ ω ∈ wit T, a ∉ Af ω) ∧ ∀ ω₁ ∈ wit T, ∀ ω₂ ∈ wit T, ∀ f ∈ T, obs f ω₁ = obs f ω₂ := by
  decide +kernel
theorem cheaper_fail : ∀ T : Finset (Fin 2), ∑ f ∈ T, cost f < 1 →
    ¬ Implements (univ : Set (Fin 4)) obs (fun ω => (Af ω : Set (Fin 2))) (T : Set (Fin 2)) := by
  intro T hT
  obtain ⟨h1, h2, h3⟩ := wit_ok T hT
  exact not_implements_of_finset (by simp) h1 h2 fun ω₁ h₁ ω₂ h₂ f hf => h3 ω₁ h₁ ω₂ h₂ f (by simpa using hf)
def tree : Strategy (Fin 2) (Fin 2) := (.ask 1 (fun v => (if v = 1 then (.stop 1) else (if v = 0 then (.stop 0) else (.stop 0)))))
theorem tree_correct : Correct obs Af tree Finset.univ := by decide +kernel
theorem tree_cost : wcost obs cost tree Finset.univ = 1 := by decide +kernel
theorem least : leastCost obs cost Af 4 Finset.univ = 1 := by decide +kernel
theorem tree_optimal (s : Strategy (Fin 2) (Fin 2)) (hs : Correct obs Af s Finset.univ) :
    (1 : WithTop ℕ) ≤ wcost obs cost s Finset.univ := by
  have := leastCost_le obs cost Af s 4 Finset.univ (by simp) hs
  rwa [least] at this
end C_I13_3__implement

namespace C_I13_3__identify_P

def Af : Fin 4 → Finset (Fin 3) := ![{1}, {0}, {0}, {2}]
def obs : Fin 2 → Fin 4 → ℕ := ![![0, 0, 1, 1], ![0, 1, 0, 1]]
def cost : Fin 2 → ℕ := ![4, 1]
def best : Finset (Fin 2) := {1, 0}
def policy : Fin 4 → Fin 3 := ![1, 0, 0, 2]
theorem implements_best : Implements (univ : Set (Fin 4)) obs (fun ω => (Af ω : Set (Fin 3))) (best : Set (Fin 2)) := by
  refine ⟨policy, ?_, ?_⟩
  · simp only [mem_univ, true_implies, Finset.mem_coe]; decide
  · unfold ReadsOnly; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
def witTable : List (Finset (Fin 2) × Finset (Fin 4)) := [(∅, {0, 1}), ({1}, {0, 2}), ({0}, {0, 1})]
def wit (T : Finset (Fin 2)) : Finset (Fin 4) := ((witTable.find? (·.1 = T)).map (·.2)).getD ∅
theorem wit_ok : ∀ T : Finset (Fin 2), ∑ f ∈ T, cost f < 5 → (wit T).Nonempty ∧
    (∀ a, ∃ ω ∈ wit T, a ∉ Af ω) ∧ ∀ ω₁ ∈ wit T, ∀ ω₂ ∈ wit T, ∀ f ∈ T, obs f ω₁ = obs f ω₂ := by
  decide +kernel
theorem cheaper_fail : ∀ T : Finset (Fin 2), ∑ f ∈ T, cost f < 5 →
    ¬ Implements (univ : Set (Fin 4)) obs (fun ω => (Af ω : Set (Fin 3))) (T : Set (Fin 2)) := by
  intro T hT
  obtain ⟨h1, h2, h3⟩ := wit_ok T hT
  exact not_implements_of_finset (by simp) h1 h2 fun ω₁ h₁ ω₂ h₂ f hf => h3 ω₁ h₁ ω₂ h₂ f (by simpa using hf)
def tree : Strategy (Fin 2) (Fin 3) := (.ask 0 (fun v => (if v = 1 then (.ask 1 (fun v => (if v = 1 then (.stop 2) else (if v = 0 then (.stop 0) else (.stop 0))))) else (if v = 0 then (.ask 1 (fun v => (if v = 1 then (.stop 0) else (if v = 0 then (.stop 1) else (.stop 0))))) else (.stop 0)))))
theorem tree_correct : Correct obs Af tree Finset.univ := by decide +kernel
theorem tree_cost : wcost obs cost tree Finset.univ = 5 := by decide +kernel
theorem least : leastCost obs cost Af 4 Finset.univ = 5 := by decide +kernel
theorem tree_optimal (s : Strategy (Fin 2) (Fin 3)) (hs : Correct obs Af s Finset.univ) :
    (5 : WithTop ℕ) ≤ wcost obs cost s Finset.univ := by
  have := leastCost_le obs cost Af s 4 Finset.univ (by simp) hs
  rwa [least] at this
end C_I13_3__identify_P

namespace C_K12_4__implement

def Af : Fin 24 → Finset (Fin 2) := ![{0, 1}, {1}, {0}, {0, 1}, {1}, {1}, {0, 1}, {1}, {0}, {0, 1}, {0}, {0, 1}, {0, 1}, {0, 1}, {0}, {0, 1}, {1}, {1}, {0, 1}, {0, 1}, {1}, {1}, {1}, {1}]
def obs : Fin 2 → Fin 24 → ℕ := ![![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3]]
def cost : Fin 2 → ℕ := ![1, 1]
def best : Finset (Fin 2) := {1, 0}
def policy : Fin 24 → Fin 2 := ![1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1]
theorem implements_best : Implements (univ : Set (Fin 24)) obs (fun ω => (Af ω : Set (Fin 2))) (best : Set (Fin 2)) := by
  refine ⟨policy, ?_, ?_⟩
  · simp only [mem_univ, true_implies, Finset.mem_coe]; decide
  · unfold ReadsOnly; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
def witTable : List (Finset (Fin 2) × Finset (Fin 24)) := [(∅, {1, 2}), ({1}, {1, 8}), ({0}, {1, 2})]
def wit (T : Finset (Fin 2)) : Finset (Fin 24) := ((witTable.find? (·.1 = T)).map (·.2)).getD ∅
theorem wit_ok : ∀ T : Finset (Fin 2), ∑ f ∈ T, cost f < 2 → (wit T).Nonempty ∧
    (∀ a, ∃ ω ∈ wit T, a ∉ Af ω) ∧ ∀ ω₁ ∈ wit T, ∀ ω₂ ∈ wit T, ∀ f ∈ T, obs f ω₁ = obs f ω₂ := by
  decide +kernel
theorem cheaper_fail : ∀ T : Finset (Fin 2), ∑ f ∈ T, cost f < 2 →
    ¬ Implements (univ : Set (Fin 24)) obs (fun ω => (Af ω : Set (Fin 2))) (T : Set (Fin 2)) := by
  intro T hT
  obtain ⟨h1, h2, h3⟩ := wit_ok T hT
  exact not_implements_of_finset (by simp) h1 h2 fun ω₁ h₁ ω₂ h₂ f hf => h3 ω₁ h₁ ω₂ h₂ f (by simpa using hf)
def tree : Strategy (Fin 2) (Fin 2) := (.ask 0 (fun v => (if v = 1 then (.stop 0) else (if v = 2 then (.stop 1) else (if v = 0 then (.ask 1 (fun v => (if v = 0 then (.stop 1) else (if v = 1 then (.stop 0) else (if v = 2 then (.stop 1) else (if v = 3 then (.stop 1) else (.stop 0))))))) else (.stop 0))))))
theorem tree_correct : Correct obs Af tree Finset.univ := by decide +kernel
theorem tree_cost : wcost obs cost tree Finset.univ = 2 := by decide +kernel
end C_K12_4__implement

namespace C_K78_1__implement

def Af : Fin 24 → Finset (Fin 2) := ![{0}, {0, 1}, {0, 1}, {1}, {0}, {0}, {0}, {0, 1}, {0, 1}, {1}, {0, 1}, {1}, {0, 1}, {0, 1}, {0, 1}, {1}, {0}, {0}, {0, 1}, {0, 1}, {0}, {0}, {0}, {0}]
def obs : Fin 3 → Fin 24 → ℕ := ![![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3], ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]]
def cost : Fin 3 → ℕ := ![1, 1, 1]
def best : Finset (Fin 3) := {1, 0}
def policy : Fin 24 → Fin 2 := ![0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
theorem implements_best : Implements (univ : Set (Fin 24)) obs (fun ω => (Af ω : Set (Fin 2))) (best : Set (Fin 3)) := by
  refine ⟨policy, ?_, ?_⟩
  · simp only [mem_univ, true_implies, Finset.mem_coe]; decide
  · unfold ReadsOnly; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
def witTable : List (Finset (Fin 3) × Finset (Fin 24)) := [(∅, {0, 3}), ({1}, {0, 9}), ({0}, {0, 3}), ({2}, {3, 5})]
def wit (T : Finset (Fin 3)) : Finset (Fin 24) := ((witTable.find? (·.1 = T)).map (·.2)).getD ∅
theorem wit_ok : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < 2 → (wit T).Nonempty ∧
    (∀ a, ∃ ω ∈ wit T, a ∉ Af ω) ∧ ∀ ω₁ ∈ wit T, ∀ ω₂ ∈ wit T, ∀ f ∈ T, obs f ω₁ = obs f ω₂ := by
  decide +kernel
theorem cheaper_fail : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < 2 →
    ¬ Implements (univ : Set (Fin 24)) obs (fun ω => (Af ω : Set (Fin 2))) (T : Set (Fin 3)) := by
  intro T hT
  obtain ⟨h1, h2, h3⟩ := wit_ok T hT
  exact not_implements_of_finset (by simp) h1 h2 fun ω₁ h₁ ω₂ h₂ f hf => h3 ω₁ h₁ ω₂ h₂ f (by simpa using hf)
def tree : Strategy (Fin 3) (Fin 2) := (.ask 0 (fun v => (if v = 0 then (.ask 1 (fun v => (if v = 0 then (.stop 0) else (if v = 2 then (.stop 0) else (if v = 3 then (.stop 0) else (if v = 1 then (.stop 1) else (.stop 0))))))) else (if v = 2 then (.stop 0) else (if v = 1 then (.stop 1) else (.stop 0))))))
theorem tree_correct : Correct obs Af tree Finset.univ := by decide +kernel
theorem tree_cost : wcost obs cost tree Finset.univ = 2 := by decide +kernel
end C_K78_1__implement

namespace C_K78_1__identify_P

def Af : Fin 24 → Finset (Fin 3) := ![{1}, {0}, {0}, {2}, {1}, {1}, {1}, {0}, {0}, {2}, {0}, {2}, {0}, {0}, {0}, {2}, {1}, {1}, {0}, {0}, {1}, {1}, {1}, {1}]
def obs : Fin 3 → Fin 24 → ℕ := ![![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3], ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]]
def cost : Fin 3 → ℕ := ![1, 1, 1]
def best : Finset (Fin 3) := {1, 0, 2}
def policy : Fin 24 → Fin 3 := ![1, 0, 0, 2, 1, 1, 1, 0, 0, 2, 0, 2, 0, 0, 0, 2, 1, 1, 0, 0, 1, 1, 1, 1]
theorem implements_best : Implements (univ : Set (Fin 24)) obs (fun ω => (Af ω : Set (Fin 3))) (best : Set (Fin 3)) := by
  refine ⟨policy, ?_, ?_⟩
  · simp only [mem_univ, true_implies, Finset.mem_coe]; decide
  · unfold ReadsOnly; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
def witTable : List (Finset (Fin 3) × Finset (Fin 24)) := [(∅, {0, 1}), ({1}, {0, 1}), ({0}, {0, 1}), ({2}, {0, 2}), ({1, 0}, {0, 1}), ({1, 2}, {0, 8}), ({0, 2}, {0, 2})]
def wit (T : Finset (Fin 3)) : Finset (Fin 24) := ((witTable.find? (·.1 = T)).map (·.2)).getD ∅
theorem wit_ok : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < 3 → (wit T).Nonempty ∧
    (∀ a, ∃ ω ∈ wit T, a ∉ Af ω) ∧ ∀ ω₁ ∈ wit T, ∀ ω₂ ∈ wit T, ∀ f ∈ T, obs f ω₁ = obs f ω₂ := by
  decide +kernel
theorem cheaper_fail : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < 3 →
    ¬ Implements (univ : Set (Fin 24)) obs (fun ω => (Af ω : Set (Fin 3))) (T : Set (Fin 3)) := by
  intro T hT
  obtain ⟨h1, h2, h3⟩ := wit_ok T hT
  exact not_implements_of_finset (by simp) h1 h2 fun ω₁ h₁ ω₂ h₂ f hf => h3 ω₁ h₁ ω₂ h₂ f (by simpa using hf)
def tree : Strategy (Fin 3) (Fin 3) := (.ask 0 (fun v => (if v = 0 then (.ask 1 (fun v => (if v = 0 then (.ask 2 (fun v => (if v = 0 then (.stop 1) else (if v = 1 then (.stop 0) else (.stop 0))))) else (if v = 2 then (.stop 1) else (if v = 3 then (.ask 2 (fun v => (if v = 0 then (.stop 1) else (if v = 1 then (.stop 0) else (.stop 0))))) else (if v = 1 then (.ask 2 (fun v => (if v = 0 then (.stop 0) else (if v = 1 then (.stop 2) else (.stop 0))))) else (.stop 0))))))) else (if v = 2 then (.ask 1 (fun v => (if v = 0 then (.stop 1) else (if v = 2 then (.stop 1) else (if v = 3 then (.stop 1) else (if v = 1 then (.stop 0) else (.stop 0))))))) else (if v = 1 then (.ask 1 (fun v => (if v = 0 then (.ask 2 (fun v => (if v = 0 then (.stop 0) else (if v = 1 then (.stop 2) else (.stop 0))))) else (if v = 2 then (.stop 0) else (if v = 3 then (.ask 2 (fun v => (if v = 0 then (.stop 0) else (if v = 1 then (.stop 2) else (.stop 0))))) else (if v = 1 then (.ask 2 (fun v => (if v = 0 then (.stop 0) else (if v = 1 then (.stop 2) else (.stop 0))))) else (.stop 0))))))) else (.stop 0))))))
theorem tree_correct : Correct obs Af tree Finset.univ := by decide +kernel
theorem tree_cost : wcost obs cost tree Finset.univ = 3 := by decide +kernel
end C_K78_1__identify_P

namespace C_M118_1__identify_P

def Af : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
def obs : Fin 1 → Fin 2 → ℕ := ![![0, 1]]
def cost : Fin 1 → ℕ := ![1]
def best : Finset (Fin 1) := {0}
def policy : Fin 2 → Fin 2 := ![0, 1]
theorem implements_best : Implements (univ : Set (Fin 2)) obs (fun ω => (Af ω : Set (Fin 2))) (best : Set (Fin 1)) := by
  refine ⟨policy, ?_, ?_⟩
  · simp only [mem_univ, true_implies, Finset.mem_coe]; decide
  · unfold ReadsOnly; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
def witTable : List (Finset (Fin 1) × Finset (Fin 2)) := [(∅, {0, 1})]
def wit (T : Finset (Fin 1)) : Finset (Fin 2) := ((witTable.find? (·.1 = T)).map (·.2)).getD ∅
theorem wit_ok : ∀ T : Finset (Fin 1), ∑ f ∈ T, cost f < 1 → (wit T).Nonempty ∧
    (∀ a, ∃ ω ∈ wit T, a ∉ Af ω) ∧ ∀ ω₁ ∈ wit T, ∀ ω₂ ∈ wit T, ∀ f ∈ T, obs f ω₁ = obs f ω₂ := by
  decide +kernel
theorem cheaper_fail : ∀ T : Finset (Fin 1), ∑ f ∈ T, cost f < 1 →
    ¬ Implements (univ : Set (Fin 2)) obs (fun ω => (Af ω : Set (Fin 2))) (T : Set (Fin 1)) := by
  intro T hT
  obtain ⟨h1, h2, h3⟩ := wit_ok T hT
  exact not_implements_of_finset (by simp) h1 h2 fun ω₁ h₁ ω₂ h₂ f hf => h3 ω₁ h₁ ω₂ h₂ f (by simpa using hf)
def tree : Strategy (Fin 1) (Fin 2) := (.ask 0 (fun v => (if v = 0 then (.stop 0) else (if v = 1 then (.stop 1) else (.stop 0)))))
theorem tree_correct : Correct obs Af tree Finset.univ := by decide +kernel
theorem tree_cost : wcost obs cost tree Finset.univ = 1 := by decide +kernel
theorem least : leastCost obs cost Af 2 Finset.univ = 1 := by decide +kernel
theorem tree_optimal (s : Strategy (Fin 1) (Fin 2)) (hs : Correct obs Af s Finset.univ) :
    (1 : WithTop ℕ) ≤ wcost obs cost s Finset.univ := by
  have := leastCost_le obs cost Af s 2 Finset.univ (by simp) hs
  rwa [least] at this
end C_M118_1__identify_P

namespace C_M83_2__implement

def Af : Fin 2 → Finset (Fin 2) := ![{1}, {0}]
def obs : Fin 1 → Fin 2 → ℕ := ![![0, 1]]
def cost : Fin 1 → ℕ := ![1]
def best : Finset (Fin 1) := {0}
def policy : Fin 2 → Fin 2 := ![1, 0]
theorem implements_best : Implements (univ : Set (Fin 2)) obs (fun ω => (Af ω : Set (Fin 2))) (best : Set (Fin 1)) := by
  refine ⟨policy, ?_, ?_⟩
  · simp only [mem_univ, true_implies, Finset.mem_coe]; decide
  · unfold ReadsOnly; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
def witTable : List (Finset (Fin 1) × Finset (Fin 2)) := [(∅, {0, 1})]
def wit (T : Finset (Fin 1)) : Finset (Fin 2) := ((witTable.find? (·.1 = T)).map (·.2)).getD ∅
theorem wit_ok : ∀ T : Finset (Fin 1), ∑ f ∈ T, cost f < 1 → (wit T).Nonempty ∧
    (∀ a, ∃ ω ∈ wit T, a ∉ Af ω) ∧ ∀ ω₁ ∈ wit T, ∀ ω₂ ∈ wit T, ∀ f ∈ T, obs f ω₁ = obs f ω₂ := by
  decide +kernel
theorem cheaper_fail : ∀ T : Finset (Fin 1), ∑ f ∈ T, cost f < 1 →
    ¬ Implements (univ : Set (Fin 2)) obs (fun ω => (Af ω : Set (Fin 2))) (T : Set (Fin 1)) := by
  intro T hT
  obtain ⟨h1, h2, h3⟩ := wit_ok T hT
  exact not_implements_of_finset (by simp) h1 h2 fun ω₁ h₁ ω₂ h₂ f hf => h3 ω₁ h₁ ω₂ h₂ f (by simpa using hf)
def tree : Strategy (Fin 1) (Fin 2) := (.ask 0 (fun v => (if v = 0 then (.stop 1) else (if v = 1 then (.stop 0) else (.stop 0)))))
theorem tree_correct : Correct obs Af tree Finset.univ := by decide +kernel
theorem tree_cost : wcost obs cost tree Finset.univ = 1 := by decide +kernel
theorem least : leastCost obs cost Af 2 Finset.univ = 1 := by decide +kernel
theorem tree_optimal (s : Strategy (Fin 1) (Fin 2)) (hs : Correct obs Af s Finset.univ) :
    (1 : WithTop ℕ) ≤ wcost obs cost s Finset.univ := by
  have := leastCost_le obs cost Af s 2 Finset.univ (by simp) hs
  rwa [least] at this
end C_M83_2__implement

namespace C_M83_2__identify_P

def Af : Fin 2 → Finset (Fin 2) := ![{1}, {0}]
def obs : Fin 1 → Fin 2 → ℕ := ![![0, 1]]
def cost : Fin 1 → ℕ := ![1]
def best : Finset (Fin 1) := {0}
def policy : Fin 2 → Fin 2 := ![1, 0]
theorem implements_best : Implements (univ : Set (Fin 2)) obs (fun ω => (Af ω : Set (Fin 2))) (best : Set (Fin 1)) := by
  refine ⟨policy, ?_, ?_⟩
  · simp only [mem_univ, true_implies, Finset.mem_coe]; decide
  · unfold ReadsOnly; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
def witTable : List (Finset (Fin 1) × Finset (Fin 2)) := [(∅, {0, 1})]
def wit (T : Finset (Fin 1)) : Finset (Fin 2) := ((witTable.find? (·.1 = T)).map (·.2)).getD ∅
theorem wit_ok : ∀ T : Finset (Fin 1), ∑ f ∈ T, cost f < 1 → (wit T).Nonempty ∧
    (∀ a, ∃ ω ∈ wit T, a ∉ Af ω) ∧ ∀ ω₁ ∈ wit T, ∀ ω₂ ∈ wit T, ∀ f ∈ T, obs f ω₁ = obs f ω₂ := by
  decide +kernel
theorem cheaper_fail : ∀ T : Finset (Fin 1), ∑ f ∈ T, cost f < 1 →
    ¬ Implements (univ : Set (Fin 2)) obs (fun ω => (Af ω : Set (Fin 2))) (T : Set (Fin 1)) := by
  intro T hT
  obtain ⟨h1, h2, h3⟩ := wit_ok T hT
  exact not_implements_of_finset (by simp) h1 h2 fun ω₁ h₁ ω₂ h₂ f hf => h3 ω₁ h₁ ω₂ h₂ f (by simpa using hf)
def tree : Strategy (Fin 1) (Fin 2) := (.ask 0 (fun v => (if v = 0 then (.stop 1) else (if v = 1 then (.stop 0) else (.stop 0)))))
theorem tree_correct : Correct obs Af tree Finset.univ := by decide +kernel
theorem tree_cost : wcost obs cost tree Finset.univ = 1 := by decide +kernel
theorem least : leastCost obs cost Af 2 Finset.univ = 1 := by decide +kernel
theorem tree_optimal (s : Strategy (Fin 1) (Fin 2)) (hs : Correct obs Af s Finset.univ) :
    (1 : WithTop ℕ) ≤ wcost obs cost s Finset.univ := by
  have := leastCost_le obs cost Af s 2 Finset.univ (by simp) hs
  rwa [least] at this
end C_M83_2__identify_P

namespace C_X29_3__implement

def Af : Fin 6 → Finset (Fin 2) := ![{1}, {0, 1}, {1}, {0, 1}, {0}, {1}]
def obs : Fin 2 → Fin 6 → ℕ := ![![0, 0, 0, 1, 1, 1], ![0, 1, 2, 0, 1, 2]]
def cost : Fin 2 → ℕ := ![1, 1]
def best : Finset (Fin 2) := {1}
def policy : Fin 6 → Fin 2 := ![1, 0, 1, 1, 0, 1]
theorem implements_best : Implements (univ : Set (Fin 6)) obs (fun ω => (Af ω : Set (Fin 2))) (best : Set (Fin 2)) := by
  refine ⟨policy, ?_, ?_⟩
  · simp only [mem_univ, true_implies, Finset.mem_coe]; decide
  · unfold ReadsOnly; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
def witTable : List (Finset (Fin 2) × Finset (Fin 6)) := [(∅, {0, 4})]
def wit (T : Finset (Fin 2)) : Finset (Fin 6) := ((witTable.find? (·.1 = T)).map (·.2)).getD ∅
theorem wit_ok : ∀ T : Finset (Fin 2), ∑ f ∈ T, cost f < 1 → (wit T).Nonempty ∧
    (∀ a, ∃ ω ∈ wit T, a ∉ Af ω) ∧ ∀ ω₁ ∈ wit T, ∀ ω₂ ∈ wit T, ∀ f ∈ T, obs f ω₁ = obs f ω₂ := by
  decide +kernel
theorem cheaper_fail : ∀ T : Finset (Fin 2), ∑ f ∈ T, cost f < 1 →
    ¬ Implements (univ : Set (Fin 6)) obs (fun ω => (Af ω : Set (Fin 2))) (T : Set (Fin 2)) := by
  intro T hT
  obtain ⟨h1, h2, h3⟩ := wit_ok T hT
  exact not_implements_of_finset (by simp) h1 h2 fun ω₁ h₁ ω₂ h₂ f hf => h3 ω₁ h₁ ω₂ h₂ f (by simpa using hf)
def tree : Strategy (Fin 2) (Fin 2) := (.ask 1 (fun v => (if v = 1 then (.stop 0) else (if v = 2 then (.stop 1) else (if v = 0 then (.stop 1) else (.stop 0))))))
theorem tree_correct : Correct obs Af tree Finset.univ := by decide +kernel
theorem tree_cost : wcost obs cost tree Finset.univ = 1 := by decide +kernel
theorem least : leastCost obs cost Af 6 Finset.univ = 1 := by decide +kernel
theorem tree_optimal (s : Strategy (Fin 2) (Fin 2)) (hs : Correct obs Af s Finset.univ) :
    (1 : WithTop ℕ) ≤ wcost obs cost s Finset.univ := by
  have := leastCost_le obs cost Af s 6 Finset.univ (by simp) hs
  rwa [least] at this
end C_X29_3__implement

namespace C_X29_3__identify_P

def Af : Fin 6 → Finset (Fin 3) := ![{2}, {0}, {2}, {0}, {1}, {2}]
def obs : Fin 2 → Fin 6 → ℕ := ![![0, 0, 0, 1, 1, 1], ![0, 1, 2, 0, 1, 2]]
def cost : Fin 2 → ℕ := ![1, 1]
def best : Finset (Fin 2) := {0, 1}
def policy : Fin 6 → Fin 3 := ![2, 0, 2, 0, 1, 2]
theorem implements_best : Implements (univ : Set (Fin 6)) obs (fun ω => (Af ω : Set (Fin 3))) (best : Set (Fin 2)) := by
  refine ⟨policy, ?_, ?_⟩
  · simp only [mem_univ, true_implies, Finset.mem_coe]; decide
  · unfold ReadsOnly; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
def witTable : List (Finset (Fin 2) × Finset (Fin 6)) := [(∅, {0, 1}), ({0}, {0, 1}), ({1}, {0, 3})]
def wit (T : Finset (Fin 2)) : Finset (Fin 6) := ((witTable.find? (·.1 = T)).map (·.2)).getD ∅
theorem wit_ok : ∀ T : Finset (Fin 2), ∑ f ∈ T, cost f < 2 → (wit T).Nonempty ∧
    (∀ a, ∃ ω ∈ wit T, a ∉ Af ω) ∧ ∀ ω₁ ∈ wit T, ∀ ω₂ ∈ wit T, ∀ f ∈ T, obs f ω₁ = obs f ω₂ := by
  decide +kernel
theorem cheaper_fail : ∀ T : Finset (Fin 2), ∑ f ∈ T, cost f < 2 →
    ¬ Implements (univ : Set (Fin 6)) obs (fun ω => (Af ω : Set (Fin 3))) (T : Set (Fin 2)) := by
  intro T hT
  obtain ⟨h1, h2, h3⟩ := wit_ok T hT
  exact not_implements_of_finset (by simp) h1 h2 fun ω₁ h₁ ω₂ h₂ f hf => h3 ω₁ h₁ ω₂ h₂ f (by simpa using hf)
def tree : Strategy (Fin 2) (Fin 3) := (.ask 0 (fun v => (if v = 1 then (.ask 1 (fun v => (if v = 1 then (.stop 1) else (if v = 2 then (.stop 2) else (if v = 0 then (.stop 0) else (.stop 0)))))) else (if v = 0 then (.ask 1 (fun v => (if v = 1 then (.stop 0) else (if v = 2 then (.stop 2) else (if v = 0 then (.stop 2) else (.stop 0)))))) else (.stop 0)))))
theorem tree_correct : Correct obs Af tree Finset.univ := by decide +kernel
theorem tree_cost : wcost obs cost tree Finset.univ = 2 := by decide +kernel
theorem least : leastCost obs cost Af 6 Finset.univ = 2 := by decide +kernel
theorem tree_optimal (s : Strategy (Fin 2) (Fin 3)) (hs : Correct obs Af s Finset.univ) :
    (2 : WithTop ℕ) ≤ wcost obs cost s Finset.univ := by
  have := leastCost_le obs cost Af s 6 Finset.univ (by simp) hs
  rwa [least] at this
end C_X29_3__identify_P

namespace C_X39_1__identify_P

def Af : Fin 4 → Finset (Fin 2) := ![{1}, {1}, {0}, {1}]
def obs : Fin 2 → Fin 4 → ℕ := ![![0, 0, 1, 1], ![0, 1, 0, 1]]
def cost : Fin 2 → ℕ := ![1, 1]
def best : Finset (Fin 2) := {0, 1}
def policy : Fin 4 → Fin 2 := ![1, 1, 0, 1]
theorem implements_best : Implements (univ : Set (Fin 4)) obs (fun ω => (Af ω : Set (Fin 2))) (best : Set (Fin 2)) := by
  refine ⟨policy, ?_, ?_⟩
  · simp only [mem_univ, true_implies, Finset.mem_coe]; decide
  · unfold ReadsOnly; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
def witTable : List (Finset (Fin 2) × Finset (Fin 4)) := [(∅, {0, 2}), ({0}, {2, 3}), ({1}, {0, 2})]
def wit (T : Finset (Fin 2)) : Finset (Fin 4) := ((witTable.find? (·.1 = T)).map (·.2)).getD ∅
theorem wit_ok : ∀ T : Finset (Fin 2), ∑ f ∈ T, cost f < 2 → (wit T).Nonempty ∧
    (∀ a, ∃ ω ∈ wit T, a ∉ Af ω) ∧ ∀ ω₁ ∈ wit T, ∀ ω₂ ∈ wit T, ∀ f ∈ T, obs f ω₁ = obs f ω₂ := by
  decide +kernel
theorem cheaper_fail : ∀ T : Finset (Fin 2), ∑ f ∈ T, cost f < 2 →
    ¬ Implements (univ : Set (Fin 4)) obs (fun ω => (Af ω : Set (Fin 2))) (T : Set (Fin 2)) := by
  intro T hT
  obtain ⟨h1, h2, h3⟩ := wit_ok T hT
  exact not_implements_of_finset (by simp) h1 h2 fun ω₁ h₁ ω₂ h₂ f hf => h3 ω₁ h₁ ω₂ h₂ f (by simpa using hf)
def tree : Strategy (Fin 2) (Fin 2) := (.ask 0 (fun v => (if v = 1 then (.ask 1 (fun v => (if v = 1 then (.stop 1) else (if v = 0 then (.stop 0) else (.stop 0))))) else (if v = 0 then (.stop 1) else (.stop 0)))))
theorem tree_correct : Correct obs Af tree Finset.univ := by decide +kernel
theorem tree_cost : wcost obs cost tree Finset.univ = 2 := by decide +kernel
theorem least : leastCost obs cost Af 4 Finset.univ = 2 := by decide +kernel
theorem tree_optimal (s : Strategy (Fin 2) (Fin 2)) (hs : Correct obs Af s Finset.univ) :
    (2 : WithTop ℕ) ≤ wcost obs cost s Finset.univ := by
  have := leastCost_le obs cost Af s 4 Finset.univ (by simp) hs
  rwa [least] at this
end C_X39_1__identify_P

end Lex.IdentifyPlans
