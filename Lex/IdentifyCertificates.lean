import Lex.Identify

namespace Lex.IdentifyCertificates

open Lex.Identify Set

namespace C_16_support_

def ans : Fin 2 → Bool := ![false, true]

def obs : Fin 1 → Fin 2 → ℕ := ![![0, 1]]
def cost : Fin 1 → ℕ := ![1]
def best : Finset (Fin 1) := {0}
theorem best_settles : Settles (univ : Set (Fin 2)) obs ans (↑best : Set (Fin 1)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
theorem cheaper_fail : ∀ T : Finset (Fin 1), ∑ f ∈ T, cost f < ∑ f ∈ best, cost f →
    ¬ Settles (univ : Set (Fin 2)) obs ans (↑T : Set (Fin 1)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
end C_16_support_

namespace C_17_1_

def ans : Fin 24 → Bool := ![false, true, true, false, false, false, false, true, true, false, true, false, true, true, true, false, false, false, true, true, false, false, false, false]

def obs : Fin 3 → Fin 24 → ℕ := ![![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3], ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]]
def cost : Fin 3 → ℕ := ![1, 1, 1]
def best : Finset (Fin 3) := {0, 1, 2}
theorem best_settles : Settles (univ : Set (Fin 24)) obs ans (↑best : Set (Fin 3)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
theorem cheaper_fail : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < ∑ f ∈ best, cost f →
    ¬ Settles (univ : Set (Fin 24)) obs ans (↑T : Set (Fin 3)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
end C_17_1_

namespace C_30_3_

def ans : Fin 24 → Bool := ![false, true, true, false, false, false, false, true, true, false, true, false, true, true, true, false, false, false, true, true, false, false, false, false]

def obs : Fin 3 → Fin 24 → ℕ := ![![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3], ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]]
def cost : Fin 3 → ℕ := ![1, 1, 1]
def best : Finset (Fin 3) := {0, 1, 2}
theorem best_settles : Settles (univ : Set (Fin 24)) obs ans (↑best : Set (Fin 3)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
theorem cheaper_fail : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < ∑ f ∈ best, cost f →
    ¬ Settles (univ : Set (Fin 24)) obs ans (↑T : Set (Fin 3)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
end C_30_3_

namespace C_37_deprivation_

def ans : Fin 2 → Bool := ![true, true]

def obs : Fin 1 → Fin 2 → ℕ := ![![0, 1]]
def cost : Fin 1 → ℕ := ![1]
def best : Finset (Fin 1) := ∅
theorem best_settles : Settles (univ : Set (Fin 2)) obs ans (↑best : Set (Fin 1)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
theorem cheaper_fail : ∀ T : Finset (Fin 1), ∑ f ∈ T, cost f < ∑ f ∈ best, cost f →
    ¬ Settles (univ : Set (Fin 2)) obs ans (↑T : Set (Fin 1)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
end C_37_deprivation_

namespace C_49_disclosure_

def ans : Fin 2 → Bool := ![false, true]

def obs : Fin 1 → Fin 2 → ℕ := ![![0, 1]]
def cost : Fin 1 → ℕ := ![1]
def best : Finset (Fin 1) := {0}
theorem best_settles : Settles (univ : Set (Fin 2)) obs ans (↑best : Set (Fin 1)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
theorem cheaper_fail : ∀ T : Finset (Fin 1), ∑ f ∈ T, cost f < ∑ f ∈ best, cost f →
    ¬ Settles (univ : Set (Fin 2)) obs ans (↑T : Set (Fin 1)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
end C_49_disclosure_

namespace C_4_2_

def ans : Fin 2 → Bool := ![false, true]

def obs : Fin 1 → Fin 2 → ℕ := ![![0, 1]]
def cost : Fin 1 → ℕ := ![1]
def best : Finset (Fin 1) := {0}
theorem best_settles : Settles (univ : Set (Fin 2)) obs ans (↑best : Set (Fin 1)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
theorem cheaper_fail : ∀ T : Finset (Fin 1), ∑ f ∈ T, cost f < ∑ f ∈ best, cost f →
    ¬ Settles (univ : Set (Fin 2)) obs ans (↑T : Set (Fin 1)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
end C_4_2_

namespace C_72_4_

def ans : Fin 24 → Bool := ![false, true, true, false, false, false, false, true, true, false, true, false, true, true, true, false, false, false, true, true, false, false, false, false]

def obs : Fin 3 → Fin 24 → ℕ := ![![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3], ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]]
def cost : Fin 3 → ℕ := ![1, 1, 1]
def best : Finset (Fin 3) := {0, 1, 2}
theorem best_settles : Settles (univ : Set (Fin 24)) obs ans (↑best : Set (Fin 3)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
theorem cheaper_fail : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < ∑ f ∈ best, cost f →
    ¬ Settles (univ : Set (Fin 24)) obs ans (↑T : Set (Fin 3)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
end C_72_4_

namespace C_I13_3_

def ans : Fin 4 → Bool := ![false, false, true, true]

def obs : Fin 2 → Fin 4 → ℕ := ![![0, 0, 1, 1], ![0, 1, 0, 1]]
def cost : Fin 2 → ℕ := ![4, 1]
def best : Finset (Fin 2) := {0}
theorem best_settles : Settles (univ : Set (Fin 4)) obs ans (↑best : Set (Fin 2)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
theorem cheaper_fail : ∀ T : Finset (Fin 2), ∑ f ∈ T, cost f < ∑ f ∈ best, cost f →
    ¬ Settles (univ : Set (Fin 4)) obs ans (↑T : Set (Fin 2)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
end C_I13_3_

namespace C_K12_4_

def ans : Fin 24 → Bool := ![true, false, false, true, false, false, true, false, false, true, false, true, true, true, false, true, false, false, true, true, false, false, false, false]

def obs : Fin 3 → Fin 24 → ℕ := ![![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3], ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]]
def cost : Fin 3 → ℕ := ![1, 1, 1]
def best : Finset (Fin 3) := {0, 1, 2}
theorem best_settles : Settles (univ : Set (Fin 24)) obs ans (↑best : Set (Fin 3)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
theorem cheaper_fail : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < ∑ f ∈ best, cost f →
    ¬ Settles (univ : Set (Fin 24)) obs ans (↑T : Set (Fin 3)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
end C_K12_4_

namespace C_K78_1_

def ans : Fin 24 → Bool := ![false, true, true, false, false, false, false, true, true, false, true, false, true, true, true, false, false, false, true, true, false, false, false, false]

def obs : Fin 3 → Fin 24 → ℕ := ![![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3], ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]]
def cost : Fin 3 → ℕ := ![1, 1, 1]
def best : Finset (Fin 3) := {0, 1, 2}
theorem best_settles : Settles (univ : Set (Fin 24)) obs ans (↑best : Set (Fin 3)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
theorem cheaper_fail : ∀ T : Finset (Fin 3), ∑ f ∈ T, cost f < ∑ f ∈ best, cost f →
    ¬ Settles (univ : Set (Fin 24)) obs ans (↑T : Set (Fin 3)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
end C_K78_1_

namespace C_M118_1_

def ans : Fin 2 → Bool := ![true, false]

def obs : Fin 1 → Fin 2 → ℕ := ![![0, 1]]
def cost : Fin 1 → ℕ := ![1]
def best : Finset (Fin 1) := {0}
theorem best_settles : Settles (univ : Set (Fin 2)) obs ans (↑best : Set (Fin 1)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
theorem cheaper_fail : ∀ T : Finset (Fin 1), ∑ f ∈ T, cost f < ∑ f ∈ best, cost f →
    ¬ Settles (univ : Set (Fin 2)) obs ans (↑T : Set (Fin 1)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
end C_M118_1_

namespace C_M66_2_

def ans : Fin 1 → Bool := ![false]

def obs : Fin 1 → Fin 1 → ℕ := ![![0]]
def cost : Fin 1 → ℕ := ![1]
def best : Finset (Fin 1) := ∅
theorem best_settles : Settles (univ : Set (Fin 1)) obs ans (↑best : Set (Fin 1)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
theorem cheaper_fail : ∀ T : Finset (Fin 1), ∑ f ∈ T, cost f < ∑ f ∈ best, cost f →
    ¬ Settles (univ : Set (Fin 1)) obs ans (↑T : Set (Fin 1)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
end C_M66_2_

namespace C_M83_2_

def ans : Fin 2 → Bool := ![false, true]

def obs : Fin 1 → Fin 2 → ℕ := ![![0, 1]]
def cost : Fin 1 → ℕ := ![1]
def best : Finset (Fin 1) := {0}
theorem best_settles : Settles (univ : Set (Fin 2)) obs ans (↑best : Set (Fin 1)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
theorem cheaper_fail : ∀ T : Finset (Fin 1), ∑ f ∈ T, cost f < ∑ f ∈ best, cost f →
    ¬ Settles (univ : Set (Fin 2)) obs ans (↑T : Set (Fin 1)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
end C_M83_2_

namespace C_R55_1_

def ans : Fin 2 → Bool := ![false, true]

def obs : Fin 1 → Fin 2 → ℕ := ![![0, 1]]
def cost : Fin 1 → ℕ := ![1]
def best : Finset (Fin 1) := {0}
theorem best_settles : Settles (univ : Set (Fin 2)) obs ans (↑best : Set (Fin 1)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
theorem cheaper_fail : ∀ T : Finset (Fin 1), ∑ f ∈ T, cost f < ∑ f ∈ best, cost f →
    ¬ Settles (univ : Set (Fin 2)) obs ans (↑T : Set (Fin 1)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
end C_R55_1_

namespace C_X29_3_

def ans : Fin 6 → Bool := ![false, true, false, true, false, false]

def obs : Fin 2 → Fin 6 → ℕ := ![![0, 0, 0, 1, 1, 1], ![0, 1, 2, 0, 1, 2]]
def cost : Fin 2 → ℕ := ![1, 1]
def best : Finset (Fin 2) := {0, 1}
theorem best_settles : Settles (univ : Set (Fin 6)) obs ans (↑best : Set (Fin 2)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
theorem cheaper_fail : ∀ T : Finset (Fin 2), ∑ f ∈ T, cost f < ∑ f ∈ best, cost f →
    ¬ Settles (univ : Set (Fin 6)) obs ans (↑T : Set (Fin 2)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
end C_X29_3_

namespace C_X39_1_

def ans : Fin 4 → Bool := ![false, false, true, false]

def obs : Fin 2 → Fin 4 → ℕ := ![![0, 0, 1, 1], ![0, 1, 0, 1]]
def cost : Fin 2 → ℕ := ![1, 1]
def best : Finset (Fin 2) := {0, 1}
theorem best_settles : Settles (univ : Set (Fin 4)) obs ans (↑best : Set (Fin 2)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
theorem cheaper_fail : ∀ T : Finset (Fin 2), ∑ f ∈ T, cost f < ∑ f ∈ best, cost f →
    ¬ Settles (univ : Set (Fin 4)) obs ans (↑T : Set (Fin 2)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide
end C_X39_1_

end Lex.IdentifyCertificates
