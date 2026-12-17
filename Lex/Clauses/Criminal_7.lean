import Lex.Clauses.Criminal_6
import Lex.SpecialPart
import Lex.Jurisdiction

open Finset Filter

namespace Lex
namespace Clauses
namespace Criminal

section R38

def R38_4 (a : CriminalGeneral.Act) (s : ℝ) : Prop := s = a.least

theorem R38_4_iff (a : CriminalGeneral.Act) (s : ℝ) : R38_4 a s ↔ IsLeast {x | a.Deters x} s := by
  have e : {x | a.Deters x} = Set.Ici a.least := by ext x; simp [a.deters_iff]
  rw [e, R38_4]
  exact ⟨fun h => h ▸ isLeast_Ici, fun h => (isLeast_Ici.unique h).symm⟩

end R38

section R42

open JointCrimeCourts

def R42_2_before (v π c F : ℝ) : Prop := F = v * (1 - π) / π / c

def R42_2 (v π π₀ c F : ℝ) : Prop := F = v * (1 - π) / (π - π₀) / c

theorem R42_2_iff {v π π₀ : ℝ} (hp : π₀ < π) (F : ℝ) :
    R42_2 v π π₀ 1 F ↔ IsLeast {F' | DeterredConf v π π₀ F'} F := by
  have e : {F' | DeterredConf v π π₀ F'} = Set.Ici ((1 - π) * v / (π - π₀)) := by
    ext F'; simp [least_conf_iff hp]
  rw [e, R42_2, div_one, show v * (1 - π) = (1 - π) * v by ring]
  exact ⟨fun h => h ▸ isLeast_Ici, fun h => (isLeast_Ici.unique h).symm⟩

def R42_2_fix (v π π₀ c F : ℝ) : Prop := F = v * (1 - π) / (π - π₀) / c

theorem R42_2_fix_iff {v π π₀ : ℝ} (hp : π₀ < π) (F : ℝ) :
    R42_2_fix v π π₀ 1 F ↔ IsLeast {F' | DeterredConf v π π₀ F'} F := by
  have e : {F' | DeterredConf v π π₀ F'} = Set.Ici ((1 - π) * v / (π - π₀)) := by
    ext F'; simp [least_conf_iff hp]
  rw [e, R42_2_fix, div_one, show v * (1 - π) = (1 - π) * v by ring]
  exact ⟨fun h => h ▸ isLeast_Ici, fun h => (isLeast_Ici.unique h).symm⟩

theorem R42_2_gap {v π π₀ : ℝ} (hv : 0 < v) (hε : 0 < π₀) (hp : π₀ < π) (hp1 : π < 1) {F : ℝ}
    (h : R42_2_before v π 1 F) : ¬ DeterredConf v π π₀ F := by
  rw [R42_2_before, div_one, show v * (1 - π) = (1 - π) * v by ring] at h
  rw [h]; exact separate_conf_underdeters hv hε hp hp1

end R42

section R54

open Jurisdiction

def R54_3 (p q v c : ℝ) : Prop := c / (q * v) ≤ 1 - p

theorem R54_3_iff {p q v c : ℝ} (hqv : 0 < q * v) :
    R54_3 p q v c ↔ c ≤ (p + (1 - p) * q - p) * v := by
  rw [universal_pays_iff, impunity_breakpoint hqv, R54_3]

end R54

end Criminal
end Clauses
end Lex
