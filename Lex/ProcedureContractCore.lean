import Lex.Axioms
import Lex.ProcedureContract

namespace Lex.Contract

open Lex.ProcedureContract

variable {W : World} (C : Contract W)

theorem procedure_collapse {Prof : Type*} (p0 : Prof) (P : Prof → C.Law) :
    Unrejected (Lift C.Superior fun Q : Prof → C.Law => Q p0) ((fun Q : Prof → C.Law => Q p0) ⁻¹' C.feasible) P ↔
      C.Justified (P p0) :=
  collapse C.Superior C.feasible p0 P

theorem electorate_eq_of_scope {task : C.Task} {j k : C.Level} (hj : C.affected task ⊆ C.scope j)
    (hk : C.affected task ⊆ C.scope k) (E : Finset W.Being) :
    electorate C task j E = electorate C task k E := by
  ext b
  simp only [electorate, Finset.mem_filter]
  constructor
  · rintro ⟨hE, ha, -, hp⟩; exact ⟨hE, ha, hk ha, hp⟩
  · rintro ⟨hE, ha, -, hp⟩; exact ⟨hE, ha, hj ha, hp⟩

theorem electorate_eq_of_capable {move : C.Law → C.Task → C.Level → C.Law} {can : C.Level → C.Task → Prop}
    {task : C.Task} {j k : C.Level} (hj : Capable C move can j task) (hk : Capable C move can k task)
    (E : Finset W.Being) :
    electorate C task j E = electorate C task k E :=
  electorate_eq_of_scope C hj.1 hk.1 E

theorem decision_eq_of_scope (I : Institutions C) (t : ℝ) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    {task : C.Task} {j k : C.Level} (hj : C.affected task ⊆ C.scope j) (hk : C.affected task ⊆ C.scope k)
    (E : Finset W.Being) :
    Decision C I t bySurrender irreversible task j E = Decision C I t bySurrender irreversible task k E := by
  unfold Decision
  rw [electorate_eq_of_scope C hj hk E]

end Lex.Contract
