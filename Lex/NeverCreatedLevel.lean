import Lex.CriticalLevelZ

namespace Lex
namespace NeverCreatedLevel

open CoreExtPopulation

variable {W : World} {C : Contract W}

structure Experienced (P : Pop C) where
  Cond : Type

  none : Cond

  u : Cond → ℝ
  cond : C.Law → C.State → W.Being → Cond
  absent : ∀ l s b, ¬ P.ex l b → cond l s b = none
  wc : ∀ l s b, P.ew l s b = u (cond l s b)

def Experienced.neutral {P : Pop C} (E : Experienced P) : ℝ := E.u E.none

theorem ez_of_wc {P : Pop C} (E : Experienced P) {l : C.Law} {s : C.State} {b : W.Being} (hb : ¬ P.ex l b) :
    CriticalLevelZ.EZ P E.neutral := by
  have h := E.wc l s b
  simp only [Pop.ew, if_neg hb] at h
  rw [E.absent l s b hb] at h
  exact h

def WCExists (P : Pop C) {Cond : Type} (u : Cond → ℝ) (cond : C.Law → C.State → W.Being → Cond) : Prop :=
  ∀ l s b, P.ex l b → C.welfare l s b = u (cond l s b)

theorem z_free_without_clause (P : Pop C) {Cond : Type} (none : Cond) (u : Cond → ℝ)
    (cond : C.Law → C.State → W.Being → Cond) (hcond : ∀ l s b, ¬ P.ex l b → cond l s b = none)
    (h : WCExists P u cond) {l : C.Law} {s : C.State} {b : W.Being} (hb : ¬ P.ex l b) (z' : ℝ) (hz' : z' ≠ u none) :
    WCExists (P.withZ z') u cond ∧ ¬ ∀ l s b, (P.withZ z').ew l s b = u (cond l s b) := by
  refine ⟨h, fun hall => hz' ?_⟩
  have hz : (P.withZ z').ew l s b = z' := by
    unfold Pop.ew
    exact if_neg (show ¬ (P.withZ z').ex l b from hb)
  have := hall l s b
  rw [hz, hcond l s b hb] at this
  exact this

noncomputable def condGone (P : Pop C) {Cond : Type} (gone : Cond) (cond : C.Law → C.State → W.Being → Cond) :
    C.Law → C.State → W.Being → Cond :=
  fun l s b => by classical exact if P.ex l b then cond l s b else gone

theorem z_free_without_absent_clause (P : Pop C) {Cond : Type} (none gone : Cond) (u : Cond → ℝ)
    (cond : C.Law → C.State → W.Being → Cond) (h : WCExists P u cond) (hne : u gone ≠ u none) :
    (∀ l s b, (P.withZ (u gone)).ew l s b = u (condGone P gone cond l s b)) ∧ (P.withZ (u gone)).z ≠ u none := by
  classical
  refine ⟨fun l s b => ?_, hne⟩
  unfold Pop.ew condGone
  by_cases hb : P.ex l b
  · have hb' : (P.withZ (u gone)).ex l b := hb
    simp only [hb', hb, ite_true]
    exact h l s b hb
  · have hb' : ¬ (P.withZ (u gone)).ex l b := hb
    simp only [hb', hb, ite_false]
    rfl

end NeverCreatedLevel
end Lex
