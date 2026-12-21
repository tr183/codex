import Lex.AIGovernance

open Filter
namespace Lex.OpenReleaseRecurs
open Catastrophe (Hazard)
open LongRun (Recurs Leaky Sure)
open Contract (Continues)

variable {W : World} {C : Contract W}

theorem controlled_access_superior_R {Z Z' : Hazard C} {lR lC : C.Law} {gR gC w Q : ℝ}
    (hR : Recurs Z) (hF : Continues C) (hVR : Leaky Z lR gR w) (hVC : Leaky Z' lC gC w)
    (hwR : w ≤ gR) (hwC : w < gC) (hQ : ∀ n, Z'.q n ≤ Q) (hQ1 : Q < 1) : C.Superior lC lR :=
  ⟨LongRun.dying_prefers_recurring_uniform hR hF hVR hVC hwR hwC hQ hQ1, id, chooser_id,
    LongRun.dying_util_better hR hF hVR hVC hwR hwC hQ hQ1⟩

theorem release_vs_prohibition_R {Z : Hazard C} {lR lP : C.Law} {gR w z : ℝ}
    (hR : Recurs Z) (hF : Continues C) (hVR : Leaky Z lR gR w) (hP : Sure C lP z) (hwz : w < z)
    (hwR : w ≤ gR) : C.Superior lP lR :=
  LongRun.prohibition_superior Z hR hF hVR hP hwz hwR

example {Z Z' : Hazard C} {lR lC : C.Law} {gR gC w Q ρ : ℝ} {ε : ℕ → ℝ} {n₀ : ℕ}
    (hO : LongRun.OpenRelease Z ε ρ n₀) (hF : Continues C) (hVR : Leaky Z lR gR w) (hVC : Leaky Z' lC gC w)
    (hwR : w ≤ gR) (hwC : w < gC) (hQ : ∀ n, Z'.q n ≤ Q) (hQ1 : Q < 1) : C.Superior lC lR :=
  controlled_access_superior_R hO.recurs hF hVR hVC hwR hwC hQ hQ1

end Lex.OpenReleaseRecurs
