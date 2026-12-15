import Lex.Antitrust
import Lex.Migrate.ReachA

namespace Lex.Migrate.AntitrustW

open Contract Lex.Antitrust Lex.Migrate.ReachA

variable {W : World} {C : Contract W} {lam : ℝ}

theorem cartel_fine_required_reach [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lVoid lFine : C.Law}
    {a b c QM QE E M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hlF : lFine ∈ C.feasible)
    (hV : Surplus C G k0 lVoid ((a - c) * QM - b * QM ^ 2 / 2))
    (hF : Surplus C G k0 lFine ((a - c) * QE - b * QE ^ 2 / 2 - E))
    (hout : ∀ s x, x ∉ G → C.welfare lVoid s x ≤ C.welfare lFine s x) (hb : 0 < b)
    (hQM : 2 * b * QM = a - c) (hQE : b * QE = a - c) (hM : ∀ s, lossOf C G lVoid lFine s ≤ M)
    (hcov : (lam - 1) * M < (a - c) ^ 2 / (8 * b) - E) : ¬ C.Justified lVoid := by
  have hQM' : QM = (a - c) / (2 * b) := by field_simp; linarith
  have hQE' : QE = (a - c) / b := by field_simp; linarith
  have key : (a - c) * QE - b * QE ^ 2 / 2 - E - ((a - c) * QM - b * QM ^ 2 / 2) = (a - c) ^ 2 / (8 * b) - E := by
    rw [hQM', hQE']; field_simp; ring
  exact not_justified_of_surplus_reach hT hlam hlF hV hF hout hM (by rw [key]; exact hcov)

theorem separation_not_justified_reach [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lSep lInt : C.Law} {πS πI M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hI : lInt ∈ C.feasible)
    (hS : Surplus C G k0 lSep πS) (hIs : Surplus C G k0 lInt πI)
    (hout : ∀ s b, b ∉ G → C.welfare lSep s b ≤ C.welfare lInt s b) (hM : ∀ s, lossOf C G lSep lInt s ≤ M)
    (hcov : (lam - 1) * M < πI - πS) : ¬ C.Justified lSep :=
  not_justified_of_surplus_reach hT hlam hI hS hIs hout hM hcov

theorem blocking_not_justified_reach [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lBlock lMerge : C.Law} {x y M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hMg : lMerge ∈ C.feasible)
    (hB : Surplus C G k0 lBlock x) (hMs : Surplus C G k0 lMerge y)
    (hout : ∀ s b, b ∉ G → C.welfare lBlock s b ≤ C.welfare lMerge s b)
    (hM : ∀ s, lossOf C G lBlock lMerge s ≤ M) (hcov : (lam - 1) * M < y - x) : ¬ C.Justified lBlock :=
  not_justified_of_surplus_reach hT hlam hMg hB hMs hout hM hcov

noncomputable def buyersLoss (b q0 q1 : ℝ) : ℝ := b * (q0 - q1) * q1 + b * (q0 - q1) ^ 2 / 2

theorem merger_breakpoint_example :
    ts 10 1 (49 / 10) (9 / 2) - ts 10 1 5 5 = 13 / 40 ∧ buyersLoss 1 5 (9 / 2) = 19 / 8 ∧
      ¬ ((13 / 10 : ℝ) - 1) * (19 / 8) < 13 / 40 ∧ ((11 / 10 : ℝ) - 1) * (19 / 8) < 13 / 40 := by
  refine ⟨by unfold ts; norm_num, by unfold buyersLoss; norm_num, by norm_num, by norm_num⟩

theorem subsidy_race_not_justified_reach [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lRace lDisc : C.Law} {x B μ M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hD : lDisc ∈ C.feasible)
    (hR : Surplus C G k0 lRace (x + B / (1 + μ))) (hDs : Surplus C G k0 lDisc (x + B))
    (hout : ∀ s b, b ∉ G → C.welfare lRace s b ≤ C.welfare lDisc s b) (hM : ∀ s, lossOf C G lRace lDisc s ≤ M)
    (hcov : (lam - 1) * M < B - B / (1 + μ)) : ¬ C.Justified lRace :=
  not_justified_of_surplus_reach hT hlam hD hR hDs hout hM (by linarith)

end Lex.Migrate.AntitrustW
