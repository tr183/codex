import Lex.BareRepay
import Lex.BareGain

namespace Lex.BareRepay

open Finset Lex.Contract Lex.BareTransfers

macro "count" : tactic => `(tactic| first | exact le_rfl | linarith | (ring_nf; exact le_rfl) | (ring_nf; linarith) | (simp only [Migrate.ReachA.allocGain] at *; first | exact le_rfl | linarith) | nlinarith)

theorem Antitrust.cartel_fine_required
    {W : World} {C : Contract W} {G : Finset W.Being} {lVoid lFine : C.Law} {a b c QM QE E : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost
    lVoid lFine) (hD : ∑ s ∈ C.states, C.prob s * (((a - c) * QE - b * QE ^ 2 / 2 - E) - ((a - c) * QM - b * QM ^ 2 / 2)) ≤ ∑ s ∈ C.states,
    C.prob s * (C.total G lFine s - C.total G lVoid s)) (hb : 0 < b) (hQM : 2 * b * QM = a - c) (hQE : b * QE = a - c) (hw : ∑ s ∈ C.states,
    C.prob s * lost s < ∑ s ∈ C.states, C.prob s * ((a - c) ^ 2 / (8 * b) - E)) : ¬ C.Justified lVoid ∧ ∀ cap, ¬ C.JustifiedAPG cap lVoid :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by
    have h1 : QM = (a - c) / (2 * b) := by field_simp; linarith
    have h2 : QE = (a - c) / b := by field_simp; linarith
    have h3 : (a - c) * QE - b * QE ^ 2 / 2 - E - ((a - c) * QM - b * QM ^ 2 / 2) = (a - c) ^ 2 / (8 * b) - E := by
      rw [h1, h2]; field_simp; ring
    exact h3.ge))

theorem Antitrust.separation_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lSep lInt : C.Law} {πS πI : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lSep
    lInt) (hD : ∑ s ∈ C.states, C.prob s * (πI - πS) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lInt s - C.total G lSep s)) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (πI - πS)) : ¬ C.Justified lSep ∧ ∀ cap, ¬ C.JustifiedAPG cap lSep :=
  rejected hP hD hw

theorem Antitrust.subsidy_race_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lRace lDisc : C.Law} {x B μ : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lRace
    lDisc) (hD : ∑ s ∈ C.states, C.prob s * ((x + B) - (x + B / (1 + μ))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lDisc s - C.total G lRace
    s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (B - B / (1 + μ))) : ¬ C.Justified lRace ∧ ∀ cap, ¬
    C.JustifiedAPG cap lRace :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Associations.duty_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lN lD : C.Law} {g V e x0 : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lD lN) (hD
    : ∑ s ∈ C.states, C.prob s * (x0 - (x0 + (min V e - g))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lN s - C.total G lD s)) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (g - min V e)) : ¬ C.Justified lD ∧ ∀ cap, ¬ C.JustifiedAPG cap lD :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Associations.noDuty_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lN lD : C.Law} {g V e x0 : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lN lD) (hD
    : ∑ s ∈ C.states, C.prob s * ((x0 + (min V e - g)) - x0) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lD s - C.total G lN s)) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (min V e - g)) : ¬ C.Justified lN ∧ ∀ cap, ¬ C.JustifiedAPG cap lN :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Associations.noReview_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lD lR : C.Law} {q r L e h x0 : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lD lR)
    (hD : ∑ s ∈ C.states, C.prob s * ((x0 - Courts.withReview q r L e h) - (x0 - Courts.noReview q L e)) ≤ ∑ s ∈ C.states, C.prob s *
    (C.total G lR s - C.total G lD s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (q * r * min L e - h)) : ¬
    C.Justified lD ∧ ∀ cap, ¬ C.JustifiedAPG cap lD :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by unfold Courts.withReview Courts.noReview; linarith))

theorem Associations.nonuniform_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lQ lC : C.Law} {Δ x0 : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lQ lC) (hD : ∑
    s ∈ C.states, C.prob s * (x0 - (x0 + Δ)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lC s - C.total G lQ s)) (hw : ∑ s ∈ C.states, C.prob s
    * lost s < ∑ s ∈ C.states, C.prob s * (-Δ)) : ¬ C.Justified lQ ∧ ∀ cap, ¬ C.JustifiedAPG cap lQ :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Associations.vetoByStake_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lV lC : C.Law} {E k x0 : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lV lC) (hD :
    ∑ s ∈ C.states, C.prob s * ((x0 + (E - k)) - x0) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lC s - C.total G lV s)) (hw : ∑ s ∈ C.states,
    C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (E - k)) : ¬ C.Justified lV ∧ ∀ cap, ¬ C.JustifiedAPG cap lV :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Utilities.ror_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lRor lCap : C.Law} {x Wst e : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lRor
    lCap) (hD : ∑ s ∈ C.states, C.prob s * ((x - e) - (x - Wst)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lCap s - C.total G lRor s)) (hw : ∑
    s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Wst - e)) : ¬ C.Justified lRor ∧ ∀ cap, ¬ C.JustifiedAPG cap lRor :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem CommercialFinance.hiddenLien_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lS lN : C.Law} {κ : C.State → ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lS lN)
    (hD : ∑ s ∈ C.states, C.prob s * (κ s) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lN s - C.total G lS s)) (hw : ∑ s ∈ C.states, C.prob s *
    lost s < ∑ s ∈ C.states, C.prob s * (κ s)) : ¬ C.Justified lS ∧ ∀ cap, ¬ C.JustifiedAPG cap lS :=
  rejected hP hD hw

theorem CommercialFinance.uptier_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lD lA : C.Law} {κ : C.State → ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lD lA)
    (hD : ∑ s ∈ C.states, C.prob s * (κ s) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lA s - C.total G lD s)) (hw : ∑ s ∈ C.states, C.prob s *
    lost s < ∑ s ∈ C.states, C.prob s * (κ s)) : ¬ C.Justified lD ∧ ∀ cap, ¬ C.JustifiedAPG cap lD :=
  rejected hP hD hw

theorem Alloc.not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {goX : C.State → ι → Prop} {lX lE :
    C.Law} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lE) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈
    I, gated (goX s i) (v s i)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lE s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑
    s ∈ C.states, C.prob s * (∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (goX s i) (v s i))) : ¬ C.Justified lX ∧ ∀ cap, ¬
    C.JustifiedAPG cap lX :=
  rejected hP hD hw

theorem not_justified_of_per_item
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {x n w w' : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost l l') (hD :
    ∑ s ∈ C.states, C.prob s * ((x + n * w') - (x + n * w)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l' s - C.total G l s)) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (n * (w' - w))) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem not_justified_of_surplus
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {x y : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost l l') (hD : ∑ s
    ∈ C.states, C.prob s * (y - x) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l' s - C.total G l s)) (hw : ∑ s ∈ C.states, C.prob s * lost s <
    ∑ s ∈ C.states, C.prob s * (y - x)) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD hw

theorem JointCost.not_justified
    {W : World} {C : Contract W} {l l' : C.Law} [DecidableEq W.Being] {x y : W.Being} {c c' : C.State → ℝ} {lost : C.State → ℝ} (hP :
    PaidBack C {x, y} lost l l') (hD : ∑ s ∈ C.states, C.prob s * (c s - c' s) ≤ ∑ s ∈ C.states, C.prob s * (C.total {x, y} l' s - C.total
    {x, y} l s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (c s - c' s)) : ¬ C.Justified l ∧ ∀ cap, ¬
    C.JustifiedAPG cap l :=
  rejected hP hD hw

theorem JointCost.not_justified_costly
    {W : World} {C : Contract W} {l l' : C.Law} [DecidableEq W.Being] {x y : W.Being} {c c' : C.State → ℝ} {lost : C.State → ℝ} (hP :
    PaidBack C {x, y} lost l l') (hD : ∑ s ∈ C.states, C.prob s * (c s - c' s) ≤ ∑ s ∈ C.states, C.prob s * (C.total {x, y} l' s - C.total
    {x, y} l s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (c s - c' s)) : ¬ C.Justified l ∧ ∀ cap, ¬
    C.JustifiedAPG cap l :=
  rejected hP hD hw

theorem Selects.not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {ι : Type*} {I : Finset ι} {w v : ι → ℝ} {d : ι → Bool} {lost : C.State
    → ℝ} (hP : PaidBack C G lost l l') (hD : ∑ s ∈ C.states, C.prob s * (Selection.gain I w v (Selection.best v) - Selection.gain I w v d) ≤
    ∑ s ∈ C.states, C.prob s * (C.total G l' s - C.total G l s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s *
    (Selection.gain I w v (Selection.best v) - Selection.gain I w v d)) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD hw

theorem Sorting.all_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {ok : C.State → ι → Prop} {lX lE :
    C.Law} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lE) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I,
    gated (True) (v s i)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lE s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈
    C.states, C.prob s * (∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated True (v s i))) : ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG cap
    lX :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Sorting.none_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {ok : C.State → ι → Prop} {lX lE :
    C.Law} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lE) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I,
    gated (False) (v s i)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lE s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈
    C.states, C.prob s * (∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated False (v s i))) : ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG cap
    lX :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Sorting.not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {goX ok : C.State → ι → Prop} {lX lE
    : C.Law} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lE) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈
    I, gated (goX s i) (v s i)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lE s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑
    s ∈ C.states, C.prob s * (∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (goX s i) (v s i))) : ¬ C.Justified lX ∧ ∀ cap, ¬
    C.JustifiedAPG cap lX :=
  rejected hP hD hw

theorem CorporationsII.codeterminationMandate_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {passes : C.State → ι
    → Prop} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lE) (hD : ∑ s ∈ C.states, C.prob s * (Migrate.ReachA.allocGain I v (fun _ _ ↦
    True) passes s) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lE s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈
    C.states, C.prob s * (Migrate.ReachA.allocGain I v (fun _ _ ↦ True) passes s)) : ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG cap lX :=
  rejected hP hD hw

theorem CorporationsII.investorOnly_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {cheaper : C.State →
    ι → Prop} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lE) (hD : ∑ s ∈ C.states, C.prob s * (Migrate.ReachA.allocGain I v (fun _ _ ↦
    False) cheaper s) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lE s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈
    C.states, C.prob s * (Migrate.ReachA.allocGain I v (fun _ _ ↦ False) cheaper s)) : ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG cap lX :=
  rejected hP hD hw

theorem CorporationsII.nonprofitBan_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {unver : C.State → ι
    → Prop} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lE) (hD : ∑ s ∈ C.states, C.prob s * (Migrate.ReachA.allocGain I v (fun _ _ ↦
    False) unver s) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lE s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈
    C.states, C.prob s * (Migrate.ReachA.allocGain I v (fun _ _ ↦ False) unver s)) : ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG cap lX :=
  rejected hP hD hw

theorem CorporationsII.nonprofitMandate_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {unver : C.State → ι
    → Prop} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lE) (hD : ∑ s ∈ C.states, C.prob s * (Migrate.ReachA.allocGain I v (fun _ _ ↦
    True) unver s) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lE s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states,
    C.prob s * (Migrate.ReachA.allocGain I v (fun _ _ ↦ True) unver s)) : ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG cap lX :=
  rejected hP hD hw

theorem CorporationsIII.anyHolder_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {go ok : C.State → ι
    → Prop} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lE) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I,
    gated (go s i) (v s i)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lE s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈
    C.states, C.prob s * (∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i))) : ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG
    cap lX :=
  rejected hP hD hw

theorem CorporationsIII.boardAlways_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {go ok : C.State → ι
    → Prop} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lE) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I,
    gated (go s i) (v s i)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lE s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈
    C.states, C.prob s * (∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i))) : ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG
    cap lX :=
  rejected hP hD hw

theorem CorporationsIII.outcomeLiability_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {go : C.State → ι →
    Prop} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lE) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈
    I, gated (go s i) (v s i)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lE s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s
    ∈ C.states, C.prob s * (∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i))) : ¬ C.Justified lX ∧ ∀ cap, ¬
    C.JustifiedAPG cap lX :=
  rejected hP hD hw

theorem CorporationsIII.payCap_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {go ok : C.State → ι
    → Prop} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lE) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I,
    gated (go s i) (v s i)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lE s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈
    C.states, C.prob s * (∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i))) : ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG
    cap lX :=
  rejected hP hD hw

theorem Cyberspace.dst_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lD lP : C.Law} {σ : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lD lP) (hD : ∑ s
    ∈ C.states, C.prob s * (σ - 0) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lP s - C.total G lD s)) (hw : ∑ s ∈ C.states, C.prob s * lost s <
    ∑ s ∈ C.states, C.prob s * (σ)) : ¬ C.Justified lD ∧ ∀ cap, ¬ C.JustifiedAPG cap lD :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Cyberspace.standard_beats_liability
    {W : World} {C : Contract W} {X : Type*} {c π : X → ℝ} {H : ℝ} {xA xs : X} {G : Finset W.Being} {lL lS : C.Law} {lost : C.State → ℝ} (hP
    : PaidBack C G lost lL lS) (hD : ∑ s ∈ C.states, C.prob s * ((Torts.socialCost c π H xA) - (Torts.socialCost c π H xs)) ≤ ∑ s ∈
    C.states, C.prob s * (C.total G lS s - C.total G lL s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s *
    (Torts.socialCost c π H xA - Torts.socialCost c π H xs)) : ¬ C.Justified lL ∧ ∀ cap, ¬ C.JustifiedAPG cap lL :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Employment.atWill_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lA lP : C.Law} {β g k D x0 : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lA lP)
    (hD : ∑ s ∈ C.states, C.prob s * ((x0 + (Employment.gainAt β g k ((1 - β) * g) - D)) - (x0 + Employment.gainAt β g k 0)) ≤ ∑ s ∈
    C.states, C.prob s * (C.total G lP s - C.total G lA s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (x0 +
    (Employment.gainAt β g k ((1 - β) * g) - D) - (x0 + Employment.gainAt β g k 0))) : ¬ C.Justified lA ∧ ∀ cap, ¬ C.JustifiedAPG cap lA :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Employment.cartel_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lU lB : C.Law} {a c p LU Lstar : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lU
    lB) (hD : ∑ s ∈ C.states, C.prob s * (((p - a) * Lstar - c * Lstar ^ 2 / 2) - ((p - a) * LU - c * LU ^ 2 / 2)) ≤ ∑ s ∈ C.states, C.prob
    s * (C.total G lB s - C.total G lU s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * ((p - a) * Lstar - c * Lstar
    ^ 2 / 2 - ((p - a) * LU - c * LU ^ 2 / 2))) : ¬ C.Justified lU ∧ ∀ cap, ¬ C.JustifiedAPG cap lU :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Employment.groupRule_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lG lI : C.Law} {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d : ι → Bool} {lost
    : C.State → ℝ} (hP : PaidBack C G lost lG lI) (hD : ∑ s ∈ C.states, C.prob s * ((x0 + matchSurplus I θ c fun i ↦ decide (c ≤ θ i)) - (x0
    + matchSurplus I θ c d)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lI s - C.total G lG s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈
    C.states, C.prob s * ((matchSurplus I θ c fun i ↦ decide (c ≤ θ i)) - matchSurplus I θ c d)) : ¬ C.Justified lG ∧ ∀ cap, ¬
    C.JustifiedAPG cap lG :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Employment.minimumWage_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lF lW : C.Law} {a b c p Ls Ld : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lW
    lF) (hD : ∑ s ∈ C.states, C.prob s * (((p - a) * Ls - (b + c) * Ls ^ 2 / 2) - ((p - a) * Ld - (b + c) * Ld ^ 2 / 2)) ≤ ∑ s ∈ C.states,
    C.prob s * (C.total G lF s - C.total G lW s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * ((p - a) * Ls - (b +
    c) * Ls ^ 2 / 2 - ((p - a) * Ld - (b + c) * Ld ^ 2 / 2))) : ¬ C.Justified lW ∧ ∀ cap, ¬ C.JustifiedAPG cap lW :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Employment.monopsony_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lM lW : C.Law} {a b p Lm LM : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lM lW)
    (hD : ∑ s ∈ C.states, C.prob s * (((p - a) * Lm - b * Lm ^ 2 / 2) - ((p - a) * LM - b * LM ^ 2 / 2)) ≤ ∑ s ∈ C.states, C.prob s *
    (C.total G lW s - C.total G lM s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * ((p - a) * Lm - b * Lm ^ 2 / 2 -
    ((p - a) * LM - b * LM ^ 2 / 2))) : ¬ C.Justified lM ∧ ∀ cap, ¬ C.JustifiedAPG cap lM :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Employment.noRepayment_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lN lR : C.Law} {a t x0 : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lN lR) (hD :
    ∑ s ∈ C.states, C.prob s * ((x0 + (a - t)) - x0) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lR s - C.total G lN s)) (hw : ∑ s ∈ C.states,
    C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (a - t)) : ¬ C.Justified lN ∧ ∀ cap, ¬ C.JustifiedAPG cap lN :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Employment.nondisclosure_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lN lD : C.Law} {X : Type*} {cs π : X → ℝ} {H x0 : ℝ} {x xs : X} {lost : C.State → ℝ}
    (hP : PaidBack C G lost lN lD) (hD : ∑ s ∈ C.states, C.prob s * ((x0 - (cs xs + π xs * H)) - (x0 - (cs x + π x * H))) ≤ ∑ s ∈ C.states,
    C.prob s * (C.total G lD s - C.total G lN s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (cs x + π x * H - (cs
    xs + π xs * H))) : ¬ C.Justified lN ∧ ∀ cap, ¬ C.JustifiedAPG cap lN :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Employment.standard_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lS lD : C.Law} {X : Type*} {ι : Type*} {E : Finset ι} {cs π : ι → X → ℝ} {H x0 : ℝ}
    {xbar : X} {xo : ι → X} {lost : C.State → ℝ} (hP : PaidBack C G lost lS lD) (hD : ∑ s ∈ C.states, C.prob s * ((x0 - ∑ i ∈ E, (cs i (xo
    i) + π i (xo i) * H)) - (x0 - ∑ i ∈ E, (cs i xbar + π i xbar * H))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lD s - C.total G lS s)) (hw
    : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (∑ i ∈ E, (cs i xbar + π i xbar * H) - ∑ i ∈ E, (cs i (xo i) + π i (xo
    i) * H))) : ¬ C.Justified lS ∧ ∀ cap, ¬ C.JustifiedAPG cap lS :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem EqualityII.kindAccommodation_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lK lR : C.Law} {ι : Type*} {I : Finset ι} {gain cost : ι → ℝ} {x0 : ℝ} {lost :
    C.State → ℝ} (hP : PaidBack C G lost lK lR) (kindOf : ι → Kind) (D : Kind → Bool) (hD : ∑ s ∈ C.states, C.prob s * ((x0 + matchSurplus I
    (fun i ↦ gain i - cost i) 0 fun i ↦ decide (0 ≤ gain i - cost i)) - (x0 + matchSurplus I (fun i ↦ gain i - cost i) 0 fun i ↦ D (kindOf
    i))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lR s - C.total G lK s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s
    * ((matchSurplus I (fun i ↦ gain i - cost i) 0 fun i ↦ decide (0 ≤ gain i - cost i)) - matchSurplus I (fun i ↦ gain i - cost i) 0 fun i
    ↦ D (kindOf i))) : ¬ C.Justified lK ∧ ∀ cap, ¬ C.JustifiedAPG cap lK :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Immigration.free_entry_not_justified
    {W : World} {C : Contract W} {ι : Type*} {G : Finset W.Being} {lF lC : C.Law} {N : Finset ι} {v e : ι → ℝ} {lost : C.State → ℝ} (hP :
    PaidBack C G lost lF lC) (hD : ∑ s ∈ C.states, C.prob s * ((Immigration.chargeSurplus N v e) - (Immigration.admitSurplus N v e)) ≤ ∑ s ∈
    C.states, C.prob s * (C.total G lC s - C.total G lF s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s *
    (Immigration.chargeSurplus N v e - Immigration.admitSurplus N v e)) : ¬ C.Justified lF ∧ ∀ cap, ¬ C.JustifiedAPG cap lF :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Immigration.quota_not_justified
    {W : World} {C : Contract W} {ι : Type*} {G : Finset W.Being} {lQ lC : C.Law} {N S : Finset ι} {v e : ι → ℝ} {lost : C.State → ℝ} (hP :
    PaidBack C G lost lQ lC) (hD : ∑ s ∈ C.states, C.prob s * ((Immigration.chargeSurplus N v e) - (Immigration.admitSurplus S v e)) ≤ ∑ s ∈
    C.states, C.prob s * (C.total G lC s - C.total G lQ s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s *
    (Immigration.chargeSurplus N v e - Immigration.admitSurplus S v e)) : ¬ C.Justified lQ ∧ ∀ cap, ¬ C.JustifiedAPG cap lQ :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Insolvency.deviation_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lD lA : C.Law} {lost : C.State → ℝ} (hP : PaidBack C G lost lD lA) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (C.total G lA s - C.total G lD s)) : ¬ C.Justified lD ∧ ∀ cap, ¬ C.JustifiedAPG
    cap lD :=
  rejected hP le_rfl hw

theorem Insolvency.valuation_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lV lM : C.Law} {lost : C.State → ℝ} (hP : PaidBack C G lost lV lM) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (C.total G lM s - C.total G lV s)) : ¬ C.Justified lV ∧ ∀ cap, ¬ C.JustifiedAPG
    cap lV :=
  rejected hP le_rfl hw

theorem Intermediaries.blocking_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lB lN : C.Law} {x Δ e : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lB lN) (hD :
    ∑ s ∈ C.states, C.prob s * ((x - e) - (x - Δ)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lN s - C.total G lB s)) (hw : ∑ s ∈ C.states,
    C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Δ - e)) : ¬ C.Justified lB ∧ ∀ cap, ¬ C.JustifiedAPG cap lB :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Intermediaries.immunity_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lI lN : C.Law} {x n q v H ν φ κ c : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost
    lI lN) (hD : ∑ s ∈ C.states, C.prob s * ((x + n * Intermediaries.ntW q v H ν φ κ c) - (x + n * Intermediaries.immW q v H)) ≤ ∑ s ∈
    C.states, C.prob s * (C.total G lN s - C.total G lI s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (n *
    Intermediaries.ntW q v H ν φ κ c - n * Intermediaries.immW q v H)) : ¬ C.Justified lI ∧ ∀ cap, ¬ C.JustifiedAPG cap lI :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Intermediaries.lottery_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lL lA : C.Law} {x mean vmax e : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lL
    lA) (hD : ∑ s ∈ C.states, C.prob s * ((x + (vmax - e)) - (x + mean)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lA s - C.total G lL s)) (hw
    : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (vmax - e - mean)) : ¬ C.Justified lL ∧ ∀ cap, ¬ C.JustifiedAPG cap lL
    :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Intermediaries.moderation_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lF lMC : C.Law} {x u L : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lF lMC) (hD
    : ∑ s ∈ C.states, C.prob s * ((x - u) - (x - L)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lMC s - C.total G lF s)) (hw : ∑ s ∈ C.states,
    C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (L - u)) : ¬ C.Justified lF ∧ ∀ cap, ¬ C.JustifiedAPG cap lF :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Intermediaries.mustcarry_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lMC lF : C.Law} {x u L : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lMC lF) (hD
    : ∑ s ∈ C.states, C.prob s * ((x - L) - (x - u)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lF s - C.total G lMC s)) (hw : ∑ s ∈ C.states,
    C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (u - L)) : ¬ C.Justified lMC ∧ ∀ cap, ¬ C.JustifiedAPG cap lMC :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Intermediaries.nt_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lI lN : C.Law} {x n q v H ν φ κ c : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost
    lN lI) (hD : ∑ s ∈ C.states, C.prob s * ((x + n * Intermediaries.immW q v H) - (x + n * Intermediaries.ntW q v H ν φ κ c)) ≤ ∑ s ∈
    C.states, C.prob s * (C.total G lI s - C.total G lN s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (n *
    Intermediaries.immW q v H - n * Intermediaries.ntW q v H ν φ κ c)) : ¬ C.Justified lN ∧ ∀ cap, ¬ C.JustifiedAPG cap lN :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Intermediaries.priority_ban_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lBan lP : C.Law} {x n c₁ c₂ e : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lBan
    lP) (hD : ∑ s ∈ C.states, C.prob s * ((x - (n * Intermediaries.prioCost c₁ c₂ + e)) - (x - n * Intermediaries.fifoCost c₁ c₂)) ≤ ∑ s ∈
    C.states, C.prob s * (C.total G lP s - C.total G lBan s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (n * ((c₁
    - c₂) / 2) - e)) : ¬ C.Justified lBan ∧ ∀ cap, ¬ C.JustifiedAPG cap lBan :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by unfold Intermediaries.prioCost Intermediaries.fifoCost; linarith))

theorem Intermediaries.strict_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lS lI : C.Law} {x n α q v H : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lS lI)
    (hD : ∑ s ∈ C.states, C.prob s * ((x + n * Intermediaries.immW q v H) - (x + n * Intermediaries.strictW α q v H)) ≤ ∑ s ∈ C.states,
    C.prob s * (C.total G lI s - C.total G lS s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (n *
    Intermediaries.immW q v H - n * Intermediaries.strictW α q v H)) : ¬ C.Justified lS ∧ ∀ cap, ¬ C.JustifiedAPG cap lS :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Litigation.ban_not_justified
    {W : World} {C : Contract W} {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ} {lB lC : C.Law} {lost : C.State → ℝ} (hP :
    PaidBack C G lost lB lC) (hD : ∑ s ∈ C.states, C.prob s * (Selection.gain I w v (Selection.best v) - Selection.gain I w v (fun _ ↦
    false)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lC s - C.total G lB s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob
    s * (Selection.gain I w v (Selection.best v) - Selection.gain I w v fun _ ↦ false)) : ¬ C.Justified lB ∧ ∀ cap, ¬ C.JustifiedAPG cap lB
    :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Litigation.collective_required
    {W : World} {C : Contract W} {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ} {lI lA : C.Law} {lost : C.State → ℝ} (hP :
    PaidBack C G lost lI lA) (hD : ∑ s ∈ C.states, C.prob s * (Selection.gain I w v (Selection.best v) - Selection.gain I w v (fun _ ↦
    false)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lA s - C.total G lI s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob
    s * (Selection.gain I w v (Selection.best v) - Selection.gain I w v fun _ ↦ false)) : ¬ C.Justified lI ∧ ∀ cap, ¬ C.JustifiedAPG cap lI
    :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Litigation.limitation_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {N : ℕ} {w D : ℕ → ℝ} {lX lP : C.Law} {d : ℕ → Bool} {lost : C.State → ℝ} (hP :
    PaidBack C G lost lX lP) (hD : ∑ s ∈ C.states, C.prob s * (Selection.gain (range N) w D (Selection.best D) - Selection.gain (range N) w
    D d) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lP s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s
    * (Selection.gain (range N) w D (Selection.best D) - Selection.gain (range N) w D d)) : ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG cap
    lX :=
  rejected hP hD hw

theorem Litigation.suit_fee_not_justified
    {W : World} {C : Contract W} {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w : ι → ℝ} {J Δ cp cd cs : ι → ℝ} {τ : ℝ} {l l' : C.Law}
    {lost : C.State → ℝ} (hP : PaidBack C G lost l l') (hD : ∑ s ∈ C.states, C.prob s * (Selection.gain I w (fun i ↦ Litigation.socialValue
    (Δ i) (cp i) (cd i) (cs i)) (Selection.best fun i ↦ Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) - Selection.gain I w (fun i ↦
    Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) (Litigation.suesWith J cp τ)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G l' s - C.total
    G l s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Selection.gain I w (fun i ↦ Litigation.socialValue (Δ i)
    (cp i) (cd i) (cs i)) (Selection.best fun i ↦ Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) - Selection.gain I w (fun i ↦
    Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) (Litigation.suesWith J cp τ))) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  rejected hP hD hw

theorem MarketFailures.ban_not_justified_of_harmless
    {W : World} {C : Contract W} {G : Finset W.Being} {lBan lScoped : C.Law} {x e : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lBan
    lScoped) (hD : ∑ s ∈ C.states, C.prob s * (x - (x - e)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lScoped s - C.total G lBan s)) (hw : ∑ s
    ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (e)) : ¬ C.Justified lBan ∧ ∀ cap, ¬ C.JustifiedAPG cap lBan :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem MarketFailures.rule_required
    {W : World} {C : Contract W} {G : Finset W.Being} {lFree lRule : C.Law} {x D e : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lFree
    lRule) (hD : ∑ s ∈ C.states, C.prob s * ((x - e) - (x - D)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lRule s - C.total G lFree s)) (hw :
    ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (D - e)) : ¬ C.Justified lFree ∧ ∀ cap, ¬ C.JustifiedAPG cap lFree :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Antitrust.blocking_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lBlock lMerge : C.Law} {x y : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lBlock
    lMerge) (hD : ∑ s ∈ C.states, C.prob s * (y - x) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lMerge s - C.total G lBlock s)) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (y - x)) : ¬ C.Justified lBlock ∧ ∀ cap, ¬ C.JustifiedAPG cap lBlock :=
  rejected hP hD hw

theorem Associations.forcedAdmission_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lA lE : C.Law} {v c n x0 : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lA lE) (hD
    : ∑ s ∈ C.states, C.prob s * (x0 - (x0 + Associations.entrySurplus v c n)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lE s - C.total G lA
    s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (-Associations.entrySurplus v c n)) : ¬ C.Justified lA ∧ ∀ cap,
    ¬ C.JustifiedAPG cap lA :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Associations.review_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lD lR : C.Law} {q r L e h x0 : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lR lD)
    (hD : ∑ s ∈ C.states, C.prob s * ((x0 - Courts.noReview q L e) - (x0 - Courts.withReview q r L e h)) ≤ ∑ s ∈ C.states, C.prob s *
    (C.total G lD s - C.total G lR s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (h - q * r * min L e)) : ¬
    C.Justified lR ∧ ∀ cap, ¬ C.JustifiedAPG cap lR :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by unfold Courts.withReview Courts.noReview; linarith))

theorem Associations.summaryExpulsion_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lS lH : C.Law} {e₀ e₁ V h x0 : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lS lH)
    (hD : ∑ s ∈ C.states, C.prob s * ((x0 - (e₁ * V + h)) - (x0 - e₀ * V)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lH s - C.total G lS s))
    (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * ((e₀ - e₁) * V - h)) : ¬ C.Justified lS ∧ ∀ cap, ¬ C.JustifiedAPG
    cap lS :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Associations.unfairTerms_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lD : C.Law} {d x0 : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lD) (hD : ∑
    s ∈ C.states, C.prob s * (x0 - (x0 - d)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lD s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s
    * lost s < ∑ s ∈ C.states, C.prob s * (d)) : ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG cap lX :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem CorporationsIII.deferConflicted_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {go : C.State → ι →
    Prop} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lE) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈
    I, gated (go s i) (v s i)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lE s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s
    ∈ C.states, C.prob s * (∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i))) : ¬ C.Justified lX ∧ ∀ cap, ¬
    C.JustifiedAPG cap lX :=
  rejected hP hD hw

theorem CorporationsIII.freezeoutBan_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {ok : C.State → ι →
    Prop} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lE) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I,
    gated (False) (v s i)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lE s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈
    C.states, C.prob s * (∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated False (v s i))) : ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG cap
    lX :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem CorporationsIII.managerReincorporation_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {go : C.State → ι →
    Prop} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lE) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈
    I, gated (go s i) (v s i)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lE s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s
    ∈ C.states, C.prob s * (∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i))) : ¬ C.Justified lX ∧ ∀ cap, ¬
    C.JustifiedAPG cap lX :=
  rejected hP hD hw

theorem CorporationsII.capitalRule_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {lK lS : C.Law} {d : C.State → ι → ℝ}
    {slack : C.State → ℝ} {K : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lK lS) (hD : ∑ s ∈ C.states, C.prob s *
    (Migrate.ReachA.allocGain I v (fun s i ↦ d s i ≤ slack s - K) (fun s i ↦ d s i ≤ slack s) s) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lS
    s - C.total G lK s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Migrate.ReachA.allocGain I v (fun s i ↦ d s i
    ≤ slack s - K) (fun s i ↦ d s i ≤ slack s) s)) : ¬ C.Justified lK ∧ ∀ cap, ¬ C.JustifiedAPG cap lK :=
  rejected hP hD hw

theorem CorporationsII.codeterminationBan_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {passes : C.State → ι
    → Prop} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lE) (hD : ∑ s ∈ C.states, C.prob s * (Migrate.ReachA.allocGain I v (fun _ _ ↦
    False) passes s) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lE s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈
    C.states, C.prob s * (Migrate.ReachA.allocGain I v (fun _ _ ↦ False) passes s)) : ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG cap lX :=
  rejected hP hD hw

theorem CorporationsII.majorityFundamental_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lM lU : C.Law} {g : C.State → ι → ℝ} {maj : C.State → ι →
    Prop} {lost : C.State → ℝ} (hP : PaidBack C G lost lM lU) (hD : ∑ s ∈ C.states, C.prob s * (Migrate.ReachA.allocGain I g maj (fun s i ↦
    0 < g s i) s) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lU s - C.total G lM s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states,
    C.prob s * (Migrate.ReachA.allocGain I g maj (fun s i ↦ 0 < g s i) s)) : ¬ C.Justified lM ∧ ∀ cap, ¬ C.JustifiedAPG cap lM :=
  rejected hP hD hw

theorem CorporationsII.noAvoidance_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {lN lS : C.Law} {t val assets debt :
    C.State → ι → ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lN lS) (hD : ∑ s ∈ C.states, C.prob s * (Migrate.ReachA.allocGain I v (fun
    _ _ ↦ True) (fun s i ↦ ¬(val s i < t s i ∧ assets s i - t s i + val s i < debt s i)) s) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lS s -
    C.total G lN s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Migrate.ReachA.allocGain I v (fun _ _ ↦ True)
    (fun s i ↦ ¬(val s i < t s i ∧ assets s i - t s i + val s i < debt s i)) s)) : ¬ C.Justified lN ∧ ∀ cap, ¬ C.JustifiedAPG cap lN :=
  rejected hP hD hw

theorem CorporationsII.noTest_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {lN lS : C.Law} {d : C.State → ι → ℝ}
    {slack : C.State → ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lN lS) (hD : ∑ s ∈ C.states, C.prob s * (Migrate.ReachA.allocGain I v
    (fun _ _ ↦ True) (fun s i ↦ d s i ≤ slack s) s) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lS s - C.total G lN s)) (hw : ∑ s ∈ C.states,
    C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Migrate.ReachA.allocGain I v (fun _ _ ↦ True) (fun s i ↦ d s i ≤ slack s) s)) : ¬
    C.Justified lN ∧ ∀ cap, ¬ C.JustifiedAPG cap lN :=
  rejected hP hD hw

theorem CorporationsII.overAvoidance_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {lK lS : C.Law} {t val assets debt :
    C.State → ι → ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lK lS) (hD : ∑ s ∈ C.states, C.prob s * (Migrate.ReachA.allocGain I v (fun
    _ _ ↦ False) (fun s i ↦ ¬(val s i < t s i ∧ assets s i - t s i + val s i < debt s i)) s) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lS s -
    C.total G lK s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Migrate.ReachA.allocGain I v (fun _ _ ↦ False)
    (fun s i ↦ ¬(val s i < t s i ∧ assets s i - t s i + val s i < debt s i)) s)) : ¬ C.Justified lK ∧ ∀ cap, ¬ C.JustifiedAPG cap lK :=
  rejected hP hD hw

theorem Employment.protection_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lA lP : C.Law} {β g k D x0 : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lP lA)
    (hD : ∑ s ∈ C.states, C.prob s * ((x0 + Employment.gainAt β g k 0) - (x0 + (Employment.gainAt β g k ((1 - β) * g) - D))) ≤ ∑ s ∈
    C.states, C.prob s * (C.total G lA s - C.total G lP s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (x0 +
    Employment.gainAt β g k 0 - (x0 + (Employment.gainAt β g k ((1 - β) * g) - D)))) : ¬ C.Justified lP ∧ ∀ cap, ¬ C.JustifiedAPG cap lP :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Employment.unionBan_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lB lU : C.Law} {a b p Lw LM : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lB lU)
    (hD : ∑ s ∈ C.states, C.prob s * (((p - a) * Lw - b * Lw ^ 2 / 2) - ((p - a) * LM - b * LM ^ 2 / 2)) ≤ ∑ s ∈ C.states, C.prob s *
    (C.total G lU s - C.total G lB s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * ((p - a) * Lw - b * Lw ^ 2 / 2 -
    ((p - a) * LM - b * LM ^ 2 / 2))) : ¬ C.Justified lB ∧ ∀ cap, ¬ C.JustifiedAPG cap lB :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Employment.unpaid_not_justified
    {W : World} {C : Contract W} [DecidableEq W.Being] {o a : W.Being} {lU lP : C.Law} {x y : ℝ} {lost : C.State → ℝ} (hP : PaidBack C {o,
    a} lost lU lP) (hD : ∑ s ∈ C.states, C.prob s * (y - x) ≤ ∑ s ∈ C.states, C.prob s * (C.total {o, a} lP s - C.total {o, a} lU s)) (hw :
    ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (y - x)) : ¬ C.Justified lU ∧ ∀ cap, ¬ C.JustifiedAPG cap lU :=
  rejected hP hD hw

theorem EqualityII.groupTarget_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lG lI : C.Law} {ι : Type*} {κ : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {lost :
    C.State → ℝ} (hP : PaidBack C G lost lG lI) (g : ι → κ) (D : κ → Bool) (hD : ∑ s ∈ C.states, C.prob s * ((x0 + matchSurplus I θ c fun i
    ↦ decide (c ≤ θ i)) - (x0 + matchSurplus I θ c fun i ↦ D (g i))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lI s - C.total G lG s)) (hw : ∑
    s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * ((matchSurplus I θ c fun i ↦ decide (c ≤ θ i)) - matchSurplus I θ c fun i ↦
    D (g i))) : ¬ C.Justified lG ∧ ∀ cap, ¬ C.JustifiedAPG cap lG :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem EqualityII.permanentPreference_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lP lM : C.Law} {x0 Sp Sgood K : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lP
    lM) (hD : ∑ s ∈ C.states, C.prob s * ((x0 + Sgood - K) - (x0 + Sp)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lM s - C.total G lP s)) (hw
    : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Sgood - K - Sp)) : ¬ C.Justified lP ∧ ∀ cap, ¬ C.JustifiedAPG cap lP
    :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem EqualityII.proxyByGroup_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lZ lI : C.Law} {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d : ι → Bool} {lost
    : C.State → ℝ} (hP : PaidBack C G lost lZ lI) (hD : ∑ s ∈ C.states, C.prob s * ((x0 + matchSurplus I θ c fun i ↦ decide (c ≤ θ i)) - (x0
    + matchSurplus I θ c d)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lI s - C.total G lZ s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈
    C.states, C.prob s * ((matchSurplus I θ c fun i ↦ decide (c ≤ θ i)) - matchSurplus I θ c d)) : ¬ C.Justified lZ ∧ ∀ cap, ¬
    C.JustifiedAPG cap lZ :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem EqualityII.proxyCategory_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lP lK : C.Law} {ι : Type*} {κ : Type*} {I : Finset ι} {θ : ι → ℝ} {x0 : ℝ} {lost :
    C.State → ℝ} (hP : PaidBack C G lost lP lK) (g : ι → κ) (D : κ → Bool) (hD : ∑ s ∈ C.states, C.prob s * ((x0 + matchSurplus I θ 0 fun i
    ↦ decide (0 ≤ θ i)) - (x0 + matchSurplus I θ 0 fun i ↦ D (g i))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lK s - C.total G lP s)) (hw : ∑
    s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * ((matchSurplus I θ 0 fun i ↦ decide (0 ≤ θ i)) - matchSurplus I θ 0 fun i ↦
    D (g i))) : ¬ C.Justified lP ∧ ∀ cap, ¬ C.JustifiedAPG cap lP :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem EqualityII.proxy_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lZ lA : C.Law} {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d d' : ι → Bool}
    {lost : C.State → ℝ} (hP : PaidBack C G lost lZ lA) (hD : ∑ s ∈ C.states, C.prob s * ((x0 + matchSurplus I θ c d') - (x0 + matchSurplus
    I θ c d)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lA s - C.total G lZ s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states,
    C.prob s * (matchSurplus I θ c d' - matchSurplus I θ c d)) : ¬ C.Justified lZ ∧ ∀ cap, ¬ C.JustifiedAPG cap lZ :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem EqualityII.stuck_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lN lM : C.Law} {x0 Sbad Sgood K : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lN
    lM) (hD : ∑ s ∈ C.states, C.prob s * ((x0 + Sgood - K) - (x0 + Sbad)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lM s - C.total G lN s))
    (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Sgood - K - Sbad)) : ¬ C.Justified lN ∧ ∀ cap, ¬ C.JustifiedAPG
    cap lN :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem EqualityII.unconditionalDuty_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lU lR : C.Law} {ι : Type*} {I : Finset ι} {gain cost : ι → ℝ} {x0 : ℝ} {lost :
    C.State → ℝ} (hP : PaidBack C G lost lU lR) (hD : ∑ s ∈ C.states, C.prob s * ((x0 + matchSurplus I (fun i ↦ gain i - cost i) 0 fun i ↦
    decide (0 ≤ gain i - cost i)) - (x0 + matchSurplus I (fun i ↦ gain i - cost i) 0 fun _ ↦ true)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G
    lR s - C.total G lU s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * ((matchSurplus I (fun i ↦ gain i - cost i)
    0 fun i ↦ decide (0 ≤ gain i - cost i)) - matchSurplus I (fun i ↦ gain i - cost i) 0 fun _ ↦ true)) : ¬ C.Justified lU ∧ ∀ cap, ¬
    C.JustifiedAPG cap lU :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Insurance.wager_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lW lI : C.Law} {lost : C.State → ℝ} (hP : PaidBack C G lost lW lI) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (C.total G lI s - C.total G lW s)) : ¬ C.Justified lW ∧ ∀ cap, ¬ C.JustifiedAPG
    cap lW :=
  rejected hP le_rfl hw

theorem Intermediaries.priority_without_floor_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lU lBan : C.Law} {x n c₁ c₂ D : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lU
    lBan) (hD : ∑ s ∈ C.states, C.prob s * ((x - n * Intermediaries.fifoCost c₁ c₂) - (x - (n * Intermediaries.prioCost c₁ c₂ + D))) ≤ ∑ s ∈
    C.states, C.prob s * (C.total G lBan s - C.total G lU s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (D - n *
    ((c₁ - c₂) / 2))) : ¬ C.Justified lU ∧ ∀ cap, ¬ C.JustifiedAPG cap lU :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by unfold Intermediaries.prioCost Intermediaries.fifoCost; linarith))

theorem MarketGapsIII.discretion_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lDisc lCommit : C.Law} {x Δ H k : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost
    lDisc lCommit) (hD : ∑ s ∈ C.states, C.prob s * ((x + Δ * H - k) - x) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lCommit s - C.total G
    lDisc s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Δ * H - k)) : ¬ C.Justified lDisc ∧ ∀ cap, ¬
    C.JustifiedAPG cap lDisc :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem MarketGapsIII.selfpref_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lFree lRule : C.Law} {v₀ k₀ v₁ k₁ e : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost
    lFree lRule) (hD : ∑ s ∈ C.states, C.prob s * ((v₁ - k₁ - e) - (v₀ - k₀)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lRule s - C.total G
    lFree s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (v₁ - k₁ - e - (v₀ - k₀))) : ¬ C.Justified lFree ∧ ∀ cap,
    ¬ C.JustifiedAPG cap lFree :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Obligations.cheaper_bearer_not_justified
    {W : World} {C : Contract W} [DecidableEq W.Being] {x y : W.Being} {lE lB : C.Law} {cE cB : ℝ} {lost : C.State → ℝ} (hP : PaidBack C {x,
    y} lost lE lB) (hD : ∑ s ∈ C.states, C.prob s * (cE - cB) ≤ ∑ s ∈ C.states, C.prob s * (C.total {x, y} lB s - C.total {x, y} lE s)) (hw
    : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (cE - cB)) : ¬ C.Justified lE ∧ ∀ cap, ¬ C.JustifiedAPG cap lE :=
  rejected hP hD hw

theorem Obligations.unrequested_not_justified
    {W : World} {C : Contract W} [DecidableEq W.Being] {x y : W.Being} {lC lN : C.Law} {v c m : ℝ} {lost : C.State → ℝ} (hP : PaidBack C {x,
    y} lost lC lN) (hD : ∑ s ∈ C.states, C.prob s * (-Obligations.claimSurplus v c m - -Obligations.contractSurplus v c) ≤ ∑ s ∈ C.states,
    C.prob s * (C.total {x, y} lN s - C.total {x, y} lC s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s *
    (Obligations.contractSurplus v c - Obligations.claimSurplus v c m)) : ¬ C.Justified lC ∧ ∀ cap, ¬ C.JustifiedAPG cap lC :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem SecuritiesII.blanket_mandate_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lB lM : C.Law} {v : C.State → ι → ℝ} {lost : C.State → ℝ}
    (hP : PaidBack C G lost lB lM) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (True) (v s i)) ≤ ∑
    s ∈ C.states, C.prob s * (C.total G lM s - C.total G lB s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (∑ i ∈
    I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated True (v s i))) : ¬ C.Justified lB ∧ ∀ cap, ¬ C.JustifiedAPG cap lB :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem SecuritiesII.captured_audit_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lK lI : C.Law} {v : C.State → ι → ℝ} {Made Missed :
    C.State → ι → Prop} {lost : C.State → ℝ} (hP : PaidBack C G lost lK lI) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (Made s i ∧
    Missed s i) (v s i) - ∑ i ∈ I, gated (Made s i) (v s i)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lI s - C.total G lK s)) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (Made s i ∧ Missed s i) (v s i) - ∑ i ∈ I, gated (Made s i) (v
    s i))) : ¬ C.Justified lK ∧ ∀ cap, ¬ C.JustifiedAPG cap lK :=
  rejected hP hD hw

theorem SecuritiesII.circular_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {L : C.State → ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lE)
    (hD : ∑ s ∈ C.states, C.prob s * (L s) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lE s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s *
    lost s < ∑ s ∈ C.states, C.prob s * (L s)) : ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG cap lX :=
  rejected hP hD hw

theorem SecuritiesII.proxy_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lP lT : C.Law} {v : C.State → ι → ℝ} {Rich Able : ι →
    Prop} {lost : C.State → ℝ} (hP : PaidBack C G lost lP lT) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (Able i) (v s i) - ∑ i ∈ I,
    gated (Rich i) (v s i)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lT s - C.total G lP s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈
    C.states, C.prob s * (∑ i ∈ I, gated (Able i) (v s i) - ∑ i ∈ I, gated (Rich i) (v s i))) : ¬ C.Justified lP ∧ ∀ cap, ¬ C.JustifiedAPG
    cap lP :=
  rejected hP hD hw

theorem SecuritiesII.race_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lC lB : C.Law} {L : C.State → ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lC lB)
    (hD : ∑ s ∈ C.states, C.prob s * (L s) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lB s - C.total G lC s)) (hw : ∑ s ∈ C.states, C.prob s *
    lost s < ∑ s ∈ C.states, C.prob s * (L s)) : ¬ C.Justified lC ∧ ∀ cap, ¬ C.JustifiedAPG cap lC :=
  rejected hP hD hw

theorem SecuritiesII.voluntary_clearing_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lV lM : C.Law} {priv ext cost : C.State → ι → ℝ} {lost :
    C.State → ℝ} (hP : PaidBack C G lost lV lM) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (0 < priv s i + ext s i - cost s i) (priv s
    i + ext s i - cost s i) - ∑ i ∈ I, gated (cost s i < priv s i) (priv s i + ext s i - cost s i)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G
    lM s - C.total G lV s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (0 < priv s i + ext s i -
    cost s i) (priv s i + ext s i - cost s i) - ∑ i ∈ I, gated (cost s i < priv s i) (priv s i + ext s i - cost s i))) : ¬ C.Justified lV ∧
    ∀ cap, ¬ C.JustifiedAPG cap lV :=
  rejected hP hD hw

theorem Securities.defence_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lD lN : C.Law} {v : C.State → ι → ℝ} {allow : C.State → ι
    → Prop} {lost : C.State → ℝ} (hP : PaidBack C G lost lD lN) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈
    I, gated (allow s i ∧ 0 < v s i) (v s i)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lN s - C.total G lD s)) (hw : ∑ s ∈ C.states, C.prob s
    * lost s < ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (allow s i ∧ 0 < v s i) (v s i))) : ¬
    C.Justified lD ∧ ∀ cap, ¬ C.JustifiedAPG cap lD :=
  rejected hP hD hw

theorem Securities.eor_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lE lX : C.Law} {deal : C.State → ι → Securities.Deal}
    {lost : C.State → ℝ} (hP : PaidBack C G lost lE lX) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (Securities.FXGo (deal s i).α (deal
    s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) ((deal s i).gain) - ∑ i ∈ I, gated (Securities.EORGo (deal s i).α (deal s i).vI (deal
    s i).bI (deal s i).vB (deal s i).bB) ((deal s i).gain)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lX s - C.total G lE s)) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal
    s i).vB (deal s i).bB) (deal s i).gain - ∑ i ∈ I, gated (Securities.EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s
    i).bB) (deal s i).gain)) : ¬ C.Justified lE ∧ ∀ cap, ¬ C.JustifiedAPG cap lE :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Securities.freeRider_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lF lR : C.Law} {v : C.State → ι → ℝ} {lost : C.State → ℝ}
    (hP : PaidBack C G lost lF lR) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (False) (v s i)) ≤
    ∑ s ∈ C.states, C.prob s * (C.total G lR s - C.total G lF s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (∑ i
    ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated False (v s i))) : ¬ C.Justified lF ∧ ∀ cap, ¬ C.JustifiedAPG cap lF :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Securities.merit_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lM lD : C.Law} {v : C.State → ι → ℝ} {A : Finset ι} {lost
    : C.State → ℝ} (hP : PaidBack C G lost lM lD) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (i ∈
    A ∧ 0 < v s i) (v s i)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lD s - C.total G lM s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈
    C.states, C.prob s * (∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (i ∈ A ∧ 0 < v s i) (v s i))) : ¬ C.Justified lM ∧ ∀ cap, ¬
    C.JustifiedAPG cap lM :=
  rejected hP hD hw

theorem Securities.mr_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lM lX : C.Law} {deal : C.State → ι → Securities.Deal}
    {lost : C.State → ℝ} (hP : PaidBack C G lost lM lX) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (Securities.FXGo (deal s i).α (deal
    s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) ((deal s i).gain) - ∑ i ∈ I, gated (Securities.MRGo (deal s i).α (deal s i).vI (deal
    s i).bI (deal s i).vB (deal s i).bB) ((deal s i).gain)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lX s - C.total G lM s)) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal
    s i).vB (deal s i).bB) (deal s i).gain - ∑ i ∈ I, gated (Securities.MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s
    i).bB) (deal s i).gain)) : ¬ C.Justified lM ∧ ∀ cap, ¬ C.JustifiedAPG cap lM :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Securities.single_procedure_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lT lS : C.Law} {v : C.State → ι → ℝ} {lost : C.State → ℝ}
    (hP : PaidBack C G lost lT lS) (hD : ∑ s ∈ C.states, C.prob s * (∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (False) (v s i)) ≤
    ∑ s ∈ C.states, C.prob s * (C.total G lS s - C.total G lT s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (∑ i
    ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated False (v s i))) : ¬ C.Justified lT ∧ ∀ cap, ¬ C.JustifiedAPG cap lT :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem SocialInsurance.tort_not_justified
    {W : World} {C : Contract W} {X : Type*} {G : Finset W.Being} {lT lN : C.Law} {x0 : ℝ} {c π : X → ℝ} {H AN AT : ℝ} {xN xT : X} {lost :
    C.State → ℝ} (hP : PaidBack C G lost lT lN) (hD : ∑ s ∈ C.states, C.prob s * ((x0 - SocialInsurance.adminCost c π H AN xN) - (x0 -
    SocialInsurance.adminCost c π H AT xT)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lN s - C.total G lT s)) (hw : ∑ s ∈ C.states, C.prob s *
    lost s < ∑ s ∈ C.states, C.prob s * (SocialInsurance.adminCost c π H AT xT - SocialInsurance.adminCost c π H AN xN)) : ¬ C.Justified lT
    ∧ ∀ cap, ¬ C.JustifiedAPG cap lT :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem SocialInsurance.unlinked_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lC : C.Law} {x0 w τ v : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lC) (hD
    : ∑ s ∈ C.states, C.prob s * ((x0 + SocialInsurance.laborSurplus w ((1 - τ * (1 - v)) * w)) - (x0 + SocialInsurance.laborSurplus w ((1 -
    τ) * w))) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lC s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states,
    C.prob s * (SocialInsurance.laborSurplus w ((1 - τ * (1 - v)) * w) - SocialInsurance.laborSurplus w ((1 - τ) * w))) : ¬ C.Justified lX ∧
    ∀ cap, ¬ C.JustifiedAPG cap lX :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem SocialInsurance.useTax_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lG : C.Law} {x0 a t : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lG) (hD :
    ∑ s ∈ C.states, C.prob s * ((x0 + SocialInsurance.techSurplus a a) - (x0 + SocialInsurance.techSurplus a (a - t))) ≤ ∑ s ∈ C.states,
    C.prob s * (C.total G lG s - C.total G lX s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s *
    (SocialInsurance.techSurplus a a - SocialInsurance.techSurplus a (a - t))) : ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG cap lX :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Transport.nauticalFault_not_justified
    {W : World} {C : Contract W} [DecidableEq W.Being] {x y : W.Being} {lE lL : C.Law} {c c' : C.State → ℝ} {lost : C.State → ℝ} (hP :
    PaidBack C {x, y} lost lE lL) (hD : ∑ s ∈ C.states, C.prob s * (c s - c' s) ≤ ∑ s ∈ C.states, C.prob s * (C.total {x, y} lL s - C.total
    {x, y} lE s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (c s - c' s)) : ¬ C.Justified lE ∧ ∀ cap, ¬
    C.JustifiedAPG cap lE :=
  rejected hP hD hw

theorem Transport.unlimitedCargo_not_justified
    {W : World} {C : Contract W} [DecidableEq W.Being] {x y : W.Being} {lU lD : C.Law} {c c' : C.State → ℝ} {lost : C.State → ℝ} (hP :
    PaidBack C {x, y} lost lU lD) (hD : ∑ s ∈ C.states, C.prob s * (c s - c' s) ≤ ∑ s ∈ C.states, C.prob s * (C.total {x, y} lD s - C.total
    {x, y} lU s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (c s - c' s)) : ¬ C.Justified lU ∧ ∀ cap, ¬
    C.JustifiedAPG cap lU :=
  rejected hP hD hw

theorem Utilities.costAccess_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lCost lEcpr : C.Law} {x cE cI qE e : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost
    lCost lEcpr) (hD : ∑ s ∈ C.states, C.prob s * ((x - e) - (x - (cE - cI) * qE)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lEcpr s - C.total
    G lCost s)) (hw : ∑ s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * ((cE - cI) * qE - e)) : ¬ C.Justified lCost ∧ ∀ cap, ¬
    C.JustifiedAPG cap lCost :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Utilities.crossSubsidy_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lD : C.Law} {x Dx k S e : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lX lD)
    (hD : ∑ s ∈ C.states, C.prob s * ((x - (k * S + e)) - (x - Dx)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lD s - C.total G lX s)) (hw : ∑
    s ∈ C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Dx - (k * S + e))) : ¬ C.Justified lX ∧ ∀ cap, ¬ C.JustifiedAPG cap lX :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

theorem Utilities.uniform_markup_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lU lR : C.Law} {x Du Dr e : ℝ} {lost : C.State → ℝ} (hP : PaidBack C G lost lU lR)
    (hD : ∑ s ∈ C.states, C.prob s * ((x - Dr - e) - (x - Du)) ≤ ∑ s ∈ C.states, C.prob s * (C.total G lR s - C.total G lU s)) (hw : ∑ s ∈
    C.states, C.prob s * lost s < ∑ s ∈ C.states, C.prob s * (Du - Dr - e)) : ¬ C.Justified lU ∧ ∀ cap, ¬ C.JustifiedAPG cap lU :=
  rejected hP hD (lt_of_lt_of_le hw (mean_le fun s => by count))

end Lex.BareRepay
