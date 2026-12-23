import Lex.HigherMinimum
import Lex.LevelRange
import Lex.ReturnShares

namespace Lex.AnsweringPositions

open Finset Contract FiniteLots

section Fixed

variable {ι : Type*} {P : Finset ι} {b r : ι → ℝ} {p L : ℝ}

theorem leveling_sup (hp : 0 < p) (hr : ∀ i ∈ P, 0 ≤ r i) (hsum : ∑ i ∈ P, r i = ∑ i ∈ P, max 0 (L - b i))
    (hne : ∃ i ∈ P, b i + r i ≠ max (b i) L) :
    Sup P (fun _ => p) (fun i => max (b i) L) (fun i => b i + r i) := by
  refine ⟨fun φ hφ => ?_, fun x => min x L, chooser_min L, ?_⟩
  · rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ReturnShares.level_ge P b r L hφ.2 hr hsum) hp.le
  · rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_lt_mul_of_pos_left (ReturnShares.level_strict P b r L hr hsum hne) hp

theorem equal_shares_level {e : ℝ} (he : 0 < e) (hsum : ∑ _i ∈ P, e = ∑ i ∈ P, max 0 (L - b i)) :
    (∀ i ∈ P, b i + e = max (b i) L) ↔ ∀ i ∈ P, ∀ j ∈ P, b i = b j := by
  constructor
  · intro h i hi j hj
    have key : ∀ i ∈ P, b i = L - e := fun i hi => by
      have := h i hi
      rcases max_cases (b i) L with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
    rw [key i hi, key j hj]
  · intro h i hi
    have hc : ∀ j ∈ P, max 0 (L - b j) = max 0 (L - b i) := fun j hj => by rw [h j hj i hi]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
    have hn : (P.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨i, hi⟩).ne'
    have := mul_left_cancel₀ hn hsum
    rcases max_cases 0 (L - b i) with ⟨h1, -⟩ | ⟨h1, -⟩
    · linarith
    · rw [h1] at this; rw [max_eq_right (by linarith)]; linarith

variable {W : World} {C : Contract W} {law : (ι → ℝ) → C.Law} {S : Set (ι → ℝ)}

structure Divisions (C : Contract W) (law : (ι → ℝ) → C.Law) (S : Set (ι → ℝ)) (P : Finset ι) (p : ℝ) (b : ι → ℝ)
    (L : ℝ) : Prop where
  hp : 0 < p
  nonneg : ∀ r ∈ S, ∀ i ∈ P, 0 ≤ r i
  sum : ∀ r ∈ S, ∑ i ∈ P, r i = ∑ i ∈ P, max 0 (L - b i)
  level : (fun i => max 0 (L - b i)) ∈ S
  feasible : ∀ r ∈ S, law r ∈ C.feasible
  gives : ∀ r ∈ S, ∀ r' ∈ S, OnLots C (C.welfare (law r)) (C.welfare (law r')) P (fun _ => p) (fun i => b i + r i)
    (fun i => b i + r' i)

theorem up_to_level (i : ι) : b i + max 0 (L - b i) = max (b i) L := by
  rcases le_total (b i) L with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h, max_eq_left (by linarith)]; ring

variable (D : Divisions C law S P p b L)
include D

theorem leveling_superior (hr : r ∈ S) (hne : ∃ i ∈ P, b i + r i ≠ max (b i) L) :
    C.Superior (law fun i => max 0 (L - b i)) (law r) := by
  have := D.gives _ D.level r hr
  simp only [up_to_level] at this
  exact (superior_iff this).2 (leveling_sup D.hp (D.nonneg r hr) (D.sum r hr) hne)

theorem justified_iff (hr : r ∈ S) :
    C.JustifiedWithin (law '' S) (law r) ↔ ∀ i ∈ P, b i + r i = max (b i) L := by
  constructor
  · intro h i hi
    by_contra hc
    exact h.2.2 _ (D.feasible _ D.level) ⟨_, D.level, rfl⟩ (leveling_superior D hr ⟨i, hi, hc⟩)
  · refine fun h => ⟨D.feasible r hr, ⟨r, hr, rfl⟩, ?_⟩
    rintro _ - ⟨r', hr', rfl⟩ hs
    have h1 := (superior_iff (D.gives r' hr' r hr)).1 hs
    by_cases hne : ∃ i ∈ P, b i + r' i ≠ max (b i) L
    · refine h1.not_symm ?_
      have h2 := leveling_sup D.hp (D.nonneg r' hr') (D.sum r' hr') hne
      refine ⟨fun φ hφ => ?_, h2.2.imp fun φ hφ => ⟨hφ.1, ?_⟩⟩
      · exact (h2.1 φ hφ).trans_eq (Finset.sum_congr rfl fun i hi => congrArg (fun z => p * φ z) (h i hi).symm)
      · exact hφ.2.trans_eq (Finset.sum_congr rfl fun i hi => congrArg (fun z => p * φ z) (h i hi).symm)
    · push Not at hne
      exact not_sup_of_same (fun i hi _ => by rw [h i hi, hne i hi]) h1

theorem equal_shares_iff {e : ℝ} (he : 0 < e) (hr : (fun _ => e) ∈ S) :
    C.JustifiedWithin (law '' S) (law fun _ => e) ↔ ∀ i ∈ P, ∀ j ∈ P, b i = b j :=
  (justified_iff D hr).trans (equal_shares_level he (D.sum _ hr))

theorem equal_shares_rejected {e : ℝ} (he : 0 < e) (hr : (fun _ => e) ∈ S) {i j : ι} (hi : i ∈ P) (hj : j ∈ P)
    (hij : b i ≠ b j) : ¬ C.JustifiedWithin (law '' S) (law fun _ => e) :=
  fun h => hij ((equal_shares_iff D he hr).1 h i hi j hj)

end Fixed

section Answering

variable {R : ℝ}

noncomputable def ownEqual (R y : ℝ) : ℝ := R / 2 + y - y ^ 2 / 2

noncomputable def ownLevel (R y : ℝ) : ℝ := max y ((R + y) / 2) - y ^ 2 / 2

theorem earns_equal : IsMaxOn (ownEqual R) Set.univ 1 ∧ ownEqual R 1 = R / 2 + 1 / 2 := by
  refine ⟨fun y _ => ?_, by unfold ownEqual; ring⟩
  show ownEqual R y ≤ ownEqual R 1
  unfold ownEqual; nlinarith [sq_nonneg (y - 1)]

theorem earns_level (hR : 3 / 4 ≤ R) : IsMaxOn (ownLevel R) Set.univ (1 / 2) ∧ ownLevel R (1 / 2) = R / 2 + 1 / 8 ∧
    max 0 ((R + 1 / 2) / 2) = R / 2 + 1 / 4 := by
  have h : ownLevel R (1 / 2) = R / 2 + 1 / 8 := by
    unfold ownLevel; rw [max_eq_right (by linarith)]; ring
  refine ⟨fun y _ => ?_, h, by rw [max_eq_right (by linarith)]; ring⟩
  show ownLevel R y ≤ ownLevel R (1 / 2)
  rw [h]; unfold ownLevel
  rcases max_cases y ((R + y) / 2) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
  · nlinarith [sq_nonneg (y - 1)]
  · nlinarith [sq_nonneg (y - 1 / 2)]

end Answering

namespace Example

open Checks.TwoOffices (world)
open HigherMinimum HigherMinimum.Example

noncomputable def Xa (R o : ℝ) : Bool → Fin 5 → ℝ
  | true => ![ownLevel R (1 / 2), max 0 ((R + 1 / 2) / 2), o, o, o]
  | false => ![ownEqual R 1, R / 2, o, o, o]

noncomputable abbrev cA (R o : ℝ) : Contract world := SmallTable.mk (tab (Xa R o))

variable {R o : ℝ}

theorem xa_true (hR : 3 / 4 ≤ R) : Xa R o true = ![R / 2 + 1 / 8, R / 2 + 1 / 4, o, o, o] := by
  obtain ⟨-, h1, h2⟩ := earns_level hR; simp only [Xa, h1, h2]

theorem xa_false : Xa R o false = ![R / 2 + 1 / 2, R / 2, o, o, o] := by simp only [Xa, earns_equal.2]

theorem la (hR : 3 / 4 ≤ R) :
    Laws (cA R o) true false {0, 1} (fun _ => 3) (Xa R o true) (Xa R o false) short o := by
  refine laws ⟨1, by decide, fun j hj => ?_⟩ (fun c hc => ?_) ⟨2, by decide⟩
  · rw [xa_true hR, xa_false]
    fin_cases j <;> first | exact absurd hj (by decide) | norm_num
  · rw [xa_true hR, xa_false]
    fin_cases c <;> first | exact absurd (by decide) hc | norm_num

theorem earnings_answer (hR : 3 / 4 ≤ R) : (∀ l, (cA R o).JustifiedWithin Set.univ l) ∧
    true ∈ OrderOfDecision (cA R o) id {true, false} (fun _ _ => True) (min (R / 2 + 1 / 8) o) ∧
    (false ∈ OrderOfDecision (cA R o) id {true, false} (fun _ _ => True) (min (R / 2 + 1 / 8) o) ↔ o ≤ R / 2) := by
  have L := la (o := o) hR
  have hW : ¬ (cA R o).Superior true false := by
    intro h
    have := ((superior_iff L.gives).1 h).1.mean
    rw [xa_true hR, xa_false, Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at this
    norm_num at this; linarith
  have h0 : ∀ i ∈ ({0, 1} : Finset (Fin 5)), short (Xa R o true i) = 0 ∧ short (Xa R o false i) = 0 := by
    intro i hi
    rw [xa_true hR, xa_false]; unfold short
    fin_cases i <;> first | exact absurd hi (by decide) | (constructor <;> refine max_eq_right ?_ <;> norm_num <;> linarith)
  have hS : ¬ SuperiorP (cA R o) (negS (cA R o) true) (negS (cA R o) false) := by
    intro h
    refine not_sup_of_same (fun i hi _ => ?_) ((superiorP_iff L.suf).1 h)
    rw [(h0 i hi).1, (h0 i hi).2]
  refine ⟨fun l => ⟨Set.mem_univ _, Set.mem_univ _, fun l' _ _ h => ?_⟩, higher_kept L, ?_⟩
  · cases l <;> cases l'
    · exact superior_irrefl _ h
    · exact hW h
    · exact not_superior L h
    · exact superior_irrefl _ h
  · rw [lower_kept_iff_sustainable L (j := 0) (by decide) (fun i hi => ?_) (by rw [xa_true hR]; rfl), and_iff_right hS]
    · rw [xa_false]
      constructor
      · intro h; simpa using h 1 (by decide)
      · intro h i hi
        fin_cases i <;> first | exact absurd hi (by decide) | (norm_num; linarith)
    · rw [xa_true hR]
      fin_cases i <;> first | exact absurd hi (by decide) | norm_num

theorem figures : Xa 2 o false = ![3 / 2, 1, o, o, o] ∧ Xa 2 o true = ![9 / 8, 5 / 4, o, o, o] := by
  rw [xa_true (by norm_num), xa_false]; norm_num

noncomputable def Xb (R o : ℝ) : Bool → Fin 5 → ℝ
  | true => ![max (1 / 2) ((R + 1 / 2) / 2), max 0 ((R + 1 / 2) / 2), ownLevel R (1 / 2), max 0 ((R + 1 / 2) / 2), o]
  | false => ![R / 2 + 1, R / 2, ownEqual R 1, R / 2, o]

noncomputable abbrev cG (R o : ℝ) : Contract world := SmallTable.mk (tab (Xb R o))

theorem bequest_answers (hR : 3 / 4 ≤ R) (l : Bool) : (cG R o).JustifiedWithin Set.univ l := by
  obtain ⟨-, h1, h2⟩ := earns_level hR
  have h3 : max (1 / 2) ((R + 1 / 2) / 2) = R / 2 + 1 / 4 := by rw [max_eq_right (by linarith)]; ring
  have et : Xb R o true = ![R / 2 + 1 / 4, R / 2 + 1 / 4, R / 2 + 1 / 8, R / 2 + 1 / 4, o] := by
    simp only [Xb, h1, h2, h3]
  have ef : Xb R o false = ![R / 2 + 1, R / 2, R / 2 + 1 / 2, R / 2, o] := by simp only [Xb, earns_equal.2]
  have L : Laws (cG R o) true false {0, 1, 2, 3} (fun _ => 3) (Xb R o true) (Xb R o false) short o := by
    refine laws ⟨1, by decide, fun j hj => ?_⟩ (fun c hc => ?_) ⟨4, by decide⟩
    · rw [et, ef]
      fin_cases j <;> first | exact absurd hj (by decide) | norm_num
    · rw [et, ef]
      fin_cases c <;> first | exact absurd (by decide) hc | norm_num
  have hW : ¬ (cG R o).Superior true false := by
    intro h
    have := ((superior_iff L.gives).1 h).1.mean
    rw [et, ef] at this
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at this
    norm_num at this; linarith
  refine ⟨Set.mem_univ _, Set.mem_univ _, fun l' _ _ h => ?_⟩
  cases l <;> cases l'
  · exact superior_irrefl _ h
  · exact hW h
  · exact not_superior L h
  · exact superior_irrefl _ h

end Example

end Lex.AnsweringPositions
