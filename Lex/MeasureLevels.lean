import Lex.PairKept

namespace Lex.MeasureLevels

open Finset Contract FiniteLots MinCascade OrdinalSuffering

section Levels

variable {P Q D H u v : ℝ}

theorem order_sup_iff (hP : 0 < P) (hQ : 0 < Q) (hD : 0 < D) (hH : 0 < H) :
    Sup univ ![P, Q] ![u - D, v] ![u, v - H] ↔
      (P * D ≤ Q * H ∧ P * D ≤ Q * (u - v + H) ∧ D ≤ u - v + H) ∧ ¬ (P = Q ∧ D = H ∧ u = v) := by
  have h := MovePair.move_sup_iff (P := Q) (Q := P) (z := v - H) (h := H) (y := u) (k := D) hQ hP hH hD
  rw [sub_add_cancel] at h
  rw [LevelRange.sup_swap, h, show u - (v - H) = u - v + H by ring]
  refine and_congr_right fun _ => not_congr ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, by linarith⟩, fun ⟨h1, h2, h3⟩ =>
    ⟨h1.symm, h2.symm, by linarith⟩⟩

theorem absence_sup_iff (hP : 0 < P) (hQ : 0 < Q) (hD : 0 < D) (hH : 0 < H) :
    Sup univ ![P, Q] ![u, v - H] ![u - D, v] ↔
      (Q * H ≤ P * D ∧ Q * H ≤ P * (v - u + D) ∧ H ≤ v - u + D) ∧ ¬ (P = Q ∧ D = H ∧ u = v) := by
  have h := MovePair.move_sup_iff (P := P) (Q := Q) (z := u - D) (h := D) (y := v) (k := H) hP hQ hD hH
  rw [sub_add_cancel] at h
  rw [h, show v - (u - D) = v - u + D by ring]
  refine and_congr_right fun _ => not_congr ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by linarith⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by linarith⟩⟩

theorem order_justified (hP : 0 < P) (hQ : 0 < Q) (hD : 0 < D) (hH : 0 < H) (h : v ≤ u - D) :
    ¬ Sup univ ![P, Q] ![u, v - H] ![u - D, v] := fun hs => by
  linarith [((absence_sup_iff hP hQ hD hH).1 hs).1.2.2]

theorem absence_justified (hP : 0 < P) (hQ : 0 < Q) (hD : 0 < D) (hH : 0 < H) (h : u + H ≤ v) :
    ¬ Sup univ ![P, Q] ![u - D, v] ![u, v - H] := fun hs => by
  linarith [((order_sup_iff hP hQ hD hH).1 hs).1.2.2]

noncomputable def added (u D : ℝ) : ℝ := min u 0 - min (u - D) 0

theorem added_pos_iff (hD : 0 < D) : 0 < added u D ↔ u - D < 0 := by
  unfold added
  constructor
  · intro h; by_contra hc; push Not at hc
    rw [min_eq_right hc, min_eq_right (by linarith)] at h; linarith
  · intro h
    rw [min_eq_left h.le]
    rcases min_cases u 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith

theorem added_eq_zero (h : 0 ≤ u - D) (hD : 0 < D) : added u D = 0 := by
  unfold added; rw [min_eq_right h, min_eq_right (by linarith), sub_zero]

theorem not_sup_loss (hP : 0 < P) {a b c : ℝ} (hlt : a < b) : ¬ Sup univ ![P, Q] ![a, c] ![b, c] := fun h => by
  have := h.1.mean
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  nlinarith

theorem spares_iff (hP : 0 < P) (hQ : 0 < Q) (hD : 0 < D) (hH : 0 < H) :
    Sup univ ![P, Q] ![min (u - D) 0, min v 0] ![min u 0, min (v - H) 0] ↔ v - H < 0 ∧ (0 ≤ u - D ∨
      ((P * added u D ≤ Q * added v H ∧ P * added u D ≤ Q * (min u 0 - min (v - H) 0) ∧ added u D ≤ min u 0 - min (v - H) 0) ∧
        ¬ (P = Q ∧ added u D = added v H ∧ min u 0 = min v 0))) := by
  rcases le_or_gt 0 (v - H) with hv | hv
  ·
    refine iff_of_false ?_ fun h => absurd h.1 (not_lt.2 hv)
    rw [min_eq_right hv, min_eq_right (by linarith : (0 : ℝ) ≤ v)]
    rcases le_or_gt 0 (u - D) with hu | hu
    · rw [min_eq_right hu, min_eq_right (by linarith : (0 : ℝ) ≤ u)]; exact not_sup_self
    · exact not_sup_loss hP (by have := (added_pos_iff hD).2 hu; unfold added at this; linarith)
  have hh : 0 < added v H := (added_pos_iff hH).2 hv
  rcases le_or_gt 0 (u - D) with hu | hu
  · refine iff_of_true ?_ ⟨hv, Or.inl hu⟩
    rw [min_eq_right hu, min_eq_right (by linarith : (0 : ℝ) ≤ u)]
    unfold added at hh
    refine sup_of_le (j := 1) (fun i _ => ?_) (fun i _ => ?_) (mem_univ _) (show (0 : ℝ) < ![P, Q] 1 from hQ)
      (by show min (v - H) 0 < min v 0; linarith)
    · fin_cases i
      exacts [hP.le, hQ.le]
    · fin_cases i
      · exact le_rfl
      · show min (v - H) 0 ≤ min v 0; linarith
  · have hd : 0 < added u D := (added_pos_iff hD).2 hu
    have h := order_sup_iff (P := P) (Q := Q) (u := min u 0) (v := min v 0) hP hQ hd hh
    have e1 : min u 0 - added u D = min (u - D) 0 := by unfold added; ring
    have e2 : min v 0 - added v H = min (v - H) 0 := by unfold added; ring
    have e3 : min u 0 - min v 0 + added v H = min u 0 - min (v - H) 0 := by unfold added; ring
    rw [e1, e2, e3] at h
    rw [h]
    exact ⟨fun h' => ⟨hv, Or.inr h'⟩, fun h' => h'.2.resolve_left (not_le.2 hu)⟩

theorem causes_iff (hP : 0 < P) (hQ : 0 < Q) (hD : 0 < D) (hH : 0 < H) :
    Sup univ ![P, Q] ![min u 0, min (v - H) 0] ![min (u - D) 0, min v 0] ↔ u - D < 0 ∧ (0 ≤ v - H ∨
      ((Q * added v H ≤ P * added u D ∧ Q * added v H ≤ P * (min v 0 - min (u - D) 0) ∧ added v H ≤ min v 0 - min (u - D) 0) ∧
        ¬ (Q = P ∧ added v H = added u D ∧ min v 0 = min u 0))) := by
  rw [LevelRange.sup_swap]; exact spares_iff hQ hP hH hD

end Levels

section Order

variable {W : World} {C : Contract W} {compt : C.State → W.Being → Prop} {m n : C.Law} {P Q D H u v o t : ℝ}

theorem tests_of {Sm Sn Fm Fn : Prop} {x y : ℝ} (hx : Sm → ¬ Sn) (hF : Fn) :
    (¬ (((¬ Sn → ¬ Sm) ∧ (Fm → Fn) ∧ (y ≤ x → x ≤ y)) ∧ ((¬ Sm ∧ ¬ ¬ Sn) ∨ (Fn ∧ ¬ Fm) ∨ (x ≤ y ∧ ¬ y ≤ x))) ↔
      Sm ∨ y < x ∨ (y = x ∧ Fm ∧ ¬ Sn)) ∧
    (¬ (((¬ Sm → ¬ Sn) ∧ (Fn → Fm) ∧ (x ≤ y → y ≤ x)) ∧ ((¬ Sn ∧ ¬ ¬ Sm) ∨ (Fm ∧ ¬ Fn) ∨ (y ≤ x ∧ ¬ x ≤ y))) ↔
      Sn ∨ ¬ Fm ∨ x < y ∨ (y = x ∧ ¬ Sm)) := by
  have key : ∀ A B E : Prop, (E ↔ A ∧ B) → (A ∨ B) →
      (¬ (((¬ Sn → ¬ Sm) ∧ (Fm → Fn) ∧ (A → B)) ∧ ((¬ Sm ∧ ¬ ¬ Sn) ∨ (Fn ∧ ¬ Fm) ∨ (B ∧ ¬ A))) ↔ Sm ∨ ¬ B ∨ (E ∧ Fm ∧ ¬ Sn)) ∧
      (¬ (((¬ Sm → ¬ Sn) ∧ (Fn → Fm) ∧ (B → A)) ∧ ((¬ Sn ∧ ¬ ¬ Sm) ∨ (Fm ∧ ¬ Fn) ∨ (A ∧ ¬ B))) ↔ Sn ∨ ¬ Fm ∨ ¬ A ∨ (E ∧ ¬ Sm)) := by
    intro A B E hE hAB
    rw [hE]
    by_cases a : A <;> by_cases b : B <;> by_cases c : Sm <;> by_cases d : Sn <;> by_cases e : Fm <;> simp_all
  simp only [← not_le]
  exact key (y ≤ x) (x ≤ y) (y = x) ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩ (le_total y x)

theorem tests_short {Sm Sn Fm Fn Lm Ln : Prop} (hx : Sm → ¬ Sn) (hF : Fn) (h1 : ¬ Lm) (h2 : ¬ Ln) :
    (¬ (((¬ Sn → ¬ Sm) ∧ (Fm → Fn) ∧ (Lm → Ln)) ∧ ((¬ Sm ∧ ¬ ¬ Sn) ∨ (Fn ∧ ¬ Fm) ∨ (Ln ∧ ¬ Lm))) ↔ Sm ∨ (Fm ∧ ¬ Sn)) ∧
    (¬ (((¬ Sm → ¬ Sn) ∧ (Fn → Fm) ∧ (Ln → Lm)) ∧ ((¬ Sn ∧ ¬ ¬ Sm) ∨ (Fm ∧ ¬ Fn) ∨ (Lm ∧ ¬ Ln))) ↔ ¬ Fm ∨ ¬ Sm) := by
  by_cases c : Sm <;> by_cases d : Sn <;> by_cases e : Fm <;> simp_all

noncomputable def under (u v D o : ℝ) : ℝ := min (min (u - D) v) o
noncomputable def without (u v H o : ℝ) : ℝ := min (min u (v - H)) o

structure Levels (C : Contract W) (compt : C.State → W.Being → Prop) (m n : C.Law) (P Q D H u v o t : ℝ) : Prop where
  hP : 0 < P
  hQ : 0 < Q
  hD : 0 < D
  hH : 0 < H
  gives : OnLots C (C.welfare m) (C.welfare n) univ ![P, Q] ![u - D, v] ![u, v - H]
  suffers : OnLots C (negS C m) (negS C n) univ ![P, Q] ![min (u - D) 0, min v 0] ![min u 0, min (v - H) 0]
  floorM : Floor C t m ↔ t ≤ under u v D o
  floorN : Floor C t n ↔ t ≤ without u v H o
  rights : RightsTest C m ↔ RightsTest C n
  freeN : FreedomTest C compt n

variable (M : Levels C compt m n P Q D H u v o t)
include M

theorem Levels.justified_iff (hm : m ∈ C.feasible) (hn : n ∈ C.feasible) :
    (C.JustifiedWithin {m, n} m ↔ ¬ Sup univ ![P, Q] ![u, v - H] ![u - D, v]) ∧
      (C.JustifiedWithin {m, n} n ↔ ¬ Sup univ ![P, Q] ![u - D, v] ![u, v - H]) := by
  refine ⟨(FiniteLots.within_pair hm hn).trans (not_congr (superior_iff M.gives.symm)), ?_⟩
  rw [Set.pair_comm]
  exact (FiniteLots.within_pair hn hm).trans (not_congr (superior_iff M.gives))

theorem Levels.kept_core (h1 : ¬ Weak univ ![P, Q] ![u - D, v] ![u, v - H]) (h2 : ¬ Weak univ ![P, Q] ![u, v - H] ![u - D, v]) :
    letI Sm := Sup univ ![P, Q] ![min (u - D) 0, min v 0] ![min u 0, min (v - H) 0]
    letI Sn := Sup univ ![P, Q] ![min u 0, min (v - H) 0] ![min (u - D) 0, min v 0]
    (Sm → ¬ Sn) ∧
    (m ∈ OrderOfDecision C id {m, n} compt t ↔ ¬ (((¬ Sn → ¬ Sm) ∧ (FreedomTest C compt m → FreedomTest C compt n) ∧
      (Floor C t m → Floor C t n)) ∧ ((¬ Sm ∧ ¬ ¬ Sn) ∨ (FreedomTest C compt n ∧ ¬ FreedomTest C compt m) ∨
        (Floor C t n ∧ ¬ Floor C t m)))) ∧
    (n ∈ OrderOfDecision C id {m, n} compt t ↔ ¬ (((¬ Sm → ¬ Sn) ∧ (FreedomTest C compt n → FreedomTest C compt m) ∧
      (Floor C t n → Floor C t m)) ∧ ((¬ Sn ∧ ¬ ¬ Sm) ∨ (FreedomTest C compt m ∧ ¬ FreedomTest C compt n) ∨
        (Floor C t m ∧ ¬ Floor C t n)))) := by
  have w1 : ¬ PrefersP C (C.welfare m) (C.welfare n) := fun h => h1 ((prefersP_iff M.gives).1 h)
  have w2 : ¬ PrefersP C (C.welfare n) (C.welfare m) := fun h => h2 ((prefersP_iff M.gives.symm).1 h)
  have s1 := superiorP_iff M.suffers
  have s2 := superiorP_iff M.suffers.symm

  have t1 : SufferingTest C id {m, n} m ↔ ¬ SuperiorP C (negS C n) (negS C m) :=
    ⟨fun h hs => (by rw [Set.pair_comm]; exact suff_fail_sup hs w1 : ¬ SufferingTest C id {m, n} m) h, fun h => by
      by_cases hs : SuperiorP C (negS C m) (negS C n)
      · exact suff_pass_pref hs.1
      · exact (suff_both_of_neither hs h).1⟩
  have t2 : SufferingTest C id {m, n} n ↔ ¬ SuperiorP C (negS C m) (negS C n) :=
    ⟨fun h hs => suff_fail_sup hs w2 h, fun h => by
      by_cases hs : SuperiorP C (negS C n) (negS C m)
      · rw [Set.pair_comm]; exact suff_pass_pref hs.1
      · exact (suff_both_of_neither h hs).2⟩
  have hx : SuperiorP C (negS C m) (negS C n) → ¬ SuperiorP C (negS C n) (negS C m) := CrossingLottery.superiorP_asymm
  rw [PairKept.kept_left M.rights, PairKept.kept_right M.rights, t1, t2, ← s1, ← s2]
  exact ⟨hx, Iff.rfl, Iff.rfl⟩

theorem Levels.kept_iff (best : t = max (under u v D o) (without u v H o)) (h1 : ¬ Weak univ ![P, Q] ![u - D, v] ![u, v - H]) (h2 : ¬ Weak univ ![P, Q] ![u, v - H] ![u - D, v]) :
    (m ∈ OrderOfDecision C id {m, n} compt t ↔
      Sup univ ![P, Q] ![min (u - D) 0, min v 0] ![min u 0, min (v - H) 0] ∨ without u v H o < under u v D o ∨
        (without u v H o = under u v D o ∧ FreedomTest C compt m ∧
          ¬ Sup univ ![P, Q] ![min u 0, min (v - H) 0] ![min (u - D) 0, min v 0])) ∧
    (n ∈ OrderOfDecision C id {m, n} compt t ↔
      Sup univ ![P, Q] ![min u 0, min (v - H) 0] ![min (u - D) 0, min v 0] ∨ ¬ FreedomTest C compt m ∨
        under u v D o < without u v H o ∨ (without u v H o = under u v D o ∧
          ¬ Sup univ ![P, Q] ![min (u - D) 0, min v 0] ![min u 0, min (v - H) 0])) := by
  have f1 : Floor C t m ↔ without u v H o ≤ under u v D o := by rw [M.floorM, best]; simp
  have f2 : Floor C t n ↔ under u v D o ≤ without u v H o := by rw [M.floorN, best]; simp
  obtain ⟨hx, k1, k2⟩ := M.kept_core h1 h2
  rw [k1, k2, f1, f2]
  exact tests_of hx M.freeN

theorem Levels.kept_iff_short (above : max (under u v D o) (without u v H o) < t)
    (h1 : ¬ Weak univ ![P, Q] ![u - D, v] ![u, v - H]) (h2 : ¬ Weak univ ![P, Q] ![u, v - H] ![u - D, v]) :
    (m ∈ OrderOfDecision C id {m, n} compt t ↔
      Sup univ ![P, Q] ![min (u - D) 0, min v 0] ![min u 0, min (v - H) 0] ∨ (FreedomTest C compt m ∧
        ¬ Sup univ ![P, Q] ![min u 0, min (v - H) 0] ![min (u - D) 0, min v 0])) ∧
    (n ∈ OrderOfDecision C id {m, n} compt t ↔
      ¬ FreedomTest C compt m ∨ ¬ Sup univ ![P, Q] ![min (u - D) 0, min v 0] ![min u 0, min (v - H) 0]) := by
  have f1 : ¬ Floor C t m := by rw [M.floorM, not_le]; exact (le_max_left _ _).trans_lt above
  have f2 : ¬ Floor C t n := by rw [M.floorN, not_le]; exact (le_max_right _ _).trans_lt above
  obtain ⟨hx, k1, k2⟩ := M.kept_core h1 h2
  rw [k1, k2]
  exact tests_short hx M.freeN f1 f2

end Order

namespace Example

open Checks.TwoOffices (world)

noncomputable def tab (v : ℝ) (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l ∧ s ≠ 0 then 3 else 5) else if b = 1 then (if ¬ l ∧ s = 0 then v - 3 else v) else 5

noncomputable abbrev cM (v : ℝ) : Contract world := SmallTable.mk (tab v)

theorem lots (v : ℝ) (f : ℝ → ℝ) : OnLots (cM v) (fun s b => f ((cM v).welfare true s b)) (fun s b => f ((cM v).welfare false s b))
    univ ![2, 1] ![f (5 - 2), f v] ![f 5, f (v - 3)] := by
  refine ⟨fun _ => 1, fun _ φ => φ (f 5) + 2 * φ (f v) + 9 * φ (f 5), Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ => ⟨?_, ?_⟩⟩⟩
  · rw [SmallTable.valueP_eq]
    simp only [Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    show _ = _
    norm_num [cM, SmallTable.mk, tab]
    ring
  · rw [SmallTable.valueP_eq]
    simp only [Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [cM, SmallTable.mk, tab]
    ring

theorem levels (compt : Fin 3 → Fin 5 → Prop) : Levels (cM 5) compt true false 2 1 2 3 5 5 5 3 where
  hP := two_pos
  hQ := one_pos
  hD := two_pos
  hH := three_pos
  gives := lots 5 id
  suffers := by rw [SmallTable.negS_eq, SmallTable.negS_eq]; exact lots 5 (min · 0)
  floorM := iff_of_true (fun s b => by show 3 ≤ tab 5 true s b; unfold tab; split_ifs <;> first | (norm_num; done) | simp_all)
    (by norm_num [under])
  floorN := iff_of_false (fun h => by have := h 0 1; norm_num [SmallTable.mk, tab] at this) (by norm_num [without])
  rights := iff_of_true (SmallTable.rights _) (SmallTable.rights _)
  freeN := freedomTest_of_free _ fun _ _ => trivial

theorem level (compt : Fin 3 → Fin 5 → Prop) : OrderOfDecision (cM 5) id {true, false} compt 3 = {true} := by
  have M := levels compt
  have h1 : ¬ Weak univ ![2, 1] ![(5 : ℝ) - 2, 5] ![5, 5 - 3] := fun h => by
    have := h.mean; norm_num [Fin.sum_univ_two] at this
  have h2 : ¬ Weak univ ![2, 1] ![(5 : ℝ), 5 - 3] ![5 - 2, 5] := fun h => by
    have := weak_iff_caps.1 h 3; norm_num [Fin.sum_univ_two] at this
  have K := M.kept_iff (by norm_num [under, without]) h1 h2
  ext l
  cases l
  · refine iff_of_false (fun h => ?_) (by simp)
    rcases K.2.1 h with h | h | h | h
    · exact absurd ((causes_iff two_pos one_pos two_pos three_pos).1 h).1 (by norm_num)
    · exact h (freedomTest_of_free _ fun _ _ => trivial)
    · norm_num [under, without] at h
    · norm_num [under, without] at h
  · exact iff_of_true (K.1.2 (Or.inr (Or.inl (by norm_num [under, without])))) rfl

theorem apart : (cM 6).Justified false ∧ ¬ (cM 6).Justified true := by
  have h := (absence_sup_iff (P := 2) (Q := 1) (D := 2) (H := 3) (u := 5) (v := 6) two_pos one_pos two_pos three_pos).2 (by norm_num)
  have hs := (superior_iff (lots 6 id).symm).2 h
  refine ⟨⟨Set.mem_univ _, fun l _ h' => ?_⟩, fun hj => hj.2 false (Set.mem_univ _) hs⟩
  cases l
  · exact superior_irrefl _ h'
  · exact absurd ((superior_iff (lots 6 id).symm).1 hs) ((superior_iff (lots 6 id)).1 h').not_symm

end Example

end Lex.MeasureLevels
