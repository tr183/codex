import Lex.ConvictionRules

namespace Lex.OneStandard

open Finset Contract FiniteLots ConvictionRules MinCascade

variable {κ : Type*} [DecidableEq κ] {E A B : Finset κ} {n v : κ → ℝ} {a S H σ η : ℝ}

def levels (a S H : ℝ) (A : Finset κ) : κ ⊕ κ → ℝ :=
  Sum.elim (fun x => if x ∈ A then a - S else a) (fun x => if x ∈ A then a else a - H)

def onRecord (n v : κ → ℝ) (a S H : ℝ) (A : Finset κ) (φ : ℝ → ℝ) (x : κ) : ℝ :=
  if x ∈ A then n x * φ (a - S) + v x * φ a else n x * φ a + v x * φ (a - H)

theorem sum_records (φ : ℝ → ℝ) :
    ∑ i ∈ E.disjSum E, Sum.elim n v i * φ (levels a S H A i) = ∑ x ∈ E, onRecord n v a S H A φ x := by
  rw [sum_disjSum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [levels, onRecord, Sum.elim_inl, Sum.elim_inr]
  split_ifs <;> rfl

theorem sum_min (k : ℝ) : ∑ i ∈ E.disjSum E, Sum.elim n v i * min (levels a S H A i) k =
    ∑ x ∈ E, onRecord n v a S H A (fun t => min t k) x := sum_records fun t => min t k

def Beats (E : Finset κ) (n v : κ → ℝ) (a S H : ℝ) (B A : Finset κ) : Prop :=
  Sup (E.disjSum E) (Sum.elim n v) (levels a S H B) (levels a S H A)

def left (E : Finset κ) (n v : κ → ℝ) (a S H : ℝ) : Set (Finset κ) := {A | A ⊆ E ∧ ∀ B ⊆ E, ¬ Beats E n v a S H B A}

noncomputable def best (E : Finset κ) (n v : κ → ℝ) (S H : ℝ) : Finset κ := by
  classical exact {x ∈ E | n x * S < v x * H}

omit [DecidableEq κ] in
theorem mem_best {x : κ} : x ∈ best E n v S H ↔ x ∈ E ∧ n x * S < v x * H := by
  unfold best; exact mem_filter

omit [DecidableEq κ] in
theorem best_subset : best E n v S H ⊆ E := fun _ hx => (mem_best.1 hx).1

theorem stricter_beaten (hS : 0 ≤ S) (hSH : S ≤ H) (hv : ∀ x ∈ E, 0 ≤ v x) {x : κ} (hx : x ∈ E) (hA : x ∉ A)
    (falls : n x * S < v x * H) : Beats E n v a S H (insert x A) A := by
  have same : ∀ φ : ℝ → ℝ, ∀ y, y ≠ x → onRecord n v a S H (insert x A) φ y = onRecord n v a S H A φ y := fun φ y hy => by
    simp only [onRecord, mem_insert, hy, false_or]
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [sum_records, sum_records]
    refine sum_le_sum fun y _ => ?_
    by_cases hy : y = x
    · subst hy
      simp only [onRecord, mem_insert_self, ite_true, ite_eq_right hA]
      linarith [(convict_iff (a := a) hS hSH (hv y hx)).2 falls.le φ hφ]
    · exact (same φ y hy).ge
  · rw [sum_records, sum_records]
    refine sum_lt_sum (fun y _ => ?_) ⟨x, hx, ?_⟩
    · by_cases hy : y = x
      · subst hy
        simp only [onRecord, mem_insert_self, ite_true, ite_eq_right hA, id]
        linarith
      · exact (same id y hy).ge
    · simp only [onRecord, mem_insert_self, ite_true, ite_eq_right hA, id]
      linarith

theorem left_includes (hS : 0 ≤ S) (hSH : S ≤ H) (hv : ∀ x ∈ E, 0 ≤ v x) (hA : A ∈ left E n v a S H) :
    best E n v S H ⊆ A := fun x hx => by
  by_contra h
  obtain ⟨hE, falls⟩ := mem_best.1 hx
  exact hA.2 _ (insert_subset hE hA.1) (stricter_beaten hS hSH hv hE h falls)

theorem best_left (noTie : ∀ x ∈ E, n x * S ≠ v x * H) : best E n v S H ∈ left E n v a S H := by
  refine ⟨best_subset, fun B hB h => ?_⟩
  by_cases e : B = best E n v S H
  · obtain ⟨φ, -, hlt⟩ := h.2
    rw [e] at hlt
    exact lt_irrefl _ hlt
  · have key := h.1 id chooser_id
    rw [sum_records, sum_records] at key
    have each : ∀ x ∈ E, onRecord n v a S H B id x ≤ onRecord n v a S H (best E n v S H) id x ∧
        ((x ∈ B ↔ x ∉ best E n v S H) → onRecord n v a S H B id x < onRecord n v a S H (best E n v S H) id x) := fun x hx => by
      by_cases hb : x ∈ best E n v S H
      · have := (mem_best.1 hb).2
        by_cases hx' : x ∈ B
        · simp only [onRecord, le_refl, hb, hx', not_true, iff_false, IsEmpty.forall_iff, true_and]
        · simp only [onRecord, ite_eq_right hx', ite_eq_left hb, id]
          exact ⟨by linarith, fun _ => by linarith⟩
      · have : v x * H < n x * S := lt_of_le_of_ne (not_lt.1 fun h => hb (mem_best.2 ⟨hx, h⟩)) (Ne.symm (noTie x hx))
        by_cases hx' : x ∈ B
        · simp only [onRecord, ite_eq_left hx', ite_eq_right hb, id]
          exact ⟨by linarith, fun _ => by linarith⟩
        · simp only [onRecord, le_refl, hb, hx', not_false_eq_true, iff_true, IsEmpty.forall_iff, true_and]
    obtain ⟨x, hx, hd⟩ : ∃ x ∈ E, (x ∈ B ↔ x ∉ best E n v S H) := by
      by_contra hno
      push Not at hno
      refine e (Finset.ext fun x => ?_)
      by_cases hx : x ∈ E
      · have := hno x hx
        tauto
      · exact ⟨fun h => absurd (hB h) hx, fun h => absurd (best_subset h) hx⟩
    exact absurd key (not_le.2 (sum_lt_sum (fun y hy => (each y hy).1) ⟨x, hx, (each x hx).2 hd⟩))

theorem all_left (hS : 0 ≤ S) (hSH : S < H) (hv : ∀ x ∈ E, 0 < v x) : E ∈ left E n v a S H := by
  refine ⟨Subset.refl _, fun B hB h => ?_⟩
  by_cases e : B = E
  · obtain ⟨φ, -, hlt⟩ := h.2
    rw [e] at hlt
    exact lt_irrefl _ hlt
  · obtain ⟨x, hx, hxB⟩ := not_subset.1 fun h' => e (Subset.antisymm hB h')
    have key := h.1 _ (chooser_min (a - S))
    rw [sum_min, sum_min] at key
    refine absurd key (not_le.2 (sum_lt_sum (fun y hy => ?_) ⟨x, hx, ?_⟩))
    · simp only [onRecord, ite_eq_left hy, min_self, min_eq_right (by linarith : a - S ≤ a)]
      split_ifs
      · exact le_rfl
      · linarith [mul_le_mul_of_nonneg_left (min_le_right (a - H) (a - S)) (hv y hy).le]
    · simp only [onRecord, ite_eq_left hx, ite_eq_right hxB, min_self, min_eq_right (by linarith : a - S ≤ a),
        min_eq_left (by linarith : a - H ≤ a - S)]
      linarith [mul_lt_mul_of_pos_left (by linarith : a - H < a - S) (hv x hx)]

def Suffers (E : Finset κ) (n v : κ → ℝ) (a S H σ η : ℝ) (A : Finset κ) : Prop :=
  ∀ B ∈ left E n v a S H, Beats E n v 0 σ η B A → Weak (E.disjSum E) (Sum.elim n v) (levels a S H A) (levels a S H B)

def Frees (n v : κ → ℝ) (S H : ℝ) (A : Finset κ) : Prop := ∀ x ∈ A, n x * S < v x * H

omit [DecidableEq κ] in
theorem best_frees : Frees n v S H (best E n v S H) := fun _ hx => (mem_best.1 hx).2

theorem frees_iff (hS : 0 ≤ S) (hSH : S ≤ H) (hv : ∀ x ∈ E, 0 ≤ v x) (hA : A ∈ left E n v a S H) :
    Frees n v S H A ↔ A = best E n v S H :=
  ⟨fun h => Subset.antisymm (fun x hx => mem_best.2 ⟨hA.1 hx, h x hx⟩) (left_includes hS hSH hv hA), fun h => h ▸ best_frees⟩

variable {Rights Fl : Finset κ → Prop}

theorem best_kept (hS : 0 ≤ S) (hSH : S ≤ H) (hv : ∀ x ∈ E, 0 ≤ v x) (noTie : ∀ x ∈ E, n x * S ≠ v x * H) :
    best E n v S H ∈ undom [Suffers E n v a S H σ η, Frees n v S H, Rights, Fl] (left E n v a S H) := by
  refine ⟨best_left noTie, fun A hA h => ?_⟩
  have hF : Frees n v S H A := h.1 (Frees n v S H) (by simp) best_frees
  rw [(frees_iff hS hSH hv hA).1 hF] at h
  obtain ⟨P, -, h1, h2⟩ := h.2
  exact h2 h1

theorem best_alone (hS : 0 ≤ S) (hSH : S ≤ H) (hv : ∀ x ∈ E, 0 ≤ v x) (noTie : ∀ x ∈ E, n x * S ≠ v x * H)
    (noTie' : ∀ x ∈ E, n x * σ ≠ v x * η) (alike : ∀ x ∈ E, (n x * σ < v x * η ↔ n x * S < v x * H))
    (rights : ∀ A ∈ left E n v a S H, ∀ B ∈ left E n v a S H, Rights A → Rights B)
    (floor : ∀ A ∈ left E n v a S H, ∀ B ∈ left E n v a S H, Fl A → Fl B) :
    undom [Suffers E n v a S H σ η, Frees n v S H, Rights, Fl] (left E n v a S H) = {best E n v S H} := by
  have hb := best_left (a := a) noTie
  have e : best E n v σ η = best E n v S H := Finset.ext fun x => by
    rw [mem_best, mem_best]
    exact ⟨fun h => ⟨h.1, (alike x h.1).1 h.2⟩, fun h => ⟨h.1, (alike x h.1).2 h.2⟩⟩
  have hs : Suffers E n v a S H σ η (best E n v S H) := fun B hB h =>
    absurd h ((e ▸ best_left (a := 0) noTie').2 B hB.1)
  refine Set.eq_singleton_iff_unique_mem.2 ⟨best_kept hS hSH hv noTie, fun A hA => ?_⟩
  by_contra hne
  refine hA.2 _ hb ⟨fun P hP hPA => ?_, Frees n v S H, by simp, best_frees, fun h => hne ((frees_iff hS hSH hv hA.1).1 h)⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact hs
  · exact best_frees
  · exact rights A hA.1 _ hb hPA
  · exact floor A hA.1 _ hb hPA

theorem both_kept (hS : 0 ≤ S) (hSH : S < H) (hη : 0 < η) (hv : ∀ x ∈ E, 0 < v x) (noTie : ∀ x ∈ E, n x * S ≠ v x * H) :
    best E n v S H ∈ undom [Suffers E n v a S H 0 η, Frees n v S H, Rights, Fl] (left E n v a S H) ∧
      E ∈ undom [Suffers E n v a S H 0 η, Frees n v S H, Rights, Fl] (left E n v a S H) := by
  refine ⟨best_kept hS hSH.le (fun x hx => (hv x hx).le) noTie, all_left hS hSH hv, fun A hA h => ?_⟩
  have passes : Suffers E n v a S H 0 η E := fun B hB h' => absurd h' ((all_left (a := 0) le_rfl hη hv).2 B hB.1)
  have hA' : Suffers E n v a S H 0 η A := h.1 (Suffers E n v a S H 0 η) (by simp) passes
  obtain ⟨x, hx, hxA⟩ | hsub := em (∃ x ∈ E, x ∉ A)
  · have better : Beats E n v 0 0 η E A := by
      have each : ∀ φ, Chooser φ → ∀ y ∈ E, onRecord n v 0 0 η A φ y ≤ onRecord n v 0 0 η E φ y := fun φ hφ y hy => by
        simp only [onRecord, ite_eq_left hy, sub_zero]
        split_ifs
        · exact le_rfl
        · linarith [mul_le_mul_of_nonneg_left (hφ.1 (by linarith : 0 - η ≤ 0)) (hv y hy).le]
      refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
      · rw [sum_records, sum_records]; exact sum_le_sum (each φ hφ)
      · rw [sum_records, sum_records]
        refine sum_lt_sum (each id chooser_id) ⟨x, hx, ?_⟩
        simp only [onRecord, ite_eq_left hx, ite_eq_right hxA, id]
        linarith [mul_pos (hv x hx) hη]
    refine (all_left (a := a) hS hSH hv).2 A hA.1 ⟨hA' E (all_left hS hSH hv) better, ?_⟩
    by_contra hno
    push Not at hno
    have weakE : Weak (E.disjSum E) (Sum.elim n v) (levels a S H E) (levels a S H A) := hno
    have key := hA' E (all_left hS hSH hv) better _ (chooser_min (a - S))
    rw [sum_min, sum_min] at key
    refine absurd key (not_le.2 (sum_lt_sum (fun y hy => ?_) ⟨x, hx, ?_⟩))
    · simp only [onRecord, ite_eq_left hy, min_self, min_eq_right (by linarith : a - S ≤ a)]
      split_ifs
      · exact le_rfl
      · linarith [mul_le_mul_of_nonneg_left (min_le_right (a - H) (a - S)) (hv y hy).le]
    · simp only [onRecord, ite_eq_left hx, ite_eq_right hxA, min_self, min_eq_right (by linarith : a - S ≤ a),
        min_eq_left (by linarith : a - H ≤ a - S)]
      linarith [mul_lt_mul_of_pos_left (by linarith : a - H < a - S) (hv x hx)]
  · have e : A = E := Subset.antisymm hA.1 fun x hx => by
      by_contra h'
      exact hsub ⟨x, hx, h'⟩
    rw [e] at h
    obtain ⟨P, -, h1, h2⟩ := h.2
    exact h2 h1

theorem left_iff {W : World} {C : Contract W} {law : Finset κ → C.Law}
    (hL : ∀ B A, OnLots C (C.welfare (law B)) (C.welfare (law A)) (E.disjSum E) (Sum.elim n v) (levels a S H B) (levels a S H A))
    (feas : ∀ A ⊆ E, law A ∈ C.feasible) (hA : A ⊆ E) :
    C.JustifiedWithin (law '' {A | A ⊆ E}) (law A) ↔ A ∈ left E n v a S H := by
  constructor
  · exact fun h => ⟨hA, fun B hB hb => h.2.2 _ (feas B hB) ⟨B, hB, rfl⟩ ((superior_iff (hL B A)).2 hb)⟩
  · intro h
    refine ⟨feas A hA, ⟨A, hA, rfl⟩, ?_⟩
    rintro _ - ⟨B, hB, rfl⟩ hsup
    exact h.2 B hB ((superior_iff (hL B A)).1 hsup)

theorem example_best : best (univ : Finset (Fin 2)) ![1, 3] ![2, 1] 1 2 = {0} := by
  ext x
  rw [mem_best]
  fin_cases x <;> simp <;> norm_num

example : undom [Suffers (univ : Finset (Fin 2)) ![1, 3] ![2, 1] 5 1 2 1 2, Frees ![1, 3] ![2, 1] 1 2, fun _ => True, fun _ => True]
    (left univ ![1, 3] ![2, 1] 5 1 2) = {{0}} := by
  rw [best_alone (by norm_num) (by norm_num) (fun x _ => by fin_cases x <;> norm_num) (fun x _ => by fin_cases x <;> norm_num)
    (fun x _ => by fin_cases x <;> norm_num) (fun _ _ => Iff.rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h), example_best]

example : (univ : Finset (Fin 2)) ∈ undom [Suffers (univ : Finset (Fin 2)) ![1, 3] ![2, 1] 5 1 2 0 2, Frees ![1, 3] ![2, 1] 1 2, fun _ => True,
    fun _ => True] (left univ ![1, 3] ![2, 1] 5 1 2) :=
  (both_kept (by norm_num) (by norm_num) (by norm_num) (fun x _ => by fin_cases x <;> norm_num) (fun x _ => by fin_cases x <;> norm_num)).2

def exStandard (A : Finset (Fin 1)) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 ∧ s = 0 then (if 0 ∈ A then 5 - 1 else 5) else if b = 1 ∧ s ≠ 2 then (if 0 ∈ A then 5 else 5 - 2) else 5

example : (SmallTable.mk exStandard).JustifiedWithin ((fun A : Finset (Fin 1) => A) '' {A | A ⊆ univ}) (univ : Finset (Fin 1)) := by
  have hL : ∀ B A : Finset (Fin 1), OnLots (SmallTable.mk exStandard) ((SmallTable.mk exStandard).welfare B)
      ((SmallTable.mk exStandard).welfare A) ((univ : Finset (Fin 1)).disjSum univ) (Sum.elim (fun _ => (1 : ℝ)) fun _ => 2)
      (levels 5 1 2 B) (levels 5 1 2 A) := fun B A => by
    refine ⟨fun _ => 1, fun _ φ => 12 * φ 5, Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ => ?_⟩⟩
    rw [SmallTable.valueP_eq, SmallTable.valueP_eq, sum_records, sum_records]
    show ∑ s : Fin 3, ∑ b : Fin 5, φ (exStandard B s b) = _ ∧ ∑ s : Fin 3, ∑ b : Fin 5, φ (exStandard A s b) = _
    constructor
    · by_cases h : (0 : Fin 1) ∈ B <;> simp [Fin.sum_univ_succ, exStandard, onRecord, h] <;> ring
    · by_cases h : (0 : Fin 1) ∈ A <;> simp [Fin.sum_univ_succ, exStandard, onRecord, h] <;> ring
  exact (left_iff (C := SmallTable.mk exStandard) (law := fun A => A) hL (fun _ _ => Set.mem_univ _) (Subset.refl _)).2
    (all_left (by norm_num) (by norm_num) fun _ _ => by norm_num)

end Lex.OneStandard
