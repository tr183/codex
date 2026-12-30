import Mathlib.Data.List.MinMax
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Lattice.Nat

namespace Lex.OneOrder

variable {ι : Type*} {n : ℕ}

def take (u : Fin n → ℕ) (c : Fin n → ℕ) : Option (Fin n) := ((List.finRange n).filter fun g => 0 < c g).argmax u

def rank (u : Fin n → ℕ) : Option (Fin n) → ℕ
  | none => 0
  | some g => u g + 1

def drop (c : Fin n → ℕ) : Option (Fin n) → Fin n → ℕ
  | none => c
  | some g => Function.update c g (c g - 1)

def add (c : Fin n → ℕ) : Option (Fin n) → Fin n → ℕ
  | none => c
  | some g => Function.update c g (c g + 1)

def run (u : ι → Fin n → ℕ) : List ι → (Fin n → ℕ) → List (Option (Fin n))
  | [], _ => []
  | i :: l, c => take (u i) c :: run u l (drop c (take (u i) c))

def pass (u : ι → Fin n → ℕ) : List ι → Option (Fin n) → List (Option (Fin n)) → List (Option (Fin n))
  | i :: l, f, a :: m => if rank (u i) a < rank (u i) f then f :: pass u l a m else a :: pass u l f m
  | _, _, m => m

theorem mem_take {u c : Fin n → ℕ} {g : Fin n} (h : take u c = some g) : 0 < c g ∧ ∀ g', 0 < c g' → u g' ≤ u g := by
  have hg : g ∈ ((List.finRange n).filter fun g => 0 < c g).argmax u := h
  refine ⟨by simpa using (List.mem_filter.1 (List.argmax_mem hg)).2, fun g' hg' => ?_⟩
  exact List.le_of_mem_argmax (List.mem_filter.2 ⟨List.mem_finRange g', by simpa using hg'⟩) hg

theorem take_none {u c : Fin n → ℕ} (h : take u c = none) (g : Fin n) : c g = 0 := by
  have := List.argmax_eq_none.1 h
  by_contra hg
  have hm : g ∈ (List.finRange n).filter fun g => 0 < c g :=
    List.mem_filter.2 ⟨List.mem_finRange g, by simpa using Nat.pos_of_ne_zero hg⟩
  rw [this] at hm
  exact List.not_mem_nil hm

theorem le_rank_take {u c : Fin n → ℕ} {g : Fin n} (hg : 0 < c g) : rank u (some g) ≤ rank u (take u c) := by
  rcases h : take u c with _ | a
  · exact absurd (take_none h g) hg.ne'
  · exact Nat.succ_le_succ ((mem_take h).2 g hg)

theorem take_eq {u c : Fin n → ℕ} (hu : Function.Injective u) {a : Option (Fin n)} (ha : ∀ g, a = some g → 0 < c g)
    (h : rank u (take u c) ≤ rank u a) : a = take u c := by
  rcases a with _ | g
  · rcases h' : take u c with _ | b
    · rfl
    · rw [h'] at h; exact absurd h (by simp [rank])
  · have h1 := le_rank_take (u := u) (ha g rfl)
    rcases h' : take u c with _ | b
    · exact absurd (take_none h' g) (ha g rfl).ne'
    · rw [h'] at h h1
      exact congrArg some (hu (Nat.succ_injective (le_antisymm h1 h)))

theorem length_run (u : ι → Fin n → ℕ) (l : List ι) (c : Fin n → ℕ) : (run u l c).length = l.length := by
  induction l generalizing c with
  | nil => rfl
  | cons i l ih => simp [run, ih]

theorem no_gain_by_false_list [DecidableEq ι] {u : ι → Fin n → ℕ} {l : List ι} (hl : l.Nodup) (c : Fin n → ℕ) {k : ℕ}
    (hk : k < l.length) (u' : Fin n → ℕ) :
    rank (u l[k]) ((run (Function.update u l[k] u') l c).getD k none) ≤ rank (u l[k]) ((run u l c).getD k none) := by
  induction l generalizing c k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons i l ih =>
    rcases k with _ | k
    · simp only [run, List.getElem_cons_zero, List.getD_cons_zero, Function.update_self]
      rcases h : take u' c with _ | a
      · exact Nat.zero_le _
      · exact le_rank_take (mem_take h).1
    · have hne : i ≠ l[k]'(by simpa using hk) := fun h =>
        (List.nodup_cons.1 hl).1 (h ▸ List.getElem_mem _)
      simp only [run, List.getElem_cons_succ, List.getD_cons_succ, Function.update_of_ne hne]
      exact ih (List.nodup_cons.1 hl).2 _ _

def Feasible (c : Fin n → ℕ) (m : List (Option (Fin n))) : Prop := ∀ g, m.count (some g) ≤ c g

def NoWorse (u : ι → Fin n → ℕ) : List ι → List (Option (Fin n)) → List (Option (Fin n)) → Prop
  | [], [], [] => True
  | i :: l, a :: m, b :: m' => rank (u i) b ≤ rank (u i) a ∧ NoWorse u l m m'
  | _, _, _ => False

theorem run_feasible (u : ι → Fin n → ℕ) (l : List ι) (c : Fin n → ℕ) : Feasible c (run u l c) := by
  induction l generalizing c with
  | nil => intro g; simp [run]
  | cons i l ih =>
    intro g
    have h := ih (drop c (take (u i) c)) g
    rw [run, List.count_cons]
    rcases ht : take (u i) c with _ | a
    · simpa [ht, drop] using h
    · rw [ht] at h
      have ha := (mem_take ht).1
      by_cases hg : a = g
      · subst hg
        simp only [drop, Function.update_self] at h
        simp only [beq_self_eq_true, ite_true, drop]
        omega
      · simp only [drop, Function.update_of_ne (Ne.symm hg)] at h
        simpa [hg, drop] using h

theorem no_better_division {u : ι → Fin n → ℕ} (hu : ∀ i, Function.Injective (u i)) {l : List ι} {c : Fin n → ℕ}
    {m : List (Option (Fin n))} (hm : Feasible c m) (h : NoWorse u l m (run u l c)) : m = run u l c := by
  induction l generalizing c m with
  | nil =>
    rcases m with _ | ⟨a, m⟩
    · rfl
    · exact h.elim
  | cons i l ih =>
    rcases m with _ | ⟨a, m⟩
    · exact h.elim
    · obtain ⟨h1, h2⟩ := h
      have ha : a = take (u i) c := take_eq (hu i) (fun g hg => by
        have := hm g
        rw [hg, List.count_cons_self] at this
        omega) h1
      subst ha
      rw [run]
      refine congrArg _ (ih (fun g => ?_) h2)
      have := hm g
      rcases ht : take (u i) c with _ | b
      · rw [ht, List.count_cons_of_ne (by simp)] at this
        exact this
      · rw [ht] at this
        by_cases hg : b = g
        · subst hg
          rw [List.count_cons_self] at this
          simp only [drop, Function.update_self]
          omega
        · rw [List.count_cons_of_ne (by simpa using hg)] at this
          simpa [drop, Function.update_of_ne (Ne.symm hg)] using this

theorem take_add {u c : Fin n → ℕ} (hu : Function.Injective u) (f : Option (Fin n)) :
    take u (add c f) = if rank u (take u c) < rank u f then f else take u c := by
  have hadd : ∀ g, 0 < add c f g → 0 < c g ∨ f = some g := fun g hg => by
    rcases f with _ | f
    · exact Or.inl hg
    · by_cases h : g = f
      · exact Or.inr (by rw [h])
      · rw [add, Function.update_of_ne h] at hg; exact Or.inl hg
  have hc : ∀ g, 0 < c g → 0 < add c f g := fun g hg => by
    rcases f with _ | f
    · exact hg
    · by_cases h : g = f
      · subst h; simp [add]
      · rw [add, Function.update_of_ne h]; exact hg

  have hle : rank u (take u (add c f)) ≤ max (rank u (take u c)) (rank u f) := by
    rcases ht : take u (add c f) with _ | b
    · exact Nat.zero_le _
    · rcases hadd b (mem_take ht).1 with h | h
      · exact (le_rank_take h).trans (le_max_left _ _)
      · rw [h]; exact le_max_right _ _
  split_ifs with h
  · refine (take_eq hu (fun g hg => ?_) (hle.trans (max_eq_right h.le).le)).symm
    subst hg; simp [add]
  · refine (take_eq hu (fun g hg => hc g (mem_take hg).1) (hle.trans (max_eq_left (not_lt.1 h)).le)).symm

theorem add_drop {u c : Fin n → ℕ} : add (drop c (take u c)) (take u c) = c := by
  rcases ht : take u c with _ | a
  · rfl
  · have := (mem_take ht).1
    simp only [add, drop, Function.update_self, Function.update_idem]
    rw [Nat.sub_add_cancel this, Function.update_eq_self]

theorem drop_add_self (c : Fin n → ℕ) (f : Option (Fin n)) : drop (add c f) f = c := by
  rcases f with _ | f
  · rfl
  · simp [add, drop]

theorem drop_add {u c : Fin n → ℕ} (f : Option (Fin n)) : drop (add c f) (take u c) = add (drop c (take u c)) f := by
  rcases ht : take u c with _ | a
  · rfl
  · have ha := (mem_take ht).1
    rcases f with _ | f
    · rfl
    · by_cases h : a = f
      · subst h
        simp only [add, drop, Function.update_self, Function.update_idem]
        congr 1; omega
      · simp only [add, drop, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
        rw [Function.update_comm h]

theorem run_add {u : ι → Fin n → ℕ} (hu : ∀ i, Function.Injective (u i)) (l : List ι) (c : Fin n → ℕ)
    (f : Option (Fin n)) : run u l (add c f) = pass u l f (run u l c) := by
  induction l generalizing c f with
  | nil => cases f <;> rfl
  | cons i l ih =>
    rw [run, run, pass, take_add (hu i)]
    split_ifs with h
    · congr 1
      rw [drop_add_self, ← ih, add_drop]
    · congr 1
      rw [drop_add, ih]

theorem passed_down {u : ι → Fin n → ℕ} (hu : ∀ i, Function.Injective (u i)) (before after : List ι) (x : ι)
    (c : Fin n → ℕ) : ∃ c', run u (before ++ x :: after) c =
        run u before c ++ take (u x) c' :: run u after (drop c' (take (u x) c')) ∧
      run u (before ++ after) c =
        run u before c ++ pass u after (take (u x) c') (run u after (drop c' (take (u x) c'))) := by
  induction before generalizing c with
  | nil =>
    refine ⟨c, rfl, ?_⟩
    simp only [List.nil_append, run]
    rw [← run_add hu, add_drop]
  | cons i l ih =>
    obtain ⟨c', h1, h2⟩ := ih (drop c (take (u i) c))
    refine ⟨c', ?_, ?_⟩
    · simp only [List.cons_append, run, h1]
    · simp only [List.cons_append, run, h2]

theorem run_map {κ : Type*} {u : ι → Fin n → ℕ} {v : κ → Fin n → ℕ} {σ : κ → ι} (h : ∀ k, u (σ k) = v k) (l : List κ)
    (c : Fin n → ℕ) : run u (l.map σ) c = run v l c := by
  induction l generalizing c with
  | nil => rfl
  | cons k l ih => simp only [List.map_cons, run, h, ih]

theorem same_list_same_chance {m : ℕ} {u : Fin m → Fin n → ℕ} {i j : Fin m} (h : u i = u j) (c : Fin n → ℕ)
    (g : Option (Fin n)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
        (run u ((List.finRange m).map π) c).getD (π.symm i) none = g).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
        (run u ((List.finRange m).map π) c).getD (π.symm j) none = g).card := by
  refine Finset.card_equiv (Equiv.mulLeft (Equiv.swap i j)) fun π => ?_
  have hs : ∀ k, u (Equiv.swap i j k) = u k := fun k => by
    rcases eq_or_ne k i with rfl | hi
    · rw [Equiv.swap_apply_left, h]
    · rcases eq_or_ne k j with rfl | hj
      · rw [Equiv.swap_apply_right, h]
      · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have h1 : run u ((List.finRange m).map (Equiv.swap i j * π)) c = run u ((List.finRange m).map π) c := by
    rw [run_map (σ := ⇑(Equiv.swap i j * π)) (v := fun k => u (π k)) (fun k => hs (π k)),
      run_map (σ := ⇑π) (v := fun k => u (π k)) fun _ => rfl]
  have h2 : (Equiv.swap i j * π).symm j = π.symm i := by
    rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft]
  rw [h1, h2]

end Lex.OneOrder
