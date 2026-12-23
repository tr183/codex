import Lex.FoundationAxioms
import Lex.EqualRights

open Finset

set_option linter.unusedSectionVars false

namespace Lex.FoundationAxioms2

section NoExpectedUtility

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def bump (x : κ → ℝ) (a : κ) (d : ℝ) : κ → ℝ := fun k => x k + if k = a then d else 0

def pairSpread (x : κ → ℝ) (i j : κ) (d : ℝ) : κ → ℝ := bump (bump x i (-d)) j d

structure Admissible (R : (κ → ℝ) → (κ → ℝ) → Prop) : Prop where
  refl : ∀ x, R x x
  trans : ∀ x y z, R x y → R y z → R x z

  mono : ∀ x (i : κ) (d : ℝ), 0 ≤ d → R x (bump x i d)

  spread : ∀ x (i j : κ), i ≠ j → x i ≤ x j → ∀ d : ℝ, 0 ≤ d → R (pairSpread x i j d) x

  relabel : ∀ x (σ : Equiv.Perm κ), R x (x ∘ σ)

noncomputable def stopLoss (x : κ → ℝ) (t : ℝ) : ℝ := ∑ i, min (x i) t

theorem stopLoss_comp (x : κ → ℝ) (σ : Equiv.Perm κ) (t : ℝ) : stopLoss (x ∘ σ) t = stopLoss x t :=
  Equiv.sum_comp σ (fun i => min (x i) t)

theorem sum_bump (x : κ → ℝ) (a : κ) (d : ℝ) : ∑ k, bump x a d k = ∑ k, x k + d := by
  simp only [bump, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

theorem bump_self (x : κ → ℝ) (a : κ) (d : ℝ) : bump x a d a = x a + d := by simp [bump]

theorem bump_ne (x : κ → ℝ) {a k : κ} (d : ℝ) (h : k ≠ a) : bump x a d k = x k := by simp [bump, h]

variable {n : ℕ}

def pre (x : Fin n → ℝ) (k : ℕ) : ℝ := ∑ i : Fin n, if (i : ℕ) < k then x i else 0

theorem pre_zero (x : Fin n → ℝ) : pre x 0 = 0 := by simp [pre]

theorem pre_of_le (x : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) : pre x k = ∑ i, x i :=
  sum_congr rfl fun i _ => by simp [lt_of_lt_of_le i.isLt hk]

theorem pre_bump (x : Fin n → ℝ) (a : Fin n) (d : ℝ) (k : ℕ) :
    pre (bump x a d) k = pre x k + if (a : ℕ) < k then d else 0 := by
  have : ∀ i : Fin n, (if (i : ℕ) < k then bump x a d i else 0) =
      (if (i : ℕ) < k then x i else 0) + if i = a then (if (a : ℕ) < k then d else 0) else 0 := by
    intro i
    by_cases hi : i = a
    · subst hi; by_cases h : (i : ℕ) < k <;> simp [bump, h]
    · simp [bump, hi]
  simp only [pre, sum_congr rfl fun i _ => this i, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

theorem pre_le_of_stopLoss {x y : Fin n → ℝ} (hx : Monotone x) (h : ∀ t, stopLoss x t ≤ stopLoss y t) (k : ℕ) :
    pre x k ≤ pre y k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [pre_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pre]
  set j : Fin n := ⟨min k n - 1, by omega⟩
  have hij : ∀ i : Fin n, (i : ℕ) < k ↔ i ≤ j := by
    intro i
    rw [Fin.le_def]
    have := i.isLt
    simp only [j]
    omega
  have hX : stopLoss x (x j) = pre x k + ∑ i : Fin n, (if (i : ℕ) < k then 0 else x j) := by
    rw [stopLoss, pre, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : (i : ℕ) < k
    · simp only [hi, ite_true, add_zero]
      exact min_eq_left (hx ((hij i).1 hi))
    · simp only [hi, ite_false, zero_add]
      have : j ≤ i := by
        rw [hij] at hi
        exact le_of_lt (not_le.1 hi)
      exact min_eq_right (hx this)
  have hY : stopLoss y (x j) ≤ pre y k + ∑ i : Fin n, (if (i : ℕ) < k then 0 else x j) := by
    rw [stopLoss, pre, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : (i : ℕ) < k
    · simp only [hi, ite_true, add_zero]; exact min_le_left _ _
    · simp only [hi, ite_false, zero_add]; exact min_le_right _ _
  have := h (x j)
  linarith

noncomputable def mism (x y : Fin n → ℝ) : ℕ := (univ.filter fun i => x i ≠ y i).card

theorem transfer_step {x y : Fin n → ℝ} (hy : Monotone y) (hpre : ∀ k, pre x k ≤ pre y k)
    (hsum : ∑ i, x i = ∑ i, y i) (hne : x ≠ y) :
    ∃ x' : Fin n → ℝ, ∃ p q : Fin n, ∃ δ : ℝ, p ≠ q ∧ x' p ≤ x' q ∧ 0 ≤ δ ∧ x = pairSpread x' p q δ ∧
      (∀ k, pre x' k ≤ pre y k) ∧ ∑ i, x' i = ∑ i, y i ∧ mism x' y < mism x y := by

  have hQ : (univ.filter fun i => y i < x i).Nonempty := by
    by_contra hQ
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hQ
    have hle : ∀ i, x i ≤ y i := fun i => not_lt.1 (hQ (mem_univ i))
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hne (funext h)
    have : ∑ i, x i < ∑ i, y i :=
      Finset.sum_lt_sum (fun i _ => hle i) ⟨i, mem_univ i, lt_of_le_of_ne (hle i) hi⟩
    linarith
  set q := (univ.filter fun i => y i < x i).min' hQ
  have hq : y q < x q := (mem_filter.1 ((univ.filter fun i => y i < x i).min'_mem hQ)).2
  have hbelow : ∀ i, i < q → x i ≤ y i := by
    intro i hi
    by_contra h
    have := (univ.filter fun i => y i < x i).min'_le i (mem_filter.2 ⟨mem_univ i, not_le.1 h⟩)
    exact absurd hi (not_lt.2 this)

  have hP : (univ.filter fun i => i < q ∧ x i < y i).Nonempty := by
    by_contra hP
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hP
    have heq : ∀ i, i < q → x i = y i := fun i hi =>
      le_antisymm (hbelow i hi) (not_lt.1 fun h => hP (mem_univ i) ⟨hi, h⟩)
    have hd : pre x ((q : ℕ) + 1) - pre y ((q : ℕ) + 1) = x q - y q := by
      rw [pre, pre, ← sum_sub_distrib]
      have hterm : ∀ i : Fin n, ((if (i : ℕ) < q + 1 then x i else 0) -
          (if (i : ℕ) < q + 1 then y i else 0)) = if i = q then x q - y q else 0 := by
        intro i
        by_cases hiq : i = q
        · subst hiq; simp
        · by_cases hlt : i < q
          · have : (i : ℕ) < q + 1 := by have := Fin.lt_def.1 hlt; omega
            simp [this, hiq, heq i hlt]
          · have : ¬ (i : ℕ) < q + 1 := by
              intro h'
              apply hiq
              have := Fin.lt_def.not.1 hlt
              exact Fin.ext (by omega)
            simp [this, hiq]
      rw [sum_congr rfl fun i _ => hterm i]
      simp
    have := hpre ((q : ℕ) + 1)
    linarith
  set p := (univ.filter fun i => i < q ∧ x i < y i).max' hP
  have hpm := (mem_filter.1 ((univ.filter fun i => i < q ∧ x i < y i).max'_mem hP)).2
  have hpq : p < q := hpm.1
  have hp : x p < y p := hpm.2
  have hbetween : ∀ i, p < i → i < q → x i = y i := by
    intro i hpi hiq
    refine le_antisymm (hbelow i hiq) (not_lt.1 fun h => ?_)
    have := (univ.filter fun i => i < q ∧ x i < y i).le_max' i (mem_filter.2 ⟨mem_univ i, hiq, h⟩)
    exact absurd hpi (not_lt.2 this)
  have hpq' : p ≠ q := ne_of_lt hpq
  set δ := min (y p - x p) (x q - y q) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ y p - x p := min_le_left _ _
  have hδ2 : δ ≤ x q - y q := min_le_right _ _
  set x' := bump (bump x p δ) q (-δ) with hx'
  have hx'p : x' p = x p + δ := by rw [hx', bump_ne _ _ hpq', bump_self]
  have hx'q : x' q = x q - δ := by rw [hx', bump_self, bump_ne _ _ hpq'.symm]; ring
  have hx'o : ∀ i, i ≠ p → i ≠ q → x' i = x i := fun i h1 h2 => by rw [hx', bump_ne _ _ h2, bump_ne _ _ h1]
  have hyy : y p ≤ y q := hy hpq.le
  refine ⟨x', p, q, δ, hpq', ?_, hδpos.le, ?_, ?_, ?_, ?_⟩
  · rw [hx'p, hx'q]; linarith
  · funext k
    simp only [pairSpread, hx', bump]
    split_ifs <;> ring
  · intro k
    rw [hx', pre_bump, pre_bump]
    by_cases hk1 : (p : ℕ) < k
    · by_cases hk2 : (q : ℕ) < k
      · simp only [hk1, hk2, ite_true]; linarith [hpre k]
      · simp only [hk1, hk2, ite_true, ite_false, add_zero]

        have hgap : y p - x p ≤ pre y k - pre x k := by
          rw [pre, pre, ← sum_sub_distrib]
          have hnn : ∀ i ∈ (univ : Finset (Fin n)),
              0 ≤ (if (i : ℕ) < k then y i else 0) - (if (i : ℕ) < k then x i else 0) := by
            intro i _
            by_cases hi : (i : ℕ) < k
            · have : i < q := by rw [Fin.lt_def]; omega
              simp only [hi, ite_true]; linarith [hbelow i this]
            · simp [hi]
          have := Finset.single_le_sum hnn (mem_univ p)
          simpa [hk1] using this
        linarith
    · have hk2 : ¬ (q : ℕ) < k := by rw [Fin.lt_def] at hpq; omega
      simp only [hk1, hk2, ite_false, add_zero]
      exact hpre k
  · rw [hx', sum_bump, sum_bump, hsum]; ring
  ·
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · rcases le_total (y p - x p) (x q - y q) with hc | hc
      · refine ⟨p, mem_filter.2 ⟨mem_univ p, ne_of_lt hp⟩, fun hm => (mem_filter.1 hm).2 ?_⟩
        rw [hx'p, hδ, min_eq_left hc]; ring
      · refine ⟨q, mem_filter.2 ⟨mem_univ q, ne_of_gt hq⟩, fun hm => (mem_filter.1 hm).2 ?_⟩
        rw [hx'q, hδ, min_eq_right hc]; ring
    · intro i hi
      rw [mem_filter] at hi ⊢
      refine ⟨mem_univ i, ?_⟩
      by_cases h1 : i = p
      · subst h1; exact ne_of_lt hp
      by_cases h2 : i = q
      · subst h2; exact ne_of_gt hq
      rw [← hx'o i h1 h2]; exact hi.2

theorem rel_of_pre_eq {R : (Fin n → ℝ) → (Fin n → ℝ) → Prop} (hR : Admissible R) {y : Fin n → ℝ}
    (hy : Monotone y) : ∀ m x, mism x y ≤ m → (∀ k, pre x k ≤ pre y k) → ∑ i, x i = ∑ i, y i → R x y := by
  intro m
  induction m with
  | zero =>
    intro x hm _ _
    have : x = y := by
      funext i
      by_contra h
      have : 0 < mism x y := Finset.card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, h⟩⟩
      omega
    rw [this]; exact hR.refl y
  | succ m ih =>
    intro x hm hpre hsum
    by_cases hxy : x = y
    · rw [hxy]; exact hR.refl y
    obtain ⟨x', p, q, δ, hpq, hle, hδ, hx, hpre', hsum', hlt⟩ := transfer_step hy hpre hsum hxy
    have h1 : R x x' := by rw [hx]; exact hR.spread x' p q hpq hle δ hδ
    exact hR.trans _ _ _ h1 (ih x' (by omega) hpre' hsum')

theorem rel_of_pre {R : (Fin n → ℝ) → (Fin n → ℝ) → Prop} (hR : Admissible R) {x y : Fin n → ℝ}
    (hy : Monotone y) (hpre : ∀ k, pre x k ≤ pre y k) : R x y := by
  cases n with
  | zero =>
    have : x = y := funext fun i => i.elim0
    rw [this]; exact hR.refl y
  | succ m =>
    have htot : ∑ i, x i ≤ ∑ i, y i := by
      have := hpre (m + 1)
      rwa [pre_of_le x le_rfl, pre_of_le y le_rfl] at this
    set d := ∑ i, y i - ∑ i, x i
    have hd : 0 ≤ d := by simp only [d]; linarith
    have h1 : R x (bump x (Fin.last m) d) := hR.mono x _ d hd
    have hpre' : ∀ k, pre (bump x (Fin.last m) d) k ≤ pre y k := by
      intro k
      rw [pre_bump]
      by_cases hk : ((Fin.last m : Fin (m + 1)) : ℕ) < k
      · simp only [hk, ite_true]
        rw [Fin.val_last] at hk
        rw [pre_of_le x (by omega), pre_of_le y (by omega)]
        simp only [d]; linarith
      · simp only [hk, ite_false, add_zero]; exact hpre k
    have hsum' : ∑ i, bump x (Fin.last m) d i = ∑ i, y i := by
      rw [sum_bump]; simp only [d]; ring
    exact hR.trans _ _ _ h1 (rel_of_pre_eq hR hy _ _ le_rfl hpre' hsum')

theorem rel_of_stopLoss_fin {R : (Fin n → ℝ) → (Fin n → ℝ) → Prop} (hR : Admissible R) {x y : Fin n → ℝ}
    (h : ∀ t, stopLoss x t ≤ stopLoss y t) : R x y := by
  set σ := Tuple.sort x
  set τ := Tuple.sort y
  have hxs : R x (x ∘ σ) := hR.relabel x σ
  have hys : R (y ∘ τ) y := by
    have := hR.relabel (y ∘ τ) τ⁻¹
    have e : (y ∘ τ) ∘ ⇑(τ⁻¹ : Equiv.Perm (Fin n)) = y := by funext i; simp
    rwa [e] at this
  have h' : ∀ t, stopLoss (x ∘ σ) t ≤ stopLoss (y ∘ τ) t := fun t => by
    rw [stopLoss_comp, stopLoss_comp]; exact h t
  have hpre := pre_le_of_stopLoss (Tuple.monotone_sort x) h'
  have hmid : R (x ∘ σ) (y ∘ τ) := rel_of_pre hR (Tuple.monotone_sort y) hpre
  exact hR.trans _ _ _ hxs (hR.trans _ _ _ hmid hys)

theorem Admissible.comap {R : (κ → ℝ) → (κ → ℝ) → Prop} (hR : Admissible R) (e : κ ≃ Fin n) :
    Admissible (fun a b : Fin n → ℝ => R (a ∘ e) (b ∘ e)) where
  refl x := hR.refl _
  trans x y z := hR.trans _ _ _
  mono x i d hd := by
    have : bump x i d ∘ e = bump (x ∘ e) (e.symm i) d := by
      funext k; simp only [bump, Function.comp_apply, Equiv.eq_symm_apply]
    rw [this]; exact hR.mono _ _ d hd
  spread x i j hij hle d hd := by
    have : pairSpread x i j d ∘ e = pairSpread (x ∘ e) (e.symm i) (e.symm j) d := by
      funext k; simp only [pairSpread, bump, Function.comp_apply, Equiv.eq_symm_apply]
    rw [this]
    exact hR.spread _ _ _ (by simpa using hij) (by simpa using hle) d hd
  relabel x σ := by
    have : (x ∘ σ) ∘ e = (x ∘ e) ∘ (e.trans (σ.trans e.symm)) := by
      funext k; simp
    rw [this]; exact hR.relabel _ _

theorem rel_of_stopLoss {R : (κ → ℝ) → (κ → ℝ) → Prop} (hR : Admissible R) {x y : κ → ℝ}
    (h : ∀ t, stopLoss x t ≤ stopLoss y t) : R x y := by
  set e := Fintype.equivFin κ
  have hR' := hR.comap e
  have h' : ∀ t, stopLoss (x ∘ e.symm) t ≤ stopLoss (y ∘ e.symm) t := fun t => by
    have ex : stopLoss (x ∘ e.symm) t = stopLoss x t := Equiv.sum_comp e.symm (fun i => min (x i) t)
    have ey : stopLoss (y ∘ e.symm) t = stopLoss y t := Equiv.sum_comp e.symm (fun i => min (y i) t)
    rw [ex, ey]; exact h t
  have := rel_of_stopLoss_fin hR' h'
  simpa [Function.comp_def] using this

def evalRel (φ : ℝ → ℝ) (x y : κ → ℝ) : Prop := ∑ i, φ (x i) ≤ ∑ i, φ (y i)

theorem concave_pair {φ : ℝ → ℝ} (hc : ConcaveOn ℝ Set.univ φ) {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) :
    φ (a - d) + φ (b + d) ≤ φ a + φ b := by
  rcases hd.eq_or_lt with rfl | hd
  · simp
  set s := b - a + 2 * d
  have hs : 0 < s := by simp only [s]; linarith
  have hl' : 0 ≤ (b - a + d) / s := div_nonneg (by linarith) hs.le
  have hm' : 0 ≤ d / s := div_nonneg hd.le hs.le
  have h1 : (b - a + d) / s + d / s = 1 := by field_simp; simp only [s]; ring
  have h2 : d / s + (b - a + d) / s = 1 := by linarith
  have ea := hc.2 (Set.mem_univ (a - d)) (Set.mem_univ (b + d)) hl' hm' h1
  have eb := hc.2 (Set.mem_univ (a - d)) (Set.mem_univ (b + d)) hm' hl' h2
  simp only [smul_eq_mul] at ea eb
  have pa : (b - a + d) / s * (a - d) + d / s * (b + d) = a := by field_simp; simp only [s]; ring
  have pb : d / s * (a - d) + (b - a + d) / s * (b + d) = b := by field_simp; simp only [s]; ring
  rw [pa] at ea
  rw [pb] at eb
  have : (b - a + d) / s * φ (a - d) + d / s * φ (b + d) + (d / s * φ (a - d) + (b - a + d) / s * φ (b + d)) =
      φ (a - d) + φ (b + d) := by
    have := h1
    linear_combination (φ (a - d) + φ (b + d)) * this
  linarith

theorem admissible_of_chooser {φ : ℝ → ℝ} (hφ : Chooser φ) : Admissible (evalRel (κ := κ) φ) where
  refl x := le_rfl
  trans x y z := le_trans
  mono x i d hd := sum_le_sum fun k _ => hφ.1 (by
    simp only [bump]; split_ifs <;> linarith)
  spread x i j hij hle d hd := by
    show ∑ k, φ (pairSpread x i j d k) ≤ ∑ k, φ (x k)
    have e : ∀ k, φ (pairSpread x i j d k) = φ (x k) +
        ((if k = i then φ (x i - d) - φ (x i) else 0) + (if k = j then φ (x j + d) - φ (x j) else 0)) := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [pairSpread, bump, hij]; ring_nf
      · by_cases hkj : k = j
        · subst hkj; simp [pairSpread, bump, hki]
        · simp [pairSpread, bump, hki, hkj]
    rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
    simp only [mem_univ, ite_true]
    have := concave_pair hφ.2 hle hd
    linarith
  relabel x σ := (Equiv.sum_comp σ (fun k => φ (x k))).ge

theorem admissible_of_axioms {φ : ℝ → ℝ} (h : FoundationAxioms.ShiftMonotone φ ∧ FoundationAxioms.SpreadAverse φ) :
    Admissible (evalRel (κ := κ) φ) :=
  admissible_of_chooser ((FoundationAxioms.chooser_iff_axioms φ).2 h)

theorem unanimity_without_expected_utility (x y : κ → ℝ) :
    ((∀ φ, Chooser φ → ∑ i, φ (x i) ≤ ∑ i, φ (y i)) ↔
      ∀ R : (κ → ℝ) → (κ → ℝ) → Prop, Admissible R → R x y) ∧
    ((∀ R : (κ → ℝ) → (κ → ℝ) → Prop, Admissible R → R x y) ↔ ∀ t, stopLoss x t ≤ stopLoss y t) := by
  have h1 : (∀ φ, Chooser φ → ∑ i, φ (x i) ≤ ∑ i, φ (y i)) → ∀ t, stopLoss x t ≤ stopLoss y t :=
    fun h t => h _ (chooser_min t)
  have h2 : (∀ t, stopLoss x t ≤ stopLoss y t) → ∀ R : (κ → ℝ) → (κ → ℝ) → Prop, Admissible R → R x y :=
    fun h R hR => rel_of_stopLoss hR h
  have h3 : (∀ R : (κ → ℝ) → (κ → ℝ) → Prop, Admissible R → R x y) →
      ∀ φ, Chooser φ → ∑ i, φ (x i) ≤ ∑ i, φ (y i) :=
    fun h φ hφ => h _ (admissible_of_chooser hφ)
  exact ⟨⟨fun h => h2 (h1 h), h3⟩, ⟨fun h => h1 (h3 h), h2⟩⟩

def expand {ι : Type*} (m : ι → ℕ) (X : ι → ℝ) : (Σ i, Fin (m i)) → ℝ := fun p => X p.1

theorem stopLoss_expand {ι : Type*} [Fintype ι] (m : ι → ℕ) (X : ι → ℝ) (t : ℝ) :
    stopLoss (expand m X) t = ∑ i, (m i : ℝ) * min (X i) t := by
  rw [stopLoss, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  simp [expand]

theorem rel_of_stopLoss_mult {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    {R : ((Σ i, Fin (m i)) → ℝ) → ((Σ i, Fin (m i)) → ℝ) → Prop} (hR : Admissible R) {X Y : ι → ℝ}
    (h : ∀ t, ∑ i, (m i : ℝ) * min (X i) t ≤ ∑ i, (m i : ℝ) * min (Y i) t) : R (expand m X) (expand m Y) :=
  rel_of_stopLoss hR fun t => by rw [stopLoss_expand, stopLoss_expand]; exact h t

end NoExpectedUtility

section Clones

variable {V Λ : Type*} [Fintype V] [Fintype Λ] [DecidableEq Λ] (ℓ : V → Λ)

def CloneProof (s : Λ → ℝ) (w : V → ℝ) : Prop :=
  ∀ v, ∑ u ∈ univ.filter (fun u => ℓ u = ℓ v), w u = s (ℓ v)

def CopySymmetric (w : V → ℝ) : Prop := ∀ u v, ℓ u = ℓ v → w u = w v

theorem weight_of_cloneProof {s : Λ → ℝ} {w : V → ℝ} (hC : CloneProof ℓ s w) (hS : CopySymmetric ℓ w) (v : V) :
    w v = s (ℓ v) / ((univ.filter fun u => ℓ u = ℓ v).card : ℝ) := by
  have hpos : (0 : ℝ) < (univ.filter fun u => ℓ u = ℓ v).card := by
    exact_mod_cast Finset.card_pos.2 ⟨v, by simp⟩
  have h := hC v
  rw [sum_congr rfl fun u hu => hS u v (mem_filter.1 hu).2, sum_const, nsmul_eq_mul] at h
  rw [← h]
  field_simp

theorem eq_lineageWeight {w : V → ℝ} (hC : CloneProof ℓ (fun _ => 1) w) (hS : CopySymmetric ℓ w) :
    w = Majority.lineageWeight ℓ := by
  funext v
  rw [weight_of_cloneProof ℓ hC hS v, Majority.lineageWeight]

theorem lineageWeight_cloneProof : CloneProof ℓ (fun _ => 1) (Majority.lineageWeight ℓ) :=
  fun v => Majority.lineage_total ℓ v

theorem lineageWeight_symmetric : CopySymmetric ℓ (Majority.lineageWeight ℓ) := by
  intro u v h
  simp only [Majority.lineageWeight, h]

theorem split_weight {ω : ℕ → ℝ} (h : ∀ k : ℕ, 0 < k → (k : ℝ) * ω k = ω 1) {k : ℕ} (hk : 0 < k) :
    ω k = ω 1 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← h k hk]
  field_simp

theorem step6_rule_of_cloneProof {w : V → ℝ} (hC : CloneProof ℓ (fun _ => 1) w) (hS : CopySymmetric ℓ w)
    {D : Majority.Rule V} :
    (Majority.ByStanding w D ∧ Majority.Neutral D ∧ Majority.StandingResponsive w D) ↔
      D = Majority.wmajority (Majority.lineageWeight ℓ) := by
  rw [← eq_lineageWeight ℓ hC hS]
  exact Majority.weighted_may w

end Clones

section CoreWeights

variable {W : World} (C : Contract W)

theorem chance_unique (w : W.Being → ℝ)
    (hC : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, w b = C.standing L)
    (hS : ∀ b b', W.lineage b = W.lineage b' → w b = w b') : w = C.chance := by
  funext b
  have h1 := hC (W.lineage b)
  rw [sum_congr rfl fun c hc => hS c b (by simpa using hc), sum_const, nsmul_eq_mul] at h1
  have h2 := Contract.copies_mul_chance (C := C) b
  have hpos : (0 : ℝ) < (copies b : ℝ) := by exact_mod_cast copies_pos b
  unfold copies at h2 hpos
  have : ((W.finite_lineage (W.lineage b)).toFinset.card : ℝ) * (w b - C.chance b) = 0 := by
    rw [mul_sub]; linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

theorem chance_cloneProof :
    (∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, C.chance b = C.standing L) ∧
      ∀ b b', W.lineage b = W.lineage b' → C.chance b = C.chance b' :=
  ⟨C.standing_split, C.copies_equal⟩

theorem chance_eq_div (b : W.Being) : C.chance b = C.standing (W.lineage b) / (copies b : ℝ) := by
  have h2 := Contract.copies_mul_chance (C := C) b
  have hpos : (0 : ℝ) < (copies b : ℝ) := by exact_mod_cast copies_pos b
  rw [← h2]
  field_simp

open Classical in

theorem margin_eq_wmargin (V : Finset W.Being) (l l' : C.Law) :
    Contract.margin C V l l' =
      Majority.wmargin (fun i : V => C.chance i.1) (FoundationAxioms.ballots C V l l') := by
  rw [Majority.wmargin_eq]
  unfold Majority.standingFor Majority.standingAgainst Contract.margin
  congr 1
  · rw [sum_filter, sum_filter, ← Finset.sum_coe_sort V]
    refine sum_congr rfl fun i _ => ?_
    simp only [FoundationAxioms.ballots, sign_eq_one_iff, sub_pos]
  · rw [sum_filter, sum_filter, ← Finset.sum_coe_sort V]
    refine sum_congr rfl fun i _ => ?_
    simp only [FoundationAxioms.ballots, sign_eq_neg_one_iff, sub_neg]

theorem step6_weighted_may {V : Finset W.Being} {D : Majority.Rule V}
    (hD : Majority.ByStanding (fun i : V => C.chance i.1) D ∧ Majority.Neutral D ∧
      Majority.StandingResponsive (fun i : V => C.chance i.1) D) (l l' : C.Law) :
    D (FoundationAxioms.ballots C V l l') = SignType.sign (Contract.margin C V l l') := by
  rw [(Majority.weighted_may _).1 hD, Majority.wmajority, margin_eq_wmargin]

open Classical in

theorem chance_eq_mul_lineageWeight {V : Finset W.Being}
    (hV : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V) {b0 : W.Being} (hb0 : W.kind b0 ≠ .animal)
    (hna : ∀ b ∈ V, W.kind b ≠ .animal) (i : V) :
    C.chance i.1 = C.standing (W.lineage b0) * Majority.lineageWeight (fun j : V => W.lineage j.1) i := by
  have hcard : ((univ : Finset V).filter fun u => W.lineage u.1 = W.lineage i.1).card = copies i.1 := by
    rw [Contract.card_filter_univ_coe V (fun b => W.lineage b = W.lineage i.1), copies]
    congr 1
    ext b
    simp only [mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨hV i.1 i.2 b h, h⟩⟩
  rw [Majority.lineageWeight]
  rw [show ((univ : Finset V).filter fun u => W.lineage u.1 = W.lineage i.1) =
    ((univ : Finset V).filter fun u => (fun j : V => W.lineage j.1) u = (fun j : V => W.lineage j.1) i) from rfl]
    at hcard
  rw [hcard, chance_eq_div, C.persons_equal i.1 b0 (hna i.1 i.2) hb0]
  ring

end CoreWeights

section Relabelling

variable {W : World}

structure Relabel (C : Contract W) where
  σ : Equiv.Perm W.Being
  act : C.Law ≃ C.Law
  chance_σ : ∀ b, C.chance (σ b) = C.chance b
  capable_σ : ∀ b r, W.capable (σ b) r ↔ W.capable b r
  welfare_act : ∀ l s b, C.welfare (act l) s b = C.welfare l s (σ b)
  suffering_act : ∀ l s b, C.suffering (act l) s b = C.suffering l s (σ b)
  holds_act : ∀ l b r, C.holds (act l) b r ↔ C.holds l (σ b) r
  power_act : ∀ l s d b, C.power (act l) s d (.inl b) = C.power l s d (.inl (σ b))

variable {C : Contract W} (ρ : Relabel C)

theorem alike_relabel (l : C.Law) (b b' : W.Being) :
    Contract.Alike C (ρ.act l) b b' ↔ Contract.Alike C l (ρ.σ b) (ρ.σ b') := by
  unfold Contract.Alike
  simp only [ρ.chance_σ, ρ.power_act]

def Relabel.symm : Relabel C where
  σ := ρ.σ.symm
  act := ρ.act.symm
  chance_σ b := by simpa using (ρ.chance_σ (ρ.σ.symm b)).symm
  capable_σ b r := by simpa using (ρ.capable_σ (ρ.σ.symm b) r).symm
  welfare_act l s b := by simpa using (ρ.welfare_act (ρ.act.symm l) s (ρ.σ.symm b)).symm
  suffering_act l s b := by simpa using (ρ.suffering_act (ρ.act.symm l) s (ρ.σ.symm b)).symm
  holds_act l b r := by simpa using (ρ.holds_act (ρ.act.symm l) (ρ.σ.symm b) r).symm
  power_act l s d b := by simpa using (ρ.power_act (ρ.act.symm l) s d (ρ.σ.symm b)).symm

open Classical in

def swapOf_relabel (hfeas : ∀ l, ρ.act l ∈ C.feasible ↔ l ∈ C.feasible) {b b' : W.Being}
    (sw : Contract.SwapOf C b b') : Contract.SwapOf C (ρ.σ b) (ρ.σ b') where
  act := ρ.act.trans (sw.act.trans ρ.act.symm)
  τ := sw.τ
  prob_τ := sw.prob_τ
  capable_σ r := by rw [ρ.capable_σ, ρ.capable_σ]; exact sw.capable_σ r
  feasible_act l := by
    simp only [Equiv.trans_apply]
    rw [← hfeas, Equiv.apply_symm_apply, sw.feasible_act, hfeas]
  welfare_act l st c :=
    calc C.welfare (ρ.act.symm (sw.act (ρ.act l))) (sw.τ st) c
        = C.welfare (sw.act (ρ.act l)) (sw.τ st) (ρ.σ.symm c) := ρ.symm.welfare_act _ _ _
      _ = C.welfare (ρ.act l) st (Equiv.swap b b' (ρ.σ.symm c)) := sw.welfare_act _ _ _
      _ = C.welfare l st (ρ.σ (Equiv.swap b b' (ρ.σ.symm c))) := ρ.welfare_act _ _ _
      _ = _ := by rw [Equiv.swap_apply_apply]; rfl
  suffering_act l st c :=
    calc C.suffering (ρ.act.symm (sw.act (ρ.act l))) (sw.τ st) c
        = C.suffering (sw.act (ρ.act l)) (sw.τ st) (ρ.σ.symm c) := ρ.symm.suffering_act _ _ _
      _ = C.suffering (ρ.act l) st (Equiv.swap b b' (ρ.σ.symm c)) := sw.suffering_act _ _ _
      _ = C.suffering l st (ρ.σ (Equiv.swap b b' (ρ.σ.symm c))) := ρ.suffering_act _ _ _
      _ = _ := by rw [Equiv.swap_apply_apply]; rfl
  holds_act l c r :=
    calc C.holds (ρ.act.symm (sw.act (ρ.act l))) c r
        ↔ C.holds (sw.act (ρ.act l)) (ρ.σ.symm c) r := ρ.symm.holds_act _ _ _
      _ ↔ C.holds (ρ.act l) (Equiv.swap b b' (ρ.σ.symm c)) r := sw.holds_act _ _ _
      _ ↔ C.holds l (ρ.σ (Equiv.swap b b' (ρ.σ.symm c))) r := ρ.holds_act _ _ _
      _ ↔ _ := by rw [Equiv.swap_apply_apply]; rfl
  power_act l st d c :=
    calc C.power (ρ.act.symm (sw.act (ρ.act l))) (sw.τ st) d (.inl c)
        = C.power (sw.act (ρ.act l)) (sw.τ st) d (.inl (ρ.σ.symm c)) := ρ.symm.power_act _ _ _ _
      _ = C.power (ρ.act l) st d (.inl (Equiv.swap b b' (ρ.σ.symm c))) := sw.power_act _ _ _ _
      _ = C.power l st d (.inl (ρ.σ (Equiv.swap b b' (ρ.σ.symm c)))) := ρ.power_act _ _ _ _
      _ = _ := by rw [Equiv.swap_apply_apply]; rfl

open Classical in

theorem alikeR_relabel {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}
    (hA : ∀ w s b, A (fun s b => w s (ρ.σ b)) s b = A w s (ρ.σ b))
    (hfeas : ∀ l, ρ.act l ∈ C.feasible ↔ l ∈ C.feasible) {b b' : W.Being}
    (h : Contract.AlikeR C A b b') : Contract.AlikeR C A (ρ.σ b) (ρ.σ b') := by
  obtain ⟨h1, h2, ⟨m⟩⟩ := h
  have hw : ∀ l, C.welfare (ρ.act l) = fun s b => C.welfare l s (ρ.σ b) := fun l => by
    funext s b; exact ρ.welfare_act l s b
  have hn : ∀ l, Contract.negS C (ρ.act l) = fun s b => Contract.negS C l s (ρ.σ b) := fun l => by
    funext s b; exact congrArg Neg.neg (ρ.suffering_act l s b)
  have obs : ∀ l s c, (AlikeReading.obsE C (ρ.act l) s c, AlikeReading.obsJ C A (ρ.act l) s c) =
      (AlikeReading.obsE C l s (ρ.σ c), AlikeReading.obsJ C A l s (ρ.σ c)) := fun l s c => by
    simp only [AlikeReading.obsE, AlikeReading.obsJ, hw, hn, hA, ρ.suffering_act, ρ.power_act]
  have e : ∀ c, Equiv.swap (ρ.σ b) (ρ.σ b') c = ρ.σ (Equiv.swap b b' (ρ.σ.symm c)) := fun c => by
    rw [Equiv.swap_apply_apply]; rfl
  have k : ∀ l l' : C.Law, AlikeReading.ObsLaw (fun l s c => (AlikeReading.obsE C l s c, AlikeReading.obsJ C A l s c))
      (fun l s c => (AlikeReading.obsE C l s c, AlikeReading.obsJ C A l s c)) (Equiv.swap b b') m.γ (ρ.act l) (ρ.act l') →
      AlikeReading.ObsLaw (fun l s c => (AlikeReading.obsE C l s c, AlikeReading.obsJ C A l s c))
      (fun l s c => (AlikeReading.obsE C l s c, AlikeReading.obsJ C A l s c)) (Equiv.swap (ρ.σ b) (ρ.σ b')) m.γ l l' :=
    fun l l' k => ⟨fun c r => by
        have := k.holds (ρ.σ.symm c) r
        rw [ρ.holds_act, ρ.holds_act, Equiv.apply_symm_apply] at this
        rw [e]; exact this,
      fun s s' hs c => by
        have := k.obs s s' hs (ρ.σ.symm c)
        rw [obs, obs, Equiv.apply_symm_apply] at this
        rw [e]; exact this⟩
  refine ⟨by rw [ρ.chance_σ, ρ.chance_σ]; exact h1, fun r => by rw [ρ.capable_σ, ρ.capable_σ]; exact h2 r,
    ⟨⟨m.γ, m.nonneg, m.left, m.right, fun l hl => ?_, fun l hl => ?_⟩⟩⟩
  · obtain ⟨l', hl', h⟩ := m.fwd _ ((hfeas l).2 hl)
    refine ⟨ρ.act.symm l', by rw [← hfeas, Equiv.apply_symm_apply]; exact hl', k _ _ ?_⟩
    rw [Equiv.apply_symm_apply]; exact h
  · obtain ⟨l', hl', h⟩ := m.bwd _ ((hfeas l).2 hl)
    refine ⟨ρ.act.symm l', by rw [← hfeas, Equiv.apply_symm_apply]; exact hl', k _ _ ?_⟩
    rw [Equiv.apply_symm_apply]; exact h

theorem alikeV_relabel (hfeas : ∀ l, ρ.act l ∈ C.feasible ↔ l ∈ C.feasible) {b b' : W.Being}
    (h : Contract.AlikeV C b b') : Contract.AlikeV C (ρ.σ b) (ρ.σ b') :=
  alikeR_relabel ρ (fun _ _ _ => rfl) hfeas h

theorem alikeV_relabel_symm (hfeas : ∀ l, ρ.act l ∈ C.feasible ↔ l ∈ C.feasible) {b b' : W.Being}
    (h : Contract.AlikeV C b b') : Contract.AlikeV C (ρ.σ.symm b) (ρ.σ.symm b') :=
  alikeV_relabel ρ.symm (fun l => by rw [← hfeas]; simp [Relabel.symm]) h

theorem equalRights_relabel (hfeas : ∀ l, ρ.act l ∈ C.feasible ↔ l ∈ C.feasible) (l : C.Law) :
    Contract.EqualRightsAmong C (Contract.AlikeV C) (ρ.act l) ↔
      Contract.EqualRightsAmong C (Contract.AlikeV C) l := by
  constructor
  · intro h r b b' hb hb' hal
    have := h r (ρ.σ.symm b) (ρ.σ.symm b') ((ρ.capable_σ _ r).1 (by simpa using hb))
      ((ρ.capable_σ _ r).1 (by simpa using hb')) (alikeV_relabel_symm ρ hfeas hal)
    simpa [ρ.holds_act] using this
  · intro h r b b' hb hb' hal
    rw [ρ.holds_act, ρ.holds_act]
    exact h r (ρ.σ b) (ρ.σ b') ((ρ.capable_σ b r).2 hb) ((ρ.capable_σ b' r).2 hb') (alikeV_relabel ρ hfeas hal)

theorem mem_filterOr_relabel {S : Set C.Law} {P : C.Law → Prop} (hS : ∀ l, ρ.act l ∈ S ↔ l ∈ S)
    (hP : ∀ l, P (ρ.act l) ↔ P l) (l : C.Law) :
    ρ.act l ∈ Contract.filterOr C S P ↔ l ∈ Contract.filterOr C S P := by
  simp only [Contract.filterOr, Set.mem_ofPred_eq, hS, hP]

theorem stepRights_relabel (hfeas : ∀ l, ρ.act l ∈ C.feasible ↔ l ∈ C.feasible) (I : Institutions C) (S : Set C.Law)
    (hS : ∀ l, ρ.act l ∈ Contract.stepChecks C I S ↔ l ∈ Contract.stepChecks C I S) (l : C.Law) :
    ρ.act l ∈ Contract.stepRights C I S ↔ l ∈ Contract.stepRights C I S :=
  mem_filterOr_relabel ρ hS (fun l => equalRights_relabel ρ hfeas l) l

theorem expWelfare_relabel (l : C.Law) (b : W.Being) : C.expWelfare (ρ.act l) b = C.expWelfare l (ρ.σ b) := by
  unfold Contract.expWelfare
  simp only [ρ.welfare_act]

theorem value_relabel (hgen : ∀ b, W.gen (ρ.σ b) = W.gen b) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ (ρ.act l) = C.value T φ l := by
  unfold Contract.value
  refine sum_congr rfl fun s _ => ?_
  refine Finset.sum_equiv ρ.σ (fun b => by simp [World.mem_upto, hgen]) (fun b _ => ?_)
  rw [ρ.welfare_act, ρ.chance_σ]

open Classical in

theorem mirrors_of_swap {b b' : W.Being} (hσ : ρ.σ = Equiv.swap b b') (l : C.Law) :
    EqualRights.Mirrors C b b' l (ρ.act l) :=
  ⟨Equiv.refl _, fun _ => rfl, fun s c => by
    rw [Equiv.refl_apply, ρ.welfare_act, hσ, Equiv.swap_apply_self]⟩

open Pointwise

theorem stepRights_smul {G : Type*} [Group G] [MulAction G C.Law] (rel : G → Relabel C)
    (hrel : ∀ g l, (rel g).act l = g • l) (hfeas : ∀ g l, (rel g).act l ∈ C.feasible ↔ l ∈ C.feasible)
    (I : Institutions C) (S : Set C.Law)
    (hS : ∀ g l, (rel g).act l ∈ Contract.stepChecks C I S ↔ l ∈ Contract.stepChecks C I S) (g : G) :
    g • Contract.stepRights C I S = Contract.stepRights C I S := by
  ext l
  rw [Set.mem_smul_set_iff_inv_smul_mem, ← hrel, stepRights_relabel (rel g⁻¹) (hfeas g⁻¹) I S (hS g⁻¹)]

theorem step4_pick_fixed {G : Type*} [Group G] [MulAction G C.Law] (rel : G → Relabel C)
    (hrel : ∀ g l, (rel g).act l = g • l) (hfeas : ∀ g l, (rel g).act l ∈ C.feasible ↔ l ∈ C.feasible)
    (I : Institutions C) (S : Set C.Law)
    (hS : ∀ g l, (rel g).act l ∈ Contract.stepChecks C I S ↔ l ∈ Contract.stepChecks C I S)
    (f : Set C.Law → C.Law) (hf : ∀ (g : G) (T : Set C.Law), f (g • T) = g • f T) (g : G) :
    g • f (Contract.stepRights C I S) = f (Contract.stepRights C I S) :=
  FoundationAxioms.symmetric_pick_fixed f hf (stepRights_smul rel hrel hfeas I S hS g)

theorem step4_draw_uniform {G : Type*} [Group G] [MulAction G C.Law] (rel : G → Relabel C)
    (hrel : ∀ g l, (rel g).act l = g • l) (hfeas : ∀ g l, (rel g).act l ∈ C.feasible ↔ l ∈ C.feasible)
    (I : Institutions C) (S : Set C.Law)
    (hS : ∀ g l, (rel g).act l ∈ Contract.stepChecks C I S ↔ l ∈ Contract.stepChecks C I S)
    (μ : Set C.Law → C.Law → ℝ) (hμ : ∀ (g : G) (T : Set C.Law) (l : C.Law), μ (g • T) (g • l) = μ T l)
    (l0 : C.Law) [Fintype (MulAction.orbit G l0)]
    (hsum : ∑ a : MulAction.orbit G l0, μ (Contract.stepRights C I S) a = 1)
    (l : C.Law) (hl : l ∈ MulAction.orbit G l0) :
    μ (Contract.stepRights C I S) l = 1 / Fintype.card (MulAction.orbit G l0) :=
  FoundationAxioms.symmetric_draw_uniform (G := G) (α := MulAction.orbit G l0)
    (fun T a => μ T a.1) (fun g T a => by rw [MulAction.orbit.coe_smul]; exact hμ g T a.1)
    (stepRights_smul rel hrel hfeas I S hS) hsum ⟨l, hl⟩

end Relabelling

end Lex.FoundationAxioms2
