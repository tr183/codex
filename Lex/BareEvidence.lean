import Lex.BareDoubt
import Lex.SmallTable

namespace Lex.BareEvidence

open Finset Filter FiniteLots BareDoubt

section Rules

variable {W : World} {C : Contract W} {Θ : Type*} {A : Finset Θ} {p : Θ → C.State → ℝ} {n : ℕ}
  {pos : (Fin (n + 1) × Bool) ⊕ Unit → W.Being} {truth : C.State → Bool} {v u w y f x h z M c : ℝ} {refund : Bool}
  {lE : C.Law} {lP : (Fin (n + 1) → Bool) → C.Law}

def wt (v u w : ℝ) : (Fin (n + 1) × Bool) ⊕ Unit → ℝ
  | .inl (_, false) => v
  | .inl (_, true) => u
  | .inr _ => w

def levE (y f x z c : ℝ) (refund r : Bool) : (Fin (n + 1) × Bool) ⊕ Unit → ℝ
  | .inl (k, false) => if r then y - f else if k = 0 && !refund then y - c else y
  | .inl (_, true) => x
  | .inr _ => if refund && !r then z - c else z

def levP (y f x h z M : ℝ) (m : Fin (n + 1) → Bool) (r : Bool) : (Fin (n + 1) × Bool) ⊕ Unit → ℝ
  | .inl (k, false) => if m k then y - f else y
  | .inl (k, true) => if r && !m k then x - h else x
  | .inr _ => z - M

structure Case (C : Contract W) (lE : C.Law) (lP : (Fin (n + 1) → Bool) → C.Law)
    (pos : (Fin (n + 1) × Bool) ⊕ Unit → W.Being) (truth : C.State → Bool) (v u w y f x h z M c : ℝ) (refund : Bool) :
    Prop where
  inj : Function.Injective pos
  chance : ∀ i, C.chance (pos i) = wt v u w i
  holder : ∀ s i, C.welfare lE s (pos i) = levE y f x z c refund (truth s) i
  public_ : ∀ m s i, C.welfare (lP m) s (pos i) = levP y f x h z M m (truth s) i
  same : ∀ m s b, (∀ i, b ≠ pos i) → C.welfare lE s b = C.welfare (lP m) s b

noncomputable def harm (v u y f x h t : ℝ) : ℝ := u * (min x t - min (x - h) t) - v * (min y t - min (y - f) t)

abbrev Case.who (hC : Case C lE lP pos truth v u w y f x h z M c refund) : Finset W.Being := univ.map ⟨pos, hC.inj⟩

theorem inner_true (m : Fin (n + 1) → Bool) (t : ℝ) :
    ∑ i, wt v u w i * (min (levE y f x z c refund true i) t - min (levP y f x h z M m true i) t) =
      (∑ k, if m k then 0 else harm v u y f x h t) + w * (min z t - min (z - M) t) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool]
    rcases hm : m k <;> simp [wt, levE, levP, hm, harm]
    ring
  · simp [wt, levE, levP]

theorem inner_false (m : Fin (n + 1) → Bool) (t : ℝ) :
    ∑ i, wt v u w i * (min (levE y f x z c refund false i) t - min (levP y f x h z M m false i) t) =
      (∑ k, if m k then v * (min y t - min (y - f) t) else 0) + (w * (min z t - min (z - M) t) -
          if refund then w * (min z t - min (z - c) t) else v * (min y t - min (y - c) t)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : ∀ k : Fin (n + 1), ∑ i : Bool, wt (n := n) v u w (.inl (k, i)) *
      (min (levE y f x z c refund false (.inl (k, i))) t - min (levP y f x h z M m false (.inl (k, i))) t) =
      (if m k then v * (min y t - min (y - f) t) else 0) -
        if k = 0 then (if refund then 0 else v * (min y t - min (y - c) t)) else 0 := fun k => by
    rw [Fintype.sum_bool]
    by_cases hk : k = 0
    · subst hk
      rcases hm : m 0 <;> cases refund <;> simp [wt, levE, levP, hm] <;> ring
    · rcases hm : m k <;> simp [wt, levE, levP, hm, hk]
  rw [sum_congr rfl fun k _ => h1 k, sum_sub_distrib, sum_ite_eq']
  cases refund <;> simp [wt, levE, levP] <;> ring

theorem once_eq (hC : Case C lE lP pos truth v u w y f x h z M c refund) (m : Fin (n + 1) → Bool) (q : C.State → ℝ)
    (t : ℝ) : once C lE (lP m) hC.who q (fun a => min a t) = ∑ s ∈ C.states, q s *
      (if truth s then (∑ k, if m k then 0 else harm v u y f x h t) + w * (min z t - min (z - M) t)
        else (∑ k, if m k then v * (min y t - min (y - f) t) else 0) + (w * (min z t - min (z - M) t) -
          if refund then w * (min z t - min (z - c) t) else v * (min y t - min (y - c) t))) := by
  unfold once gain
  rw [sum_product]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_map]
  have h1 : ∀ i ∈ (univ : Finset ((Fin (n + 1) × Bool) ⊕ Unit)), q s * C.chance (pos i) *
      (min (C.welfare lE s (pos i)) t - min (C.welfare (lP m) s (pos i)) t) = q s * (wt v u w i *
        (min (levE y f x z c refund (truth s) i) t - min (levP y f x h z M m (truth s) i) t)) := fun i _ => by
    rw [hC.chance, hC.holder, hC.public_, mul_assoc]
  refine (sum_congr rfl h1).trans ?_
  rw [← mul_sum]
  congr 1
  rcases truth s
  · exact inner_false m t
  · exact inner_true m t

theorem once_certain (hC : Case C lE lP pos truth v u w y f x h z M c refund) {q : C.State → ℝ} (hq : ∀ s, 0 ≤ q s)
    (hN : ∀ s, 0 < q s → truth s = false) (t : ℝ) : once C lE (lP fun _ => false) hC.who q (fun a => min a t) =
      (∑ s ∈ C.states, q s) * (w * (min z t - min (z - M) t) -
        if refund then w * (min z t - min (z - c) t) else v * (min y t - min (y - c) t)) := by
  rw [once_eq, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rcases eq_or_lt_of_le (hq s) with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · simp [hN s h0]

section Main

variable (hC : Case C lE lP pos truth v u w y f x h z M c refund) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s)
  (hv : 0 < v) (hw : 0 < w) (hf : 0 ≤ f) (hM : 0 < M) (hright : ∀ t, 0 ≤ harm v u y f x h t)
  (hH : ∃ θ ∈ A, ∃ s, 0 < p θ s ∧ truth s = true)
include hC hp hv hw hf hM hright hH

theorem beats_of (hc : ∀ t, 0 ≤ w * (min z t - min (z - M) t) -
      if refund then w * (min z t - min (z - c) t) else v * (min y t - min (y - c) t)) (m : Fin (n + 1) → Bool) :
    AdmittedPriors.Beats C A p lE (lP m) := by
  have hz : ∀ t, 0 ≤ w * (min z t - min (z - M) t) := fun t =>
    mul_nonneg hw.le (sub_nonneg.2 (min_le_min_right t (by linarith)))
  have hterm : ∀ s t, 0 ≤ if truth s then (∑ k, if m k then 0 else harm v u y f x h t) + w * (min z t - min (z - M) t)
        else (∑ k, if m k then v * (min y t - min (y - f) t) else 0) + (w * (min z t - min (z - M) t) -
          if refund then w * (min z t - min (z - c) t) else v * (min y t - min (y - c) t)) := fun s t => by
    by_cases h1 : truth s = true
    · rw [ite_eq_left h1]
      exact add_nonneg (sum_nonneg fun k _ => by split_ifs; exacts [le_rfl, hright t]) (hz t)
    · rw [ite_eq_right h1]
      refine add_nonneg (sum_nonneg fun k _ => ?_) (hc t)
      split_ifs
      exacts [mul_nonneg hv.le (sub_nonneg.2 (min_le_min_right t (by linarith))), le_rfl]
  refine (beats_finite_iff (Q := hC.who) fun s b hb => hC.same m s b fun i hi => hb ?_).2 ⟨fun θ hθ t => ?_, ?_⟩
  · exact mem_map.2 ⟨i, mem_univ _, hi.symm⟩
  · rw [once_eq]
    exact sum_nonneg fun s _ => mul_nonneg (hp θ hθ s) (hterm s t)
  · obtain ⟨θ, hθ, s, hs, ht⟩ := hH
    refine ⟨θ, hθ, z, ?_⟩
    rw [once_eq]
    refine sum_pos' (fun s _ => mul_nonneg (hp θ hθ s) (hterm s z)) ⟨s, C.mem_states s, mul_pos hs ?_⟩
    rw [ht]
    refine add_pos_of_nonneg_of_pos (sum_nonneg fun k _ => by split_ifs; exacts [le_rfl, hright z]) (mul_pos hw ?_)
    rw [min_self, min_eq_left (by linarith)]
    linarith

omit hv hw hf hM hright hH in

theorem of_beats (hN : ∃ θ ∈ A, (∀ s, 0 < p θ s → truth s = false) ∧ ∃ s, 0 < p θ s)
    (hB : AdmittedPriors.Beats C A p lE (lP fun _ => false)) (t : ℝ) : 0 ≤ w * (min z t - min (z - M) t) -
      if refund then w * (min z t - min (z - c) t) else v * (min y t - min (y - c) t) := by
  obtain ⟨θ, hθ, hs, s, h0⟩ := hN
  have h1 := ((beats_finite_iff (Q := hC.who) fun s b hb => hC.same _ s b fun i hi => hb
    (mem_map.2 ⟨i, mem_univ _, hi.symm⟩)).1 hB).1 θ hθ t
  rw [once_certain hC (hp θ hθ) hs] at h1
  exact nonneg_of_mul_nonneg_right h1 (sum_pos' (fun s _ => hp θ hθ s) ⟨s, C.mem_states s, h0⟩)

end Main

theorem holder_beats_iff (hC : Case C lE lP pos truth v u w y f x h z M c false) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s)
    (hv : 0 < v) (hw : 0 < w) (hf : 0 ≤ f) (hM : 0 < M) (hc : 0 < c) (hright : ∀ t, 0 ≤ harm v u y f x h t)
    (hH : ∃ θ ∈ A, ∃ s, 0 < p θ s ∧ truth s = true)
    (hN : ∃ θ ∈ A, (∀ s, 0 < p θ s → truth s = false) ∧ ∃ s, 0 < p θ s) :
    (∀ m, AdmittedPriors.Beats C A p lE (lP m)) ↔ z - M ≤ y - c ∧ v * c ≤ w * min M (y - (z - M)) := by
  rw [← two_losers_iff hv hw hc hM]
  constructor
  · intro hB t
    have := of_beats hC hp hN (hB _) t
    simpa using this
  · intro h1 m
    exact beats_of hC hp hv hw hf hM hright hH (fun t => by simpa using h1 t) m

theorem refund_beats_iff (hC : Case C lE lP pos truth v u w y f x h z M c true) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s)
    (hv : 0 < v) (hw : 0 < w) (hf : 0 ≤ f) (hM : 0 < M) (hright : ∀ t, 0 ≤ harm v u y f x h t)
    (hH : ∃ θ ∈ A, ∃ s, 0 < p θ s ∧ truth s = true)
    (hN : ∃ θ ∈ A, (∀ s, 0 < p θ s → truth s = false) ∧ ∃ s, 0 < p θ s) :
    (∀ m, AdmittedPriors.Beats C A p lE (lP m)) ↔ c ≤ M := by
  constructor
  · intro hB
    have := of_beats hC hp hN (hB _) (max (z - c) (z - M) + |c| + |M|)
    have h1 := le_max_left (z - c) (z - M)
    have h2 := le_max_right (z - c) (z - M)
    have h3 := le_abs_self c
    have h4 := le_abs_self M
    have h5 := abs_nonneg c
    have h6 := abs_nonneg M
    rw [ite_eq_left rfl, ← mul_sub, sub_sub_sub_cancel_left, min_eq_left (by linarith), min_eq_left (by linarith)] at this
    have := nonneg_of_mul_nonneg_right this hw
    linarith
  · intro h1 m
    refine beats_of hC hp hv hw hf hM hright hH (fun t => ?_) m
    rw [ite_eq_left rfl, ← mul_sub, sub_sub_sub_cancel_left]
    exact mul_nonneg hw.le (sub_nonneg.2 (min_le_min_right t (by linarith)))

end Rules

section Errs

variable {v w y f z M c β : ℝ}

theorem errs_iff (hv : 0 < v) (hw : 0 < w) (hf : 0 < f) (hM : 0 < M) (hc : 0 < c) (hβ : 0 < β) :
    Weak univ ![v, v * β, w] ![y - c, y - f, z] ![y, y, z - M] ↔
      z - M ≤ y - c ∧ z - M ≤ y - f ∧ v * (c + β * f) ≤ w * min M (y - (z - M)) := by
  have h1 := many_losers_iff (ι := Fin 2) (P := univ) (v := ![v, v * β]) (c := ![c, f]) (y := y) (z := z) (w := w) (m := M)
    univ_nonempty (fun i _ => by fin_cases i <;> simp <;> positivity) hw (fun i _ => by fin_cases i <;> simpa) hM
  simp only [Fin.sum_univ_two, mem_univ, forall_true_left, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    and_assoc] at h1
  rw [weak_iff_upTo, show v * (c + β * f) = v * c + v * β * f by ring, ← h1]
  refine forall_congr' fun t => ?_
  rw [upTo, gain, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  constructor <;> intro h <;> linarith

theorem side_level_not_enough : (1 : ℝ) + 2 * 1 ≤ 3 ∧ (6 : ℝ) - 3 ≤ 4 - 1 ∧
    ¬ Weak univ ![(1 : ℝ), 1 * 2, 1] ![4 - 1, 4 - 1, 6] ![4, 4, 6 - 3] := by
  refine ⟨by norm_num, by norm_num, fun h => ?_⟩
  have := ((errs_iff one_pos one_pos one_pos (by norm_num) one_pos two_pos).1 h).2.2
  norm_num at this

theorem unable_fails (hv : 0 < v) (hw : 0 < w) (hf : 0 < f) (hM : 0 < M) (hc : 0 < c) {d e : ℝ} (hd : 0 ≤ d) (he : 0 < e)
    (he1 : e ≤ 1) : ∀ᶠ G : ℕ in atTop,
      ¬ Weak univ ![v, v * (d * (1 - e) + e * ((G : ℝ) - 1)), w] ![y - c, y - f, z] ![y, y, z - M] := by
  obtain ⟨N, hN⟩ := exists_nat_gt (w * M / (v * e * f) + 1)
  filter_upwards [eventually_ge_atTop (N + 2)] with G hG h
  have hG' : (N : ℝ) + 2 ≤ G := by exact_mod_cast hG
  have hvef : 0 < v * e * f := by positivity
  have h0 : 0 < w * M / (v * e * f) := by positivity
  have hβ : 0 < d * (1 - e) + e * ((G : ℝ) - 1) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hd (by linarith)) (mul_pos he (by linarith))
  have h1 := ((errs_iff hv hw hf hM hc hβ).1 h).2.2
  have h2 : w * min M (y - (z - M)) ≤ w * M := mul_le_mul_of_nonneg_left (min_le_left _ _) hw.le
  have h3 : w * M < v * e * f * ((G : ℝ) - 1) := by
    have := (div_lt_iff₀ hvef).1 (show w * M / (v * e * f) < (G : ℝ) - 1 by linarith)
    linarith
  have h4 : 0 ≤ v * f * (d * (1 - e)) := mul_nonneg (by positivity) (mul_nonneg hd (by linarith))
  nlinarith [mul_pos hv hc]

end Errs

section Shows

variable {F : Type*} {S : Finset F} {π val : F → ℝ} {r c : ℝ}

theorem unravel (hπ : ∀ a ∈ S, 0 < π a) (hr : ∑ a ∈ S, π a * val a = (∑ a ∈ S, π a) * r) (hs : ∀ a ∈ S, val a ≤ r)
    (hd : ∀ a, a ∉ S → r ≤ val a) (a : F) : (a ∈ S → r = val a) ∧ r ≤ val a := by
  have h0 : ∑ a ∈ S, π a * (val a - r) = 0 := by
    simp only [mul_sub, sum_sub_distrib, hr, sum_mul, sub_self]
  have h1 : ∀ a ∈ S, r = val a := fun a ha => by
    have h2 := (sum_eq_zero_iff_of_nonpos fun a ha =>
      mul_nonpos_of_nonneg_of_nonpos (hπ a ha).le (sub_nonpos.2 (hs a ha))).1 h0 a ha
    have := (mul_eq_zero.1 h2).resolve_left (hπ a ha).ne'
    linarith
  exact ⟨h1 a, by by_cases ha : a ∈ S; exacts [(h1 a ha).le, hd a ha]⟩

theorem silent_bound (hπ : ∀ a ∈ S, 0 < π a) (hr : ∑ a ∈ S, π a * val a = (∑ a ∈ S, π a) * r)
    (hs : ∀ a ∈ S, val a - c ≤ r) (hc : 0 ≤ c) :
    ∑ a ∈ S, π a * |val a - r| ≤ 2 * c * ∑ a ∈ S, π a := by
  have h0 : ∑ a ∈ S, π a * (val a - r) = 0 := by
    simp only [mul_sub, sum_sub_distrib, hr, sum_mul, sub_self]
  have h1 : ∑ a ∈ S, π a * |val a - r| = ∑ a ∈ S, π a * (2 * max (val a - r) 0) - ∑ a ∈ S, π a * (val a - r) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rcases le_total 0 (val a - r) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  rw [h1, h0, sub_zero, mul_sum]
  refine sum_le_sum fun a ha => ?_
  have : max (val a - r) 0 ≤ c := max_le (by linarith [hs a ha]) hc
  nlinarith [hπ a ha]

theorem own_gain : (1 : ℝ) - 2 < 0 ∧ (0 : ℝ) < 10 * 1 - 2 := by norm_num

theorem silence_excludes {a α : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hα : 0 < α) : ∃ n : ℕ, ∀ k, n ≤ k → (1 - a) ^ k < α := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hα (show 1 - a < 1 by linarith)
  exact ⟨n, fun k hk => (pow_le_pow_of_le_one (by linarith) (by linarith) hk).trans_lt hn⟩

theorem silence_iff {ι : Type*} {I : Finset ι} {z r : ι → ℝ} (hz : ∀ i ∈ I, 0 < z i) (hz1 : ∀ i ∈ I, z i ≤ 1)
    (hr1 : ∀ i ∈ I, r i ≤ 1) {α : ℝ} :
    (∃ n : ℕ, ∀ i ∈ I, r i + (1 - r i) * (1 - z i) ^ n < α) ↔ ∀ i ∈ I, r i < α := by
  constructor
  · rintro ⟨n, h⟩ i hi
    have : 0 ≤ (1 - r i) * (1 - z i) ^ n :=
      mul_nonneg (by linarith [hr1 i hi]) (pow_nonneg (by linarith [hz1 i hi]) n)
    linarith [h i hi]
  · intro h
    have h1 : ∀ i ∈ I, ∀ᶠ n : ℕ in atTop, r i + (1 - r i) * (1 - z i) ^ n < α := fun i hi => by
      have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1 - z i by linarith [hz1 i hi])
        (show 1 - z i < 1 by linarith [hz i hi])
      have h3 := (h2.const_mul (1 - r i)).const_add (r i)
      rw [mul_zero, add_zero] at h3
      exact h3.eventually_lt_const (h i hi)
    exact ((Filter.eventually_all_finset I).2 h1).exists

theorem silence_shows_nothing {α : ℝ} (hα : α ≤ 1) (k : ℕ) : ¬ (1 - (0 : ℝ)) ^ k < α := by
  rw [sub_zero, one_pow]; exact not_lt.2 hα

end Shows

namespace Example

open Lex.Checks.TwoOffices (world)

def pos : (Fin 1 × Bool) ⊕ Unit → Fin 5
  | .inl (_, false) => 0
  | .inl (_, true) => 1
  | .inr _ => 2

def back (b : Fin 5) : Option ((Fin 1 × Bool) ⊕ Unit) :=
  if b = 0 then some (.inl (0, false)) else if b = 1 then some (.inl (0, true)) else if b = 2 then some (.inr ()) else none

def w (refund : Bool) (l : Option (Fin 1 → Bool)) (s : Fin 3) (b : Fin 5) : ℝ :=
  match back b with
  | none => 9
  | some i => match l with
    | none => levE (n := 0) 9 1 5 10 1 refund (decide (s = 0)) i
    | some m => levP (n := 0) 9 1 5 4 10 3 m (decide (s = 0)) i

noncomputable abbrev con (refund : Bool) : Contract world := SmallTable.mk (w refund)

theorem back_pos (i : (Fin 1 × Bool) ⊕ Unit) : back (pos i) = some i := by
  rcases i with ⟨k, _ | _⟩ | _
  · rw [Subsingleton.elim k 0]; rfl
  · rw [Subsingleton.elim k 0]; rfl
  · rfl

theorem case (refund : Bool) : Case (n := 0) (con refund) none some pos (fun s : Fin 3 => decide (s = 0)) 1 1 1 9 1 5 4 10 3 1
    refund where
  inj i j h := Option.some.inj (by rw [← back_pos i, ← back_pos j, h])
  chance i := by rcases i with ⟨_, _ | _⟩ | _ <;> rfl
  holder s i := by show w refund none s (pos i) = _; simp only [w, back_pos]
  public_ m s i := by show w refund (some m) s (pos i) = _; simp only [w, back_pos]
  same m s b h := by
    have hb : back b = none := by
      by_contra hne
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hne
      refine h i ?_
      unfold back at hi
      split_ifs at hi with h0 h1 h2 <;> cases hi
      exacts [h0, h1, h2]
    show w refund none s b = w refund (some m) s b
    simp only [w, hb]

noncomputable def p (θ : Bool) (s : Fin 3) : ℝ := if s = 0 then (if θ then 1 / 2 else 0) else if s = 1 then 1 / 2 else 0

theorem p_nonneg (θ : Bool) (s : Fin 3) : 0 ≤ p θ s := by unfold p; split_ifs <;> norm_num

theorem both_win (refund : Bool) (m : Fin 1 → Bool) :
    AdmittedPriors.Beats (con refund) (univ : Finset Bool) p none (some m) := by
  have hright : ∀ t : ℝ, 0 ≤ harm 1 1 9 1 5 4 t := fun t =>
    sub_nonneg.2 ((two_losers_iff one_pos one_pos one_pos (by norm_num)).2 (by norm_num) t)
  have hH : ∃ θ ∈ (univ : Finset Bool), ∃ s : Fin 3, 0 < p θ s ∧ decide (s = 0) = true :=
    ⟨true, mem_univ _, 0, by norm_num [p], by simp⟩
  have hN : ∃ θ ∈ (univ : Finset Bool), (∀ s : Fin 3, 0 < p θ s → decide (s = 0) = false) ∧ ∃ s : Fin 3, 0 < p θ s :=
    ⟨false, mem_univ _, fun s hs => by
      refine decide_eq_false fun h0 => ?_
      rw [h0] at hs
      simp [p] at hs, 1, by norm_num [p]⟩
  cases refund
  · exact (holder_beats_iff (case false) (fun θ _ s => p_nonneg θ s) one_pos one_pos zero_le_one (by norm_num) one_pos hright hH
      hN).2 (by norm_num) m
  · exact (refund_beats_iff (case true) (fun θ _ s => p_nonneg θ s) one_pos one_pos zero_le_one (by norm_num) hright hH hN).2
      (by norm_num) m

end Example

end Lex.BareEvidence
