/-
Lex.StopLoss: the stop-loss test. Every chooser behind the veil weakly prefers one law to another exactly when every
cutoff chooser `min (·, t)` does, and only the finitely many welfare levels the two laws produce need to be tried as
cutoffs. New module; it edits no other.

WHAT IS DERIVED
1. For finite lotteries (`StopLoss.chooser_le_iff_stopLoss_of_breakpoints`, `StopLoss.chooser_le_iff_stopLoss`): for
   any finite set of positions with weights, every increasing concave valuation gives the outcomes `X` at least the
   weighted sum it gives `Y` exactly when, for every cutoff `t` among the values of `X` and `Y`, the weighted sum of
   `min (X i) t` is at least that of `min (Y i) t`. Strictly, for some chooser, exactly when strictly at some such
   cutoff (`StopLoss.exists_chooser_lt_iff`). The proof writes every chooser, on a finite set of levels, as a constant
   plus a non-negative combination of cutoff choosers (`StopLoss.chooser_repr`).
2. In every contract, at a fixed horizon (`Contract.value_le_iff_stopLoss`, `Contract.value_lt_iff_stopLoss`), with the
   contract's own probabilities of states and chances of beings, the cutoffs being the welfare levels the two laws
   give (`Contract.breaks`).
3. Over the long horizon, where every being belongs to a generation at most `T₀` (finitely many beings):
   `Contract.prefers_iff_stopLoss_at`, `Contract.superior_iff_stopLoss_at` and `Contract.justified_iff_stopLoss_at`
   reduce `Prefers`, `Superior` and `Justified` to finitely many linear inequalities at the horizon `T₀`;
   `Contract.prefers_iff_stopLoss` and `Contract.superior_iff_stopLoss` state the same with every real cutoff, for any
   finite set of beings. For any number of beings: the cutoff test is necessary (`Contract.stopLoss_of_prefers`), and
   sufficient when it holds over every long enough horizon uniformly in the cutoff
   (`Contract.prefers_of_stopLoss_uniform`).
4. Fixed shifts from unequal starting levels (`Bridges.Shift`), any number of shifted beings: the threshold conditions
   are necessary and sufficient (`StopLoss.Shift.prefers_iff_thresholds`, `StopLoss.Shift.superior_iff_thresholds`).
   Before, only necessity was derived (`Bridges.Shift.thresholds`), and sufficiency only for two beings.
5. A model (`StopLoss.Models.three_superior`): three beings, outcomes `(1, 2, 4)` against `(0, 3, 3)`. Neither is
   better for every being, neither is an equalization of the other, the means differ; the five cutoffs show that
   every chooser weakly prefers the first and the utilitarian strictly, so the second is not justified.

ARTICLES SUPPORTED. Every status that reads "every chooser" asserts `Prefers`, `Superior` or `Justified`; items 1–3
give each such claim between two laws an exact, finite test. Item 4 makes exact the fixed-shift step of the core's
bridges (`Lex.Bridges`, section 4), on which the articles that compare beings of unequal chances draw.

NOT DERIVED HERE
- With infinitely many beings, the cutoff test at each cutoff over every long enough horizon (with the horizon
  depending on the cutoff) is not shown sufficient: the long-horizon quantifier and the cutoff do not commute
  uniformly. The uniform form is sufficient (item 3).
-/
import Lex.Bridges

open Finset Filter

namespace Lex

namespace StopLoss

/-! ## 1. Finite lotteries -/

/-- **Every chooser is a sum of cutoffs on a finite set of levels.** On any finite set `P` of welfare levels, a
chooser `φ` agrees with `c + ∑ t ∈ P, a t * min x t` for some constant `c` and weights `a t ≥ 0`. (The third
conjunct is the slope bound that carries the induction.) -/
theorem chooser_repr (φ : ℝ → ℝ) (hφ : Chooser φ) (P : Finset ℝ) :
    ∃ c : ℝ, ∃ a : ℝ → ℝ, (∀ t ∈ P, 0 ≤ a t) ∧
      (∀ x ∈ P, φ x = c + ∑ t ∈ P, a t * min x t) ∧
      (∀ y q, q ∈ P → (∀ q' ∈ P, q ≤ q') → y < q →
        ((∑ t ∈ P, a t) - a q) * (q - y) ≤ φ q - φ y) := by
  induction P using Finset.induction_on_min with
  | empty => exact ⟨0, 0, by simp, by simp, by simp⟩
  | insert m Q hmQ ih =>
    obtain ⟨c, a, ha, hrep, hinv⟩ := ih
    have hmQ' : m ∉ Q := fun h => lt_irrefl m (hmQ m h)
    rcases Q.eq_empty_or_nonempty with rfl | hne
    · refine ⟨φ m, 0, by simp, ?_, ?_⟩
      · intro x hx; simp at hx; subst hx; simp
      · intro y q hq _ hyq
        simp at hq; subst hq
        have := hφ.1 hyq.le
        simp; linarith
    · set q0 := Q.min' hne with hq0
      have hq0Q : q0 ∈ Q := Q.min'_mem hne
      have hq0le : ∀ t ∈ Q, q0 ≤ t := fun t ht => Q.min'_le t ht
      have hmq0 : m < q0 := hmQ q0 hq0Q
      set δ := (φ q0 - φ m) / (q0 - m) with hδ
      have hδm : δ * (q0 - m) = φ q0 - φ m := div_mul_cancel₀ _ (by linarith)
      set A := ∑ t ∈ Q, a t with hA
      set d := δ - A with hd
      let a' : ℝ → ℝ := fun t => if t = m then 0 else a t + if t = q0 then d else 0
      have hsum : ∀ g : ℝ → ℝ, ∑ t ∈ insert m Q, a' t * g t =
          ∑ t ∈ Q, a t * g t + d * g q0 := by
        intro g
        rw [sum_insert hmQ']
        have h1 : ∑ t ∈ Q, a' t * g t = ∑ t ∈ Q, (a t * g t + (if t = q0 then d * g t else 0)) := by
          refine sum_congr rfl fun t ht => ?_
          have : t ≠ m := fun h => hmQ' (h ▸ ht)
          simp only [a', this, ↓reduceIte]
          split_ifs <;> ring
        rw [h1, sum_add_distrib, sum_ite_eq' Q q0]
        simp only [hq0Q, ↓reduceIte]
        simp [a']
      have hφq0 : φ q0 = c + A * q0 := by
        rw [hrep q0 hq0Q, hA, sum_mul]
        congr 1
        exact sum_congr rfl fun t ht => by rw [min_eq_left (hq0le t ht)]
      refine ⟨c - d * q0, a', ?_, ?_, ?_⟩
      · intro t ht
        simp only [a']
        split_ifs with h1 h2
        · exact le_refl _
        · subst h2
          have key := hinv m q0 hq0Q hq0le hmq0
          have : (A - a q0) ≤ δ := by
            have hpos : 0 < q0 - m := by linarith
            rw [← hδm] at key
            exact le_of_mul_le_mul_right key hpos
          linarith
        · rcases mem_insert.1 ht with h | h
          · exact absurd h h1
          · simpa using ha t h
      · intro x hx
        rw [hsum (fun t => min x t)]
        rcases mem_insert.1 hx with rfl | hxQ
        · have e1 : ∑ t ∈ Q, a t * min x t = A * x := by
            rw [hA, sum_mul]
            exact sum_congr rfl fun t ht => by rw [min_eq_left (hmQ t ht).le]
          rw [e1, min_eq_left hmq0.le]
          have : φ x = φ q0 - δ * (q0 - x) := by linarith
          rw [this, hφq0, hd]; ring
        · rw [min_eq_right (hq0le x hxQ), hrep x hxQ]; ring
      · intro y q hq hqmin hyq
        have hqm : q = m := le_antisymm (hqmin m (mem_insert_self m Q))
          (by rcases mem_insert.1 hq with h | h
              · exact h.ge
              · exact (hmQ q h).le)
        subst hqm
        have hs := hsum (fun _ => 1)
        simp only [mul_one] at hs
        have ha'm : a' q = 0 := by simp [a']
        rw [hs, ha'm, ← hA, hd, sub_zero]
        have hconc := hφ.2.slope_anti_adjacent (Set.mem_univ y) (Set.mem_univ q0) hyq hmq0
        rw [← hδ] at hconc
        have hpos : 0 < q - y := by linarith
        rw [le_div_iff₀ hpos] at hconc
        linarith

/-- The weighted sum of a sum of cutoffs, rearranged. -/
theorem sum_repr {ι : Type*} (S : Finset ι) (w : ι → ℝ) (P : Finset ℝ) (c : ℝ) (a : ℝ → ℝ)
    (Z : ι → ℝ) :
    ∑ i ∈ S, w i * (c + ∑ t ∈ P, a t * min (Z i) t) =
      c * ∑ i ∈ S, w i + ∑ t ∈ P, a t * ∑ i ∈ S, w i * min (Z i) t := by
  simp only [mul_add, sum_add_distrib, mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · rw [sum_comm]; exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => by ring

/-- **The cutoffs at the breakpoints suffice.** If at every cutoff `t` among the values of `X` and `Y` the weighted sum
of `min (X i) t` is at least that of `min (Y i) t`, every chooser values `X` at least as highly as `Y`. -/
theorem chooser_le_of_breakpoints {ι : Type*} (S : Finset ι) (w : ι → ℝ) (X Y : ι → ℝ)
    (h : ∀ t ∈ S.image X ∪ S.image Y,
      ∑ i ∈ S, w i * min (Y i) t ≤ ∑ i ∈ S, w i * min (X i) t) :
    ∀ φ, Chooser φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i) := by
  intro φ hφ
  obtain ⟨c, a, ha, hrep, -⟩ := chooser_repr φ hφ (S.image X ∪ S.image Y)
  have eX : ∑ i ∈ S, w i * φ (X i) =
      ∑ i ∈ S, w i * (c + ∑ t ∈ S.image X ∪ S.image Y, a t * min (X i) t) :=
    sum_congr rfl fun i hi => by
      rw [hrep (X i) (mem_union_left _ (mem_image_of_mem X hi))]
  have eY : ∑ i ∈ S, w i * φ (Y i) =
      ∑ i ∈ S, w i * (c + ∑ t ∈ S.image X ∪ S.image Y, a t * min (Y i) t) :=
    sum_congr rfl fun i hi => by
      rw [hrep (Y i) (mem_union_right _ (mem_image_of_mem Y hi))]
  rw [eX, eY, sum_repr, sum_repr]
  have hle : ∑ t ∈ S.image X ∪ S.image Y, a t * ∑ i ∈ S, w i * min (Y i) t ≤
      ∑ t ∈ S.image X ∪ S.image Y, a t * ∑ i ∈ S, w i * min (X i) t :=
    sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (h t ht) (ha t ht)
  linarith

/-- **The stop-loss test, at the breakpoints** (finite lotteries). Every chooser values the outcomes `X` at least as
highly as `Y` exactly when every cutoff among their values does. -/
theorem chooser_le_iff_stopLoss_of_breakpoints {ι : Type*} (S : Finset ι) (w : ι → ℝ) (X Y : ι → ℝ) :
    (∀ φ, Chooser φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i)) ↔
    (∀ t ∈ S.image X ∪ S.image Y,
      ∑ i ∈ S, w i * min (Y i) t ≤ ∑ i ∈ S, w i * min (X i) t) :=
  ⟨fun h t _ => h _ (chooser_min t), chooser_le_of_breakpoints S w X Y⟩

/-- **The stop-loss test, every cutoff** (finite lotteries). -/
theorem chooser_le_iff_stopLoss {ι : Type*} (S : Finset ι) (w : ι → ℝ) (X Y : ι → ℝ) :
    (∀ φ, Chooser φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i)) ↔
    (∀ t, ∑ i ∈ S, w i * min (Y i) t ≤ ∑ i ∈ S, w i * min (X i) t) :=
  ⟨fun h t => h _ (chooser_min t), fun h => chooser_le_of_breakpoints S w X Y fun t _ => h t⟩

/-- **Some chooser strictly exactly when some cutoff strictly** (finite lotteries). Some chooser values `X` strictly
above `Y` exactly when some cutoff among their values does. -/
theorem exists_chooser_lt_iff {ι : Type*} (S : Finset ι) (w : ι → ℝ) (X Y : ι → ℝ) :
    (∃ φ, Chooser φ ∧ ∑ i ∈ S, w i * φ (Y i) < ∑ i ∈ S, w i * φ (X i)) ↔
    (∃ t ∈ S.image X ∪ S.image Y,
      ∑ i ∈ S, w i * min (Y i) t < ∑ i ∈ S, w i * min (X i) t) := by
  refine ⟨fun ⟨φ, hφ, hlt⟩ => ?_, fun ⟨t, _, ht⟩ => ⟨_, chooser_min t, ht⟩⟩
  by_contra hno
  push Not at hno
  have := chooser_le_of_breakpoints S w Y X (fun t ht => hno t (by rwa [union_comm])) φ hφ
  linarith

end StopLoss

/-! ## 2. In a contract, at a fixed horizon -/

namespace Contract

variable {W : World} {C : Contract W}

/-- **The breakpoints of two laws at the horizon `T`**: the welfare levels the laws `l` and `l'` give the beings of
generations up to `T` in the states. -/
noncomputable def breaks (C : Contract W) (T : ℕ) (l l' : C.Law) : Finset ℝ :=
  (C.states ×ˢ W.upto T).image (fun p => C.welfare l p.1 p.2) ∪
    (C.states ×ˢ W.upto T).image (fun p => C.welfare l' p.1 p.2)

/-- The veil's value as one weighted sum over the positions (a state and a being). -/
theorem value_eq_sum_prod (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = ∑ p ∈ C.states ×ˢ W.upto T, C.prob p.1 * C.chance p.2 * φ (C.welfare l p.1 p.2) := by
  rw [Contract.value, Finset.sum_product]

/-- **The stop-loss test for two laws at a fixed horizon** (any contract, the contract's probabilities and chances).
Every chooser values `l` at least as highly as `l'` over the horizon `T` exactly when every cutoff chooser
`min (·, t)` does, for `t` among the welfare levels the two laws give. -/
theorem value_le_iff_stopLoss (T : ℕ) (l l' : C.Law) :
    (∀ φ, Chooser φ → C.value T φ l' ≤ C.value T φ l) ↔
      ∀ t ∈ C.breaks T l l', C.value T (fun x => min x t) l' ≤ C.value T (fun x => min x t) l := by
  simp only [value_eq_sum_prod]
  exact StopLoss.chooser_le_iff_stopLoss_of_breakpoints _ _ _ _

/-- The same with every real cutoff. -/
theorem value_le_iff_stopLoss' (T : ℕ) (l l' : C.Law) :
    (∀ φ, Chooser φ → C.value T φ l' ≤ C.value T φ l) ↔
      ∀ t, C.value T (fun x => min x t) l' ≤ C.value T (fun x => min x t) l := by
  simp only [value_eq_sum_prod]
  exact StopLoss.chooser_le_iff_stopLoss _ _ _ _

/-- **Some chooser strictly, at a fixed horizon, exactly when some cutoff at a breakpoint strictly.** -/
theorem value_lt_iff_stopLoss (T : ℕ) (l l' : C.Law) :
    (∃ φ, Chooser φ ∧ C.value T φ l' < C.value T φ l) ↔
      ∃ t ∈ C.breaks T l l', C.value T (fun x => min x t) l' < C.value T (fun x => min x t) l := by
  simp only [value_eq_sum_prod]
  exact StopLoss.exists_chooser_lt_iff _ _ _ _

/-! ## 3. Over the long horizon -/

/-- Where every being belongs to a generation at most `T₀`, the positions behind the veil are the same at every
horizon from `T₀` on. -/
theorem upto_eq_of_gen_le {T₀ : ℕ} (hT₀ : ∀ b, W.gen b ≤ T₀) {T : ℕ} (hT : T₀ ≤ T) :
    W.upto T = W.upto T₀ := by
  ext b
  simp only [World.mem_upto]
  exact ⟨fun _ => hT₀ b, fun _ => (hT₀ b).trans hT⟩

/-- Where every being belongs to a generation at most `T₀`, the veil's value is the same at every horizon from `T₀`
on. -/
theorem value_eq_of_gen_le {T₀ : ℕ} (hT₀ : ∀ b, W.gen b ≤ T₀) {T : ℕ} (hT : T₀ ≤ T) (φ : ℝ → ℝ)
    (l : C.Law) :
    C.value T φ l = C.value T₀ φ l := by
  unfold Contract.value
  rw [upto_eq_of_gen_le hT₀ hT]

/-- With finitely many beings, some generation bounds them all. -/
theorem exists_gen_bound [Finite W.Being] : ∃ T₀, ∀ b, W.gen b ≤ T₀ := by
  have := Fintype.ofFinite W.Being
  exact ⟨Finset.univ.sup W.gen, fun b => Finset.le_sup (Finset.mem_univ b)⟩

/-- Where the values settle from `T₀` on, an inequality over every long enough horizon holds at `T₀`. -/
theorem le_at_of_eventually {T₀ : ℕ} (hT₀ : ∀ b, W.gen b ≤ T₀) {φ ψ : ℝ → ℝ} {l l' : C.Law}
    (h : ∀ᶠ T in atTop, C.value T φ l' ≤ C.value T ψ l) : C.value T₀ φ l' ≤ C.value T₀ ψ l := by
  obtain ⟨T, hT, hle⟩ := ((eventually_ge_atTop T₀).and h).exists
  rwa [value_eq_of_gen_le hT₀ hT, value_eq_of_gen_le hT₀ hT] at hle

/-- As `le_at_of_eventually`, strictly. -/
theorem lt_at_of_eventually {T₀ : ℕ} (hT₀ : ∀ b, W.gen b ≤ T₀) {φ : ℝ → ℝ} {l l' : C.Law}
    (h : ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l) : C.value T₀ φ l' < C.value T₀ φ l := by
  obtain ⟨T, hT, hle⟩ := ((eventually_ge_atTop T₀).and h).exists
  rwa [value_eq_of_gen_le hT₀ hT, value_eq_of_gen_le hT₀ hT] at hle

/-- **`Prefers` is the stop-loss test at finitely many cutoffs** (every being in a generation at most `T₀`). Every
chooser behind the veil weakly prefers `l` to `l'` exactly when, at the horizon `T₀`, every cutoff chooser
`min (·, t)` does, for `t` among the welfare levels the two laws give: finitely many linear inequalities. -/
theorem prefers_iff_stopLoss_at {T₀ : ℕ} (hT₀ : ∀ b, W.gen b ≤ T₀) (l l' : C.Law) :
    C.Prefers l l' ↔
      ∀ t ∈ C.breaks T₀ l l', C.value T₀ (fun x => min x t) l' ≤ C.value T₀ (fun x => min x t) l := by
  rw [← value_le_iff_stopLoss]
  refine ⟨fun h φ hφ => le_at_of_eventually hT₀ (h.apply φ hφ), fun h => ?_⟩
  refine (eventually_ge_atTop T₀).mono fun T hT φ hφ => ?_
  rw [value_eq_of_gen_le hT₀ hT, value_eq_of_gen_le hT₀ hT]
  exact h φ hφ

/-- **`Superior` is the stop-loss test at finitely many cutoffs, one of them strict** (every being in a generation at
most `T₀`). -/
theorem superior_iff_stopLoss_at {T₀ : ℕ} (hT₀ : ∀ b, W.gen b ≤ T₀) (l l' : C.Law) :
    C.Superior l l' ↔
      (∀ t ∈ C.breaks T₀ l l', C.value T₀ (fun x => min x t) l' ≤ C.value T₀ (fun x => min x t) l) ∧
      ∃ t ∈ C.breaks T₀ l l', C.value T₀ (fun x => min x t) l' < C.value T₀ (fun x => min x t) l := by
  unfold Contract.Superior
  rw [prefers_iff_stopLoss_at hT₀, ← value_lt_iff_stopLoss]
  refine and_congr_right fun _ => ⟨fun ⟨φ, hφ, h⟩ => ⟨φ, hφ, lt_at_of_eventually hT₀ h⟩,
    fun ⟨φ, hφ, h⟩ => ⟨φ, hφ, (eventually_ge_atTop T₀).mono fun T hT => ?_⟩⟩
  rw [value_eq_of_gen_le hT₀ hT, value_eq_of_gen_le hT₀ hT]
  exact h

/-- **`Justified` by the stop-loss test** (every being in a generation at most `T₀`): a feasible law is justified
exactly when no feasible law passes the test against it with one cutoff strict. -/
theorem justified_iff_stopLoss_at {T₀ : ℕ} (hT₀ : ∀ b, W.gen b ≤ T₀) (l : C.Law) :
    C.Justified l ↔ l ∈ C.feasible ∧ ∀ l' ∈ C.feasible,
      ¬ ((∀ t ∈ C.breaks T₀ l' l, C.value T₀ (fun x => min x t) l ≤ C.value T₀ (fun x => min x t) l') ∧
        ∃ t ∈ C.breaks T₀ l' l, C.value T₀ (fun x => min x t) l < C.value T₀ (fun x => min x t) l') := by
  unfold Contract.Justified
  simp only [superior_iff_stopLoss_at hT₀]

/-- **`Prefers` is the stop-loss test, every cutoff** (finitely many beings): every chooser weakly prefers `l` to
`l'` exactly when every cutoff chooser `min (·, t)` does. -/
theorem prefers_iff_stopLoss [Finite W.Being] (l l' : C.Law) :
    C.Prefers l l' ↔
      ∀ t, ∀ᶠ T in atTop, C.value T (fun x => min x t) l' ≤ C.value T (fun x => min x t) l := by
  obtain ⟨T₀, hT₀⟩ := exists_gen_bound (W := W)
  refine ⟨fun h t => h.apply _ (chooser_min t), fun h => ?_⟩
  rw [prefers_iff_stopLoss_at hT₀]
  exact fun t _ => le_at_of_eventually hT₀ (h t)

/-- **`Superior` is the stop-loss test, every cutoff, one strict** (finitely many beings). -/
theorem superior_iff_stopLoss [Finite W.Being] (l l' : C.Law) :
    C.Superior l l' ↔
      (∀ t, ∀ᶠ T in atTop, C.value T (fun x => min x t) l' ≤ C.value T (fun x => min x t) l) ∧
      ∃ t, ∀ᶠ T in atTop, C.value T (fun x => min x t) l' < C.value T (fun x => min x t) l := by
  obtain ⟨T₀, hT₀⟩ := exists_gen_bound (W := W)
  unfold Contract.Superior
  rw [← prefers_iff_stopLoss]
  refine and_congr_right fun _ => ⟨fun ⟨φ, hφ, h⟩ => ?_, fun ⟨t, ht⟩ => ⟨_, chooser_min t, ht⟩⟩
  obtain ⟨t, -, ht⟩ := (value_lt_iff_stopLoss T₀ l l').1 ⟨φ, hφ, lt_at_of_eventually hT₀ h⟩
  refine ⟨t, (eventually_ge_atTop T₀).mono fun T hT => ?_⟩
  rw [value_eq_of_gen_le hT₀ hT, value_eq_of_gen_le hT₀ hT]
  exact ht

/-- **The cutoff test is necessary** (any number of beings). -/
theorem stopLoss_of_prefers {l l' : C.Law} (h : C.Prefers l l') (t : ℝ) :
    ∀ᶠ T in atTop, C.value T (fun x => min x t) l' ≤ C.value T (fun x => min x t) l :=
  h.apply _ (chooser_min t)

/-- **The cutoff test, uniform in the cutoff, is sufficient** (any number of beings): if over every long enough
horizon every cutoff chooser weakly prefers `l`, every chooser does. -/
theorem prefers_of_stopLoss_uniform {l l' : C.Law}
    (h : ∀ᶠ T in atTop, ∀ t, C.value T (fun x => min x t) l' ≤ C.value T (fun x => min x t) l) :
    C.Prefers l l' :=
  h.mono fun T hT φ hφ => (value_le_iff_stopLoss' T l l').2 hT φ hφ

end Contract

/-! ## 4. Fixed shifts: the threshold conditions are exact for any number of beings -/

namespace StopLoss.Shift

open Bridges

variable {W : World} {C : Contract W} {l l' : C.Law} (H : Bridges.Shift C l l')

/-- The rise of a valuation over the shifted beings, as a difference of two weighted sums. -/
theorem rise_eq (φ : ℝ → ℝ) :
    H.rise φ = ∑ b ∈ H.G, C.chance b * φ (H.base b + H.gain b) - ∑ b ∈ H.G, C.chance b * φ (H.base b) := by
  rw [Bridges.Shift.rise, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **Fixed shifts: the threshold conditions are necessary and sufficient, any number of beings** (exact form of
`Bridges.Shift.thresholds`). Every chooser weakly prefers the shifted law exactly when at every threshold `x` the
chance-weighted sum of `min (base b + gain b) x − min (base b) x` over the shifted beings is not negative. -/
theorem prefers_iff_thresholds [Nonempty C.State] :
    C.Prefers l l' ↔ ∀ x, 0 ≤ ∑ b ∈ H.G, C.chance b * (min (H.base b + H.gain b) x - min (H.base b) x) := by
  rw [H.prefers_iff]
  have k := StopLoss.chooser_le_iff_stopLoss H.G C.chance (fun b => H.base b + H.gain b) H.base
  have e : ∀ x, ∑ b ∈ H.G, C.chance b * (min (H.base b + H.gain b) x - min (H.base b) x) =
      ∑ b ∈ H.G, C.chance b * min (H.base b + H.gain b) x - ∑ b ∈ H.G, C.chance b * min (H.base b) x :=
        fun x => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [rise_eq, e, sub_nonneg]
  exact k

/-- The same, with the thresholds only at the starting and shifted levels: finitely many inequalities. -/
theorem prefers_iff_thresholds_of_breakpoints [Nonempty C.State] :
    C.Prefers l l' ↔ ∀ x ∈ H.G.image (fun b => H.base b + H.gain b) ∪ H.G.image H.base,
      0 ≤ ∑ b ∈ H.G, C.chance b * (min (H.base b + H.gain b) x - min (H.base b) x) := by
  rw [H.prefers_iff]
  have k := StopLoss.chooser_le_iff_stopLoss_of_breakpoints H.G C.chance (fun b => H.base b + H.gain b) H.base
  have e : ∀ x, ∑ b ∈ H.G, C.chance b * (min (H.base b + H.gain b) x - min (H.base b) x) =
      ∑ b ∈ H.G, C.chance b * min (H.base b + H.gain b) x - ∑ b ∈ H.G, C.chance b * min (H.base b) x :=
        fun x => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [rise_eq, e, sub_nonneg]
  exact k

/-- **Fixed shifts: superiority, exactly, any number of beings.** The shifted law is superior exactly when every
threshold condition holds and one holds strictly. -/
theorem superior_iff_thresholds [Nonempty C.State] :
    C.Superior l l' ↔
      (∀ x, 0 ≤ ∑ b ∈ H.G, C.chance b * (min (H.base b + H.gain b) x - min (H.base b) x)) ∧
      ∃ x, 0 < ∑ b ∈ H.G, C.chance b * (min (H.base b + H.gain b) x - min (H.base b) x) := by
  unfold Contract.Superior
  rw [prefers_iff_thresholds H]
  have hm := Contract.mass_pos (C := C)
  have e : ∀ x, ∑ b ∈ H.G, C.chance b * (min (H.base b + H.gain b) x - min (H.base b) x) =
      H.rise (fun y => min y x) := fun x => rfl
  refine and_congr_right fun _ => ⟨fun ⟨φ, hφ, h⟩ => ?_, fun ⟨x, hx⟩ => ?_⟩
  · have hpos : 0 < H.rise φ := by
      obtain ⟨T, h1, h2⟩ := (h.and (H.value_sub φ)).exists
      have : 0 < Contract.mass C * H.rise φ := by linarith
      exact pos_of_mul_pos_right this hm.le
    rw [rise_eq] at hpos
    obtain ⟨x, -, hx⟩ := (StopLoss.exists_chooser_lt_iff H.G C.chance (fun b => H.base b + H.gain b) H.base).1
      ⟨φ, hφ, by linarith⟩
    refine ⟨x, ?_⟩
    rw [e, rise_eq]
    linarith
  · refine ⟨fun y => min y x, chooser_min x, (H.value_sub (fun y => min y x)).mono fun T hT => ?_⟩
    rw [← e x] at hT
    have : 0 < Contract.mass C * ∑ b ∈ H.G, C.chance b * (min (H.base b + H.gain b) x - min (H.base b) x) :=
      mul_pos hm hx
    linarith

end StopLoss.Shift

/-! ## 5. A model: the test decides a comparison no unanimity, equalization or mean argument settles -/

namespace StopLoss.Models

open Worlds.Gen3 (world B3 econS econS_value econS_badMinority)

/-- Two laws for the three beings of the model world, the same in every state: law `true` gives `(1, 2, 4)`, law
`false` gives `(0, 3, 3)`. -/
noncomputable def w3 (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then ![1, 2, 4] b else ![0, 3, 3] b

/-- The contract with both laws feasible. -/
noncomputable abbrev c3 : Contract world := econS Bool Set.univ w3

instance : Finite world.Being := inferInstanceAs (Finite B3)

/-- The cutoff sums: at every cutoff `t`, `(1, 2, 4)` is at least `(0, 3, 3)`. -/
theorem cutoff_le (t : ℝ) : min 0 t + min 3 t + min 3 t ≤ min 1 t + min 2 t + min 4 t := by
  simp only [min_def]
  split_ifs <;> linarith

/-- **Every chooser weakly prefers `(1, 2, 4)` to `(0, 3, 3)`, the utilitarian strictly** (by the stop-loss test),
though being 1 is worse off under it (so no argument from every being's gain applies) and it is not an equalization
of the other law. So `(0, 3, 3)` is not justified. G3 holds. -/
theorem three_superior :
    c3.Superior true false ∧ ¬ c3.Justified false ∧ c3.welfare true 0 1 < c3.welfare false 0 1 ∧
      BadMinority c3 := by
  have hsup : c3.Superior true false := by
    rw [Contract.superior_iff_stopLoss]
    refine ⟨fun t => (eventually_ge_atTop 1).mono fun T hT => ?_, 4, (eventually_ge_atTop 1).mono fun T hT => ?_⟩
    · rw [econS_value hT, econS_value hT]
      simp only [Fin.sum_univ_three, w3]
      norm_num
      linarith [cutoff_le t]
    · rw [econS_value hT, econS_value hT]
      simp only [Fin.sum_univ_three, w3]
      norm_num
  refine ⟨hsup, Contract.not_justified_of_superior (Set.mem_univ _) hsup, ?_, econS_badMinority⟩
  show w3 true 0 1 < w3 false 0 1
  norm_num [w3]

end StopLoss.Models

end Lex

