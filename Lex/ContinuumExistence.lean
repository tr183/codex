/-
Lex.ContinuumExistence: justified laws on a compact menu (Volume 01, Part I.D: "no existence theorem for infinite
menus, under compactness, continuity, or any other condition, has been derived").

`Contract.exists_justified` needs a finite menu, and `Existence.infinite_no_justified` shows the finiteness cannot
simply be dropped: infinitely many feasible laws, each beaten by the next. On a compact menu with continuous welfare the
gap closes, by one chooser that no superior law can tie.

**The method.** A law superior to another is weakly preferred by every chooser and strictly by some. A maximiser of
one fixed chooser's value could still be beaten by a law the chooser ranks equal (the utilitarian cannot see a transfer
from the better off to the worse off: `strict_concavity_needed`). A strictly increasing, strictly concave chooser `φ₀`
cannot be tied so:

1. **Every chooser is a sum of thresholds on finitely many outcomes** (`chooser_rep`). On a finite set `s` of
   outcomes, a chooser is `c + ∑ d z · min x z` over the outcomes `z` above the least one, with `d z ≥ 0`; for a
   strictly increasing, strictly concave chooser every `d z > 0`.
2. **The threshold criterion** (`dominance_weak`): if every threshold chooser `min (·, t)` weakly prefers `y` to `x`
   (two weighted lotteries over the same positions), every chooser does.
3. **No tie with a strictly concave chooser** (`dominance_strict`): if moreover some chooser strictly prefers `y`, then
   `φ₀` strictly prefers it.
4. In the contract (`value_le_of_thresholds`, `value_lt_of_dominates`), at one horizon.

**Horizons.** The veil compares laws over every long enough horizon. On a menu whose laws give the same welfare to
every being beyond some generation `T₀` (`AgreeBeyond`; a world with finitely many generations is the case where
nothing lies beyond), superiority is decided at `T₀` (`superior_iff_at`). The proof uses only that a preference gives
each chooser's eventual preference and that a preference past one horizon for all choosers is a preference
(`eventually_of_prefers`, `prefers_of_ge`), which hold of the core's uniform order (horizon before chooser) and
held of the earlier pointwise one: the results of §5 do not depend on the order.

**Results.**
- `justified_or_beaten_of_compact`: on a compact menu of laws (any topological space of laws, a compact set of
  parameters in `ℝⁿ` among them) with welfare continuous in the law, agreeing beyond `T₀`, every feasible law is
  justified or beaten by a justified law (the external stability of `Contract.exists_justified_above`).
- `exists_justified_of_compact`: a justified law exists on every such nonempty menu.
- `maximiser_justified_at`: on such a menu, a maximiser of `φ₀`'s value at `T₀` is justified, for every strictly
  increasing, strictly concave chooser `φ₀` (`φexp : x ↦ -exp (-x)` is one, `φexp_strict`).
- Without agreement beyond a horizon (infinitely many generations, laws differing in all of them), the honest variant,
  for the core's uniform order (`USuperior`, `superior_iff_uSuperior`): a feasible law that maximises `φ₀`'s value
  over the menu at every long enough horizon is justified (`justified_of_maximiser`, `not_uSuperior_of_maximiser`).
  Whether such a law exists on a compact menu is not derived: maximisers at different horizons may differ.

Imports Lex.Axioms only.
-/
import Lex.Axioms

open Finset Filter

namespace Lex.ContinuumExistence

/-! ## 1. Every chooser is a sum of thresholds on finitely many outcomes -/

/-- The property `chooser_rep` proves of every finite set, by induction on its least element. -/
def RepProp (φ : ℝ → ℝ) (s : Finset ℝ) : Prop :=
  ∀ hs : s.Nonempty, ∃ c : ℝ, ∃ d : ℝ → ℝ, (∀ z, 0 ≤ d z) ∧
    ((StrictMono φ ∧ StrictConcaveOn ℝ Set.univ φ) → ∀ z ∈ s.erase (s.min' hs), 0 < d z) ∧
    ∀ x ∈ s, φ x = c + ∑ z ∈ s.erase (s.min' hs), d z * min x z

/-- **Every chooser is a sum of thresholds on finitely many outcomes.** For a chooser `φ` and a finite nonempty set
`s` of outcomes, there are `c` and weights `d ≥ 0` with `φ x = c + ∑ d z · min x z` for every `x ∈ s`, the sum over the
outcomes of `s` above the least; if `φ` is strictly increasing and strictly concave, every weight is positive. -/
theorem chooser_rep {φ : ℝ → ℝ} (hφ : Chooser φ) (s : Finset ℝ) : RepProp φ s := by
  induction s using Finset.induction_on_min with
  | empty => intro hs; exact absurd hs (by simp)
  | insert a t hat ih =>
    intro hs
    have hmin : (insert a t).min' hs = a :=
      le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self a t))
        (Finset.le_min' _ _ _ fun y hy => by
          rcases Finset.mem_insert.1 hy with rfl | hy
          · exact le_rfl
          · exact (hat y hy).le)
    have hna : a ∉ t := fun h => lt_irrefl a (hat a h)
    have herase : (insert a t).erase ((insert a t).min' hs) = t := by
      rw [hmin, Finset.erase_insert hna]
    rw [herase]
    rcases t.eq_empty_or_nonempty with rfl | ht
    · refine ⟨φ a, fun _ => 0, fun _ => le_rfl, fun _ z hz => absurd hz (by simp), fun x hx => ?_⟩
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · simp
      · simp at hx
    · obtain ⟨c, d, hd, hds, hrep⟩ := ih ht
      set m := t.min' ht with hm
      have hmt : m ∈ t := t.min'_mem ht
      have ham : a < m := hat m hmt
      have hgap : 0 < m - a := sub_pos.2 ham
      set S := ∑ z ∈ t.erase m, d z with hS
      have hge : ∀ z ∈ t.erase m, m ≤ z := fun z hz => t.min'_le z (Finset.mem_of_mem_erase hz)
      -- `φ m = c + m S`
      have hφm : φ m = c + m * S := by
        rw [hrep m hmt, hS, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun z hz => by rw [min_eq_left (hge z hz)]; ring
      -- the slope from `a` to `m` is at least `S` (strictly, for strict choosers)
      have hslope : S ≤ (φ m - φ a) / (m - a) ∧
          ((StrictMono φ ∧ StrictConcaveOn ℝ Set.univ φ) → S < (φ m - φ a) / (m - a)) := by
        rcases (t.erase m).eq_empty_or_nonempty with he | hne
        · have hS0 : S = 0 := by rw [hS, he, Finset.sum_empty]
          rw [hS0]
          exact ⟨div_nonneg (sub_nonneg.2 (hφ.1 ham.le)) hgap.le,
            fun h => div_pos (sub_pos.2 (h.1 ham)) hgap⟩
        · set m₂ := (t.erase m).min' hne
          have hm₂ : m₂ ∈ t.erase m := (t.erase m).min'_mem hne
          have hmm₂ : m < m₂ := lt_of_le_of_ne (hge m₂ hm₂) (Finset.ne_of_mem_erase hm₂).symm
          have hge₂ : ∀ z ∈ t.erase m, m₂ ≤ z := fun z hz => (t.erase m).min'_le z hz
          have hφm₂ : φ m₂ = c + m₂ * S := by
            rw [hrep m₂ (Finset.mem_of_mem_erase hm₂), hS, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun z hz => by rw [min_eq_left (hge₂ z hz)]; ring
          have hSeq : S = (φ m₂ - φ m) / (m₂ - m) := by
            rw [hφm₂, hφm, eq_div_iff (sub_pos.2 hmm₂).ne']; ring
          rw [hSeq]
          exact ⟨hφ.2.slope_anti_adjacent (Set.mem_univ a) (Set.mem_univ m₂) ham hmm₂,
            fun h => h.2.slope_anti_adjacent (Set.mem_univ a) (Set.mem_univ m₂) ham hmm₂⟩
      set δ := (φ m - φ a) / (m - a) - S with hδ
      have hδm : δ * (m - a) = φ m - φ a - S * (m - a) := by
        rw [hδ, sub_mul, div_mul_cancel₀ _ hgap.ne']
      refine ⟨c - δ * m, Function.update d m δ, fun z => ?_, fun hst z hz => ?_, fun x hx => ?_⟩
      · rcases eq_or_ne z m with rfl | hz
        · rw [Function.update_self]; linarith [hslope.1]
        · rw [Function.update_of_ne hz]; exact hd z
      · rcases eq_or_ne z m with rfl | hzm
        · rw [Function.update_self]; linarith [hslope.2 hst]
        · rw [Function.update_of_ne hzm]
          exact hds hst z (Finset.mem_erase.2 ⟨hzm, hz⟩)
      · rw [← Finset.add_sum_erase t _ hmt, Function.update_self]
        have hrest : ∑ z ∈ t.erase m, Function.update d m δ z * min x z = ∑ z ∈ t.erase m, d z * min x z :=
          Finset.sum_congr rfl fun z hz => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]
        rw [hrest]
        rcases Finset.mem_insert.1 hx with rfl | hx
        · -- at the new least outcome every threshold binds
          have hall : ∑ z ∈ t.erase m, d z * min x z = x * S := by
            rw [hS, Finset.mul_sum]
            exact Finset.sum_congr rfl fun z hz => by
              rw [min_eq_left (hat z (Finset.mem_of_mem_erase hz)).le]; ring
          rw [hall, min_eq_left ham.le]
          have : c = φ m - m * S := by linarith [hφm]
          rw [this]
          nlinarith [hδm]
        · rw [min_eq_right (t.min'_le x hx), hrep x hx]
          ring

/-! ## 2. Weighted lotteries: the threshold criterion and the strict chooser -/

/-- **The difference of two weighted sums through a threshold representation.** -/
theorem sum_diff_rep {ι : Type*} (I : Finset ι) (w x y : ι → ℝ) {φ : ℝ → ℝ} {s E : Finset ℝ} {c : ℝ}
    {d : ℝ → ℝ} (hrep : ∀ v ∈ s, φ v = c + ∑ z ∈ E, d z * min v z) (hx : ∀ i ∈ I, x i ∈ s)
    (hy : ∀ i ∈ I, y i ∈ s) :
    ∑ i ∈ I, w i * φ (y i) - ∑ i ∈ I, w i * φ (x i) =
      ∑ z ∈ E, d z * (∑ i ∈ I, w i * min (y i) z - ∑ i ∈ I, w i * min (x i) z) := by
  have hpt : ∀ i ∈ I, w i * φ (y i) - w i * φ (x i) =
      ∑ z ∈ E, d z * (w i * min (y i) z - w i * min (x i) z) := by
    intro i hi
    rw [hrep _ (hy i hi), hrep _ (hx i hi)]
    rw [show w i * (c + ∑ z ∈ E, d z * min (y i) z) - w i * (c + ∑ z ∈ E, d z * min (x i) z) =
        w i * ∑ z ∈ E, d z * min (y i) z - w i * ∑ z ∈ E, d z * min (x i) z by ring]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]

/-- **The threshold criterion.** Two weighted lotteries over the same positions `I` (weights `w`, outcomes `x` and
`y`): if every threshold chooser `min (·, t)` weakly prefers `y`, every chooser does. -/
theorem dominance_weak {ι : Type*} (I : Finset ι) (w x y : ι → ℝ)
    (hmin : ∀ t : ℝ, ∑ i ∈ I, w i * min (x i) t ≤ ∑ i ∈ I, w i * min (y i) t) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ i ∈ I, w i * φ (x i) ≤ ∑ i ∈ I, w i * φ (y i) := by
  classical
  set s := I.image x ∪ I.image y
  rcases s.eq_empty_or_nonempty with hs | hs
  · have hI : I = ∅ := by
      by_contra h
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 h
      have : x i ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem x hi)
      rw [hs] at this; simp at this
    simp [hI]
  · obtain ⟨c, d, hd, -, hrep⟩ := chooser_rep hφ s hs
    have e := sum_diff_rep I w x y hrep (fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem x hi))
      (fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem y hi))
    have : 0 ≤ ∑ z ∈ s.erase (s.min' hs), d z * (∑ i ∈ I, w i * min (y i) z - ∑ i ∈ I, w i * min (x i) z) :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hd z) (sub_nonneg.2 (hmin z))
    linarith

/-- **A strictly increasing, strictly concave chooser cannot be tied by a superior lottery.** If every threshold
chooser weakly prefers `y` to `x` (so every chooser does, `dominance_weak`) and some chooser strictly, then every
strictly increasing, strictly concave chooser strictly prefers `y`. -/
theorem dominance_strict {ι : Type*} (I : Finset ι) (w x y : ι → ℝ)
    (hmin : ∀ t : ℝ, ∑ i ∈ I, w i * min (x i) t ≤ ∑ i ∈ I, w i * min (y i) t) {φ₁ : ℝ → ℝ} (hφ₁ : Chooser φ₁)
    (h1 : ∑ i ∈ I, w i * φ₁ (x i) < ∑ i ∈ I, w i * φ₁ (y i)) {φ₀ : ℝ → ℝ} (hφ₀ : Chooser φ₀)
    (hsm : StrictMono φ₀) (hsc : StrictConcaveOn ℝ Set.univ φ₀) :
    ∑ i ∈ I, w i * φ₀ (x i) < ∑ i ∈ I, w i * φ₀ (y i) := by
  classical
  set s := I.image x ∪ I.image y
  have hxs : ∀ i ∈ I, x i ∈ s := fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem x hi)
  have hys : ∀ i ∈ I, y i ∈ s := fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem y hi)
  rcases s.eq_empty_or_nonempty with hs | hs
  · have hI : I = ∅ := by
      by_contra h
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 h
      have := hxs i hi
      rw [hs] at this; simp at this
    simp [hI] at h1
  · set D : ℝ → ℝ := fun z => ∑ i ∈ I, w i * min (y i) z - ∑ i ∈ I, w i * min (x i) z with hD
    have hD0 : ∀ z, 0 ≤ D z := fun z => sub_nonneg.2 (hmin z)
    obtain ⟨c₁, d₁, hd₁, -, hrep₁⟩ := chooser_rep hφ₁ s hs
    obtain ⟨c₀, d₀, hd₀, hds₀, hrep₀⟩ := chooser_rep hφ₀ s hs
    have e₁ := sum_diff_rep I w x y hrep₁ hxs hys
    have e₀ := sum_diff_rep I w x y hrep₀ hxs hys
    -- some threshold of `s` is strictly preferred
    obtain ⟨z, hz, hzpos⟩ : ∃ z ∈ s.erase (s.min' hs), 0 < D z := by
      by_contra hno
      push Not at hno
      have : ∑ z ∈ s.erase (s.min' hs), d₁ z * D z ≤ 0 :=
        Finset.sum_nonpos fun z hz => mul_nonpos_of_nonneg_of_nonpos (hd₁ z) (hno z hz)
      linarith
    have hpos : 0 < d₀ z * D z := mul_pos (hds₀ ⟨hsm, hsc⟩ z hz) hzpos
    have hle : d₀ z * D z ≤ ∑ z ∈ s.erase (s.min' hs), d₀ z * D z :=
      Finset.single_le_sum (f := fun z => d₀ z * D z) (fun z _ => mul_nonneg (hd₀ z) (hD0 z)) hz
    linarith

/-- **Strict concavity is needed.** Two equally weighted positions: `x = (0, 2)` and `y = (1, 1)`. Every threshold
chooser weakly prefers `y`, the chooser `min (·, 1)` strictly, yet the utilitarian (`id`, strictly increasing but not
strictly concave) ranks them equal: a maximiser of the utilitarian's value can be beaten. -/
theorem strict_concavity_needed :
    (∀ t : ℝ, ∑ i : Fin 2, (1 : ℝ) * min (![0, 2] i) t ≤ ∑ i : Fin 2, (1 : ℝ) * min (![1, 1] i) t) ∧
    ∑ i : Fin 2, (1 : ℝ) * id (![(0 : ℝ), 2] i) = ∑ i : Fin 2, (1 : ℝ) * id (![(1 : ℝ), 1] i) ∧
    ∑ i : Fin 2, (1 : ℝ) * min (![(0 : ℝ), 2] i) 1 < ∑ i : Fin 2, (1 : ℝ) * min (![(1 : ℝ), 1] i) 1 := by
  refine ⟨fun t => ?_, by norm_num [Fin.sum_univ_two], by norm_num [Fin.sum_univ_two]⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, min_def]
  by_cases h0 : (0 : ℝ) ≤ t <;> by_cases h1 : (1 : ℝ) ≤ t <;> by_cases h2 : (2 : ℝ) ≤ t <;>
    simp only [h0, h1, h2, ↓reduceIte] <;> linarith

/-- **A strictly increasing, strictly concave chooser**: `x ↦ -exp (-x)`. -/
noncomputable def φexp (x : ℝ) : ℝ := -Real.exp (-x)

theorem φexp_strictMono : StrictMono φexp := fun x y h => by
  unfold φexp
  have := Real.exp_lt_exp.2 (neg_lt_neg h)
  linarith

theorem φexp_strictConcave : StrictConcaveOn ℝ Set.univ φexp := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have h := strictConvexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) (fun h => hxy (neg_inj.1 h)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  unfold φexp
  have e : -(a * x + b * y) = a * -x + b * -y := by ring
  rw [e]
  linarith

theorem φexp_chooser : Chooser φexp := ⟨φexp_strictMono.monotone, φexp_strictConcave.concaveOn⟩

theorem φexp_continuous : Continuous φexp := (Real.continuous_exp.comp continuous_neg).neg

/-- `φexp` is a strictly increasing, strictly concave chooser. -/
theorem φexp_strict : Chooser φexp ∧ StrictMono φexp ∧ StrictConcaveOn ℝ Set.univ φexp :=
  ⟨φexp_chooser, φexp_strictMono, φexp_strictConcave⟩

/-! ## 3. In the contract, at one horizon -/

variable {W : World} {C : Contract W}

theorem value_prod (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = ∑ p ∈ C.states ×ˢ W.upto T, C.prob p.1 * C.chance p.2 * φ (C.welfare l p.1 p.2) := by
  unfold Contract.value
  rw [Finset.sum_product]

/-- **The threshold criterion at a horizon**: if every threshold chooser weakly prefers `l'` to `l` at the horizon
`T`, every chooser does. -/
theorem value_le_of_thresholds {T : ℕ} {l l' : C.Law}
    (hmin : ∀ t, C.value T (fun x => min x t) l ≤ C.value T (fun x => min x t) l') {φ : ℝ → ℝ} (hφ : Chooser φ) :
    C.value T φ l ≤ C.value T φ l' := by
  simp only [value_prod] at hmin ⊢
  exact dominance_weak _ (fun p : C.State × W.Being => C.prob p.1 * C.chance p.2) _ _ hmin hφ

/-- **No tie at a horizon.** If every threshold chooser weakly prefers `l'` to `l` at the horizon `T` and some
chooser strictly, every strictly increasing, strictly concave chooser strictly prefers `l'` there. -/
theorem value_lt_of_dominates {T : ℕ} {l l' : C.Law}
    (hmin : ∀ t, C.value T (fun x => min x t) l ≤ C.value T (fun x => min x t) l') {φ₁ : ℝ → ℝ} (hφ₁ : Chooser φ₁)
    (h1 : C.value T φ₁ l < C.value T φ₁ l') {φ₀ : ℝ → ℝ} (hφ₀ : Chooser φ₀) (hsm : StrictMono φ₀)
    (hsc : StrictConcaveOn ℝ Set.univ φ₀) : C.value T φ₀ l < C.value T φ₀ l' := by
  simp only [value_prod] at hmin h1 ⊢
  exact dominance_strict _ (fun p : C.State × W.Being => C.prob p.1 * C.chance p.2) _ _ hmin hφ₁ h1 hφ₀ hsm hsc

/-! ## 4. Horizons -/

/-- **A preference gives each chooser's eventual preference** (`Contract.Prefers.apply`; under the core's uniform order
it is immediate, and it holds of the earlier pointwise order by definition). -/
theorem eventually_of_prefers {l l' : C.Law} (h : C.Prefers l l') (φ : ℝ → ℝ) (hφ : Chooser φ) :
    ∀ᶠ T in atTop, C.value T φ l' ≤ C.value T φ l :=
  h.apply φ hφ

/-- **A preference for every chooser past one horizon is a preference** (`Contract.Prefers.of_ge`; it is one under
the pointwise order too). -/
theorem prefers_of_ge {l l' : C.Law} (N : ℕ) (h : ∀ T, N ≤ T → ∀ φ, Chooser φ → C.value T φ l' ≤ C.value T φ l) :
    C.Prefers l l' :=
  Contract.Prefers.of_ge N h

/-- **A menu agreeing beyond the generation `T₀`**: every law of `F` gives every being of a later generation the same
welfare, in every state. A world with no being beyond `T₀` meets it for every menu (`agreeBeyond_of_finite`). -/
def AgreeBeyond (C : Contract W) (F : Set C.Law) (T₀ : ℕ) : Prop :=
  ∀ l ∈ F, ∀ l' ∈ F, ∀ s b, T₀ < W.gen b → C.welfare l s b = C.welfare l' s b

theorem agreeBeyond_of_finite {T₀ : ℕ} (h : ∀ b : W.Being, W.gen b ≤ T₀) (F : Set C.Law) : AgreeBeyond C F T₀ :=
  fun _ _ _ _ _ b hb => absurd (h b) (not_le.2 hb)

/-- **Beyond `T₀`, the differences of value are those at `T₀`.** -/
theorem value_sub_eq {F : Set C.Law} {T₀ : ℕ} (hag : AgreeBeyond C F T₀) {l l' : C.Law} (hl : l ∈ F) (hl' : l' ∈ F)
    (φ : ℝ → ℝ) {T : ℕ} (hT : T₀ ≤ T) :
    C.value T φ l' - C.value T φ l = C.value T₀ φ l' - C.value T₀ φ l := by
  classical
  have hsub : W.upto T₀ ⊆ W.upto T := fun b hb => W.mem_upto.2 ((W.mem_upto.1 hb).trans hT)
  have split : ∀ k : C.Law, C.value T φ k = C.value T₀ φ k +
      ∑ s ∈ C.states, ∑ b ∈ W.upto T \ W.upto T₀, C.prob s * C.chance b * φ (C.welfare k s b) := by
    intro k
    unfold Contract.value
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_sdiff hsub, add_comm]
  have hrest : ∑ s ∈ C.states, ∑ b ∈ W.upto T \ W.upto T₀, C.prob s * C.chance b * φ (C.welfare l' s b) =
      ∑ s ∈ C.states, ∑ b ∈ W.upto T \ W.upto T₀, C.prob s * C.chance b * φ (C.welfare l s b) := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b hb => ?_
    have hgen : T₀ < W.gen b := by
      have := (Finset.mem_sdiff.1 hb).2
      rw [W.mem_upto] at this
      exact not_le.1 this
    rw [hag l hl l' hl' s b hgen]
  rw [split l, split l', hrest]
  ring

/-- **Superiority is decided at `T₀`** on a menu agreeing beyond `T₀` (either order of horizon and chooser): `l'` is
superior to `l` exactly when, at the horizon `T₀`, every chooser weakly prefers `l'` and some chooser strictly. -/
theorem superior_iff_at {F : Set C.Law} {T₀ : ℕ} (hag : AgreeBeyond C F T₀) {l l' : C.Law} (hl : l ∈ F)
    (hl' : l' ∈ F) :
    C.Superior l' l ↔ (∀ φ, Chooser φ → C.value T₀ φ l ≤ C.value T₀ φ l') ∧
      ∃ φ, Chooser φ ∧ C.value T₀ φ l < C.value T₀ φ l' := by
  constructor
  · rintro ⟨hp, φ₁, hφ₁, hs⟩
    refine ⟨fun φ hφ => ?_, φ₁, hφ₁, ?_⟩
    · obtain ⟨T, hT, hT₀⟩ := ((eventually_of_prefers hp φ hφ).and (eventually_ge_atTop T₀)).exists
      have := value_sub_eq hag hl hl' φ hT₀
      linarith
    · obtain ⟨T, hT, hT₀⟩ := (hs.and (eventually_ge_atTop T₀)).exists
      have := value_sub_eq hag hl hl' φ₁ hT₀
      linarith
  · rintro ⟨hw, φ₁, hφ₁, hs⟩
    refine ⟨prefers_of_ge T₀ fun T hT φ hφ => ?_, φ₁, hφ₁, eventually_atTop.2 ⟨T₀, fun T hT => ?_⟩⟩
    · have := value_sub_eq hag hl hl' φ hT
      linarith [hw φ hφ]
    · have := value_sub_eq hag hl hl' φ₁ hT
      linarith

/-! ## 5. Existence on a compact menu -/

theorem value_continuous [TopologicalSpace C.Law] (T : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hcont : ∀ s b, Continuous fun l : C.Law => C.welfare l s b) : Continuous fun l : C.Law => C.value T φ l := by
  unfold Contract.value
  exact continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun b _ =>
    continuous_const.mul (hφ.comp (hcont s b))

theorem min_continuous (t : ℝ) : Continuous fun x : ℝ => min x t := continuous_id.min continuous_const

/-- **A maximiser of a strictly concave chooser is justified** on a menu agreeing beyond `T₀`. If `φ₀` is a strictly
increasing, strictly concave chooser and the feasible law `l` maximises `φ₀`'s value at `T₀` over the feasible laws,
and the feasible laws agree beyond `T₀`, then `l` is justified. -/
theorem maximiser_justified_at {T₀ : ℕ} (hag : AgreeBeyond C C.feasible T₀) {φ₀ : ℝ → ℝ} (hφ₀ : Chooser φ₀)
    (hsm : StrictMono φ₀) (hsc : StrictConcaveOn ℝ Set.univ φ₀) {l : C.Law} (hl : l ∈ C.feasible)
    (hmax : ∀ l' ∈ C.feasible, C.value T₀ φ₀ l' ≤ C.value T₀ φ₀ l) : C.Justified l := by
  refine ⟨hl, fun l' hl' hsup => ?_⟩
  obtain ⟨hw, φ₁, hφ₁, hs⟩ := (superior_iff_at hag hl hl').1 hsup
  have := value_lt_of_dominates (fun t => hw _ (chooser_min t)) hφ₁ hs hφ₀ hsm hsc
  linarith [hmax l' hl']

/-- **Every feasible law is justified or beaten by a justified law, on a compact menu.** The laws form a topological
space (for instance a compact set of parameters in `ℝⁿ`), the feasible set is compact, every being's welfare in every
state is continuous in the law, and the feasible laws agree beyond the generation `T₀` (`AgreeBeyond`; every menu does
in a world with no being beyond `T₀`). Then each feasible law `l₀` is justified, or some justified law is superior to
it: of the feasible laws every threshold chooser weakly prefers to `l₀` at `T₀` (a compact set containing `l₀`), one
maximising `φexp`'s value is justified, and superior to `l₀` unless `l₀` is justified. Either order of horizon and
chooser. -/
theorem justified_or_beaten_of_compact [TopologicalSpace C.Law] {T₀ : ℕ} (hag : AgreeBeyond C C.feasible T₀)
    (hK : IsCompact C.feasible) (hcont : ∀ s b, Continuous fun l : C.Law => C.welfare l s b) {l₀ : C.Law}
    (h₀ : l₀ ∈ C.feasible) : C.Justified l₀ ∨ ∃ l, C.Justified l ∧ C.Superior l l₀ := by
  set S : Set C.Law := C.feasible ∩ ⋂ t : ℝ, {l | C.value T₀ (fun x => min x t) l₀ ≤ C.value T₀ (fun x => min x t) l}
    with hS
  have hSc : IsCompact S :=
    hK.inter_right (isClosed_iInter fun t => isClosed_le continuous_const
      (value_continuous T₀ (min_continuous t) hcont))
  have hl₀S : l₀ ∈ S := ⟨h₀, Set.mem_iInter.2 fun t =>
    show C.value T₀ (fun x => min x t) l₀ ≤ C.value T₀ (fun x => min x t) l₀ from le_rfl⟩
  obtain ⟨l, hlS, hmax⟩ := hSc.exists_isMaxOn ⟨l₀, hl₀S⟩
    (value_continuous T₀ φexp_continuous hcont).continuousOn
  have hlF : l ∈ C.feasible := hlS.1
  have hlmin : ∀ t, C.value T₀ (fun x => min x t) l₀ ≤ C.value T₀ (fun x => min x t) l :=
    fun t => Set.mem_iInter.1 hlS.2 t
  -- the maximiser is justified
  have hj : C.Justified l := by
    refine ⟨hlF, fun l' hl' hsup => ?_⟩
    obtain ⟨hw, φ₁, hφ₁, hs⟩ := (superior_iff_at hag hlF hl').1 hsup
    have hl'S : l' ∈ S :=
      ⟨hl', Set.mem_iInter.2 fun t => (hlmin t).trans (hw _ (chooser_min t))⟩
    have hlt := value_lt_of_dominates (fun t => hw _ (chooser_min t)) hφ₁ hs φexp_chooser φexp_strictMono
      φexp_strictConcave
    have := hmax hl'S
    simp only [Set.mem_ofPred_eq] at this
    linarith
  by_cases hj₀ : C.Justified l₀
  · exact Or.inl hj₀
  · right
    refine ⟨l, hj, ?_⟩
    -- some feasible law is superior to `l₀`; it lies in `S` and `φexp` ranks it above `l₀`
    have : ∃ l₁ ∈ C.feasible, C.Superior l₁ l₀ := by
      by_contra hno
      push Not at hno
      exact hj₀ ⟨h₀, hno⟩
    obtain ⟨l₁, hl₁, hsup₁⟩ := this
    obtain ⟨hw₁, φ₁, hφ₁, hs₁⟩ := (superior_iff_at hag h₀ hl₁).1 hsup₁
    have hl₁S : l₁ ∈ S := ⟨hl₁, Set.mem_iInter.2 fun t => hw₁ _ (chooser_min t)⟩
    have hlt₁ := value_lt_of_dominates (fun t => hw₁ _ (chooser_min t)) hφ₁ hs₁ φexp_chooser φexp_strictMono
      φexp_strictConcave
    have hle := hmax hl₁S
    simp only [Set.mem_ofPred_eq] at hle
    refine (superior_iff_at hag h₀ hlF).2 ⟨fun φ hφ => value_le_of_thresholds hlmin hφ, φexp, φexp_chooser, ?_⟩
    linarith

/-- **A justified law exists on every nonempty compact menu** with welfare continuous in the law and laws agreeing
beyond some generation (Part I.D's open existence result, under these conditions). -/
theorem exists_justified_of_compact [TopologicalSpace C.Law] {T₀ : ℕ} (hag : AgreeBeyond C C.feasible T₀)
    (hK : IsCompact C.feasible) (hne : C.feasible.Nonempty)
    (hcont : ∀ s b, Continuous fun l : C.Law => C.welfare l s b) : ∃ l, C.Justified l := by
  obtain ⟨l₀, h₀⟩ := hne
  rcases justified_or_beaten_of_compact hag hK hcont h₀ with h | ⟨l, hl, -⟩
  · exact ⟨l₀, h⟩
  · exact ⟨l, hl⟩

/-! ## 6. Without agreement beyond a horizon -/

/-- The uniform order (horizon before chooser), as the core's `Contract.Prefers` now states it: from some horizon on,
the same for every chooser, every chooser weakly prefers `l` to `l'`. -/
def UPrefers (C : Contract W) (l l' : C.Law) : Prop :=
  ∀ᶠ T in atTop, ∀ φ, Chooser φ → C.value T φ l' ≤ C.value T φ l

/-- Superiority under the uniform order. -/
def USuperior (C : Contract W) (l l' : C.Law) : Prop :=
  UPrefers C l l' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l

/-- **The core's superiority is the uniform one** (`Contract.Prefers` puts the horizon before the chooser). -/
theorem superior_iff_uSuperior {l l' : C.Law} : C.Superior l l' ↔ USuperior C l l' := Iff.rfl

/-- **A maximiser at every long enough horizon is not beaten.** If `φ₀` is a strictly increasing, strictly concave
chooser and the law `l` maximises `φ₀`'s value over the feasible laws at every long enough horizon, no feasible law is
superior to `l` under the uniform order. No agreement beyond a horizon and no compactness is assumed; the existence of
such an `l` is the open part. -/
theorem not_uSuperior_of_maximiser {φ₀ : ℝ → ℝ} (hφ₀ : Chooser φ₀) (hsm : StrictMono φ₀)
    (hsc : StrictConcaveOn ℝ Set.univ φ₀) {l : C.Law}
    (hmax : ∀ᶠ T in atTop, ∀ l' ∈ C.feasible, C.value T φ₀ l' ≤ C.value T φ₀ l) {l' : C.Law}
    (hl' : l' ∈ C.feasible) : ¬ USuperior C l' l := by
  rintro ⟨hw, φ₁, hφ₁, hs⟩
  obtain ⟨T, ⟨hwT, hsT⟩, hmT⟩ := ((hw.and hs).and hmax).exists
  have := value_lt_of_dominates (fun t => hwT _ (chooser_min t)) hφ₁ hsT hφ₀ hsm hsc
  linarith [hmT l' hl']

/-- **A feasible maximiser at every long enough horizon is justified** (the core's order). If `φ₀` is a strictly
increasing, strictly concave chooser and the feasible law `l` maximises `φ₀`'s value over the feasible laws at every
long enough horizon, `l` is justified. Under the earlier pointwise order (chooser before horizon) this is not derived:
the proof needs one horizon at which every threshold chooser weakly prefers the rival law. -/
theorem justified_of_maximiser {φ₀ : ℝ → ℝ} (hφ₀ : Chooser φ₀) (hsm : StrictMono φ₀)
    (hsc : StrictConcaveOn ℝ Set.univ φ₀) {l : C.Law} (hl : l ∈ C.feasible)
    (hmax : ∀ᶠ T in atTop, ∀ l' ∈ C.feasible, C.value T φ₀ l' ≤ C.value T φ₀ l) : C.Justified l :=
  ⟨hl, fun _ hl' hsup => not_uSuperior_of_maximiser hφ₀ hsm hsc hmax hl' (superior_iff_uSuperior.1 hsup)⟩

end Lex.ContinuumExistence
