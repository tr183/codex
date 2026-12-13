/-
Lex.VeilCheck: the veil's test as a finite check, and a tactic that carries it out.

The test asks for unanimity among infinitely many choosers: every nondecreasing concave valuation must weakly prefer the
change and one must strictly. `Lex.Application` reduces this to the expected shortfall below every real threshold
(`threshold_criterion`). Here the thresholds are reduced to finitely many.

1. **The weak half** (`weak_iff_levels`). For two finite distributions with nonnegative weights and the same total
   weight, every chooser weakly prefers `a` to `b` exactly when `a`'s expected shortfall is no larger than `b`'s at
   each welfare level that occurs under `b`. Nothing else needs checking, not even the averages.
2. **The strict half** (`strict_iff_levels`). Given the weak half, some chooser strictly prefers `a` exactly when the
   shortfalls differ at some welfare level that occurs under `a`.
3. **The contract** (`Contract.prefers_iff_levels`, `Contract.superior_of_levels`). The same for laws: at each horizon
   the comparison of two laws is settled by the welfare levels the beaten law gives the beings up to that horizon.
4. **The procedure** (`better_iff`, `veil_decide`). For lotteries written as lists of rational weights and levels the
   test is decidable, and `veil_decide` proves either answer by computation in Lean's kernel. Where the answer is no
   because of the weak half, `objector` returns a threshold `t` whose chooser `min(x, t)` strictly prefers the other
   lottery (`objector_spec`).

The check decides a comparison of given numbers. Where the numbers come from, and whether the two lists describe the
same people, is outside it.
-/
import Lex.Application
import Lex.Axioms

open Finset Filter

namespace Lex.VeilCheck

open Application

/-! ## 1. Finitely many thresholds suffice -/

section Levels

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem shortfall_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (t : ℝ) (x : ι → ℝ) : 0 ≤ shortfall t p x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (le_max_right _ _)

/-- The expected shortfall rises with the threshold. -/
theorem shortfall_mono {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (x : ι → ℝ) {t t' : ℝ} (h : t ≤ t') :
    shortfall t p x ≤ shortfall t' p x :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (hp i)

/-- Beyond a threshold the expected shortfall rises by at most the total weight times the increase. -/
theorem shortfall_add_le {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (x : ι → ℝ) {t t' : ℝ} (h : t ≤ t') :
    shortfall t' p x ≤ shortfall t p x + (t' - t) * ∑ i, p i := by
  unfold shortfall
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : max (t' - x i) 0 ≤ max (t - x i) 0 + (t' - t) :=
    max_le (by linarith [le_max_left (t - x i) 0]) (by linarith [le_max_right (t - x i) 0])
  nlinarith [mul_le_mul_of_nonneg_left h1 (hp i)]

/-- The expected shortfall is convex in the threshold. -/
theorem shortfall_convex {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (x : ι → ℝ) {lo hi c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : c + d = 1) : shortfall (c * lo + d * hi) p x ≤ c * shortfall lo p x + d * shortfall hi p x := by
  unfold shortfall
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 : max (c * lo + d * hi - x i) 0 ≤ c * max (lo - x i) 0 + d * max (hi - x i) 0 := by
    refine max_le ?_ (by positivity)
    have e : c * lo + d * hi - x i = c * (lo - x i) + d * (hi - x i) := by linear_combination (x i) * h1
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hc) (mul_le_mul_of_nonneg_left (le_max_left _ _) hd)
  nlinarith [mul_le_mul_of_nonneg_left h2 (hp i)]

/-- Between two thresholds with no welfare level strictly between them the expected shortfall is linear. -/
theorem shortfall_linear (p x : ι → ℝ) {lo hi c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h1 : c + d = 1) (hlh : lo ≤ hi)
    (hx : ∀ i, x i ≤ lo ∨ hi ≤ x i) :
    shortfall (c * lo + d * hi) p x = c * shortfall lo p x + d * shortfall hi p x := by
  unfold shortfall
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : c * lo + d * hi - x i = c * (lo - x i) + d * (hi - x i) := by linear_combination (x i) * h1
  rcases hx i with h | h
  · rw [max_eq_left (by linarith : 0 ≤ lo - x i), max_eq_left (by linarith : 0 ≤ hi - x i), e, max_eq_left]
    · ring
    · exact add_nonneg (mul_nonneg hc (by linarith)) (mul_nonneg hd (by linarith))
  · rw [max_eq_right (by linarith : lo - x i ≤ 0), max_eq_right (by linarith : hi - x i ≤ 0), e, max_eq_right]
    · ring
    · have := mul_nonneg hc (by linarith : 0 ≤ x i - lo)
      have := mul_nonneg hd (by linarith : 0 ≤ x i - hi)
      linarith

/-- At and beyond the highest welfare level the expected shortfall grows by exactly the total weight. -/
theorem shortfall_top (p x : ι → ℝ) {t t' : ℝ} (h : t ≤ t') (hx : ∀ i, x i ≤ t) :
    shortfall t' p x = shortfall t p x + (t' - t) * ∑ i, p i := by
  unfold shortfall
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [max_eq_left (by linarith [hx i] : 0 ≤ t' - x i), max_eq_left (by linarith [hx i] : 0 ≤ t - x i)]
  ring

/-- **The beaten distribution's levels suffice.** If `a`'s expected shortfall is no larger than `b`'s at every level that
occurs under `b`, it is no larger at any threshold. -/
theorem shortfall_le_of_levels {pa a : ι → ℝ} {pb b : κ → ℝ} (hpa : ∀ i, 0 ≤ pa i) (hpb : ∀ j, 0 ≤ pb j)
    (hW : ∑ i, pa i = ∑ j, pb j) (h : ∀ j, shortfall (b j) pa a ≤ shortfall (b j) pb b) (t : ℝ) :
    shortfall t pa a ≤ shortfall t pb b := by
  classical
  rcases isEmpty_or_nonempty κ with he | hne
  · have h0 : ∑ i, pa i = 0 := by rw [hW]; simp
    have hz : ∀ i, pa i = 0 := fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hpa i).1 h0 i (mem_univ i)
    refine le_of_eq_of_le ?_ (shortfall_nonneg hpb t b)
    exact Finset.sum_eq_zero fun i _ => by rw [hz i, zero_mul]
  by_cases hlo : ∃ j, b j ≤ t
  · obtain ⟨jl, hjl, hmax⟩ := (univ.filter fun j => b j ≤ t).exists_max_image b (by
      obtain ⟨j, hj⟩ := hlo; exact ⟨j, by simp [hj]⟩)
    replace hjl : b jl ≤ t := (Finset.mem_filter.1 hjl).2
    by_cases hhi : ∃ j, t < b j
    · obtain ⟨jh, hjh, hmin⟩ := (univ.filter fun j => t < b j).exists_min_image b (by
        obtain ⟨j, hj⟩ := hhi; exact ⟨j, by simp [hj]⟩)
      replace hjh : t < b jh := (Finset.mem_filter.1 hjh).2
      have hpos : 0 < b jh - b jl := by linarith
      have hgap : ∀ j, b j ≤ b jl ∨ b jh ≤ b j := fun j => by
        rcases le_or_gt (b j) t with hj | hj
        · exact Or.inl (hmax j (by simp [hj]))
        · exact Or.inr (hmin j (by simp [hj]))
      have hc : 0 ≤ (b jh - t) / (b jh - b jl) := div_nonneg (by linarith) hpos.le
      have hd : 0 ≤ (t - b jl) / (b jh - b jl) := div_nonneg (by linarith) hpos.le
      have h1 : (b jh - t) / (b jh - b jl) + (t - b jl) / (b jh - b jl) = 1 := by field_simp; ring
      have ht : t = (b jh - t) / (b jh - b jl) * b jl + (t - b jl) / (b jh - b jl) * b jh := by field_simp; ring
      rw [ht, shortfall_linear pb b hc hd h1 (by linarith) hgap]
      exact (shortfall_convex hpa a hc hd h1).trans
        (add_le_add (mul_le_mul_of_nonneg_left (h jl) hc) (mul_le_mul_of_nonneg_left (h jh) hd))
    · have hall : ∀ j, b j ≤ b jl := fun j => hmax j (by simpa using not_lt.1 fun hj => hhi ⟨j, hj⟩)
      rw [shortfall_top pb b hjl hall, ← hW]
      linarith [shortfall_add_le hpa a hjl, h jl]
  · obtain ⟨j0, -, hmin⟩ := (univ : Finset κ).exists_min_image b univ_nonempty
    have h0 : t ≤ b j0 := le_of_lt (not_le.1 fun hj => hlo ⟨j0, hj⟩)
    have hz : shortfall (b j0) pb b = 0 := Finset.sum_eq_zero fun j _ => by
      rw [max_eq_right (by linarith [hmin j (mem_univ j)]), mul_zero]
    linarith [shortfall_mono hpa a h0, h j0, shortfall_nonneg hpb t b]

/-- **The weak half of the veil's test is a finite check**: every chooser weakly prefers `a` to `b` exactly when `a`'s
expected shortfall is no larger than `b`'s at each welfare level that occurs under `b`. -/
theorem weak_iff_levels {pa a : ι → ℝ} {pb b : κ → ℝ} (hpa : ∀ i, 0 ≤ pa i) (hpb : ∀ j, 0 ≤ pb j)
    (hW : ∑ i, pa i = ∑ j, pb j) :
    (∀ φ : ℝ → ℝ, Chooser φ → EV φ pb b ≤ EV φ pa a) ↔ ∀ j, shortfall (b j) pa a ≤ shortfall (b j) pb b :=
  ⟨fun h j => (threshold_criterion pa a pb b hW).1 h (b j),
    fun h => (threshold_criterion pa a pb b hW).2 (shortfall_le_of_levels hpa hpb hW h)⟩

/-- **The strict half is a finite check too**: some chooser strictly prefers `a`, given that every chooser weakly does,
exactly when the shortfalls differ at some welfare level that occurs under `a`. -/
theorem strict_iff_levels {pa a : ι → ℝ} {pb b : κ → ℝ} (hpa : ∀ i, 0 ≤ pa i) (hpb : ∀ j, 0 ≤ pb j)
    (hW : ∑ i, pa i = ∑ j, pb j) :
    (∃ φ : ℝ → ℝ, Chooser φ ∧ EV φ pb b < EV φ pa a) ↔ ∃ i, shortfall (a i) pa a < shortfall (a i) pb b := by
  constructor
  · rintro ⟨φ, hφ, hlt⟩
    by_contra hn
    push Not at hn
    exact absurd ((weak_iff_levels hpb hpa hW.symm).2 hn φ hφ) (not_le.2 hlt)
  · rintro ⟨i, hi⟩
    exact ⟨fun y => min y (a i), chooser_min (a i), threshold_counterchooser pb b pa a hW.symm (a i) hi⟩

end Levels

/-! ## 2. Laws of a contract -/

/-- The expected shortfall below `t` of a law, over the beings up to the horizon `T`. -/
noncomputable def lawShortfall {W : World} (C : Contract W) (T : ℕ) (t : ℝ) (l : C.Law) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * max (t - C.welfare l s b) 0

section Law

variable {W : World} {C : Contract W}

theorem sum_positions (T : ℕ) (f : C.State → W.Being → ℝ) :
    ∑ s ∈ C.states, ∑ b ∈ W.upto T, f s b = ∑ q : {q // q ∈ C.states ×ˢ W.upto T}, f q.1.1 q.1.2 := by
  rw [← Finset.sum_product', ← Finset.sum_coe_sort]

/-- **Comparing two laws at a horizon is a finite check**: every chooser weakly prefers `l` over the horizon `T` exactly
when its expected shortfall is no larger at each welfare level `l'` gives a being up to `T`. -/
theorem value_le_iff_levels (T : ℕ) (l l' : C.Law) :
    (∀ φ, Chooser φ → C.value T φ l' ≤ C.value T φ l) ↔
      ∀ s ∈ C.states, ∀ b ∈ W.upto T,
        lawShortfall C T (C.welfare l' s b) l ≤ lawShortfall C T (C.welfare l' s b) l' := by
  have hw : ∀ q : {q // q ∈ C.states ×ˢ W.upto T}, 0 ≤ C.prob q.1.1 * C.chance q.1.2 := fun q =>
    mul_nonneg (C.prob_pos _).le (C.chance_pos _).le
  have key := weak_iff_levels (a := fun q : {q // q ∈ C.states ×ˢ W.upto T} => C.welfare l q.1.1 q.1.2)
    (b := fun q : {q // q ∈ C.states ×ˢ W.upto T} => C.welfare l' q.1.1 q.1.2) hw hw rfl
  have e : ∀ φ (m : C.Law), C.value T φ m = EV φ (fun q : {q // q ∈ C.states ×ˢ W.upto T} =>
      C.prob q.1.1 * C.chance q.1.2) fun q => C.welfare m q.1.1 q.1.2 := fun φ m =>
    sum_positions T fun s b => C.prob s * C.chance b * φ (C.welfare m s b)
  have e' : ∀ t (m : C.Law), lawShortfall C T t m = shortfall t (fun q : {q // q ∈ C.states ×ˢ W.upto T} =>
      C.prob q.1.1 * C.chance q.1.2) fun q => C.welfare m q.1.1 q.1.2 := fun t m =>
    sum_positions T fun s b => C.prob s * C.chance b * max (t - C.welfare m s b) 0
  simp only [e, e']
  rw [key]
  constructor
  · exact fun h s hs b hb => h ⟨(s, b), Finset.mem_product.2 ⟨hs, hb⟩⟩
  · exact fun h q => h _ (Finset.mem_product.1 q.2).1 _ (Finset.mem_product.1 q.2).2

/-- **The contract's preference between two laws**: over every long enough horizon, the check at the levels of the law
not preferred. -/
theorem _root_.Lex.Contract.prefers_iff_levels (l l' : C.Law) :
    C.Prefers l l' ↔ ∀ᶠ T in atTop, ∀ s ∈ C.states, ∀ b ∈ W.upto T,
      lawShortfall C T (C.welfare l' s b) l ≤ lawShortfall C T (C.welfare l' s b) l' :=
  Filter.eventually_congr (Filter.Eventually.of_forall fun T => value_le_iff_levels T l l')

theorem value_min (T : ℕ) (t : ℝ) (l : C.Law) :
    C.value T (fun y => min y t) l = (∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * t) - lawShortfall C T t l := by
  unfold Contract.value lawShortfall
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by simp only [min_eq_sub_max]; ring

/-- **Superiority from finite checks**: the weak check over every long enough horizon, and one threshold at which the
shortfall stays strictly smaller. -/
theorem _root_.Lex.Contract.superior_of_levels {l l' : C.Law}
    (h : ∀ᶠ T in atTop, ∀ s ∈ C.states, ∀ b ∈ W.upto T,
      lawShortfall C T (C.welfare l' s b) l ≤ lawShortfall C T (C.welfare l' s b) l')
    {t : ℝ} (ht : ∀ᶠ T in atTop, lawShortfall C T t l < lawShortfall C T t l') : C.Superior l l' :=
  ⟨(Contract.prefers_iff_levels l l').2 h, fun y => min y t, chooser_min t, ht.mono fun T hT => by
    rw [value_min, value_min]; linarith⟩

end Law

/-! ## 3. The decision procedure -/

/-- A lottery in numbers: a list of pairs (weight, welfare). -/
abbrev Lottery := List (ℚ × ℚ)

/-- The value of a lottery to a chooser. -/
noncomputable def worth (φ : ℝ → ℝ) (A : Lottery) : ℝ := (A.map fun q => (q.1 : ℝ) * φ q.2).sum

/-- The total weight, and the expected shortfall below `t`, computed. -/
def weight (A : Lottery) : ℚ := (A.map fun q => q.1).sum
def short (t : ℚ) (A : Lottery) : ℚ := (A.map fun q => q.1 * max (t - q.2) 0).sum

/-- Two lotteries are comparable: weights nonnegative, totals equal. -/
def Comparable (A B : Lottery) : Prop := (∀ q ∈ A, 0 ≤ q.1) ∧ (∀ q ∈ B, 0 ≤ q.1) ∧ weight A = weight B

instance (A B : Lottery) : Decidable (Comparable A B) := by unfold Comparable; infer_instance

/-- **The veil's test between two lotteries**: they are comparable, every chooser weakly prefers `A`, and some chooser
strictly. -/
def Better (A B : Lottery) : Prop :=
  Comparable A B ∧ (∀ φ, Chooser φ → worth φ B ≤ worth φ A) ∧ ∃ φ, Chooser φ ∧ worth φ B < worth φ A

theorem worth_eq (φ : ℝ → ℝ) (A : Lottery) :
    worth φ A = EV φ (fun i : Fin A.length => ((A.get i).1 : ℝ)) fun i => ((A.get i).2 : ℝ) := by
  unfold worth EV
  rw [← List.sum_ofFn]
  congr 1
  exact (List.ofFn_getElem_eq_map A fun q => (q.1 : ℝ) * φ q.2).symm

theorem short_eq (t : ℚ) (A : Lottery) :
    ((short t A : ℚ) : ℝ) = shortfall t (fun i : Fin A.length => ((A.get i).1 : ℝ)) fun i => ((A.get i).2 : ℝ) := by
  unfold short shortfall
  rw [← List.sum_ofFn, Rat.cast_list_sum, List.map_map]
  congr 1
  exact (List.map_congr_left fun q _ => by simp).trans
    (List.ofFn_getElem_eq_map A fun q => (q.1 : ℝ) * max ((t : ℝ) - (q.2 : ℝ)) 0).symm

theorem weight_eq (A : Lottery) : ((weight A : ℚ) : ℝ) = ∑ i : Fin A.length, ((A.get i).1 : ℝ) := by
  unfold weight
  rw [← List.sum_ofFn, Rat.cast_list_sum, List.map_map]
  congr 1
  exact (List.ofFn_getElem_eq_map A fun q => (q.1 : ℝ)).symm

theorem weak_iff {A B : Lottery} (h : Comparable A B) :
    (∀ φ, Chooser φ → worth φ B ≤ worth φ A) ↔ ∀ q ∈ B, short q.2 A ≤ short q.2 B := by
  have key := weak_iff_levels (pa := fun i : Fin A.length => ((A.get i).1 : ℝ)) (a := fun i => ((A.get i).2 : ℝ))
    (pb := fun i : Fin B.length => ((B.get i).1 : ℝ)) (b := fun i => ((B.get i).2 : ℝ))
    (fun i => by exact_mod_cast h.1 _ (A.get_mem i)) (fun i => by exact_mod_cast h.2.1 _ (B.get_mem i))
    (by rw [← weight_eq, ← weight_eq, h.2.2])
  simp only [worth_eq]
  rw [key]
  constructor
  · intro h' q hq
    obtain ⟨i, rfl⟩ := List.get_of_mem hq
    have := h' i
    rw [← short_eq, ← short_eq] at this
    exact_mod_cast this
  · intro h' i
    rw [← short_eq, ← short_eq]
    exact_mod_cast h' _ (B.get_mem i)

theorem strict_iff {A B : Lottery} (h : Comparable A B) :
    (∃ φ, Chooser φ ∧ worth φ B < worth φ A) ↔ ∃ q ∈ A, short q.2 A < short q.2 B := by
  have key := strict_iff_levels (pa := fun i : Fin A.length => ((A.get i).1 : ℝ)) (a := fun i => ((A.get i).2 : ℝ))
    (pb := fun i : Fin B.length => ((B.get i).1 : ℝ)) (b := fun i => ((B.get i).2 : ℝ))
    (fun i => by exact_mod_cast h.1 _ (A.get_mem i)) (fun i => by exact_mod_cast h.2.1 _ (B.get_mem i))
    (by rw [← weight_eq, ← weight_eq, h.2.2])
  simp only [worth_eq]
  rw [key]
  constructor
  · rintro ⟨i, hi⟩
    rw [← short_eq, ← short_eq] at hi
    exact ⟨_, A.get_mem i, by exact_mod_cast hi⟩
  · rintro ⟨q, hq, hlt⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hq
    refine ⟨i, ?_⟩
    rw [← short_eq, ← short_eq]
    exact_mod_cast hlt

/-- **The veil's test in finitely many comparisons of rationals.** -/
theorem better_iff (A B : Lottery) :
    Better A B ↔ Comparable A B ∧ (∀ q ∈ B, short q.2 A ≤ short q.2 B) ∧ ∃ q ∈ A, short q.2 A < short q.2 B := by
  unfold Better
  constructor
  · rintro ⟨h, h1, h2⟩; exact ⟨h, (weak_iff h).1 h1, (strict_iff h).1 h2⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨h, (weak_iff h).2 h1, (strict_iff h).2 h2⟩

instance (A B : Lottery) : Decidable (Better A B) := decidable_of_iff _ (better_iff A B).symm

/-- A threshold at which `A` has the larger expected shortfall, if there is one: `min(x, t)` objects to `A`. -/
def objector (A B : Lottery) : Option ℚ := (B.map fun q => q.2).find? fun t => decide (short t B < short t A)

/-- **A failure names its objector**: the chooser `min(x, t)` strictly prefers `B`. -/
theorem objector_spec {A B : Lottery} (h : weight A = weight B) {t : ℚ} (ht : objector A B = some t) :
    Chooser (fun y => min y (t : ℝ)) ∧ worth (fun y => min y (t : ℝ)) A < worth (fun y => min y (t : ℝ)) B := by
  have h1 : short t B < short t A := by simpa using List.find?_some ht
  refine ⟨chooser_min _, ?_⟩
  rw [worth_eq, worth_eq]
  refine threshold_counterchooser _ _ _ _ (by rw [← weight_eq, ← weight_eq, h]) _ ?_
  rw [← short_eq, ← short_eq]
  exact_mod_cast h1

/-- **`veil_decide`** proves that a lottery passes the veil's test against another (`Better A B`), or that it does not
(`¬ Better A B`), for lotteries given in rational numbers, by computing the finite check in Lean's kernel. -/
macro "veil_decide" : tactic => `(tactic| decide +kernel)

/-! ## 4. Examples -/

/-- Sure 2 passes the test against an even lottery of 0 and 4, and against an even lottery of 0 and 3. -/
example : Better [(1, 2)] [(1/2, 0), (1/2, 4)] := by veil_decide
example : Better [(1, 2)] [(1/2, 0), (1/2, 3)] := by veil_decide

/-- Sure 2 and an even lottery of 0 and 5 split the choosers; the objector to the lottery is `min(x, 2)`. -/
theorem split_example : ¬ Better [(1, 2)] [(1/2, 0), (1/2, 5)] ∧ ¬ Better [(1/2, 0), (1/2, 5)] [(1, 2)] ∧
    objector [(1/2, 0), (1/2, 5)] [(1, 2)] = some 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> veil_decide

/-- **Insurance**: everyone has 10 and loses 8 of it with chance 1/5. Full cover passes the test at a premium of 13/10
and fails it at a premium of 2, above the expected loss of 8/5. -/
theorem insurance_example : Better [(1, 10 - 13/10)] [(1/5, 10 - 8), (4/5, 10)] ∧
    ¬ Better [(1, 10 - 2)] [(1/5, 10 - 8), (4/5, 10)] := by
  constructor <;> veil_decide

end Lex.VeilCheck
