/-
Lex.LongHorizon: comparing laws over infinitely many generations, and a compact menu without a justified law.

1. **Superiority is eventual strictness** (`superior_iff_eventually`, `superior_iff_levels`). A law is superior exactly
   when, at every long enough horizon, every chooser weakly prefers it and some chooser strictly. The chooser who
   strictly prefers it may differ from horizon to horizon: one strictly concave chooser then serves at all of them.
2. **Recurring futures are decided by finitely many numbers** (`superior_iff_recurs`). If finitely many welfare levels
   occur, and from some generation on the generations' contributions to the comparison repeat with a period, then
   superiority over the infinite future is equivalent to finitely many inequalities: for each level, the gain of one
   period is positive, or is zero and no phase is negative; and the same, with strict signs, for the sum over the levels.
3. **Compactness is not enough** (`compact_no_justified`). A contract meeting every axiom, with a compact menu, welfare
   between 0 and 1 and continuous in the law, and no justified law: good outcomes move ever further into the future,
   and the limit law delivers none of them. `Lex.ContinuumExistence` proves existence where the laws agree beyond some
   generation; without that condition, compactness and continuity do not give it.
-/
import Lex.VeilCheck
import Lex.ContinuumExistence
import Lex.Worlds

open Finset Filter Topology

namespace Lex.LongHorizon

open ContinuumExistence VeilCheck

/-! ## 1. Superiority is eventual strictness -/

section Contract

variable {W : World} {C : Contract W}

/-- **Superiority is eventual strictness**: at every long enough horizon every chooser weakly prefers `l` and some
chooser, who may depend on the horizon, strictly. -/
theorem superior_iff_eventually {l l' : C.Law} :
    C.Superior l l' ↔ ∀ᶠ T in atTop, (∀ φ, Chooser φ → C.value T φ l' ≤ C.value T φ l) ∧
      ∃ φ, Chooser φ ∧ C.value T φ l' < C.value T φ l := by
  constructor
  · rintro ⟨h, φ, hφ, hs⟩
    filter_upwards [h, hs] with T h1 h2 using ⟨h1, φ, hφ, h2⟩
  · intro h
    refine ⟨h.mono fun T hT => hT.1, φexp, φexp_chooser, h.mono ?_⟩
    rintro T ⟨h1, φ, hφ, h2⟩
    exact value_lt_of_dominates (fun t => h1 _ (chooser_min t)) hφ h2 φexp_chooser φexp_strictMono φexp_strictConcave

/-- Some chooser strictly prefers `l` at the horizon `T`, given that every chooser weakly does or not, exactly when
its expected shortfall is smaller at some welfare level `l` gives a being up to `T`. -/
theorem value_lt_iff_levels (T : ℕ) (l l' : C.Law) :
    (∃ φ, Chooser φ ∧ C.value T φ l' < C.value T φ l) ↔
      ∃ s ∈ C.states, ∃ b ∈ W.upto T,
        lawShortfall C T (C.welfare l s b) l < lawShortfall C T (C.welfare l s b) l' := by
  have key := not_congr (value_le_iff_levels T l' l)
  push Not at key
  exact key

/-- **Superiority, in the levels that occur.** -/
theorem superior_iff_levels {l l' : C.Law} :
    C.Superior l l' ↔ ∀ᶠ T in atTop,
      (∀ s ∈ C.states, ∀ b ∈ W.upto T,
        lawShortfall C T (C.welfare l' s b) l ≤ lawShortfall C T (C.welfare l' s b) l') ∧
      ∃ s ∈ C.states, ∃ b ∈ W.upto T,
        lawShortfall C T (C.welfare l s b) l < lawShortfall C T (C.welfare l s b) l' := by
  rw [superior_iff_eventually]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun T =>
    and_congr (value_le_iff_levels T l l') (value_lt_iff_levels T l l'))

end Contract

/-! ## 2. Recurring futures -/

/-- From the horizon `N` on, the steps of `D` repeat with period `P`. -/
def Recurs (D : ℕ → ℝ) (N P : ℕ) : Prop := ∀ T, N ≤ T → D (T + P + 1) - D (T + P) = D (T + 1) - D T

/-- The gain of one period. -/
def gain (D : ℕ → ℝ) (N P : ℕ) : ℝ := D (N + P) - D N

theorem Recurs.shift {D : ℕ → ℝ} {N P : ℕ} (h : Recurs D N P) {T : ℕ} (hT : N ≤ T) :
    D (T + P) = D T + gain D N P := by
  induction T, hT using Nat.le_induction with
  | base => unfold gain; ring
  | succ T hT ih =>
    have := h T hT
    rw [show T + 1 + P = T + P + 1 by ring]
    linarith

theorem Recurs.shift_mul {D : ℕ → ℝ} {N P : ℕ} (h : Recurs D N P) {T : ℕ} (hT : N ≤ T) (r : ℕ) :
    D (T + r * P) = D T + r * gain D N P := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show T + (r + 1) * P = T + r * P + P by ring, h.shift (by omega), ih]
    push_cast; ring

theorem Recurs.sum {ι : Type*} {s : Finset ι} {D : ι → ℕ → ℝ} {N P : ℕ} (h : ∀ i ∈ s, Recurs (D i) N P) :
    Recurs (fun T => ∑ i ∈ s, D i T) N P := fun T hT => by
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi => h i hi T hT

/-- The finite test for "never negative in the long run". -/
def TailNonneg (D : ℕ → ℝ) (N P : ℕ) : Prop :=
  0 < gain D N P ∨ gain D N P = 0 ∧ ∀ s < P, 0 ≤ D (N + s)

/-- The finite test for "positive in the long run". -/
def TailPos (D : ℕ → ℝ) (N P : ℕ) : Prop :=
  0 < gain D N P ∨ gain D N P = 0 ∧ ∀ s < P, 0 < D (N + s)

theorem split {N P T : ℕ} (hT : N ≤ T) : T = N + (T - N) % P + (T - N) / P * P := by
  have := Nat.mod_add_div' (T - N) P
  omega

/-- A positive gain per period overcomes any start. -/
theorem Recurs.eventually_pos {D : ℕ → ℝ} {N P : ℕ} (h : Recurs D N P) (hP : 0 < P) (hg : 0 < gain D N P) :
    ∀ᶠ T in atTop, 0 < D T := by
  obtain ⟨s₀, -, hmin⟩ := (range P).exists_min_image (fun s => D (N + s)) ⟨0, by simpa using hP⟩
  obtain ⟨R, hR⟩ := exists_nat_gt (-D (N + s₀) / gain D N P)
  rw [div_lt_iff₀ hg] at hR
  refine eventually_atTop.2 ⟨N + R * P, fun T hT => ?_⟩
  have hNT : N ≤ T := by have := Nat.zero_le (R * P); omega
  have hr : R ≤ (T - N) / P := (Nat.le_div_iff_mul_le hP).2 (by omega)
  rw [split (P := P) hNT, h.shift_mul (by omega)]
  have h1 := hmin ((T - N) % P) (by simpa using Nat.mod_lt _ hP)
  have h2 : (R : ℝ) * gain D N P ≤ ((T - N) / P : ℕ) * gain D N P :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hg.le
  linarith

/-- A negative gain per period ends below zero, again and again. -/
theorem Recurs.not_eventually {D : ℕ → ℝ} {N P : ℕ} (h : Recurs D N P) (hP : 0 < P) (hg : gain D N P < 0) :
    ¬ ∀ᶠ T in atTop, 0 ≤ D T := by
  intro hev
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  obtain ⟨R, hR⟩ := exists_nat_gt (D N / (-gain D N P))
  rw [div_lt_iff₀ (by linarith)] at hR
  have h1 := hM (N + (R + M) * P) (by nlinarith [Nat.zero_le (R * P), Nat.le_mul_of_pos_right M hP])
  rw [h.shift_mul le_rfl] at h1
  push_cast at h1
  nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]

theorem Recurs.const {D : ℕ → ℝ} {N P : ℕ} (h : Recurs D N P) (hg : gain D N P = 0) {T : ℕ} (hT : N ≤ T) :
    D T = D (N + (T - N) % P) := by
  conv_lhs => rw [split (P := P) hT]
  rw [h.shift_mul (by omega), hg, mul_zero, add_zero]

/-- **Never negative in the long run is a finite test.** -/
theorem Recurs.nonneg_iff {D : ℕ → ℝ} {N P : ℕ} (h : Recurs D N P) (hP : 0 < P) :
    (∀ᶠ T in atTop, 0 ≤ D T) ↔ TailNonneg D N P := by
  constructor
  · intro hev
    rcases lt_trichotomy (gain D N P) 0 with hg | hg | hg
    · exact absurd hev (h.not_eventually hP hg)
    · refine Or.inr ⟨hg, fun s _ => ?_⟩
      obtain ⟨M, hM⟩ := eventually_atTop.1 hev
      have := hM (N + s + M * P) (by nlinarith [Nat.le_mul_of_pos_right M hP])
      rwa [h.shift_mul (by omega), hg, mul_zero, add_zero] at this
    · exact Or.inl hg
  · rintro (hg | ⟨hg, hs⟩)
    · exact (h.eventually_pos hP hg).mono fun _ h => h.le
    · exact eventually_atTop.2 ⟨N, fun T hT => by rw [h.const hg hT]; exact hs _ (Nat.mod_lt _ hP)⟩

/-- **Positive in the long run is a finite test.** -/
theorem Recurs.pos_iff {D : ℕ → ℝ} {N P : ℕ} (h : Recurs D N P) (hP : 0 < P) :
    (∀ᶠ T in atTop, 0 < D T) ↔ TailPos D N P := by
  constructor
  · intro hev
    rcases lt_trichotomy (gain D N P) 0 with hg | hg | hg
    · exact absurd (hev.mono fun _ h => h.le) (h.not_eventually hP hg)
    · refine Or.inr ⟨hg, fun s _ => ?_⟩
      obtain ⟨M, hM⟩ := eventually_atTop.1 hev
      have := hM (N + s + M * P) (by nlinarith [Nat.le_mul_of_pos_right M hP])
      rwa [h.shift_mul (by omega), hg, mul_zero, add_zero] at this
    · exact Or.inl hg
  · rintro (hg | ⟨hg, hs⟩)
    · exact h.eventually_pos hP hg
    · exact eventually_atTop.2 ⟨N, fun T hT => by rw [h.const hg hT]; exact hs _ (Nat.mod_lt _ hP)⟩

section Contract

variable {W : World} {C : Contract W}

/-- What `l` saves of `l'`'s expected shortfall below `z`, over the beings up to the horizon `T`. -/
noncomputable def saved (C : Contract W) (l l' : C.Law) (z : ℝ) (T : ℕ) : ℝ :=
  lawShortfall C T z l' - lawShortfall C T z l

/-- **An infinite future decided by finitely many numbers.** Let the welfare levels the two laws give, in every state
and generation, lie in a finite set `Z`, and let the savings at each level recur from `N` on with period `P`. Then `l`
is superior to `l'` exactly when at each level the savings pass the finite test `TailNonneg`, and their sum over the
levels passes `TailPos`. -/
theorem superior_iff_recurs {l l' : C.Law} {Z : Finset ℝ} (hl : ∀ s b, C.welfare l s b ∈ Z)
    (hl' : ∀ s b, C.welfare l' s b ∈ Z) {N P : ℕ} (hP : 0 < P) (hrec : ∀ z ∈ Z, Recurs (saved C l l' z) N P) :
    C.Superior l l' ↔ (∀ z ∈ Z, TailNonneg (saved C l l' z) N P) ∧
      TailPos (fun T => ∑ z ∈ Z, saved C l l' z T) N P := by
  have hweak : ∀ T, (∀ φ, Chooser φ → C.value T φ l' ≤ C.value T φ l) ↔ ∀ z ∈ Z, 0 ≤ saved C l l' z T := by
    intro T
    constructor
    · intro h z _
      have := h _ (chooser_min z)
      rw [value_min, value_min] at this
      unfold saved; linarith
    · intro h
      exact (value_le_iff_levels T l l').2 fun s _ b _ => sub_nonneg.1 (h _ (hl' s b))
  rw [superior_iff_eventually, ← (Recurs.sum hrec).pos_iff hP,
    ← forall₂_congr fun z hz => (hrec z hz).nonneg_iff hP, ← Filter.eventually_all_finset, ← Filter.eventually_and]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)
  rw [hweak T]
  refine and_congr_right fun h => ?_
  rw [Finset.sum_pos_iff_of_nonneg h, value_lt_iff_levels]
  constructor
  · rintro ⟨s, -, b, -, hlt⟩
    exact ⟨_, hl s b, sub_pos.2 hlt⟩
  · rintro ⟨z, -, hz⟩
    by_contra hno
    have h2 := (value_lt_iff_levels T l l').not.2 hno
    push Not at h2
    have := h2 _ (chooser_min z)
    rw [value_min, value_min] at this
    unfold saved at hz; linarith

end Contract

/-! ## 3. A compact menu without a justified law -/

/-- Whether the law `n` serves the generation `g`: nobody up to generation `n`, and then everybody but every
`(n + 2)`-th generation. -/
def serves (n g : ℕ) : Prop := n < g ∧ ¬ (n + 2) ∣ g

instance (n g : ℕ) : Decidable (serves n g) := by unfold serves; infer_instance

/-- The welfare of generation `g`: 1 if the law serves it, else 0; the limit law serves nobody. -/
noncomputable def wel : OnePoint ℕ → ℕ → ℝ
  | none, _ => 0
  | some n, g => if serves n g then 1 else 0

/-- The contract: the menu is the one-point compactification of `0, 1, 2, …`, every law feasible. -/
noncomputable abbrev menu : Contract Worlds.Gens.worldG := Worlds.Gens.mkG (OnePoint ℕ) Set.univ fun l _ b => wel l b.1

theorem wel_mem (l : OnePoint ℕ) (g : ℕ) : wel l g = 0 ∨ wel l g = 1 := by
  cases l with
  | infty => exact Or.inl rfl
  | coe n => show (if serves n g then (1 : ℝ) else 0) = 0 ∨ (if serves n g then (1 : ℝ) else 0) = 1; split_ifs <;> simp

/-- At every generation welfare is continuous in the law. -/
theorem wel_continuous (g : ℕ) : Continuous fun l => wel l g := by
  rw [OnePoint.continuous_iff_from_nat]
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨g, fun n hn => ?_⟩)
  show (0 : ℝ) = if serves n g then 1 else 0
  rw [ite_eq_right fun h => absurd h.1 (by omega)]

/-- The number of generations up to `T` that the law `n` serves. -/
theorem served (n : ℕ) {T : ℕ} (hT : n ≤ T) :
    ∑ g ∈ range (T + 1), (if serves n g then 1 else 0) + T / (n + 2) + n = T := by
  induction T, hT using Nat.le_induction with
  | base =>
    rw [Finset.sum_eq_zero fun g hg => ite_eq_right fun h => absurd h.1 (by simp at hg; omega),
      Nat.div_eq_of_lt (by omega)]
    omega
  | succ T hT ih =>
    rw [Finset.sum_range_succ, Nat.succ_div]
    by_cases hd : (n + 2) ∣ T + 1
    · rw [ite_eq_right fun h => h.2 hd, ite_eq_left hd]; omega
    · rw [ite_eq_left ⟨by omega, hd⟩, ite_eq_right hd]; omega

/-- In the long run each law serves more generations than the one before. -/
theorem served_lt (n : ℕ) {T : ℕ} (hT : 2 * (n + 2) * (n + 3) ≤ T) :
    ∑ g ∈ range (T + 1), (if serves n g then 1 else 0) < ∑ g ∈ range (T + 1), if serves (n + 1) g then 1 else 0 := by
  have h1 := served n (T := T) (by nlinarith)
  have h2 := served (n + 1) (T := T) (by nlinarith)
  have hq : 2 * (n + 2) ≤ T / (n + 3) := (Nat.le_div_iff_mul_le (by omega)).2 hT
  have h3 : T / (n + 3) * (n + 3) ≤ T := Nat.div_mul_le_self _ _
  have h4 : T / (n + 3) + 2 ≤ T / (n + 2) := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
  rw [show n + 1 + 2 = n + 3 by ring] at h2
  omega

theorem upto_eq (T : ℕ) : Worlds.Gens.worldG.upto T = range (T + 1) ×ˢ (univ : Finset (Fin 3)) := by
  ext b
  rw [World.mem_upto]
  simp

/-- A chooser's value of a law depends only on how many generations it serves. -/
theorem value_menu (T : ℕ) (φ : ℝ → ℝ) (l : OnePoint ℕ) :
    menu.value T φ l = 9 * ((T + 1) * φ 0 + (φ 1 - φ 0) * ∑ g ∈ range (T + 1), wel l g) := by
  have hb : ∀ g, φ (wel l g) = φ 0 + (φ 1 - φ 0) * wel l g := fun g => by
    rcases wel_mem l g with h | h <;> rw [h] <;> ring
  show ∑ _s : Fin 3, ∑ b ∈ Worlds.Gens.worldG.upto T, 1 * 1 * φ (wel l b.1) = _
  rw [upto_eq, Finset.sum_const, Finset.sum_product]
  simp only [hb, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib, card_range]
  push_cast
  ring

/-- A law that in the long run serves more generations is superior. -/
theorem superior_menu {l l' : OnePoint ℕ}
    (h : ∀ᶠ T in atTop, ∑ g ∈ range (T + 1), wel l' g < ∑ g ∈ range (T + 1), wel l g) : menu.Superior l l' := by
  refine ⟨h.mono fun T hT φ hφ => ?_, id, chooser_id, h.mono fun T hT => ?_⟩
  · rw [value_menu, value_menu]
    have := mul_le_mul_of_nonneg_left hT.le (sub_nonneg.2 (hφ.1 (zero_le_one' ℝ)))
    linarith
  · rw [value_menu, value_menu]
    simp only [id]
    linarith

theorem next_superior (n : ℕ) : menu.Superior (some (n + 1) : OnePoint ℕ) (some n : OnePoint ℕ) := by
  refine superior_menu (eventually_atTop.2 ⟨2 * (n + 2) * (n + 3), fun T hT => ?_⟩)
  have := served_lt n hT
  simp only [wel]
  exact_mod_cast this

theorem limit_beaten : menu.Superior (some 0 : OnePoint ℕ) (none : OnePoint ℕ) := by
  refine superior_menu (eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
  simp only [wel, Finset.sum_const_zero]
  refine Finset.sum_pos' (fun g _ => by split_ifs <;> norm_num) ⟨1, by simp; omega, ?_⟩
  rw [ite_eq_left ⟨by omega, by omega⟩]; norm_num

/-- **Compactness is not enough.** In a contract meeting every axiom, the menu is compact, every being's welfare lies
between 0 and 1 and is continuous in the law, and every law is beaten by another: no law is justified. -/
theorem compact_no_justified :
    IsCompact (menu.feasible : Set (OnePoint ℕ)) ∧ menu.feasible.Nonempty ∧
    (∀ s b, Continuous fun l : OnePoint ℕ => menu.welfare l s b) ∧
    (∀ l s b, 0 ≤ menu.welfare l s b ∧ menu.welfare l s b ≤ 1) ∧ ¬ ∃ l, menu.Justified l := by
  refine ⟨isCompact_univ, ⟨none, trivial⟩, fun _ b => wel_continuous b.1, fun l _ b => ?_, ?_⟩
  · show 0 ≤ wel l b.1 ∧ wel l b.1 ≤ 1
    rcases wel_mem l b.1 with h | h <;> rw [h] <;> norm_num
  · rintro ⟨l, -, hl⟩
    cases l with
    | none => exact hl _ trivial limit_beaten
    | some n => exact hl _ trivial (next_superior n)

end Lex.LongHorizon
