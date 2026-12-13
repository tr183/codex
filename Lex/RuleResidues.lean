/-
Lex.RuleResidues: where a ranked rule overrides the veil, where it only settles a split, and how far a ranked rule that
cannot be met is set aside (Const. Arts 24(3), 64(1)(b), (c), 64(4)(b); an outside review of 13 December 2026).

1. **Deep losses: the permission never beats the ban** (`deep_ban_never_beaten`, `deep_superior_iff`, `deep_split`,
   `closed_region_rejected`). Let a permission move a deep loss (`Contract.Banded` at `lo < hi`) and let some being end
   strictly below `lo` under it: the tortured (or sacrificed) end lower than any being the permission saves would have.
   Then the permission is superior to the ban for NO net gain, however large: the cautious chooser `min (·, lo)`
   objects. The ban is superior exactly when the utilitarian's net gain is eventually not positive (the boundary
   `(1 - q) u = q A` included), and where it is eventually positive the choosers split and both laws are justified
   within the pair. So with deep losses the ranked rule settles a split; it does not override the veil. It overrides
   the veil only where the loss is not that deep, as in `RankedRules.Models.bomb_boundary`, where the tortured end
   higher than those the permission saves would have. Model `Models.deep_bomb`: a reliable ticking bomb with no abuse
   in which torture is the deepest loss; the choosers split.
2. **Setting a rule aside only as far as it cannot be met** (`keepLeast`, `ruleBaseLeast`). A ranked rule has cases
   (acts, beings, states); `br l` is the set of cases in which the law `l` breaks it. The core's step
   (`Contract.filterOr`) keeps every law in hand when none meets the rule in every case, so one unavoidable breach
   releases the rule everywhere (`filterOr_releases`). `keepLeast` keeps the laws whose breach no law in hand has a
   strictly smaller part of. It is the core's step wherever some law in hand meets the rule (`keepLeast_eq_filterOr`),
   never empties a finite nonempty set (`keepLeast_nonempty`), and keeps no law that breaks the rule in a case another
   law in hand avoids without a new breach (`avoidable_case_binds`, `keepLeast_holds`). Folded over the rules in rank
   order it agrees with `Contract.ruleBase` wherever some feasible law meets them all (`ruleBaseLeast_eq`) and always
   leaves a justified law on a finite menu (`exists_justified_least`).
3. **A limit on the menu is not a tie-break** (`limit_not_tiebreak`). Removing a law before the comparison can save a
   law that the removed law beats; choosing among the laws the comparison leaves cannot.
-/
import Lex.VeilRanked
import Lex.WithinRules

open Finset Filter

namespace Lex.RuleResidues

open Contract

/-! ## 1. Deep losses -/

section Deep

variable {W : World} {C : Contract W}

/-- Some being ends strictly below `lo` under the permission `lP`, having lost by it. -/
def DeepestLoss (C : Contract W) (lP lB : C.Law) (lo : ℝ) : Prop :=
  ∃ s b, C.welfare lP s b < lo ∧ C.welfare lP s b < C.welfare lB s b

/-- **The cautious chooser objects.** Where the move from the ban to the permission is banded at `lo < hi` and some
being ends strictly below `lo`, the chooser `min (·, lo)` strictly prefers the ban at every long enough horizon. -/
theorem cautious_prefers_ban {lP lB : C.Law} {lo hi : ℝ} (hB : Banded C lP lB lo hi)
    (hd : DeepestLoss C lP lB lo) :
    ∀ᶠ T in atTop, C.value T (fun x => min x lo) lP < C.value T (fun x => min x lo) lB := by
  obtain ⟨s₀, b₀, h0, h1⟩ := hd
  refine (eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
  have key : ∀ s b, min (C.welfare lP s b) lo ≤ min (C.welfare lB s b) lo := by
    intro s b
    rcases le_or_gt (C.welfare lP s b) (C.welfare lB s b) with h | h
    · exact min_le_min_right lo h
    · rw [min_eq_right ((hB s b).2 h).1]
      exact min_le_right _ _
  unfold Contract.value
  refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (key s b) (Contract.weight_pos s b).le) ⟨s₀, C.mem_states s₀, ?_⟩
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (key s₀ b) (Contract.weight_pos s₀ b).le)
    ⟨b₀, W.mem_upto.2 hT, ?_⟩
  refine mul_lt_mul_of_pos_left ?_ (Contract.weight_pos s₀ b₀)
  show min (C.welfare lP s₀ b₀) lo < min (C.welfare lB s₀ b₀) lo
  rw [min_eq_left h0.le]
  exact lt_min h1 h0

/-- **With the deepest loss on its side the ban is never beaten** (whatever the permission saves): the permission is
not superior, and the ban is justified within the pair. -/
theorem deep_ban_never_beaten {lP lB : C.Law} {lo hi : ℝ} (hB : Banded C lP lB lo hi)
    (hd : DeepestLoss C lP lB lo) :
    ¬ C.Superior lP lB ∧ (lB ∈ C.feasible → C.JustifiedWithin {lB, lP} lB) := by
  have h : ¬ C.Superior lP lB :=
    Contract.not_superior_of_lt (chooser_min lo) (cautious_prefers_ban hB hd)
  exact ⟨h, fun hF => RankedRules.justifiedWithin_pair hF h⟩

/-- **The exact condition, the boundary included.** The ban is superior (every chooser weakly, the cautious one
strictly) exactly when the utilitarian's net gain from the permission is eventually not positive. -/
theorem deep_superior_iff {lP lB : C.Law} {lo hi : ℝ} (hB : Banded C lP lB lo hi) (hlh : lo < hi)
    (hd : DeepestLoss C lP lB lo) :
    C.Superior lB lP ↔ ∀ᶠ T in atTop, netGain C lP lB T ≤ 0 :=
  ⟨fun h => netGain_nonpos_of_prefers h.1, fun h =>
    ⟨prefers_of_banded hB hlh h, _, chooser_min lo, cautious_prefers_ban hB hd⟩⟩

/-- **Above the boundary the choosers split**: where the net gain is eventually positive the utilitarian strictly
prefers the permission and the cautious chooser the ban; neither law is superior, and each is justified within the
pair. A ranked rule for the ban settles that split. -/
theorem deep_split {lP lB : C.Law} {lo hi : ℝ} (hB : Banded C lP lB lo hi) (hlh : lo < hi)
    (hd : DeepestLoss C lP lB lo) (hnet : ∀ᶠ T in atTop, 0 < netGain C lP lB T) (hFB : lB ∈ C.feasible)
    (hFP : lP ∈ C.feasible) :
    (¬ C.Superior lP lB ∧ ¬ C.Superior lB lP) ∧
      C.JustifiedWithin {lB, lP} lB ∧ C.JustifiedWithin {lB, lP} lP := by
  obtain ⟨h1, h2⟩ := deep_ban_never_beaten hB hd
  have h3 : ¬ C.Superior lB lP := fun h => by
    obtain ⟨T, ha, hb⟩ := (((deep_superior_iff hB hlh hd).1 h).and hnet).exists
    linarith
  refine ⟨⟨h1, h3⟩, h2 hFB, ?_⟩
  rw [Set.pair_comm]
  exact RankedRules.justifiedWithin_pair hFP h3

/-- **The closed region** (`VeilRanked.certified_permission_rejected` with its boundary). If the honest use brings at
most `u` in each state in which the office is good and `(1 - q) u ≤ q A`, `q` the office's chance of being bad, the ban
meets the veil's verdict. -/
theorem closed_region_rejected {lP lB : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Exception C lP lB o G A hon) {lo hi : ℝ} (hB : Banded C lP lB lo hi) (hlh : lo < hi)
    (hd : DeepestLoss C lP lB lo) {u : ℝ} (hu : ∀ s, ¬ C.bad s o → hon s ≤ u)
    (hreg : (1 - pBad C o / mass C) * u ≤ pBad C o / mass C * A) : RankedRules.Verdict C lB lP := by
  refine RankedRules.verdict_of_superior ((deep_superior_iff hB hlh hd).2 (hE.netGain_eq.mono fun T hT => ?_))
  have h1 := honestTotal_le hu
  have hm := mass_pos_of_actor (C := C) hE.official
  have e1 : (mass C - pBad C o) * u = mass C * ((1 - pBad C o / mass C) * u) := by field_simp
  have e2 : pBad C o * A = mass C * (pBad C o / mass C * A) := by field_simp
  have h2 := mul_le_mul_of_nonneg_left hreg hm.le
  rw [hT]
  linarith

end Deep

/-! ## 2. Setting a rule aside only as far as it cannot be met -/

section Least

variable {W : World} {C : Contract W} {ι : Type*}

/-- The laws that meet a rule with breach sets `br`: no case broken. -/
def Meets (br : C.Law → Set ι) : Set C.Law := {l | br l = ∅}

/-- **One step with the least breach.** Of the laws in `S`, keep those whose breach of the rule contains no strictly
smaller breach of a law in `S`. -/
def keepLeast (C : Contract W) (S : Set C.Law) (br : C.Law → Set ι) : Set C.Law :=
  {l | l ∈ S ∧ ∀ l' ∈ S, br l' ⊆ br l → br l ⊆ br l'}

theorem keepLeast_subset (S : Set C.Law) (br : C.Law → Set ι) : keepLeast C S br ⊆ S := fun _ h => h.1

/-- **The step is the core's wherever the rule can be met.** -/
theorem keepLeast_eq_filterOr {S : Set C.Law} {br : C.Law → Set ι} (h : ∃ l ∈ S, l ∈ Meets br) :
    keepLeast C S br = filterOr C S (· ∈ Meets br) := by
  obtain ⟨l0, h0, hm⟩ := h
  ext l
  constructor
  · rintro ⟨hl, hmin⟩
    refine ⟨hl, Or.inl ?_⟩
    have e : br l0 = ∅ := hm
    have := hmin l0 h0 (by rw [e]; exact Set.empty_subset _)
    rw [e] at this
    exact Set.subset_empty_iff.1 this
  · rintro ⟨hl, hP⟩
    have e : br l = ∅ := hP.resolve_right fun hn => hn l0 h0 hm
    exact ⟨hl, fun l' _ _ => by rw [e]; exact Set.empty_subset _⟩

/-- **The step never empties a finite nonempty set.** -/
theorem keepLeast_nonempty {S : Set C.Law} (br : C.Law → Set ι) (hfin : S.Finite) (hne : S.Nonempty) :
    (keepLeast C S br).Nonempty := by
  obtain ⟨l, hl⟩ := hfin.exists_minimalFor br S hne
  exact ⟨l, hl.1, fun l' hl' hle => hl.2 hl' hle⟩

/-- On a finite set every law has a kept law that breaks the rule in no case the first does not. -/
theorem keepLeast_below {S : Set C.Law} (br : C.Law → Set ι) (hfin : S.Finite) {l : C.Law} (hl : l ∈ S) :
    ∃ l' ∈ keepLeast C S br, br l' ⊆ br l := by
  obtain ⟨l', hl'⟩ := (hfin.subset (Set.sep_subset S fun m => br m ⊆ br l)).exists_minimalFor br _
    ⟨l, hl, subset_rfl⟩
  exact ⟨l', ⟨hl'.1.1, fun m hm hle => hl'.2 ⟨hm, hle.trans hl'.1.2⟩ hle⟩, hl'.1.2⟩

/-- **An avoidable breach is not excused.** A law that breaks the rule in a case `i` is not kept if a law in hand
avoids that case and breaks the rule in no case the first law does not. -/
theorem avoidable_case_binds {S : Set C.Law} {br : C.Law → Set ι} {l l' : C.Law} {i : ι} (hl' : l' ∈ S)
    (hle : br l' ⊆ br l) (hi : i ∈ br l) (hi' : i ∉ br l') : l ∉ keepLeast C S br :=
  fun h => hi' (h.2 l' hl' hle hi)

/-- **The rule still binds in every case that can be met apart from the rest.** If from every law in hand that breaks
the rule in the case `i` there is a law in hand that avoids `i` and breaks the rule in no new case, no kept law breaks
it in `i`. -/
theorem keepLeast_holds {S : Set C.Law} {br : C.Law → Set ι} {i : ι}
    (h : ∀ l ∈ S, i ∈ br l → ∃ l' ∈ S, br l' ⊆ br l ∧ i ∉ br l') {l : C.Law} (hl : l ∈ keepLeast C S br) :
    i ∉ br l := fun hi => by
  obtain ⟨l', hl', hle, hi'⟩ := h l hl.1 hi
  exact avoidable_case_binds hl' hle hi hi' hl

/-- **The core's step releases the whole rule.** Two laws in hand break a rule in the case `i`, which none avoids; one
breaks it also in the unrelated case `j`. The core's step keeps both; the step with the least breach keeps only the
law that respects the rule in `j`. -/
theorem filterOr_releases {a b : C.Law} {br : C.Law → Set ι} {i j : ι} (ha : br a = {i}) (hb : br b = {i, j})
    (hij : j ≠ i) :
    filterOr C {a, b} (· ∈ Meets br) = {a, b} ∧ keepLeast C {a, b} br = {a} := by
  constructor
  · refine filterOr_eq_of_not ?_
    rintro ⟨l, hl, hm⟩
    have e : br l = ∅ := hm
    rcases Set.mem_insert_iff.1 hl with rfl | hl
    · rw [ha] at e; exact Set.singleton_ne_empty i e
    · rw [Set.mem_singleton_iff] at hl
      subst hl
      rw [hb] at e; exact (Set.insert_nonempty _ _).ne_empty e
  · have hj : j ∉ br a := by rw [ha]; exact hij
    ext l
    constructor
    · intro h
      rcases Set.mem_insert_iff.1 h.1 with rfl | hl
      · rfl
      · rw [Set.mem_singleton_iff] at hl
        subst hl
        exact absurd h (avoidable_case_binds (i := j) (Set.mem_insert _ _)
          (by rw [ha, hb]; exact Set.singleton_subset_iff.2 (Set.mem_insert _ _))
          (by rw [hb]; exact Set.mem_insert_of_mem _ rfl) hj)
    · intro h
      rw [Set.mem_singleton_iff] at h
      subst h
      refine ⟨Set.mem_insert _ _, fun l' hl' _ => ?_⟩
      rcases Set.mem_insert_iff.1 hl' with rfl | hl'
      · exact subset_rfl
      · rw [Set.mem_singleton_iff] at hl'
        subst hl'
        rw [ha, hb]
        exact Set.singleton_subset_iff.2 (Set.mem_insert _ _)

/-- The rules in rank order, each set aside only as far as it cannot be met. -/
def ruleBaseLeast (C : Contract W) (rules : List (C.Law → Set ι)) : Set C.Law :=
  rules.foldl (fun S br => keepLeast C S br) C.feasible

theorem foldl_least_subset (rules : List (C.Law → Set ι)) (S : Set C.Law) :
    rules.foldl (fun S br => keepLeast C S br) S ⊆ S := by
  induction rules generalizing S with
  | nil => exact subset_rfl
  | cons br rs ih => exact (ih _).trans (keepLeast_subset S br)

theorem foldl_least_nonempty (rules : List (C.Law → Set ι)) {S : Set C.Law} (hfin : S.Finite) (hne : S.Nonempty) :
    (rules.foldl (fun S br => keepLeast C S br) S).Nonempty := by
  induction rules generalizing S with
  | nil => exact hne
  | cons br rs ih => exact ih (hfin.subset (keepLeast_subset S br)) (keepLeast_nonempty br hfin hne)

/-- The rules leave only feasible laws. -/
theorem ruleBaseLeast_subset (rules : List (C.Law → Set ι)) : ruleBaseLeast C rules ⊆ C.feasible :=
  foldl_least_subset rules _

/-- The last rule acts on what the rules before it leave, and never changes what they require. -/
theorem ruleBaseLeast_append (rules : List (C.Law → Set ι)) (br : C.Law → Set ι) :
    ruleBaseLeast C (rules ++ [br]) = keepLeast C (ruleBaseLeast C rules) br := by
  unfold ruleBaseLeast
  rw [List.foldl_append]
  rfl

theorem foldl_least_eq (rules : List (C.Law → Set ι)) {S : Set C.Law} (h : ∃ l ∈ S, ∀ br ∈ rules, l ∈ Meets br) :
    rules.foldl (fun S br => keepLeast C S br) S =
      (rules.map Meets).foldl (fun S R => filterOr C S (· ∈ R)) S := by
  induction rules generalizing S with
  | nil => rfl
  | cons br rs ih =>
    obtain ⟨l0, h0, hall⟩ := h
    have hm := hall br List.mem_cons_self
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, keepLeast_eq_filterOr ⟨l0, h0, hm⟩]
    exact ih ⟨l0, mem_filterOr h0 hm, fun br' h' => hall br' (List.mem_cons_of_mem _ h')⟩

/-- **The same order wherever the rules can all be met**: where some feasible law meets every rule, the rules leave
what `Contract.ruleBase` leaves, so every result on that case stands. -/
theorem ruleBaseLeast_eq {rules : List (C.Law → Set ι)} (h : ∃ l ∈ C.feasible, ∀ br ∈ rules, l ∈ Meets br) :
    ruleBaseLeast C rules = ruleBase C (rules.map Meets) :=
  foldl_least_eq rules h

/-- **A law always results**: on a finite nonempty menu some law is justified within what the rules leave. -/
theorem exists_justified_least (rules : List (C.Law → Set ι)) (hfin : C.feasible.Finite)
    (hne : C.feasible.Nonempty) : ∃ l, C.JustifiedWithin (ruleBaseLeast C rules) l := by
  obtain ⟨l, hl⟩ := foldl_least_nonempty rules hfin hne
  exact exists_justifiedWithin_of_finite _ hfin ⟨l, hl, ruleBaseLeast_subset rules hl⟩

end Least

/-! ## 3. A limit on the menu is not a tie-break -/

/-- **Removing a law before the comparison can save a law it beats.** Three laws over two equally likely positions:
`A = (4, 4)`, `B = (1, 9)`, `L = (0, 17/2)`. The choosers split between `A` and `B`; every chooser weakly prefers `B` to
`L`, the utilitarian strictly; and the choosers split between `A` and `L`. A tie-break that favours `A` is applied to
what the comparison leaves, `A` and `B`, and `L` stays rejected. A limit that removes `B` from the menu leaves `A` and
`L`, and nothing rejects `L`. -/
theorem limit_not_tiebreak :
    ((∃ φ : ℝ → ℝ, Chooser φ ∧ φ 1 + φ 9 < φ 4 + φ 4) ∧ ∃ φ : ℝ → ℝ, Chooser φ ∧ φ 4 + φ 4 < φ 1 + φ 9) ∧
    ((∀ φ : ℝ → ℝ, Chooser φ → φ 0 + φ (17 / 2) ≤ φ 1 + φ 9) ∧
      ∃ φ : ℝ → ℝ, Chooser φ ∧ φ 0 + φ (17 / 2) < φ 1 + φ 9) ∧
    ((∃ φ : ℝ → ℝ, Chooser φ ∧ φ 0 + φ (17 / 2) < φ 4 + φ 4) ∧
      ∃ φ : ℝ → ℝ, Chooser φ ∧ φ 4 + φ 4 < φ 0 + φ (17 / 2)) := by
  refine ⟨⟨⟨_, chooser_min 4, ?_⟩, id, chooser_id, ?_⟩, ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩,
    ⟨_, chooser_min 4, ?_⟩, id, chooser_id, ?_⟩
  · norm_num [min_def]
  · norm_num
  · linarith [hφ.1 (show (0 : ℝ) ≤ 1 by norm_num), hφ.1 (show (17 / 2 : ℝ) ≤ 9 by norm_num)]
  · norm_num
  · norm_num [min_def]
  · norm_num

/-! ## 4. A model -/

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-- A reliable ticking bomb with no abuse in which torture is the deepest loss: without torture persons 0 and 1 end
at −4; with it they end at 0 and person 2 falls from 0 to −5. -/
noncomputable def wDeep (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 2 then -5 else 0) else (if b = 2 then 0 else -4)

/-- **With the deepest loss the reliable ticking bomb is a split, not a verdict against the ban** (G3): the move is
banded at `-4 < 0`, the permission has a positive net gain, neither law is superior, and both are justified. Compare
`RankedRules.Models.bomb_boundary`, where the tortured end at −3, above the −4 of those saved, and every chooser
prefers the permission. -/
theorem deep_bomb :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lP lB : C.Law), BadMinority C ∧ Banded C lP lB (-4) 0 ∧
      DeepestLoss C lP lB (-4) ∧ (∀ᶠ T in atTop, 0 < netGain C lP lB T) ∧
      ¬ C.Superior lP lB ∧ ¬ C.Superior lB lP ∧ C.Justified lB ∧ C.Justified lP := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wDeep (fun _ _ _ => ()) (fun _ _ => True)
  have hB : Banded C true false (-4) 0 := by
    intro s b
    show (wDeep true s b < wDeep false s b → _ ∧ _) ∧ (wDeep false s b < wDeep true s b → _ ∧ _)
    change (wDeep true s b < wDeep false s b → wDeep true s b ≤ -4 ∧ wDeep false s b ≤ 0) ∧
      (wDeep false s b < wDeep true s b → -4 ≤ wDeep false s b ∧ 0 ≤ wDeep true s b)
    by_cases h : b = 2 <;> simp only [wDeep, h, ite_true, ite_false] <;> norm_num
  have hd : DeepestLoss C true false (-4) := by
    refine ⟨((0 : Fin 3), ()), (2 : Fin 3), ?_, ?_⟩
    · change wDeep true ((0 : Fin 3), ()) 2 < -4
      norm_num [wDeep]
    · change wDeep true ((0 : Fin 3), ()) 2 < wDeep false ((0 : Fin 3), ()) 2
      norm_num [wDeep]
  have hnet : ∀ᶠ T in atTop, 0 < netGain C true false T := Eventually.of_forall fun T => by
    rw [← Contract.value_id_sub, mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wDeep]
  obtain ⟨⟨h1, h2⟩, -, -⟩ := deep_split hB (by norm_num) hd hnet (Set.mem_univ _) (Set.mem_univ _)
  exact ⟨C, true, false, mk3_badMinority _ _ _, hB, hd, hnet, h1, h2, (mk3_justified_iff _ _ _ false).2 h1,
    (mk3_justified_iff _ _ _ true).2 h2⟩

end Models

end Lex.RuleResidues
