import Lex.VeilRanked
import Lex.WithinRules

open Finset Filter

namespace Lex.RuleResidues

open Contract

section Deep

variable {W : World} {C : Contract W}

def DeepestLoss (C : Contract W) (lP lB : C.Law) (lo : ℝ) : Prop :=
  ∃ s b, C.welfare lP s b < lo ∧ C.welfare lP s b < C.welfare lB s b

theorem cautious_prefers_ban {lP lB : C.Law} {lo hi : ℝ} (hB : Banded C lP lB lo hi)
    (hd : DeepestLoss C lP lB lo) :
    ∀ᶠ T in atTop, C.value T (fun x => min x lo) lP < C.value T (fun x => min x lo) lB := by
  obtain ⟨s₀, b₀, h0, h1⟩ := hd
  have key : ∀ s b, min (C.welfare lP s b) lo ≤ min (C.welfare lB s b) lo := by
    intro s b
    rcases le_or_gt (C.welfare lP s b) (C.welfare lB s b) with h | h
    · exact min_le_min_right lo h
    · rw [min_eq_right ((hB s b).2 h).1]
      exact min_le_right _ _
  refine General.eventually_valueP_lt (φ := fun x => min x lo) (w := C.welfare lP) (w' := C.welfare lB) key
    (s₀ := s₀) (b₀ := b₀) ?_
  show min (C.welfare lP s₀ b₀) lo < min (C.welfare lB s₀ b₀) lo
  rw [min_eq_left h0.le]
  exact lt_min h1 h0

theorem deep_ban_never_beaten {lP lB : C.Law} {lo hi : ℝ} (hB : Banded C lP lB lo hi)
    (hd : DeepestLoss C lP lB lo) :
    ¬ C.Superior lP lB ∧ (lB ∈ C.feasible → C.JustifiedWithin {lB, lP} lB) := by
  have h : ¬ C.Superior lP lB :=
    Contract.not_superior_of_lt (chooser_min lo) (cautious_prefers_ban hB hd)
  exact ⟨h, fun hF => RankedRules.justifiedWithin_pair hF h⟩

theorem deep_superior_iff {lP lB : C.Law} {lo hi : ℝ} (hB : Banded C lP lB lo hi) (hlh : lo < hi)
    (hd : DeepestLoss C lP lB lo) :
    C.Superior lB lP ↔ ∀ᶠ T in atTop, netGain C lP lB T ≤ 0 :=
  ⟨fun h => netGain_nonpos_of_prefers h.1, fun h =>
    ⟨prefers_of_banded hB hlh h, _, chooser_min lo, cautious_prefers_ban hB hd⟩⟩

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

section Least

variable {W : World} {C : Contract W} {ι : Type*}

def Meets (br : C.Law → Set ι) : Set C.Law := {l | br l = ∅}

def keepLeast (C : Contract W) (S : Set C.Law) (br : C.Law → Set ι) : Set C.Law :=
  {l | l ∈ S ∧ ∀ l' ∈ S, br l' ⊆ br l → br l ⊆ br l'}

theorem keepLeast_subset (S : Set C.Law) (br : C.Law → Set ι) : keepLeast C S br ⊆ S := fun _ h => h.1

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

theorem keepLeast_nonempty {S : Set C.Law} (br : C.Law → Set ι) (hfin : S.Finite) (hne : S.Nonempty) :
    (keepLeast C S br).Nonempty := by
  obtain ⟨l, hl⟩ := hfin.exists_minimalFor br S hne
  exact ⟨l, hl.1, fun l' hl' hle => hl.2 hl' hle⟩

theorem keepLeast_below {S : Set C.Law} (br : C.Law → Set ι) (hfin : S.Finite) {l : C.Law} (hl : l ∈ S) :
    ∃ l' ∈ keepLeast C S br, br l' ⊆ br l := by
  obtain ⟨l', hl'⟩ := (hfin.subset (Set.sep_subset S fun m => br m ⊆ br l)).exists_minimalFor br _
    ⟨l, hl, subset_rfl⟩
  exact ⟨l', ⟨hl'.1.1, fun m hm hle => hl'.2 ⟨hm, hle.trans hl'.1.2⟩ hle⟩, hl'.1.2⟩

theorem avoidable_case_binds {S : Set C.Law} {br : C.Law → Set ι} {l l' : C.Law} {i : ι} (hl' : l' ∈ S)
    (hle : br l' ⊆ br l) (hi : i ∈ br l) (hi' : i ∉ br l') : l ∉ keepLeast C S br :=
  fun h => hi' (h.2 l' hl' hle hi)

theorem keepLeast_holds {S : Set C.Law} {br : C.Law → Set ι} {i : ι}
    (h : ∀ l ∈ S, i ∈ br l → ∃ l' ∈ S, br l' ⊆ br l ∧ i ∉ br l') {l : C.Law} (hl : l ∈ keepLeast C S br) :
    i ∉ br l := fun hi => by
  obtain ⟨l', hl', hle, hi'⟩ := h l hl.1 hi
  exact avoidable_case_binds hl' hle hi hi' hl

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

theorem ruleBaseLeast_subset (rules : List (C.Law → Set ι)) : ruleBaseLeast C rules ⊆ C.feasible :=
  foldl_least_subset rules _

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

theorem ruleBaseLeast_eq {rules : List (C.Law → Set ι)} (h : ∃ l ∈ C.feasible, ∀ br ∈ rules, l ∈ Meets br) :
    ruleBaseLeast C rules = ruleBase C (rules.map Meets) :=
  foldl_least_eq rules h

theorem exists_justified_least (rules : List (C.Law → Set ι)) (hfin : C.feasible.Finite)
    (hne : C.feasible.Nonempty) : ∃ l, C.JustifiedWithin (ruleBaseLeast C rules) l := by
  obtain ⟨l, hl⟩ := foldl_least_nonempty rules hfin hne
  exact exists_justifiedWithin_of_finite _ hfin ⟨l, hl, ruleBaseLeast_subset rules hl⟩

end Least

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

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable def wDeep (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 2 then -5 else 0) else (if b = 2 then 0 else -4)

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
