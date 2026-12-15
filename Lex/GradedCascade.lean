import Lex.ChoiceConsistency

open Filter

namespace Lex.GradedCascade

open Lex.ChoiceConsistency

section Abstract

variable {α : Type*}

def gradedOn : List (α → ℝ) → Set α → Set α
  | [], M => M
  | g :: gs, M => gradedOn gs (argmaxOn g M)

def lexGe : List (α → ℝ) → α → α → Prop
  | [], _, _ => True
  | g :: gs, x, y => g y < g x ∨ (g x = g y ∧ lexGe gs x y)

theorem lexGe_refl (gs : List (α → ℝ)) (x : α) : lexGe gs x x := by
  induction gs with
  | nil => trivial
  | cons g gs ih => exact Or.inr ⟨rfl, ih⟩

theorem lexGe_total (gs : List (α → ℝ)) (x y : α) : lexGe gs x y ∨ lexGe gs y x := by
  induction gs with
  | nil => exact Or.inl trivial
  | cons g gs ih =>
    rcases lt_trichotomy (g x) (g y) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases ih with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inl (Or.inl h)

theorem lexGe_trans (gs : List (α → ℝ)) (x y z : α) : lexGe gs x y → lexGe gs y z → lexGe gs x z := by
  induction gs with
  | nil => intro _ _; trivial
  | cons g gs ih =>
    rintro (h1 | ⟨e1, h1⟩) (h2 | ⟨e2, h2⟩)
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (by rw [← e2]; exact h1)
    · exact Or.inl (by rw [e1]; exact h2)
    · exact Or.inr ⟨e1.trans e2, ih h1 h2⟩

theorem gradedOn_eq (gs : List (α → ℝ)) (M : Set α) :
    gradedOn gs M = {x | x ∈ M ∧ ∀ y ∈ M, lexGe gs x y} := by
  induction gs generalizing M with
  | nil =>
    ext x
    exact ⟨fun h => ⟨h, fun _ _ => trivial⟩, fun h => h.1⟩
  | cons g gs ih =>
    show gradedOn gs (argmaxOn g M) = _
    rw [ih]
    ext x
    constructor
    · rintro ⟨⟨hxM, hmax⟩, hlex⟩
      refine ⟨hxM, fun y hy => ?_⟩
      rcases lt_or_eq_of_le (hmax y hy) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.symm, hlex y ⟨hy, fun z hz => by rw [h]; exact hmax z hz⟩⟩
    · rintro ⟨hxM, h⟩
      refine ⟨⟨hxM, fun y hy => ?_⟩, fun y hy => ?_⟩
      · rcases h y hy with h' | ⟨e, -⟩
        · exact le_of_lt h'
        · exact le_of_eq e.symm
      · rcases h y hy.1 with h' | ⟨-, h'⟩
        · exact absurd (hy.2 x hxM) (not_le.2 h')
        · exact h'

theorem gradedOn_subset (gs : List (α → ℝ)) (M : Set α) : gradedOn gs M ⊆ M := by
  rw [gradedOn_eq]; exact fun _ h => h.1

theorem gradedOn_cons_subset (g : α → ℝ) (gs : List (α → ℝ)) (M : Set α) :
    gradedOn (g :: gs) M ⊆ argmaxOn g M :=
  gradedOn_subset gs (argmaxOn g M)

theorem gradedOn_append (gs hs : List (α → ℝ)) (M : Set α) :
    gradedOn (gs ++ hs) M = gradedOn hs (gradedOn gs M) := by
  induction gs generalizing M with
  | nil => rfl
  | cons g gs ih => exact ih (argmaxOn g M)

theorem gradedOn_nonempty (gs : List (α → ℝ)) {M : Set α} (hM : M.Finite) (hne : M.Nonempty) :
    (gradedOn gs M).Nonempty := by
  induction gs generalizing M with
  | nil => exact hne
  | cons g gs ih =>
    exact ih (hM.subset (argmaxOn_subset g M)) (argmaxOn_nonempty g hM hne)

theorem gradedOn_rationalizable (gs : List (α → ℝ)) : Rationalizable (gradedOn gs) :=
  ⟨lexGe gs, lexGe_trans gs, lexGe_total gs, fun M _ => gradedOn_eq gs M⟩

theorem gradedOn_warp (gs : List (α → ℝ)) : WARP (gradedOn gs) :=
  warp_of_rationalizable (gradedOn_rationalizable gs)

theorem gradedOn_alpha (gs : List (α → ℝ)) : SenAlpha (gradedOn gs) :=
  alpha_of_warp (gradedOn_warp gs)

theorem gradedOn_beta (gs : List (α → ℝ)) : SenBeta (gradedOn gs) :=
  beta_of_warp (gradedOn_warp gs) (gradedOn_subset gs)

theorem gradedOn_pathIndep (gs : List (α → ℝ)) : PathIndep (gradedOn gs) :=
  pathIndep_of_warp (gradedOn_warp gs) (gradedOn_subset gs) fun _ hM hne => gradedOn_nonempty gs hM hne

theorem gradedOn_outcast (gs : List (α → ℝ)) : Outcast (gradedOn gs) := by
  intro M N hN hMN hsub
  rcases (gradedOn gs N).eq_empty_or_nonempty with he | hne
  ·
    have hN0 : N = ∅ := by
      by_contra h
      exact (Set.nonempty_iff_ne_empty.1 (gradedOn_nonempty gs hN (Set.nonempty_iff_ne_empty.2 h))) he
    have hM0 : M = ∅ := Set.eq_empty_of_subset_empty (by rw [← hN0]; exact hMN)
    rw [hM0, hN0]
  · obtain ⟨a, ha⟩ := hne
    rw [gradedOn_warp gs M N hN hMN ⟨a, ha, hsub ha⟩]
    exact Set.inter_eq_left.2 hsub

theorem gradedOn_eq_argmaxOn {gs : List (α → ℝ)} {rk : α → ℝ} (h : ∀ x y, lexGe gs x y ↔ rk y ≤ rk x)
    (M : Set α) : gradedOn gs M = argmaxOn rk M := by
  rw [gradedOn_eq]
  ext x
  exact ⟨fun hx => ⟨hx.1, fun y hy => (h x y).1 (hx.2 y hy)⟩, fun hx => ⟨hx.1, fun y hy => (h x y).2 (hx.2 y hy)⟩⟩

theorem argmaxOn_of_const {c : α → ℝ} (h : ∀ x y, c y ≤ c x) (S : Set α) : argmaxOn c S = S := by
  ext x
  exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun y _ => h x y⟩⟩

theorem rationalizable_iff_grade [Finite α] {Ch : Set α → Set α} :
    Rationalizable Ch ↔ ∃ g : α → ℝ, ∀ M : Set α, M.Finite → Ch M = argmaxOn g M := by
  constructor
  · rintro ⟨R, htr, htot, hCh⟩
    have hrefl : ∀ x, R x x := fun x => (htot x x).elim id id
    refine ⟨fun x => (Set.ncard {z | R x z} : ℝ), fun M hM => ?_⟩
    have key : ∀ x y, R x y ↔ (Set.ncard {z | R y z} : ℝ) ≤ (Set.ncard {z | R x z} : ℝ) := by
      intro x y
      constructor
      · intro hxy
        exact Nat.cast_le.2 (Set.ncard_le_ncard fun z hz => htr _ _ _ hxy hz)
      · intro hle
        by_contra hxy
        have hyx : R y x := (htot x y).resolve_left hxy
        have hss : {z | R x z} ⊂ {z | R y z} :=
          ⟨fun z hz => htr _ _ _ hyx hz, fun hsub => hxy (hsub (hrefl y))⟩
        exact absurd hle (not_le.2 (Nat.cast_lt.2 (Set.ncard_lt_ncard hss)))
    rw [hCh M hM]
    ext x
    exact ⟨fun hx => ⟨hx.1, fun y hy => (key x y).1 (hx.2 y hy)⟩,
      fun hx => ⟨hx.1, fun y hy => (key x y).2 (hx.2 y hy)⟩⟩
  · rintro ⟨g, hg⟩
    exact ⟨fun x y => g y ≤ g x, fun _ _ _ h1 h2 => h2.trans h1, fun x y => le_total (g y) (g x),
      fun M hM => hg M hM⟩

open Classical in

noncomputable def ind (P : α → Prop) (x : α) : ℝ := if P x then 1 else 0

theorem argmaxOn_ind (S : Set α) (P : α → Prop) : argmaxOn (ind P) S = fallback S P := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    by_cases hp : P x
    · exact Or.inl hp
    · refine Or.inr fun y hy hpy => ?_
      have := h y hy
      simp only [ind, if_pos hpy, if_neg hp] at this
      norm_num at this
  · rintro ⟨hx, hp | hn⟩
    · refine ⟨hx, fun y _ => ?_⟩
      simp only [ind, if_pos hp]
      split_ifs <;> norm_num
    · exact ⟨hx, fun y hy => by simp only [ind, if_neg (hn y hy), if_neg (hn x hx), le_refl]⟩

theorem argmaxOn_ind_all {P : α → Prop} (h : ∀ x, P x) (S : Set α) : argmaxOn (ind P) S = S :=
  argmaxOn_of_const (fun x y => by simp only [ind, if_pos (h x), if_pos (h y), le_refl]) S

theorem argmaxOn_ind_none {P : α → Prop} (h : ∀ x, ¬ P x) (S : Set α) : argmaxOn (ind P) S = S :=
  argmaxOn_of_const (fun x y => by simp only [ind, if_neg (h x), if_neg (h y), le_refl]) S

def chain : List (α → Prop) → Set α → Set α
  | [], S => S
  | P :: Ps, S => chain Ps (fallback S P)

theorem chain_eq_gradedOn (Ps : List (α → Prop)) (S : Set α) : chain Ps S = gradedOn (Ps.map ind) S := by
  induction Ps generalizing S with
  | nil => rfl
  | cons P Ps ih =>
    show chain Ps (fallback S P) = gradedOn (Ps.map ind) (argmaxOn (ind P) S)
    rw [argmaxOn_ind, ih]

theorem chain_rationalizable (Ps : List (α → Prop)) : Rationalizable (chain Ps) := by
  have h : chain Ps = gradedOn (Ps.map ind) := funext fun S => chain_eq_gradedOn Ps S
  rw [h]
  exact gradedOn_rationalizable _

def Respects (r : α → α → Prop) (Ch : Set α → Set α) : Prop :=
  ∀ M : Set α, M.Finite → ∀ x y, y ∈ M → r y x → x ∉ Ch M

def SymmetricOn (r : α → α → Prop) (Ch : Set α → Set α) : Prop :=
  ∀ x y, x ≠ y → ¬ r x y → ¬ r y x → Ch {x, y} = {x, y}

theorem not_beta_of_symmetric {r : α → α → Prop} {Ch : Set α → Set α} (hsub : ∀ M, Ch M ⊆ M)
    (hne : ∀ M : Set α, M.Finite → M.Nonempty → (Ch M).Nonempty) (hR : Respects r Ch) (hS : SymmetricOn r Ch)
    {x y z : α} (hzy : r z y) (hxy : x ≠ y) (hxy1 : ¬ r x y) (hxy2 : ¬ r y x) (hxz : x ≠ z) (hxz1 : ¬ r x z)
    (hxz2 : ¬ r z x) : ¬ SenBeta Ch := by
  intro hβ
  have hfin : ({x, y, z} : Set α).Finite := Set.toFinite _
  have hy : y ∉ Ch {x, y, z} := hR _ hfin y z (by simp) hzy
  have hxyS : ({x, y} : Set α) ⊆ {x, y, z} := by
    intro a ha; rcases ha with rfl | rfl <;> simp
  have hxzS : ({x, z} : Set α) ⊆ {x, y, z} := by
    intro a ha; rcases ha with rfl | rfl <;> simp
  have hCxy := hS x y hxy hxy1 hxy2
  have hCxz := hS x z hxz hxz1 hxz2
  have hxN : x ∈ Ch {x, y, z} := by
    obtain ⟨w, hw⟩ := hne _ hfin (Set.insert_nonempty _ _)
    rcases hsub _ hw with h | h | h
    · rw [h] at hw; exact hw
    · rw [h] at hw; exact absurd hw hy
    · have h' : w = z := h
      rw [h'] at hw
      exact hβ {x, z} {x, y, z} hfin hxzS z (by rw [hCxz]; simp) x (by rw [hCxz]; simp) hw
  exact hy (hβ {x, y} {x, y, z} hfin hxyS x (by rw [hCxy]; simp) y (by rw [hCxy]; simp) hxN)

theorem not_rationalizable_of_symmetric {r : α → α → Prop} {Ch : Set α → Set α} (hsub : ∀ M, Ch M ⊆ M)
    (hne : ∀ M : Set α, M.Finite → M.Nonempty → (Ch M).Nonempty) (hR : Respects r Ch) (hS : SymmetricOn r Ch)
    {x y z : α} (hzy : r z y) (hxy : x ≠ y) (hxy1 : ¬ r x y) (hxy2 : ¬ r y x) (hxz : x ≠ z) (hxz1 : ¬ r x z)
    (hxz2 : ¬ r z x) : ¬ Rationalizable Ch := fun h =>
  not_beta_of_symmetric hsub hne hR hS hzy hxy hxy1 hxy2 hxz hxz1 hxz2
    (beta_of_warp (warp_of_rationalizable h) hsub)

theorem respects_of_strict {r : α → α → Prop} {g : α → ℝ} (hg : ∀ x y, r y x → g x < g y) :
    Respects r (argmaxOn g) :=
  fun _ _ x y hy hyx hx => absurd (hx.2 y hy) (not_le.2 (hg x y hyx))

theorem grade_of_rationalizable_respects [Finite α] {r : α → α → Prop} {Ch : Set α → Set α}
    (hRat : Rationalizable Ch) (hR : Respects r Ch) :
    ∃ g : α → ℝ, (∀ M : Set α, M.Finite → Ch M = argmaxOn g M) ∧ ∀ x y, r y x → g x < g y := by
  obtain ⟨g, hg⟩ := rationalizable_iff_grade.1 hRat
  refine ⟨g, hg, fun x y hyx => ?_⟩
  by_contra hlt
  have hle : g y ≤ g x := not_lt.1 hlt
  have hfin : ({x, y} : Set α).Finite := Set.toFinite _
  apply hR {x, y} hfin x y (by simp) hyx
  rw [hg _ hfin]
  refine ⟨by simp, fun z hz => ?_⟩
  rcases hz with rfl | rfl
  · exact le_rfl
  · exact hle

theorem completion_breaks_symmetry {g : α → ℝ} {x y z : α} (hyz : g y < g z) :
    argmaxOn g {x, y} ≠ {x, y} ∨ argmaxOn g {x, z} ≠ {x, z} := by
  by_cases h : g x ≤ g y
  · right
    intro he
    have hx : x ∈ argmaxOn g {x, z} := by rw [he]; simp
    exact absurd (hx.2 z (by simp)) (not_le.2 (lt_of_le_of_lt h hyz))
  · left
    intro he
    have hy : y ∈ argmaxOn g {x, y} := by rw [he]; simp
    exact h (hy.2 x (by simp))

end Abstract

section Contract

open Contract

variable {W : World} {C : Contract W}

def dominators (C : Contract W) (l : C.Law) : Set C.Law := {l' | l' ∈ C.feasible ∧ C.Superior l' l}

noncomputable def veilGrade (C : Contract W) (l : C.Law) : ℝ := - ((dominators C l).ncard : ℝ)

theorem dominators_finite (hfin : C.feasible.Finite) (l : C.Law) : (dominators C l).Finite :=
  hfin.subset fun _ h => h.1

theorem veilGrade_le_zero (l : C.Law) : veilGrade C l ≤ 0 := by
  unfold veilGrade; exact neg_nonpos.2 (Nat.cast_nonneg _)

theorem veilGrade_strict (hfin : C.feasible.Finite) {x y : C.Law} (hy : y ∈ C.feasible) (h : C.Superior y x) :
    veilGrade C x < veilGrade C y := by
  unfold veilGrade
  have hss : dominators C y ⊂ dominators C x :=
    ⟨fun l' hl' => ⟨hl'.1, sup_trans _ _ _ hl'.2 h⟩, fun hsub => sup_irrefl y (hsub ⟨hy, h⟩).2⟩
  have := Set.ncard_lt_ncard hss (dominators_finite hfin x)
  exact neg_lt_neg (Nat.cast_lt.2 this)

theorem veilGrade_eq_zero_iff (hfin : C.feasible.Finite) (l : C.Law) :
    veilGrade C l = 0 ↔ ∀ l' ∈ C.feasible, ¬ C.Superior l' l := by
  unfold veilGrade
  rw [neg_eq_zero, Nat.cast_eq_zero, Set.ncard_eq_zero (dominators_finite hfin l)]
  constructor
  · intro h l' hl' hs
    have : l' ∈ dominators C l := ⟨hl', hs⟩
    rw [h] at this
    exact this
  · intro h
    ext l'
    exact ⟨fun hl' => h l' hl'.1 hl'.2, fun h' => h'.elim⟩

theorem argmax_veilGrade (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    argmaxOn (veilGrade C) C.feasible = JustOn C C.feasible := by
  obtain ⟨l0, hl0F, hl0⟩ := exists_justified hfin hne
  have h0 : veilGrade C l0 = 0 := (veilGrade_eq_zero_iff hfin l0).2 hl0
  ext x
  constructor
  · rintro ⟨hx, hmax⟩
    have hx0 : veilGrade C x = 0 :=
      le_antisymm (veilGrade_le_zero x) (by rw [← h0]; exact hmax l0 hl0F)
    exact ⟨hx, (veilGrade_eq_zero_iff hfin x).1 hx0⟩
  · rintro ⟨hx, hJ⟩
    refine ⟨hx, fun y _ => ?_⟩
    rw [(veilGrade_eq_zero_iff hfin x).2 hJ]
    exact veilGrade_le_zero y

noncomputable def grades (C : Contract W) (I : Institutions C) (t : ℝ) (V : Finset W.Being) : List (C.Law → ℝ) :=
  [veilGrade C, ind (VPOn C C.feasible), ind (WFSOn C C.feasible I.competent I.lift),
    ind (CheckedCOn C C.feasible I.holder I.toControl), ind (fun l => EqualRightsAmong C (Alike C l) l),
    ind (Floor C t), ind (Unbeaten C V (cascadeOn C I t C.feasible))]

noncomputable def gcOn (C : Contract W) (I : Institutions C) (t : ℝ) (V : Finset W.Being) (M : Set C.Law) :
    Set C.Law :=
  gradedOn (grades C I t V) M

theorem gcOn_feasible (I : Institutions C) (t : ℝ) (V : Finset W.Being) (hfin : C.feasible.Finite)
    (hne : C.feasible.Nonempty) : gcOn C I t V C.feasible = choiceOn C I t V C.feasible := by
  unfold gcOn grades choiceOn cascadeOn s4On s3On s2On s1On
  simp only [gradedOn, argmaxOn_ind, argmax_veilGrade hfin hne, filterOr_eq_fallback]

theorem gcOn_decisionL (I : Institutions C) (t : ℝ) (task : C.Task) (j : C.Level) (E : Finset W.Being)
    (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    gcOn C I t (electorate C task j E) C.feasible = DecisionL C I t [] task j E := by
  rw [gcOn_feasible I t _ hfin hne, choiceOn_feasible]

theorem gcOn_rationalizable (I : Institutions C) (t : ℝ) (V : Finset W.Being) : Rationalizable (gcOn C I t V) :=
  gradedOn_rationalizable _

theorem gcOn_consistent (I : Institutions C) (t : ℝ) (V : Finset W.Being) :
    SenAlpha (gcOn C I t V) ∧ SenBeta (gcOn C I t V) ∧ WARP (gcOn C I t V) ∧ PathIndep (gcOn C I t V) :=
  ⟨gradedOn_alpha _, gradedOn_beta _, gradedOn_warp _, gradedOn_pathIndep _⟩

theorem gcOn_respects (I : Institutions C) (t : ℝ) (V : Finset W.Being) (hfin : C.feasible.Finite) {M : Set C.Law}
    (hM : M ⊆ C.feasible) {x y : C.Law} (hy : y ∈ M) (h : C.Superior y x) : x ∉ gcOn C I t V M := fun hx =>
  absurd ((gradedOn_cons_subset _ _ M hx).2 y hy) (not_le.2 (veilGrade_strict hfin (hM hy) h))

theorem gcOn_menu (I : Institutions C) (t : ℝ) (V : Finset W.Being) (hfin : C.feasible.Finite)
    (hne : C.feasible.Nonempty) {M : Set C.Law} (hM : M ⊆ C.feasible)
    (hmeet : (choiceOn C I t V C.feasible ∩ M).Nonempty) :
    gcOn C I t V M = choiceOn C I t V C.feasible ∩ M := by
  rw [← gcOn_feasible I t V hfin hne] at hmeet ⊢
  exact gradedOn_warp _ M C.feasible hfin hM hmeet

noncomputable def grades11 (C : Contract W) (I : Institutions C) (t : ℝ) (minW : C.Law → ℝ) (V : Finset W.Being) :
    List (C.Law → ℝ) :=
  [veilGrade C, ind (VPOn C (JustOn C C.feasible)), ind (WFSOn C C.feasible I.competent I.lift),
    ind (CheckedCOn C C.feasible I.holder I.toControl), ind (fun l => EqualRightsAmong C (Alike C l) l),
    fun l => min (minW l) t] ++
  [ind (· ∈ step6Smith (Lex.ChoiceConsistency.Beats C V) (floorFix C t minW (f4On C I C.feasible)))]

noncomputable def gc11On (C : Contract W) (I : Institutions C) (t : ℝ) (minW : C.Law → ℝ) (V : Finset W.Being)
    (M : Set C.Law) : Set C.Law :=
  gradedOn (grades11 C I t minW V) M

theorem grades11_six (I : Institutions C) (t : ℝ) (minW : C.Law → ℝ) (V : Finset W.Being) :
    ind (· ∈ step6Smith (Lex.ChoiceConsistency.Beats C V) (floorFix C t minW (f4On C I C.feasible))) =
      ind (· ∈ fixedOn C I t minW V C.feasible) := rfl

theorem gc11On_feasible (I : Institutions C) (t : ℝ) (minW : C.Law → ℝ) (V : Finset W.Being)
    (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    gc11On C I t minW V C.feasible = fixedOn C I t minW V C.feasible := by
  have h5 : gradedOn [veilGrade C, ind (VPOn C (JustOn C C.feasible)), ind (WFSOn C C.feasible I.competent I.lift),
      ind (CheckedCOn C C.feasible I.holder I.toControl), ind (fun l => EqualRightsAmong C (Alike C l) l),
      fun l => min (minW l) t] C.feasible = floorFix C t minW (f4On C I C.feasible) := by
    unfold floorFix f4On s1In
    simp only [gradedOn, argmaxOn_ind, argmax_veilGrade hfin hne, filterOr_eq_fallback]
  unfold gc11On grades11
  rw [gradedOn_append, h5]
  show argmaxOn (ind (· ∈ fixedOn C I t minW V C.feasible)) (floorFix C t minW (f4On C I C.feasible)) =
    fixedOn C I t minW V C.feasible
  rw [argmaxOn_ind]
  obtain ⟨a, ha⟩ := fixedOn_nonempty I t minW V hfin hne
  rw [fallback_eq_of_exists ⟨a, step6Smith_subset _ _ ha, ha⟩]
  ext x
  exact ⟨fun hx => hx.2, fun hx => ⟨step6Smith_subset _ _ hx, hx⟩⟩

theorem gc11On_rationalizable (I : Institutions C) (t : ℝ) (minW : C.Law → ℝ) (V : Finset W.Being) :
    Rationalizable (gc11On C I t minW V) :=
  gradedOn_rationalizable _

theorem gc11On_consistent (I : Institutions C) (t : ℝ) (minW : C.Law → ℝ) (V : Finset W.Being) :
    SenAlpha (gc11On C I t minW V) ∧ SenBeta (gc11On C I t minW V) ∧ WARP (gc11On C I t minW V) ∧
      PathIndep (gc11On C I t minW V) :=
  ⟨gradedOn_alpha _, gradedOn_beta _, gradedOn_warp _, gradedOn_pathIndep _⟩

theorem gc11On_respects (I : Institutions C) (t : ℝ) (minW : C.Law → ℝ) (V : Finset W.Being)
    (hfin : C.feasible.Finite) {M : Set C.Law} (hM : M ⊆ C.feasible) {x y : C.Law} (hy : y ∈ M)
    (h : C.Superior y x) : x ∉ gc11On C I t minW V M := fun hx =>
  absurd ((gradedOn_cons_subset _ _ M hx).2 y hy) (not_le.2 (veilGrade_strict hfin (hM hy) h))

theorem gc11On_menu (I : Institutions C) (t : ℝ) (minW : C.Law → ℝ) (V : Finset W.Being)
    (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) {M : Set C.Law} (hM : M ⊆ C.feasible)
    (hmeet : (fixedOn C I t minW V C.feasible ∩ M).Nonempty) :
    gc11On C I t minW V M = fixedOn C I t minW V C.feasible ∩ M := by
  rw [← gc11On_feasible I t minW V hfin hne] at hmeet ⊢
  exact gradedOn_warp _ M C.feasible hfin hM hmeet

theorem argmaxOn_refMargin_pair (V : Finset W.Being) (a r₀ : C.Law) :
    argmaxOn (fun l => margin C V l r₀) {a, r₀} = filterOr C {a, r₀} (Unbeaten C V {a, r₀}) := by
  have hself : ∀ l : C.Law, margin C V l l = 0 := fun l => by
    have := margin_swap (C := C) V l l; linarith
  have hs : margin C V r₀ a = - margin C V a r₀ := margin_swap V a r₀
  have h0 := hself r₀
  have ha := hself a
  ext x
  simp only [argmaxOn, Contract.filterOr, Unbeaten, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, Or.inl fun y hy hpos => ?_⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx] at hpos hmax <;> rw [hy] at hpos
    · linarith
    · have := hmax r₀ (Or.inr rfl); linarith
    · have := hmax a (Or.inl rfl); linarith
    · linarith
  · rintro ⟨hx, hU | hn⟩
    · refine ⟨hx, fun y hy => ?_⟩
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx] at hU ⊢ <;> rw [hy]
      all_goals
        have h1 := hU r₀ (Or.inr rfl)
        have h2 := hU a (Or.inl rfl)
        simp only [not_lt] at h1 h2
        linarith
    · exfalso
      by_cases hp : 0 < margin C V a r₀
      · refine hn a (Or.inl rfl) fun y hy hpos => ?_
        rcases hy with hy | hy <;> rw [hy] at hpos
        · linarith
        · linarith
      · refine hn r₀ (Or.inr rfl) fun y hy hpos => ?_
        rcases hy with hy | hy <;> rw [hy] at hpos
        · exact hp hpos
        · linarith

end Contract

end Lex.GradedCascade
