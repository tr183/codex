import Lex.GeneralTheorems

namespace Lex
namespace General
namespace Cascade

open Contract

variable {W : World} {C : Contract W}

theorem filterOr_of_all {S : Set C.Law} {P : C.Law → Prop} (h : ∀ l ∈ S, P l) : filterOr C S P = S :=
  Set.Subset.antisymm (filterOr_subset S P) fun l hl => mem_filterOr hl (h l hl)

theorem filterOr_of_none {S : Set C.Law} {P : C.Law → Prop} (h : ∀ l ∈ S, ¬ P l) : filterOr C S P = S :=
  filterOr_eq_of_not fun ⟨l, hl, hp⟩ => h l hl hp

theorem filterOr_congr {S : Set C.Law} {P Q : C.Law → Prop} (h : ∀ l ∈ S, P l ↔ Q l) :
    filterOr C S P = filterOr C S Q := by
  ext l
  constructor
  · rintro ⟨hl, hp | hn⟩
    · exact ⟨hl, Or.inl ((h l hl).1 hp)⟩
    · exact ⟨hl, Or.inr fun l' hl' hq => hn l' hl' ((h l' hl').2 hq)⟩
  · rintro ⟨hl, hp | hn⟩
    · exact ⟨hl, Or.inl ((h l hl).2 hp)⟩
    · exact ⟨hl, Or.inr fun l' hl' hq => hn l' hl' ((h l' hl').1 hq)⟩

theorem filterOr_pair_same {l l' : C.Law} {P : C.Law → Prop} (h : (P l ∧ P l') ∨ (¬ P l ∧ ¬ P l')) :
    filterOr C {l, l'} P = {l, l'} := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact filterOr_of_all fun x hx => by rcases hx with rfl | rfl <;> assumption
  · exact filterOr_of_none fun x hx => by rcases hx with rfl | rfl <;> assumption

theorem filterOr_eq_of_cover {S : Set C.Law} {P : C.Law → Prop} {a b : C.Law} (haS : a ∈ S)
    (hcov : ∀ k ∈ S, k = a ∨ k = b) (ha : P a) (hb : ¬ P b) : filterOr C S P = {a} :=
  General.filterOr_eq_singleton haS ha fun l hl hp => (hcov l hl).resolve_right fun h => hb (h ▸ hp)

theorem bool_cover (a k : Bool) : k = a ∨ k = !a := by
  cases a <;> cases k <;> simp

theorem bool_cover_of_ne {a b : Bool} (h : b ≠ a) (k : Bool) : k = a ∨ k = b := by
  cases a <;> cases b <;> cases k <;> simp_all

theorem cover_of_eq_pair {a b : C.Law} (h : C.feasible = {a, b}) : ∀ k ∈ C.feasible, k = a ∨ k = b :=
  fun k hk => by rw [h] at hk; exact hk

theorem mem_of_eq_pair_left {a b : C.Law} (h : C.feasible = {a, b}) : a ∈ C.feasible := by
  rw [h]; exact Set.mem_insert _ _

theorem mem_of_eq_pair_right {a b : C.Law} (h : C.feasible = {a, b}) : b ∈ C.feasible := by
  rw [h]; exact Set.mem_insert_of_mem _ rfl

theorem both_justified_of_pair {a b : C.Law} (ha : a ∈ C.feasible) (hb : b ∈ C.feasible)
    (hcov : ∀ k ∈ C.feasible, k = a ∨ k = b) (hba : ¬ C.Superior b a) (hab : ¬ C.Superior a b) :
    C.Justified a ∧ C.Justified b :=
  ⟨(General.justified_iff_of_pair ha hb hcov).2 hba,
    (General.justified_iff_of_pair hb ha fun k hk => (hcov k hk).symm).2 hab⟩

theorem justified_eq_pair {a b : C.Law} (hcov : ∀ k ∈ C.feasible, k = a ∨ k = b) (ha : C.Justified a)
    (hb : C.Justified b) : {l | C.Justified l} = {a, b} := by
  ext l
  constructor
  · intro hl
    exact hcov l hl.1
  · intro hl
    rcases hl with hl | hl
    · rw [hl]; exact ha
    · rw [Set.mem_singleton_iff] at hl
      rw [hl]; exact hb

theorem not_rel_of_pair {R : C.Law → C.Law → Prop} (hirr : ∀ l, ¬ R l l) (hasymm : ∀ {l l'}, R l l' → ¬ R l' l)
    {a b : C.Law} (hcov : ∀ k ∈ C.feasible, k = a ∨ k = b) (hs : R a b) : ∀ l' ∈ C.feasible, ¬ R l' a :=
  fun l' hl' h => by
    rcases hcov l' hl' with rfl | rfl
    · exact hirr _ h
    · exact hasymm hs h

theorem veiledProtects_of_vSuperior_pair {a b : C.Law} (hcov : ∀ k ∈ C.feasible, k = a ∨ k = b)
    (hs : VSuperior C a b) : VeiledProtects C a :=
  veiledProtects_of_not (not_rel_of_pair vSuperior_irrefl vSuperior_asymm hcov hs)

theorem justified_of_superior_pair {a b : C.Law} (hcov : ∀ k ∈ C.feasible, k = a ∨ k = b) (ha : a ∈ C.feasible)
    (hs : C.Superior a b) : C.Justified a :=
  ⟨ha, not_rel_of_pair superior_irrefl superior_asymm hcov hs⟩

theorem justified_eq_single {a b : C.Law} (hcov : ∀ k ∈ C.feasible, k = a ∨ k = b) (ha : a ∈ C.feasible)
    (hs : C.Superior a b) : {l | C.Justified l} = {a} := by
  ext l
  constructor
  · intro hl
    rcases hcov l hl.1 with rfl | rfl
    · exact Set.mem_singleton _
    · exact absurd hs (hl.2 a ha)
  · intro hl
    rw [Set.mem_singleton_iff] at hl
    subst hl
    exact justified_of_superior_pair hcov ha hs

theorem justified_eq_single_of_not {a b : C.Law} (hcov : ∀ k ∈ C.feasible, k = a ∨ k = b) (ha : C.Justified a)
    (hb : ¬ C.Justified b) : {l | C.Justified l} = {a} := by
  ext l
  constructor
  · intro hl
    rcases hcov l hl.1 with rfl | rfl
    · exact Set.mem_singleton _
    · exact absurd hl hb
  · intro hl
    rw [Set.mem_singleton_iff] at hl
    subst hl
    exact ha

theorem cascade_of_justified_singleton {I : Institutions C} {t : ℝ} {l₀ : C.Law}
    (hJ : {l | C.Justified l} = {l₀}) : C.Cascade I t = {l₀} := by
  refine General.cascade_of_suffering ?_
  show filterOr C {l | C.Justified l} (VeiledProtects C) = {l₀}
  rw [hJ, General.filterOr_singleton]

theorem cascade_of_superior_pair {I : Institutions C} {t : ℝ} {a b : C.Law}
    (hcov : ∀ k ∈ C.feasible, k = a ∨ k = b) (ha : a ∈ C.feasible) (hs : C.Superior a b) : C.Cascade I t = {a} :=
  cascade_of_justified_singleton (justified_eq_single hcov ha hs)

theorem cascade_of_only_justified {I : Institutions C} {t : ℝ} {a b : C.Law}
    (hcov : ∀ k ∈ C.feasible, k = a ∨ k = b) (ha : C.Justified a) (hb : ¬ C.Justified b) : C.Cascade I t = {a} :=
  cascade_of_justified_singleton (justified_eq_single_of_not hcov ha hb)

theorem cascade_of_pair_step1 {I : Institutions C} {t : ℝ} {a b : C.Law} (hcov : ∀ k ∈ C.feasible, k = a ∨ k = b)
    (ha : C.Justified a) (hb : C.Justified b) (hP : VeiledProtects C a) (hN : ¬ VeiledProtects C b) :
    C.Cascade I t = {a} :=
  General.step1_settles_pair (justified_eq_pair hcov ha hb) hP hN

end Cascade
end General
end Lex
