import Lex.ChoiceConsistency

namespace Lex.OneMenu

open Lex.ChoiceConsistency

section Abstract

variable {α : Type*}

def bestOn (R : α → α → Prop) (M : Set α) : Set α := {x | x ∈ M ∧ ∀ y ∈ M, R x y}

theorem bestOn_subset (R : α → α → Prop) (M : Set α) : bestOn R M ⊆ M := fun _ h => h.1

theorem bestOn_rationalizable {R : α → α → Prop} (htr : ∀ x y z, R x y → R y z → R x z)
    (htot : ∀ x y, R x y ∨ R y x) : Rationalizable (bestOn R) :=
  ⟨R, htr, htot, fun _ _ => rfl⟩

theorem bestOn_nonempty {R : α → α → Prop} (htr : ∀ x y z, R x y → R y z → R x z)
    (htot : ∀ x y, R x y ∨ R y x) {M : Set α} (hM : M.Finite) (hne : M.Nonempty) : (bestOn R M).Nonempty := by
  have hrt : ∀ a b c, (R a b ∧ ¬ R b a) → (R b c ∧ ¬ R c b) → (R a c ∧ ¬ R c a) := fun a b c hab hbc =>
    ⟨htr _ _ _ hab.1 hbc.1, fun hca => hbc.2 (htr _ _ _ hca hab.1)⟩
  have hirr : ∀ a, ¬ (R a a ∧ ¬ R a a) := fun a h => h.2 h.1
  obtain ⟨m, hm⟩ := maxOn_nonempty (r := fun y x => R y x ∧ ¬ R x y) hrt hirr hM hne
  refine ⟨m, hm.1, fun y hy => ?_⟩
  rcases htot m y with h | h
  · exact h
  · by_contra hn
    exact hm.2 y hy ⟨h, hn⟩

theorem bestOn_consistent {R : α → α → Prop} (htr : ∀ x y z, R x y → R y z → R x z)
    (htot : ∀ x y, R x y ∨ R y x) :
    WARP (bestOn R) ∧ SenAlpha (bestOn R) ∧ SenBeta (bestOn R) ∧ PathIndep (bestOn R) := by
  have hw := warp_of_rationalizable (bestOn_rationalizable htr htot)
  exact ⟨hw, alpha_of_warp hw, beta_of_warp hw (bestOn_subset R),
    pathIndep_of_warp hw (bestOn_subset R) fun M hM hne => bestOn_nonempty htr htot hM hne⟩

def rankChoice (ρ : α → ℕ) (M : Set α) : Set α := bestOn (fun x y => ρ x ≤ ρ y) M

theorem rankChoice_consistent (ρ : α → ℕ) :
    WARP (rankChoice ρ) ∧ SenAlpha (rankChoice ρ) ∧ SenBeta (rankChoice ρ) ∧ PathIndep (rankChoice ρ) :=
  bestOn_consistent (R := fun x y => ρ x ≤ ρ y) (fun _ _ _ => le_trans) fun _ _ => le_total _ _

theorem argmaxOn_eq_bestOn (g : α → ℝ) (M : Set α) : argmaxOn g M = bestOn (fun x y => g y ≤ g x) M := rfl

theorem grade_consistent (g : α → ℝ) :
    WARP (argmaxOn g) ∧ SenAlpha (argmaxOn g) ∧ SenBeta (argmaxOn g) ∧ PathIndep (argmaxOn g) :=
  bestOn_consistent (R := fun x y => g y ≤ g x) (fun _ _ _ h1 h2 => h2.trans h1) fun x y => le_total (g y) (g x)

theorem grade_veil {r : α → α → Prop} {g : α → ℝ} (hmono : ∀ x y, r y x → g x < g y) (M : Set α) :
    argmaxOn g M ⊆ maxOn r M :=
  fun x hx => ⟨hx.1, fun y hy hyx => absurd (hx.2 y hy) (not_le.2 (hmono x y hyx))⟩

section Peel

variable (Ch : Set α → Set α) (U : Set α)

def rest : ℕ → Set α
  | 0 => U
  | k + 1 => rest k \ Ch (rest k)

noncomputable def rank (x : α) : ℕ := sInf {k | x ∉ rest Ch U (k + 1)}

noncomputable def peelChoice (M : Set α) : Set α := rankChoice (rank Ch U) M

def WARPIn (Ch : Set α → Set α) (U : Set α) : Prop :=
  ∀ M N : Set α, M ⊆ N → N ⊆ U → (Ch N ∩ M).Nonempty → Ch M = Ch N ∩ M

variable {Ch U}

theorem rest_zero : rest Ch U 0 = U := rfl

theorem rest_succ (k : ℕ) : rest Ch U (k + 1) = rest Ch U k \ Ch (rest Ch U k) := rfl

theorem rest_anti {j k : ℕ} (h : j ≤ k) : rest Ch U k ⊆ rest Ch U j := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    rw [rest_succ]
    exact Set.sdiff_subset.trans ih

theorem rest_subset (k : ℕ) : rest Ch U k ⊆ U := rest_anti (Nat.zero_le k)

theorem rest_finite (hU : U.Finite) (k : ℕ) : (rest Ch U k).Finite := hU.subset (rest_subset k)

variable (hsub : ∀ M, Ch M ⊆ M) (hne : ∀ M : Set α, M.Finite → M.Nonempty → (Ch M).Nonempty)
include hsub hne

theorem rest_ncard (hU : U.Finite) : ∀ k, rest Ch U k = ∅ ∨ k + (rest Ch U k).ncard ≤ U.ncard := by
  intro k
  induction k with
  | zero =>
    right
    show 0 + U.ncard ≤ U.ncard
    omega
  | succ k ih =>
    by_cases h : rest Ch U (k + 1) = ∅
    · exact Or.inl h
    right
    rcases ih with h0 | h0
    · exfalso
      apply h
      rw [rest_succ, h0]
      exact Set.empty_sdiff _
    have hsne : (rest Ch U k).Nonempty :=
      (Set.nonempty_iff_ne_empty.2 h).mono (rest_anti (Nat.le_succ k))
    obtain ⟨c, hc⟩ := hne _ (rest_finite hU k) hsne
    have hlt : (rest Ch U (k + 1)).ncard < (rest Ch U k).ncard := by
      apply Set.ncard_lt_ncard _ (rest_finite hU k)
      refine Set.ssubset_iff_subset_ne.2 ⟨rest_anti (Nat.le_succ k), fun heq => ?_⟩
      have h1 : c ∈ rest Ch U (k + 1) := by rw [heq]; exact hsub _ hc
      rw [rest_succ] at h1
      exact h1.2 hc
    omega

theorem rest_eventually (hU : U.Finite) : rest Ch U (U.ncard + 1) = ∅ := by
  rcases rest_ncard hsub hne hU (U.ncard + 1) with h | h
  · exact h
  · omega

theorem exists_out (hU : U.Finite) (x : α) : ∃ k, x ∉ rest Ch U (k + 1) :=
  ⟨U.ncard, by rw [rest_eventually hsub hne hU]; exact Set.notMem_empty x⟩

theorem not_mem_rest_rank (hU : U.Finite) (x : α) : x ∉ rest Ch U (rank Ch U x + 1) :=
  Nat.sInf_mem (s := {k | x ∉ rest Ch U (k + 1)}) (exists_out hsub hne hU x)

omit hsub hne in
theorem mem_rest_rank {x : α} (hx : x ∈ U) : x ∈ rest Ch U (rank Ch U x) := by
  rcases h : rank Ch U x with _ | j
  · exact hx
  · have hj : j < rank Ch U x := by omega
    have := Nat.notMem_of_lt_sInf hj
    simpa using this

theorem mem_rest_iff (hU : U.Finite) {x : α} (hx : x ∈ U) {k : ℕ} : x ∈ rest Ch U k ↔ k ≤ rank Ch U x := by
  constructor
  · intro h
    by_contra hk
    exact not_mem_rest_rank hsub hne hU x (rest_anti (by omega) h)
  · intro hk
    exact rest_anti hk (mem_rest_rank hx)

theorem mem_layer_iff (hU : U.Finite) {x : α} (hx : x ∈ U) {k : ℕ} :
    x ∈ Ch (rest Ch U k) ↔ rank Ch U x = k := by
  constructor
  · intro h
    have h1 : k ≤ rank Ch U x := (mem_rest_iff hsub hne hU hx).1 (hsub _ h)
    have h2 : ¬ (k + 1 ≤ rank Ch U x) := fun hk => by
      have h3 := (mem_rest_iff hsub hne hU hx).2 hk
      rw [rest_succ] at h3
      exact h3.2 h
    omega
  · intro h
    subst h
    by_contra hc
    exact not_mem_rest_rank hsub hne hU x (by rw [rest_succ]; exact ⟨mem_rest_rank hx, hc⟩)

theorem peel_tail (hU : U.Finite) (k : ℕ) : peelChoice Ch U (rest Ch U k) = Ch (rest Ch U k) := by
  ext x
  constructor
  · rintro ⟨hxr, hmin⟩
    have hxU : x ∈ U := rest_subset k hxr
    obtain ⟨c, hc⟩ := hne _ (rest_finite hU k) ⟨x, hxr⟩
    have hcU : c ∈ U := rest_subset k (hsub _ hc)
    have hck : rank Ch U c = k := (mem_layer_iff hsub hne hU hcU).1 hc
    have h1 : rank Ch U x ≤ rank Ch U c := hmin c (hsub _ hc)
    have h2 : k ≤ rank Ch U x := (mem_rest_iff hsub hne hU hxU).1 hxr
    exact (mem_layer_iff hsub hne hU hxU).2 (by omega)
  · intro hx
    have hxr := hsub _ hx
    have hxU : x ∈ U := rest_subset k hxr
    have hxk : rank Ch U x = k := (mem_layer_iff hsub hne hU hxU).1 hx
    refine ⟨hxr, fun y hy => ?_⟩
    have := (mem_rest_iff hsub hne hU (rest_subset k hy)).1 hy
    omega

theorem peel_top (hU : U.Finite) : peelChoice Ch U U = Ch U := peel_tail hsub hne hU 0

theorem peel_extends {r : α → α → Prop} (hveil : ∀ M, Ch M ⊆ maxOn r M) (hU : U.Finite) {x y : α}
    (hx : x ∈ U) (hy : y ∈ U) (hr : r y x) : rank Ch U y < rank Ch U x := by
  have hxl : x ∈ Ch (rest Ch U (rank Ch U x)) := (mem_layer_iff hsub hne hU hx).2 rfl
  have hyr : y ∉ rest Ch U (rank Ch U x) := fun hyr => (hveil _ hxl).2 y hyr hr
  by_contra h
  exact hyr ((mem_rest_iff hsub hne hU hy).2 (by omega))

theorem peel_unique (hU : U.Finite) {R : α → α → Prop} (htr : ∀ x y z, R x y → R y z → R x z)
    (hR : ∀ k, Ch (rest Ch U k) = bestOn R (rest Ch U k)) {x y : α} (hx : x ∈ U) (hy : y ∈ U) :
    R x y ↔ rank Ch U x ≤ rank Ch U y := by
  constructor
  · intro hxy
    by_contra h
    have hyl : y ∈ bestOn R (rest Ch U (rank Ch U y)) := by
      rw [← hR]; exact (mem_layer_iff hsub hne hU hy).2 rfl
    have hxr : x ∈ rest Ch U (rank Ch U y) := (mem_rest_iff hsub hne hU hx).2 (by omega)
    have hxb : x ∈ bestOn R (rest Ch U (rank Ch U y)) := ⟨hxr, fun z hz => htr _ _ _ hxy (hyl.2 z hz)⟩
    rw [← hR] at hxb
    have := (mem_layer_iff hsub hne hU hx).1 hxb
    omega
  · intro h
    have hxl : x ∈ bestOn R (rest Ch U (rank Ch U x)) := by
      rw [← hR]; exact (mem_layer_iff hsub hne hU hx).2 rfl
    exact hxl.2 y ((mem_rest_iff hsub hne hU hy).2 h)

theorem peel_eq_tail (hU : U.Finite) {M : Set α} (hMU : M ⊆ U) {x0 : α} (hx0 : x0 ∈ M)
    (hmin : ∀ y ∈ M, rank Ch U x0 ≤ rank Ch U y) :
    M ⊆ rest Ch U (rank Ch U x0) ∧ peelChoice Ch U M = Ch (rest Ch U (rank Ch U x0)) ∩ M := by
  refine ⟨fun y hy => (mem_rest_iff hsub hne hU (hMU hy)).2 (hmin y hy), ?_⟩
  ext x
  constructor
  · rintro ⟨hxM, hx⟩
    have h1 := hx x0 hx0
    have h2 := hmin x hxM
    exact ⟨(mem_layer_iff hsub hne hU (hMU hxM)).2 (by omega), hxM⟩
  · rintro ⟨hx, hxM⟩
    have := (mem_layer_iff hsub hne hU (hMU hxM)).1 hx
    exact ⟨hxM, fun y hy => by have := hmin y hy; omega⟩

omit hsub hne in

theorem exists_min_rank (hU : U.Finite) {M : Set α} (hMU : M ⊆ U) (hMne : M.Nonempty) :
    ∃ x0 ∈ M, ∀ y ∈ M, rank Ch U x0 ≤ rank Ch U y :=
  Set.exists_min_image M (rank Ch U) (hU.subset hMU) hMne

theorem peel_eq_of_warp (hU : U.Finite) (hw : WARPIn Ch U) {M : Set α} (hMU : M ⊆ U) :
    peelChoice Ch U M = Ch M := by
  rcases M.eq_empty_or_nonempty with he | hMne
  · subst he
    exact (Set.eq_empty_of_subset_empty (bestOn_subset _ ∅)).trans (Set.eq_empty_of_subset_empty (hsub ∅)).symm
  obtain ⟨x0, hx0, hmin⟩ := exists_min_rank hU hMU hMne
  obtain ⟨hMr, hpe⟩ := peel_eq_tail hsub hne hU hMU hx0 hmin
  rw [hpe, hw M _ hMr (rest_subset _) ⟨x0, (mem_layer_iff hsub hne hU (hMU hx0)).2 rfl, hx0⟩]

omit hsub hne in

theorem warp_of_peel_eq (hU : U.Finite) (h : ∀ M ⊆ U, peelChoice Ch U M = Ch M) : WARPIn Ch U := by
  intro M N hMN hNU hne'
  have e1 := h M (hMN.trans hNU)
  have e2 := h N hNU
  rw [← e2] at hne'
  rw [← e1, ← e2]
  exact (rankChoice_consistent (rank Ch U)).1 M N (hU.subset hNU) hMN hne'

theorem peel_eq_iff_warp (hU : U.Finite) : (∀ M ⊆ U, peelChoice Ch U M = Ch M) ↔ WARPIn Ch U :=
  ⟨warp_of_peel_eq hU, fun hw _ hMU => peel_eq_of_warp hsub hne hU hw hMU⟩

theorem peel_slice (hU : U.Finite) {c : α} (hc : c ∈ Ch U) {M : Set α} (hcM : c ∈ M) (hMU : M ⊆ U) :
    peelChoice Ch U M = Ch U ∩ M := by
  have hc0 : rank Ch U c = 0 := (mem_layer_iff hsub hne hU (hMU hcM)).1 hc
  have := (peel_eq_tail hsub hne hU hMU hcM fun y _ => by rw [hc0]; exact Nat.zero_le _).2
  rw [this, hc0]
  rfl

theorem chosen_in_slice (hU : U.Finite) {c : α} (hc : c ∈ Ch U) {M : Set α} (hcM : c ∈ M) (hMU : M ⊆ U) :
    c ∈ peelChoice Ch U M := by
  rw [peel_slice hsub hne hU hc hcM hMU]; exact ⟨hc, hcM⟩

theorem article_agrees_iff (hU : U.Finite) {c : α} (hc : c ∈ Ch U) {M : Set α} (hcM : c ∈ M) (hMU : M ⊆ U) :
    Ch M = peelChoice Ch U M ↔ Ch M = Ch U ∩ M := by
  rw [peel_slice hsub hne hU hc hcM hMU]

theorem dominance_agrees {r : α → α → Prop} (hveil : ∀ M, Ch M ⊆ maxOn r M) (hU : U.Finite) {M : Set α}
    (hMU : M ⊆ U) {c : α} (hcM : c ∈ M) (hdom : ∀ y ∈ M, y ≠ c → r c y) :
    Ch M = {c} ∧ peelChoice Ch U M = {c} := by
  constructor
  · have hsing : Ch M ⊆ {c} := fun x hx => by
      by_contra hxc
      exact (hveil M hx).2 c hcM (hdom x (hsub M hx) hxc)
    exact (Set.Nonempty.subset_singleton_iff (hne M (hU.subset hMU) ⟨c, hcM⟩)).1 hsing
  · ext x
    constructor
    · rintro ⟨hxM, hx⟩
      by_contra hxc
      have := peel_extends hsub hne hveil hU (hMU hxM) (hMU hcM) (hdom x hxM hxc)
      exact absurd (hx c hcM) (not_le.2 this)
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨hcM, fun y hy => ?_⟩
      by_cases hyc : y = x
      · rw [hyc]
      · exact (peel_extends hsub hne hveil hU (hMU hy) (hMU hcM) (hdom y hy hyc)).le

theorem frame_dominance {β γ : Type*} {r : α → α → Prop} (hveil : ∀ M, Ch M ⊆ maxOn r M) (hU : U.Finite)
    (pair : β → γ → α) {X X' : γ} (hdom : ∀ Z, r (pair Z X) (pair Z X')) (Z : β) (h1 : pair Z X ∈ U)
    (h2 : pair Z X' ∈ U) : rank Ch U (pair Z X) < rank Ch U (pair Z X') :=
  peel_extends hsub hne hveil hU h2 h1 (hdom Z)

theorem stable_of_warp {U' : Set α} (hU' : U'.Finite) (hw : WARPIn Ch U') (hUU : U ⊆ U') {x y : α} (hx : x ∈ U)
    (hy : y ∈ U) : rank Ch U x ≤ rank Ch U y ↔ rank Ch U' x ≤ rank Ch U' y := by
  have hU : U.Finite := hU'.subset hUU
  have hR : ∀ k, Ch (rest Ch U k) = bestOn (fun a b => rank Ch U' a ≤ rank Ch U' b) (rest Ch U k) := fun k =>
    (peel_eq_of_warp hsub hne hU' hw ((rest_subset k).trans hUU)).symm
  exact ((peel_unique hsub hne hU (R := fun a b => rank Ch U' a ≤ rank Ch U' b) (fun _ _ _ => le_trans) hR hx hy)).symm

theorem warp_of_stable {U' : Set α} (hU' : U'.Finite)
    (hst : ∀ U ⊆ U', ∀ x ∈ U, ∀ y ∈ U, (rank Ch U x ≤ rank Ch U y ↔ rank Ch U' x ≤ rank Ch U' y)) :
    WARPIn Ch U' := by
  refine warp_of_peel_eq hU' fun M hMU => ?_
  rw [← peel_top hsub hne (hU'.subset hMU)]
  ext x
  constructor
  · rintro ⟨hxM, hx⟩
    exact ⟨hxM, fun y hy => (hst M hMU x hxM y hy).2 (hx y hy)⟩
  · rintro ⟨hxM, hx⟩
    exact ⟨hxM, fun y hy => (hst M hMU x hxM y hy).1 (hx y hy)⟩

theorem stable_iff_warp {U' : Set α} (hU' : U'.Finite) :
    (∀ U ⊆ U', ∀ x ∈ U, ∀ y ∈ U, (rank Ch U x ≤ rank Ch U y ↔ rank Ch U' x ≤ rank Ch U' y)) ↔ WARPIn Ch U' :=
  ⟨warp_of_stable hsub hne hU', fun hw _ hUU _ hx _ hy => stable_of_warp hsub hne hU' hw hUU hx hy⟩

omit hsub hne in

theorem warp_of_stable_family {U' : Set α} (hU' : U'.Finite) (Rs : Set α → α → α → Prop)
    (htr : ∀ x y z, Rs U' x y → Rs U' y z → Rs U' x z) (htot : ∀ x y, Rs U' x y ∨ Rs U' y x)
    (htop : ∀ M ⊆ U', Ch M = bestOn (Rs M) M)
    (hstab : ∀ M ⊆ U', ∀ x ∈ M, ∀ y ∈ M, (Rs M x y ↔ Rs U' x y)) : WARPIn Ch U' := by
  have h : ∀ M ⊆ U', Ch M = bestOn (Rs U') M := fun M hMU => by
    rw [htop M hMU]
    ext x
    constructor
    · rintro ⟨hxM, hx⟩
      exact ⟨hxM, fun y hy => (hstab M hMU x hxM y hy).1 (hx y hy)⟩
    · rintro ⟨hxM, hx⟩
      exact ⟨hxM, fun y hy => (hstab M hMU x hxM y hy).2 (hx y hy)⟩
  intro M N hMN hNU hne'
  have e1 := h M (hMN.trans hNU)
  have e2 := h N hNU
  rw [e2] at hne'
  rw [e1, e2]
  exact (bestOn_consistent htr htot).1 M N (hU'.subset hNU) hMN hne'

omit hsub hne in

theorem warp_of_grade {U' : Set α} (hU' : U'.Finite) (g : α → ℝ) (h : ∀ M ⊆ U', Ch M = argmaxOn g M) :
    WARPIn Ch U' :=
  warp_of_stable_family hU' (fun _ x y => g y ≤ g x) (fun _ _ _ h1 h2 => h2.trans h1)
    (fun x y => le_total (g y) (g x)) h fun _ _ _ _ _ _ => Iff.rfl

omit hsub hne in

theorem rest_eq_of_layers {ρ : α → ℕ} {K : ℕ} (hK : ∀ x ∈ U, ρ x ≤ K)
    (hρ : ∀ k ≤ K, Ch {x | x ∈ U ∧ k ≤ ρ x} = {x | x ∈ U ∧ ρ x = k}) :
    ∀ k, rest Ch U k = {x | x ∈ U ∧ k ≤ ρ x} := by
  intro k
  induction k with
  | zero =>
    ext x
    exact ⟨fun h => ⟨h, Nat.zero_le _⟩, fun h => h.1⟩
  | succ k ih =>
    rw [rest_succ, ih]
    by_cases hk : k ≤ K
    · rw [hρ k hk]
      ext x
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hx, h1⟩, h2⟩
        have : ρ x ≠ k := fun h => h2 ⟨hx, h⟩
        exact ⟨hx, by omega⟩
      · rintro ⟨hx, h1⟩
        exact ⟨⟨hx, by omega⟩, fun h => by have := h.2; omega⟩
    · have he : {x | x ∈ U ∧ k ≤ ρ x} = (∅ : Set α) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx, hkx⟩
        have := hK x hx
        omega
      rw [he, Set.empty_sdiff]
      ext x
      simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
      rintro ⟨hx, hkx⟩
      have := hK x hx
      omega

omit hsub hne in

theorem rank_eq_of_layers {ρ : α → ℕ} {K : ℕ} (hK : ∀ x ∈ U, ρ x ≤ K)
    (hρ : ∀ k ≤ K, Ch {x | x ∈ U ∧ k ≤ ρ x} = {x | x ∈ U ∧ ρ x = k}) {x : α} (hx : x ∈ U) :
    rank Ch U x = ρ x := by
  have hr := rest_eq_of_layers hK hρ
  have hmem : ∀ k, x ∉ rest Ch U (k + 1) ↔ ρ x < k + 1 := fun k => by
    rw [hr]
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      by_contra h'
      exact h ⟨hx, by omega⟩
    · rintro h ⟨-, h'⟩
      omega
  have hne' : ({k | x ∉ rest Ch U (k + 1)} : Set ℕ).Nonempty := ⟨ρ x, (hmem _).2 (Nat.lt_succ_self _)⟩
  apply le_antisymm
  · exact Nat.sInf_le ((hmem (ρ x)).2 (Nat.lt_succ_self _))
  · have := (hmem _).1 (Nat.sInf_mem hne')
    unfold rank
    omega

end Peel

end Abstract

section Contract

open Contract

variable {W : World} {C : Contract W}

theorem fixedOn_subset_just (I : Institutions C) (t : ℝ) (minW : C.Law → ℝ) (V : Finset W.Being) (M : Set C.Law) :
    fixedOn C I t minW V M ⊆ maxOn C.Superior M :=
  (step6Smith_subset _ _).trans ((argmaxOn_subset _ _).trans ((filterOr_subset _ _).trans ((filterOr_subset _ _).trans
    ((filterOr_subset _ _).trans (filterOr_subset _ _)))))

theorem fixedOn_subset (I : Institutions C) (t : ℝ) (minW : C.Law → ℝ) (V : Finset W.Being) (M : Set C.Law) :
    fixedOn C I t minW V M ⊆ M :=
  (fixedOn_subset_just I t minW V M).trans (maxOn_subset _ _)

theorem choiceOn_subset_just (I : Institutions C) (t : ℝ) (V : Finset W.Being) (M : Set C.Law) :
    choiceOn C I t V M ⊆ maxOn C.Superior M :=
  (filterOr_subset _ _).trans ((filterOr_subset _ _).trans ((filterOr_subset _ _).trans ((filterOr_subset _ _).trans
    ((filterOr_subset _ _).trans (filterOr_subset _ _)))))

theorem choiceOn_nonempty (I : Institutions C) (t : ℝ) (V : Finset W.Being) {M : Set C.Law} (hM : M.Finite)
    (hne : M.Nonempty) : (choiceOn C I t V M).Nonempty :=
  filterOr_nonempty _ (filterOr_nonempty _ (filterOr_nonempty _ (filterOr_nonempty _ (filterOr_nonempty _
    (filterOr_nonempty _ (justOn_nonempty hM hne))))))

theorem fixedOn_single (I : Institutions C) (t : ℝ) (minW : C.Law → ℝ) (V : Finset W.Being) (l : C.Law) :
    fixedOn C I t minW V {l} = {l} :=
  (Set.Nonempty.subset_singleton_iff (fixedOn_nonempty I t minW V (Set.finite_singleton l)
    (Set.singleton_nonempty l))).1 (fixedOn_subset I t minW V {l})

variable (I : Institutions C) (t : ℝ) (minW : C.Law → ℝ) (V : Finset W.Being)

noncomputable def codexRank (U : Set C.Law) : C.Law → ℕ := rank (fixedOn C I t minW V) U

theorem codex_top {U : Set C.Law} (hU : U.Finite) :
    peelChoice (fixedOn C I t minW V) U U = fixedOn C I t minW V U :=
  peel_top (fixedOn_subset I t minW V) (fun _ hM hne => fixedOn_nonempty I t minW V hM hne) hU

theorem codex_extends_superior {U : Set C.Law} (hU : U.Finite) {x y : C.Law} (hx : x ∈ U) (hy : y ∈ U)
    (h : C.Superior y x) : codexRank I t minW V U y < codexRank I t minW V U x :=
  peel_extends (fixedOn_subset I t minW V) (fun _ hM hne => fixedOn_nonempty I t minW V hM hne)
    (fixedOn_subset_just I t minW V) hU hx hy h

theorem codex_article_agrees_iff {U : Set C.Law} (hU : U.Finite) {c : C.Law} (hc : c ∈ fixedOn C I t minW V U)
    {M : Set C.Law} (hcM : c ∈ M) (hMU : M ⊆ U) :
    fixedOn C I t minW V M = peelChoice (fixedOn C I t minW V) U M ↔
      fixedOn C I t minW V M = fixedOn C I t minW V U ∩ M :=
  article_agrees_iff (fixedOn_subset I t minW V) (fun _ hM hne => fixedOn_nonempty I t minW V hM hne) hU hc hcM hMU

theorem codex_dominance_agrees {U : Set C.Law} (hU : U.Finite) {M : Set C.Law} (hMU : M ⊆ U) {c : C.Law}
    (hcM : c ∈ M) (hdom : ∀ y ∈ M, y ≠ c → C.Superior c y) :
    fixedOn C I t minW V M = {c} ∧ peelChoice (fixedOn C I t minW V) U M = {c} :=
  dominance_agrees (fixedOn_subset I t minW V) (fun _ hM hne => fixedOn_nonempty I t minW V hM hne)
    (fixedOn_subset_just I t minW V) hU hMU hcM hdom

theorem codex_stable_iff_warp {U' : Set C.Law} (hU' : U'.Finite) :
    (∀ U ⊆ U', ∀ x ∈ U, ∀ y ∈ U,
      (codexRank I t minW V U x ≤ codexRank I t minW V U y ↔ codexRank I t minW V U' x ≤ codexRank I t minW V U' y))
      ↔ WARPIn (fixedOn C I t minW V) U' :=
  stable_iff_warp (fixedOn_subset I t minW V) (fun _ hM hne => fixedOn_nonempty I t minW V hM hne) hU'

theorem core_top {U : Set C.Law} (hU : U.Finite) : peelChoice (choiceOn C I t V) U U = choiceOn C I t V U :=
  peel_top (fun M => (choiceOn_subset_just I t V M).trans (maxOn_subset _ _))
    (fun _ hM hne => choiceOn_nonempty I t V hM hne) hU

end Contract

end Lex.OneMenu
