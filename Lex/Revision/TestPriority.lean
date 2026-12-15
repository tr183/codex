import Lex.ArchitectureAxioms

open Finset

namespace Lex.Revision.TestPriority

open Lex.Characterization Lex.ArchitectureAxioms

variable {n : ℕ} {α : Type*}

section Abstract

variable (pr : α → Finset (Fin n))

def above (A : Finset (Fin n)) (i : Fin n) : ℕ := if i ∈ A then n + i.val else i.val

theorem above_injective (A : Finset (Fin n)) : Function.Injective (above A) := by
  intro i j h
  unfold above at h
  have := i.isLt
  have := j.isLt
  split_ifs at h <;> exact Fin.ext (by omega)

theorem above_lt {A : Finset (Fin n)} {i j : Fin n} (hi : i ∉ A) (hj : j ∈ A) : above A i < above A j := by
  unfold above
  rw [if_neg hi, if_pos hj]
  have := i.isLt
  omega

theorem mem_top_above {S : Set α} {a : α} (ha : a ∈ undominated pr S) :
    a ∈ top pr (lexP (above (pr a))) S := by
  refine ⟨ha.1, fun b hb i hi => ?_⟩
  obtain ⟨hib, hia⟩ := mem_sdiff.1 hi
  by_cases hsub : pr a ⊆ pr b
  · exact absurd ((Finset.ssubset_iff_of_subset hsub).2 ⟨i, hib, hia⟩) (ha.2 b hb)
  · obtain ⟨j, hja, hjb⟩ := not_subset.1 hsub
    exact ⟨j, mem_sdiff.2 ⟨hja, hjb⟩, above_lt hia hja⟩

theorem undominated_eq_iUnion_top (S : Set α) :
    undominated pr S = ⋃ (p : Fin n → ℕ) (_ : Function.Injective p), top pr (lexP p) S := by
  ext a
  simp only [Set.mem_iUnion]
  constructor
  · intro ha
    exact ⟨above (pr a), above_injective _, mem_top_above pr ha⟩
  · rintro ⟨p, -, hp⟩
    exact top_subset_undominated pr p S hp

theorem excluded_iff_every_order (S : Set α) (a : α) :
    a ∉ undominated pr S ↔ ∀ p : Fin n → ℕ, Function.Injective p → a ∉ top pr (lexP p) S := by
  constructor
  · intro h p _ hmem
    exact h (top_subset_undominated pr p S hmem)
  · intro h hmem
    exact h _ (above_injective _) (mem_top_above pr hmem)

theorem undominated_profiles_antichain (S : Set α) :
    IsAntichain (· ⊆ ·) (pr '' undominated pr S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hsub
  exact ha.2 b hb.1 (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)

theorem ncard_profiles_le_choose (S : Set α) :
    (pr '' undominated pr S).ncard ≤ n.choose (n / 2) := by
  have hfin : (pr '' undominated pr S).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have h := IsAntichain.sperner (𝒜 := hfin.toFinset)
    (by simpa using undominated_profiles_antichain pr S)
  simpa using h

theorem ncard_profiles_le_six (pr : α → Finset (Fin 4)) (S : Set α) :
    (pr '' undominated pr S).ncard ≤ 6 :=
  (ncard_profiles_le_choose pr S).trans (by decide)

theorem exists_undominated_above {S : Set α} (hS : S.Finite) {a : α} (ha : a ∈ S) :
    ∃ b ∈ undominated pr S, pr a ⊆ pr b := by
  obtain ⟨b, ⟨hbS, hab⟩, hmax⟩ := Set.exists_max_image {b | b ∈ S ∧ pr a ⊆ pr b} (fun b => (pr b).card)
    (hS.subset fun _ h => h.1) ⟨a, ha, Finset.Subset.refl _⟩
  refine ⟨b, ⟨hbS, fun c hc hbc => ?_⟩, hab⟩
  exact absurd (hmax c ⟨hc, hab.trans hbc.subset⟩) (not_le.2 (Finset.card_lt_card hbc))

theorem undominated_all_iff {S : Set α} (hS : S.Finite) (k : Fin n) :
    (∀ a ∈ undominated pr S, k ∈ pr a) ↔ ∀ a ∈ S, k ∉ pr a → ∃ b ∈ S, k ∈ pr b ∧ pr a ⊂ pr b := by
  constructor
  · intro h a ha hk
    obtain ⟨b, hb, hab⟩ := exists_undominated_above pr hS ha
    have hkb := h b hb
    exact ⟨b, hb.1, hkb, (Finset.ssubset_iff_of_subset hab).2 ⟨k, hkb, hk⟩⟩
  · intro h a ha
    by_contra hk
    obtain ⟨b, hb, -, hab⟩ := h a ha.1 hk
    exact ha.2 b hb hab

theorem exists_undominated_pass {S : Set α} (hS : S.Finite) (hne : S.Nonempty) {k : Fin n}
    (h : ∀ a ∈ S, k ∉ pr a → ∃ b ∈ S, k ∈ pr b ∧ pr a ⊂ pr b) :
    (undominated pr S).Nonempty ∧ ∀ a ∈ undominated pr S, k ∈ pr a :=
  ⟨undominated_nonempty pr hS hne, (undominated_all_iff pr hS k).2 h⟩

theorem fails_permitted {S : Set α} {a : α} (ha : a ∈ S) {k j : Fin n} (hka : k ∉ pr a) (hja : j ∈ pr a)
    (hj : ∀ b ∈ S, k ∈ pr b → j ∉ pr b) (hsub : ∀ b ∈ S, k ∉ pr b → ¬ pr a ⊂ pr b) :
    a ∈ undominated pr S := by
  refine ⟨ha, fun b hb hab => ?_⟩
  by_cases hkb : k ∈ pr b
  · exact hj b hb hkb (hab.subset hja)
  · exact hsub b hb hkb hab

end Abstract

theorem six_attained :
    ((id : Finset (Fin 4) → Finset (Fin 4)) '' undominated id {A : Finset (Fin 4) | A.card = 2}).ncard = 6 := by
  have hU : undominated (id : Finset (Fin 4) → Finset (Fin 4)) {A | A.card = 2} = {A | A.card = 2} := by
    ext A
    constructor
    · exact fun h => h.1
    · intro hA
      refine ⟨hA, fun B hB hlt => ?_⟩
      have h1 := Finset.card_lt_card hlt
      simp only [Set.mem_setOf_eq] at hA hB
      change A.card < B.card at h1
      omega
  have hS : {A : Finset (Fin 4) | A.card = 2} = ((Finset.univ : Finset (Fin 4)).powersetCard 2 : Set (Finset (Fin 4))) := by
    ext A
    simp [Finset.mem_powersetCard]
  rw [hU, Set.image_id, hS, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rfl

theorem undominated_eq_iUnion_runG (t : Fin n → α → Prop) (S : Set α) :
    undominated (prof t) S = ⋃ σ : Equiv.Perm (Fin n), runG S (List.ofFn (t ∘ σ)) := by
  ext a
  simp only [Set.mem_iUnion]
  constructor
  · intro ha
    classical
    let f : Fin n → ℕ := fun i => if t i a then 0 else 1
    let σ := Tuple.sort f
    have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
    refine ⟨σ, ?_⟩
    rw [runG_eq]
    refine ⟨ha.1, fun b hb => (lexGe_ofFn _ a b).2 fun i hib' hia' => ?_⟩
    have hib : t (σ i) b := hib'
    have hia : ¬ t (σ i) a := hia'
    have hex : ∃ j', t j' a ∧ ¬ t j' b := by
      by_contra hno
      push_neg at hno
      have hsub : prof t a ⊆ prof t b := fun x hx => mem_prof.2 (hno x (mem_prof.1 hx))
      exact ha.2 b hb ((Finset.ssubset_iff_of_subset hsub).2
        ⟨σ i, mem_prof.2 hib, fun h => hia (mem_prof.1 h)⟩)
    obtain ⟨j', hj'a, hj'b⟩ := hex
    refine ⟨σ.symm j', by simpa using hj'a, by simpa using hj'b, ?_⟩
    by_contra hle
    have h1 := hmono (not_lt.1 hle)
    have e1 : (f ∘ σ) (σ.symm j') = 0 := by simp [f, hj'a]
    have e2 : (f ∘ σ) i = 1 := by simp [f, hia]
    rw [e1, e2] at h1
    exact absurd h1 (by norm_num)
  · rintro ⟨σ, hσ⟩
    rw [run_ofFn] at hσ
    refine top_subset_undominated (prof t) (pIdx n ∘ σ.symm) S ⟨hσ.1, fun b hb => ?_⟩
    exact (lexP_prof_perm (pIdx n) σ t a b).1 (hσ.2 b hb)

end Lex.Revision.TestPriority
