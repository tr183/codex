import Lex.CoreOD
import Lex.MenuRemoval
import Lex.NoProperty

namespace Lex.LimitExchanged

open Contract AlikeReading MenuRemoval

variable {W : World} {C : Contract W} {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}

structure Acts (C : Contract W) (Act : Type*) where
  does : C.Law → W.Being → Set Act
  does_without : ∀ l m b, does (C.without l m) b ⊆ does l b

abbrev Bar (W : World) (Act : Type*) := W.Being → Act → Prop

variable {Act Act' : Type*} (α : Acts C Act)

def Within (N : Bar W Act) : Set C.Law := {l | ∀ b, ∀ a ∈ α.does l b, ¬ N b a}

theorem within_without (N : Bar W Act) (l : C.Law) (m : C.Measure) (h : l ∈ Within α N) : C.without l m ∈ Within α N :=
  fun b a ha => h b a (α.does_without l m b ha)

abbrev under (N : Bar W Act) : Contract W := keep C (Within α N) (within_without α N)

def takings (τ : BodilyIntegrity.TakingMap C) : Acts C BodilyIntegrity.TakingKind := ⟨τ.takes, τ.takes_without⟩

theorem organs_eq (τ : BodilyIntegrity.TakingMap C) : BodilyIntegrity.limitBI τ = under (takings τ) fun _ k => BodilyIntegrity.violates k = true := by
  have e : {l | BodilyIntegrity.Respects τ l} = Within (takings τ) fun _ k => BodilyIntegrity.violates k = true := by
    ext l
    simp only [BodilyIntegrity.Respects, Within, takings, Set.mem_ofPred_eq, Bool.not_eq_true]
  rw [limitBI_eq_keep]
  congr 1

def powers (σ : NoProperty.HoldMap C) : Acts C NoProperty.Hold := ⟨σ.holds, σ.holds_without⟩

theorem property_eq (σ : NoProperty.HoldMap C) : (NoProperty.limitNP σ).feasible = (under (powers σ) fun _ h => NoProperty.isProperty h = true).feasible := by
  ext l
  show (l ∈ C.feasible ∧ ∀ b, ∀ h ∈ σ.holds l b, NoProperty.isProperty h = false) ↔ (l ∈ C.feasible ∧ ∀ b, ∀ h ∈ σ.holds l b, ¬ NoProperty.isProperty h = true)
  simp only [Bool.not_eq_true]

def both (α : Acts C Act) (β : Acts C Act') : Acts C (Act ⊕ Act') where
  does := fun l b => Sum.inl '' α.does l b ∪ Sum.inr '' β.does l b
  does_without := fun l m b => Set.union_subset_union (Set.image_mono (α.does_without l m b)) (Set.image_mono (β.does_without l m b))

theorem both_eq (β : Acts C Act') (N : Bar W Act) (M : Bar W Act') : Within (both α β) (fun b => Sum.elim (N b) (M b)) = Within α N ∩ Within β M := by
  ext l
  constructor
  · exact fun h => ⟨fun b a ha => h b (Sum.inl a) (Or.inl ⟨a, ha, rfl⟩), fun b a ha => h b (Sum.inr a) (Or.inr ⟨a, ha, rfl⟩)⟩
  · rintro ⟨h1, h2⟩ b _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact h1 b a ha
    · exact h2 b a ha

variable {N O : Bar W Act}

theorem never {l : C.Law} (h : JustifiedA (under α N) A l) {b : W.Being} {a : Act} (ha : N b a) : a ∉ α.does l b := fun hd => h.1.2 b a hd ha

theorem within_anti (h : ∀ b a, O b a → N b a) : Within α N ⊆ Within α O := fun _ hl b a ha ho => hl b a ha (h b a ho)

theorem kept_iff (h : ∀ b a, O b a → N b a) {l : C.Law} (hl : JustifiedA (under α O) A l) : JustifiedA (under α N) A l ↔ l ∈ Within α N :=
  ⟨fun h' => h'.1.2, fun h' => ⟨⟨hl.1.1, h'⟩, fun k hk => hl.2 k ⟨hk.1, within_anti α h hk.2⟩⟩⟩

theorem back_only_if {l : C.Law} (hl : JustifiedA (under α N) A l) (hO : l ∈ Within α O) (hn : ¬ JustifiedA (under α O) A l) :
    ∃ k ∈ C.feasible, k ∈ Within α O ∧ k ∉ Within α N ∧ SuperiorP C (A (C.welfare k)) (A (C.welfare l)) := by
  by_contra hc
  push Not at hc
  exact hn ⟨⟨hl.1.1, hO⟩, fun k hk hs => hc k hk.1 hk.2 (fun hN => hl.2 k ⟨hk.1, hN⟩ hs) hs⟩

theorem lost_only_if {l : C.Law} (hl : JustifiedA (under α O) A l) (hn : ¬ JustifiedA (under α N) A l) :
    l ∉ Within α N ∨ ∃ k ∈ C.feasible, k ∈ Within α N ∧ k ∉ Within α O ∧ SuperiorP C (A (C.welfare k)) (A (C.welfare l)) := by
  by_contra hc
  push Not at hc
  exact hn ⟨⟨hl.1.1, hc.1⟩, fun k hk hs => hc.2 k hk.1 hk.2 (fun hO => hl.2 k ⟨hk.1, hO⟩ hs) hs⟩

theorem idle_iff (h : ∀ b a, O b a → N b a)
    (hw : ∀ k ∈ C.feasible, k ∈ Within α O → k ∉ Within α N → ∃ k' ∈ C.feasible, k' ∈ Within α N ∧ SuperiorP C (A (C.welfare k')) (A (C.welfare k))) (l : C.Law) :
    JustifiedA (under α N) A l ↔ JustifiedA (under α O) A l := by
  constructor
  · refine fun hl => ⟨⟨hl.1.1, within_anti α h hl.1.2⟩, fun k hk hs => ?_⟩
    by_cases hN : k ∈ Within α N
    · exact hl.2 k ⟨hk.1, hN⟩ hs
    · obtain ⟨k', hk', hN', hs'⟩ := hw k hk.1 hk.2 hN
      exact hl.2 k' ⟨hk', hN'⟩ (CoreOD.superiorP_trans hs' hs)
  · refine fun hl => (kept_iff α h hl).2 ?_
    by_contra hN
    obtain ⟨k', hk', hN', hs'⟩ := hw l hl.1.1 hl.1.2 hN
    exact hl.2 k' ⟨hk', within_anti α h hN'⟩ hs'

end Lex.LimitExchanged
