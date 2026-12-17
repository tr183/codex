import Lex.Axioms

namespace Lex

namespace Discover

section Survivors

variable {α : Type*} [DecidableEq α] (beats : α → α → Prop) [DecidableRel beats]

def survivors (M : Finset α) : Finset α :=
  M.filter (fun x => ∀ y ∈ M, ¬ beats y x)

variable {beats}

omit [DecidableEq α] in
theorem mem_survivors {M : Finset α} {x : α} :
    x ∈ survivors beats M ↔ x ∈ M ∧ ∀ y ∈ M, ¬ beats y x := by
  unfold survivors; exact Finset.mem_filter

omit [DecidableEq α] in
theorem survivors_subset (M : Finset α) : survivors beats M ⊆ M := Finset.filter_subset _ _

theorem exists_survivor_of_mem (hirr : ∀ a, ¬ beats a a)
    (htr : ∀ a b c, beats a b → beats b c → beats a c) {M : Finset α} {y : α} (hy : y ∈ M) :
    ∃ s ∈ survivors beats M, s = y ∨ beats s y := by
  induction' h : (M.filter (fun z => beats z y)).card using Nat.strong_induction_on with n ih generalizing y
  by_cases hs : y ∈ survivors beats M
  · exact ⟨y, hs, Or.inl rfl⟩
  · have : ∃ z ∈ M, beats z y := by
      by_contra hc
      push Not at hc
      exact hs (mem_survivors.2 ⟨hy, hc⟩)
    obtain ⟨z, hz, hzy⟩ := this
    have hlt : (M.filter (fun w => beats w z)).card < n := by
      rw [← h]
      apply Finset.card_lt_card
      refine ⟨fun w hw => ?_, fun hsub => ?_⟩
      · rw [Finset.mem_filter] at hw ⊢
        exact ⟨hw.1, htr _ _ _ hw.2 hzy⟩
      · have hz' : z ∈ M.filter (fun w => beats w y) := Finset.mem_filter.2 ⟨hz, hzy⟩
        have := hsub hz'
        rw [Finset.mem_filter] at this
        exact hirr z this.2
    obtain ⟨s, hs, hsz⟩ := ih _ hlt hz rfl
    refine ⟨s, hs, Or.inr ?_⟩
    rcases hsz with rfl | hsz
    · exact hzy
    · exact htr _ _ _ hsz hzy

theorem exists_survivor_beats (hirr : ∀ a, ¬ beats a a)
    (htr : ∀ a b c, beats a b → beats b c → beats a c) {M : Finset α} {y : α} (hy : y ∈ M)
    (hrej : y ∉ survivors beats M) : ∃ s ∈ survivors beats M, beats s y := by
  obtain ⟨s, hs, rfl | hsy⟩ := exists_survivor_of_mem hirr htr hy
  · exact absurd hs hrej
  · exact ⟨s, hs, hsy⟩

theorem survivorSet_iff (hirr : ∀ a, ¬ beats a a) (htr : ∀ a b c, beats a b → beats b c → beats a c)
    {B U J : Finset α} (hBU : B ⊆ U) :
    (∃ M : Finset α, B ⊆ M ∧ M ⊆ U ∧ survivors beats M = J) ↔
      (J ⊆ U ∧ (∀ x ∈ J, ∀ y ∈ J, ¬ beats y x) ∧ ∀ b ∈ B, b ∈ J ∨ ∃ j ∈ J, beats j b) := by
  constructor
  · rintro ⟨M, hBM, hMU, rfl⟩
    refine ⟨(survivors_subset M).trans hMU, fun x hx y hy => ?_, fun b hb => ?_⟩
    · exact (mem_survivors.1 hx).2 y (survivors_subset M hy)
    · by_cases hs : b ∈ survivors beats M
      · exact Or.inl hs
      · exact Or.inr (exists_survivor_beats hirr htr (hBM hb) hs)
  · rintro ⟨hJU, hint, hcov⟩
    refine ⟨B ∪ J, Finset.subset_union_left, Finset.union_subset hBU hJU, ?_⟩
    ext x
    rw [mem_survivors, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hnb⟩
      · rcases hcov x hx with hxJ | ⟨j, hj, hjx⟩
        · exact hxJ
        · exact absurd hjx (hnb j (Finset.mem_union_right _ hj))
      · exact hx
    · intro hx
      refine ⟨Or.inr hx, fun y hy hyx => ?_⟩
      rcases Finset.mem_union.1 hy with hyB | hyJ
      · rcases hcov y hyB with hyJ | ⟨j, hj, hjy⟩
        · exact hint x hx y hyJ hyx
        · exact hint x hx j hj (htr _ _ _ hjy hyx)
      · exact hint x hx y hyJ hyx

theorem survivors_union_eq (htr : ∀ a b c, beats a b → beats b c → beats a c)
    {B J : Finset α} (hint : ∀ x ∈ J, ∀ y ∈ J, ¬ beats y x) (hcov : ∀ b ∈ B, b ∈ J ∨ ∃ j ∈ J, beats j b) :
    survivors beats (B ∪ J) = J := by
  ext x
  rw [mem_survivors, Finset.mem_union]
  constructor
  · rintro ⟨hx | hx, hnb⟩
    · rcases hcov x hx with hxJ | ⟨j, hj, hjx⟩
      · exact hxJ
      · exact absurd hjx (hnb j (Finset.mem_union_right _ hj))
    · exact hx
  · intro hx
    refine ⟨Or.inr hx, fun y hy hyx => ?_⟩
    rcases Finset.mem_union.1 hy with hyB | hyJ
    · rcases hcov y hyB with hyJ | ⟨j, hj, hjy⟩
      · exact hint x hx y hyJ hyx
      · exact hint x hx j hj (htr _ _ _ hjy hyx)
    · exact hint x hx y hyJ hyx

end Survivors

section Claims

variable {α β : Type*}

def Required (P : Set α) (Q : α → Prop) : Prop := ∀ l ∈ P, Q l

def Permitted (P : Set α) (Q : α → Prop) : Prop := ∃ l ∈ P, Q l

def Prohibited (P : Set α) (Q : α → Prop) : Prop := ∀ l ∈ P, ¬ Q l

def ExactRange (P : Set α) (π : α → β) (R : Set β) : Prop := π '' P = R

variable {P : Set α} {Q : α → Prop} {π : α → β} {R : Set β}

theorem not_required_of_violator {l : α} (hl : l ∈ P) (hq : ¬ Q l) : ¬ Required P Q :=
  fun h => hq (h l hl)

theorem not_prohibited_of_witness {l : α} (hl : l ∈ P) (hq : Q l) : ¬ Prohibited P Q :=
  fun h => h l hl hq

theorem permitted_of_witness {l : α} (hl : l ∈ P) (hq : Q l) : Permitted P Q := ⟨l, hl, hq⟩

theorem required_iff_not_permitted_not : Required P Q ↔ ¬ Permitted P (fun l => ¬ Q l) := by
  unfold Required Permitted; push Not; rfl

theorem prohibited_iff_not_permitted : Prohibited P Q ↔ ¬ Permitted P Q := by
  unfold Prohibited Permitted; push Not; rfl

theorem exactRange_iff : ExactRange P π R ↔ (∀ l ∈ P, π l ∈ R) ∧ ∀ r ∈ R, ∃ l ∈ P, π l = r := by
  unfold ExactRange
  constructor
  · rintro rfl
    exact ⟨fun l hl => ⟨l, hl, rfl⟩, fun r ⟨l, hl, h⟩ => ⟨l, hl, h⟩⟩
  · rintro ⟨h1, h2⟩
    ext r
    exact ⟨fun ⟨l, hl, h⟩ => h ▸ h1 l hl, fun hr => h2 r hr⟩

theorem not_exactRange_of_outside {l : α} (hl : l ∈ P) (h : π l ∉ R) : ¬ ExactRange P π R :=
  fun hE => h ((exactRange_iff.1 hE).1 l hl)

theorem not_exactRange_of_unattained {r : β} (hr : r ∈ R) (h : ∀ l ∈ P, π l ≠ r) : ¬ ExactRange P π R :=
  fun hE => by
    obtain ⟨l, hl, hlr⟩ := (exactRange_iff.1 hE).2 r hr
    exact h l hl hlr

variable {ι : Type*}

def commonPerm (P : ι → Set α) (π : α → β) : Set β := ⋂ c, π '' P c

def possiblePerm (P : ι → Set α) (π : α → β) : Set β := ⋃ c, π '' P c

theorem commonPerm_subset_possiblePerm [Nonempty ι] (P : ι → Set α) (π : α → β) :
    commonPerm P π ⊆ possiblePerm P π := by
  obtain ⟨c⟩ := ‹Nonempty ι›
  unfold commonPerm possiblePerm
  exact (Set.iInter_subset (fun c => π '' P c) c).trans (Set.subset_iUnion (fun c => π '' P c) c)

theorem exactRange_all_iff [Nonempty ι] {P : ι → Set α} :
    (∀ c, ExactRange (P c) π R) ↔ commonPerm P π = R ∧ possiblePerm P π = R := by
  unfold ExactRange commonPerm possiblePerm
  constructor
  · intro h
    simp only [h, Set.iInter_const, Set.iUnion_const, and_self]
  · rintro ⟨hL, hU⟩ c
    apply le_antisymm
    · rw [← hU]; exact Set.subset_iUnion (fun c => π '' P c) c
    · rw [← hL]; exact Set.iInter_subset (fun c => π '' P c) c

theorem not_exact_of_differ {P : ι → Set α} {c₁ c₂ : ι} (h : π '' P c₁ ≠ π '' P c₂) :
    ¬ (ExactRange (P c₁) π R ∧ ExactRange (P c₂) π R) := by
  rintro ⟨h1, h2⟩
  exact h (h1.trans h2.symm)

theorem required_all_iff {P : ι → Set α} : (∀ c, Required (P c) Q) ↔ Required (⋃ c, P c) Q := by
  unfold Required
  constructor
  · intro h l hl
    obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hl
    exact h c l hc
  · intro h c l hl
    exact h l (Set.mem_iUnion.2 ⟨c, hl⟩)

end Claims

section Undom

variable {α : Type*}

theorem undom_eq_of_const {Ps : List (α → Prop)} {S : Set α}
    (h : ∀ P ∈ Ps, ∀ a ∈ S, ∀ b ∈ S, (P a ↔ P b)) : MinCascade.undom Ps S = S := by
  ext a
  unfold MinCascade.undom MinCascade.Dom
  simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
  rintro ha b hb ⟨-, P, hP, hPb, hPa⟩
  exact hPa ((h P hP a ha b hb).2 hPb)

theorem undom_cons_of_const {P₀ : α → Prop} {rest : List (α → Prop)} {S : Set α}
    (h : ∀ P ∈ rest, ∀ a ∈ S, ∀ b ∈ S, (P a ↔ P b)) :
    MinCascade.undom (P₀ :: rest) S = {a | a ∈ S ∧ (P₀ a ∨ ∀ b ∈ S, ¬ P₀ b)} := by
  ext a
  unfold MinCascade.undom MinCascade.Dom
  simp only [Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
  constructor
  · rintro ⟨ha, hnd⟩
    refine ⟨ha, ?_⟩
    by_cases hp : P₀ a
    · exact Or.inl hp
    · refine Or.inr fun b hb hpb => hnd b hb ⟨⟨fun _ => hpb, fun P hP hPa => (h P hP a ha b hb).1 hPa⟩,
        Or.inl ⟨hpb, hp⟩⟩
  · rintro ⟨ha, hpa⟩
    refine ⟨ha, fun b hb ⟨_, hstr⟩ => ?_⟩
    rcases hstr with ⟨hpb, hnpa⟩ | ⟨P, hP, hPb, hPa⟩
    · rcases hpa with hpa | hnone
      · exact hnpa hpa
      · exact hnone b hb hpb
    · exact hPa ((h P hP a ha b hb).2 hPb)

end Undom

end Discover

namespace Contract

variable {W : World} (C : Contract W)
variable (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (J : Set C.Law)
  (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ)

def ODRequired (Q : C.Law → Prop) : Prop := Discover.Required (C.OrderOfDecision A J compt lift t) Q

def ODPermitted (Q : C.Law → Prop) : Prop := Discover.Permitted (C.OrderOfDecision A J compt lift t) Q

def ODProhibited (Q : C.Law → Prop) : Prop := Discover.Prohibited (C.OrderOfDecision A J compt lift t) Q

def ODExactRange {β : Type*} (π : C.Law → β) (R : Set β) : Prop :=
  Discover.ExactRange (C.OrderOfDecision A J compt lift t) π R

variable {C A J compt lift t}

theorem not_odRequired_of_violator {Q : C.Law → Prop} {l : C.Law}
    (hl : l ∈ C.OrderOfDecision A J compt lift t) (hq : ¬ Q l) : ¬ C.ODRequired A J compt lift t Q :=
  Discover.not_required_of_violator hl hq

theorem not_odProhibited_of_witness {Q : C.Law → Prop} {l : C.Law}
    (hl : l ∈ C.OrderOfDecision A J compt lift t) (hq : Q l) : ¬ C.ODProhibited A J compt lift t Q :=
  Discover.not_prohibited_of_witness hl hq

theorem not_odExactRange_of_outside {β : Type*} {π : C.Law → β} {R : Set β} {l : C.Law}
    (hl : l ∈ C.OrderOfDecision A J compt lift t) (h : π l ∉ R) : ¬ C.ODExactRange A J compt lift t π R :=
  Discover.not_exactRange_of_outside hl h

theorem not_odExactRange_of_unattained {β : Type*} {π : C.Law → β} {R : Set β} {r : β} (hr : r ∈ R)
    (h : ∀ l ∈ C.OrderOfDecision A J compt lift t, π l ≠ r) : ¬ C.ODExactRange A J compt lift t π R :=
  Discover.not_exactRange_of_unattained hr h

theorem orderOfDecision_eq_of_const
    (h : ∀ P ∈ C.odTests A J compt lift t, ∀ a ∈ J, ∀ b ∈ J, (P a ↔ P b)) :
    C.OrderOfDecision A J compt lift t = J :=
  Discover.undom_eq_of_const h

theorem orderOfDecision_eq_suffering
    (h : ∀ P ∈ [WeighedFreedomStrict C compt lift, RightsTest C, Floor C t], ∀ a ∈ J, ∀ b ∈ J, (P a ↔ P b)) :
    C.OrderOfDecision A J compt lift t =
      {a | a ∈ J ∧ (C.SufferingTest A J a ∨ ∀ b ∈ J, ¬ C.SufferingTest A J b)} :=
  Discover.undom_cons_of_const h

end Contract

end Lex
