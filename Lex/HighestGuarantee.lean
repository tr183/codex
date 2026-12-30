import Lex.HigherMinimum
import Lex.LevelRange

namespace Lex.HighestGuarantee

open Finset Contract FiniteLots HigherMinimum

section Menu

variable {W : World} {C : Contract W} {ι : Type*} {P : Finset ι} {w : ι → ℝ} {x : ι → ℝ} {s : ℝ → ℝ} {S : Set C.Law} {a : C.Law} {M t : ℝ} {compt : C.State → W.Being → Prop}

theorem menu_alone (ha : a ∈ S) (L : ∀ b ∈ S, b ≠ a → ∃ y, Laws C a b P w x y s M ∧ ∃ i ∈ P, y i < M)
    {j : ι} (hj : j ∈ P) (hmin : ∀ i ∈ P, x j ≤ x i) (ht : t = min (x j) M) : OrderOfDecision C id S compt t = {a} := by
  have sa : SufferingTest C id S a := fun l hl h => by
    by_cases he : l = a
    · subst he; exact absurd h (OrdinalSuffering.not_superiorP_self _)
    · obtain ⟨y, L', -⟩ := L l hl he; exact absurd h (suffering_not_superior L')
  have up : ∀ b ∈ S, b ≠ a → ∀ T ∈ odTests C id S compt t, T b → T a := fun b hb hne T hT h => by
    obtain ⟨y, L', -⟩ := L b hb hne
    rcases (PairModels.mem_odTests C).1 hT with rfl | rfl | rfl | rfl
    exacts [sa, freedomTest_of_free C L'.freeA, L'.rights.2 h, floor_up L' h]
  refine Set.ext fun b => ⟨fun ⟨hb, hd⟩ => ?_, ?_⟩
  · by_contra hne
    obtain ⟨y, L', k, hk, h4⟩ := L b hb hne
    have ha' : Floor C t a := (L'.floorA t).2 ⟨ht.le.trans (min_le_right _ _), fun i hi => (ht.le.trans (min_le_left _ _)).trans (hmin i hi)⟩
    have hb' : ¬ Floor C t b := fun h => by
      obtain ⟨-, h2⟩ := (L'.floorB t).1 h
      obtain ⟨i, hi, h3⟩ := L'.low
      rcases min_choice (x j) M with e | e
      · exact absurd (h2 i hi) (not_le.2 (by rw [ht, e]; exact h3 j hj))
      · exact absurd (h2 k hk) (not_le.2 (by rw [ht, e]; exact h4))
    exact hd a ha ⟨up b hb hne, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), ha', hb'⟩
  · rintro rfl
    refine ⟨ha, fun l hl ⟨_, T, hT, h1, h2⟩ => ?_⟩
    by_cases he : l = b
    · subst he; exact h2 h1
    · exact h2 (up l hl he T hT h1)

end Menu

section Regions

open LevelRange

variable {W : World} {C : Contract W} {p c d t : ℝ} {law : ℝ → C.Law} (E : Regions C law p c d)
include E

theorem regions_alone {compt : C.State → W.Being → Prop} {s : ℝ → ℝ} {M : ℝ} (hs0 : ∀ x, 0 ≤ s x) (hsa : Antitone s) (hst : ∀ x y, x < y → 0 < s x → s y < s x)
    (hsuf : ∀ t ∈ Set.Icc 0 (min d 1), ∀ t' ∈ Set.Icc 0 (min d 1), OnLots C (negS C (law t)) (negS C (law t')) univ
      ![p, p] (fun i => -s (lev (rich c d) (poor c d) t i)) (fun i => -s (lev (rich c d) (poor c d) t' i)))
    (hF : ∀ t ∈ Set.Icc 0 (min d 1), ∀ q z, C.free (law t) q z) (hR : ∀ t ∈ Set.Icc 0 (min d 1), RightsTest C (law t))
    (hfl : ∀ t ∈ Set.Icc 0 (min d 1), ∀ x, Floor C x (law t) ↔ x ≤ min (min (rich c d t) (poor c d t)) M) (hM : poor c d (min d 1) ≤ M) :
    OrderOfDecision C id (left E.range) compt (poor c d (min d 1)) = {law (min d 1)} := by
  have R := E.range
  have h1 : min d 1 ≤ 1 := min_le_right _ _
  have hle : poor c d (min d 1) ≤ rich c d (min d 1) := by
    unfold poor rich; nlinarith [mul_nonneg E.hd.le (sub_nonneg.2 h1)]
  have mem : ∀ b ∈ left E.range, b ≠ law (min d 1) → ∃ v ∈ Set.Icc 0 (min d 1), law v = b ∧ v < min d 1 := by
    rintro _ ⟨v, ⟨hv, -, -⟩, rfl⟩ hne
    exact ⟨v, hv, rfl, lt_of_le_of_ne hv.2 fun e => hne (by rw [e])⟩
  have floor2 : ∀ v ∈ Set.Icc 0 (min d 1), ∀ y, Floor C y (law v) ↔ y ≤ M ∧ ∀ i ∈ (univ : Finset (Fin 2)), y ≤ lev (rich c d) (poor c d) v i := fun v hv y => by
    rw [hfl v hv y, le_min_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h2, h3⟩, h4⟩
      exact ⟨h4, fun i _ => by fin_cases i <;> simpa [lev]⟩
    · rintro ⟨h4, h⟩
      exact ⟨⟨by simpa [lev] using h 0 (mem_univ _), by simpa [lev] using h 1 (mem_univ _)⟩, h4⟩
  refine menu_alone (P := univ) (w := ![p, p]) (x := lev (rich c d) (poor c d) (min d 1)) (s := s) (M := M) (j := 1) ⟨_, ⟨R.hl, min_le_right _ _, le_max_right _ _⟩, rfl⟩ (fun b hb hne => ?_) (mem_univ _) (fun i _ => ?_) ?_
  · obtain ⟨v, hv, rfl, hlt⟩ := mem b hb hne
    have hr : poor c d v < poor c d (min d 1) := R.rise v hv _ R.hl hlt
    refine ⟨lev (rich c d) (poor c d) v, ⟨⟨fun i _ => by fin_cases i <;> simpa using E.hp, 1, mem_univ _, fun j _ => ?_⟩, E.gives _ (up_to R.hl) _ (up_to hv), hsuf _ R.hl _ hv, hs0, hsa, hst, hF _ R.hl, hF _ hv, iff_of_true (hR _ R.hl) (hR _ hv), floor2 _ R.hl, floor2 _ hv⟩, 1, mem_univ _, hr.trans_le hM⟩
    fin_cases j
    · exact hr.trans_le hle
    · exact hr
  · fin_cases i
    · exact hle
    · exact le_rfl
  · exact (min_eq_left hM).symm

end Regions

end Lex.HighestGuarantee
