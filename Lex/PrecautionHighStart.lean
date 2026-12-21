import Lex.DrawBandOrder

open Set

namespace Lex.PrecautionHighStart

open DrawRanges MinCascade DrawBandOrder

variable {p g c d : ℝ}

theorem permitted_all (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) (hg : c ≤ g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Permitted (Precaution.V p g c d) t := by
  rw [Precaution.permitted_iff hp hc hd htot ht]
  have h1 := (Precaution.certain_permitted_iff hp hc hd htot).2 hg
  rw [Precaution.permitted_iff hp hc hd htot ⟨zero_le_one, le_rfl⟩] at h1
  exact le_trans ht.2 h1

theorem total_lt' (htot : p * d < c) {t : ℝ} (ht : 0 < t) :
    Precaution.V p g c d id t < Precaution.V p g c d id 0 := by
  rw [Precaution.V_eq]
  simp only [twoVal, id]
  nlinarith

theorem measure_curtails_high_g (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) (hg : c ≤ g)
    (Vs : (ℝ → ℝ) → ℝ → ℝ) (hVs : Vs = Precaution.V p g c d ∨ Vs = Precaution.V p 0 c d) (mA mB : ℝ)
    (Rights : ℝ → Prop)
    (hR : ∀ t ∈ {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted (Precaution.V p g c d) t}, Rights t → Rights 0) (L : ℝ) :
    undom [SuffD Vs (Precaution.V p g c d) {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted (Precaution.V p g c d) t},
      fun t => t = 0 ∨ Precaution.V p g c d id 0 < Precaution.V p g c d id t, Rights, FloorR mA mB L]
      {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted (Precaution.V p g c d) t} =
      if mB < L ∧ L ≤ mA then ({0, 1} : Set ℝ) else {0} := by
  set S := {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted (Precaution.V p g c d) t} with hSdef
  have hS : S ⊆ Icc 0 1 := fun _ h => h.1
  have hm0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hm1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0S : (0 : ℝ) ∈ S := ⟨hm0, permitted_all hp hc hd htot hg hm0⟩

  have hsuff0 : SuffD Vs (Precaution.V p g c d) S 0 := by
    apply suffD_of_permitted hS
    rcases hVs with rfl | rfl
    · exact permitted_all hp hc hd htot hg hm0
    · exact (Precaution.permitted_iff hp hc hd htot hm0).2 (clamp01_mem _).1

  have hfree : ∀ t ∈ S, t ≠ 0 →
      ¬ (t = 0 ∨ Precaution.V p g c d id 0 < Precaution.V p g c d id t) := by
    intro t ht hne h
    rcases h with h | h
    · exact hne h
    · have := total_lt' (g := g) htot (lt_of_le_of_ne ht.1.1 (Ne.symm hne))
      linarith
  ext t
  simp only [undom, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨htS, hnd⟩

    by_cases ht0 : t = 0
    · subst ht0; split_ifs <;> simp
    ·
      have hnot : ¬ FloorR mA mB L t ∨ FloorR mA mB L 0 → False := by
        intro hcase
        refine hnd 0 h0S ⟨fun P hP hPt => ?_, (fun t : ℝ => t = 0 ∨ Precaution.V p g c d id 0 < Precaution.V p g c d id t), by simp, Or.inl rfl, hfree t htS ht0⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
        rcases hP with rfl | rfl | rfl | rfl
        · exact hsuff0
        · exact Or.inl rfl
        · exact hR t htS hPt
        · rcases hcase with h | h
          · exact absurd hPt h
          · exact h

      have htF : FloorR mA mB L t := by
        by_contra h; exact hnot (Or.inl h)
      have h0F : ¬ FloorR mA mB L 0 := fun h => hnot (Or.inr h)
      have hLmB : mB < L := by
        by_contra h; exact h0F ⟨fun _ => not_lt.mp h, fun h' => absurd h' (lt_irrefl 0)⟩
      have ht1 : t = 1 := by
        by_contra h1
        have : t < 1 := lt_of_le_of_ne htS.1.2 h1
        exact absurd (htF.1 this) (not_le.mpr hLmB)
      have hLmA : L ≤ mA := htF.2 (by rw [ht1]; exact one_pos)
      rw [if_pos ⟨hLmB, hLmA⟩, ht1]; simp
  · intro htmem
    have htS : t ∈ S := by
      split_ifs at htmem with hc'
      · rcases htmem with rfl | rfl
        · exact h0S
        · exact ⟨hm1, permitted_all hp hc hd htot hg hm1⟩
      · rw [Set.mem_singleton_iff] at htmem; subst htmem; exact h0S
    refine ⟨htS, fun b hb ⟨hall, P, hP, hPb, hPt⟩ => ?_⟩
    split_ifs at htmem with hc'
    · rcases htmem with rfl | rfl
      ·
        have hb0 : b = 0 := by
          by_contra hne
          exact hfree b hb hne (hall (fun t : ℝ => t = 0 ∨ Precaution.V p g c d id 0 < Precaution.V p g c d id t) (by simp) (Or.inl rfl))
        subst hb0; exact hPt hPb
      ·
        have hF1 : FloorR mA mB L 1 := ⟨fun h => absurd h (lt_irrefl 1), fun _ => hc'.2⟩
        have hFb := hall (FloorR mA mB L) (by simp) hF1
        have hb1 : b = 1 := by
          by_contra hne
          have : b < 1 := lt_of_le_of_ne hb.1.2 hne
          exact absurd (hFb.1 this) (not_le.mpr hc'.1)
        subst hb1; exact hPt hPb
    · rw [Set.mem_singleton_iff] at htmem; subst htmem
      have hb0 : b = 0 := by
        by_contra hne
        exact hfree b hb hne (hall (fun t : ℝ => t = 0 ∨ Precaution.V p g c d id 0 < Precaution.V p g c d id t) (by simp) (Or.inl rfl))
      subst hb0; exact hPt hPb

theorem measure_curtails_high_g_top (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) (hg : c ≤ g)
    (Vs : (ℝ → ℝ) → ℝ → ℝ) (hVs : Vs = Precaution.V p g c d ∨ Vs = Precaution.V p 0 c d)
    (Rights : ℝ → Prop)
    (hR : ∀ t ∈ {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted (Precaution.V p g c d) t}, Rights t → Rights 0) :
    undom [SuffD Vs (Precaution.V p g c d) {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted (Precaution.V p g c d) t},
      fun t => t = 0 ∨ Precaution.V p g c d id 0 < Precaution.V p g c d id t, Rights, FloorR (-g) (-g - d) (-g)]
      {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted (Precaution.V p g c d) t} = ({0, 1} : Set ℝ) := by
  rw [measure_curtails_high_g hp hc hd htot hg Vs hVs (-g) (-g - d) Rights hR (-g),
    if_pos ⟨by linarith, le_rfl⟩]

end Lex.PrecautionHighStart
