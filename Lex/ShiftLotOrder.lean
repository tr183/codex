import Lex.DrawBandOrder

open Set

namespace Lex.ShiftLotOrder

open DrawRanges DrawBandOrder MinCascade

noncomputable def V (g h s : ℝ) : (ℝ → ℝ) → ℝ → ℝ := twoVal (fun _ => 0) (1 / 2) 0 g (1 / 2) s h

def Left (g h s : ℝ) : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted (V g h s) t}

theorem left_iff {g h s : ℝ} (hg : 0 < g) (hgh : g < h) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (V g h s) t ↔ t ≤ clamp01 (cross 0 g s h) :=
  twoGroup_permitted_iff_of_lt (by norm_num) (by norm_num) hg (by linarith) (by linarith) ht

theorem zero_permitted {g h s : ℝ} (hg : 0 < g) (hgh : g < h) : Permitted (V g h s) 0 :=
  (left_iff hg hgh ⟨le_rfl, zero_le_one⟩).2 (clamp01_mem _).1

theorem cross_lt_one {g h s : ℝ} (hg : 0 < g) (hs : 0 < s) (hsh : s ≤ h) : cross 0 g s h < 1 := by
  unfold cross
  rw [sub_zero, div_lt_one (by linarith)]
  linarith

theorem one_not_permitted {g h s : ℝ} (hg : 0 < g) (hgh : g < h) (hs : 0 < s) (hsh : s ≤ h) :
    ¬ Permitted (V g h s) 1 := by
  intro h1
  have := (left_iff hg hgh ⟨zero_le_one, le_rfl⟩).1 h1
  have hc : clamp01 (cross 0 g s h) < 1 := by
    unfold clamp01
    exact max_lt zero_lt_one (lt_of_le_of_lt (min_le_right _ _) (cross_lt_one hg hs hsh))
  linarith

theorem total_falls {g h s : ℝ} (hgh : g < h) {t : ℝ} (ht : 0 < t) : V g h s id t < V g h s id 0 := by
  have := twoVal_id_sub (K := fun _ => 0) (s₁ := 1 / 2) (b₁ := 0) (d₁ := g) (s₂ := 1 / 2) (b₂ := s) (d₂ := h) t 0
  unfold V
  nlinarith

theorem kept_alone_if_shift_curtails {g h s : ℝ} (hg : 0 < g) (hgh : g < h) (hs : 0 < s) (hsh : s ≤ h)
    (Rights : ℝ → Prop) (hR : ∀ t ∈ Left g h s, Rights t → Rights 0) (L : ℝ) :
    undom [SuffD (V g h s) (V g h s) (Left g h s), fun t => t = 0 ∨ V g h s id 0 < V g h s id t, Rights,
      FloorR (s - h) 0 L] (Left g h s) = {0} :=
  draws_curtails_general (V g h s) (s - h) 0 (zero_permitted hg hgh) (one_not_permitted hg hgh hs hsh)
    (fun _ ht => total_falls hgh ht) Rights hR L

theorem kept_alone_at_sustainable {g h s : ℝ} (hg : 0 < g) (hgh : g < h) (hsh : s < h)
    (Free Rights : ℝ → Prop) (hF : ∀ t ∈ Left g h s, Free t)
    (hR : ∀ a ∈ Left g h s, ∀ b ∈ Left g h s, Rights a → Rights b) :
    undom [SuffD (V g h s) (V g h s) (Left g h s), Free, Rights, FloorR (s - h) 0 0] (Left g h s) = {0} := by
  have hS : Left g h s ⊆ Icc 0 1 := fun _ h => h.1
  have h0 : (0 : ℝ) ∈ Left g h s := ⟨⟨le_rfl, zero_le_one⟩, zero_permitted hg hgh⟩
  rw [undom_floor_only _ _ _ _ _ (fun P hP a ha b hb _ => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact suffD_of_permitted hS hb.2
    · exact hF b hb
    · exact hR a ha b hb ‹_›)]
  ext t
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨ht, hFl | hnone⟩
    · by_contra hne
      have htpos : 0 < t := lt_of_le_of_ne ht.1.1 (Ne.symm hne)
      have := hFl.2 htpos
      linarith
    · exact absurd ⟨fun _ => le_rfl, fun h => absurd h (lt_irrefl 0)⟩ (hnone 0 h0)
  · rintro rfl
    exact ⟨h0, Or.inl ⟨fun _ => le_rfl, fun h => absurd h (lt_irrefl 0)⟩⟩

end Lex.ShiftLotOrder
