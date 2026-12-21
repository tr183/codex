import Lex.DrawBandOrder

namespace Lex.ConvictionLots

open DrawRanges DrawBandOrder MinCascade Set

variable {D H : ℝ}

noncomputable abbrev Left (D H : ℝ) : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted (Conviction.V (1 / 2) 0 D H) t}

theorem conv_half_left_iff (hD : 0 < D) (hH : 0 < H) (hHD : H < D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (Conviction.V (1 / 2) 0 D H) t ↔ t ≤ H / (D + H) := by
  rw [Conviction.V_eq, twoGroup_permitted_iff_of_lt (by norm_num) (by norm_num) hH hD (by linarith) ht]
  have hc : cross (-H) H (-0) D = H / (D + H) := by
    unfold cross; rw [neg_zero, zero_sub, neg_neg, add_comm]
  rw [hc, clamp01_of_mem (by positivity) ((div_le_one (by linarith)).2 (by linarith))]

theorem conv_half_one_not_permitted (hD : 0 < D) (hH : 0 < H) (hHD : H < D) :
    ¬ Permitted (Conviction.V (1 / 2) 0 D H) 1 := by
  rw [conv_half_left_iff hD hH hHD ⟨zero_le_one, le_rfl⟩, not_le, div_lt_one (by linarith)]
  linarith

theorem conv_half_zero_permitted (hD : 0 < D) (hH : 0 < H) (hHD : H < D) :
    Permitted (Conviction.V (1 / 2) 0 D H) 0 :=
  (conv_half_left_iff hD hH hHD ⟨le_rfl, zero_le_one⟩).2 (by positivity)

theorem conv_half_total_lt (hHD : H < D) {t : ℝ} (ht : 0 < t) :
    Conviction.V (1 / 2) 0 D H id t < Conviction.V (1 / 2) 0 D H id 0 := by
  rw [Conviction.V_eq]
  have := twoVal_id_sub (K := fun φ => 1 / 2 / 2 * φ (-0) + (1 - 1 / 2) / 2 * φ 0) (s₁ := 1 / 2 / 2) (b₁ := -H)
    (d₁ := H) (s₂ := (1 - 1 / 2) / 2) (b₂ := -0) (d₂ := D) t 0
  nlinarith

theorem conv_half_curtails (hD : 0 < D) (hH : 0 < H) (hHD : H < D) (Rights : ℝ → Prop)
    (hR : ∀ t ∈ Left D H, Rights t → Rights 0) (L : ℝ) :
    undom [SuffD (Conviction.V (1 / 2) 0 D H) (Conviction.V (1 / 2) 0 D H) (Left D H),
      fun t => t = 0 ∨ Conviction.V (1 / 2) 0 D H id 0 < Conviction.V (1 / 2) 0 D H id t, Rights,
      FloorR (-D) (-H) L] (Left D H) = {0} :=
  draws_curtails_general _ (-D) (-H) (conv_half_zero_permitted hD hH hHD) (conv_half_one_not_permitted hD hH hHD)
    (fun _ ht => conv_half_total_lt hHD ht) Rights hR L

theorem conv_half_floor (hD : 0 < D) (hH : 0 < H) (hHD : H < D) (Free Rights : ℝ → Prop)
    (hF : ∀ a ∈ Left D H, ∀ b ∈ Left D H, Free a → Free b)
    (hR : ∀ a ∈ Left D H, ∀ b ∈ Left D H, Rights a → Rights b) :
    undom [SuffD (Conviction.V (1 / 2) 0 D H) (Conviction.V (1 / 2) 0 D H) (Left D H), Free, Rights,
      FloorR (-D) (-H) (-H)] (Left D H) = {0} := by
  have hS : Left D H ⊆ Icc 0 1 := fun _ h => h.1
  refine floor_zero_alone _ _ _ _ hS ⟨⟨le_rfl, zero_le_one⟩, conv_half_zero_permitted hD hH hHD⟩
    (fun P hP a ha b hb hPa => ?_) (by linarith) le_rfl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact suffD_of_permitted hS hb.2
  · exact hF a ha b hb hPa
  · exact hR a ha b hb hPa

end Lex.ConvictionLots
