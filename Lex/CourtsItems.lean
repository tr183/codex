import Lex.BandsFractions
import Lex.ChoicesSettled
import Lex.Torts

open Finset

namespace Lex
namespace CourtsItems

open General (SinglePeaked)

section Fine

open BandsFractions

theorem fine_singlePeaked {φ : ℝ → ℝ} (hφ : Chooser φ) (wo wv H : ℝ) :
    SinglePeaked (pairVal φ wo (wv - H)) ((H + wo - wv) / 2) := by
  have h := pair_singlePeaked hφ.2 wo (wv - H)
  rwa [equalizing_transfer] at h

theorem fine_toward_equalizing {φ : ℝ → ℝ} (hφ : Chooser φ) {wo wv H F t : ℝ} :
    ((F ≤ t ∧ t ≤ (H + wo - wv) / 2) → pairVal φ wo (wv - H) F ≤ pairVal φ wo (wv - H) t) ∧
    (((H + wo - wv) / 2 ≤ t ∧ t ≤ F) → pairVal φ wo (wv - H) F ≤ pairVal φ wo (wv - H) t) := by
  have hs := fine_singlePeaked hφ wo wv H
  refine ⟨fun ⟨h1, h2⟩ => hs.1 (Set.mem_Iic.2 (h1.trans h2)) (Set.mem_Iic.2 h2) h1,
    fun ⟨h1, h2⟩ => hs.2 (Set.mem_Ici.2 h1) (Set.mem_Ici.2 (h1.trans h2)) h2⟩

noncomputable def clip (lo hi p : ℝ) : ℝ := max lo (min hi p)

theorem best_in_band_of_singlePeaked {f : ℝ → ℝ} {p lo hi t : ℝ} (hs : SinglePeaked f p) (hlh : lo ≤ hi)
    (ht : lo ≤ t ∧ t ≤ hi) : f t ≤ f (clip lo hi p) := by
  unfold clip
  rcases le_total p lo with h1 | h1
  · rw [max_eq_left (min_le_of_right_le h1)]
    exact hs.2 (Set.mem_Ici.2 h1) (Set.mem_Ici.2 (h1.trans ht.1)) ht.1
  · rcases le_total p hi with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1]
      rcases le_total t p with h3 | h3
      · exact hs.1 (Set.mem_Iic.2 h3) (Set.mem_Iic.2 le_rfl) h3
      · exact hs.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h3) h3
    · rw [min_eq_left h2, max_eq_right hlh]
      exact hs.1 (Set.mem_Iic.2 (ht.2.trans h2)) (Set.mem_Iic.2 h2) ht.2

theorem fine_best_in_band {φ : ℝ → ℝ} (hφ : Chooser φ) {wo wv H lo hi t : ℝ} (hlh : lo ≤ hi)
    (ht : lo ≤ t ∧ t ≤ hi) :
    pairVal φ wo (wv - H) t ≤ pairVal φ wo (wv - H) (clip lo hi ((H + wo - wv) / 2)) :=
  best_in_band_of_singlePeaked (fine_singlePeaked hφ wo wv H) hlh ht

theorem fine_alike_half (w H : ℝ) : (H + w - w) / 2 = H / 2 := by ring

end Fine

section Finding

open VeilRanked ChoicesSettled

theorem finding_threshold_iff {w q D H : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hD : 0 ≤ D) (hH : 0 < H) :
    (∀ φ : ℝ → ℝ, Chooser φ → valFines φ w q H ≤ valConf φ w ((1 - q) * D)) ↔ D / (D + H) ≤ q := by
  rw [threshold_iff hq0 hq1 hH, div_le_iff₀ hH, div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

theorem failure_alone_no_finding {w πf D H : ℝ} (hq0 : 0 ≤ πf) (hq1 : πf ≤ 1) (hD : 0 ≤ D) (hH : 0 < H)
    (hlow : πf < D / (D + H)) :
    ¬ (∀ φ : ℝ → ℝ, Chooser φ → valFines φ w πf H ≤ valConf φ w ((1 - πf) * D)) ∧
      valConf id w ((1 - πf) * D) < valFines id w πf H := by
  refine ⟨fun h => absurd ((finding_threshold_iff hq0 hq1 hD hH).1 h) (not_le.2 hlow), ?_⟩
  have hDH : 0 < D + H := by linarith
  rw [lt_div_iff₀ hDH] at hlow
  simp only [valFines, valConf, id]
  nlinarith

theorem failure_alone_of_minority {πf D H : ℝ} (hH : 0 < H) (hHD : H ≤ D) (hPF : πf < 1 / 2) :
    πf < D / (D + H) := by
  have hDH : 0 < D + H := by linarith
  rw [lt_div_iff₀ hDH]
  nlinarith [mul_lt_mul_of_pos_right hPF hDH]

theorem K64_3 {w πf D H : ℝ} (hq0 : 0 ≤ πf) (hH : 0 < H) (hHD : H ≤ D) (hPF : πf < 1 / 2) :
    ¬ (∀ φ : ℝ → ℝ, Chooser φ → valFines φ w πf H ≤ valConf φ w ((1 - πf) * D)) ∧
      valConf id w ((1 - πf) * D) < valFines id w πf H :=
  failure_alone_no_finding hq0 (by linarith) (by linarith) hH (failure_alone_of_minority hH hHD hPF)

end Finding

section Keeper

theorem keeper_full_compensation {φ : ℝ → ℝ} (hφ : Chooser φ) {p w r : ℝ} (hp0 : 0 ≤ p) (hr : 0 ≤ r) :
    p * φ (w - r) + (1 - p) * φ w ≤ φ w :=
  Torts.full_compensation hφ hp0 hr

theorem treatment_award_not_over {w r τ v : ℝ} (hKT : τ ≤ r) :
    w - r + τ ≤ w ∧ (v < τ → v < τ ∧ w - r + τ ≤ w) := by
  refine ⟨by linarith, fun hv => ⟨hv, by linarith⟩⟩

theorem award_over_iff {w r a : ℝ} : w < w - r + a ↔ r < a := by
  constructor <;> intro h <;> linarith

end Keeper

end CourtsItems
end Lex
