import Lex.LongHorizon

open Finset Filter Topology

namespace Lex.RecurringMenus

open ContinuumExistence LongHorizon VeilCheck

section Contract

variable {W : World} {C : Contract W}

theorem exists_justified_of_recurs [TopologicalSpace C.Law] {N P : ℕ} (hP : 0 < P) (hK : IsCompact C.feasible)
    (hne : C.feasible.Nonempty) (hcont : ∀ s b, Continuous fun l : C.Law => C.welfare l s b)
    (hrec : ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, Recurs (fun T => C.value T φexp l' - C.value T φexp l) N P) :
    ∃ l, C.Justified l := by
  have hv : ∀ T, Continuous fun l : C.Law => C.value T φexp l := fun T => value_continuous T φexp_continuous hcont
  have hS : Continuous fun l : C.Law => gain (fun T => C.value T φexp l) N P := (hv (N + P)).sub (hv N)
  have hR : Continuous fun l : C.Law => ∑ s ∈ range P, C.value (N + s) φexp l :=
    continuous_finsetSum _ fun s _ => hv (N + s)
  obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn hne hS.continuousOn
  have hMc : IsCompact (C.feasible ∩ {l | gain (fun T => C.value T φexp m) N P ≤
      gain (fun T => C.value T φexp l) N P}) := hK.inter_right (isClosed_le continuous_const hS)
  obtain ⟨l, ⟨hl, hlm⟩, hlmax⟩ := hMc.exists_isMaxOn ⟨m, hm, le_refl (gain (fun T => C.value T φexp m) N P)⟩ hR.continuousOn
  refine ⟨l, hl, fun l' hl' hsup => ?_⟩
  have hpos : ∀ᶠ T in atTop, 0 < C.value T φexp l' - C.value T φexp l := by
    refine (superior_iff_eventually.1 hsup).mono ?_
    rintro T ⟨h1, φ, hφ, h2⟩
    exact sub_pos.2 (value_lt_of_dominates (fun t => h1 _ (chooser_min t)) hφ h2 φexp_chooser φexp_strictMono
      φexp_strictConcave)
  have hD := hrec l hl l' hl'
  have hle : gain (fun T => C.value T φexp l') N P ≤ gain (fun T => C.value T φexp m) N P := hmax hl'
  have hlm' : gain (fun T => C.value T φexp m) N P ≤ gain (fun T => C.value T φexp l) N P := hlm
  have hg : gain (fun T => C.value T φexp l' - C.value T φexp l) N P =
      gain (fun T => C.value T φexp l') N P - gain (fun T => C.value T φexp l) N P := by unfold gain; ring
  rcases (hD.pos_iff hP).1 hpos with h | ⟨h, hs⟩
  · rw [hg] at h; linarith
  · rw [hg] at h
    have hmem : l' ∈ C.feasible ∩ {l | gain (fun T => C.value T φexp m) N P ≤
        gain (fun T => C.value T φexp l) N P} := ⟨hl', by
      show gain (fun T => C.value T φexp m) N P ≤ gain (fun T => C.value T φexp l') N P; linarith⟩
    have h1 : ∑ s ∈ range P, C.value (N + s) φexp l' ≤ ∑ s ∈ range P, C.value (N + s) φexp l := hlmax hmem
    have h2 : ∑ s ∈ range P, C.value (N + s) φexp l < ∑ s ∈ range P, C.value (N + s) φexp l' :=
      Finset.sum_lt_sum_of_nonempty ⟨0, by simpa using hP⟩ fun s hs' => sub_pos.1 (hs s (by simpa using hs'))
    linarith

theorem recurs_of_agreeBeyond {T₀ : ℕ} (hag : AgreeBeyond C C.feasible T₀) (φ : ℝ → ℝ) {l l' : C.Law}
    (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible) : Recurs (fun T => C.value T φ l' - C.value T φ l) T₀ 1 := by
  intro T hT
  have h := fun {T' : ℕ} (h : T₀ ≤ T') => value_sub_eq hag hl hl' φ h
  simp only [h (show T₀ ≤ T + 1 + 1 by omega), h (show T₀ ≤ T + 1 by omega), h hT]

end Contract

theorem exists_justified_of_repeats {L : Type} [TopologicalSpace L] {F : Set L} {w : L → Fin 3 → ℕ × Fin 3 → ℝ}
    {N P : ℕ} (hP : 0 < P) (hK : IsCompact F) (hne : F.Nonempty) (hcont : ∀ s b, Continuous fun l => w l s b)
    (hrep : ∀ l ∈ F, ∀ s n i, N < n → w l s (n + P, i) = w l s (n, i)) :
    ∃ l, (Worlds.Gens.mkG L F w).Justified l := by
  refine exists_justified_of_recurs (C := Worlds.Gens.mkG L F w) (N := N) hP hK hne hcont fun l₁ hl₁ l₂ hl₂ => ?_
  suffices h : ∀ l ∈ F, Recurs (fun T => (Worlds.Gens.mkG L F w).value T φexp l) N P by
    intro T hT
    have h1 := h l₁ hl₁ T hT
    have h2 := h l₂ hl₂ T hT
    dsimp only at h1 h2 ⊢
    linarith
  intro l hl T hT
  have hstep : ∀ T, (Worlds.Gens.mkG L F w).value (T + 1) φexp l - (Worlds.Gens.mkG L F w).value T φexp l =
      ∑ s : Fin 3, ∑ i : Fin 3, φexp (w l s (T + 1, i)) := by
    intro T
    have hv : ∀ T, (Worlds.Gens.mkG L F w).value T φexp l =
        ∑ s : Fin 3, ∑ n ∈ range (T + 1), ∑ i : Fin 3, φexp (w l s (n, i)) := by
      intro T
      show ∑ s : Fin 3, ∑ b ∈ Worlds.Gens.worldG.upto T, 1 * 1 * φexp (w l s b) = _
      rw [upto_eq]
      simp only [one_mul, Finset.sum_product]
    rw [hv, hv, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [Finset.sum_range_succ _ (T + 1)]; ring
  show (Worlds.Gens.mkG L F w).value (T + P + 1) φexp l - (Worlds.Gens.mkG L F w).value (T + P) φexp l =
    (Worlds.Gens.mkG L F w).value (T + 1) φexp l - (Worlds.Gens.mkG L F w).value T φexp l
  rw [hstep, hstep]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show T + P + 1 = T + 1 + P by ring, hrep l hl s (T + 1) i (by omega)]

theorem thresholds_alternate :
    Better [(1, 1), (1, 1)] [(1, 0), (1, 2)] ∧ Better [(1, 4), (1, 4)] [(1, 3), (1, 5)] ∧
    ∀ t : ℚ, ¬ (short t [(1, 1), (1, 1)] < short t [(1, 0), (1, 2)] ∧
      short t [(1, 4), (1, 4)] < short t [(1, 3), (1, 5)]) := by
  refine ⟨by veil_decide, by veil_decide, fun t => ?_⟩
  simp only [short, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
  rintro ⟨h1, h2⟩
  rcases le_total t 3 with ht | ht
  · rw [max_eq_right (by linarith : t - 4 ≤ 0), max_eq_right (by linarith : t - 3 ≤ 0),
      max_eq_right (by linarith : t - 5 ≤ 0)] at h2
    exact lt_irrefl _ h2
  · rw [max_eq_left (by linarith : 0 ≤ t - 1), max_eq_left (by linarith : 0 ≤ t - 0),
      max_eq_left (by linarith : 0 ≤ t - 2)] at h1
    linarith

end Lex.RecurringMenus
