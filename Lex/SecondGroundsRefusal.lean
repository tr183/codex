import Lex.Axioms

open Finset Filter

namespace Lex.SecondGroundsRefusal

open Contract

variable {W : World} {C : Contract W}

theorem wfs_of_free {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law}
    (h : ∀ b x, C.free l b x) : WeighedFreedomStrict C compt lift l :=
  fun b x hx => absurd (h b x) hx

theorem wfs_iff {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law}
    {w₀ : C.State → W.Being → ℝ} (hex : ∃ b x, ¬ C.free l b x ∧ lift l b x ∈ C.feasible)
    (hj : ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible → judged C compt l (lift l b x) b = w₀) :
    WeighedFreedomStrict C compt lift l ↔ ∀ᶠ T in atTop, valueP C T id w₀ < C.value T id l := by
  constructor
  · intro h
    obtain ⟨b, x, hnf, hfe⟩ := hex
    have := h b x hnf hfe
    rwa [hj b x hnf hfe] at this
  · intro h b x hnf hfe
    rw [hj b x hnf hfe]
    exact h

open Classical in

theorem judged_eq_of_own {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being}
    (hown : ∀ s, C.welfare l s b ≤ C.welfare l' s b) : judged C compt l l' b = C.welfare l' := by
  funext s c
  unfold judged
  split_ifs with h
  · rw [h.1]; exact max_eq_left (hown s)
  · rfl

theorem filterOr_pair {a c : C.Law} (hac : a ≠ c) (P : C.Law → Prop) :
    (P a ∧ ¬ P c → filterOr C {a, c} P = {a}) ∧ (¬ P a ∧ P c → filterOr C {a, c} P = {c}) ∧
      (¬ P a ∧ ¬ P c → filterOr C {a, c} P = {a, c}) := by
  refine ⟨fun ⟨ha, hc⟩ => ?_, fun ⟨ha, hc⟩ => ?_, fun ⟨ha, hc⟩ => ?_⟩
  · ext l
    simp only [filterOr, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hl, hP | hall⟩
      · rcases hl with h | h
        · exact h
        · exact absurd (h ▸ hP) hc
      · exact absurd ha (hall a (Or.inl rfl))
    · rintro rfl; exact ⟨Or.inl rfl, Or.inl ha⟩
  · ext l
    simp only [filterOr, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hl, hP | hall⟩
      · rcases hl with h | h
        · exact absurd (h ▸ hP) ha
        · exact h
      · exact absurd hc (hall c (Or.inr rfl))
    · rintro rfl; exact ⟨Or.inr rfl, Or.inl hc⟩
  · ext l
    simp only [filterOr, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, -⟩; exact h
    · intro h
      refine ⟨h, Or.inr fun l' hl' => ?_⟩
      rcases hl' with rfl | rfl
      · exact ha
      · exact hc

theorem refusal_step2 (σ Δ D r : ℝ) (hr : 0 ≤ r) :
    (D < Δ ↔ (σ < σ + Δ - D ∧ ¬ σ + Δ - D < σ - r)) ∧
      (Δ + r < D ↔ (¬ σ < σ + Δ - D ∧ σ + Δ - D < σ - r)) ∧
      (Δ ≤ D ∧ D ≤ Δ + r ↔ (¬ σ < σ + Δ - D ∧ ¬ σ + Δ - D < σ - r)) := by
  refine ⟨⟨fun h => ⟨by linarith, by intro h'; linarith⟩, fun h => by linarith [h.1]⟩,
    ⟨fun h => ⟨by intro h'; linarith, by linarith⟩, fun h => by linarith [h.2]⟩,
    ⟨fun h => ⟨by intro h'; linarith [h.1], by intro h'; linarith [h.2]⟩, fun h => ⟨?_, ?_⟩⟩⟩
  · by_contra hc; push Not at hc; exact h.1 (by linarith)
  · by_contra hc; push Not at hc; exact h.2 (by linarith)

theorem band_tie (Δ D : ℝ) : (Δ ≤ D ∧ D ≤ Δ + 0) ↔ D = Δ := by
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · rintro rfl; exact ⟨le_rfl, by linarith⟩

end Lex.SecondGroundsRefusal
