import Lex.ResiduesBar

namespace Lex.CGDerive

open Finset Filter

variable {W : World} {C : Contract W}

noncomputable def gap (C : Contract W) (S : Finset W.Being) (φ : ℝ → ℝ) (l l' : C.Law) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ S, C.prob s * C.chance b * (φ (C.welfare l s b) - φ (C.welfare l' s b))

theorem value_sub_eq_gap {l l' : C.Law} {S : Finset W.Being}
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) {T : ℕ} (hT : S.sup W.gen ≤ T) (φ : ℝ → ℝ) :
    C.value T φ l - C.value T φ l' = gap C S φ l l' := by
  rw [← AdmittedPriors.valueP_prob, AdmittedPriors.valueP_sub, gap]
  refine sum_congr rfl fun s _ => ?_
  refine (sum_subset (fun b hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT)) fun b _ hb => ?_).symm
  rw [hS s b hb, sub_self, mul_zero]

theorem superior_iff_gap {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) :
    C.Superior l l' ↔ (∀ φ, Chooser φ → 0 ≤ gap C S φ l l') ∧ ∃ φ, Chooser φ ∧ 0 < gap C S φ l l' := by
  set N := S.sup W.gen
  have hN : ∀ T, N ≤ T → ∀ φ, C.value T φ l - C.value T φ l' = gap C S φ l l' :=
    fun T hT φ => value_sub_eq_gap hS hT φ
  constructor
  · rintro ⟨hp, φ₀, hφ₀, hs⟩
    refine ⟨fun φ hφ => ?_, φ₀, hφ₀, ?_⟩
    · obtain ⟨T, hT⟩ := (hp.and (eventually_ge_atTop N)).exists
      have := hN T hT.2 φ
      linarith [hT.1 φ hφ]
    · obtain ⟨T, hT⟩ := (hs.and (eventually_ge_atTop N)).exists
      have := hN T hT.2 φ₀
      linarith [hT.1]
  · rintro ⟨hw, φ₀, hφ₀, hs⟩
    refine ⟨Contract.Prefers.of_ge N fun T hT φ hφ => ?_, φ₀, hφ₀,
      (eventually_ge_atTop N).mono fun T hT => ?_⟩
    · have := hN T hT φ; linarith [hw φ hφ]
    · have := hN T hT φ₀; linarith

open Classical in

theorem cg_iff_horizon_standing (C : Contract W) :
    Contract.CopiesShareGen W ↔
      ∀ T b, b ∈ W.upto T →
        ∑ b' ∈ (W.upto T).filter (fun b' => W.lineage b' = W.lineage b), C.chance b' = C.standing (W.lineage b) := by
  constructor
  · intro hG T b hb
    have e : (W.upto T).filter (fun b' => W.lineage b' = W.lineage b) =
        (W.finite_lineage (W.lineage b)).toFinset := by
      ext b'
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      exact ⟨fun h => h.2, fun h => ⟨Contract.upto_closed hG T b hb b' h, h⟩⟩
    rw [e]
    exact C.standing_split _
  · intro h

    have key : ∀ b b', W.lineage b = W.lineage b' → W.gen b < W.gen b' → False := by
      intro b b' hbb' hlt
      have hb : b ∈ W.upto (W.gen b) := W.mem_upto.2 le_rfl
      have hb' : b' ∉ W.upto (W.gen b) := by rw [W.mem_upto]; omega
      have hsub : (W.upto (W.gen b)).filter (fun x => W.lineage x = W.lineage b) ⊆
          (W.finite_lineage (W.lineage b)).toFinset := by
        intro x hx
        rw [Finset.mem_filter] at hx
        simpa [Set.Finite.mem_toFinset] using hx.2
      have hin : b' ∈ (W.finite_lineage (W.lineage b)).toFinset := by
        simpa [Set.Finite.mem_toFinset] using hbb'.symm
      have hnot : b' ∉ (W.upto (W.gen b)).filter (fun x => W.lineage x = W.lineage b) := fun hx =>
        hb' (Finset.mem_filter.1 hx).1
      have hlt' := Finset.sum_lt_sum_of_subset hsub hin hnot (C.chance_pos b') fun j _ _ => (C.chance_pos j).le
      rw [h _ b hb, C.standing_split] at hlt'
      exact lt_irrefl _ hlt'
    intro b b' hbb'
    rcases lt_trichotomy (W.gen b) (W.gen b') with hlt | heq | hgt
    · exact (key b b' hbb' hlt).elim
    · exact heq
    · exact (key b' b hbb'.symm hgt).elim

end Lex.CGDerive
