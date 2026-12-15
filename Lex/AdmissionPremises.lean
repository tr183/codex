import Lex.Admission

open Finset Set

namespace AdmissionPremises

open Lex ModelCertify Admission

theorem affineLot_dom {k : ℕ} {p xa ya xb yb : Fin k → ℝ} {θ : ℝ} (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i, xb i + yb i * θ ≤ xa i + ya i * θ) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    affineLot p xb yb θ φ ≤ affineLot p xa ya θ φ :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hφ.1 (h i)) (hp i)

theorem contraction2 {φ : ℝ → ℝ} (hφ : Chooser φ) {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hsum : a + d = b + c) : φ a + φ d ≤ φ b + φ c :=
  Chooser.two_point_spread hφ hab (hab.trans hbc) hsum.le

noncomputable def speechFree : ℝ → (ℝ → ℝ) → ℝ := affineLot ![2/5, 2/5, 1/5] ![3/2, 0, 0] ![0, 0, -1]

noncomputable def speechCourt : ℝ → (ℝ → ℝ) → ℝ := affineLot ![2/5, 2/5, 1/5] ![1, 0, 0] ![0, 0, 0]

theorem speech_point : Beats {0} speechFree speechCourt := by
  refine ⟨fun θ hθ φ hφ => ?_, 0, rfl, id, chooser_id, ?_⟩
  · rw [mem_singleton_iff] at hθ; subst hθ
    exact affineLot_dom (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) hφ
  · simp [speechFree, speechCourt, affineLot, Fin.sum_univ_three]; norm_num

theorem speech_split : Split (Icc 0 (1/2)) speechFree speechCourt :=
  point_beats_range_split (θ₁ := 1/2) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ speech_point (chooser_min 0)
    (by simp [speechFree, speechCourt, affineLot, Fin.sum_univ_three]; norm_num)

noncomputable def taxLF : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![1, 2] ![0, 0]

noncomputable def taxR : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![5/4, 7/4] ![-1/5, -1/5]

theorem tax_point : Beats {0} taxR taxLF := by
  refine ⟨fun θ hθ φ hφ => ?_, 0, rfl, fun x => min x (5/4), chooser_min _, ?_⟩
  · rw [mem_singleton_iff] at hθ; subst hθ
    have := contraction2 hφ (a := 1) (b := 5/4) (c := 7/4) (d := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    simp only [taxR, taxLF, affineLot, Fin.sum_univ_two]
    simp; norm_num; linarith
  · simp [taxR, taxLF, affineLot, Fin.sum_univ_two]; norm_num

theorem tax_split : Split (Icc 0 1) taxR taxLF :=
  point_beats_range_split (θ₁ := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ tax_point chooser_id
    (by simp [taxR, taxLF, affineLot, Fin.sum_univ_two]; norm_num)

theorem tax_cautious_one : taxLF 1 (fun x => min x (21/20)) < taxR 1 (fun x => min x (21/20)) := by
  simp [taxR, taxLF, affineLot, Fin.sum_univ_two]; norm_num

noncomputable def topZero : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/10, 9/10] ![3, 1] ![0, 0]

noncomputable def topPeak : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/10, 9/10] ![29/10, 1] ![-1/2, 1/20]

theorem top_point : Beats {0} topZero topPeak := by
  refine ⟨fun θ hθ φ hφ => ?_, 0, rfl, id, chooser_id, ?_⟩
  · rw [mem_singleton_iff] at hθ; subst hθ
    exact affineLot_dom (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) hφ
  · simp [topZero, topPeak, affineLot, Fin.sum_univ_two]; norm_num

theorem top_split : Split (Icc 0 1) topZero topPeak :=
  point_beats_range_split (θ₁ := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ top_point (chooser_min (21/20))
    (by simp [topZero, topPeak, affineLot, Fin.sum_univ_two]; norm_num)

noncomputable def atPeak : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/10, 9/10] ![12/5, 21/20] ![0, 0]

noncomputable def abovePeak : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/10, 9/10] ![23/10, 26/25] ![-1/10, -1/50]

theorem peak_survives : Beats (Icc (3/25) (2/5)) atPeak abovePeak := by
  refine ⟨weakOn_Icc_of_corners (by norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num), 3/25, ⟨le_rfl, by norm_num⟩,
    id, chooser_id, ?_⟩
  simp [atPeak, abovePeak, affineLot, Fin.sum_univ_two]; norm_num

noncomputable def uniformRates : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![1, 2] ![0, 0]

noncomputable def goodTax : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![19/20, 39/20] ![1/5, -3/25]

theorem goods_point : Beats {0} uniformRates goodTax := by
  refine ⟨fun θ hθ φ hφ => ?_, 0, rfl, id, chooser_id, ?_⟩
  · rw [mem_singleton_iff] at hθ; subst hθ
    exact affineLot_dom (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) hφ
  · simp [uniformRates, goodTax, affineLot, Fin.sum_univ_two]; norm_num

theorem goods_split : Split (Icc 0 1) uniformRates goodTax :=
  point_beats_range_split (θ₁ := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ goods_point (chooser_min (23/20))
    (by simp [uniformRates, goodTax, affineLot, Fin.sum_univ_two]; norm_num)

noncomputable def noLiab : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![0, 2] ![1, 0]

noncomputable def liab : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![-1, 10] ![1, 0]

theorem torts_point : Beats {12} liab noLiab := by
  refine ⟨fun θ hθ φ hφ => ?_, 12, rfl, id, chooser_id, ?_⟩
  · rw [mem_singleton_iff] at hθ; subst hθ
    have h1 := contraction2 hφ (a := 2) (b := 3) (c := 11) (d := 12) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have h2 : φ 3 ≤ φ 10 := hφ.1 (by norm_num)
    simp only [liab, noLiab, affineLot, Fin.sum_univ_two]
    norm_num
    linarith
  · simp [liab, noLiab, affineLot, Fin.sum_univ_two]; norm_num

theorem torts_split : Split (Icc 0 12) liab noLiab :=
  point_beats_range_split (θ₁ := 0) ⟨by norm_num, by norm_num⟩ ⟨le_rfl, by norm_num⟩ torts_point (chooser_min 0)
    (by simp [liab, noLiab, affineLot, Fin.sum_univ_two])

noncomputable def noGov : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![10, 4] ![-2, 2]

noncomputable def gov : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![11, 4] ![0, 0]

theorem agency_point : Beats {0} gov noGov := by
  refine ⟨fun θ hθ φ hφ => ?_, 0, rfl, id, chooser_id, ?_⟩
  · rw [mem_singleton_iff] at hθ; subst hθ
    exact affineLot_dom (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) hφ
  · simp [gov, noGov, affineLot, Fin.sum_univ_two]; norm_num

theorem agency_split : Split (Icc 0 1) gov noGov :=
  point_beats_range_split (θ₁ := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ agency_point (chooser_min 6)
    (by simp [gov, noGov, affineLot, Fin.sum_univ_two]; norm_num)

noncomputable def central : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![0, 0] ![0, 0]

noncomputable def local' : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![0, 0] ![1, 1]

theorem devolution_survives : Beats (Icc 0 1) local' central :=
  ⟨weakOn_Icc_of_corners zero_le_one (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num), 1, ⟨zero_le_one, le_rfl⟩,
    id, chooser_id, by simp [local', central, affineLot, Fin.sum_univ_two]⟩

theorem devolution_tie (φ : ℝ → ℝ) : local' 0 φ = central 0 φ := by
  simp [local', central, affineLot]

noncomputable def liability : ℝ → (ℝ → ℝ) → ℝ := lossLaw (aff 0 1) 1 1

noncomputable def control : ℝ → (ℝ → ℝ) → ℝ := lossLaw (aff 1 0) (3/5) 1

theorem future_point : Beats {1} control liability := by
  refine ⟨fun θ hθ φ hφ => ?_, 1, rfl, id, chooser_id, ?_⟩
  · rw [mem_singleton_iff] at hθ; subst hθ
    have := (every_le_iff (a := 1) (b := 1) (c := 3/5) (H := 1) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2 (Or.inr ⟨by norm_num, by norm_num⟩) φ hφ
    simp only [control, liability, lossLaw, aff]; norm_num; linarith
  · simp [control, liability, lossLaw, aff, drop_id]; norm_num

theorem future_split : Split (Icc (1/2) 1) control liability :=
  point_beats_range_split (θ₁ := 1/2) ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩ future_point chooser_id
    (by simp [control, liability, lossLaw, aff, drop_id]; norm_num)

noncomputable def ban : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![0, -1] ![0, 0]

noncomputable def permit : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![-2, -1] ![0, 1]

theorem torture_policy_survives : Beats (Icc (-1/2) (3/2)) ban permit := by
  refine ⟨fun θ hθ φ hφ => ?_, -1/2, ⟨le_rfl, by norm_num⟩, id, chooser_id, ?_⟩
  · have h1 := contraction2 hφ (a := -2) (b := -1) (c := -1/2) (d := 1/2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have h2 : φ (-1 + θ) ≤ φ (1/2) := hφ.1 (by linarith [hθ.2])
    have h3 : φ (-1/2) ≤ φ 0 := hφ.1 (by norm_num)
    simp only [ban, permit, affineLot, Fin.sum_univ_two]
    norm_num
    nlinarith
  · simp [ban, permit, affineLot, Fin.sum_univ_two]; norm_num

theorem torture_state_split : Split (Icc (-1/2) 3) ban permit := by
  have hpt : Beats {0} ban permit := by
    refine ⟨fun θ hθ φ hφ => ?_, 0, rfl, id, chooser_id, ?_⟩
    · rw [mem_singleton_iff] at hθ; subst hθ
      exact affineLot_dom (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) hφ
    · simp [ban, permit, affineLot, Fin.sum_univ_two]
  exact point_beats_range_split (θ₁ := 3) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ hpt chooser_id
    (by simp [ban, permit, affineLot, Fin.sum_univ_two]; norm_num)

theorem torture_state_cautious : permit 3 (fun x => min x (-1)) < ban 3 (fun x => min x (-1)) := by
  simp [ban, permit, affineLot, Fin.sum_univ_two]; norm_num

noncomputable def guaranteeOnly : ℝ → (ℝ → ℝ) → ℝ := lossLaw (aff 0 1) 1 0

noncomputable def capital : ℝ → (ℝ → ℝ) → ℝ := lossLaw (aff 1 0) (1/10) 0

theorem capital_point : Beats {1} capital guaranteeOnly := by
  refine ⟨fun θ hθ φ hφ => ?_, 1, rfl, id, chooser_id, ?_⟩
  · rw [mem_singleton_iff] at hθ; subst hθ
    have := (every_le_iff (a := 1) (b := 1) (c := 1/10) (H := 1) 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2 (Or.inr ⟨by norm_num, by norm_num⟩) φ hφ
    simp only [capital, guaranteeOnly, lossLaw, aff]; norm_num; linarith
  · simp [capital, guaranteeOnly, lossLaw, aff, drop_id]; norm_num

theorem capital_split : Split (Icc 0 1) capital guaranteeOnly :=
  point_beats_range_split (θ₁ := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ capital_point chooser_id
    (by simp [capital, guaranteeOnly, lossLaw, aff, drop_id])

noncomputable def noRight : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![1, 0] ![-1, 0]

noncomputable def term : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![3/5, 0] ![0, 0]

theorem ip_point : Beats {1} term noRight := by
  refine ⟨fun θ hθ φ hφ => ?_, 1, rfl, id, chooser_id, ?_⟩
  · rw [mem_singleton_iff] at hθ; subst hθ
    exact affineLot_dom (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) hφ
  · simp [term, noRight, affineLot, Fin.sum_univ_two]

theorem ip_split : Split (Icc 0 1) term noRight :=
  point_beats_range_split (θ₁ := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ ip_point chooser_id
    (by simp [term, noRight, affineLot, Fin.sum_univ_two]; norm_num)

end AdmissionPremises
