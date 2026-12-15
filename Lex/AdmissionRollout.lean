import Lex.AdmissionPremises

open Finset Set

namespace AdmissionRollout

open Lex ModelCertify Admission AdmissionPremises

noncomputable def speechSanction : ℝ → (ℝ → ℝ) → ℝ := affineLot ![2/5, 2/5, 1/5] ![-1/2, 0, 0] ![0, 0, 0]

theorem directHarm_split :
    Split (Icc 0 (1/2)) speechFree speechCourt ∧ Beats (Icc 0 (1/2)) speechFree speechSanction := by
  refine ⟨speech_split, fun θ hθ φ hφ => ?_, 0, ⟨le_rfl, by norm_num⟩, id, chooser_id, ?_⟩
  · have h1 : φ (-1/2) ≤ φ (-θ) := hφ.1 (by linarith [hθ.2])
    have h2 : φ (-θ) ≤ φ 0 := hφ.1 (by linarith [hθ.1])
    have h3 : φ 0 ≤ φ (3/2) := hφ.1 (by norm_num)
    have h4 : φ (-1/2) ≤ φ 0 := hφ.1 (by norm_num)
    simp only [speechFree, speechSanction, affineLot, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
    linarith
  · simp [speechFree, speechSanction, affineLot, Fin.sum_univ_three]; norm_num

noncomputable def privControl : ℝ → (ℝ → ℝ) → ℝ :=
  affineLot ![1/5, 1/5, 2/5, 1/5] ![1, 1, 0, 0] ![0, 0, 0, -1]

noncomputable def privExpose (H : ℝ) : ℝ → (ℝ → ℝ) → ℝ :=
  affineLot ![1/5, 1/5, 2/5, 1/5] ![1, 1 - H, 0, 0] ![0, 0, 0, 0]

theorem directHarmPrivacy_split :
    Split (Icc 0 (1/2)) privControl (privExpose 1) ∧ Beats (Icc 0 (1/2)) privControl (privExpose (3/2)) := by
  refine ⟨?_, ?_⟩
  · have hpt : Beats {0} privControl (privExpose 1) := by
      refine ⟨fun θ hθ φ hφ => ?_, 0, rfl, id, chooser_id, ?_⟩
      · rw [mem_singleton_iff] at hθ; subst hθ
        exact affineLot_dom (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) hφ
      · simp [privControl, privExpose, affineLot, Fin.sum_univ_four]
    exact point_beats_range_split (θ₁ := 1/2) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ hpt (chooser_min 0)
      (by simp [privControl, privExpose, affineLot, Fin.sum_univ_four])
  · refine ⟨fun θ hθ φ hφ => ?_, 0, ⟨le_rfl, by norm_num⟩, id, chooser_id, ?_⟩
    · have h1 : φ (-1/2) ≤ φ (-θ) := hφ.1 (by linarith [hθ.2])
      have h2 : φ (-θ) ≤ φ 0 := hφ.1 (by linarith [hθ.1])
      have h3 : φ 0 ≤ φ 1 := hφ.1 (by norm_num)
      simp only [privControl, privExpose, affineLot, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      norm_num
      linarith
    · simp [privControl, privExpose, affineLot, Fin.sum_univ_four]

noncomputable def guardCheck : ℝ → (ℝ → ℝ) → ℝ := lossLaw (aff (1/50) 1) 4 0

noncomputable def guardNone : ℝ → (ℝ → ℝ) → ℝ := lossLaw (aff (1/10) 0) 10 0

theorem guardian_survives : Beats (Icc 0 (1/5)) guardCheck guardNone := by
  refine ⟨(range_every_iff (by norm_num) (fun θ hθ => by simp only [aff]; linarith [hθ.1])
    (fun θ _ => by simp only [aff]; norm_num) (by norm_num) (by norm_num)).2
      ⟨by norm_num, by simp only [aff]; norm_num, by simp only [aff]; norm_num⟩,
    0, ⟨le_rfl, by norm_num⟩, id, chooser_id, util_lt (by simp only [aff]; norm_num)⟩

noncomputable def exitAllowed : ℝ → (ℝ → ℝ) → ℝ := lossLaw (aff 0 (7/10)) 1 (-1)

noncomputable def exitBarred : ℝ → (ℝ → ℝ) → ℝ := lossLaw (aff (3/10) 0) 3 (-1)

theorem exitcap_survives : Beats (Icc (1/10) 1) exitAllowed exitBarred := by
  refine ⟨(range_every_iff (by norm_num) (fun θ hθ => by simp only [aff]; linarith [hθ.1])
    (fun θ _ => by simp only [aff]; norm_num) (by norm_num) (by norm_num)).2
      ⟨by norm_num, by simp only [aff]; norm_num, by simp only [aff]; norm_num⟩,
    1, ⟨by norm_num, le_rfl⟩, id, chooser_id, util_lt (by simp only [aff]; norm_num)⟩

noncomputable def lift : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/4, 1/4, 1/2] ![1, 0, 0] ![0, -1, 0]

noncomputable def curtail : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/4, 1/4, 1/2] ![0, 0, 0] ![0, 0, 0]

noncomputable def commit : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/4, 1/4, 1/2] ![1, 0, 0] ![0, 0, 0]

theorem temptation_split : Split (Icc 0 (1/2)) lift curtail := by
  have hpt : Beats {0} lift curtail := by
    refine ⟨fun θ hθ φ hφ => ?_, 0, rfl, id, chooser_id, ?_⟩
    · rw [mem_singleton_iff] at hθ; subst hθ
      exact affineLot_dom (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) hφ
    · simp [lift, curtail, affineLot, Fin.sum_univ_three]
  exact point_beats_range_split (θ₁ := 1/2) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ hpt (chooser_min 0)
    (by simp [lift, curtail, affineLot, Fin.sum_univ_three])

theorem commitment_beats : Beats (Icc 0 (1/2)) commit lift :=
  ⟨weakOn_Icc_of_corners (by norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num),
    1/2, ⟨by norm_num, le_rfl⟩, id, chooser_id, by simp [commit, lift, affineLot, Fin.sum_univ_three]⟩

noncomputable def conductRule : ℝ → (ℝ → ℝ) → ℝ :=
  affineLot ![7/20, 3/20, 7/20, 3/20] ![0, -1, 0, 0] ![0, 0, 0, -4]

noncomputable def forfeit : ℝ → (ℝ → ℝ) → ℝ :=
  affineLot ![7/20, 3/20, 7/20, 3/20] ![-1, -1, 0, 0] ![0, 0, 0, 0]

theorem conduct_split : Split (Icc 0 (1/2)) conductRule forfeit := by
  have hpt : Beats {0} conductRule forfeit := by
    refine ⟨fun θ hθ φ hφ => ?_, 0, rfl, id, chooser_id, ?_⟩
    · rw [mem_singleton_iff] at hθ; subst hθ
      exact affineLot_dom (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) hφ
    · simp [conductRule, forfeit, affineLot, Fin.sum_univ_four]
  exact point_beats_range_split (θ₁ := 1/2) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ hpt (chooser_min (-1))
    (by simp [conductRule, forfeit, affineLot, Fin.sum_univ_four]; norm_num)

noncomputable def rateNonneg : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![1, 2] ![0, 0]

noncomputable def rateNeg : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![19/20, 39/20] ![0, 3/20]

theorem screening_point : Beats {0} rateNonneg rateNeg := by
  refine ⟨fun θ hθ φ hφ => ?_, 0, rfl, id, chooser_id, ?_⟩
  · rw [mem_singleton_iff] at hθ; subst hθ
    exact affineLot_dom (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) hφ
  · simp [rateNonneg, rateNeg, affineLot, Fin.sum_univ_two]; norm_num

theorem screening_split : Split (Icc 0 1) rateNonneg rateNeg :=
  point_beats_range_split (θ₁ := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ screening_point chooser_id
    (by simp [rateNonneg, rateNeg, affineLot, Fin.sum_univ_two]; norm_num)

theorem screening_cautious_one : rateNeg 1 (fun x => min x 1) < rateNonneg 1 (fun x => min x 1) := by
  simp [rateNonneg, rateNeg, affineLot, Fin.sum_univ_two]; norm_num

noncomputable def heirsFull : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![6/5, 6/5] ![-2/5, -2/5]

noncomputable def heirsSplit : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![6/5, 6/5] ![-1/10, -1/10]

theorem heirs_survives : Beats (Icc 0 (1/2)) heirsSplit heirsFull :=
  ⟨weakOn_Icc_of_corners (by norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num),
    1/2, ⟨by norm_num, le_rfl⟩, id, chooser_id, by simp [heirsSplit, heirsFull, affineLot, Fin.sum_univ_two]; norm_num⟩

theorem torts_grave_survives : Beats (Icc 3 12) liab noLiab := by
  refine ⟨fun θ hθ φ hφ => ?_, 12, ⟨by norm_num, le_rfl⟩, id, chooser_id, ?_⟩
  · have hc : φ 2 + φ θ ≤ φ 3 + φ (θ - 1) := by
      rcases le_total θ 4 with h | h
      · have := contraction2 hφ (a := 2) (b := θ - 1) (c := 3) (d := θ) (by linarith [hθ.1]) (by linarith)
          (by linarith [hθ.1]) (by ring)
        linarith
      · exact contraction2 hφ (a := 2) (b := 3) (c := θ - 1) (d := θ) (by norm_num) (by linarith) (by linarith)
          (by ring)
    have h2 : φ 3 ≤ φ 10 := hφ.1 (by norm_num)
    simp only [liab, noLiab, affineLot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have e1 : (-1:ℝ) + 1 * θ = θ - 1 := by ring
    have e2 : (0:ℝ) + 1 * θ = θ := by ring
    have e3 : (10:ℝ) + 0 * θ = 10 := by ring
    have e4 : (2:ℝ) + 0 * θ = 2 := by ring
    rw [e1, e2, e3, e4]
    linarith
  · simp [liab, noLiab, affineLot, Fin.sum_univ_two]; norm_num

noncomputable def shield : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![-2, 4] ![1, 0]

noncomputable def pierce : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![-8, 10] ![1, 0]

theorem piercing_split : Split (Icc 10 18) pierce shield :=
  split_of_opposed ⟨10, ⟨le_rfl, by norm_num⟩, fun x => min x 4, chooser_min 4,
      by simp [pierce, shield, affineLot, Fin.sum_univ_two]; norm_num⟩
    ⟨18, ⟨by norm_num, le_rfl⟩, fun x => min x 10, chooser_min 10,
      by simp [pierce, shield, affineLot, Fin.sum_univ_two]; norm_num⟩

noncomputable def exhaust : ℝ → (ℝ → ℝ) → ℝ := fun θ φ => (1 - θ) * φ 2 + θ * φ (-1)

noncomputable def direct : ℝ → (ℝ → ℝ) → ℝ := fun _ φ => φ 0

theorem exhaustion_split : Split (Icc (1/2) 1) exhaust direct :=
  split_of_opposed ⟨1, ⟨by norm_num, le_rfl⟩, id, chooser_id, by simp [exhaust, direct]⟩
    ⟨1/2, ⟨le_rfl, by norm_num⟩, id, chooser_id, by simp [exhaust, direct]; norm_num⟩

noncomputable def unenfT : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![0, 0] ![3/2, -1/2]

noncomputable def enfT : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![1/2, 1/2] ![0, 0]

theorem unenforced_survives : Beats (Icc 0 (1/2)) enfT unenfT := by
  refine ⟨fun θ hθ φ hφ => ?_, 0, ⟨le_rfl, by norm_num⟩, id, chooser_id, ?_⟩
  · have h1 := contraction2 hφ (a := -(θ/2)) (b := θ/2) (c := θ/2) (d := 3*θ/2) (by linarith [hθ.1]) le_rfl
      (by linarith [hθ.1]) (by ring)
    have h2 : φ (θ/2) ≤ φ (1/2) := hφ.1 (by linarith [hθ.2])
    simp only [enfT, unenfT, affineLot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have e1 : (0:ℝ) + 3/2 * θ = 3*θ/2 := by ring
    have e2 : (0:ℝ) + -1/2 * θ = -(θ/2) := by ring
    have e3 : (1/2:ℝ) + 0 * θ = 1/2 := by ring
    rw [e1, e2, e3]
    linarith
  · simp [enfT, unenfT, affineLot, Fin.sum_univ_two]

theorem climate_survives : Beats (Icc 0 (1/2)) enfT unenfT := unenforced_survives

noncomputable def secNone : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![0, -2] ![0, 0]

noncomputable def secArr : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![-1/2, -1/2] ![0, -1]

theorem security_survives : Beats (Icc 0 1) secArr secNone := by
  refine ⟨fun θ hθ φ hφ => ?_, 0, ⟨le_rfl, zero_le_one⟩, id, chooser_id, ?_⟩
  · have h1 := contraction2 hφ (a := -2) (b := -3/2) (c := -1/2) (d := 0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h2 : φ (-3/2) ≤ φ (-1/2 + -1 * θ) := hφ.1 (by linarith [hθ.2])
    simp only [secArr, secNone, affineLot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have e1 : (-1/2:ℝ) + 0 * θ = -1/2 := by ring
    have e2 : (0:ℝ) + 0 * θ = 0 := by ring
    have e3 : (-2:ℝ) + 0 * θ = -2 := by ring
    rw [e1, e2, e3]
    linarith
  · simp [secArr, secNone, affineLot, Fin.sum_univ_two]; norm_num

noncomputable def lifeR : ℝ → (ℝ → ℝ) → ℝ := fun _ φ => (1/3) * φ 3 + (2/3) * φ (-1)

noncomputable def electR : ℝ → (ℝ → ℝ) → ℝ := fun Δ φ =>
  if 1/2 < Δ then (1/3) * ((1 + Δ)/2 * φ 2 + (1 - Δ)/2 * φ 0) + (2/3) * φ 0
  else (1/3) * ((1 - Δ)/2 * φ 3 + (1 + Δ)/2 * φ 1) + (2/3) * φ (-1)

theorem retention_split : Split (Icc (1/4) 1) electR lifeR := by
  have hpt : Beats {1} electR lifeR := by
    refine ⟨fun θ hθ φ hφ => ?_, 1, rfl, id, chooser_id, ?_⟩
    · rw [mem_singleton_iff] at hθ; subst hθ
      have h1 := contraction2 hφ (a := -1) (b := 0) (c := 2) (d := 3) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
      have h2 : φ (-1) ≤ φ 0 := hφ.1 (by norm_num)
      simp only [electR, lifeR]
      norm_num
      linarith
    · simp [electR, lifeR]; norm_num
  exact point_beats_range_split (θ₁ := 1/4) ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩ hpt chooser_id
    (by simp [electR, lifeR]; norm_num)

noncomputable def recallR : ℝ → (ℝ → ℝ) → ℝ := fun _ φ => (1/3) * φ (-1) + (2/3) * φ 0

noncomputable def keepR : ℝ → (ℝ → ℝ) → ℝ := fun θ φ => (1/3) * φ 0 + (2/3) * ((1 - θ) * φ (-3) + θ * φ 0)

theorem removal_split : Split (Icc 0 (9/10)) recallR keepR := by
  have hpt : Beats {0} recallR keepR := by
    refine ⟨fun θ hθ φ hφ => ?_, 0, rfl, id, chooser_id, ?_⟩
    · rw [mem_singleton_iff] at hθ; subst hθ
      have h1 : φ (-3) ≤ φ (-1) := hφ.1 (by norm_num)
      have h2 : φ (-3) ≤ φ 0 := hφ.1 (by norm_num)
      simp only [recallR, keepR]
      norm_num
      linarith
    · simp [recallR, keepR]; norm_num
  exact point_beats_range_split (θ₁ := 9/10) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ hpt chooser_id
    (by simp [recallR, keepR]; norm_num)

theorem removal_cautious : keepR (9/10) (fun x => min x (-1)) < recallR (9/10) (fun x => min x (-1)) := by
  simp [recallR, keepR]; norm_num

noncomputable def discretion : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![0, 0] ![-1, -1]

noncomputable def bound : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![0, 0] ![0, 0]

theorem monetary_survives : Beats (Icc 0 1) bound discretion :=
  ⟨weakOn_Icc_of_corners zero_le_one (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num),
    1, ⟨zero_le_one, le_rfl⟩, id, chooser_id, by simp [bound, discretion, affineLot, Fin.sum_univ_two]⟩

theorem runs_survives : Beats (Icc 0 1) (lossLaw (aff (1/2) 0) 0 0) (lossLaw (aff 0 1) 1 0) :=
  ⟨(range_every_iff zero_le_one (fun θ _ => by simp only [aff]; norm_num)
    (fun θ hθ => by simp only [aff]; linarith [hθ.1]) le_rfl zero_le_one).2
      ⟨zero_le_one, by simp only [aff]; norm_num, by simp only [aff]; norm_num⟩,
    1, ⟨zero_le_one, le_rfl⟩, id, chooser_id, util_lt (by simp only [aff]; norm_num)⟩

noncomputable def unsupervised : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/4, 1/4] ![-3, -3, 0] ![0, 0, 0]

noncomputable def supervised : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/4, 1/4] ![-4, -4, -1] ![6, 0, 0]

theorem supervision_split : Split (Icc 0 (1/2)) supervised unsupervised := by
  have hpt : Beats {0} unsupervised supervised := by
    refine ⟨fun θ hθ φ hφ => ?_, 0, rfl, id, chooser_id, ?_⟩
    · rw [mem_singleton_iff] at hθ; subst hθ
      exact affineLot_dom (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) hφ
    · simp [unsupervised, supervised, affineLot, Fin.sum_univ_three]; norm_num
  have h := point_beats_range_split (A := Icc 0 (1/2)) (θ₀ := 0) (θ₁ := 1/2) ⟨le_rfl, by norm_num⟩
    ⟨by norm_num, le_rfl⟩ hpt chooser_id (by simp [unsupervised, supervised, affineLot, Fin.sum_univ_three]; norm_num)
  exact ⟨h.2, h.1⟩

theorem supervision_open_high :
    supervised (1/2) (fun x => min x (-3)) < unsupervised (1/2) (fun x => min x (-3)) := by
  simp [unsupervised, supervised, affineLot, Fin.sum_univ_three]; norm_num

noncomputable def unlimited : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/10, 9/10] ![-1, 0] ![-3, 0]

noncomputable def limit : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/10, 9/10] ![-21/20, -1/20] ![0, 0]

theorem chain_high : Beats {1} limit unlimited := by
  refine ⟨fun θ hθ φ hφ => ?_, 1, rfl, id, chooser_id, ?_⟩
  · rw [mem_singleton_iff] at hθ; subst hθ
    have h1 := Chooser.chord hφ (u := -4) (t := -21/20) (v := 0) (by norm_num) (by norm_num)
    have h2 := Chooser.chord hφ (u := -4) (t := -1/20) (v := 0) (by norm_num) (by norm_num)
    have h3 : φ (-4) ≤ φ 0 := hφ.1 (by norm_num)
    simp only [limit, unlimited, affineLot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    norm_num at h1 h2
    linarith
  · simp [limit, unlimited, affineLot, Fin.sum_univ_two]; norm_num

theorem chain_split : Split (Icc 0 1) limit unlimited := by
  have hpt : Beats {0} unlimited limit := by
    refine ⟨fun θ hθ φ hφ => ?_, 0, rfl, id, chooser_id, ?_⟩
    · rw [mem_singleton_iff] at hθ; subst hθ
      exact affineLot_dom (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) hφ
    · simp [unlimited, limit, affineLot, Fin.sum_univ_two]; norm_num
  have h := point_beats_range_split (A := Icc 0 1) (θ₀ := 0) (θ₁ := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hpt
    chooser_id (by simp [unlimited, limit, affineLot, Fin.sum_univ_two]; norm_num)
  exact ⟨h.2, h.1⟩

noncomputable def market : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![1, 2] ![0, 0]

noncomputable def ration : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/2, 1/2] ![9/10, 19/10] ![3/10, 1/5]

theorem market_split : Split (Icc 0 1) ration market :=
  split_of_opposed ⟨0, ⟨le_rfl, zero_le_one⟩, id, chooser_id,
      by simp [ration, market, affineLot, Fin.sum_univ_two]; norm_num⟩
    ⟨1, ⟨zero_le_one, le_rfl⟩, id, chooser_id, by simp [ration, market, affineLot, Fin.sum_univ_two]; norm_num⟩

noncomputable def comp : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/4, 3/4] ![9/40, 9/40] ![0, 0]

noncomputable def nocomp : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/4, 3/4] ![-1/2, 1/2] ![-1/5, -1/5]

theorem takings_split : Split (Icc 0 1) comp nocomp := by
  have hpt : Beats {1} comp nocomp := by
    refine ⟨fun θ hθ φ hφ => ?_, 1, rfl, id, chooser_id, ?_⟩
    · rw [mem_singleton_iff] at hθ; subst hθ
      have h1 := Chooser.jensen2 hφ (p := 1/4) (a := -7/10) (b := 3/10) (by norm_num) (by norm_num)
      have h2 : φ (1/4 * (-7/10) + (1 - 1/4) * (3/10)) ≤ φ (9/40) := hφ.1 (by norm_num)
      simp only [comp, nocomp, affineLot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      norm_num at h1 h2
      linarith
    · simp [comp, nocomp, affineLot, Fin.sum_univ_two]; norm_num
  exact point_beats_range_split (θ₁ := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ hpt chooser_id
    (by simp [comp, nocomp, affineLot, Fin.sum_univ_two]; norm_num)

theorem takings_cautious : nocomp 0 (fun x => min x (9/40)) < comp 0 (fun x => min x (9/40)) := by
  simp [comp, nocomp, affineLot, Fin.sum_univ_two]; norm_num

noncomputable def capLot (g w : ℝ) : ℝ → (ℝ → ℝ) → ℝ := fun θ φ =>
  (1/2) * ((3/5 + θ) * φ w + (2/5 - θ) * φ g) + (1/2) * ((3/5 - θ) * φ w + (2/5 + θ) * φ g)

theorem hazard_mean (g w θ : ℝ) (φ : ℝ → ℝ) : capLot g w θ φ = capLot g w 0 φ := by
  simp only [capLot]; ring

theorem hazard_survives : Beats (Icc 0 (2/5)) (capLot 1 (1/2)) (capLot (7/5) (1/5)) := by
  refine ⟨fun θ _ φ hφ => ?_, 0, ⟨le_rfl, by norm_num⟩, id, chooser_id, ?_⟩
  · rw [hazard_mean, hazard_mean 1]
    have h1 := Chooser.secant_le hφ (x₁ := 1/5) (y₁ := 1/2) (x₂ := 1) (y₂ := 7/5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h2 : φ (1/5) ≤ φ (1/2) := hφ.1 (by norm_num)
    simp only [capLot]
    norm_num at h1 ⊢
    linarith
  · simp [capLot]; norm_num

noncomputable def capM : ℝ → (ℝ → ℝ) → ℝ := lossLaw (aff 0 1) (1/2) 1

noncomputable def capX : ℝ → (ℝ → ℝ) → ℝ := lossLaw (aff 0 1) (6/5) (7/5)

theorem accumulates_split : Split (Icc (1/2) 1) capM capX := by
  have hpt : Beats {1} capM capX := by
    refine ⟨fun θ hθ φ hφ => ?_, 1, rfl, id, chooser_id, ?_⟩
    · rw [mem_singleton_iff] at hθ; subst hθ
      have h : φ (7/5 - 6/5) ≤ φ (1 - 1/2) := hφ.1 (by norm_num)
      simp only [capM, capX, lossLaw_eq, aff]
      norm_num at h ⊢
      linarith
    · simp [capM, capX, lossLaw_eq, aff]; norm_num
  exact point_beats_range_split (θ₀ := 1) (θ₁ := 1/2) ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩ hpt chooser_id
    (by simp [capM, capX, lossLaw_eq, aff]; norm_num)

noncomputable def keepEnv : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/11, 10/11] ![1, 1] ![0, 0]

noncomputable def runDown : ℝ → (ℝ → ℝ) → ℝ := affineLot ![1/11, 10/11] ![6/5, 1] ![0, -1]

theorem mattersEnough_survives : Beats (Icc (1/20) (1/2)) keepEnv runDown := by
  refine ⟨fun θ hθ φ hφ => ?_, 1/2, ⟨by norm_num, le_rfl⟩, id, chooser_id, ?_⟩
  · have h1 := Chooser.jensen2 hφ (p := 1/11) (a := 6/5) (b := 19/20) (by norm_num) (by norm_num)
    have h2 : φ (1/11 * (6/5) + (1 - 1/11) * (19/20)) ≤ φ 1 := hφ.1 (by norm_num)
    have h3 : φ (1 + -1 * θ) ≤ φ (19/20) := hφ.1 (by linarith [hθ.1])
    simp only [keepEnv, runDown, affineLot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have e1 : (6/5:ℝ) + 0 * θ = 6/5 := by ring
    have e2 : (1:ℝ) + 0 * θ = 1 := by ring
    rw [e1, e2]
    norm_num at h1 h2
    linarith
  · simp [keepEnv, runDown, affineLot, Fin.sum_univ_two]; norm_num

theorem mattersEnough_split : Split (Icc (-1/20) (1/2)) keepEnv runDown :=
  split_of_opposed ⟨-1/20, ⟨le_rfl, by norm_num⟩, id, chooser_id,
      by simp [keepEnv, runDown, affineLot, Fin.sum_univ_two]; norm_num⟩
    ⟨1/2, ⟨by norm_num, le_rfl⟩, id, chooser_id, by simp [keepEnv, runDown, affineLot, Fin.sum_univ_two]; norm_num⟩

noncomputable def keepE : ℝ → (ℝ → ℝ) → ℝ := lossLaw (aff 1 0) (1/5) (6/5)

noncomputable def runE : ℝ → (ℝ → ℝ) → ℝ := lossLaw (aff 0 1) (7/10) (6/5)

theorem oneEarth_survives : Beats (Icc (4/9) (5/9)) keepE runE :=
  ⟨(range_every_iff (by norm_num) (fun θ _ => by simp only [aff]; norm_num)
    (fun θ hθ => by simp only [aff]; linarith [hθ.1]) (by norm_num) (by norm_num)).2
      ⟨by norm_num, by simp only [aff]; norm_num, by simp only [aff]; norm_num⟩,
    4/9, ⟨le_rfl, by norm_num⟩, id, chooser_id, util_lt (by simp only [aff]; norm_num)⟩

end AdmissionRollout
