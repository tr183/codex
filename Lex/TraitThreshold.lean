import Lex.Axioms
import Lex.GeneralTheorems
import Lex.General.Thresholds

namespace Lex
namespace TraitThreshold

noncomputable def drop (φ : ℝ → ℝ) (w L : ℝ) : ℝ := φ w - φ (w - L)

theorem drop_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) (w : ℝ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ drop φ w L :=
  sub_nonneg.2 (hφ.1 (by linarith))

theorem drop_id (w L : ℝ) : drop id w L = L := by simp [drop]

theorem drop_zero (φ : ℝ → ℝ) (w : ℝ) : drop φ w 0 = 0 := by simp [drop]

theorem chord {φ : ℝ → ℝ} (hφ : Chooser φ) (w : ℝ) {L H : ℝ} (hL : 0 ≤ L) (hH : 0 < H) (hLH : L ≤ H) :
    H * drop φ w L ≤ L * drop φ w H :=
  Chooser.drop_ratio hφ w hL hLH

theorem every_le_iff {a b c H : ℝ} (w : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hH : 0 ≤ H) :
    (∀ φ : ℝ → ℝ, Chooser φ → a * drop φ w c ≤ b * drop φ w H) ↔ a = 0 ∨ (c ≤ H ∧ a * c ≤ b * H) :=
  General.Thresholds.weighted_drops_iff ha hb hc hH

structure Case where
  w : ℝ
  p : ℝ
  d : ℝ
  c : ℝ
  H : ℝ
  p_nonneg : 0 ≤ p
  p_le_one : p ≤ 1
  d_nonneg : 0 ≤ d
  d_le_one : d ≤ 1
  c_nonneg : 0 ≤ c
  H_nonneg : 0 ≤ H

namespace Case

variable (K : Case)

noncomputable def measured (φ : ℝ → ℝ) : ℝ :=
  K.p * (φ K.w + (K.d * φ K.w + (1 - K.d) * φ (K.w - K.H))) + (1 - K.p) * (φ (K.w - K.c) + φ K.w)

noncomputable def unmeasured (φ : ℝ → ℝ) : ℝ :=
  K.p * (φ K.w + φ (K.w - K.H)) + (1 - K.p) * (φ K.w + φ K.w)

noncomputable def gain (φ : ℝ → ℝ) : ℝ := K.p * K.d * drop φ K.w K.H

noncomputable def wrong (φ : ℝ → ℝ) : ℝ := (1 - K.p) * drop φ K.w K.c

theorem measured_sub (φ : ℝ → ℝ) : K.measured φ - K.unmeasured φ = K.gain φ - K.wrong φ := by
  unfold measured unmeasured gain wrong drop
  ring

theorem gain_id : K.gain id = K.p * K.d * K.H := by simp [gain, drop_id]

theorem wrong_id : K.wrong id = (1 - K.p) * K.c := by simp [wrong, drop_id]

theorem pd_nonneg : 0 ≤ K.p * K.d := mul_nonneg K.p_nonneg K.d_nonneg

theorem one_sub_p_nonneg : 0 ≤ 1 - K.p := sub_nonneg.2 K.p_le_one

theorem every_prefers_unmeasured_iff :
    (∀ φ : ℝ → ℝ, Chooser φ → K.measured φ ≤ K.unmeasured φ) ↔
      K.p * K.d = 0 ∨ (K.H ≤ K.c ∧ K.p * K.d * K.H ≤ (1 - K.p) * K.c) :=
  General.Thresholds.le_iff_of_drops K.pd_nonneg K.one_sub_p_nonneg K.H_nonneg K.c_nonneg fun φ => by
    simp only [Case.measured, Case.unmeasured]; ring

theorem every_prefers_measured_iff :
    (∀ φ : ℝ → ℝ, Chooser φ → K.unmeasured φ ≤ K.measured φ) ↔
      1 - K.p = 0 ∨ (K.c ≤ K.H ∧ (1 - K.p) * K.c ≤ K.p * K.d * K.H) :=
  General.Thresholds.le_iff_of_drops K.one_sub_p_nonneg K.pd_nonneg K.c_nonneg K.H_nonneg fun φ => by
    simp only [Case.measured, Case.unmeasured]; ring

theorem utilitarian_lt_iff : K.measured id < K.unmeasured id ↔ K.p * K.d * K.H < (1 - K.p) * K.c := by
  have := K.measured_sub id
  rw [K.gain_id, K.wrong_id] at this
  constructor <;> intro h <;> linarith

theorem utilitarian_gt_iff : K.unmeasured id < K.measured id ↔ (1 - K.p) * K.c < K.p * K.d * K.H := by
  have := K.measured_sub id
  rw [K.gain_id, K.wrong_id] at this
  constructor <;> intro h <;> linarith

def Split : Prop :=
  (∃ φ : ℝ → ℝ, Chooser φ ∧ K.unmeasured φ < K.measured φ) ∧
    (∃ φ : ℝ → ℝ, Chooser φ ∧ K.measured φ < K.unmeasured φ)

theorem split_iff :
    K.Split ↔ 0 < K.p * K.d ∧ K.p < 1 ∧
      ((K.c < K.H ∧ K.p * K.d * K.H < (1 - K.p) * K.c) ∨
        (K.H < K.c ∧ (1 - K.p) * K.c < K.p * K.d * K.H)) := by
  have e : K.Split ↔ ¬ (∀ φ : ℝ → ℝ, Chooser φ → K.measured φ ≤ K.unmeasured φ) ∧
      ¬ (∀ φ : ℝ → ℝ, Chooser φ → K.unmeasured φ ≤ K.measured φ) := by
    simp only [Split, not_forall, not_le, exists_prop]
  rw [e, K.every_prefers_unmeasured_iff, K.every_prefers_measured_iff]
  have hpd := K.pd_nonneg
  have hp1 := K.p_le_one
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h1 h2
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    refine ⟨lt_of_le_of_ne hpd (Ne.symm h1a), lt_of_le_of_ne hp1 (fun h => h2a (by rw [h]; ring)), ?_⟩
    rcases lt_trichotomy K.c K.H with hlt | heq | hgt
    · exact Or.inl ⟨hlt, h2b hlt.le⟩
    · have x := h1b heq.ge
      have y := h2b heq.le
      linarith
    · exact Or.inr ⟨hgt, h1b hgt.le⟩
  · rintro ⟨hpd', hp1', h | h⟩
    · refine ⟨?_, ?_⟩
      · push Not
        exact ⟨hpd'.ne', fun hHc => absurd hHc (not_le.2 h.1)⟩
      · push Not
        exact ⟨fun h0 => by linarith, fun _ => h.2⟩
    · refine ⟨?_, ?_⟩
      · push Not
        exact ⟨hpd'.ne', fun _ => h.2⟩
      · push Not
        exact ⟨fun h0 => by linarith, fun hcH => absurd hcH (not_le.2 h.1)⟩

theorem trichotomy :
    (∀ φ : ℝ → ℝ, Chooser φ → K.unmeasured φ ≤ K.measured φ) ∨
      (∀ φ : ℝ → ℝ, Chooser φ → K.measured φ ≤ K.unmeasured φ) ∨ K.Split := by
  by_cases h1 : ∀ φ : ℝ → ℝ, Chooser φ → K.unmeasured φ ≤ K.measured φ
  · exact Or.inl h1
  by_cases h2 : ∀ φ : ℝ → ℝ, Chooser φ → K.measured φ ≤ K.unmeasured φ
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ⟨?_, ?_⟩)
  · push Not at h2
    exact h2
  · push Not at h1
    exact h1

theorem every_prefers_unmeasured_of_G3 (hp : K.p ≤ 1 / 2) (hHc : K.H ≤ K.c) :
    ∀ φ : ℝ → ℝ, Chooser φ → K.measured φ ≤ K.unmeasured φ := by
  refine K.every_prefers_unmeasured_iff.2 (Or.inr ⟨hHc, ?_⟩)
  have h1 : K.p * K.d * K.H ≤ K.p * K.H :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right K.p_nonneg K.d_le_one) K.H_nonneg
  have h2 : K.p * K.H ≤ K.p * K.c := mul_le_mul_of_nonneg_left hHc K.p_nonneg
  have h3 : K.p * K.c ≤ (1 - K.p) * K.c := mul_le_mul_of_nonneg_right (by linarith) K.c_nonneg
  linarith

end Case

structure Population where
  τ : ℝ
  τ_pos : 0 < τ
  τ_lt_one : τ < 1
  T : Case
  N : Case

namespace Population

variable (P : Population)

noncomputable def targeting (φ : ℝ → ℝ) : ℝ := P.τ * P.T.measured φ + (1 - P.τ) * P.N.unmeasured φ

noncomputable def blindNone (φ : ℝ → ℝ) : ℝ := P.τ * P.T.unmeasured φ + (1 - P.τ) * P.N.unmeasured φ

noncomputable def blindAll (φ : ℝ → ℝ) : ℝ := P.τ * P.T.measured φ + (1 - P.τ) * P.N.measured φ

noncomputable def blindDraw (φ : ℝ → ℝ) : ℝ :=
  P.τ * (P.τ * P.T.measured φ + (1 - P.τ) * P.T.unmeasured φ) +
    (1 - P.τ) * (P.τ * P.N.measured φ + (1 - P.τ) * P.N.unmeasured φ)

theorem targeting_sub_none (φ : ℝ → ℝ) :
    P.targeting φ - P.blindNone φ = P.τ * (P.T.gain φ - P.T.wrong φ) := by
  have := P.T.measured_sub φ
  unfold targeting blindNone
  linear_combination P.τ * this

theorem targeting_sub_all (φ : ℝ → ℝ) :
    P.targeting φ - P.blindAll φ = (1 - P.τ) * (P.N.wrong φ - P.N.gain φ) := by
  have := P.N.measured_sub φ
  unfold targeting blindAll
  linear_combination (-(1 - P.τ)) * this

theorem every_prefers_blind_iff :
    (∀ φ : ℝ → ℝ, Chooser φ → P.targeting φ ≤ P.blindNone φ) ↔
      P.T.p * P.T.d = 0 ∨ (P.T.H ≤ P.T.c ∧ P.T.p * P.T.d * P.T.H ≤ (1 - P.T.p) * P.T.c) := by
  rw [← P.T.every_prefers_unmeasured_iff]
  refine forall_congr' fun φ => imp_congr_right fun _ => ?_
  have h1 := P.targeting_sub_none φ
  have h2 := P.T.measured_sub φ
  have hτ := P.τ_pos
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have : 0 < P.τ * (P.T.gain φ - P.T.wrong φ) := mul_pos hτ (by linarith)
    linarith
  · intro h
    have : P.τ * (P.T.gain φ - P.T.wrong φ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ.le (by linarith)
    linarith

theorem every_prefers_targeting_iff :
    (∀ φ : ℝ → ℝ, Chooser φ → P.blindNone φ ≤ P.targeting φ) ↔
      1 - P.T.p = 0 ∨ (P.T.c ≤ P.T.H ∧ (1 - P.T.p) * P.T.c ≤ P.T.p * P.T.d * P.T.H) := by
  rw [← P.T.every_prefers_measured_iff]
  refine forall_congr' fun φ => imp_congr_right fun _ => ?_
  have h1 := P.targeting_sub_none φ
  have h2 := P.T.measured_sub φ
  have hτ := P.τ_pos
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have : P.τ * (P.T.gain φ - P.T.wrong φ) < 0 := mul_neg_of_pos_of_neg hτ (by linarith)
    linarith
  · intro h
    have : 0 ≤ P.τ * (P.T.gain φ - P.T.wrong φ) := mul_nonneg hτ.le (by linarith)
    linarith

theorem utilitarian_blind_lt_iff :
    P.targeting id < P.blindNone id ↔ P.T.p * P.T.d * P.T.H < (1 - P.T.p) * P.T.c := by
  have h1 := P.targeting_sub_none id
  rw [P.T.gain_id, P.T.wrong_id] at h1
  have hτ := P.τ_pos
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have : 0 ≤ P.τ * (P.T.p * P.T.d * P.T.H - (1 - P.T.p) * P.T.c) := mul_nonneg hτ.le (by linarith)
    linarith
  · intro h
    have : P.τ * (P.T.p * P.T.d * P.T.H - (1 - P.T.p) * P.T.c) < 0 := mul_neg_of_pos_of_neg hτ (by linarith)
    linarith

theorem split_iff :
    ((∃ φ : ℝ → ℝ, Chooser φ ∧ P.blindNone φ < P.targeting φ) ∧
      (∃ φ : ℝ → ℝ, Chooser φ ∧ P.targeting φ < P.blindNone φ)) ↔ P.T.Split := by
  have e : ∀ φ, (P.blindNone φ < P.targeting φ ↔ P.T.unmeasured φ < P.T.measured φ) ∧
      (P.targeting φ < P.blindNone φ ↔ P.T.measured φ < P.T.unmeasured φ) := fun φ => by
    have h1 := P.targeting_sub_none φ
    have h2 := P.T.measured_sub φ
    have hτ := P.τ_pos
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_contra hn; push Not at hn
      nlinarith
    · nlinarith
    · by_contra hn; push Not at hn
      nlinarith
    · nlinarith
  unfold Case.Split
  constructor
  · rintro ⟨⟨φ, hφ, h⟩, ⟨ψ, hψ, h'⟩⟩
    exact ⟨⟨φ, hφ, (e φ).1.1 h⟩, ⟨ψ, hψ, (e ψ).2.1 h'⟩⟩
  · rintro ⟨⟨φ, hφ, h⟩, ⟨ψ, hψ, h'⟩⟩
    exact ⟨⟨φ, hφ, (e φ).1.2 h⟩, ⟨ψ, hψ, (e ψ).2.2 h'⟩⟩

theorem every_prefers_all_iff :
    (∀ φ : ℝ → ℝ, Chooser φ → P.targeting φ ≤ P.blindAll φ) ↔
      1 - P.N.p = 0 ∨ (P.N.c ≤ P.N.H ∧ (1 - P.N.p) * P.N.c ≤ P.N.p * P.N.d * P.N.H) := by
  rw [← P.N.every_prefers_measured_iff]
  refine forall_congr' fun φ => imp_congr_right fun _ => ?_
  have h1 := P.targeting_sub_all φ
  have h2 := P.N.measured_sub φ
  have hτ : 0 < 1 - P.τ := by linarith [P.τ_lt_one]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have : 0 < (1 - P.τ) * (P.N.wrong φ - P.N.gain φ) := mul_pos hτ (by linarith)
    linarith
  · intro h
    have : (1 - P.τ) * (P.N.wrong φ - P.N.gain φ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ.le (by linarith)
    linarith

theorem draw_eq_mix (φ : ℝ → ℝ) : P.blindDraw φ = P.τ * P.blindAll φ + (1 - P.τ) * P.blindNone φ := by
  unfold blindDraw blindAll blindNone
  ring

theorem draw_le_max (φ : ℝ → ℝ) : P.blindDraw φ ≤ max (P.blindAll φ) (P.blindNone φ) := by
  rw [P.draw_eq_mix]
  have hτ := P.τ_pos
  have hτ1 := P.τ_lt_one
  have h1 := le_max_left (P.blindAll φ) (P.blindNone φ)
  have h2 := le_max_right (P.blindAll φ) (P.blindNone φ)
  nlinarith

theorem targeting_sub_draw (φ : ℝ → ℝ) :
    P.targeting φ - P.blindDraw φ =
      P.τ * (1 - P.τ) * ((P.T.gain φ - P.T.wrong φ) - (P.N.gain φ - P.N.wrong φ)) := by
  have h1 := P.T.measured_sub φ
  have h2 := P.N.measured_sub φ
  unfold targeting blindDraw
  linear_combination (P.τ * (1 - P.τ)) * h1 - (P.τ * (1 - P.τ)) * h2

def SameMeasure : Prop := P.T.w = P.N.w ∧ P.T.d = P.N.d ∧ P.T.c = P.N.c ∧ P.T.H = P.N.H

theorem targeting_sub_draw_same (h : P.SameMeasure) (φ : ℝ → ℝ) :
    P.targeting φ - P.blindDraw φ =
      P.τ * (1 - P.τ) * (P.T.p - P.N.p) * (P.T.d * drop φ P.T.w P.T.H + drop φ P.T.w P.T.c) := by
  obtain ⟨hw, hd, hc, hH⟩ := h
  rw [P.targeting_sub_draw]
  unfold Case.gain Case.wrong
  rw [← hw, ← hd, ← hc, ← hH]
  ring

theorem every_prefers_targeting_to_draw (h : P.SameMeasure) (hp : P.N.p ≤ P.T.p) :
    ∀ φ : ℝ → ℝ, Chooser φ → P.blindDraw φ ≤ P.targeting φ := fun φ hφ => by
  have e := P.targeting_sub_draw_same h φ
  have hτ := P.τ_pos
  have hτ1 : 0 < 1 - P.τ := by linarith [P.τ_lt_one]
  have hD : 0 ≤ P.T.d * drop φ P.T.w P.T.H + drop φ P.T.w P.T.c :=
    add_nonneg (mul_nonneg P.T.d_nonneg (drop_nonneg hφ _ P.T.H_nonneg)) (drop_nonneg hφ _ P.T.c_nonneg)
  have : 0 ≤ P.τ * (1 - P.τ) * (P.T.p - P.N.p) * (P.T.d * drop φ P.T.w P.T.H + drop φ P.T.w P.T.c) :=
    mul_nonneg (mul_nonneg (mul_nonneg hτ.le hτ1.le) (by linarith)) hD
  linarith

def NoInformation : Prop := P.T = P.N

theorem no_information_draw (h : P.NoInformation) (φ : ℝ → ℝ) : P.targeting φ = P.blindDraw φ := by
  have e := P.targeting_sub_draw φ
  rw [show P.N = P.T from h.symm] at e
  linarith [show P.τ * (1 - P.τ) * ((P.T.gain φ - P.T.wrong φ) - (P.T.gain φ - P.T.wrong φ)) = 0 by ring]

theorem no_information_mixture (h : P.NoInformation) (φ : ℝ → ℝ) :
    P.targeting φ ≤ max (P.blindAll φ) (P.blindNone φ) := by
  rw [P.no_information_draw h]
  exact P.draw_le_max φ

theorem no_information_G3 (h : P.NoInformation) (hp : P.T.p ≤ 1 / 2) (hHc : P.T.H ≤ P.T.c) :
    ∀ φ : ℝ → ℝ, Chooser φ → P.targeting φ ≤ P.blindNone φ ∧ P.blindAll φ ≤ P.blindNone φ := by
  intro φ hφ
  have hT := P.T.every_prefers_unmeasured_of_G3 hp hHc φ hφ
  have hN : P.N.measured φ ≤ P.N.unmeasured φ := by
    rw [show P.N = P.T from h.symm]; exact hT
  have hτ := P.τ_pos
  have hτ1 : 0 < 1 - P.τ := by linarith [P.τ_lt_one]
  unfold targeting blindNone blindAll
  constructor <;> nlinarith

theorem profiling_rule_G3 (hp : P.T.p ≤ 1 / 2) (hHc : P.T.H ≤ P.T.c) :
    ∀ φ : ℝ → ℝ, Chooser φ → P.targeting φ ≤ P.blindNone φ :=
  P.every_prefers_blind_iff.2 (P.T.every_prefers_unmeasured_iff.1 (P.T.every_prefers_unmeasured_of_G3 hp hHc))

end Population

section Step4

variable {W : World} {C : Contract W}

theorem targeting_unequal {lT : C.Law} {r : W.Right} {b b' : W.Being} (hb : W.capable b r) (hb' : W.capable b' r)
    (hal : Contract.Alike C lT b b') (hn : ¬ C.holds lT b r) (hy : C.holds lT b' r) :
    ¬ Contract.EqualRightsAmong C (Contract.Alike C lT) lT :=
  fun h => hn ((h r b b' hb hb' hal).2 hy)

theorem step4_keeps_blind {I : Institutions C} {S : Set C.Law} {lB lT : C.Law}
    (hB : lB ∈ Contract.stepChecks C I S) (hBeq : Contract.EqualRightsAmong C (Contract.Alike C lB) lB)
    (hTeq : ¬ Contract.EqualRightsAmong C (Contract.Alike C lT) lT) :
    lB ∈ Contract.stepRights C I S ∧ lT ∉ Contract.stepRights C I S :=
  ⟨Contract.mem_filterOr (P := fun l => Contract.EqualRightsAmong C (Contract.Alike C l) l) hB hBeq,
    fun h => hTeq (Contract.filterOr_of_exists (P := fun l => Contract.EqualRightsAmong C (Contract.Alike C l) l)
      ⟨lB, hB, hBeq⟩ h)⟩

def Reduces (C : Contract W) (lT lB : C.Law) (K : Case) : Prop :=
  ∃ κ : ℕ → ℝ, (∀ T, 0 ≤ κ T) ∧ (∀ᶠ T in Filter.atTop, 0 < κ T) ∧
    ∀ T φ, Chooser φ → C.value T φ lT - C.value T φ lB = κ T * (K.measured φ - K.unmeasured φ)

theorem prefers_targeting_iff {lT lB : C.Law} {K : Case} (hR : Reduces C lT lB K) :
    C.Prefers lT lB ↔ ∀ φ : ℝ → ℝ, Chooser φ → K.unmeasured φ ≤ K.measured φ := by
  obtain ⟨κ, -, hpos, hv⟩ := hR
  exact General.prefers_iff_of_scaled hpos (Filter.Eventually.of_forall hv)

theorem prefers_blind_iff {lT lB : C.Law} {K : Case} (hR : Reduces C lT lB K) :
    C.Prefers lB lT ↔ ∀ φ : ℝ → ℝ, Chooser φ → K.measured φ ≤ K.unmeasured φ := by
  obtain ⟨κ, -, hpos, hv⟩ := hR
  exact General.prefers_iff_of_scaled hpos
    (Filter.Eventually.of_forall fun T φ hφ => by rw [← neg_sub, hv T φ hφ]; ring)

theorem superior_blind_of {lT lB : C.Law} {K : Case} (hR : Reduces C lT lB K)
    (hall : ∀ φ : ℝ → ℝ, Chooser φ → K.measured φ ≤ K.unmeasured φ)
    (hstrict : K.p * K.d * K.H < (1 - K.p) * K.c) : C.Superior lB lT := by
  refine ⟨(prefers_blind_iff hR).2 hall, id, chooser_id, ?_⟩
  obtain ⟨κ, -, hpos, hv⟩ := hR
  have hu := K.utilitarian_lt_iff.2 hstrict
  exact hpos.mono fun T hT => by
    have e := hv T id chooser_id
    have : κ T * (K.measured id - K.unmeasured id) < 0 := mul_neg_of_pos_of_neg hT (by linarith)
    linarith

theorem targeting_kept_only_if_every_chooser {I : Institutions C} {lT lB : C.Law} {K : Case}
    (hR : Reduces C lT lB K) (hBf : lB ∈ C.feasible) (honly : ∀ l' ∈ C.feasible, C.Superior l' lB → l' = lT)
    (hpass : C.Justified lB → lB ∈ Contract.stepChecks C I {l | C.Justified l})
    (hBeq : Contract.EqualRightsAmong C (Contract.Alike C lB) lB)
    (hTeq : ¬ Contract.EqualRightsAmong C (Contract.Alike C lT) lT)
    (hT : lT ∈ Contract.stepRights C I {l | C.Justified l}) :
    1 - K.p = 0 ∨ (K.c ≤ K.H ∧ (1 - K.p) * K.c ≤ K.p * K.d * K.H) := by
  have hnj : ¬ C.Justified lB := fun hj => (step4_keeps_blind (hpass hj) hBeq hTeq).2 hT
  have : ∃ l' ∈ C.feasible, C.Superior l' lB := by
    by_contra hn
    push Not at hn
    exact hnj ⟨hBf, hn⟩
  obtain ⟨l', hl', hs⟩ := this
  obtain rfl := honly l' hl' hs
  exact K.every_prefers_measured_iff.1 ((prefers_targeting_iff hR).1 hs.1)

end Step4

namespace Instances

theorem k25_group_measure (P : Population) :
    (∀ φ : ℝ → ℝ, Chooser φ → P.targeting φ ≤ P.blindNone φ) ↔
      P.T.p * P.T.d = 0 ∨ (P.T.H ≤ P.T.c ∧ P.T.p * P.T.d * P.T.H ≤ (1 - P.T.p) * P.T.c) :=
  P.every_prefers_blind_iff

theorem k25_group_measure_G3 (P : Population) (hp : P.T.p ≤ 1 / 2) (hHc : P.T.H ≤ P.T.c) :
    ∀ φ : ℝ → ℝ, Chooser φ → P.targeting φ ≤ P.blindNone φ :=
  P.profiling_rule_G3 hp hHc

def expectedUse (p A B : ℝ) : ℝ := p * A + (1 - p) * B

theorem license_expected_use_eq_iff {pT pN A B : ℝ} (hAB : A ≠ B) :
    expectedUse pT A B = expectedUse pN A B ↔ pT = pN := by
  unfold expectedUse
  constructor
  · intro h
    have : (pT - pN) * (A - B) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact absurd (by linarith) hAB
  · rintro rfl; rfl

theorem licence_kind_blind_iff (P : Population) :
    (∀ φ : ℝ → ℝ, Chooser φ → P.targeting φ ≤ P.blindNone φ) ↔
      P.T.p * P.T.d = 0 ∨ (P.T.H ≤ P.T.c ∧ P.T.p * P.T.d * P.T.H ≤ (1 - P.T.p) * P.T.c) :=
  P.every_prefers_blind_iff

theorem presumption_kind_blind_G3 (P : Population) (hp : P.T.p ≤ 1 / 2) (hHc : P.T.H ≤ P.T.c) :
    ∀ φ : ℝ → ℝ, Chooser φ → P.targeting φ ≤ P.blindNone φ :=
  P.profiling_rule_G3 hp hHc

noncomputable def mk (p d c H : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hc : 0 ≤ c)
    (hH : 0 ≤ H) : Case :=
  ⟨0, p, d, c, H, hp0, hp1, hd0, hd1, hc, hH⟩

theorem model_below :
    ∀ φ : ℝ → ℝ, Chooser φ →
      (mk (1/5) 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).measured φ ≤
      (mk (1/5) 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).unmeasured φ :=
  Case.every_prefers_unmeasured_iff _ |>.2 (Or.inr ⟨by norm_num [mk], by norm_num [mk]⟩)

theorem model_split_low :
    (mk (1/5) 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).Split :=
  (Case.split_iff _).2 ⟨by norm_num [mk], by norm_num [mk], Or.inl ⟨by norm_num [mk], by norm_num [mk]⟩⟩

theorem model_split_high :
    (mk (3/5) 1 3 (5/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).Split :=
  (Case.split_iff _).2 ⟨by norm_num [mk], by norm_num [mk], Or.inr ⟨by norm_num [mk], by norm_num [mk]⟩⟩

theorem model_above :
    ∀ φ : ℝ → ℝ, Chooser φ →
      (mk (1/2) 1 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).unmeasured φ ≤
      (mk (1/2) 1 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).measured φ :=
  Case.every_prefers_measured_iff _ |>.2 (Or.inr ⟨by norm_num [mk], by norm_num [mk]⟩)

end Instances

end TraitThreshold
end Lex
