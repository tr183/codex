import Lex.LambdaRatiosII
import Lex.LambdaRatiosIII
import Lex.JointInsuranceLiability
import Lex.Migrate.PremisesW
import Lex.Migrate.IPW
import Lex.NoLossRows
import Lex.AdmissionStatusInst

namespace Lex.CostBand

open LambdaRatios

def Wide (lam : ℝ) : Prop := 1 < lam ∧ lam ≤ 4

theorem wide_of_admitted {lam : ℝ} (h : Admitted lam) : Wide lam := ⟨by linarith [h.1], h.2⟩

variable {lam g L S T : ℝ}

theorem passes_near_one (hL : 0 ≤ L) (h : L < g) : ∃ lam, Wide lam ∧ Passes lam g L := by
  have hd : 0 < 2 * L + (g - L) := by linarith
  have h0 : 0 < g - L := by linarith
  refine ⟨1 + (g - L) / (2 * L + (g - L)), ⟨by linarith [div_pos h0 hd], ?_⟩, ?_⟩
  · have : (g - L) / (2 * L + (g - L)) ≤ 1 := by rw [div_le_one hd]; linarith
    linarith
  · unfold Passes
    have e : (1 + (g - L) / (2 * L + (g - L))) * L = L + (g - L) * L / (2 * L + (g - L)) := by ring
    rw [e]
    have : (g - L) * L / (2 * L + (g - L)) < g - L := by
      rw [div_lt_iff₀ hd]; nlinarith
    linarith

theorem fails_iff (hL : 0 ≤ L) : (∀ lam, Wide lam → ¬ Passes lam g L) ↔ g ≤ L := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨lam, hl, hp⟩ := passes_near_one hL (not_le.1 hc)
    exact h lam hl hp
  · intro h lam hl hp
    unfold Passes at hp
    nlinarith [hl.1]

theorem fails_iff_ratio (hL : 0 < L) : (∀ lam, Wide lam → ¬ Passes lam g L) ↔ g / L ≤ 1 := by
  rw [fails_iff hL.le, div_le_one hL]

theorem holds_iff (hL : 0 ≤ L) : (∀ lam, Wide lam → Passes lam g L) ↔ 4 * L < g := by
  constructor
  · intro h; exact h 4 ⟨by norm_num, le_rfl⟩
  · intro h lam hl
    unfold Passes
    nlinarith [mul_le_mul_of_nonneg_right hl.2 hL]

theorem holds_same (hL : 0 < L) : (∀ lam, Wide lam → Passes lam g L) ↔ ∀ lam, Admitted lam → Passes lam g L := by
  rw [holds_iff hL.le, LambdaRatios.holds_iff hL, lt_div_iff₀ hL]

theorem depends_iff (hL : 0 ≤ L) :
    ((∃ lam, Wide lam ∧ Passes lam g L) ∧ (∃ lam, Wide lam ∧ ¬ Passes lam g L)) ↔ L < g ∧ g ≤ 4 * L := by
  constructor
  · rintro ⟨⟨l1, h1, p1⟩, ⟨l2, h2, p2⟩⟩
    exact ⟨not_le.1 fun hc => (fails_iff hL).2 hc l1 h1 p1, not_lt.1 fun hc => p2 ((holds_iff hL).2 hc l2 h2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨passes_near_one hL h1, 4, ⟨by norm_num, le_rfl⟩, not_lt.2 h2⟩

theorem rect_fails_iff (hT : 0 ≤ T) : (∀ lam, Wide lam → ¬ Passes lam (S + T) T) ↔ S ≤ 0 := by
  rw [fails_iff hT]; constructor <;> intro h <;> linarith

theorem rect_passes_near_one (hT : 0 ≤ T) (hS : 0 < S) : ∃ lam, Wide lam ∧ Passes lam (S + T) T :=
  passes_near_one hT (by linarith)

theorem swap_fails_iff {G : ℝ} (hL : 0 ≤ L) : (∀ lam, Wide lam → ¬ Passes lam G L) ↔ G ≤ L := fails_iff hL

theorem harberger_never_fails {q r t : ℝ} (hq : 0 < q) (hr : 0 ≤ r) (ht : 0 < t) :
    ∃ lam, Wide lam ∧ Passes lam (q * t ^ 2 + r * t) (r * t) :=
  rect_passes_near_one (by positivity) (by positivity)

theorem wedge_never_fails {A t : ℝ} (ht : 0 < t) (hA : t ≤ A) :
    ∃ lam, Wide lam ∧ Passes lam (A ^ 2 / 2 - (A - t) ^ 2 / 2) (t * (A - t)) :=
  passes_near_one (mul_nonneg ht.le (by linarith)) (by nlinarith)

theorem wedge_passes_iff {A t : ℝ} (hlam : 1 < lam) (ht : 0 < t) :
    Passes lam (A ^ 2 / 2 - (A - t) ^ 2 / 2) (t * (A - t)) ↔ 2 * A * (lam - 1) / (2 * lam - 1) < t := by
  unfold Passes
  rw [div_lt_iff₀ (by linarith)]
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith [mul_le_mul_of_nonneg_left hc ht.le]
  · intro h; nlinarith [mul_lt_mul_of_pos_left h ht]

theorem effortTax_never_fails {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ lam, Wide lam ∧ Passes lam (1 ^ 2 / 2 - (1 - t) ^ 2 / 2) (t * (1 - t)) := wedge_never_fails ht ht1

theorem duty_never_fails {A t : ℝ} (ht : 0 < t) (hA : 3 * t ≤ 2 * A) :
    ∃ lam, Wide lam ∧ Passes lam (t * A - t ^ 2 / 2) (t * A - 3 * t ^ 2 / 2) :=
  passes_near_one (by nlinarith) (by nlinarith)

theorem ban_never_fails {a h : ℝ} (hh : 0 ≤ h) (ha : h < a) :
    ∃ lam, Wide lam ∧ Passes lam ((a - h) * (a + h) / 2) (h * (a - h)) :=
  passes_near_one (mul_nonneg hh (by linarith)) (by nlinarith)

theorem deviation_fails_iff {d c : ℝ} (hc : c ≤ d) : (∀ lam, Wide lam → ¬ Passes lam d (d - c)) ↔ c ≤ 0 := by
  rw [fails_iff (by linarith)]; constructor <;> intro h <;> linarith

theorem structuring_fails_iff {T k : ℝ} (hk : k ≤ T) : (∀ lam, Wide lam → ¬ Passes lam T (T - k)) ↔ k ≤ 0 :=
  deviation_fails_iff hk

theorem exit_never_fails {g F x : ℝ} (hg1 : x - F ≤ g) (hg0 : g < 0) :
    ∃ lam, Wide lam ∧ Passes lam (F - x) (g + F - x) := passes_near_one (by linarith) (by linarith)

theorem exit_fails_iff {g F x : ℝ} (hg1 : x - F ≤ g) : (∀ lam, Wide lam → ¬ Passes lam (F - x) (g + F - x)) ↔ 0 ≤ g := by
  rw [fails_iff (by linarith)]; constructor <;> intro h <;> linarith

theorem ip_fails_iff {p d δ : ℝ} (hp : 0 ≤ p) (hδ : 0 < δ) :
    (∀ lam, Wide lam → ¬ Passes lam ((p + d) * δ) (p * δ)) ↔ d ≤ 0 := by
  rw [fails_iff (mul_nonneg hp hδ.le)]
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

theorem selfFunded_fails_iff {S Dx e : ℝ} (hS : 0 ≤ S) (he : 0 ≤ e) :
    (∀ lam, Wide lam → ¬ Passes lam (S + Dx) (lam * S + e)) ↔ Dx ≤ e := by
  constructor
  · intro H
    by_contra hc
    push Not at hc
    have hd : 0 < 3 * S + e + (Dx - e) := by linarith
    have h0 : 0 < (Dx - e) / (3 * S + e + (Dx - e)) := div_pos (by linarith) hd
    have h1 : (Dx - e) / (3 * S + e + (Dx - e)) ≤ 1 := by rw [div_le_one hd]; linarith
    set δ := (Dx - e) / (3 * S + e + (Dx - e)) with hδ
    have h2 : δ * (3 * S + e + (Dx - e)) = Dx - e := div_mul_cancel₀ _ hd.ne'
    refine H (1 + δ) ⟨by linarith, by linarith⟩ ?_
    unfold Passes
    nlinarith [mul_nonneg (mul_nonneg h0.le (sub_nonneg.2 h1)) hS, mul_pos h0 (by linarith : 0 < Dx - e)]
  · intro h lam hl hp
    unfold Passes at hp
    nlinarith [mul_nonneg (by linarith [hl.1] : 0 ≤ lam - 1) hS, mul_nonneg (by linarith [hl.1] : 0 ≤ lam - 1) he,
      mul_nonneg (mul_nonneg (by linarith [hl.1] : 0 ≤ lam - 1) (by linarith [hl.1] : 0 ≤ lam)) hS]

theorem selfFunded_holds_iff {S Dx e : ℝ} (hS : 0 ≤ S) (he : 0 ≤ e) :
    (∀ lam, Wide lam → Passes lam (S + Dx) (lam * S + e)) ↔ 4 * (4 * S + e) < S + Dx := by
  constructor
  · intro h; exact h 4 ⟨by norm_num, le_rfl⟩
  · intro h lam hl
    unfold Passes
    have h4 : 0 ≤ 4 - lam := by linarith [hl.2]
    nlinarith [mul_nonneg (mul_nonneg h4 (by linarith [hl.1] : 0 ≤ 4 + lam)) hS, mul_nonneg h4 he]

theorem quota_never_fails {κ k Q : ℝ} (hκ : 0 < κ) (hk : 1 < k) (hQ : Q ≠ 0) :
    ∃ lam, Wide lam ∧ Passes lam ((κ * Q ^ 2 * (k - 1) / (2 * (1 + k) ^ 2)) * (k * (k + 3)))
      ((κ * Q ^ 2 * (k - 1) / (2 * (1 + k) ^ 2)) * (3 * k + 1)) := by
  have hc : 0 < κ * Q ^ 2 * (k - 1) / (2 * (1 + k) ^ 2) := by
    apply div_pos _ (by positivity)
    exact mul_pos (mul_pos hκ (by positivity)) (by linarith)
  exact passes_near_one (mul_nonneg hc.le (by linarith)) (mul_lt_mul_of_pos_left (by nlinarith) hc)

theorem fee_tillinghast_fails_iff {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (∀ lam, Wide lam → ¬ NoLossRows.PassesP lam (65 + 35) (65 - 19 + Δ) 0) ↔ 54 ≤ Δ := by
  have e : ∀ lam, NoLossRows.PassesP lam (65 + 35) (65 - 19 + Δ) 0 ↔ Passes lam (65 + 35) (65 - 19 + Δ - 0) :=
    fun _ => NoLossRows.passesP_iff_passes
  simp only [e]
  rw [fails_iff (by linarith)]; constructor <;> intro h <;> linarith

theorem part_passes_iff {A t : ℝ} (hlam : 1 < lam) (ht : 0 < t) :
    (∃ d, 0 < d ∧ d ≤ t ∧ Passes lam ((A - t + d) ^ 2 / 2 - (A - t) ^ 2 / 2) (t * (A - t) - (t - d) * (A - t + d))) ↔
      A * (lam - 1) / (2 * lam - 1) < t := by
  rw [div_lt_iff₀ (by linarith)]
  constructor
  · rintro ⟨d, hd, hdt, h⟩
    unfold Passes at h
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hd.le, mul_pos hd hd]
  · intro h
    have hs : 0 < (t * (2 * lam - 1) - A * (lam - 1)) / lam := div_pos (by linarith) (by linarith)
    set m := (t * (2 * lam - 1) - A * (lam - 1)) / lam with hm
    have hml : m * lam = t * (2 * lam - 1) - A * (lam - 1) := div_mul_cancel₀ _ (by linarith)
    refine ⟨min t m, lt_min ht hs, min_le_left _ _, ?_⟩
    have h1 : 0 < min t m := lt_min ht hs
    have h2 : min t m ≤ m := min_le_right _ _
    set d := min t m
    unfold Passes
    have h3 : d * lam ≤ m * lam := mul_le_mul_of_nonneg_right h2 (by linarith)
    have h4 : (lam - 1 / 2) * d < t * (2 * lam - 1) - A * (lam - 1) := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left h4 h1]

open Migrate.AxiomsW Migrate.PremisesW Migrate.IPW

theorem coverW_fails_iff {D : ℝ} (hL : 0 ≤ L) : (∀ lam, Wide lam → ¬ CoverW lam L D) ↔ D ≤ 0 := by
  have e : (∀ lam, Wide lam → ¬ CoverW lam L D) ↔ ∀ lam, Wide lam → ¬ Passes lam (D + L) L :=
    forall_congr' fun lam => imp_congr_right fun h => not_congr (coverW_iff_passes (by linarith [h.1]))
  rw [e, rect_fails_iff hL]

theorem coverW_holds_iff {D : ℝ} (hL : 0 ≤ L) : (∀ lam, Wide lam → CoverW lam L D) ↔ 3 * L < D := by
  have e : (∀ lam, Wide lam → CoverW lam L D) ↔ ∀ lam, Wide lam → Passes lam (D + L) L :=
    forall_congr' fun lam => imp_congr_right fun h => coverW_iff_passes (by linarith [h.1])
  rw [e, holds_iff hL]; constructor <;> intro h <;> linarith

theorem signs_fails_iff {gA gB : ℝ} (hA : 0 ≤ gA) : (∀ lam, Wide lam → ¬ CoverW lam gA (gB - gA)) ↔ gB ≤ gA := by
  rw [coverW_fails_iff hA]; constructor <;> intro h <;> linarith

theorem coverV_fails_iff {D V : ℝ} (hDV : D ≤ V) : (∀ lam, Wide lam → ¬ CoverW lam ((V - D) / 2) D) ↔ D ≤ 0 :=
  coverW_fails_iff (by linarith)

theorem longer_never_fails {p dw d : ℝ} (hp : 0 ≤ p) (hdw : 0 < dw) (hd : 0 < d) :
    ∃ lam, Wide lam ∧ CoverW lam (p * d) (dw * d) := by
  obtain ⟨lam, hl, h⟩ := rect_passes_near_one (S := dw * d) (T := p * d) (by positivity) (by positivity)
  exact ⟨lam, hl, (coverW_iff_passes (by linarith [hl.1])).2 h⟩

theorem central_fails_iff {D b E : ℝ} (hD : 0 < D) (hb : b ≤ 1) (hE : 0 ≤ E) :
    (∀ lam, Wide lam → ¬ Passes lam (JointInsuranceLiability.saving D b (23 / 50) (89 / 100))
      (JointInsuranceLiability.injLoss D b (E * D))) ↔ 27 / 23 - 11 / 89 * b ≤ E := by
  have hL : 0 ≤ JointInsuranceLiability.injLoss D b (E * D) := by
    unfold JointInsuranceLiability.injLoss
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - b) hD.le, mul_nonneg hE hD.le]
  rw [fails_iff hL]
  unfold JointInsuranceLiability.saving JointInsuranceLiability.injLoss
  have key : ((1 - b) * D + E * D) - (D / (23 / 50) - b * D / (89 / 100)) = D * (E - (27 / 23 - 11 / 89 * b)) := by ring
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have := mul_neg_of_pos_of_neg hD (by linarith : E - (27 / 23 - 11 / 89 * b) < 0)
    linarith
  · intro h
    have := mul_nonneg hD.le (by linarith : 0 ≤ E - (27 / 23 - 11 / 89 * b))
    linarith

theorem central_fails_all {D b E : ℝ} (hD : 0 < D) (hb0 : 0 ≤ b) (hb : b ≤ 1) (hE : 27 / 23 ≤ E) :
    ∀ lam, Wide lam → ¬ Passes lam (JointInsuranceLiability.saving D b (23 / 50) (89 / 100))
      (JointInsuranceLiability.injLoss D b (E * D)) :=
  (central_fails_iff hD hb (by linarith)).2 (by linarith)

theorem band_all {R c : ℝ} (hR : 0 ≤ R) : (∀ lam, Wide lam → c ≤ (lam - 1) * R) ↔ c ≤ 0 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hd : 0 < R + c := by linarith
    have h0 : 0 < c / (2 * (R + c)) := div_pos hc (by linarith)
    have h1 : c / (2 * (R + c)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have := h (1 + c / (2 * (R + c))) ⟨by linarith, by linarith⟩
    have e : (1 + c / (2 * (R + c)) - 1) * R = c * R / (2 * (R + c)) := by ring
    rw [e, le_div_iff₀ (by linarith)] at this
    nlinarith
  · intro h lam hl
    exact h.trans (mul_nonneg (by linarith [hl.1]) hR)

open AdmissionStatus in

theorem statuses (hL : 0 < L) :
    (Holds (Set.Ioc 1 4) (fun lam => Passes lam g L) ↔ 4 < g / L) ∧
      (Fails (Set.Ioc 1 4) (fun lam => Passes lam g L) ↔ g / L ≤ 1) ∧
      (Switches (Set.Ioc 1 4) (fun lam => Passes lam g L) ↔ 1 < g / L ∧ g / L ≤ 4) := by
  refine ⟨?_, fails_iff_ratio hL, ?_⟩
  · rw [lt_div_iff₀ hL]; exact holds_iff hL.le
  · rw [one_lt_div hL, div_le_iff₀ hL]; exact depends_iff hL.le

end Lex.CostBand
