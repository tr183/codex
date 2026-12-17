import Mathlib

namespace Lex.CostlyTwoGroup

def Chooser (φ : ℝ → ℝ) : Prop := Monotone φ ∧ ConcaveOn ℝ Set.univ φ

def Beats (a b : ℝ × ℝ) : Prop :=
  (∀ φ, Chooser φ → φ b.1 + φ b.2 ≤ φ a.1 + φ a.2) ∧ ∃ φ, Chooser φ ∧ φ b.1 + φ b.2 < φ a.1 + φ a.2

def Cover (a b : ℝ × ℝ) : Prop :=
  min b.1 b.2 ≤ min a.1 a.2 ∧ b.1 + b.2 ≤ a.1 + a.2 ∧ (min b.1 b.2 < min a.1 a.2 ∨ b.1 + b.2 < a.1 + a.2)

theorem chooser_id : Chooser id := ⟨monotone_id, concaveOn_id convex_univ⟩

theorem chooser_min (c : ℝ) : Chooser fun x => min x c :=
  ⟨fun _ _ h => min_le_min_right c h, (concaveOn_id convex_univ).inf (concaveOn_const c convex_univ)⟩

theorem concave_pair {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {c d p q : ℝ} (hcp : c ≤ p) (hpd : p ≤ d)
    (hcq : c ≤ q) (hqd : q ≤ d) (hs : p + q = c + d) : φ c + φ d ≤ φ p + φ q := by
  rcases eq_or_lt_of_le (hcp.trans hpd) with hcd | hcd
  · have hp : p = c := le_antisymm (hcd ▸ hpd) hcp
    have hq : q = c := le_antisymm (hcd ▸ hqd) hcq
    rw [hp, hq, ← hcd]
  · have hdc : 0 < d - c := by linarith
    set θ := (d - p) / (d - c) with hθ
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hdc.le
    have hθ1 : 0 ≤ 1 - θ := by rw [hθ, one_sub_div hdc.ne']; exact div_nonneg (by linarith) hdc.le
    have hp : θ • c + (1 - θ) • d = p := by
      simp only [smul_eq_mul, hθ]; field_simp; ring
    have hq : (1 - θ) • c + θ • d = q := by
      rw [show q = c + d - p by linarith]
      simp only [smul_eq_mul, hθ]; field_simp; ring
    have h1 := hφ.2 (Set.mem_univ c) (Set.mem_univ d) hθ0 hθ1 (by ring)
    have h2 := hφ.2 (Set.mem_univ c) (Set.mem_univ d) hθ1 hθ0 (by ring)
    rw [hp] at h1; rw [hq] at h2
    simp only [smul_eq_mul] at h1 h2
    nlinarith

theorem value_eq_minmax (φ : ℝ → ℝ) (a : ℝ × ℝ) :
    φ a.1 + φ a.2 = φ (min a.1 a.2) + φ (a.1 + a.2 - min a.1 a.2) := by
  rcases le_total a.1 a.2 with h | h
  · rw [min_eq_left h, add_sub_cancel_left]
  · rw [min_eq_right h, add_sub_cancel_right, add_comm]

theorem value_le_of_cover {φ : ℝ → ℝ} (hφ : Chooser φ) {a b : ℝ × ℝ} (hm : min b.1 b.2 ≤ min a.1 a.2)
    (hs : b.1 + b.2 ≤ a.1 + a.2) : φ b.1 + φ b.2 ≤ φ a.1 + φ a.2 := by
  rw [value_eq_minmax φ a, value_eq_minmax φ b]
  set ma := min a.1 a.2; set mb := min b.1 b.2
  set Ma := a.1 + a.2 - ma; set Mb := b.1 + b.2 - mb
  have hma : ma ≤ Ma := by
    simp only [ma, Ma]; rcases le_total a.1 a.2 with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hmb : mb ≤ Mb := by
    simp only [mb, Mb]; rcases le_total b.1 b.2 with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  rcases le_total Mb Ma with hM | hM
  · exact add_le_add (hφ.1 hm) (hφ.1 hM)
  ·
    have h1 : φ mb + φ Mb ≤ φ ma + φ (mb + Mb - ma) :=
      concave_pair hφ.2 hm (by linarith) (by linarith) (by linarith) (by ring)
    have h2 : φ (mb + Mb - ma) ≤ φ Ma := hφ.1 (by linarith)
    linarith

theorem beats_iff (a b : ℝ × ℝ) : Beats a b ↔ Cover a b := by
  constructor
  · rintro ⟨hall, φ, hφ, hlt⟩
    have hs : b.1 + b.2 ≤ a.1 + a.2 := by simpa using hall id chooser_id
    have hm : min b.1 b.2 ≤ min a.1 a.2 := by
      by_contra hc
      have hc : min a.1 a.2 < min b.1 b.2 := lt_of_not_ge hc
      have h := hall _ (chooser_min (min b.1 b.2))
      have e1 : min b.1 (min b.1 b.2) = min b.1 b.2 := min_eq_right (min_le_left _ _)
      have e2 : min b.2 (min b.1 b.2) = min b.1 b.2 := min_eq_right (min_le_right _ _)
      rw [e1, e2] at h
      have f1 : min a.1 (min b.1 b.2) ≤ min a.1 a.2 ∨ min a.2 (min b.1 b.2) ≤ min a.1 a.2 := by
        rcases le_total a.1 a.2 with h' | h'
        · left; rw [min_eq_left h']; exact min_le_left _ _
        · right; rw [min_eq_right h']; exact min_le_left _ _
      have g1 : min a.1 (min b.1 b.2) ≤ min b.1 b.2 := min_le_right _ _
      have g2 : min a.2 (min b.1 b.2) ≤ min b.1 b.2 := min_le_right _ _
      rcases f1 with f | f <;> linarith
    refine ⟨hm, hs, ?_⟩
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    have hm' : min a.1 a.2 = min b.1 b.2 := le_antisymm hc.1 hm
    have hs' : a.1 + a.2 = b.1 + b.2 := le_antisymm hc.2 hs
    rw [value_eq_minmax φ a, value_eq_minmax φ b, hm', hs'] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨hm, hs, hstrict⟩
    refine ⟨fun φ hφ => value_le_of_cover hφ hm hs, ?_⟩
    rcases hstrict with h | h
    · refine ⟨fun x => min x (min a.1 a.2), chooser_min _, ?_⟩
      simp only
      have e1 : min a.1 (min a.1 a.2) = min a.1 a.2 := min_eq_right (min_le_left _ _)
      have e2 : min a.2 (min a.1 a.2) = min a.1 a.2 := min_eq_right (min_le_right _ _)
      rw [e1, e2]
      have f : min b.1 (min a.1 a.2) ≤ min b.1 b.2 ∨ min b.2 (min a.1 a.2) ≤ min b.1 b.2 := by
        rcases le_total b.1 b.2 with h' | h'
        · left; rw [min_eq_left h']; exact min_le_left _ _
        · right; rw [min_eq_right h']; exact min_le_left _ _
      have g1 : min b.1 (min a.1 a.2) ≤ min a.1 a.2 := min_le_right _ _
      have g2 : min b.2 (min a.1 a.2) ≤ min a.1 a.2 := min_le_right _ _
      rcases f with f | f <;> linarith
    · exact ⟨id, chooser_id, by simpa using h⟩

variable (u v G L lam : ℝ)

def Fq (q : ℝ) : ℝ × ℝ := (u + q, v - lam * q)

def Rr (r : ℝ) : ℝ × ℝ := (u + G - lam * r, v - L + r)

noncomputable def Q : ℝ := (v - u) / (1 + lam)

noncomputable def H : ℝ := (u + G - v + L) / (lam + 1)

def A : ℝ := u - v + L

noncomputable def δ : ℝ := (G - L) / (lam - 1)

variable {u v G L lam}

section Middle

theorem δ_pos (hlam : 1 < lam) (hGL : L < G) : 0 < δ G L lam := div_pos (by linarith) (by linarith)

theorem HQA (hlam : 1 < lam) : (lam + 1) * (H u v G L lam - Q u v lam - A u v L) = (lam - 1) * (δ G L lam - A u v L) := by
  have h1 : lam + 1 ≠ 0 := by linarith
  have h2 : lam - 1 ≠ 0 := by linarith
  unfold H Q A δ
  rw [show (1 + lam) = lam + 1 by ring]
  field_simp
  ring

theorem min_Fq (hlam : 1 < lam) {q : ℝ} (hq : q ≤ Q u v lam) : min (Fq u v lam q).1 (Fq u v lam q).2 = u + q := by
  have h1 : 0 < 1 + lam := by linarith
  have : q * (1 + lam) ≤ v - u := by rw [Q, le_div_iff₀ h1] at hq; exact hq
  simp only [Fq]; exact min_eq_left (by nlinarith)

theorem min_Rr (hlam : 1 < lam) {r : ℝ} (hr : r ≤ H u v G L lam) : min (Rr u v G L lam r).1 (Rr u v G L lam r).2 = v - L + r := by
  have h1 : 0 < lam + 1 := by linarith
  have : r * (lam + 1) ≤ u + G - v + L := by rw [H, le_div_iff₀ h1] at hr; exact hr
  simp only [Rr]; exact min_eq_right (by nlinarith)

theorem total_RF (hlam : 1 < lam) (q r : ℝ) :
    (Fq u v lam q).1 + (Fq u v lam q).2 ≤ (Rr u v G L lam r).1 + (Rr u v G L lam r).2 ↔ r ≤ q + δ G L lam := by
  have h2 : 0 < lam - 1 := by linarith
  have key : (Fq u v lam q).1 + (Fq u v lam q).2 ≤ (Rr u v G L lam r).1 + (Rr u v G L lam r).2 ↔
      (r - q) * (lam - 1) ≤ G - L := by
    simp only [Fq, Rr]; constructor <;> intro h <;> linarith
  rw [key, show r ≤ q + δ G L lam ↔ r - q ≤ δ G L lam by constructor <;> intro h <;> linarith, δ,
    le_div_iff₀ h2]

theorem total_RF_lt (hlam : 1 < lam) (q r : ℝ) :
    (Fq u v lam q).1 + (Fq u v lam q).2 < (Rr u v G L lam r).1 + (Rr u v G L lam r).2 ↔ r < q + δ G L lam := by
  have h2 : 0 < lam - 1 := by linarith
  have key : (Fq u v lam q).1 + (Fq u v lam q).2 < (Rr u v G L lam r).1 + (Rr u v G L lam r).2 ↔
      (r - q) * (lam - 1) < G - L := by
    simp only [Fq, Rr]; constructor <;> intro h <;> linarith
  rw [key, show r < q + δ G L lam ↔ r - q < δ G L lam by constructor <;> intro h <;> linarith, δ,
    lt_div_iff₀ h2]

theorem F_beaten_iff (hlam : 1 < lam) (hGL : L < G) (hmid : v - L ≤ u + G) {q : ℝ} (hq0 : 0 ≤ q) (hqQ : q ≤ Q u v lam) :
    (∃ r, 0 ≤ r ∧ r ≤ H u v G L lam ∧ Beats (Rr u v G L lam r) (Fq u v lam q)) ↔ A u v L < δ G L lam := by
  have hl1 : 0 < lam + 1 := by linarith
  have hHQA := HQA hlam (u := u) (v := v) (G := G) (L := L)
  constructor
  · rintro ⟨r, hr0, hrH, hb⟩
    rw [beats_iff] at hb
    obtain ⟨hm, hs, hst⟩ := hb
    rw [min_Rr hlam hrH, min_Fq hlam hqQ] at hm hst
    rw [total_RF hlam] at hs
    rw [total_RF_lt hlam] at hst
    unfold A
    rcases hst with h | h <;> linarith
  · intro hAδ
    have hH : q + A u v L < H u v G L lam := by
      have : 0 < (lam - 1) * (δ G L lam - A u v L) := mul_pos (by linarith) (by linarith)
      have : 0 < H u v G L lam - Q u v lam - A u v L := by
        by_contra hc; have hc := le_of_not_gt hc; nlinarith
      linarith
    have hδ := δ_pos hlam hGL
    have hH0 : 0 ≤ H u v G L lam := div_nonneg (by linarith) (by linarith)
    refine ⟨min (H u v G L lam) (q + δ G L lam), le_min hH0 (by linarith), min_le_left _ _, ?_⟩
    rw [beats_iff]
    have hr := min_le_left (H u v G L lam) (q + δ G L lam)
    have hr' := min_le_right (H u v G L lam) (q + δ G L lam)
    have hlow : q + A u v L < min (H u v G L lam) (q + δ G L lam) := lt_min hH (by linarith)
    refine ⟨?_, (total_RF hlam (u := u) (v := v) _ _).2 hr', ?_⟩
    · rw [min_Rr hlam hr, min_Fq hlam hqQ]; unfold A at hlow; linarith
    · left; rw [min_Rr hlam hr, min_Fq hlam hqQ]; unfold A at hlow; linarith

theorem R_beaten_iff (hlam : 1 < lam) (huv : u < v) {r : ℝ} (hrH : r ≤ H u v G L lam) :
    (∃ q, 0 ≤ q ∧ q ≤ Q u v lam ∧ Beats (Fq u v lam q) (Rr u v G L lam r)) ↔
      δ G L lam < A u v L ∧ δ G L lam ≤ r := by
  have hl1 : 0 < lam + 1 := by linarith
  have hHQA := HQA hlam (u := u) (v := v) (G := G) (L := L)
  have hQ0 : 0 ≤ Q u v lam := div_nonneg (by linarith) (by linarith)
  constructor
  · rintro ⟨q, hq0, hqQ, hb⟩
    rw [beats_iff] at hb
    obtain ⟨hm, hs, hst⟩ := hb
    rw [min_Rr hlam hrH, min_Fq hlam hqQ] at hm hst
    have hs' : q + δ G L lam ≤ r := by
      by_contra hc; have hc := lt_of_not_ge hc
      have := (total_RF_lt hlam (u := u) (v := v) q r).2 hc; linarith
    have hst' : u + q > v - L + r ∨ q + δ G L lam < r := by
      rcases hst with h | h
      · left; linarith
      · right; by_contra hc; have hc := le_of_not_gt hc
        have := (total_RF hlam (u := u) (v := v) q r).2 hc; linarith
    unfold A
    refine ⟨?_, by linarith⟩
    rcases hst' with h | h <;> linarith
  · rintro ⟨hδA, hδr⟩
    have hQ : r - A u v L < Q u v lam := by
      have : (lam - 1) * (δ G L lam - A u v L) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      have : H u v G L lam - Q u v lam - A u v L < 0 := by
        by_contra hc; have hc := le_of_not_gt hc; nlinarith
      linarith
    set q := min (Q u v lam) (r - δ G L lam) with hqdef
    have hq1 := min_le_left (Q u v lam) (r - δ G L lam)
    have hq2 := min_le_right (Q u v lam) (r - δ G L lam)
    have hlow : r - A u v L < q := lt_min hQ (by linarith)
    refine ⟨q, le_min hQ0 (by linarith), hq1, ?_⟩
    rw [beats_iff]
    have htot : (Rr u v G L lam r).1 + (Rr u v G L lam r).2 ≤ (Fq u v lam q).1 + (Fq u v lam q).2 := by
      by_contra hc; have hc := lt_of_not_ge hc
      have := (total_RF_lt hlam (u := u) (v := v) q r).1 hc; linarith
    refine ⟨?_, htot, ?_⟩
    · rw [min_Rr hlam hrH, min_Fq hlam hq1]; unfold A at hlow; linarith
    · left; rw [min_Rr hlam hrH, min_Fq hlam hq1]; unfold A at hlow; linarith

theorem F_not_beats_F (hlam : 1 < lam) {q q' : ℝ} (hq : q ≤ Q u v lam) (hq' : q' ≤ Q u v lam) :
    ¬ Beats (Fq u v lam q') (Fq u v lam q) := by
  rw [beats_iff]
  rintro ⟨hm, hs, hst⟩
  rw [min_Fq hlam hq, min_Fq hlam hq'] at hm hst
  simp only [Fq] at hs hst
  rcases hst with h | h <;> nlinarith

theorem R_not_beats_R (hlam : 1 < lam) {r r' : ℝ} (hr : r ≤ H u v G L lam) (hr' : r' ≤ H u v G L lam) :
    ¬ Beats (Rr u v G L lam r') (Rr u v G L lam r) := by
  rw [beats_iff]
  rintro ⟨hm, hs, hst⟩
  rw [min_Rr hlam hr, min_Rr hlam hr'] at hm hst
  simp only [Rr] at hs hst
  rcases hst with h | h <;> nlinarith

end Middle

section First

def Fq₂ (u v lam q : ℝ) : ℝ × ℝ := (u - lam * q, v + q)

theorem first_beaten_iff (hlam : 1 < lam) (hL : 0 < L) {q : ℝ} (hq0 : 0 ≤ q)
    (hqQ : (lam + 1) * q ≤ u - v) :
    (∃ r, 0 ≤ r ∧ (lam + 1) * r ≤ u + G - v + L ∧ Beats (Rr u v G L lam r) (Fq₂ u v lam q)) ↔ lam * L < G := by
  have hminF : min (Fq₂ u v lam q).1 (Fq₂ u v lam q).2 = v + q := by
    simp only [Fq₂]; exact min_eq_right (by nlinarith)
  have hminR : ∀ r, (lam + 1) * r ≤ u + G - v + L → min (Rr u v G L lam r).1 (Rr u v G L lam r).2 = v - L + r := by
    intro r hr; simp only [Rr]; exact min_eq_right (by nlinarith)
  constructor
  · rintro ⟨r, hr0, hrH, hb⟩
    rw [beats_iff] at hb
    obtain ⟨hm, hs, hst⟩ := hb
    rw [hminR r hrH, hminF] at hm hst
    simp only [Fq₂, Rr] at hs hst
    have h1 : 0 ≤ (lam - 1) * (r - q - L) := mul_nonneg (by linarith) (by linarith)
    rcases hst with h | h
    · have h2 : 0 < (lam - 1) * (r - q - L) := mul_pos (by linarith) (by linarith)
      nlinarith
    · nlinarith
  · intro hG

    refine ⟨q + L, by linarith, by nlinarith, ?_⟩
    rw [beats_iff]
    have hrH : (lam + 1) * (q + L) ≤ u + G - v + L := by nlinarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hminR _ hrH, hminF]; linarith
    · simp only [Fq₂, Rr]; nlinarith
    · right; simp only [Fq₂, Rr]; nlinarith

end First

end Lex.CostlyTwoGroup
