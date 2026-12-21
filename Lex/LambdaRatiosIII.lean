import Lex.LambdaRatiosX8

namespace Lex.LambdaRatiosIII

open Lex.LambdaRatios

section Shapes

theorem swap_holds_iff {G L : ℝ} (hL : 0 < L) : (∀ lam, Admitted lam → Passes lam G L) ↔ 4 * L < G := by
  rw [holds_iff hL, lt_div_iff₀ hL]

theorem swap_fails_iff {G L : ℝ} (hL : 0 < L) : (∀ lam, Admitted lam → ¬ Passes lam G L) ↔ G ≤ 103 / 100 * L := by
  rw [fails_iff hL, div_le_iff₀ hL]

theorem rect_holds_iff {S T : ℝ} (hT : 0 < T) : (∀ lam, Admitted lam → Passes lam (S + T) T) ↔ 3 * T < S := by
  rw [swap_holds_iff hT]; constructor <;> intro h <;> linarith

theorem rect_fails_iff {S T : ℝ} (hT : 0 < T) :
    (∀ lam, Admitted lam → ¬ Passes lam (S + T) T) ↔ 100 * S ≤ 3 * T := by
  rw [swap_fails_iff hT]; constructor <;> intro h <;> linarith

theorem linear_move_iff {lam g l d : ℝ} (hd : 0 < d) : Passes lam (g * d) (l * d) ↔ lam * l < g := by
  unfold Passes
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

theorem harberger_fails_iff {q r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (∀ lam, Admitted lam → ¬ Passes lam (q * t ^ 2 + r * t) (r * t)) ↔ 100 * q * t ≤ 3 * r := by
  rw [rect_fails_iff (mul_pos hr ht)]
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

theorem harberger_holds_iff {q r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (∀ lam, Admitted lam → Passes lam (q * t ^ 2 + r * t) (r * t)) ↔ 3 * r < q * t := by
  rw [rect_holds_iff (mul_pos hr ht)]
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

theorem selfFunded_holds_iff {S Dx e : ℝ} (hS : 0 ≤ S) (he : 0 ≤ e) :
    (∀ lam, Admitted lam → Passes lam (S + Dx) (lam * S + e)) ↔ 4 * (4 * S + e) < S + Dx := by
  constructor
  · intro h; exact h 4 ⟨by norm_num, le_rfl⟩
  · intro h lam hl
    obtain ⟨h1, h2⟩ := hl
    unfold Passes
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h2) (by linarith : (0 : ℝ) ≤ 4 + lam)) hS,
      mul_nonneg (sub_nonneg.2 h2) he]

theorem selfFunded_fails_iff {S Dx e : ℝ} (hS : 0 ≤ S) (he : 0 ≤ e) :
    (∀ lam, Admitted lam → ¬ Passes lam (S + Dx) (lam * S + e)) ↔ S + Dx ≤ 103 / 100 * (103 / 100 * S + e) := by
  constructor
  · intro h; have := h (103 / 100) ⟨le_rfl, by norm_num⟩; unfold Passes at this; linarith
  · intro h lam hl
    obtain ⟨h1, h2⟩ := hl
    unfold Passes
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℝ) ≤ lam + 103 / 100)) hS,
      mul_nonneg (sub_nonneg.2 h1) he]

end Shapes

section IPTerms

open Lex.IP

theorem ip_shorter_split (w : Work) {x x' : ℝ} (hx : w.Made x) (hx' : w.Made x') :
    w.usersGain x' - w.usersGain x = (w.prof + w.dwl) * (x - x') ∧
      w.creatorGain x - w.creatorGain x' = w.prof * (x - x') := by
  unfold Work.usersGain Work.share Work.creatorGain
  simp only [hx, hx', ↓reduceIte]
  constructor <;> ring

theorem ip_shorter_passes_iff {lam π d δ : ℝ} (hπ : 0 < π) (hδ : 0 < δ) :
    Passes lam ((π + d) * δ) (π * δ) ↔ lam < 1 + d / π := by
  rw [linear_move_iff hδ]
  have : 1 + d / π = (π + d) / π := by field_simp
  rw [this, lt_div_iff₀ hπ]

theorem ip_holds_iff {π d δ : ℝ} (hπ : 0 < π) (hδ : 0 < δ) :
    (∀ lam, Admitted lam → Passes lam ((π + d) * δ) (π * δ)) ↔ 3 * π < d := by
  have e : (π + d) * δ = d * δ + π * δ := by ring
  rw [e, rect_holds_iff (mul_pos hπ hδ)]
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

theorem ip_fails_iff {π d δ : ℝ} (hπ : 0 < π) (hδ : 0 < δ) :
    (∀ lam, Admitted lam → ¬ Passes lam ((π + d) * δ) (π * δ)) ↔ 100 * d ≤ 3 * π := by
  have e : (π + d) * δ = d * δ + π * δ := by ring
  rw [e, rect_fails_iff (mul_pos hπ hδ)]
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

end IPTerms

section Externality

theorem cap_split (a h : ℝ) :
    (a * a - a ^ 2 / 2) - (a * (a - h) - (a - h) ^ 2 / 2) = h ^ 2 / 2 ∧ h * a - h * (a - h) = h ^ 2 := by
  constructor <;> ring

theorem cap_passes_iff {lam h : ℝ} (hh : 0 < h) : Passes lam (h ^ 2) (h ^ 2 / 2) ↔ lam < 2 := by
  unfold Passes
  have : 0 < h ^ 2 := by positivity
  constructor <;> intro H <;> nlinarith

theorem charge_split (a h : ℝ) :
    (a * a - a ^ 2 / 2) - (a * (a - h) - (a - h) ^ 2 / 2 - h * (a - h)) = h * (2 * a - h) / 2 ∧
      (h * a - h * (a - h)) + h * (a - h) = h * a := by
  constructor <;> ring

theorem charge_others_ratio {lam a h : ℝ} (hh : 0 < h) (ha : h < a) :
    Passes lam (h * a) (h * (2 * a - h) / 2) ↔ lam < 2 * a / (2 * a - h) := by
  have hpos : 0 < 2 * a - h := by linarith
  rw [lt_div_iff₀ hpos]; unfold Passes
  constructor <;> intro H <;> nlinarith

theorem ban_split (a h : ℝ) :
    (a * (a - h) - (a - h) ^ 2 / 2 - h * (a - h)) + h * (a - h) = (a - h) * (a + h) / 2 := by ring

theorem ban_passes_iff {lam a h : ℝ} (hh : 0 < h) (ha : h < a) :
    Passes lam ((a - h) * (a + h) / 2) (h * (a - h)) ↔ lam * (2 * h) < a + h := by
  have hd : 0 < a - h := by linarith
  have e1 : (a - h) * (a + h) / 2 = ((a + h) / 2) * (a - h) := by ring
  have e2 : h * (a - h) = h * (a - h) := rfl
  rw [e1, show h * (a - h) = h * (a - h) from rfl]
  unfold Passes
  constructor
  · intro H; by_contra hc; push Not at hc; nlinarith
  · intro H; nlinarith

theorem ban_fails_iff {a h : ℝ} (hh : 0 < h) (ha : h < a) :
    (∀ lam, Admitted lam → ¬ Passes lam ((a - h) * (a + h) / 2) (h * (a - h))) ↔ 50 * a ≤ 53 * h := by
  constructor
  · intro H
    have := H (103 / 100) ⟨le_rfl, by norm_num⟩
    rw [ban_passes_iff hh ha] at this; linarith
  · intro H lam hl
    rw [ban_passes_iff hh ha]
    nlinarith [mul_le_mul_of_nonneg_right hl.1 (by linarith : (0 : ℝ) ≤ 2 * h)]

theorem ban_holds_iff {a h : ℝ} (hh : 0 < h) (ha : h < a) :
    (∀ lam, Admitted lam → Passes lam ((a - h) * (a + h) / 2) (h * (a - h))) ↔ 7 * h < a := by
  constructor
  · intro H
    have := H 4 ⟨by norm_num, le_rfl⟩
    rw [ban_passes_iff hh ha] at this; linarith
  · intro H lam hl
    rw [ban_passes_iff hh ha]; nlinarith [hl.2]

end Externality

section Quotas

theorem quota_split {κ k Q : ℝ} (hk : 0 < 1 + k) :
    k * κ * Q ^ 2 / 2 - k * κ * (2 * Q / (1 + k)) ^ 2 / 2 =
        (κ * Q ^ 2 * (k - 1) / (2 * (1 + k) ^ 2)) * (k * (k + 3)) ∧
      κ * (2 * Q * k / (1 + k)) ^ 2 / 2 - κ * Q ^ 2 / 2 =
        (κ * Q ^ 2 * (k - 1) / (2 * (1 + k) ^ 2)) * (3 * k + 1) := by
  have : (1 + k) ≠ 0 := hk.ne'
  constructor <;> field_simp <;> ring

theorem quota_passes_iff {lam κ k Q : ℝ} (hκ : 0 < κ) (hk : 1 < k) (hQ : Q ≠ 0) :
    Passes lam ((κ * Q ^ 2 * (k - 1) / (2 * (1 + k) ^ 2)) * (k * (k + 3)))
        ((κ * Q ^ 2 * (k - 1) / (2 * (1 + k) ^ 2)) * (3 * k + 1)) ↔ lam * (3 * k + 1) < k * (k + 3) := by
  have hc : 0 < κ * Q ^ 2 * (k - 1) / (2 * (1 + k) ^ 2) := by
    apply div_pos _ (by positivity)
    exact mul_pos (mul_pos hκ (by positivity)) (by linarith)
  rw [mul_comm _ (k * (k + 3)), mul_comm _ (3 * k + 1)]
  exact linear_move_iff hc

end Quotas

section X8F

noncomputable def heirF (A k β ρ v : ℝ) : ℝ := A + k * (β - v) * (1 + ρ * v)

noncomputable def giverF (A k β ρ v : ℝ) : ℝ := β * heirF A k β ρ v - k * (β - v) ^ 2 / 2

theorem heirF_of_purse {A k β θ lam τ : ℝ} (hβ : β ≠ 0) (hθ : θ ≠ 0) :
    A + (β - β * (θ * τ)) * k * (1 - τ) + lam * (τ * ((β - β * (θ * τ)) * k)) =
      heirF A k β ((lam - 1) / (β * θ)) (β * (θ * τ)) := by
  unfold heirF; field_simp; ring

theorem heirF_zero (θ A k β σ τ : ℝ) :
    heirF A k β 0 (β * (θ * τ)) = BequestFinite.heirE θ A k A k β σ τ := by
  rw [TaxSchedules.heir_alike]; unfold heirF; ring

theorem giverF_zero (θ A k β σ τ : ℝ) :
    giverF A k β 0 (β * (θ * τ)) = BequestFinite.giverE θ A k A k β σ τ := by
  rw [TaxSchedules.giver_alike]; unfold giverF heirF; ring

theorem heirF_diff (A k β ρ v v' : ℝ) :
    heirF A k β ρ v' - heirF A k β ρ v = k * (v' - v) * (ρ * β - 1 - 2 * ρ * ((v + v') / 2)) := by
  unfold heirF; ring

theorem giverF_diff (A k β ρ v v' : ℝ) :
    giverF A k β ρ v' - giverF A k β ρ v = k * (v' - v) * (ρ * β ^ 2 - (2 * ρ * β + 1) * ((v + v') / 2)) := by
  unfold giverF heirF; ring

def hm (β ρ m : ℝ) : ℝ := ρ * β - 1 - 2 * ρ * m
def gm (β ρ m : ℝ) : ℝ := ρ * β ^ 2 - (2 * ρ * β + 1) * m

theorem not_both {β ρ m : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) : ¬ (0 < hm β ρ m ∧ gm β ρ m < 0) := by
  rintro ⟨h1, h2⟩
  unfold hm at h1; unfold gm at h2
  have hc : 0 < 2 * ρ * β + 1 := by positivity
  nlinarith [mul_nonneg hρ hβ, mul_le_mul_of_nonneg_left (le_of_lt h2) (by positivity : (0 : ℝ) ≤ 2 * ρ),
    mul_lt_mul_of_pos_left h1 hc]

def BeatsF (A k β ρ lam v v' : ℝ) : Prop :=
  lam * max (-(giverF A k β ρ v' - giverF A k β ρ v)) 0 < heirF A k β ρ v' - heirF A k β ρ v ∨
    lam * max (-(heirF A k β ρ v' - heirF A k β ρ v)) 0 < giverF A k β ρ v' - giverF A k β ρ v

def BandF (β ρ lam v : ℝ) : Prop := gm β ρ v + lam * hm β ρ v ≤ 0 ∧ 0 ≤ hm β ρ v + lam * gm β ρ v

theorem beat_of {lam x y : ℝ} (hlam : 0 ≤ lam) (hsum : 0 < y + lam * x) (hxy : 0 < x → 0 ≤ y) :
    lam * max (-y) 0 < x ∨ lam * max (-x) 0 < y := by
  rcases le_or_gt x 0 with hx | hx
  · right; rw [max_eq_left (by linarith)]; linarith
  · rcases (hxy hx).lt_or_eq with hy | hy
    · right; rw [max_eq_right (by linarith), mul_zero]; exact hy
    · left; rw [← hy, neg_zero, max_self, mul_zero]; exact hx

theorem bandF_exact {A k β ρ lam v : ℝ} (hk : 0 < k) (hlam' : 0 < lam) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β)
    (hin : BandF β ρ lam v) (v' : ℝ) : ¬ BeatsF A k β ρ lam v v' := by
  have hlam : 0 ≤ lam := hlam'.le
  obtain ⟨hE, hF⟩ := hin
  have hh : hm β ρ v ≤ 0 := by
    by_contra hc; push Not at hc
    have : 0 ≤ gm β ρ v := by by_contra hg; push Not at hg; exact not_both hρ hβ ⟨hc, hg⟩
    nlinarith [mul_pos hlam' hc]
  have hg : 0 ≤ gm β ρ v := by
    by_contra hc; push Not at hc
    have : hm β ρ v ≤ 0 := by by_contra hh'; push Not at hh'; exact not_both hρ hβ ⟨hh', hc⟩
    nlinarith [mul_neg_of_pos_of_neg hlam' hc]
  unfold BeatsF
  rw [heirF_diff, giverF_diff]
  set m := (v + v') / 2
  have hc1 : 0 ≤ 2 * ρ * β + 1 := by positivity
  rcases lt_trichotomy v v' with hlt | heq | hgt
  ·
    have hd : 0 < k * (v' - v) := mul_pos hk (by linarith)
    have hmv : v ≤ m := by simp only [m]; linarith
    have h1 : ρ * β - 1 - 2 * ρ * m ≤ 0 := by
      have : hm β ρ m ≤ hm β ρ v := by unfold hm; nlinarith
      unfold hm at this hh; linarith
    have h2 : (ρ * β ^ 2 - (2 * ρ * β + 1) * m) + lam * (ρ * β - 1 - 2 * ρ * m) ≤ 0 := by
      have : gm β ρ m + lam * hm β ρ m ≤ gm β ρ v + lam * hm β ρ v := by
        unfold gm hm; nlinarith [mul_nonneg hlam hρ, mul_nonneg hc1 (sub_nonneg.2 hmv),
          mul_nonneg (mul_nonneg hlam hρ) (sub_nonneg.2 hmv)]
      unfold gm hm at this hE; linarith
    have eH : k * (v' - v) * (ρ * β - 1 - 2 * ρ * m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le h1
    have eS : k * (v' - v) * (ρ * β ^ 2 - (2 * ρ * β + 1) * m) + lam * (k * (v' - v) * (ρ * β - 1 - 2 * ρ * m)) ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hd.le h2; nlinarith
    push Not
    constructor
    · exact le_trans eH (mul_nonneg hlam (le_max_right _ _))
    · rw [max_eq_left (by linarith)]; linarith
  · subst heq; simp
  ·
    have hd : 0 < k * (v - v') := mul_pos hk (by linarith)
    have hmv : m ≤ v := by simp only [m]; linarith
    have h1 : 0 ≤ ρ * β ^ 2 - (2 * ρ * β + 1) * m := by
      have : gm β ρ v ≤ gm β ρ m := by unfold gm; nlinarith
      unfold gm at this hg; linarith
    have h2 : 0 ≤ (ρ * β - 1 - 2 * ρ * m) + lam * (ρ * β ^ 2 - (2 * ρ * β + 1) * m) := by
      have : hm β ρ v + lam * gm β ρ v ≤ hm β ρ m + lam * gm β ρ m := by
        unfold gm hm; nlinarith [mul_nonneg hlam hc1, mul_nonneg hρ (sub_nonneg.2 hmv),
          mul_nonneg (mul_nonneg hlam hc1) (sub_nonneg.2 hmv)]
      unfold gm hm at this hF; linarith
    have e1 : k * (v' - v) = -(k * (v - v')) := by ring
    rw [e1]
    have eG : -(k * (v - v')) * (ρ * β ^ 2 - (2 * ρ * β + 1) * m) ≤ 0 := by nlinarith
    have eS : -(k * (v - v')) * (ρ * β - 1 - 2 * ρ * m) + lam * (-(k * (v - v')) * (ρ * β ^ 2 - (2 * ρ * β + 1) * m)) ≤ 0 := by
      have := mul_nonneg hd.le h2; nlinarith
    push Not
    constructor
    · rw [max_eq_left (by linarith)]; linarith
    · exact le_trans eG (mul_nonneg hlam (le_max_right _ _))

theorem belowF_beaten {A k β ρ lam v : ℝ} (hk : 0 < k) (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β)
    (hE : 0 < gm β ρ v + lam * hm β ρ v) : ∃ v', BeatsF A k β ρ lam v v' := by
  set c := 2 * ρ * β + 1 + 2 * lam * ρ with hc
  have hcpos : 0 < c := by positivity
  set δ := (gm β ρ v + lam * hm β ρ v) / (2 * c) with hδ
  have hδpos : 0 < δ := div_pos hE (by positivity)
  refine ⟨v + 2 * δ, ?_⟩
  unfold BeatsF
  rw [heirF_diff, giverF_diff]
  have hm' : (v + (v + 2 * δ)) / 2 = v + δ := by ring
  rw [hm']
  have hd : 0 < k * (v + 2 * δ - v) := mul_pos hk (by linarith)
  have hEm : 0 < gm β ρ (v + δ) + lam * hm β ρ (v + δ) := by
    have e : gm β ρ (v + δ) + lam * hm β ρ (v + δ) = (gm β ρ v + lam * hm β ρ v) - c * δ := by
      unfold gm hm; rw [hc]; ring
    have e2 : c * δ = (gm β ρ v + lam * hm β ρ v) / 2 := by
      rw [hδ]; field_simp
    rw [e, e2]; linarith
  apply beat_of hlam
  · have := mul_pos hd hEm; unfold gm hm at this; nlinarith
  · intro hx
    have hpos : 0 < hm β ρ (v + δ) := by
      unfold hm; by_contra hc'; push Not at hc'
      have := mul_nonpos_of_nonneg_of_nonpos hd.le hc'; linarith
    have : 0 ≤ gm β ρ (v + δ) := by by_contra hg; push Not at hg; exact not_both hρ hβ ⟨hpos, hg⟩
    unfold gm at this; exact mul_nonneg hd.le this

theorem aboveF_beaten {A k β ρ lam v : ℝ} (hk : 0 < k) (hlam' : 0 < lam) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β)
    (hF : hm β ρ v + lam * gm β ρ v < 0) : ∃ v', BeatsF A k β ρ lam v v' := by
  set c := 2 * ρ + lam * (2 * ρ * β + 1) with hc
  have hlam : 0 ≤ lam := hlam'.le
  have hcpos : 0 < c := by positivity
  set δ := -(hm β ρ v + lam * gm β ρ v) / (2 * c) with hδ
  have hδpos : 0 < δ := div_pos (by linarith) (by positivity)
  refine ⟨v - 2 * δ, ?_⟩
  unfold BeatsF
  rw [heirF_diff, giverF_diff]
  have hm' : (v + (v - 2 * δ)) / 2 = v - δ := by ring
  rw [hm']
  have hd : 0 < k * (2 * δ) := mul_pos hk (by linarith)
  have e0 : k * (v - 2 * δ - v) = -(k * (2 * δ)) := by ring
  rw [e0]
  have hFm : hm β ρ (v - δ) + lam * gm β ρ (v - δ) < 0 := by
    have e : hm β ρ (v - δ) + lam * gm β ρ (v - δ) = (hm β ρ v + lam * gm β ρ v) + c * δ := by
      unfold gm hm; rw [hc]; ring
    have e2 : c * δ = -(hm β ρ v + lam * gm β ρ v) / 2 := by
      rw [hδ]; field_simp
    rw [e, e2]; linarith
  have hsum : 0 < -(k * (2 * δ)) * (ρ * β - 1 - 2 * ρ * (v - δ)) +
      lam * (-(k * (2 * δ)) * (ρ * β ^ 2 - (2 * ρ * β + 1) * (v - δ))) := by
    have := mul_pos hd (neg_pos.2 hFm); unfold gm hm at this; nlinarith
  have hxy : 0 < -(k * (2 * δ)) * (ρ * β ^ 2 - (2 * ρ * β + 1) * (v - δ)) →
      0 ≤ -(k * (2 * δ)) * (ρ * β - 1 - 2 * ρ * (v - δ)) := by
    intro hx
    have hneg : gm β ρ (v - δ) < 0 := by
      unfold gm; by_contra hc'; push Not at hc'
      have := mul_nonneg hd.le hc'; linarith
    have : hm β ρ (v - δ) ≤ 0 := by by_contra hh; push Not at hh; exact not_both hρ hβ ⟨hh, hneg⟩
    unfold hm at this; nlinarith
  exact (beat_of hlam hsum hxy).symm

theorem bandF_iff {β ρ lam v : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hlam : 0 < lam) :
    BandF β ρ lam v ↔
      (ρ * β ^ 2 + lam * (ρ * β - 1)) / (2 * ρ * β + 1 + 2 * lam * ρ) ≤ v ∧
        v ≤ (ρ * β - 1 + lam * ρ * β ^ 2) / (2 * ρ + lam * (2 * ρ * β + 1)) := by
  have h1 : 0 < 2 * ρ * β + 1 + 2 * lam * ρ := by positivity
  have h2 : 0 < 2 * ρ + lam * (2 * ρ * β + 1) := by positivity
  rw [div_le_iff₀ h1, le_div_iff₀ h2]
  unfold BandF gm hm
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith

theorem bandF_at_zero {β lam v : ℝ} : BandF β 0 lam v ↔ -lam ≤ v ∧ lam * v ≤ -1 := by
  unfold BandF gm hm
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith

theorem zero_in_bandF_iff {β θ lam : ℝ} (hβ : 0 < β) (hθ : 0 < θ) :
    BandF β ((lam - 1) / (β * θ)) lam 0 ↔ (lam - 1) * (β + lam) ≤ lam * θ ∧ θ ≤ (lam - 1) * (1 + lam * β) := by
  unfold BandF gm hm
  have hbt : 0 < β * θ := mul_pos hβ hθ
  have e1 : (lam - 1) / (β * θ) * β ^ 2 - (2 * ((lam - 1) / (β * θ)) * β + 1) * 0 +
      lam * ((lam - 1) / (β * θ) * β - 1 - 2 * ((lam - 1) / (β * θ)) * 0) =
      ((lam - 1) * (β + lam) - lam * θ) / θ := by field_simp; ring
  have e2 : (lam - 1) / (β * θ) * β - 1 - 2 * ((lam - 1) / (β * θ)) * 0 +
      lam * ((lam - 1) / (β * θ) * β ^ 2 - (2 * ((lam - 1) / (β * θ)) * β + 1) * 0) =
      ((lam - 1) * (1 + lam * β) - θ) / θ := by field_simp; ring
  rw [e1, e2, div_nonpos_iff, div_nonneg_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · linarith
    · rcases h2 with ⟨h, _⟩ | ⟨_, h⟩
      · linarith
      · linarith
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inr ⟨by linarith, hθ.le⟩, Or.inl ⟨by linarith, hθ.le⟩⟩

theorem bandF_subsidy_iff {β θ lam ρ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hlam : 1 ≤ lam)
    (hρ : ρ = (lam - 1) / (β * θ)) :
    (ρ * β - 1 + lam * ρ * β ^ 2) / (2 * ρ + lam * (2 * ρ * β + 1)) < 0 ↔ (lam - 1) * (1 + lam * β) < θ := by
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact div_nonneg (by linarith) (by positivity)
  have hden : 0 < 2 * ρ + lam * (2 * ρ * β + 1) := by positivity
  have e : ρ * β - 1 + lam * ρ * β ^ 2 = ((lam - 1) * (1 + lam * β) - θ) / θ := by
    rw [hρ]; field_simp; ring
  rw [div_lt_iff₀ hden, zero_mul, e, div_lt_iff₀ hθ, zero_mul]
  constructor <;> intro h <;> linarith

theorem bandF_tax_iff {β θ lam ρ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hlam : 1 ≤ lam)
    (hρ : ρ = (lam - 1) / (β * θ)) :
    0 < (ρ * β ^ 2 + lam * (ρ * β - 1)) / (2 * ρ * β + 1 + 2 * lam * ρ) ↔ lam * θ < (lam - 1) * (β + lam) := by
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact div_nonneg (by linarith) (by positivity)
  have hden : 0 < 2 * ρ * β + 1 + 2 * lam * ρ := by positivity
  have e : ρ * β ^ 2 + lam * (ρ * β - 1) = ((lam - 1) * (β + lam) - lam * θ) / θ := by
    rw [hρ]; field_simp; ring
  rw [lt_div_iff₀ hden, zero_mul, e, lt_div_iff₀ hθ, zero_mul]
  constructor <;> intro h <;> linarith

end X8F

section I67

open Lex.BenchmarkGapsII

noncomputable def xImp (a p e : ℝ) : ℝ := (2 * a * e - p * (4 * e + 1)) / (2 * e * (2 * e + 1))

noncomputable def xInn (a p e : ℝ) : ℝ := (2 * a * e + p) / (2 * e * (2 * e + 1))

noncomputable def xCo (a e : ℝ) : ℝ := a / (e + 1)

theorem i67_nash {a p e : ℝ} (he : 0 < e) :
    e * xImp a p e = 1 / 2 * (a - (1 / 2 * xImp a p e + 1 / 2 * xInn a p e)) - p * (1 - 0) ∧
      e * xInn a p e = 1 / 2 * (a - (1 / 2 * xImp a p e + 1 / 2 * xInn a p e)) - p * (1 - 1) := by
  unfold xImp xInn
  have : 2 * e + 1 ≠ 0 := by positivity
  have : e ≠ 0 := he.ne'
  constructor <;> field_simp <;> ring

theorem i67_opt {a e : ℝ} (he : 0 < e) : e * xCo a e = a - (1 / 2 * xCo a e + 1 / 2 * xCo a e) := by
  unfold xCo; have : e + 1 ≠ 0 := by positivity
  field_simp; ring

noncomputable def den (e : ℝ) : ℝ := 16 * e * (e + 1) * (2 * e + 1) ^ 2

noncomputable def nImp (a p e : ℝ) : ℝ :=
  4 * a ^ 2 * e ^ 3 - 4 * a * p * (4 * e ^ 3 + 3 * e ^ 2 + e) - p ^ 2 * (16 * e ^ 3 + 28 * e ^ 2 + 15 * e + 3)

noncomputable def nInn (a p e : ℝ) : ℝ :=
  4 * a ^ 2 * e ^ 3 + 4 * a * p * (8 * e ^ 3 + 7 * e ^ 2 + e) + p ^ 2 * (32 * e ^ 3 + 60 * e ^ 2 + 33 * e + 5)

theorem i67_importer {a p e : ℝ} (he : 0 < e) :
    polWj a p (1 / 2) e 0 (1 / 2 * xCo a e + 1 / 2 * xCo a e) (xCo a e) -
        polWj a p (1 / 2) e 0 (1 / 2 * xImp a p e + 1 / 2 * xInn a p e) (xImp a p e) = nImp a p e / den e := by
  unfold polWj IPII.benefit xCo xImp xInn nImp den
  have : 2 * e + 1 ≠ 0 := by positivity
  have : e + 1 ≠ 0 := by positivity
  have : e ≠ 0 := he.ne'
  field_simp; ring

theorem i67_innovator {a p e : ℝ} (he : 0 < e) :
    polWj a p (1 / 2) e 1 (1 / 2 * xCo a e + 1 / 2 * xCo a e) (xCo a e) -
        polWj a p (1 / 2) e 1 (1 / 2 * xImp a p e + 1 / 2 * xInn a p e) (xInn a p e) = nInn a p e / den e := by
  unfold polWj IPII.benefit xCo xImp xInn nInn den
  have : 2 * e + 1 ≠ 0 := by positivity
  have : e + 1 ≠ 0 := by positivity
  have : e ≠ 0 := he.ne'
  field_simp; ring

theorem i67_innovator_gains {a p e : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (he : 0 < e) : 0 < nInn a p e / den e := by
  unfold nInn den; positivity

theorem i67_passes_iff {lam a p e : ℝ} (he : 0 < e) :
    Passes lam (nInn a p e / den e) (-(nImp a p e / den e)) ↔ lam * (-nImp a p e) < nInn a p e := by
  have hd : 0 < den e := by unfold den; positivity
  have e1 : -(nImp a p e / den e) = (-nImp a p e) * (1 / den e) := by ring
  have e2 : nInn a p e / den e = nInn a p e * (1 / den e) := by ring
  rw [e1, e2]
  exact linear_move_iff (by positivity)

end I67

end Lex.LambdaRatiosIII
