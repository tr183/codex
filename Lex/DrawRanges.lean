import Lex.ChooserFacts

open Set

namespace Lex.DrawRanges

def Beats (V : (ℝ → ℝ) → ℝ → ℝ) (u t : ℝ) : Prop :=
  (∀ φ, Chooser φ → V φ t ≤ V φ u) ∧ ∃ φ, Chooser φ ∧ V φ t < V φ u

def Permitted (V : (ℝ → ℝ) → ℝ → ℝ) (t : ℝ) : Prop :=
  t ∈ Icc (0 : ℝ) 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1, ¬ Beats V u t

noncomputable def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clamp01_mem (x : ℝ) : clamp01 x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp01_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01 x = x := by
  unfold clamp01; rw [min_eq_right h1, max_eq_right h0]

theorem clamp01_le_iff_of_lt_one {x t : ℝ} (ht : t < 1) : clamp01 x ≤ t ↔ max 0 x ≤ t := by
  unfold clamp01
  constructor
  · intro h
    refine max_le (le_trans (le_max_left _ _) h) ?_
    rcases le_total 1 x with hx | hx
    · rw [min_eq_left hx] at h; exact absurd (le_trans (le_max_right _ _) h) (not_le.2 ht)
    · rw [min_eq_right hx] at h; exact le_trans (le_max_right _ _) h
  · intro h
    exact max_le (le_trans (le_max_left _ _) h) (le_trans (min_le_right _ _) (le_trans (le_max_right _ _) h))

theorem le_of_clamp01_le {x t : ℝ} (h : clamp01 x ≤ t) (ht : t < 1) : x ≤ t :=
  le_trans (le_max_right _ _) ((clamp01_le_iff_of_lt_one ht).1 h)

theorem lt_of_lt_clamp01 {x t : ℝ} (h : t < clamp01 x) (ht : 0 ≤ t) : t < x := by
  by_contra hx
  push Not at hx
  have : clamp01 x ≤ t := by
    unfold clamp01
    exact max_le ht (le_trans (min_le_right _ _) hx)
  linarith

noncomputable def twoVal (K : (ℝ → ℝ) → ℝ) (s₁ b₁ d₁ s₂ b₂ d₂ : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  K φ + s₁ * φ (b₁ + t * d₁) + s₂ * φ (b₂ - t * d₂)

noncomputable def cross (b₁ d₁ b₂ d₂ : ℝ) : ℝ := (b₂ - b₁) / (d₁ + d₂)

section TwoGroup

variable {K : (ℝ → ℝ) → ℝ} {s₁ b₁ d₁ s₂ b₂ d₂ : ℝ}

theorem twoVal_id_sub (u t : ℝ) :
    twoVal K s₁ b₁ d₁ s₂ b₂ d₂ id u - twoVal K s₁ b₁ d₁ s₂ b₂ d₂ id t = (u - t) * (s₁ * d₁ - s₂ * d₂) := by
  simp only [twoVal, id]; ring

theorem le_cross_iff (hd : 0 < d₁ + d₂) {t : ℝ} : t ≤ cross b₁ d₁ b₂ d₂ ↔ b₁ + t * d₁ ≤ b₂ - t * d₂ := by
  unfold cross
  rw [le_div_iff₀ hd]
  constructor <;> intro h <;> linarith

theorem cross_le_iff (hd : 0 < d₁ + d₂) {t : ℝ} : cross b₁ d₁ b₂ d₂ ≤ t ↔ b₂ - t * d₂ ≤ b₁ + t * d₁ := by
  unfold cross
  rw [div_le_iff₀ hd]
  constructor <;> intro h <;> linarith

theorem weak_up (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (htot : s₂ * d₂ ≤ s₁ * d₁) {t u : ℝ}
    (htu : t ≤ u) (hu : b₁ + u * d₁ ≤ b₂ - u * d₂) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    twoVal K s₁ b₁ d₁ s₂ b₂ d₂ φ t ≤ twoVal K s₁ b₁ d₁ s₂ b₂ d₂ φ u := by
  have h := Chooser.gain_loss_weighted hφ (α := s₂) (β := s₁) (x₁ := b₂ - u * d₂) (y₁ := b₂ - t * d₂)
    (x₂ := b₁ + u * d₁) (y₂ := b₁ + t * d₁) hs₂ hs₁ (by nlinarith) (by nlinarith) hu (by nlinarith)
  simp only [twoVal]; linarith

theorem weak_down (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (htot : s₁ * d₁ ≤ s₂ * d₂) {t u : ℝ}
    (hut : u ≤ t) (hu : b₂ - u * d₂ ≤ b₁ + u * d₁) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    twoVal K s₁ b₁ d₁ s₂ b₂ d₂ φ t ≤ twoVal K s₁ b₁ d₁ s₂ b₂ d₂ φ u := by
  have h := Chooser.gain_loss_weighted hφ (α := s₁) (β := s₂) (x₁ := b₁ + u * d₁) (y₁ := b₁ + t * d₁)
    (x₂ := b₂ - u * d₂) (y₂ := b₂ - t * d₂) hs₁ hs₂ (by nlinarith) (by nlinarith) hu (by nlinarith)
  simp only [twoVal]; linarith

theorem cautious_second (hs₂ : 0 < s₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 < d₂) {t u : ℝ} (htu : t < u)
    (ht : b₂ - t * d₂ ≤ b₁ + t * d₁) :
    twoVal K s₁ b₁ d₁ s₂ b₂ d₂ (fun x => min x (b₂ - t * d₂)) u <
      twoVal K s₁ b₁ d₁ s₂ b₂ d₂ (fun x => min x (b₂ - t * d₂)) t := by
  simp only [twoVal]
  rw [min_eq_right (by nlinarith : b₂ - t * d₂ ≤ b₁ + u * d₁), min_eq_left (by nlinarith : b₂ - u * d₂ ≤ b₂ - t * d₂),
    min_eq_right ht, min_self]
  nlinarith [mul_pos hs₂ (mul_pos (sub_pos.2 htu) hd₂)]

theorem cautious_first (hs₁ : 0 < s₁) (hd₁ : 0 < d₁) (hd₂ : 0 ≤ d₂) {t u : ℝ} (hut : u < t)
    (ht : b₁ + t * d₁ ≤ b₂ - t * d₂) :
    twoVal K s₁ b₁ d₁ s₂ b₂ d₂ (fun x => min x (b₁ + t * d₁)) u <
      twoVal K s₁ b₁ d₁ s₂ b₂ d₂ (fun x => min x (b₁ + t * d₁)) t := by
  simp only [twoVal]
  rw [min_eq_left (by nlinarith : b₁ + u * d₁ ≤ b₁ + t * d₁), min_eq_right (by nlinarith : b₁ + t * d₁ ≤ b₂ - u * d₂),
    min_self, min_eq_right ht]
  nlinarith [mul_pos hs₁ (mul_pos (sub_pos.2 hut) hd₁)]

theorem twoGroup_permitted_iff (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (htot : s₂ * d₂ < s₁ * d₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (twoVal K s₁ b₁ d₁ s₂ b₂ d₂) t ↔ clamp01 (cross b₁ d₁ b₂ d₂) ≤ t := by
  have hd : 0 < d₁ + d₂ := by linarith
  constructor
  · rintro ⟨-, hno⟩
    by_contra hlt
    push Not at hlt
    set u := clamp01 (cross b₁ d₁ b₂ d₂)
    have hu := clamp01_mem (cross b₁ d₁ b₂ d₂)
    have hcr : u ≤ cross b₁ d₁ b₂ d₂ := by
      have := lt_of_lt_clamp01 hlt ht.1
      unfold u clamp01
      have h0 : 0 < min 1 (cross b₁ d₁ b₂ d₂) := lt_min (by linarith [ht.2, hu.2]) (by linarith [ht.1])
      rw [max_eq_right h0.le]; exact min_le_right _ _
    refine hno u hu ⟨fun φ hφ => weak_up hs₁.le hs₂.le hd₁.le hd₂.le htot.le hlt.le ((le_cross_iff hd).1 hcr) hφ,
      id, chooser_id, ?_⟩
    have := twoVal_id_sub (K := K) (s₁ := s₁) (b₁ := b₁) (d₁ := d₁) (s₂ := s₂) (b₂ := b₂) (d₂ := d₂) u t
    nlinarith
  · intro h0
    refine ⟨ht, fun u hu ⟨hweak, φ, hφ, hstr⟩ => ?_⟩
    rcases lt_trichotomy u t with hut | rfl | htu
    · have h1 := hweak id chooser_id
      have := twoVal_id_sub (K := K) (s₁ := s₁) (b₁ := b₁) (d₁ := d₁) (s₂ := s₂) (b₂ := b₂) (d₂ := d₂) u t
      nlinarith
    · exact lt_irrefl _ hstr
    · have ht1 : t < 1 := lt_of_lt_of_le htu hu.2
      have hT := (cross_le_iff hd).1 (le_of_clamp01_le h0 ht1)
      have h1 := hweak _ (chooser_min (b₂ - t * d₂))
      have h2 := cautious_second (K := K) (s₁ := s₁) hs₂ hd₁.le hd₂ htu hT
      linarith

theorem twoGroup_permitted_iff_of_lt (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (htot : s₁ * d₁ < s₂ * d₂) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (twoVal K s₁ b₁ d₁ s₂ b₂ d₂) t ↔ t ≤ clamp01 (cross b₁ d₁ b₂ d₂) := by
  have hd : 0 < d₁ + d₂ := by linarith
  constructor
  · rintro ⟨-, hno⟩
    by_contra hlt
    push Not at hlt
    set u := clamp01 (cross b₁ d₁ b₂ d₂)
    have hu := clamp01_mem (cross b₁ d₁ b₂ d₂)
    have hcr : cross b₁ d₁ b₂ d₂ ≤ u := le_of_clamp01_le le_rfl (lt_of_lt_of_le hlt ht.2)
    refine hno u hu ⟨fun φ hφ => weak_down hs₁.le hs₂.le hd₁.le hd₂.le htot.le hlt.le ((cross_le_iff hd).1 hcr) hφ,
      id, chooser_id, ?_⟩
    have := twoVal_id_sub (K := K) (s₁ := s₁) (b₁ := b₁) (d₁ := d₁) (s₂ := s₂) (b₂ := b₂) (d₂ := d₂) u t
    nlinarith
  · intro h0
    refine ⟨ht, fun u hu ⟨hweak, φ, hφ, hstr⟩ => ?_⟩
    rcases lt_trichotomy u t with hut | rfl | htu
    · have ht0 : u < clamp01 (cross b₁ d₁ b₂ d₂) := lt_of_lt_of_le hut h0
      have hT : t ≤ cross b₁ d₁ b₂ d₂ := by
        by_contra hc
        push Not at hc
        have : clamp01 (cross b₁ d₁ b₂ d₂) ≤ t := by
          unfold clamp01; exact max_le ht.1 (le_trans (min_le_right _ _) hc.le)
        have hle : clamp01 (cross b₁ d₁ b₂ d₂) = t := le_antisymm this h0
        have hc' : cross b₁ d₁ b₂ d₂ < clamp01 (cross b₁ d₁ b₂ d₂) := by rw [hle]; exact hc
        have : 0 < clamp01 (cross b₁ d₁ b₂ d₂) := lt_of_le_of_lt hu.1 ht0
        unfold clamp01 at hc' this
        rcases le_total 0 (min 1 (cross b₁ d₁ b₂ d₂)) with hm | hm
        · rw [max_eq_right hm] at hc'; exact absurd (min_le_right _ _) (not_le.2 hc')
        · rw [max_eq_left hm] at this; exact lt_irrefl _ this
      have h1 := hweak _ (chooser_min (b₁ + t * d₁))
      have h2 := cautious_first (K := K) (s₂ := s₂) (b₂ := b₂) hs₁ hd₁ hd₂.le hut ((le_cross_iff hd).1 hT)
      linarith
    · exact lt_irrefl _ hstr
    · have h1 := hweak id chooser_id
      have := twoVal_id_sub (K := K) (s₁ := s₁) (b₁ := b₁) (d₁ := d₁) (s₂ := s₂) (b₂ := b₂) (d₂ := d₂) u t
      nlinarith

theorem twoGroup_permitted_iff_of_eq (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (htot : s₁ * d₁ = s₂ * d₂) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (twoVal K s₁ b₁ d₁ s₂ b₂ d₂) t ↔ t = clamp01 (cross b₁ d₁ b₂ d₂) := by
  have hd : 0 < d₁ + d₂ := by linarith
  set t₀ := clamp01 (cross b₁ d₁ b₂ d₂) with ht₀
  have hm := clamp01_mem (cross b₁ d₁ b₂ d₂)

  have hge : t₀ < 1 → cross b₁ d₁ b₂ d₂ ≤ t₀ := fun h => le_of_clamp01_le le_rfl h
  have hle : 0 < t₀ → t₀ ≤ cross b₁ d₁ b₂ d₂ := by
    intro h
    rw [ht₀] at h ⊢
    unfold clamp01 at h ⊢
    rcases le_total 0 (min 1 (cross b₁ d₁ b₂ d₂)) with hm' | hm'
    · rw [max_eq_right hm']; exact min_le_right _ _
    · rw [max_eq_left hm'] at h; exact absurd h (lt_irrefl _)
  constructor
  · rintro ⟨-, hno⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    ·
      have hpos : 0 < t₀ := lt_of_le_of_lt ht.1 hlt
      have hcr := (le_cross_iff hd).1 (hle hpos)
      refine hno t₀ hm ⟨fun φ hφ => weak_up hs₁.le hs₂.le hd₁.le hd₂.le htot.symm.le hlt.le hcr hφ, _,
        chooser_min (b₁ + t₀ * d₁), ?_⟩
      exact cautious_first (K := K) (s₂ := s₂) (b₂ := b₂) hs₁ hd₁ hd₂.le hlt hcr
    ·
      have hlt1 : t₀ < 1 := lt_of_lt_of_le hgt ht.2
      have hcr := (cross_le_iff hd).1 (hge hlt1)
      refine hno t₀ hm ⟨fun φ hφ => weak_down hs₁.le hs₂.le hd₁.le hd₂.le htot.le hgt.le hcr hφ, _,
        chooser_min (b₂ - t₀ * d₂), ?_⟩
      exact cautious_second (K := K) (s₁ := s₁) (b₁ := b₁) hs₂ hd₁.le hd₂ hgt hcr
  · rintro rfl
    refine ⟨hm, fun u hu ⟨hweak, φ, hφ, hstr⟩ => ?_⟩
    rcases lt_trichotomy u t₀ with hut | rfl | htu
    · have hpos : 0 < t₀ := lt_of_le_of_lt hu.1 hut
      have h1 := hweak _ (chooser_min (b₁ + t₀ * d₁))
      have h2 := cautious_first (K := K) (s₂ := s₂) (b₂ := b₂) hs₁ hd₁ hd₂.le hut
        ((le_cross_iff hd).1 (hle hpos))
      linarith
    · exact lt_irrefl _ hstr
    · have hlt1 : t₀ < 1 := lt_of_lt_of_le htu hu.2
      have h1 := hweak _ (chooser_min (b₂ - t₀ * d₂))
      have h2 := cautious_second (K := K) (s₁ := s₁) (b₁ := b₁) hs₂ hd₁.le hd₂ htu
        ((cross_le_iff hd).1 (hge hlt1))
      linarith

theorem twoGroup_all_permitted (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (htot : s₂ * d₂ < s₁ * d₁) (hb : b₂ ≤ b₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (twoVal K s₁ b₁ d₁ s₂ b₂ d₂) t := by
  rw [twoGroup_permitted_iff hs₁ hs₂ hd₁ hd₂ htot ht]
  have : cross b₁ d₁ b₂ d₂ ≤ 0 := by
    unfold cross; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  unfold clamp01
  exact max_le ht.1 (le_trans (min_le_right _ _) (le_trans this ht.1))

theorem beats_of_gt_of_lt (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (htot : s₁ * d₁ < s₂ * d₂) {t : ℝ} (ht1 : t ≤ 1) (hlt : clamp01 (cross b₁ d₁ b₂ d₂) < t) :
    Beats (twoVal K s₁ b₁ d₁ s₂ b₂ d₂) (clamp01 (cross b₁ d₁ b₂ d₂)) t := by
  have hd : 0 < d₁ + d₂ := by linarith
  have hcr : cross b₁ d₁ b₂ d₂ ≤ clamp01 (cross b₁ d₁ b₂ d₂) := le_of_clamp01_le le_rfl (lt_of_lt_of_le hlt ht1)
  refine ⟨fun φ hφ => weak_down hs₁.le hs₂.le hd₁.le hd₂.le htot.le hlt.le ((cross_le_iff hd).1 hcr) hφ,
    id, chooser_id, ?_⟩
  have := twoVal_id_sub (K := K) (s₁ := s₁) (b₁ := b₁) (d₁ := d₁) (s₂ := s₂) (b₂ := b₂) (d₂ := d₂)
    (clamp01 (cross b₁ d₁ b₂ d₂)) t
  nlinarith

end TwoGroup

noncomputable def splitVal (W a b e L : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  a * φ (W - t * L) + b * t * φ W + b * (1 - t) * φ (W - e)

section Split

variable {W a b e L : ℝ}

theorem splitVal_id_sub (u t : ℝ) : splitVal W a b e L id u - splitVal W a b e L id t = (u - t) * (b * e - a * L) := by
  simp only [splitVal, id]; ring

theorem splitVal_cautious_sub (hL : 0 < L) {t u : ℝ} (ht : 0 ≤ t) (htu : t < u) :
    splitVal W a b e L (fun x => min x (W - t * L)) t - splitVal W a b e L (fun x => min x (W - t * L)) u =
      (u - t) * (a * L - b * max 0 (e - t * L)) := by
  simp only [splitVal]
  rw [min_self, min_eq_left (by nlinarith : W - u * L ≤ W - t * L), min_eq_right (by nlinarith : W - t * L ≤ W)]
  rcases le_total (t * L) e with h | h
  · rw [min_eq_left (by linarith : W - e ≤ W - t * L), max_eq_right (by linarith : (0 : ℝ) ≤ e - t * L)]; ring
  · rw [min_eq_right (by linarith : W - t * L ≤ W - e), max_eq_left (by linarith : e - t * L ≤ 0)]; ring

theorem split_permitted_iff (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (heL : e < L) (htot : a * L < b * e) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (splitVal W a b e L) t ↔ e / L - a / b < t := by
  have he : 0 < e := by
    by_contra h; push Not at h; nlinarith
  constructor
  · rintro ⟨-, hno⟩
    by_contra hle
    push Not at hle

    set u := e / L with hu
    have huL : u * L = e := by rw [hu]; field_simp
    have hu1 : u ≤ 1 := by rw [hu, div_le_one hL]; exact heL.le
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    have hab : 0 < a / b := div_pos ha hb
    have htu : t < u := by linarith
    have hkey : a ≤ b * (u - t) := by
      have : a / b ≤ u - t := by linarith
      rw [div_le_iff₀ hb] at this; linarith
    refine hno u ⟨hu0, hu1⟩ ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · have hA : 0 ≤ φ (W - t * L) - φ (W - e) := sub_nonneg.2 (hφ.1 (by nlinarith))
      have hB : 0 ≤ φ W - φ (W - t * L) := sub_nonneg.2 (hφ.1 (by nlinarith [ht.1]))
      simp only [splitVal]
      rw [huL]
      nlinarith [mul_le_mul_of_nonneg_right hkey hA, mul_nonneg (by linarith : (0 : ℝ) ≤ b * (u - t)) hB]
    · have := splitVal_id_sub (W := W) (a := a) (b := b) (e := e) (L := L) u t
      nlinarith
  · intro hθ
    refine ⟨ht, fun u hu ⟨hweak, φ, hφ, hstr⟩ => ?_⟩
    rcases lt_trichotomy u t with hut | rfl | htu
    · have h1 := hweak id chooser_id
      have := splitVal_id_sub (W := W) (a := a) (b := b) (e := e) (L := L) u t
      nlinarith
    · exact lt_irrefl _ hstr
    · have h1 := hweak _ (chooser_min (W - t * L))
      have h2 := splitVal_cautious_sub (W := W) (a := a) (b := b) (e := e) hL ht.1 htu
      have h3 : 0 < a * L - b * max 0 (e - t * L) := by
        rcases le_total (e - t * L) 0 with h | h
        · rw [max_eq_left h]; nlinarith
        · rw [max_eq_right h]
          have : e / L - a / b < t := hθ
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hL] at this
          have h' : (a / b) * L * b = a * L := by field_simp
          nlinarith [mul_lt_mul_of_pos_right this hb]
      nlinarith

theorem split_all_permitted (hb : 0 < b) (hL : 0 < L) (hLe : L < e) (htot : b * e < a * L) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Permitted (splitVal W a b e L) t := by
  refine ⟨ht, fun u hu ⟨hweak, φ, hφ, hstr⟩ => ?_⟩
  rcases lt_trichotomy u t with hut | rfl | htu
  ·
    have h1 := hweak _ (chooser_min (W - t * L))
    have h2 : splitVal W a b e L (fun x => min x (W - t * L)) u < splitVal W a b e L (fun x => min x (W - t * L)) t := by
      simp only [splitVal]
      rw [min_self, min_eq_right (by nlinarith [hu.1] : W - t * L ≤ W - u * L),
        min_eq_right (by nlinarith [hu.1] : W - t * L ≤ W), min_eq_left (by nlinarith [ht.2] : W - e ≤ W - t * L)]
      have h5 : 0 < e - t * L := by nlinarith [ht.2]
      nlinarith [mul_pos (mul_pos hb (sub_pos.2 hut)) h5]
    linarith
  · exact lt_irrefl _ hstr
  · have h1 := hweak id chooser_id
    have := splitVal_id_sub (W := W) (a := a) (b := b) (e := e) (L := L) u t
    nlinarith

end Split

noncomputable def drawVal {n : ℕ} (w A B : Fin n → ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * φ (t * A i + (1 - t) * B i)

noncomputable def Conviction.V (q g D H : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  drawVal ![q / 2, q / 2, (1 - q) / 2, (1 - q) / 2] ![-g, 0, -g - D, 0] ![-g, -H, -g, 0]

theorem Conviction.V_eq (q g D H : ℝ) :
    Conviction.V q g D H = twoVal (fun φ => q / 2 * φ (-g) + (1 - q) / 2 * φ 0) (q / 2) (-H) H ((1 - q) / 2) (-g) D := by
  funext φ u
  simp only [Conviction.V, drawVal, twoVal, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show u * -g + (1 - u) * -g = -g by ring, show u * 0 + (1 - u) * -H = -H + u * H by ring,
    show u * (-g - D) + (1 - u) * -g = -g - u * D by ring, show u * 0 + (1 - u) * (0 : ℝ) = 0 by ring]
  ring

theorem Conviction.permitted_iff {q g D H : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hD : 0 < D) (hH : 0 < H)
    (hev : (1 - q) * D < q * H) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Permitted (Conviction.V q g D H) u ↔ clamp01 ((H - g) / (D + H)) ≤ u := by
  rw [Conviction.V_eq, twoGroup_permitted_iff (by linarith) (by linarith) hH hD (by nlinarith) hu]
  unfold cross
  rw [show (-g - -H) / (H + D) = (H - g) / (D + H) by ring_nf]

theorem Conviction.acquittal_permitted_iff {q g D H : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hD : 0 < D) (hH : 0 < H)
    (hev : (1 - q) * D < q * H) : Permitted (Conviction.V q g D H) 0 ↔ H ≤ g := by
  rw [Conviction.permitted_iff hq0 hq1 hD hH hev ⟨le_rfl, zero_le_one⟩]
  have hDH : 0 < D + H := by linarith
  unfold clamp01
  constructor
  · intro h
    have h' : min 1 ((H - g) / (D + H)) ≤ 0 := le_trans (le_max_right _ _) h
    rcases le_total 1 ((H - g) / (D + H)) with h1 | h1
    · rw [min_eq_left h1] at h'; linarith
    · rw [min_eq_right h1, div_nonpos_iff] at h'
      rcases h' with ⟨_, h2⟩ | ⟨h2, _⟩
      · linarith
      · linarith
  · intro h
    exact max_le le_rfl (le_trans (min_le_right _ _) (div_nonpos_of_nonpos_of_nonneg (by linarith) hDH.le))

theorem Conviction.example_permitted_iff {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Permitted (Conviction.V (3 / 4) 0 2 1) u ↔ 1 / 3 ≤ u := by
  rw [Conviction.permitted_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu,
    clamp01_of_mem (by norm_num) (by norm_num)]
  norm_num

noncomputable def Retreat.V (F f c δ : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  drawVal ![F, F, 1 - F, 1 - F] ![0, δ - c, 0, δ - c] ![-f, δ, 0, δ]

theorem Retreat.V_eq (F f c δ : ℝ) :
    Retreat.V F f c δ = twoVal (fun φ => (1 - F) * φ 0) F (-f) f 1 δ c := by
  funext φ t
  simp only [Retreat.V, drawVal, twoVal, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show t * 0 + (1 - t) * -f = -f + t * f by ring, show t * (δ - c) + (1 - t) * δ = δ - t * c by ring,
    show t * 0 + (1 - t) * (0 : ℝ) = 0 by ring]
  ring

theorem Retreat.permitted_iff {F f c δ : ℝ} (hF : 0 < F) (hf : 0 < f) (hc : 0 < c) (htot : F * f < c) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (Retreat.V F f c δ) t ↔ t ≤ clamp01 ((f + δ) / (f + c)) := by
  rw [Retreat.V_eq, twoGroup_permitted_iff_of_lt hF one_pos hf hc (by linarith) ht]
  unfold cross
  rw [show (δ - -f) / (f + c) = (f + δ) / (f + c) by ring_nf]

theorem Retreat.duty_permitted_iff {F f c δ : ℝ} (hF : 0 < F) (hf : 0 < f) (hc : 0 < c) (htot : F * f < c) :
    Permitted (Retreat.V F f c δ) 1 ↔ c ≤ δ := by
  rw [Retreat.permitted_iff hF hf hc htot ⟨zero_le_one, le_rfl⟩]
  have hfc : 0 < f + c := by linarith
  unfold clamp01
  constructor
  · intro h
    have h' : 1 ≤ min 1 ((f + δ) / (f + c)) := by
      rcases le_total 0 (min 1 ((f + δ) / (f + c))) with hm | hm
      · rwa [max_eq_right hm] at h
      · rw [max_eq_left hm] at h; linarith
    have := le_trans h' (min_le_right _ _)
    rw [le_div_iff₀ hfc] at this; linarith
  · intro h
    have : 1 ≤ (f + δ) / (f + c) := by rw [le_div_iff₀ hfc]; linarith
    rw [min_eq_left this, max_eq_right zero_le_one]

noncomputable def Precaution.V (p g c d : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  drawVal ![p, 1 - p, p, 1 - p] ![-g, -g, -c, -c] ![-g - d, -g, 0, 0]

theorem Precaution.V_eq (p g c d : ℝ) :
    Precaution.V p g c d = twoVal (fun φ => (1 - p) * φ (-g)) p (-g - d) d 1 0 c := by
  funext φ t
  simp only [Precaution.V, drawVal, twoVal, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show t * -g + (1 - t) * (-g - d) = -g - d + t * d by ring, show t * -g + (1 - t) * -g = -g by ring,
    show t * -c + (1 - t) * (0 : ℝ) = 0 - t * c by ring]
  ring

theorem Precaution.permitted_iff {p g c d : ℝ} (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (Precaution.V p g c d) t ↔ t ≤ clamp01 ((g + d) / (c + d)) := by
  rw [Precaution.V_eq, twoGroup_permitted_iff_of_lt hp one_pos hd hc (by linarith) ht]
  unfold cross
  rw [show (0 - (-g - d)) / (d + c) = (g + d) / (c + d) by ring_nf]

theorem Precaution.certain_permitted_iff {p g c d : ℝ} (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) :
    Permitted (Precaution.V p g c d) 1 ↔ c ≤ g := by
  rw [Precaution.permitted_iff hp hc hd htot ⟨zero_le_one, le_rfl⟩]
  have hcd : 0 < c + d := by linarith
  unfold clamp01
  constructor
  · intro h
    have h' : 1 ≤ min 1 ((g + d) / (c + d)) := by
      rcases le_total 0 (min 1 ((g + d) / (c + d))) with hm | hm
      · rwa [max_eq_right hm] at h
      · rw [max_eq_left hm] at h; linarith
    have := le_trans h' (min_le_right _ _)
    rw [le_div_iff₀ hcd] at this; linarith
  · intro h
    have : 1 ≤ (g + d) / (c + d) := by rw [le_div_iff₀ hcd]; linarith
    rw [min_eq_left this, max_eq_right zero_le_one]

theorem Precaution.example_K56 {p t : ℝ} (hp : 0 < p) (hpd : p * 3 < 4) (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (Precaution.V p 0 4 3) t ↔ t ≤ 3 / 7 := by
  rw [Precaution.permitted_iff hp (by norm_num) (by norm_num) hpd ht, clamp01_of_mem (by norm_num) (by norm_num)]
  norm_num

theorem Precaution.example_record {p t : ℝ} (hp : 0 < p) (hpd : p * 3 < 2) (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (Precaution.V p 0 2 3) t ↔ t ≤ 3 / 5 := by
  rw [Precaution.permitted_iff hp (by norm_num) (by norm_num) hpd ht, clamp01_of_mem (by norm_num) (by norm_num)]
  norm_num

theorem Precaution.example_K2 {p t : ℝ} (hp : 0 < p) (hpd : p * 2 < 3) (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (Precaution.V p 0 3 2) t ↔ t ≤ 2 / 5 := by
  rw [Precaution.permitted_iff hp (by norm_num) (by norm_num) hpd ht, clamp01_of_mem (by norm_num) (by norm_num)]
  norm_num

noncomputable def Withdrawal.V (σA σD a d : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  drawVal ![σA, σD] ![0, -d] ![-a, 0]

theorem Withdrawal.V_eq (σA σD a d : ℝ) : Withdrawal.V σA σD a d = twoVal (fun _ => 0) σA (-a) a σD 0 d := by
  funext φ t
  simp only [Withdrawal.V, drawVal, twoVal, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show t * 0 + (1 - t) * -a = -a + t * a by ring, show t * -d + (1 - t) * (0 : ℝ) = 0 - t * d by ring]
  ring

theorem Withdrawal.permitted_iff {σA σD a d : ℝ} (hA : 0 < σA) (hD : 0 < σD) (ha : 0 < a) (hd : 0 < d)
    (htot : σA * a < σD * d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (Withdrawal.V σA σD a d) t ↔ t ≤ a / (a + d) := by
  rw [Withdrawal.V_eq, twoGroup_permitted_iff_of_lt hA hD ha hd htot ht]
  unfold cross
  rw [show (0 - -a) / (a + d) = a / (a + d) by ring_nf]
  rw [clamp01_of_mem (by positivity) (by rw [div_le_one (by linarith)]; linarith)]

theorem Withdrawal.duty_beaten {σA σD a d : ℝ} (hA : 0 < σA) (hD : 0 < σD) (ha : 0 < a) (hd : 0 < d)
    (htot : σA * a < σD * d) {t : ℝ} (ht0 : 0 ≤ t) (ht : 1 - d / a ≤ t) (ht1 : t < 1) :
    Beats (Withdrawal.V σA σD a d) t 1 := by
  rw [Withdrawal.V_eq]
  have hx1 : -d ≤ -a + t * a := by
    have : (1 - t) * a ≤ d := by
      have h' : 1 - t ≤ d / a := by linarith
      rw [le_div_iff₀ ha] at h'; linarith
    linarith
  have hx1' : -a + t * a ≤ 0 := by nlinarith
  have hx2 : -d ≤ 0 - t * d := by nlinarith
  have hx2' : 0 - t * d ≤ 0 := by nlinarith
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · have c1 := Chooser.chord hφ hx1 hx1'
    have c2 := Chooser.chord hφ hx2 hx2'
    have hm : φ (-d) ≤ φ 0 := hφ.1 (by linarith)
    have hM : 0 ≤ (1 - t) * (σD * d - σA * a) := mul_nonneg (by linarith) (by linarith)
    simp only [twoVal]
    rw [show -a + 1 * a = (0 : ℝ) by ring, show (0 : ℝ) - 1 * d = -d by ring]
    have key : d * (σA * φ 0 + σD * φ (-d)) ≤ d * (σA * φ (-a + t * a) + σD * φ (0 - t * d)) := by
      nlinarith [mul_le_mul_of_nonneg_left c1 hA.le, mul_le_mul_of_nonneg_left c2 hD.le,
        mul_nonneg hM (sub_nonneg.2 hm)]
    have := le_of_mul_le_mul_left key hd
    linarith
  · have := twoVal_id_sub (K := fun _ => 0) (s₁ := σA) (b₁ := -a) (d₁ := a) (s₂ := σD) (b₂ := 0) (d₂ := d) t 1
    nlinarith

noncomputable def Confinement.V : (ℝ → ℝ) → ℝ → ℝ :=
  drawVal ![1 / 4, 1 / 4, 1 / 4, 1 / 4] ![7, 7, 10, 10] ![10, 10, 6, 10]

noncomputable def Confinement.Vnature : (ℝ → ℝ) → ℝ → ℝ :=
  drawVal ![1 / 4, 1 / 4, 1 / 4, 1 / 4] ![7, 7, 10, 10] ![10, 10, 8, 8]

theorem Confinement.V_eq : Confinement.V = twoVal (fun φ => 1 / 4 * φ 10) (1 / 4) 6 4 (1 / 2) 10 3 := by
  funext φ t
  simp only [Confinement.V, drawVal, twoVal, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show t * 7 + (1 - t) * 10 = (10 : ℝ) - t * 3 by ring, show t * 10 + (1 - t) * 6 = (6 : ℝ) + t * 4 by ring,
    show t * 10 + (1 - t) * (10 : ℝ) = 10 by ring]
  ring

theorem Confinement.Vnature_eq : Confinement.Vnature = twoVal (fun _ => 0) (1 / 2) 8 2 (1 / 2) 10 3 := by
  funext φ t
  simp only [Confinement.Vnature, drawVal, twoVal, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show t * 7 + (1 - t) * 10 = (10 : ℝ) - t * 3 by ring, show t * 10 + (1 - t) * 8 = (8 : ℝ) + t * 2 by ring]
  ring

theorem Confinement.permitted_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Permitted Confinement.V t ↔ t ≤ 4 / 7 := by
  rw [Confinement.V_eq, twoGroup_permitted_iff_of_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ht]
  unfold cross
  rw [clamp01_of_mem (by norm_num) (by norm_num)]
  norm_num

theorem Confinement.permitted_iff_nature {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted Confinement.Vnature t ↔ t ≤ 2 / 5 := by
  rw [Confinement.Vnature_eq, twoGroup_permitted_iff_of_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ht]
  unfold cross
  rw [clamp01_of_mem (by norm_num) (by norm_num)]
  norm_num

theorem Confinement.split_witness :
    Confinement.V id (4 / 7) < Confinement.V id 0 ∧
      Confinement.V (fun x => min x (58 / 7)) 0 < Confinement.V (fun x => min x (58 / 7)) (4 / 7) := by
  rw [Confinement.V_eq]
  simp only [twoVal, id]
  constructor
  · norm_num
  · norm_num [min_def]

noncomputable def AbolitionR.V : (ℝ → ℝ) → ℝ → ℝ := drawVal ![1, 1, 1] ![-1, 0, -3] ![-2, 0, 0]

theorem AbolitionR.V_eq : AbolitionR.V = twoVal (fun φ => φ 0) 1 (-2) 1 1 0 3 := by
  funext φ t
  simp only [AbolitionR.V, drawVal, twoVal, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [show t * -1 + (1 - t) * -2 = (-2 : ℝ) + t * 1 by ring, show t * 0 + (1 - t) * (0 : ℝ) = 0 by ring,
    show t * -3 + (1 - t) * (0 : ℝ) = 0 - t * 3 by ring]
  ring

theorem AbolitionR.permitted_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Permitted AbolitionR.V t ↔ t ≤ 1 / 2 := by
  rw [AbolitionR.V_eq, twoGroup_permitted_iff_of_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ht]
  unfold cross
  rw [clamp01_of_mem (by norm_num) (by norm_num)]
  norm_num

noncomputable def AbolitionNV.V (h : ℝ) : (ℝ → ℝ) → ℝ → ℝ := drawVal ![1, 1, 1] ![-h, 0, 0] ![0, -1, -1]

theorem AbolitionNV.V_eq (h : ℝ) : AbolitionNV.V h = twoVal (fun _ => 0) 2 (-1) 1 1 0 h := by
  funext φ t
  simp only [AbolitionNV.V, drawVal, twoVal, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [show t * -h + (1 - t) * (0 : ℝ) = 0 - t * h by ring, show t * 0 + (1 - t) * -1 = (-1 : ℝ) + t * 1 by ring]
  ring

theorem AbolitionNV.permitted_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Permitted (AbolitionNV.V 3) t ↔ t ≤ 1 / 4 := by
  rw [AbolitionNV.V_eq, twoGroup_permitted_iff_of_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ht]
  unfold cross
  rw [clamp01_of_mem (by norm_num) (by norm_num)]
  norm_num

theorem AbolitionNV.threshold_permitted_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (AbolitionNV.V 2) t ↔ t = 1 / 3 := by
  rw [AbolitionNV.V_eq, twoGroup_permitted_iff_of_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ht]
  unfold cross
  rw [clamp01_of_mem (by norm_num) (by norm_num)]
  norm_num

noncomputable def AbolitionAbuse.V : (ℝ → ℝ) → ℝ → ℝ := drawVal ![2, 1, 1, 12] ![0, -3, -4, 0] ![-3, 0, 0, 0]

theorem AbolitionAbuse.V_eq (φ : ℝ → ℝ) (t : ℝ) :
    AbolitionAbuse.V φ t = 2 * φ (-3 + 3 * t) + φ (-3 * t) + φ (-4 * t) + 12 * φ 0 := by
  simp only [AbolitionAbuse.V, drawVal, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show t * 0 + (1 - t) * -3 = -3 + 3 * t by ring, show t * -3 + (1 - t) * 0 = -3 * t by ring,
    show t * -4 + (1 - t) * 0 = -4 * t by ring, show t * 0 + (1 - t) * (0 : ℝ) = 0 by ring]
  ring

theorem AbolitionAbuse.permitted_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted AbolitionAbuse.V t ↔ t ≤ 1 / 2 := by
  have hid : ∀ u, AbolitionAbuse.V id u = -6 - u := fun u => by rw [AbolitionAbuse.V_eq]; simp only [id]; ring
  constructor
  · rintro ⟨-, hno⟩
    by_contra hlt
    push Not at hlt
    refine hno (1 / 2) ⟨by norm_num, by norm_num⟩ ⟨fun φ hφ => ?_, id, chooser_id, by rw [hid, hid]; linarith⟩
    rw [AbolitionAbuse.V_eq, AbolitionAbuse.V_eq]
    have hA := Chooser.gain_loss_weighted hφ (α := 1) (β := 1) (x₁ := -3 / 2) (y₁ := -3 + 3 * t) (x₂ := -3 / 2)
      (y₂ := -3 * t) zero_le_one zero_le_one (by linarith) (by linarith) le_rfl (by linarith)
    have hB := Chooser.gain_loss_weighted hφ (α := 1) (β := 1) (x₁ := -3 / 2) (y₁ := -3 + 3 * t) (x₂ := -2)
      (y₂ := -4 * t) zero_le_one zero_le_one (by linarith) (by linarith) (by norm_num) (by linarith)
    rw [show -3 + 3 * (1 / 2 : ℝ) = -3 / 2 by norm_num, show -3 * (1 / 2 : ℝ) = -3 / 2 by norm_num,
      show -4 * (1 / 2 : ℝ) = -2 by norm_num]
    linarith
  · intro h
    refine ⟨ht, fun u hu ⟨hweak, φ, hφ, hstr⟩ => ?_⟩
    rcases lt_trichotomy u t with hut | rfl | htu
    · have h1 := hweak _ (chooser_min (-3 + 3 * t))
      rw [AbolitionAbuse.V_eq, AbolitionAbuse.V_eq] at h1
      rw [min_self, min_eq_right (by linarith : -3 + 3 * t ≤ -3 * t), min_eq_left (by linarith : -3 + 3 * u ≤ -3 + 3 * t),
        min_eq_right (by linarith : -3 + 3 * t ≤ -3 * u)] at h1
      have hl : min (-4 * u) (-3 + 3 * t) - min (-4 * t) (-3 + 3 * t) ≤ 4 * (t - u) := by
        rcases le_total (-4 * t) (-3 + 3 * t) with h4 | h4
        · rw [min_eq_left h4]
          have := min_le_left (-4 * u) (-3 + 3 * t)
          linarith
        · rw [min_eq_right h4, min_eq_right (by linarith : -3 + 3 * t ≤ -4 * u)]; linarith
      linarith
    · exact lt_irrefl _ hstr
    · have h1 := hweak id chooser_id
      rw [hid, hid] at h1
      linarith

noncomputable def AnimalUse.V (W a b e L : ℝ) : (ℝ → ℝ) → ℝ → ℝ := drawVal ![a, b] ![W - L, W] ![W, W - e]

theorem AnimalUse.V_eq (W a b e L : ℝ) : AnimalUse.V W a b e L = twoVal (fun _ => 0) b (W - e) e a W L := by
  funext φ t
  simp only [AnimalUse.V, drawVal, twoVal, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show t * (W - L) + (1 - t) * W = W - t * L by ring, show t * W + (1 - t) * (W - e) = W - e + t * e by ring]
  ring

theorem AnimalUse.cross_eq (W e L : ℝ) (he : 0 < e) (hL : 0 < L) :
    clamp01 (cross (W - e) e W L) = e / (e + L) := by
  unfold cross
  rw [show (W - (W - e)) / (e + L) = e / (e + L) by ring_nf]
  exact clamp01_of_mem (by positivity) (by rw [div_le_one (by linarith)]; linarith)

theorem AnimalUse.permitted_iff_of_being {W a b e L : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (hL : 0 < L)
    (htot : a * L < b * e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (AnimalUse.V W a b e L) t ↔ e / (e + L) ≤ t := by
  rw [AnimalUse.V_eq, twoGroup_permitted_iff hb ha he hL htot ht, AnimalUse.cross_eq W e L he hL]

theorem AnimalUse.permitted_iff_of_humans {W a b e L : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (hL : 0 < L)
    (htot : b * e < a * L) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (AnimalUse.V W a b e L) t ↔ t ≤ e / (e + L) := by
  rw [AnimalUse.V_eq, twoGroup_permitted_iff_of_lt hb ha he hL htot ht, AnimalUse.cross_eq W e L he hL]

theorem AnimalUse.permitted_iff_of_eq {W a b e L : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (hL : 0 < L)
    (htot : b * e = a * L) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (AnimalUse.V W a b e L) t ↔ t = e / (e + L) := by
  rw [AnimalUse.V_eq, twoGroup_permitted_iff_of_eq hb ha he hL htot ht, AnimalUse.cross_eq W e L he hL]

theorem AnimalUse.ban_beaten {W a b e L : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (hL : 0 < L)
    (htot : b * e < a * L) : Beats (AnimalUse.V W a b e L) (e / (e + L)) 1 := by
  have h := beats_of_gt_of_lt (K := fun _ => 0) (b₁ := W - e) (b₂ := W) hb ha he hL htot le_rfl
    (by rw [AnimalUse.cross_eq W e L he hL, div_lt_one (by linarith)]; linarith)
  rw [AnimalUse.cross_eq W e L he hL] at h
  rw [AnimalUse.V_eq]; exact h

theorem AnimalUse.incapable_permitted_iff {W a b e L : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (heL : e < L)
    (htot : a * L < b * e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (splitVal W a b e L) t ↔ e / L - a / b < t :=
  split_permitted_iff ha hb hL heL htot ht

theorem AnimalUse.incapable_example {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (splitVal 0 1 2 2 3) t ↔ 1 / 6 < t := by
  rw [split_permitted_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht]
  norm_num

theorem AnimalUse.capable_example {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (AnimalUse.V 0 1 2 2 3) t ↔ 2 / 5 ≤ t := by
  rw [AnimalUse.permitted_iff_of_being (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht]
  norm_num

noncomputable def Preparation.V (m x k y : ℝ) : (ℝ → ℝ) → ℝ → ℝ := drawVal ![m, k] ![0, -y] ![-x, 0]

theorem Preparation.V_eq (m x k y : ℝ) : Preparation.V m x k y = Withdrawal.V m k x y := rfl

theorem Preparation.permitted_iff_of_lt {m x k y : ℝ} (hm : 0 < m) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (htot : m * x < k * y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (Preparation.V m x k y) t ↔ t ≤ x / (x + y) :=
  Withdrawal.permitted_iff hm hk hx hy htot ht

theorem Preparation.permitted_iff_of_gt {m x k y : ℝ} (hm : 0 < m) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (htot : k * y < m * x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (Preparation.V m x k y) t ↔ x / (x + y) ≤ t := by
  rw [Preparation.V_eq, Withdrawal.V_eq, twoGroup_permitted_iff hm hk hx hy htot ht]
  unfold cross
  rw [show (0 - -x) / (x + y) = x / (x + y) by ring_nf]
  rw [clamp01_of_mem (by positivity) (by rw [div_le_one (by linarith)]; linarith)]

theorem Preparation.listing_beaten {m x k y : ℝ} (hm : 0 < m) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (htot : m * x < k * y) {t : ℝ} (ht0 : 0 ≤ t) (ht : 1 - y / x ≤ t) (ht1 : t < 1) :
    Beats (Preparation.V m x k y) t 1 :=
  Withdrawal.duty_beaten hm hk hx hy htot ht0 ht ht1

theorem Preparation.permitted_iff_of_eq {m x k y : ℝ} (hm : 0 < m) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (htot : m * x = k * y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (Preparation.V m x k y) t ↔ t = x / (x + y) := by
  rw [Preparation.V_eq, Withdrawal.V_eq, twoGroup_permitted_iff_of_eq hm hk hx hy htot ht]
  unfold cross
  rw [show (0 - -x) / (x + y) = x / (x + y) by ring_nf]
  rw [clamp01_of_mem (by positivity) (by rw [div_le_one (by linarith)]; linarith)]

theorem Preparation.level_at_cross {x y : ℝ} (hxy : 0 < x + y) :
    x / (x + y) * 0 + (1 - x / (x + y)) * -x = -(x * y / (x + y)) ∧
      x / (x + y) * -y + (1 - x / (x + y)) * 0 = -(x * y / (x + y)) := by
  constructor <;> field_simp <;> ring

theorem Preparation.example_permitted_iff {k t : ℝ} (hk : 3 ≤ k) (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (Preparation.V 1 5 k 2) t ↔ t ≤ 5 / 7 := by
  rw [Preparation.permitted_iff_of_lt (by norm_num) (by linarith) (by norm_num) (by norm_num) (by linarith) ht]
  norm_num

theorem Preparation.example_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (Preparation.V 2 3 3 2) t ↔ t = 3 / 5 := by
  rw [Preparation.permitted_iff_of_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht]
  norm_num

theorem Preparation.incapable_example {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (splitVal 0 1 3 2 5) t ↔ 1 / 15 < t := by
  rw [split_permitted_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht]
  norm_num

theorem QuotaTwoLevel.permitted_iff {L₀ σX σY sX sY : ℝ} (hX : 0 < σX) (hY : 0 < σY) (hsX : 0 < sX) (hsY : 0 < sY)
    (htot : σY * sY < σX * sX) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (twoVal (fun _ => 0) σX L₀ sX σY (L₀ + sY) sY) t ↔ sY / (sX + sY) ≤ t := by
  rw [twoGroup_permitted_iff hX hY hsX hsY htot ht]
  unfold cross
  rw [show (L₀ + sY - L₀) / (sX + sY) = sY / (sX + sY) by ring_nf]
  rw [clamp01_of_mem (by positivity) (by rw [div_le_one (by linarith)]; linarith)]

end Lex.DrawRanges
