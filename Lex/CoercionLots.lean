import Lex.DrawRanges
import Lex.Evidence
import Lex.NYDLimitsBurden
import Lex.NydKrCourts
import Lex.ExchangeMoves

namespace Lex.CoercionLots

open Set DrawRanges

variable {p D G H t u : ℝ}

noncomputable def val (p D G H : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - p) * φ (-(t * D)) + p * φ (-(t * G)) + p * φ (-((1 - t) * H))

theorem val_id_sub (t u : ℝ) : val p D G H id u - val p D G H id t = (u - t) * (p * H - ((1 - p) * D + p * G)) := by
  simp only [val, id]; ring

theorem le_low_iff (hD : 0 < D) (hH : 0 < H) : t ≤ H / (D + H) ↔ t * D ≤ (1 - t) * H := by
  rw [le_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

theorem low_le_iff (hD : 0 < D) (hH : 0 < H) : H / (D + H) ≤ t ↔ (1 - t) * H ≤ t * D := by
  rw [div_le_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

theorem low_mem (hD : 0 < D) (hH : 0 < H) : H / (D + H) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩

theorem low_le_high (hG : 0 < G) (hGD : G ≤ D) (hH : 0 < H) : H / (D + H) ≤ H / (G + H) :=
  div_le_div_of_nonneg_left hH.le (by linarith) (by linarith)

theorem weak_more (hp : 0 ≤ p) (hp1 : p ≤ 1) (hG : 0 ≤ G) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (h : (1 - p) * D + p * G ≤ p * H) (htu : t ≤ u) (hu : u * D ≤ (1 - u) * H) (hu' : u * G ≤ (1 - u) * H)
    {φ : ℝ → ℝ} (hφ : Chooser φ) : val p D G H φ t ≤ val p D G H φ u := by
  have h1 : t * D ≤ u * D := mul_le_mul_of_nonneg_right htu hD
  have h2 : t * G ≤ u * G := mul_le_mul_of_nonneg_right htu hG
  have h4 : (1 - u) * H ≤ (1 - t) * H := mul_le_mul_of_nonneg_right (by linarith) hH
  have hw := ExchangeMoves.exchange_weak (P := (Finset.univ : Finset (Fin 3))) (w := ![1 - p, p, p])
    (x := ![-(u * D), -(u * G), -((1 - u) * H)]) (y := ![-(t * D), -(t * G), -((1 - t) * H)])
    (fun i _ => by fin_cases i <;> simp <;> linarith) ?_ ?_ φ hφ
  · simpa [Fin.sum_univ_three, val] using hw
  · intro i _ j _ hg hl
    fin_cases i <;> fin_cases j <;> simp at hg hl ⊢ <;> constructor <;> linarith
  · simp only [Fin.sum_univ_three, Matrix.cons_val]
    nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 htu)]

theorem weak_less (hp : 0 ≤ p) (hp1 : p ≤ 1) (hG : 0 ≤ G) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (h : p * H ≤ (1 - p) * D + p * G) (hut : u ≤ t) (hu : (1 - u) * H ≤ u * D) (hu' : (1 - u) * H ≤ u * G)
    {φ : ℝ → ℝ} (hφ : Chooser φ) : val p D G H φ t ≤ val p D G H φ u := by
  have h1 : u * D ≤ t * D := mul_le_mul_of_nonneg_right hut hD
  have h2 : u * G ≤ t * G := mul_le_mul_of_nonneg_right hut hG
  have h4 : (1 - t) * H ≤ (1 - u) * H := mul_le_mul_of_nonneg_right (by linarith) hH
  have hw := ExchangeMoves.exchange_weak (P := (Finset.univ : Finset (Fin 3))) (w := ![1 - p, p, p])
    (x := ![-(u * D), -(u * G), -((1 - u) * H)]) (y := ![-(t * D), -(t * G), -((1 - t) * H)])
    (fun i _ => by fin_cases i <;> simp <;> linarith) ?_ ?_ φ hφ
  · simpa [Fin.sum_univ_three, val] using hw
  · intro i _ j _ hg hl
    fin_cases i <;> fin_cases j <;> simp at hg hl ⊢ <;> constructor <;> linarith
  · simp only [Fin.sum_univ_three, Matrix.cons_val]
    nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hut)]

theorem weak_less_low (hp : 0 ≤ p) (hp1 : p ≤ 1) (hG : 0 ≤ G) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (h : p * H ≤ (1 - p) * D) (hut : u ≤ t) (hu : (1 - u) * H ≤ u * D) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    val p D G H φ t ≤ val p D G H φ u := by
  have h1 := Chooser.gain_loss_weighted hφ (α := p) (β := 1 - p) (x₁ := -((1 - u) * H)) (y₁ := -((1 - t) * H))
    (x₂ := -(u * D)) (y₂ := -(t * D)) hp (by linarith) (by nlinarith) (by nlinarith) (by linarith)
    (by nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hut)])
  have h2 : φ (-(t * G)) ≤ φ (-(u * G)) := hφ.1 (by nlinarith)
  have h3 := mul_le_mul_of_nonneg_left h2 hp
  simp only [val]; linarith

theorem not_beats {φ : ℝ → ℝ} (hφ : Chooser φ) (h : val p D G H φ u < val p D G H φ t) : ¬ DrawRanges.Beats (val p D G H) u t :=
  fun hb => absurd (hb.1 φ hφ) (not_le.2 h)

theorem cap_innocent (hp : 0 ≤ p) (hp1 : p < 1) (hGD : G ≤ D) (hD : 0 < D) (ht : 0 ≤ t) (htu : t < u)
    (h : (1 - t) * H ≤ t * D) :
    val p D G H (fun x => min x (-(t * D))) u < val p D G H (fun x => min x (-(t * D))) t := by
  have h1 : t * D < u * D := mul_lt_mul_of_pos_right htu hD
  have h2 : t * G ≤ t * D := mul_le_mul_of_nonneg_left hGD ht
  simp only [val]
  rw [min_eq_left (by linarith : -(u * D) ≤ -(t * D)), min_self, min_eq_right (by linarith : -(t * D) ≤ -(t * G)),
    min_eq_right (by linarith : -(t * D) ≤ -((1 - t) * H))]
  have h3 := mul_le_mul_of_nonneg_left (min_le_right (-(u * G)) (-(t * D))) hp
  have h4 := mul_le_mul_of_nonneg_left (min_le_right (-((1 - u) * H)) (-(t * D))) hp
  nlinarith [mul_lt_mul_of_pos_left h1 (sub_pos.2 hp1)]

theorem cap_victim (hp : 0 < p) (hp1 : p ≤ 1) (hH : 0 < H) (hut : u < t) (h : t * D ≤ (1 - t) * H)
    (h2 : t * G ≤ (1 - t) * H) :
    val p D G H (fun x => min x (-((1 - t) * H))) u < val p D G H (fun x => min x (-((1 - t) * H))) t := by
  have h1 : (1 - t) * H < (1 - u) * H := mul_lt_mul_of_pos_right (by linarith) hH
  simp only [val]
  rw [min_eq_left (by linarith : -((1 - u) * H) ≤ -((1 - t) * H)), min_self,
    min_eq_right (by linarith : -((1 - t) * H) ≤ -(t * G)), min_eq_right (by linarith : -((1 - t) * H) ≤ -(t * D))]
  have h3 := mul_le_mul_of_nonneg_left (min_le_right (-(u * D)) (-((1 - t) * H))) (sub_nonneg.2 hp1)
  have h4 := mul_le_mul_of_nonneg_left (min_le_right (-(u * G)) (-((1 - t) * H))) hp.le
  nlinarith [mul_lt_mul_of_pos_left h1 hp]

theorem cap_guilty (hp : 0 < p) (hp1 : p ≤ 1) (hGD : G ≤ D) (hH : 0 < H) (ht : 0 ≤ t) (hut : u < t)
    (h : t * G ≤ (1 - t) * H) (hlt : (1 - p) * D < p * H) :
    val p D G H (fun x => min x (-(t * G))) u < val p D G H (fun x => min x (-(t * G))) t := by
  have h1 : (1 - t) * H < (1 - u) * H := mul_lt_mul_of_pos_right (by linarith) hH
  have h2 : t * G ≤ t * D := mul_le_mul_of_nonneg_left hGD ht
  simp only [val]
  rw [min_eq_left (by linarith : -((1 - u) * H) ≤ -(t * G)), min_self,
    min_eq_left (by linarith : -((1 - t) * H) ≤ -(t * G)), min_eq_left (by linarith : -(t * D) ≤ -(t * G))]
  have h3 := mul_le_mul_of_nonneg_left (min_le_left (-(u * D)) (-(t * G))) (sub_nonneg.2 hp1)
  have h4 := mul_le_mul_of_nonneg_left (min_le_right (-(u * G)) (-(t * G))) hp.le
  nlinarith [mul_lt_mul_of_pos_left hlt (sub_pos.2 hut)]

theorem lots_above (hp : 0 < p) (hp1 : p < 1) (hG : 0 ≤ G) (hGD : G ≤ D) (hD : 0 < D) (hH : 0 < H)
    (h : (1 - p) * D + p * G < p * H) (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (val p D G H) t ↔ H / (D + H) ≤ t := by
  constructor
  · rintro ⟨-, hno⟩
    by_contra hlt
    push Not at hlt
    have h1 := (le_low_iff (t := H / (D + H)) hD hH).1 le_rfl
    refine hno _ (low_mem hD hH) ⟨fun φ hφ => weak_more hp.le hp1.le hG hD.le hH.le h.le hlt.le h1
      ((mul_le_mul_of_nonneg_left hGD (low_mem hD hH).1).trans h1) hφ, id, chooser_id, ?_⟩
    have := val_id_sub (p := p) (D := D) (G := G) (H := H) t (H / (D + H))
    nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 h)]
  · intro h0
    refine ⟨ht, fun u hu hb => ?_⟩
    rcases lt_trichotomy u t with hut | rfl | htu
    · refine not_beats chooser_id ?_ hb
      have := val_id_sub (p := p) (D := D) (G := G) (H := H) u t
      nlinarith [mul_pos (sub_pos.2 hut) (sub_pos.2 h)]
    · obtain ⟨φ, -, hlt⟩ := hb.2; exact lt_irrefl _ hlt
    · exact not_beats (chooser_min _) (cap_innocent hp.le hp1 hGD hD ht.1 htu ((low_le_iff hD hH).1 h0)) hb

theorem lots_at (hp : 0 < p) (hp1 : p < 1) (hG : 0 ≤ G) (hGD : G ≤ D) (hD : 0 < D) (hH : 0 < H)
    (h : (1 - p) * D + p * G = p * H) (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (val p D G H) t ↔ H / (D + H) ≤ t ∧ t ≤ if G = 0 then H / (D + H) else H / (G + H) := by
  have ha := low_mem hD hH
  constructor
  · rintro ⟨-, hno⟩
    constructor
    · by_contra hlt
      push Not at hlt
      have h1 := (le_low_iff (t := H / (D + H)) hD hH).1 le_rfl
      have h2 := (mul_le_mul_of_nonneg_left hGD ha.1).trans h1
      exact hno _ ha ⟨fun φ hφ => weak_more hp.le hp1.le hG hD.le hH.le h.le hlt.le h1 h2 hφ,
        _, chooser_min _, cap_victim hp hp1.le hH hlt h1 h2⟩
    · by_contra hlt
      push Not at hlt
      split_ifs at hlt with h0
      · subst h0
        exact hno _ ha ⟨fun φ hφ => weak_less_low hp.le hp1.le le_rfl hD.le hH.le (by linarith) hlt.le
          ((low_le_iff hD hH).1 le_rfl) hφ, _, chooser_min _,
          cap_innocent hp.le hp1 hGD hD ha.1 hlt ((low_le_iff hD hH).1 le_rfl)⟩
      · have hG0 : 0 < G := lt_of_le_of_ne hG (Ne.symm h0)
        have hb := low_mem hG0 hH
        have hb1 := (low_le_iff (t := H / (G + H)) hG0 hH).1 le_rfl
        have hb2 := hb1.trans (mul_le_mul_of_nonneg_left hGD hb.1)
        exact hno _ hb ⟨fun φ hφ => weak_less hp.le hp1.le hG hD.le hH.le h.ge hlt.le hb2 hb1 hφ, _,
          chooser_min _, cap_innocent hp.le hp1 hGD hD hb.1 hlt hb2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨ht, fun u hu hb => ?_⟩
    rcases lt_trichotomy u t with hut | rfl | htu
    · split_ifs at h2 with h0
      · have e : t = H / (D + H) := le_antisymm h2 h1
        have h3 := (le_low_iff hD hH).1 e.le
        exact not_beats (chooser_min _) (cap_victim hp hp1.le hH hut h3
          ((mul_le_mul_of_nonneg_left hGD ht.1).trans h3)) hb
      · have hG0 : 0 < G := lt_of_le_of_ne hG (Ne.symm h0)
        exact not_beats (chooser_min _) (cap_guilty hp hp1.le hGD hH ht.1 hut ((le_low_iff hG0 hH).1 h2)
          (by nlinarith [mul_pos hp hG0])) hb
    · obtain ⟨φ, -, hlt⟩ := hb.2; exact lt_irrefl _ hlt
    · exact not_beats (chooser_min _) (cap_innocent hp.le hp1 hGD hD ht.1 htu ((low_le_iff hD hH).1 h1)) hb

theorem lots_below (hp : 0 < p) (hp1 : p < 1) (hG : 0 ≤ G) (hGD : G ≤ D) (hD : 0 < D) (hH : 0 < H)
    (h : p * H < (1 - p) * D + p * G) (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (val p D G H) t ↔ t ≤ if p * H ≤ (1 - p) * D then H / (D + H) else H / (G + H) := by
  have hid : ∀ {u t : ℝ}, u < t → val p D G H id t < val p D G H id u := fun {u t} hut => by
    have := val_id_sub (p := p) (D := D) (G := G) (H := H) u t
    nlinarith [mul_pos (sub_pos.2 hut) (sub_pos.2 h)]
  constructor
  · rintro ⟨-, hno⟩
    by_contra hlt
    push Not at hlt
    split_ifs at hlt with h0
    · exact hno _ (low_mem hD hH) ⟨fun φ hφ => weak_less_low hp.le hp1.le hG hD.le hH.le h0 hlt.le
        ((low_le_iff hD hH).1 le_rfl) hφ, id, chooser_id, hid hlt⟩
    · have hG0 : 0 < G := by
        push Not at h0
        by_contra hn
        nlinarith [mul_nonneg hp.le (sub_nonneg.2 (not_lt.1 hn))]
      have hb := low_mem hG0 hH
      have hb1 := (low_le_iff (t := H / (G + H)) hG0 hH).1 le_rfl
      exact hno _ hb ⟨fun φ hφ => weak_less hp.le hp1.le hG hD.le hH.le h.le hlt.le
        (hb1.trans (mul_le_mul_of_nonneg_left hGD hb.1)) hb1 hφ, id, chooser_id, hid hlt⟩
  · intro h1
    refine ⟨ht, fun u hu hb => ?_⟩
    rcases lt_trichotomy u t with hut | rfl | htu
    · split_ifs at h1 with h0
      · have h3 := (le_low_iff hD hH).1 h1
        exact not_beats (chooser_min _) (cap_victim hp hp1.le hH hut h3
          ((mul_le_mul_of_nonneg_left hGD ht.1).trans h3)) hb
      · push Not at h0
        have hG0 : 0 < G := by
          by_contra hn
          nlinarith [mul_nonneg hp.le (sub_nonneg.2 (not_lt.1 hn))]
        exact not_beats (chooser_min _) (cap_guilty hp hp1.le hGD hH ht.1 hut ((le_low_iff hG0 hH).1 h1) h0) hb
    · obtain ⟨φ, -, hlt⟩ := hb.2; exact lt_irrefl _ hlt
    · exact not_beats chooser_id (hid htu) hb

theorem cap_guilty_up (hp : 0 < p) (hp1 : p ≤ 1) (hDG : D ≤ G) (hG : 0 < G) (ht : 0 ≤ t) (htu : t < u)
    (h : (1 - t) * H ≤ t * G) :
    val p D G H (fun x => min x (-(t * G))) u < val p D G H (fun x => min x (-(t * G))) t := by
  have h1 : t * G < u * G := mul_lt_mul_of_pos_right htu hG
  have h2 : t * D ≤ t * G := mul_le_mul_of_nonneg_left hDG ht
  simp only [val]
  rw [min_eq_left (by linarith : -(u * G) ≤ -(t * G)), min_self, min_eq_right (by linarith : -(t * G) ≤ -(t * D)),
    min_eq_right (by linarith : -(t * G) ≤ -((1 - t) * H))]
  have h3 := mul_le_mul_of_nonneg_left (min_le_right (-(u * D)) (-(t * G))) (sub_nonneg.2 hp1)
  have h4 := mul_le_mul_of_nonneg_left (min_le_right (-((1 - u) * H)) (-(t * G))) hp.le
  nlinarith [mul_lt_mul_of_pos_left h1 hp]

theorem cap_innocent_down (hp : 0 < p) (hp1 : p ≤ 1) (hDG : D ≤ G) (hH : 0 ≤ H) (hGH : G < H) (ht : 0 ≤ t) (hut : u < t)
    (h : t * D ≤ (1 - t) * H) :
    val p D G H (fun x => min x (-(t * D))) u < val p D G H (fun x => min x (-(t * D))) t := by
  have h1 : (1 - t) * H ≤ (1 - u) * H := mul_le_mul_of_nonneg_right (by linarith) hH
  have h2 : t * D ≤ t * G := mul_le_mul_of_nonneg_left hDG ht
  simp only [val]
  rw [min_eq_left (by linarith : -((1 - u) * H) ≤ -(t * D)), min_self,
    min_eq_left (by linarith : -((1 - t) * H) ≤ -(t * D)), min_eq_left (by linarith : -(t * G) ≤ -(t * D))]
  have h3 := mul_le_mul_of_nonneg_left (min_le_right (-(u * D)) (-(t * D))) (sub_nonneg.2 hp1)
  have h4 := mul_le_mul_of_nonneg_left (min_le_left (-(u * G)) (-(t * D))) hp.le
  nlinarith [mul_pos hp (mul_pos (sub_pos.2 hut) (sub_pos.2 hGH))]

theorem weak_less_high (hp : 0 ≤ p) (hp1 : p ≤ 1) (hG : 0 ≤ G) (hD : 0 ≤ D) (hH : 0 ≤ H) (hHG : H ≤ G) (hut : u ≤ t)
    (hu : (1 - u) * H ≤ u * G) {φ : ℝ → ℝ} (hφ : Chooser φ) : val p D G H φ t ≤ val p D G H φ u := by
  have h1 := Chooser.gain_loss_weighted hφ (α := p) (β := p) (x₁ := -((1 - u) * H)) (y₁ := -((1 - t) * H))
    (x₂ := -(u * G)) (y₂ := -(t * G)) hp hp (by nlinarith) (by nlinarith) (by linarith)
    (by nlinarith [mul_le_mul_of_nonneg_left hHG (mul_nonneg hp (sub_nonneg.2 hut))])
  have h2 : φ (-(t * D)) ≤ φ (-(u * D)) := hφ.1 (by nlinarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hp1)
  simp only [val]; linarith

theorem lots_above_of_lt (hp : 0 < p) (hp1 : p < 1) (hD : 0 < D) (hDG : D < G) (hH : 0 < H)
    (h : (1 - p) * D + p * G < p * H) (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (val p D G H) t ↔ H / (G + H) ≤ t := by
  have hG : 0 < G := hD.trans hDG
  have hb := low_mem hG hH
  constructor
  · rintro ⟨-, hno⟩
    by_contra hlt
    push Not at hlt
    have h1 := (le_low_iff (t := H / (G + H)) hG hH).1 le_rfl
    refine hno _ hb ⟨fun φ hφ => weak_more hp.le hp1.le hG.le hD.le hH.le h.le hlt.le
      ((mul_le_mul_of_nonneg_left hDG.le hb.1).trans h1) h1 hφ, id, chooser_id, ?_⟩
    have := val_id_sub (p := p) (D := D) (G := G) (H := H) t (H / (G + H))
    nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 h)]
  · intro h0
    refine ⟨ht, fun u hu hb => ?_⟩
    rcases lt_trichotomy u t with hut | rfl | htu
    · refine not_beats chooser_id ?_ hb
      have := val_id_sub (p := p) (D := D) (G := G) (H := H) u t
      nlinarith [mul_pos (sub_pos.2 hut) (sub_pos.2 h)]
    · obtain ⟨φ, -, hlt⟩ := hb.2; exact lt_irrefl _ hlt
    · exact not_beats (chooser_min _) (cap_guilty_up hp hp1.le hDG.le hG ht.1 htu ((low_le_iff hG hH).1 h0)) hb

theorem lots_at_of_lt (hp : 0 < p) (hp1 : p < 1) (hD : 0 < D) (hDG : D < G) (hH : 0 < H)
    (h : (1 - p) * D + p * G = p * H) (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (val p D G H) t ↔ H / (G + H) ≤ t ∧ t ≤ H / (D + H) := by
  have hG : 0 < G := hD.trans hDG
  have hb := low_mem hG hH
  have ha := low_mem hD hH
  have hGH : G < H := lt_of_mul_lt_mul_left (by nlinarith [mul_pos (sub_pos.2 hp1) hD]) hp.le
  constructor
  · rintro ⟨-, hno⟩
    constructor
    · by_contra hlt
      push Not at hlt
      have h1 := (le_low_iff (t := H / (G + H)) hG hH).1 le_rfl
      have h2 := (mul_le_mul_of_nonneg_left hDG.le hb.1).trans h1
      exact hno _ hb ⟨fun φ hφ => weak_more hp.le hp1.le hG.le hD.le hH.le h.le hlt.le h2 h1 hφ,
        _, chooser_min _, cap_victim hp hp1.le hH hlt h2 h1⟩
    · by_contra hlt
      push Not at hlt
      have h1 := (low_le_iff (t := H / (D + H)) hD hH).1 le_rfl
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hDG.le ha.1)
      exact hno _ ha ⟨fun φ hφ => weak_less hp.le hp1.le hG.le hD.le hH.le h.ge hlt.le h1 h2 hφ,
        _, chooser_min _, cap_guilty_up hp hp1.le hDG.le hG ha.1 hlt h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨ht, fun u hu hb => ?_⟩
    rcases lt_trichotomy u t with hut | rfl | htu
    · exact not_beats (chooser_min _) (cap_innocent_down hp hp1.le hDG.le hH.le hGH ht.1 hut ((le_low_iff hD hH).1 h2)) hb
    · obtain ⟨φ, -, hlt⟩ := hb.2; exact lt_irrefl _ hlt
    · exact not_beats (chooser_min _) (cap_guilty_up hp hp1.le hDG.le hG ht.1 htu ((low_le_iff hG hH).1 h1)) hb

theorem lots_below_of_lt (hp : 0 < p) (hp1 : p < 1) (hD : 0 < D) (hDG : D < G) (hH : 0 < H)
    (h : p * H < (1 - p) * D + p * G) (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (val p D G H) t ↔ t ≤ if G < H then H / (D + H) else H / (G + H) := by
  have hG : 0 < G := hD.trans hDG
  have hid : ∀ {u t : ℝ}, u < t → val p D G H id t < val p D G H id u := fun {u t} hut => by
    have := val_id_sub (p := p) (D := D) (G := G) (H := H) u t
    nlinarith [mul_pos (sub_pos.2 hut) (sub_pos.2 h)]
  constructor
  · rintro ⟨-, hno⟩
    by_contra hlt
    push Not at hlt
    split_ifs at hlt with h0
    · have ha := low_mem hD hH
      have h1 := (low_le_iff (t := H / (D + H)) hD hH).1 le_rfl
      exact hno _ ha ⟨fun φ hφ => weak_less hp.le hp1.le hG.le hD.le hH.le h.le hlt.le h1
        (h1.trans (mul_le_mul_of_nonneg_left hDG.le ha.1)) hφ, id, chooser_id, hid hlt⟩
    · exact hno _ (low_mem hG hH) ⟨fun φ hφ => weak_less_high hp.le hp1.le hG.le hD.le hH.le (not_lt.1 h0) hlt.le
        ((low_le_iff hG hH).1 le_rfl) hφ, id, chooser_id, hid hlt⟩
  · intro h1
    refine ⟨ht, fun u hu hb => ?_⟩
    rcases lt_trichotomy u t with hut | rfl | htu
    · split_ifs at h1 with h0
      · exact not_beats (chooser_min _) (cap_innocent_down hp hp1.le hDG.le hH.le h0 ht.1 hut ((le_low_iff hD hH).1 h1)) hb
      · have h3 := (le_low_iff hG hH).1 h1
        exact not_beats (chooser_min _) (cap_victim hp hp1.le hH hut
          ((mul_le_mul_of_nonneg_left hDG.le ht.1).trans h3) h3) hb
    · obtain ⟨φ, -, hlt⟩ := hb.2; exact lt_irrefl _ hlt
    · exact not_beats chooser_id (hid htu) hb

theorem measure_weak_iff (hp : 0 < p) (hp1 : p < 1) (hG : 0 ≤ G) (hD : 0 < D) (hH : 0 < H) :
    (∀ φ, Chooser φ → val p D G H φ 0 ≤ val p D G H φ 1) ↔ D ≤ H ∧ (1 - p) * D + p * G ≤ p * H := by
  constructor
  · intro h
    have h1 := h id chooser_id
    refine ⟨?_, by have := val_id_sub (p := p) (D := D) (G := G) (H := H) 0 1; linarith⟩
    by_contra hlt
    push Not at hlt
    have h2 := h _ (chooser_min (-H))
    simp only [val, zero_mul, one_mul, sub_zero, sub_self, neg_zero, min_self] at h2
    rw [min_eq_right (by linarith : -H ≤ 0), min_eq_left (by linarith : -D ≤ -H)] at h2
    nlinarith [mul_le_mul_of_nonneg_left (min_le_right (-G) (-H)) hp.le, mul_lt_mul_of_pos_left hlt (sub_pos.2 hp1)]
  · rintro ⟨h1, h2⟩ φ hφ
    have h3 : G ≤ H := le_of_mul_le_mul_left (by nlinarith [mul_pos (sub_pos.2 hp1) hD]) hp
    have hw := ExchangeMoves.exchange_weak (P := (Finset.univ : Finset (Fin 3))) (w := ![1 - p, p, p])
      (x := ![-D, -G, 0]) (y := ![0, 0, -H]) (fun i _ => by fin_cases i <;> simp <;> linarith) ?_ ?_ φ hφ
    · simpa [Fin.sum_univ_three, val] using hw
    · intro i _ j _ hg hl
      fin_cases i <;> fin_cases j <;> simp at hg hl ⊢ <;> linarith
    · simp only [Fin.sum_univ_three, Matrix.cons_val]
      linarith

theorem none_weak_iff (hp : 0 < p) (hp1 : p < 1) (hG : 0 ≤ G) (hGD : G ≤ D) (hD : 0 < D) :
    (∀ φ, Chooser φ → val p D G H φ 1 ≤ val p D G H φ 0) ↔ H ≤ D ∧ p * (H - G) ≤ (1 - p) * (D - G) := by
  constructor
  · intro h
    constructor
    · by_contra hlt
      push Not at hlt
      have h2 := h _ (chooser_min (-D))
      simp only [val, zero_mul, one_mul, sub_zero, sub_self, neg_zero, min_self] at h2
      rw [min_eq_right (by linarith : -D ≤ 0), min_eq_left (by linarith : -H ≤ -D),
        min_eq_right (by linarith : -D ≤ -G)] at h2
      nlinarith [mul_lt_mul_of_pos_left hlt hp]
    · rcases le_or_gt H G with hHG | hHG
      · nlinarith [mul_nonneg hp.le (sub_nonneg.2 hHG), mul_nonneg (sub_pos.2 hp1).le (sub_nonneg.2 hGD)]
      · have h2 := h _ (chooser_min (-G))
        simp only [val, zero_mul, one_mul, sub_zero, sub_self, neg_zero, min_self] at h2
        rw [min_eq_right (by linarith : -G ≤ 0), min_eq_left (by linarith : -H ≤ -G),
          min_eq_left (by linarith : -D ≤ -G)] at h2
        linarith
  · rintro ⟨h1, h2⟩ φ hφ
    have h3 : φ (-G) ≤ φ 0 := hφ.1 (by linarith)
    have h4 : φ (-D) ≤ φ (-G) := hφ.1 (by linarith)
    have hq := sub_pos.2 hp1
    simp only [val, zero_mul, one_mul, sub_zero, sub_self, neg_zero]
    suffices h : p * (φ (-G) - φ (-H)) ≤ (1 - p) * (φ (-G) - φ (-D)) by
      nlinarith [mul_le_mul_of_nonneg_left h3 hq.le]
    rcases le_or_gt H G with hHG | hHG
    · have h5 : φ (-G) ≤ φ (-H) := hφ.1 (by linarith)
      nlinarith [mul_nonneg hp.le (sub_nonneg.2 h5), mul_nonneg hq.le (sub_nonneg.2 h4)]
    · have hc := NYDLimitsBurden.chord_loss hφ.2 (w := -G) (K := H - G) (D := D - G) (by linarith) (by linarith)
      rw [show -G - (H - G) = -H by ring, show -G - (D - G) = -D by ring] at hc
      have hDG : 0 < D - G := by linarith
      refine le_of_mul_le_mul_left ?_ hDG
      nlinarith [mul_le_mul_of_nonneg_left hc hp.le, mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 h4)]

theorem none_weak_iff_of_lt (hp : 0 < p) (hp1 : p < 1) (hD : 0 < D) (hDG : D < G) :
    (∀ φ, Chooser φ → val p D G H φ 1 ≤ val p D G H φ 0) ↔ H ≤ G := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have h2 := h _ (chooser_min (-G))
    simp only [val, zero_mul, one_mul, sub_zero, sub_self, neg_zero, min_self] at h2
    rw [min_eq_right (by linarith : -G ≤ 0), min_eq_left (by linarith : -H ≤ -G),
      min_eq_right (by linarith : -G ≤ -D)] at h2
    nlinarith [mul_lt_mul_of_pos_left hlt hp]
  · intro h φ hφ
    have h3 : φ (-D) ≤ φ 0 := hφ.1 (by linarith)
    have h4 : φ (-G) ≤ φ (-H) := hφ.1 (by linarith)
    simp only [val, zero_mul, one_mul, sub_zero, sub_self, neg_zero]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sub_pos.2 hp1).le, mul_le_mul_of_nonneg_left h4 hp.le]

theorem measure_or_none (hp : 0 < p) (hp1 : p < 1) (hG : 0 ≤ G) (hGD : G ≤ D) (hD : 0 < D) (hH : 0 < H) :
    ((∀ φ, Chooser φ → val p D G H φ 0 ≤ val p D G H φ 1) ↔ D ≤ H ∧ (1 - p) * D + p * G ≤ p * H) ∧
      ((∀ φ, Chooser φ → val p D G H φ 1 ≤ val p D G H φ 0) ↔ H ≤ D ∧ p * (H - G) ≤ (1 - p) * (D - G)) :=
  ⟨measure_weak_iff hp hp1 hG hD hH, none_weak_iff hp hp1 hG hGD hD⟩

theorem beats_iff : DrawRanges.Beats (val p D G H) u t ↔ (∀ φ, Chooser φ → val p D G H φ t ≤ val p D G H φ u) ∧
    ¬ ∀ φ, Chooser φ → val p D G H φ u ≤ val p D G H φ t := by
  refine and_congr_right fun _ => ?_
  push Not
  rfl

theorem measure_beats_iff (hp : 0 < p) (hp1 : p < 1) (hG : 0 ≤ G) (hGD : G ≤ D) (hD : 0 < D) (hH : 0 < H) :
    DrawRanges.Beats (val p D G H) 1 0 ↔ (D ≤ H ∧ (1 - p) * D + p * G ≤ p * H) ∧ ¬ (D = H ∧ G = 0 ∧ p = 1 / 2) := by
  rw [beats_iff, measure_weak_iff hp hp1 hG hD hH, none_weak_iff hp hp1 hG hGD hD]
  refine and_congr_right fun ⟨h1, h2⟩ => not_congr ⟨fun ⟨h3, h4⟩ => ?_, ?_⟩
  · have e : D = H := le_antisymm h1 h3
    subst e
    have hq := sub_pos.2 hp1
    have hG0 : G = 0 := by
      refine le_antisymm ?_ hG
      by_contra hn
      nlinarith [mul_pos hq (not_le.1 hn)]
    subst hG0
    refine ⟨rfl, rfl, ?_⟩
    have h5 : 1 - p ≤ p := le_of_mul_le_mul_right (by linarith) hD
    have h6 : p ≤ 1 - p := le_of_mul_le_mul_right (by linarith) hD
    linarith
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

theorem none_beats_iff (hp : 0 < p) (hp1 : p < 1) (hG : 0 ≤ G) (hGD : G ≤ D) (hD : 0 < D) (hH : 0 < H) :
    DrawRanges.Beats (val p D G H) 0 1 ↔
      (H ≤ D ∧ p * (H - G) ≤ (1 - p) * (D - G)) ∧ ¬ (D = H ∧ G = 0 ∧ p = 1 / 2) := by
  have h := measure_beats_iff hp hp1 hG hGD hD hH
  rw [beats_iff, measure_weak_iff hp hp1 hG hD hH, none_weak_iff hp hp1 hG hGD hD] at h
  rw [beats_iff, measure_weak_iff hp hp1 hG hD hH, none_weak_iff hp hp1 hG hGD hD]
  refine and_congr_right fun h1 => not_congr ⟨fun h2 => ?_, ?_⟩
  · by_contra hn
    exact (h.2 ⟨h2, hn⟩).2 h1
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

theorem right_kept_iff {m₁ m₂ a v k l : ℝ} (h1 : 0 < m₁) (h2 : 0 < m₂) (hk : 0 < k) (hl : 0 < l) (hav : a ≤ v)
    (hav' : a - k ≤ v - l) (hm : m₂ * l ≤ m₁ * k) :
    FiniteLots.Weak Finset.univ ![m₁, m₂] ![a, v - l] ![a - k, v] ∧
      (FiniteLots.Sup Finset.univ ![m₁, m₂] ![a, v - l] ![a - k, v] ↔ ¬ (m₂ * l = m₁ * k ∧ a = v ∧ k = l)) := by
  have hW : FiniteLots.Weak Finset.univ ![m₁, m₂] ![a, v - l] ![a - k, v] := by
    refine ExchangeMoves.exchange_weak (fun i _ => by fin_cases i <;> simp <;> linarith) ?_ ?_
    · intro i _ j _ hg hh
      fin_cases i <;> fin_cases j <;> simp at hg hh ⊢ <;> constructor <;> linarith
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  refine ⟨hW, ⟨?_, fun hn => ⟨hW, ?_⟩⟩⟩
  · rintro ⟨-, φ, -, hlt⟩ ⟨e1, rfl, rfl⟩
    have e : m₂ = m₁ := mul_right_cancel₀ hk.ne' e1
    subst e
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hlt
    linarith
  · by_cases e1 : m₂ * l = m₁ * k
    · rcases hav'.lt_or_eq with h3 | h3
      · refine ⟨_, chooser_min (v - l), ?_⟩
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [min_self, min_eq_right (by linarith : v - l ≤ v), min_eq_left h3.le]
        nlinarith [mul_lt_mul_of_pos_left (lt_min (by linarith : a - k < a) h3) h1]
      · have hlt : a < v := lt_of_le_of_ne hav fun e => hn ⟨e1, e, by linarith⟩
        refine ⟨_, chooser_min a, ?_⟩
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [min_self, min_eq_right hlt.le, min_eq_left (by linarith : a - k ≤ a), min_eq_left (by linarith : v - l ≤ a)]
        have h4 : m₂ < m₁ := by
          by_contra hh
          nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hh) hk.le, mul_lt_mul_of_pos_left (by linarith : k < l) h2]
        have h5 : v - l = a - k := h3.symm
        rw [h5]
        nlinarith [mul_lt_mul_of_pos_right h4 hk]
    · refine ⟨id, chooser_id, ?_⟩
      have := lt_of_le_of_ne hm e1
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, id]
      linarith

theorem acquittal_weighed_iff {α K Q R M a v D : ℝ} (hα : 0 < α) (hK : 0 < K) (hD : 0 < D) (hav : a ≤ v)
    (hlow : a - D ≤ v - K) :
    (∀ φ, Chooser φ → α * φ (a - D) + (R * φ (v - K) + (M - R) * φ v) ≤
        α * φ a + (Q * φ (v - K) + (M - Q) * φ v)) ↔ (Q - R) * K ≤ α * D := by
  constructor
  · intro h
    have := h id chooser_id
    simp only [id] at this
    linarith
  · intro h φ hφ
    have h1 : 0 ≤ φ v - φ (v - K) := sub_nonneg.2 (hφ.1 (by linarith))
    have h2 : 0 ≤ φ a - φ (a - D) := sub_nonneg.2 (hφ.1 (by linarith))
    suffices hs : (Q - R) * (φ v - φ (v - K)) ≤ α * (φ a - φ (a - D)) by linarith
    have hc := DueProcess.chord_le hφ hD hK hlow hav
    have h3 := mul_le_mul_of_nonneg_right h h1
    have h4 := mul_le_mul_of_nonneg_left hc hα.le
    exact le_of_mul_le_mul_left (by linarith) hK

theorem acquittal_standings_iff {ι : Type*} {I : Finset ι} {β q r : ι → ℝ} {α K e a v : ℝ} (hα : 0 < α) (hK : 0 < K)
    (he : 0 < e) (he1 : e ≤ 1) (hav : a ≤ v) :
    (∀ φ, Chooser φ → α * φ (a - K / e) + ∑ i ∈ I, β i * (r i * φ (v - K) + (1 - r i) * φ v) ≤
        α * φ a + ∑ i ∈ I, β i * (q i * φ (v - K) + (1 - q i) * φ v)) ↔
      ∑ i ∈ I, β i / α * q i ≤ 1 / e + ∑ i ∈ I, β i / α * r i := by
  have hKe : K ≤ K / e := by rw [le_div_iff₀ he]; nlinarith
  have hs : ∀ (φ : ℝ → ℝ) (c : ι → ℝ), ∑ i ∈ I, β i * (c i * φ (v - K) + (1 - c i) * φ v) =
      (∑ i ∈ I, β i * c i) * φ (v - K) + (∑ i ∈ I, β i - ∑ i ∈ I, β i * c i) * φ v := fun φ c => by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hd : ∀ c : ι → ℝ, ∑ i ∈ I, β i / α * c i = (∑ i ∈ I, β i * c i) / α := fun c => by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hs, hd]
  rw [acquittal_weighed_iff hα hK (hK.trans_le hKe) hav (by linarith)]
  have e1 : (1 : ℝ) / e + (∑ i ∈ I, β i * r i) / α = (α / e + ∑ i ∈ I, β i * r i) / α := by field_simp
  rw [e1, div_le_div_iff_of_pos_right hα]
  have e2 : α * (K / e) = α / e * K := by ring
  rw [e2, mul_le_mul_iff_left₀ hK]
  constructor <;> intro h <;> linarith

theorem struck_convictions {ε : Type*} [DecidableEq ε] {E R : Finset ε} {g i : ε → ℝ} {π s m : ℝ} (hR : R ⊆ E)
    (hg : ∀ e ∈ E, 0 ≤ g e) (hi : ∀ e ∈ E, 0 ≤ i e) (hπ : 0 ≤ π) (hπ1 : π ≤ 1) (hms : m ≤ s) :
    (∑ e ∈ E, (g e - i e) * (if e ∈ R then s else 0) ≤
        ∑ e ∈ E, (g e - i e) * (if e ∈ R then (if i e < g e then s else m) else 0)) ∧
      (∀ e ∈ E, (if e ∈ R then (if i e < g e then s else m) else 0) ≤ if e ∈ R then s else 0) ∧
      FiniteLots.Weak E (fun e => π * g e + (1 - π) * i e)
        (fun e => -(if e ∈ R then (if i e < g e then s else m) else 0)) (fun e => -(if e ∈ R then s else 0)) ∧
      (m < s → (∃ e ∈ R, g e ≤ i e ∧ 0 < π * g e + (1 - π) * i e) →
        FiniteLots.Sup E (fun e => π * g e + (1 - π) * i e)
          (fun e => -(if e ∈ R then (if i e < g e then s else m) else 0)) (fun e => -(if e ∈ R then s else 0))) := by
  have hle : ∀ e ∈ E, (if e ∈ R then (if i e < g e then s else m) else 0) ≤ if e ∈ R then s else 0 := fun e _ => by
    split_ifs <;> linarith
  have hw : ∀ e ∈ E, 0 ≤ π * g e + (1 - π) * i e := fun e he =>
    add_nonneg (mul_nonneg hπ (hg e he)) (mul_nonneg (sub_nonneg.2 hπ1) (hi e he))
  refine ⟨Finset.sum_le_sum fun e he => ?_, hle, fun φ hφ => Finset.sum_le_sum fun e he =>
    mul_le_mul_of_nonneg_left (hφ.1 (neg_le_neg (hle e he))) (hw e he), ?_⟩
  · split_ifs with h1 h2
    · exact le_rfl
    · nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h2)) (sub_nonneg.2 hms)]
    · exact le_rfl
  · rintro hlt ⟨e, he, h1, h2⟩
    refine FiniteLots.sup_of_le hw (fun e he => neg_le_neg (hle e he)) (hR he) h2 ?_
    simp only [he, ↓reduceIte, not_lt.2 h1]
    linarith

theorem convict_everyone {π s h : ℝ} (hπ : 0 < π) (hs : 0 < s) (hsh : s ≤ h) (hlt : s < π * h) :
    FiniteLots.Sup Finset.univ ![1, π] ![-s, 0] ![0, -h] := by
  refine ExchangeMoves.exchange_sup (fun i _ => by fin_cases i; exacts [zero_le_one, hπ.le]) ?_ ?_ (Or.inl ?_)
  · intro i _ j _ hg hl
    fin_cases i <;> fin_cases j <;> simp at hg hl ⊢ <;> linarith
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith

section Numbers

example (ht : t ∈ Icc (0 : ℝ) 1) : Permitted (val (1 / 2) 2 1 5) t ↔ 5 / 7 ≤ t := by
  rw [lots_above (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht]
  norm_num

example (ht : t ∈ Icc (0 : ℝ) 1) : Permitted (val (1 / 2) 2 1 3) t ↔ 3 / 5 ≤ t ∧ t ≤ 3 / 4 := by
  rw [lots_at (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht]
  norm_num

example (ht : t ∈ Icc (0 : ℝ) 1) : Permitted (val (1 / 2) 1 0 1) t ↔ 1 / 2 ≤ t ∧ t ≤ 1 / 2 := by
  rw [lots_at (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht]
  norm_num

example (ht : t ∈ Icc (0 : ℝ) 1) : Permitted (val (1 / 2) 2 1 (5 / 2)) t ↔ t ≤ 5 / 7 := by
  rw [lots_below (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht]
  norm_num

example (ht : t ∈ Icc (0 : ℝ) 1) : Permitted (val (1 / 2) 2 1 1) t ↔ t ≤ 1 / 3 := by
  rw [lots_below (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht]
  norm_num

example (ht : t ∈ Icc (0 : ℝ) 1) : Permitted (val (1 / 2) 1 2 3) t ↔ 3 / 5 ≤ t ∧ t ≤ 3 / 4 := by
  rw [lots_at_of_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht]
  norm_num

example (ht : t ∈ Icc (0 : ℝ) 1) : Permitted (val (1 / 2) 1 2 5) t ↔ 5 / 7 ≤ t := by
  rw [lots_above_of_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht]
  norm_num

example (ht : t ∈ Icc (0 : ℝ) 1) : (Permitted (val (1 / 2) 1 2 (5 / 2)) t ↔ t ≤ 5 / 7) ∧
    (Permitted (val (1 / 2) 1 2 2) t ↔ t ≤ 1 / 2) := by
  rw [lots_below_of_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht,
    lots_below_of_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht]
  norm_num

example : DrawRanges.Beats (val (2 / 3) 2 1 2) 1 0 :=
  (measure_beats_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example : DrawRanges.Beats (val (1 / 2) 2 1 1) 0 1 :=
  (none_beats_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example : ¬ DrawRanges.Beats (val (7 / 10) 3 1 2) 1 0 ∧ ¬ DrawRanges.Beats (val (7 / 10) 3 1 2) 0 1 := by
  rw [measure_beats_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    none_beats_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : FiniteLots.Sup Finset.univ ![1 / 2, 1 / 4] ![0, 2 - 2] ![0 - 1, 2] :=
  (right_kept_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
    (by norm_num)

example : ∀ φ, Chooser φ → 2 * φ (0 - 1 / (1 / 2)) + ∑ i, ![(1 : ℝ), 3] i * (![0, 0] i * φ (0 - 1) + (1 - ![0, 0] i) * φ 0) ≤
    2 * φ 0 + ∑ i, ![(1 : ℝ), 3] i * (![1, 1] i * φ (0 - 1) + (1 - ![1, 1] i) * φ 0) :=
  (acquittal_standings_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl).2
    (by norm_num [Fin.sum_univ_two])

example : FiniteLots.Sup (Finset.univ : Finset (Fin 2)) (fun e => 1 / 4 * ![3 / 4, 1 / 4] e + (1 - 1 / 4) * ![1 / 4, 3 / 4] e)
    (fun e => -(if e ∈ (Finset.univ : Finset (Fin 2)) then
      (if (![1 / 4, 3 / 4] : Fin 2 → ℝ) e < ![3 / 4, 1 / 4] e then 1 else 1 / 4) else 0))
    (fun e => -(if e ∈ (Finset.univ : Finset (Fin 2)) then 1 else 0)) := by
  refine (struck_convictions (g := ![3 / 4, 1 / 4]) (i := ![1 / 4, 3 / 4]) (π := 1 / 4) (s := 1) (m := 1 / 4)
    (Finset.Subset.refl _) (fun e _ => by fin_cases e <;> norm_num) (fun e _ => by fin_cases e <;> norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2 (by norm_num) ⟨1, Finset.mem_univ _, by norm_num, by norm_num⟩

example : FiniteLots.Sup Finset.univ ![1, 1 / 4] ![-1, 0] ![0, -8] :=
  convict_everyone (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : ∀ φ, Chooser φ → 2 * φ (0 - 3) + (0 * φ (1 - 2) + (5 - 0) * φ 1) ≤ 2 * φ 0 + (3 * φ (1 - 2) + (5 - 3) * φ 1) :=
  (acquittal_weighed_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example : ∀ φ, Chooser φ → val (1 / 2) 1 2 2 φ 1 ≤ val (1 / 2) 1 2 2 φ 0 :=
  (none_weak_iff_of_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 le_rfl

end Numbers

end Lex.CoercionLots

namespace Lex.DueProcess.Verdicts

variable {W : World} {C : Contract W} {l l' : C.Law} (V : Verdicts C l l')

theorem superior_at_balance_iff (hS : V.Severe) (hH : V.dHarm < 0) (hU : V.U = 0) :
    C.Superior l' l ↔ ¬ (V.wA = V.wV ∧ V.pen = V.harm) := by
  have hA := C.chance_pos V.accused
  have hW : 0 < -(C.chance V.victim * V.dHarm) := by nlinarith [mul_pos (C.chance_pos V.victim) (neg_pos.2 hH)]
  have hU' : C.chance V.accused * V.dConv * V.pen = -(C.chance V.victim * V.dHarm) * V.harm := by
    have := hU; unfold U at this; linarith
  have hC : 0 < C.chance V.accused * V.dConv := by
    by_contra hn
    linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) V.pen_pos.le, mul_pos hW V.harm_pos]
  have key := CoercionLots.right_kept_iff hC hW V.pen_pos V.harm_pos hS.start hS.finish hU'.ge
  have hD : ∀ φ : ℝ → ℝ, V.D φ = (C.chance V.accused * V.dConv * φ V.wA +
      -(C.chance V.victim * V.dHarm) * φ (V.wV - V.harm)) - (C.chance V.accused * V.dConv * φ (V.wA - V.pen) +
      -(C.chance V.victim * V.dHarm) * φ V.wV) := fun φ => by unfold D lossA lossV; ring
  rw [General.superior_iff_delta _ fun s b hb => V.outside hb]
  have e : (¬ (V.wA = V.wV ∧ V.pen = V.harm)) ↔
      ¬ (-(C.chance V.victim * V.dHarm) * V.harm = C.chance V.accused * V.dConv * V.pen ∧ V.wA = V.wV ∧ V.pen = V.harm) :=
    not_congr ⟨fun h => ⟨hU'.symm, h⟩, fun h => h.2⟩
  rw [e, ← key.2]
  simp only [delta_eq, hD, FiniteLots.Sup, FiniteLots.Weak, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_nonneg, sub_pos]

open Evidence.Models Worlds in

example : ∃ (C : Contract (humans 3)) (l l' : C.Law) (V : Verdicts C l l'), V.Severe ∧ V.dHarm < 0 ∧ V.U = 0 ∧
    C.Superior l' l := by
  have hA : (-2 : ℝ) ≤ 0 := by norm_num
  set V := vV hA one_pos le_rfl three_pos silenceCv badA with hV
  have hS : V.Severe := ⟨by norm_num [V, vV], by norm_num [V, vV]⟩
  have hH : V.dHarm = -1 := by
    simp only [V, dHarm, vV, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    norm_num [silenceCv, badA]
  have hC : V.dConv = 3 := by
    simp only [V, dConv, vV, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    norm_num [silenceCv, badA]
  have hU : V.U = 0 := by
    rw [U, hH, hC]
    simp [V, vV]
  have hH' : V.dHarm < 0 := by rw [hH]; norm_num
  have hSup := (V.superior_at_balance_iff hS hH' hU).2 fun h => by
    have := h.1
    norm_num [V, vV] at this
  exact ⟨_, _, _, V, hS, hH', hU, hSup⟩

end Lex.DueProcess.Verdicts

namespace Lex.NydKrCourts.Detention

open Classical Finset Filter Contract

variable {W : World} {C : Contract W} (K : Detention C)

theorem release_superior_at_balance (hm : 0 < K.m) (hord : K.wD ≤ K.wK - K.V) (hle : K.m * K.V ≤ K.P * K.D)
    (hrel : K.release ∈ C.feasible) : C.Superior K.release K.cont ∧ ¬ C.Justified K.cont := by
  have hpref := (K.release_prefers_iff hm hord).2 hle
  have hpos : 0 < Contract.delta C {K.creditor, K.debtor} (fun z => min z K.wD) K.release K.cont := by
    rw [K.delta_eq]
    refine mul_pos (C.chance_pos _) ?_
    rw [min_self, min_eq_left (by linarith [K.D_pos] : K.wD - K.D ≤ K.wD), min_eq_right hord,
      min_eq_right (by linarith [K.V_pos] : K.wD ≤ K.wK)]
    nlinarith [mul_pos (lt_of_lt_of_le hm K.m_le_P) K.D_pos]
  have hsup : C.Superior K.release K.cont :=
    ⟨hpref, _, chooser_min K.wD, (Contract.eventually_value_sub _ K.outside _).mono fun _ hT => by linarith⟩
  exact ⟨hsup, Contract.not_justified_of_superior hrel hsup⟩

def tab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then 0 else -1) else if b = 1 then (if l then 0 else if s = 0 then 3 else 0) else 9

noncomputable def atBalance : Detention (SmallTable.mk tab) where
  debtor := (0 : Fin 5)
  creditor := (1 : Fin 5)
  ne := by decide
  release := true
  cont := false
  wD := 0
  wK := 3
  D := 1
  V := 3
  D_pos := one_pos
  V_pos := three_pos
  comply s := s = (0 : Fin 3)
  chance_eq := rfl
  rel_d s := by show tab true s 0 = 0; norm_num [tab]
  cont_d s := by show tab false s 0 = 0 - 1; norm_num [tab]
  rel_k s := by show tab true s 1 = 3 - 3; norm_num [tab]
  cont_k s := by
    show tab false s 1 = 3 - @ite ℝ (s = (0 : Fin 3)) (Classical.propDecidable _) 0 3
    by_cases h : s = (0 : Fin 3) <;> simp [tab, h]
  other s b h1 h2 := by
    show tab true s b = tab false s b
    have e1 : b ≠ (1 : Fin 5) := h1
    have e0 : b ≠ (0 : Fin 5) := h2
    simp [tab, e0, e1]

example : (SmallTable.mk tab).Superior true false ∧ ¬ (SmallTable.mk tab).Justified false := by
  have hm : atBalance.m = 1 := by
    unfold Detention.m
    rw [Finset.sum_filter]
    show ∑ s : Fin 3, @ite ℝ (s = 0) (Classical.propDecidable _) 1 0 = 1
    rw [Fin.sum_univ_three]
    norm_num
  have hP : atBalance.P = 3 := by
    show ∑ _s : Fin 3, (1 : ℝ) = 3
    simp
  refine atBalance.release_superior_at_balance (by rw [hm]; exact one_pos) ?_ ?_ trivial
  · show (0 : ℝ) ≤ 3 - 3
    norm_num
  · rw [hm, hP]
    show (1 : ℝ) * 3 ≤ 3 * 1
    norm_num

end Lex.NydKrCourts.Detention
