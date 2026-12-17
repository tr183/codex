import Lex.Rectification
import Lex.PublicCoinFixity

namespace Lex.CoinRange

open Finset Contract Worlds.Space4 Rectification.Models

set_option linter.unusedVariables false

abbrev Coin := Set.Icc (0 : ℝ) 1

def deal : Coin := ⟨0, by norm_num, by norm_num⟩

def bar : Coin := ⟨1, by norm_num, by norm_num⟩

noncomputable def wC (t : Coin) (_ : Fin 4) : B4 → ℝ := row 2 (4 - 4 * t.1) (1 + 3 * t.1) (1 + 3 * t.1)

theorem coin_zero (s : Fin 4) : wC deal s = wS false s := by
  funext b; norm_num [wC, wS, deal]

theorem coin_one (s : Fin 4) : wC bar s = wS true s := by
  funext b; simp [wC, wS, bar]; norm_num

noncomputable abbrev CC (F : Set Coin) : Contract sw := spaceC Coin F wC fun _ _ => 2

noncomputable def c37 : Coin := ⟨3 / 7, by norm_num, by norm_num⟩

@[simp] theorem deal_val : deal.1 = 0 := rfl
@[simp] theorem bar_val : bar.1 = 1 := rfl
@[simp] theorem c37_val : c37.1 = 3 / 7 := rfl

noncomputable def V (φ : ℝ → ℝ) (t : Coin) : ℝ := φ 2 + φ (4 - 4 * t.1) + 2 * φ (1 + 3 * t.1)

theorem sum_wC (φ : ℝ → ℝ) (t : Coin) : ∑ s : Fin 4, ∑ b : B4, φ (wC t s b) = 4 * V φ t := by
  simp only [wC, V]; rw [sum_row]; ring

theorem sup_coin {F : Set Coin} {s t : Coin} (hle : ∀ φ, Chooser φ → V φ t ≤ V φ s) (hlt : V id t < V id s) :
    (CC F).Superior s t :=
  sup_mk (fun φ hφ => by rw [sum_wC, sum_wC]; linarith [hle φ hφ]) chooser_id (by rw [sum_wC, sum_wC]; linarith)

theorem notSup_coin {F : Set Coin} {s t : Coin} {φ0 : ℝ → ℝ} (h0 : Chooser φ0) (h : V φ0 s < V φ0 t) :
    ¬ (CC F).Superior s t :=
  notSup_mk h0 (by rw [sum_wC, sum_wC]; linarith)

theorem mix_le {φ : ℝ → ℝ} (hφ : Chooser φ) {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * φ x + b * φ y ≤ φ (a * x + b * y) := by
  have h := hφ.2.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simpa [smul_eq_mul] using h

theorem threeSevenths_beats (F : Set Coin) {t : Coin} (ht : t.1 < 3 / 7) : (CC F).Superior c37 t := by
  refine sup_coin (fun φ hφ => ?_) ?_
  · have h := mix_le hφ (a := 1 / 3) (b := 2 / 3) (x := 4 - 4 * t.1) (y := 1 + 3 * t.1) (by norm_num) (by norm_num)
      (by norm_num)
    have hm := hφ.1 (show 1 / 3 * (4 - 4 * t.1) + 2 / 3 * (1 + 3 * t.1) ≤ 16 / 7 by linarith)
    simp only [V, c37_val]
    have e1 : (4 : ℝ) - 4 * (3 / 7) = 16 / 7 := by norm_num
    have e2 : (1 : ℝ) + 3 * (3 / 7) = 16 / 7 := by norm_num
    rw [e1, e2]
    linarith
  · simp only [V, c37_val, id]
    linarith

theorem not_beaten {t s : Coin} (ht : 3 / 7 ≤ t.1) (F : Set Coin) : ¬ (CC F).Superior s t := by
  have hs0 := s.2.1
  have hs1 := s.2.2
  have ht1 := t.2.2
  rcases lt_trichotomy s.1 t.1 with hst | hst | hst
  · refine notSup_coin chooser_id ?_
    simp only [V, id]; linarith
  · have : s = t := Subtype.ext hst
    subst this
    exact superior_irrefl _
  · by_cases hh : t.1 ≤ 1 / 2
    · refine notSup_coin (chooser_min (4 - 4 * t.1)) ?_
      simp only [V]
      rw [min_eq_left (show (2 : ℝ) ≤ 4 - 4 * t.1 by linarith), min_self,
        min_eq_right (show 4 - 4 * t.1 ≤ 1 + 3 * t.1 by linarith),
        min_eq_left (show 4 - 4 * s.1 ≤ 4 - 4 * t.1 by linarith),
        min_eq_right (show 4 - 4 * t.1 ≤ 1 + 3 * s.1 by linarith)]
      linarith
    · push_neg at hh
      refine notSup_coin (chooser_min 2) ?_
      simp only [V]
      rw [min_self, min_eq_left (show 4 - 4 * t.1 ≤ (2 : ℝ) by linarith),
        min_eq_right (show (2 : ℝ) ≤ 1 + 3 * t.1 by linarith),
        min_eq_left (show 4 - 4 * s.1 ≤ (2 : ℝ) by linarith),
        min_eq_right (show (2 : ℝ) ≤ 1 + 3 * s.1 by linarith)]
      linarith

theorem justified_iff (t : Coin) : (CC Set.univ).Justified t ↔ 3 / 7 ≤ t.1 := by
  constructor
  · intro hj
    by_contra h
    exact hj.2 _ (Set.mem_univ _) (threeSevenths_beats _ (not_le.1 h))
  · intro ht
    exact ⟨Set.mem_univ _, fun s _ => not_beaten ht _⟩

theorem justified_set : {t : Coin | (CC Set.univ).Justified t} = {t | 3 / 7 ≤ t.1} := by
  ext t; exact justified_iff t

theorem deal_beaten_iff (F : Set Coin) (s : Coin) : (CC F).Superior s deal ↔ 0 < s.1 ∧ s.1 ≤ 3 / 4 := by
  have hs0 := s.2.1
  have hs1 := s.2.2
  constructor
  · intro h
    by_contra hn
    rcases le_or_gt s.1 0 with h0 | h0
    · have : s = deal := Subtype.ext (le_antisymm h0 hs0)
      subst this
      exact superior_irrefl _ h
    · have h34 : 3 / 4 < s.1 := by
        by_contra h'
        exact hn ⟨h0, not_lt.1 h'⟩
      refine notSup_coin (F := F) (s := s) (t := deal) (chooser_min 1) ?_ h
      simp only [V, deal_val]
      rw [min_eq_right (show (1 : ℝ) ≤ 2 by norm_num), min_eq_left (show (4 : ℝ) - 4 * s.1 ≤ 1 by linarith),
        min_eq_right (show (1 : ℝ) ≤ 1 + 3 * s.1 by linarith)]
      norm_num
      linarith
  · rintro ⟨h0, h34⟩
    refine sup_coin (fun φ hφ => ?_) ?_
    · simp only [V, deal_val]

      have h1 := mix_le hφ (a := 1 - s.1) (b := s.1) (x := 1) (y := 4) (by linarith) hs0 (by ring)
      have h2 := mix_le hφ (a := 4 * s.1 / 3) (b := 1 - 4 * s.1 / 3) (x := 1) (y := 4) (by linarith) (by linarith)
        (by ring)
      have e1 : (1 - s.1) * 1 + s.1 * 4 = 1 + 3 * s.1 := by ring
      have e2 : 4 * s.1 / 3 * 1 + (1 - 4 * s.1 / 3) * 4 = 4 - 4 * s.1 := by ring
      rw [e1] at h1
      rw [e2] at h2
      have hm := hφ.1 (show (1 : ℝ) ≤ 4 by norm_num)
      have e3 : (4 : ℝ) - 4 * 0 = 4 := by norm_num
      have e4 : (1 : ℝ) + 3 * 0 = 1 := by norm_num
      rw [e3, e4]
      nlinarith
    · simp only [V, deal_val, id]
      linarith

theorem deal_bar_two : (CC {deal, bar}).Justified deal ∧ (CC {deal, bar}).Justified bar := by
  have hdb : ¬ (CC {deal, bar}).Superior deal bar := by
    refine notSup_coin chooser_id ?_
    simp only [V, deal_val, bar_val, id]; norm_num
  have hbd : ¬ (CC {deal, bar}).Superior bar deal := by
    refine notSup_coin (chooser_min 1) ?_
    simp only [V, deal_val, bar_val]; norm_num
  refine ⟨⟨Or.inl rfl, fun l' hl' => ?_⟩, ⟨Or.inr rfl, fun l' hl' => ?_⟩⟩
  · rcases hl' with rfl | rfl
    · exact superior_irrefl _
    · exact hbd
  · rcases hl' with rfl | rfl
    · exact hdb
    · exact superior_irrefl _

theorem deal_justified_three_iff (s : Coin) :
    (CC {deal, bar, s}).Justified deal ↔ ¬ (0 < s.1 ∧ s.1 ≤ 3 / 4) := by
  constructor
  · intro hj hs
    exact hj.2 s (by simp) ((deal_beaten_iff _ s).2 hs)
  · intro hs
    refine ⟨Or.inl rfl, fun l' hl' => ?_⟩
    rcases hl' with h' | h' | h'
    · subst h'; exact superior_irrefl _
    · rw [h']
      refine notSup_coin (chooser_min 1) ?_
      simp only [V, deal_val, bar_val]; norm_num
    · rw [Set.mem_singleton_iff] at h'
      rw [h']
      exact fun h => hs ((deal_beaten_iff _ _).1 h)

theorem bar_both_deal_differs :
    (CC {deal, bar}).Justified bar ∧ (CC Set.univ).Justified bar ∧
      (CC {deal, bar}).Justified deal ∧ ¬ (CC Set.univ).Justified deal := by
  refine ⟨deal_bar_two.2, (justified_iff bar).2 (by norm_num), deal_bar_two.1, fun h => ?_⟩
  have := (justified_iff deal).1 h
  simp at this; linarith

end Lex.CoinRange
