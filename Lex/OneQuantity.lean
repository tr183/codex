import Lex.NoGap
import Lex.DrawRanges
import Lex.ExchangeMoves

namespace Lex.OneQuantity

open Finset Contract FiniteLots Filter Topology

variable {ι : Type*} {P : Finset ι} {w lev r x : ι → ℝ}

def Rise (P : Finset ι) (w lev r : ι → ℝ) : Prop :=
  ∀ c, ∑ i ∈ P, (if r i < 0 ∧ lev i ≤ c then w i * -r i else 0) ≤ ∑ i ∈ P, if 0 < r i ∧ lev i < c then w i * r i else 0

theorem rise_of_weak {δ : ℝ} (hδ : 0 < δ) (hw : ∀ i ∈ P, 0 ≤ w i) (hx : ∀ i ∈ P, x i ≤ lev i + δ * r i)
    (hW : Weak P w x lev) : Rise P w lev r := by
  intro c
  have h := weak_iff_caps.1 hW c
  have key : ∀ i ∈ P, w i * min (x i) c - w i * min (lev i) c ≤
      δ * ((if 0 < r i ∧ lev i < c then w i * r i else 0) - if r i < 0 ∧ lev i ≤ c then w i * -r i else 0) := by
    intro i hi
    have hxi := hx i hi
    have hwi := hw i hi
    have aux : ∀ d, min (x i) c - min (lev i) c ≤ δ * d →
        w i * min (x i) c - w i * min (lev i) c ≤ δ * (w i * d) := fun d hd => by
      nlinarith [mul_le_mul_of_nonneg_left hd hwi]
    rcases lt_trichotomy (r i) 0 with hr | hr | hr
    · have hδr : δ * r i < 0 := mul_neg_of_pos_of_neg hδ hr
      rw [ite_eq_right (fun h => absurd h.1 (not_lt.2 hr.le))]
      by_cases hc : lev i ≤ c
      · rw [ite_eq_left ⟨hr, hc⟩]
        have := aux (r i) (by rw [min_eq_left hc]; linarith [min_le_left (x i) c])
        linarith
      · rw [ite_eq_right (fun h => hc h.2)]
        have := aux 0 (by rw [min_eq_right (not_le.1 hc).le]; linarith [min_le_right (x i) c])
        linarith
    · rw [ite_eq_right (fun h => absurd h.1 (by simp [hr])), ite_eq_right (fun h => absurd h.1 (by simp [hr]))]
      have := aux 0 (by rw [hr] at hxi; linarith [min_le_min_right c (show x i ≤ lev i by linarith)])
      linarith
    · have hδr : 0 < δ * r i := mul_pos hδ hr
      rw [ite_eq_right (c := r i < 0 ∧ _) (fun h => absurd h.1 (not_lt.2 hr.le))]
      by_cases hc : lev i < c
      · rw [ite_eq_left ⟨hr, hc⟩]
        have := aux (r i) (by rw [min_eq_left hc.le]; linarith [min_le_left (x i) c])
        linarith
      · rw [ite_eq_right (fun h => hc h.2)]
        have := aux 0 (by rw [min_eq_right (not_lt.1 hc)]; linarith [min_le_right (x i) c])
        linarith
  have hs := Finset.sum_le_sum key
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hs
  have : 0 ≤ δ * (∑ i ∈ P, (if 0 < r i ∧ lev i < c then w i * r i else 0) -
    ∑ i ∈ P, if r i < 0 ∧ lev i ≤ c then w i * -r i else 0) := by linarith
  linarith [nonneg_of_mul_nonneg_right this hδ]

theorem Rise.total (hR : Rise P w lev r) : 0 ≤ ∑ i ∈ P, w i * r i := by
  have hc : ∀ i ∈ P, lev i < ∑ j ∈ P, |lev j| + 1 := fun i hi => by
    have := Finset.single_le_sum (f := fun j => |lev j|) (fun j _ => abs_nonneg _) hi
    linarith [le_abs_self (lev i)]
  have h := hR (∑ j ∈ P, |lev j| + 1)
  have e : ∑ i ∈ P, w i * r i = ∑ i ∈ P, (if 0 < r i ∧ lev i < ∑ j ∈ P, |lev j| + 1 then w i * r i else 0) -
      ∑ i ∈ P, if r i < 0 ∧ lev i ≤ ∑ j ∈ P, |lev j| + 1 then w i * -r i else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases lt_trichotomy (r i) 0 with hr | hr | hr
    · rw [ite_eq_right (fun h => absurd h.1 (not_lt.2 hr.le)), ite_eq_left ⟨hr, (hc i hi).le⟩]; ring
    · simp [hr]
    · rw [ite_eq_left ⟨hr, hc i hi⟩, ite_eq_right (fun h => absurd h.1 (not_lt.2 hr.le)), sub_zero]
  rw [e]; linarith

theorem lower_mover (hw : ∀ i ∈ P, 0 ≤ w i) (hR : Rise P w lev r) {i : ι} (hi : i ∈ P) (hwi : 0 < w i) (hri : r i < 0) :
    ∃ j ∈ P, 0 < w j ∧ r j ≠ 0 ∧ lev j < lev i := by
  by_contra hno
  push Not at hno
  have h := hR (lev i)
  have h0 : ∑ j ∈ P, (if 0 < r j ∧ lev j < lev i then w j * r j else 0) ≤ 0 := Finset.sum_nonpos fun j hj => by
    split_ifs with hc
    · rcases (hw j hj).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
      · exact absurd hc.2 (not_lt.2 (hno j hj h0 hc.1.ne'))
    · exact le_rfl
  have h1 : w i * -r i ≤ ∑ j ∈ P, if r j < 0 ∧ lev j ≤ lev i then w j * -r j else 0 := by
    have := Finset.single_le_sum (f := fun j => if r j < 0 ∧ lev j ≤ lev i then w j * -r j else 0) (s := P)
      (fun j hj => by
        split_ifs with hc
        · exact mul_nonneg (hw j hj) (by linarith [hc.1])
        · exact le_rfl) hi
    simpa [hri] using this
  nlinarith [mul_pos hwi (neg_pos.2 hri)]

theorem sup_of_rise {δ : ℝ} (hδ : 0 < δ) (hw : ∀ i ∈ P, 0 ≤ w i) (hx : ∀ i ∈ P, x i = lev i + δ * r i)
    (hsep : ∀ i ∈ P, ∀ j ∈ P, lev j < lev i → x j ≤ x i) (hR : Rise P w lev r) (hm : ∃ i ∈ P, 0 < w i ∧ r i ≠ 0) :
    Sup P w x lev := by
  classical
  have hup : ∀ i ∈ P, 0 ≤ r i → lev i ≤ x i := fun i hi h => by rw [hx i hi]; nlinarith
  have hdn : ∀ i ∈ P, r i ≤ 0 → x i ≤ lev i := fun i hi h => by rw [hx i hi]; nlinarith
  refine ⟨weak_iff_caps.2 fun c => ?_, ?_⟩
  · by_cases hF : (P.filter fun i => r i < 0 ∧ x i < c).Nonempty
    · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image _ lev hF
      rw [Finset.mem_filter] at hi₀
      have key : ∀ i ∈ P, δ * ((if 0 < r i ∧ lev i < lev i₀ then w i * r i else 0) -
          if r i < 0 ∧ lev i ≤ lev i₀ then w i * -r i else 0) ≤ w i * min (x i) c - w i * min (lev i) c := by
        intro i hi
        have hwi := hw i hi
        have aux : ∀ d, δ * d ≤ min (x i) c - min (lev i) c →
            δ * (w i * d) ≤ w i * min (x i) c - w i * min (lev i) c := fun d hd => by
          nlinarith [mul_le_mul_of_nonneg_left hd hwi]
        rcases lt_trichotomy (r i) 0 with hr | hr | hr
        · rw [ite_eq_right (fun h => absurd h.1 (not_lt.2 hr.le))]
          by_cases hc : lev i ≤ lev i₀
          · rw [ite_eq_left ⟨hr, hc⟩]
            have := aux (r i) (by
              have h1 := hdn i hi hr.le
              have h2 := hx i hi
              rcases le_total (x i) c with h | h
              · rw [min_eq_left h]; linarith [min_le_left (lev i) c]
              · rw [min_eq_right h]
                have := mul_neg_of_pos_of_neg hδ hr
                linarith [min_le_right (lev i) c])
            linarith
          · rw [ite_eq_right (fun h => hc h.2)]
            have hge : c ≤ x i := by
              by_contra hlt
              exact hc (hmax i (Finset.mem_filter.2 ⟨hi, hr, not_le.1 hlt⟩))
            have := aux 0 (by rw [min_eq_right hge]; linarith [min_le_right (lev i) c])
            linarith
        · rw [ite_eq_right (fun h => absurd h.1 (by simp [hr])), ite_eq_right (fun h => absurd h.1 (by simp [hr]))]
          have := aux 0 (by linarith [min_le_min_right c (hup i hi hr.ge)])
          linarith
        · rw [ite_eq_right (c := r i < 0 ∧ _) (fun h => absurd h.1 (not_lt.2 hr.le))]
          by_cases hc : lev i < lev i₀
          · rw [ite_eq_left ⟨hr, hc⟩]
            have h1 := hsep i₀ hi₀.1 i hi hc
            have h2 := hup i hi hr.le
            have := aux (r i) (by
              rw [min_eq_left (by linarith [hi₀.2.2] : x i ≤ c), min_eq_left (by linarith [hi₀.2.2] : lev i ≤ c), hx i hi]
              linarith)
            linarith
          · rw [ite_eq_right (fun h => hc h.2)]
            have := aux 0 (by linarith [min_le_min_right c (hup i hi hr.le)])
            linarith
      have hs := Finset.sum_le_sum key
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hs
      have := mul_nonneg hδ.le (sub_nonneg.2 (hR (lev i₀)))
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
      rcases le_or_gt 0 (r i) with h | h
      · exact min_le_min_right c (hup i hi h)
      · have hge : c ≤ x i := by
          by_contra hlt
          have : i ∈ P.filter fun i => r i < 0 ∧ x i < c := Finset.mem_filter.2 ⟨hi, h, not_le.1 hlt⟩
          rw [hF] at this; simp at this
        rw [min_eq_right hge]; exact min_le_right _ _
  ·
    have hM : (P.filter fun i => 0 < w i ∧ r i ≠ 0).Nonempty := by
      obtain ⟨i, hi, h⟩ := hm; exact ⟨i, Finset.mem_filter.2 ⟨hi, h⟩⟩
    obtain ⟨i₁, hi₁, hmin⟩ := Finset.exists_min_image _ lev hM
    rw [Finset.mem_filter] at hi₁
    obtain ⟨hi₁P, hwi₁, hri₁⟩ := hi₁
    have hneg : ∀ i ∈ P, 0 < w i → r i < 0 → lev i₁ < lev i := fun i hi hwi hri => by
      obtain ⟨j, hj, hwj, hrj, hlt⟩ := lower_mover hw hR hi hwi hri
      exact (hmin j (Finset.mem_filter.2 ⟨hj, hwj, hrj⟩)).trans_lt hlt
    have hpos : 0 < r i₁ := by
      rcases lt_or_gt_of_ne hri₁ with h | h
      · exact absurd (hneg i₁ hi₁P hwi₁ h) (lt_irrefl _)
      · exact h
    have hlt : lev i₁ < x i₁ := by rw [hx i₁ hi₁P]; nlinarith
    refine ⟨fun y => min y (x i₁), chooser_min _, Finset.sum_lt_sum (fun i hi => ?_) ⟨i₁, hi₁P, ?_⟩⟩
    · rcases (hw i hi).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ h0.le
      rcases le_or_gt 0 (r i) with h | h
      · exact min_le_min_right _ (hup i hi h)
      · show min (lev i) (x i₁) ≤ min (x i) (x i₁)
        rw [min_eq_right (hsep i hi i₁ hi₁P (hneg i hi h0 h))]; exact min_le_right _ _
    · refine mul_lt_mul_of_pos_left ?_ hwi₁
      show min (lev i₁) (x i₁) < min (x i₁) (x i₁)
      rw [min_self, min_eq_left hlt.le]; exact hlt

theorem eventually_sep (lev r : ι → ℝ) (P : Finset ι) (t : ℝ) :
    ∀ᶠ u in 𝓝[>] t, ∀ i ∈ P, ∀ j ∈ P, lev j < lev i → lev j + (u - t) * r j ≤ lev i + (u - t) * r i := by
  refine (Filter.eventually_all_finset P).2 fun i _ => (Filter.eventually_all_finset P).2 fun j _ => ?_
  by_cases h : lev j < lev i
  · have hc : ∀ k : ι, Continuous fun u : ℝ => lev k + (u - t) * r k := fun k => by fun_prop
    have : ∀ᶠ u in 𝓝 t, lev j + (u - t) * r j < lev i + (u - t) * r i :=
      (hc j).continuousAt.eventually_lt (hc i).continuousAt (by simpa using h)
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun u hu _ => hu.le
  · exact Eventually.of_forall fun u hu => absurd hu h

theorem greater_beats_iff {l : ι → ℝ → ℝ} {S : Set ℝ} {t : ℝ} (hS : ∀ᶠ u in 𝓝[>] t, u ∈ S) (hw : ∀ i ∈ P, 0 ≤ w i)
    (hup : ∀ i ∈ P, ∀ u ∈ S, t < u → l i u ≤ l i t + (u - t) * r i)
    (hloc : ∀ i ∈ P, ∀ᶠ u in 𝓝[>] t, l i u = l i t + (u - t) * r i) :
    (∃ u ∈ S, t < u ∧ Sup P w (fun i => l i u) fun i => l i t) ↔
      Rise P w (fun i => l i t) r ∧ ∃ i ∈ P, 0 < w i ∧ r i ≠ 0 := by
  constructor
  · rintro ⟨u, hu, htu, hs⟩
    refine ⟨rise_of_weak (sub_pos.2 htu) hw (fun i hi => hup i hi u hu htu) hs.1, ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨φ, hφ, hlt⟩ := hs.2
    refine absurd hlt (not_lt.2 (Finset.sum_le_sum fun i hi => ?_))
    rcases (hw i hi).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left (hφ.1 ?_) h0.le
      have := hup i hi u hu htu
      rw [hno i hi h0, mul_zero, add_zero] at this
      exact this
  · rintro ⟨hR, hm⟩
    have h1 : ∀ᶠ u in 𝓝[>] t, ∀ i ∈ P, l i u = l i t + (u - t) * r i := (Filter.eventually_all_finset P).2 hloc
    obtain ⟨u, ⟨⟨hu, hl⟩, hsep⟩, htu⟩ := (((hS.and h1).and (eventually_sep (fun i => l i t) r P t)).and
      self_mem_nhdsWithin).exists
    refine ⟨u, hu, htu, sup_of_rise (sub_pos.2 htu) hw hl (fun i hi j hj h => ?_) hR hm⟩
    simp only [hl i hi, hl j hj]
    exact hsep i hi j hj h

theorem smaller_beats_iff {l : ι → ℝ → ℝ} {S : Set ℝ} {t : ℝ} (hS : ∀ᶠ u in 𝓝[<] t, u ∈ S) (hw : ∀ i ∈ P, 0 ≤ w i)
    (hup : ∀ i ∈ P, ∀ u ∈ S, u < t → l i u ≤ l i t + (u - t) * r i)
    (hloc : ∀ i ∈ P, ∀ᶠ u in 𝓝[<] t, l i u = l i t + (u - t) * r i) :
    (∃ u ∈ S, u < t ∧ Sup P w (fun i => l i u) fun i => l i t) ↔
      Rise P w (fun i => l i t) (fun i => -r i) ∧ ∃ i ∈ P, 0 < w i ∧ r i ≠ 0 := by
  have hn : Tendsto (fun u : ℝ => -u) (𝓝[>] (-t)) (𝓝[<] t) := by
    simpa using tendsto_neg_nhdsGT_neg (a := t)
  have h := greater_beats_iff (P := P) (w := w) (l := fun i u => l i (-u)) (S := {u | -u ∈ S}) (t := -t)
    (r := fun i => -r i) (hn.eventually hS) hw
    (fun i hi u hu htu => by
      have := hup i hi (-u) hu (by linarith)
      simp only [neg_neg]; linarith)
    (fun i hi => (hn.eventually (hloc i hi)).mono fun u hu => by simp only [neg_neg]; linarith)
  simp only [neg_neg, ne_eq, neg_eq_zero] at h
  rw [← h]
  constructor
  · rintro ⟨u, hu, hlt, hs⟩
    exact ⟨-u, by simpa using hu, by linarith, by simpa using hs⟩
  · rintro ⟨u, hu, hlt, hs⟩
    exact ⟨-u, hu, by linarith, hs⟩

def lineVal (P : Finset ι) (w e s : ι → ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ := ∑ i ∈ P, w i * φ (e i + t * s i)

theorem beats_iff_sup {e s : ι → ℝ} {u t : ℝ} : DrawRanges.Beats (lineVal P w e s) u t ↔
    Sup P w (fun i => e i + u * s i) fun i => e i + t * s i := Iff.rfl

theorem left_iff {e s : ι → ℝ} (hw : ∀ i ∈ P, 0 ≤ w i) (hm : ∃ i ∈ P, 0 < w i ∧ s i ≠ 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : DrawRanges.Permitted (lineVal P w e s) t ↔
      (t = 1 ∨ ¬ Rise P w (fun i => e i + t * s i) s) ∧
        (t = 0 ∨ ¬ Rise P w (fun i => e i + t * s i) fun i => -s i) := by
  have hG : t ≠ 1 → ((∃ u ∈ Set.Icc (0 : ℝ) 1, t < u ∧ Sup P w (fun i => e i + u * s i) fun i => e i + t * s i) ↔
      Rise P w (fun i => e i + t * s i) s) := fun h => by
    have h1 : t < 1 := lt_of_le_of_ne ht.2 h
    rw [greater_beats_iff (l := fun i u => e i + u * s i) (r := s) ?_ hw (fun i _ u _ _ => le_of_eq (by ring))
      (fun i _ => Eventually.of_forall fun u => by ring)]
    · exact and_iff_left hm
    · filter_upwards [Ioo_mem_nhdsGT h1] with u hu using ⟨ht.1.trans hu.1.le, hu.2.le⟩
  have hL : t ≠ 0 → ((∃ u ∈ Set.Icc (0 : ℝ) 1, u < t ∧ Sup P w (fun i => e i + u * s i) fun i => e i + t * s i) ↔
      Rise P w (fun i => e i + t * s i) fun i => -s i) := fun h => by
    have h1 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h)
    rw [smaller_beats_iff (l := fun i u => e i + u * s i) (r := s) ?_ hw (fun i _ u _ _ => le_of_eq (by ring))
      (fun i _ => Eventually.of_forall fun u => by ring)]
    · exact and_iff_left hm
    · filter_upwards [Ioo_mem_nhdsLT h1] with u hu using ⟨hu.1.le, hu.2.le.trans ht.2⟩
  constructor
  · rintro ⟨-, hno⟩
    refine ⟨or_iff_not_imp_left.2 fun h hR => ?_, or_iff_not_imp_left.2 fun h hR => ?_⟩
    · obtain ⟨u, hu, -, hs⟩ := (hG h).2 hR
      exact hno u hu (beats_iff_sup.2 hs)
    · obtain ⟨u, hu, -, hs⟩ := (hL h).2 hR
      exact hno u hu (beats_iff_sup.2 hs)
  · rintro ⟨h1, h0⟩
    refine ⟨ht, fun u hu hb => ?_⟩
    rcases lt_trichotomy t u with h | h | h
    · have hne : t ≠ 1 := (h.trans_le hu.2).ne
      exact h1.resolve_left hne ((hG hne).1 ⟨u, hu, h, beats_iff_sup.1 hb⟩)
    · rw [h] at hb; exact not_sup_self (beats_iff_sup.1 hb)
    · have hne : t ≠ 0 := (hu.1.trans_lt h).ne'
      exact h0.resolve_left hne ((hL hne).1 ⟨u, hu, h, beats_iff_sup.1 hb⟩)

theorem left_iff_of_gain {e s : ι → ℝ} (hw : ∀ i ∈ P, 0 ≤ w i) (gain : 0 < ∑ i ∈ P, w i * s i) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : DrawRanges.Permitted (lineVal P w e s) t ↔ t = 1 ∨
      ∃ c, ∑ i ∈ P, (if 0 < s i ∧ e i + t * s i < c then w i * s i else 0) <
        ∑ i ∈ P, if s i < 0 ∧ e i + t * s i ≤ c then w i * -s i else 0 := by
  have hm : ∃ i ∈ P, 0 < w i ∧ s i ≠ 0 := by
    obtain ⟨i, hi, h⟩ := exists_lt_of_sum_lt (s := P) (f := fun _ => (0 : ℝ)) (by simpa using gain)
    exact ⟨i, hi, (hw i hi).lt_of_ne fun h0 => by rw [← h0, zero_mul] at h; exact lt_irrefl _ h, fun h0 => by
      rw [h0, mul_zero] at h; exact lt_irrefl _ h⟩
  have hd : ¬ Rise P w (fun i => e i + t * s i) fun i => -s i := fun h => by
    have := h.total
    simp only [mul_neg, sum_neg_distrib] at this
    linarith
  rw [left_iff hw hm ht, and_iff_left (Or.inr hd)]
  refine or_congr_right ?_
  unfold Rise; push Not; rfl

theorem left_iff_of_loss {e s : ι → ℝ} (hw : ∀ i ∈ P, 0 ≤ w i) (loss : ∑ i ∈ P, w i * s i < 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : DrawRanges.Permitted (lineVal P w e s) t ↔ t = 0 ∨
      ∃ c, ∑ i ∈ P, (if s i < 0 ∧ e i + t * s i < c then w i * -s i else 0) <
        ∑ i ∈ P, if 0 < s i ∧ e i + t * s i ≤ c then w i * s i else 0 := by
  have hm : ∃ i ∈ P, 0 < w i ∧ s i ≠ 0 := by
    obtain ⟨i, hi, h⟩ := exists_lt_of_sum_lt (s := P) (g := fun _ => (0 : ℝ)) (by simpa using loss)
    exact ⟨i, hi, (hw i hi).lt_of_ne fun h0 => by rw [← h0, zero_mul] at h; exact lt_irrefl _ h, fun h0 => by
      rw [h0, mul_zero] at h; exact lt_irrefl _ h⟩
  have hd : ¬ Rise P w (fun i => e i + t * s i) s := fun h => by linarith [h.total]
  rw [left_iff hw hm ht, and_iff_right (Or.inr hd)]
  refine or_congr_right ?_
  unfold Rise; push Not
  simp only [neg_pos, neg_neg_iff_pos, neg_neg]

theorem contract_left_iff {W : World} {C : Contract W} {cap : W.Being → Prop} {law : ℝ → C.Law} {e s : ι → ℝ}
    (hon : ∀ u t, OnLots C (C.apgProfile cap (C.welfare (law u))) (C.apgProfile cap (C.welfare (law t))) P w
      (fun i => e i + u * s i) fun i => e i + t * s i) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ¬ C.SuperiorAPG cap (law u) (law t)) ↔ DrawRanges.Permitted (lineVal P w e s) t := by
  have h : ∀ u, C.SuperiorAPG cap (law u) (law t) ↔ DrawRanges.Beats (lineVal P w e s) u t := fun u => by
    rw [superiorAPG_iff, superiorP_iff (hon u t), beats_iff_sup]
  simp only [h]
  exact ⟨fun hn => ⟨ht, hn⟩, fun hn => hn.2⟩

section Gap

variable {l : ι → ℝ → ℝ} {S : Set ℝ}

theorem value_concave (hS : Convex ℝ S) (hw : ∀ i ∈ P, 0 ≤ w i) (hl : ∀ i ∈ P, ConcaveOn ℝ S (l i)) {φ : ℝ → ℝ}
    (hφ : Chooser φ) : ConcaveOn ℝ S fun t => ∑ i ∈ P, w i * φ (l i t) := by
  refine ⟨hS, fun s hs t ht a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have h1 : a * l i s + b * l i t ≤ l i (a * s + b * t) := by simpa [smul_eq_mul] using (hl i hi).2 hs ht ha hb hab
  have h2 : a * φ (l i s) + b * φ (l i t) ≤ φ (a * l i s + b * l i t) := by
    simpa [smul_eq_mul] using hφ.2.2 (Set.mem_univ (l i s)) (Set.mem_univ (l i t)) ha hb hab
  have h3 := mul_le_mul_of_nonneg_left (h2.trans (hφ.1 h1)) (hw i hi)
  linarith

theorem no_gap_quantity (hS : Convex ℝ S) (hw : ∀ i ∈ P, 0 ≤ w i) (hl : ∀ i ∈ P, ConcaveOn ℝ S (l i)) {p q r : ℝ}
    (hp : p ∈ S) (hr : r ∈ S) (hpq : p ≤ q) (hqr : q ≤ r)
    (up : ∀ s ∈ S, ¬ Sup P w (fun i => l i s) fun i => l i p) (ur : ∀ s ∈ S, ¬ Sup P w (fun i => l i s) fun i => l i r) :
    ∀ s ∈ S, ¬ Sup P w (fun i => l i s) fun i => l i q := by
  rcases hpq.eq_or_lt with rfl | hpq
  · exact up
  rcases hqr.eq_or_lt with rfl | hqr
  · exact ur
  have e : ∀ s t, NoGap.Beats (fun (φ : {φ // Chooser φ}) t => ∑ i ∈ P, w i * φ.1 (l i t)) s t ↔
      Sup P w (fun i => l i s) fun i => l i t := fun s t =>
    ⟨fun h => ⟨fun φ hφ => h.1 ⟨φ, hφ⟩, h.2.elim fun φ hφ => ⟨φ.1, φ.2, hφ⟩⟩,
      fun h => ⟨fun φ => h.1 φ.1 φ.2, h.2.elim fun φ hφ => ⟨⟨φ, hφ.1⟩, hφ.2⟩⟩⟩
  have := NoGap.no_gap (fun φ : {φ // Chooser φ} => value_concave hS hw hl φ.2) hp hr hpq hqr
    (fun s hs h => up s hs ((e s p).1 h)) (fun s hs h => ur s hs ((e s r).1 h))
  exact fun s hs h => this s hs ((e s q).2 h)

theorem left_convex (hS : Convex ℝ S) (hw : ∀ i ∈ P, 0 ≤ w i) (hl : ∀ i ∈ P, ConcaveOn ℝ S (l i)) :
    Convex ℝ {t | t ∈ S ∧ ∀ s ∈ S, ¬ Sup P w (fun i => l i s) fun i => l i t} := by
  refine Set.OrdConnected.convex ⟨fun p hp r hr q hq => ⟨hS.ordConnected.out hp.1 hr.1 hq, ?_⟩⟩
  exact no_gap_quantity hS hw hl hp.1 hr.1 hq.1 hq.2 hp.2 hr.2

theorem no_gap_suffering {m : ι → ℝ → ℝ} (hS : Convex ℝ S) (hw : ∀ i ∈ P, 0 ≤ w i) (hl : ∀ i ∈ P, ConcaveOn ℝ S (l i))
    (hm : ∀ i ∈ P, ConcaveOn ℝ S (m i)) :
    Convex ℝ {t | t ∈ {t | t ∈ S ∧ ∀ s ∈ S, ¬ Sup P w (fun i => l i s) fun i => l i t} ∧
      ∀ s ∈ {t | t ∈ S ∧ ∀ s ∈ S, ¬ Sup P w (fun i => l i s) fun i => l i t},
        ¬ Sup P w (fun i => m i s) fun i => m i t} :=
  have hJ := left_convex hS hw hl
  left_convex hJ hw fun i hi => (hm i hi).subset (fun _ h => h.1) hJ

theorem low_convex (hS : Convex ℝ S) (hl : ∀ i ∈ P, ConcaveOn ℝ S (l i)) (h : ℝ) :
    Convex ℝ {t | t ∈ S ∧ ∀ i ∈ P, h ≤ l i t} := by
  intro s hs t ht a b ha hb hab
  refine ⟨hS hs.1 ht.1 ha hb hab, fun i hi => ?_⟩
  have h1 := (hl i hi).2 hs.1 ht.1 ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  have h2 := mul_le_mul_of_nonneg_left (hs.2 i hi) ha
  have h3 := mul_le_mul_of_nonneg_left (ht.2 i hi) hb
  have h4 : a * h + b * h = h := by rw [← add_mul, hab, one_mul]
  linarith

theorem pass_both {σ : ℝ → ℝ} {θ o : ℝ} (hσ0 : ∀ y, θ ≤ y → σ y = 0) (hσ : StrictAntiOn σ (Set.Iic θ))
    {T : Finset ℝ} (hT : T.Nonempty) (hw : ∀ i ∈ P, 0 < w i) (hP : P.Nonempty) :
    ∃ t ∈ T, (∀ s ∈ T, ∀ i ∈ P, min o (P.inf' hP fun i => l i s) ≤ l i t) ∧
      ∀ s ∈ T, ¬ Sup P w (fun i => -σ (l i s)) fun i => -σ (l i t) := by
  classical
  set g : ℝ → ℝ := fun s => min o (P.inf' hP fun i => l i s) with hg
  have hgl : ∀ s, ∀ i ∈ P, g s ≤ l i s := fun s i hi => (min_le_right _ _).trans (Finset.inf'_le _ hi)
  have hσn : ∀ y, 0 ≤ σ y := fun y => by
    rcases le_or_gt θ y with h | h
    · rw [hσ0 y h]
    · rw [← hσ0 θ le_rfl]; exact (hσ (Set.mem_Iic.2 h.le) (Set.mem_Iic.2 le_rfl) h).le
  have hσm : ∀ y z, y ≤ z → σ z ≤ σ y := fun y z h => by
    rcases le_or_gt θ z with hz | hz
    · rw [hσ0 z hz]; exact hσn y
    · exact hσ.antitoneOn (Set.mem_Iic.2 (h.trans hz.le)) (Set.mem_Iic.2 hz.le) h
  obtain ⟨t₀, ht₀, hmax⟩ := Finset.exists_max_image T g hT
  have hirr : ∀ a : ℝ, ¬ Sup P w (fun i => -σ (l i a)) fun i => -σ (l i a) := fun a => not_sup_self
  have htr : ∀ a b c : ℝ, (Sup P w (fun i => -σ (l i a)) fun i => -σ (l i b)) →
      (Sup P w (fun i => -σ (l i b)) fun i => -σ (l i c)) → Sup P w (fun i => -σ (l i a)) fun i => -σ (l i c) :=
    fun a b c h1 h2 => ⟨fun φ hφ => (h2.1 φ hφ).trans (h1.1 φ hφ),
      h1.2.elim fun φ hφ => ⟨φ, hφ.1, (h2.1 φ hφ.1).trans_lt hφ.2⟩⟩
  obtain ⟨t, htF, -, hno⟩ := exists_maximal_above (fun a b : ℝ => Sup P w (fun i => -σ (l i a)) fun i => -σ (l i b))
    hirr htr (F := {t | t ∈ T ∧ ∀ s ∈ T, g s ≤ g t}) (T.finite_toSet.subset fun _ h => h.1) (a₀ := t₀) ⟨ht₀, hmax⟩
  refine ⟨t, htF.1, fun s hs i hi => (htF.2 s hs).trans (hgl t i hi), fun s hs hsup => ?_⟩
  by_cases hθ : θ ≤ g t
  · obtain ⟨φ, hφ, hlt⟩ := hsup.2
    refine absurd hlt (not_lt.2 (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ.1 ?_) (hw i hi).le))
    show -σ (l i s) ≤ -σ (l i t)
    rw [hσ0 (l i t) (hθ.trans (hgl t i hi))]
    linarith [hσn (l i s)]
  · push Not at hθ
    have hcap := weak_iff_caps.1 hsup.1 (-σ (g t))
    have hge : ∀ i ∈ P, g t ≤ l i s := by
      by_contra hex
      push Not at hex
      obtain ⟨j, hj, hjl⟩ := hex
      refine absurd hcap (not_le.2 (Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi).le)
        ⟨j, hj, mul_lt_mul_of_pos_left ?_ (hw j hj)⟩))
      · rw [min_eq_right (neg_le_neg (hσm _ _ (hgl t i hi)))]; exact min_le_right _ _
      · rw [min_eq_right (neg_le_neg (hσm _ _ (hgl t j hj)))]
        exact (min_le_left _ _).trans_lt (neg_lt_neg (hσ (Set.mem_Iic.2 (hjl.trans hθ).le) (Set.mem_Iic.2 hθ.le) hjl))
    have hgs : g t ≤ g s := le_min (min_le_left _ _) (Finset.le_inf' hP _ hge)
    exact hno s ⟨hs, fun s' hs' => (htF.2 s' hs').trans hgs⟩ hsup

end Gap

section Two

variable {a b U z : ℝ} {L H : ℝ → ℝ}

theorem two_groups (ha : 0 < a) (hL : StrictMonoOn L (Set.Icc 0 U)) (hH : StrictAntiOn H (Set.Icc 0 U))
    (hLH : ∀ t ∈ Set.Icc 0 U, L t ≤ H t) (htot : StrictAntiOn (fun t => a * L t + b * H t) (Set.Icc 0 U)) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 U) (ht : t ∈ Set.Icc 0 U) : ¬ Sup univ ![a, b] ![L t, H t] ![L s, H s] := by
  intro h
  rcases lt_trichotomy s t with hst | rfl | hst
  · have := h.1.mean
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact absurd this (not_le.2 (htot hs ht hst))
  · exact not_sup_self h
  · have h1 := h.1 _ (chooser_min (L s))
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [min_self, min_eq_right (hLH s hs), min_eq_right ((hLH s hs).trans (hH ht hs hst).le),
      min_eq_left (hL ht hs hst).le] at h1
    have := mul_lt_mul_of_pos_left (hL ht hs hst) ha
    linarith

theorem two_suffering_iff (ha : 0 < a) (hb : 0 ≤ b) (hL : StrictMonoOn L (Set.Icc 0 U)) (hH : StrictAntiOn H (Set.Icc 0 U))
    (hLH : ∀ t ∈ Set.Icc 0 U, L t ≤ H t) (htot : StrictAntiOn (fun t => a * L t + b * H t) (Set.Icc 0 U))
    (hc : ContinuousOn H (Set.Icc 0 U)) {s : ℝ} (hs : s ∈ Set.Icc 0 U) :
    (∃ t ∈ Set.Icc 0 U, Sup univ ![a, b] ![min (L t) z, min (H t) z] ![min (L s) z, min (H s) z]) ↔
      L s < z ∧ z < H s ∧ s < U := by
  constructor
  · rintro ⟨t, ht, h⟩
    rcases lt_trichotomy s t with hst | rfl | hst
    · have hLs : L s < z := by
        by_contra hz
        push Not at hz
        refine FiniteLots.not_sup_self (P := (univ : Finset (Fin 2))) (w := ![a, b]) (x := ![z, z]) ?_
        have e1 := hLH s hs
        have e2 := hL hs ht hst
        have e3 := hLH t ht
        rwa [min_eq_right hz, min_eq_right (hz.trans e1), min_eq_right (hz.trans e2.le),
          min_eq_right (hz.trans (e2.le.trans e3))] at h
      refine ⟨hLs, ?_, hst.trans_le ht.2⟩
      by_contra hz
      push Not at hz
      have h1 := h.1.mean
      have e1 := hH hs ht hst
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      rw [min_eq_left hLs.le, min_eq_left hz, min_eq_left (e1.le.trans hz),
        min_eq_left ((hLH t ht).trans (e1.le.trans hz))] at h1
      exact absurd h1 (not_le.2 (htot hs ht hst))
    · exact absurd h not_sup_self
    · exfalso
      have e1 := hL ht hs hst
      have e2 := hH ht hs hst
      have e3 := hLH s hs
      by_cases hz : z ≤ L t
      · refine FiniteLots.not_sup_self (P := (univ : Finset (Fin 2))) (w := ![a, b]) (x := ![z, z]) ?_
        rwa [min_eq_right hz, min_eq_right (hz.trans e1.le), min_eq_right (hz.trans (e1.le.trans e3)),
          min_eq_right (hz.trans (e1.le.trans (e3.trans e2.le)))] at h
      · push Not at hz
        have h1 := h.1 _ (chooser_min (min (L s) z))
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
        rw [min_self, min_eq_right (min_le_min_right z e3), min_eq_left hz.le,
          min_eq_left (le_min e1.le hz.le), min_eq_right (min_le_min_right z (e3.trans e2.le))] at h1
        have := mul_lt_mul_of_pos_left (lt_min e1 hz) ha
        linarith
  · rintro ⟨h1, h2, h3⟩
    have hcs : ContinuousWithinAt H (Set.Icc 0 U) s := hc s hs
    have hev : ∀ᶠ t in 𝓝[>] s, z < H t := by
      have := (hcs.eventually (lt_mem_nhds h2))
      refine this.filter_mono (nhdsWithin_le_iff.2 ?_)
      filter_upwards [Ioo_mem_nhdsGT h3] with u hu using ⟨hs.1.trans hu.1.le, hu.2.le⟩
    obtain ⟨t, htz, hst, htU⟩ := (hev.and (Ioo_mem_nhdsGT h3)).exists
    have ht : t ∈ Set.Icc 0 U := ⟨hs.1.trans hst.le, htU.le⟩
    refine ⟨t, ht, sup_of_le (j := (0 : Fin 2)) (fun i _ => by fin_cases i <;> simp [ha.le, hb]) (fun i _ => ?_)
      (mem_univ _) (by simpa using ha) ?_⟩
    · fin_cases i
      · exact min_le_min_right z (hL hs ht hst).le
      · show min (H s) z ≤ min (H t) z
        rw [min_eq_right h2.le, min_eq_right htz.le]
    · show min (L s) z < min (L t) z
      rw [min_eq_left h1.le]; exact lt_min (hL hs ht hst) h1

end Two

section Numbers

theorem rise_not_enough : Rise univ (fun _ : Fin 2 => 1) ![0, 2] ![1, -1] ∧
    ∀ u : ℝ, 0 < u → ¬ Sup univ (fun _ : Fin 2 => 1) ![u, 2 - u - u ^ 2] ![0, 2] := by
  constructor
  · intro c
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    split_ifs <;> norm_num
    linarith
  · intro u hu h
    have := h.1.mean
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    nlinarith

example {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (4 / 3)) : (∀ t ∈ Set.Icc (0 : ℝ) (4 / 3),
      ¬ Sup univ ![(1 : ℝ), 1] ![t, 4 - 2 * t] ![s, 4 - 2 * s]) ∧
    ((∃ t ∈ Set.Icc (0 : ℝ) (4 / 3), Sup univ ![(1 : ℝ), 1] ![min t 1, min (4 - 2 * t) 1] ![min s 1, min (4 - 2 * s) 1]) ↔
      s < 1) := by
  have hL : StrictMonoOn (fun t : ℝ => t) (Set.Icc 0 (4 / 3)) := fun _ _ _ _ h => h
  have hH : StrictAntiOn (fun t : ℝ => 4 - 2 * t) (Set.Icc 0 (4 / 3)) := fun _ _ _ _ h => by dsimp only; linarith
  have hLH : ∀ t ∈ Set.Icc (0 : ℝ) (4 / 3), t ≤ 4 - 2 * t := fun t ht => by linarith [ht.2]
  have htot : StrictAntiOn (fun t : ℝ => 1 * t + 1 * (4 - 2 * t)) (Set.Icc 0 (4 / 3)) := fun _ _ _ _ h => by
    dsimp only; linarith
  refine ⟨fun t ht => two_groups one_pos hL hH hLH htot hs ht, ?_⟩
  rw [two_suffering_iff one_pos zero_le_one hL hH hLH htot (by fun_prop) hs]
  exact ⟨fun h => h.1, fun h => ⟨h, by linarith, by linarith⟩⟩

example : ∃ t ∈ ({0, 1} : Finset ℝ), (∀ s ∈ ({0, 1} : Finset ℝ), ∀ i ∈ (univ : Finset (Fin 2)),
      min (3 : ℝ) (univ.inf' univ_nonempty fun i : Fin 2 => (![s, 2 - s] : Fin 2 → ℝ) i) ≤ (![t, 2 - t] : Fin 2 → ℝ) i) ∧
    ∀ s ∈ ({0, 1} : Finset ℝ), ¬ Sup univ (fun _ : Fin 2 => 1) (fun i => -max (1 - (![s, 2 - s] : Fin 2 → ℝ) i) 0)
      fun i => -max (1 - (![t, 2 - t] : Fin 2 → ℝ) i) 0 :=
  pass_both (l := fun i t => (![t, 2 - t] : Fin 2 → ℝ) i) (σ := fun y => max (1 - y) 0) (θ := 1)
    (fun y h => max_eq_right (by linarith)) (fun x hx y hy h => by
      dsimp only
      have h1 := Set.mem_Iic.1 hx
      have h2 := Set.mem_Iic.1 hy
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 - y), max_eq_left (by linarith : (0 : ℝ) ≤ 1 - x)]; linarith)
    (by simp) (fun _ _ => one_pos) univ_nonempty

example : Convex ℝ {t | t ∈ {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ¬ Sup univ (fun _ : Fin 2 => 1) (fun i => (![0, 4] : Fin 2 → ℝ) i + s * (![1, -2] : Fin 2 → ℝ) i)
        fun i => (![0, 4] : Fin 2 → ℝ) i + t * (![1, -2] : Fin 2 → ℝ) i} ∧
    ∀ s ∈ {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ¬ Sup univ (fun _ : Fin 2 => 1) (fun i => (![0, 4] : Fin 2 → ℝ) i + s * (![1, -2] : Fin 2 → ℝ) i)
        fun i => (![0, 4] : Fin 2 → ℝ) i + t * (![1, -2] : Fin 2 → ℝ) i},
      ¬ Sup univ (fun _ : Fin 2 => 1) (fun i => min ((![0, 4] : Fin 2 → ℝ) i + s * (![1, -2] : Fin 2 → ℝ) i) 1)
        fun i => min ((![0, 4] : Fin 2 → ℝ) i + t * (![1, -2] : Fin 2 → ℝ) i) 1} := by
  have hc : ∀ i : Fin 2, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) fun t => (![0, 4] : Fin 2 → ℝ) i + t * (![1, -2] : Fin 2 → ℝ) i :=
    fun i => ⟨convex_Icc 0 1, fun x _ y _ a b _ _ h => le_of_eq (by
      have : b = 1 - a := by linarith
      subst this; simp only [smul_eq_mul]; ring)⟩
  exact no_gap_suffering (convex_Icc 0 1) (fun _ _ => zero_le_one) (fun i _ => hc i)
    (m := fun i t => min ((![0, 4] : Fin 2 → ℝ) i + t * (![1, -2] : Fin 2 → ℝ) i) 1)
    fun i _ => (hc i).inf (concaveOn_const 1 (convex_Icc 0 1))

example : DrawRanges.Permitted (lineVal univ (fun _ : Fin 2 => 1) ![-2, 0] ![2, -1]) (2 / 3) := by
  rw [left_iff_of_gain (fun _ _ => zero_le_one) (by simp [Fin.sum_univ_two]) (by norm_num)]
  refine Or.inr ⟨-2 / 3, ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

example : DrawRanges.Permitted (lineVal univ (fun _ : Fin 2 => 1) ![-1, 0] ![1, -2]) (1 / 3) := by
  rw [left_iff_of_loss (fun _ _ => zero_le_one) (by simp [Fin.sum_univ_two]) (by norm_num)]
  refine Or.inr ⟨-2 / 3, ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end Numbers

end Lex.OneQuantity
