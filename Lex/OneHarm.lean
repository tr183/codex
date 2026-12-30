import Lex.ExchangeMoves
import Lex.SmallTable

namespace Lex.OneHarm

open Finset Contract FiniteLots

variable {ι : Type*} {P : Finset ι} {w x y l lev : ι → ℝ} {a v D H m : ℝ} {hit hitD : ι → Prop} [DecidablePred hit]
  [DecidablePred hitD]

theorem weak_iff_levels (hw : ∀ i ∈ P, 0 < w i) :
    Weak P w x y ↔ ∀ j ∈ P, ∑ i ∈ P, w i * min (y i) (y j) ≤ ∑ i ∈ P, w i * min (x i) (y j) := by
  classical
  rw [weak_iff_caps]
  refine ⟨fun h j _ => h _, fun h c => ?_⟩
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp

  by_cases hlo : (P.filter fun i => y i ≤ c).Nonempty
  · obtain ⟨p, hp, hpm⟩ := exists_max_image _ y hlo
    obtain ⟨hpP, hpc⟩ := mem_filter.1 hp
    have hp1 : ∀ i ∈ P, y i ≤ c → y i ≤ y p := fun i hi h' => hpm i (mem_filter.2 ⟨hi, h'⟩)
    by_cases hhi : (P.filter fun i => c < y i).Nonempty
    · obtain ⟨q, hq, hqm⟩ := exists_min_image _ y hhi
      obtain ⟨hqP, hqc⟩ := mem_filter.1 hq
      have hq1 : ∀ i ∈ P, c < y i → y q ≤ y i := fun i hi h' => hqm i (mem_filter.2 ⟨hi, h'⟩)
      have hpq : y p < y q := hpc.trans_lt hqc
      obtain ⟨t, ht⟩ : ∃ t, t * (y q - y p) = c - y p := ⟨(c - y p) / (y q - y p), div_mul_cancel₀ _ (sub_pos.2 hpq).ne'⟩
      have ht0 : 0 ≤ t := by
        by_contra hn
        have := mul_neg_of_neg_of_pos (not_le.1 hn) (sub_pos.2 hpq); linarith
      have ht1 : t ≤ 1 := le_of_mul_le_mul_right (by linarith : t * (y q - y p) ≤ 1 * (y q - y p)) (sub_pos.2 hpq)
      have hc : c = t * y q + (1 - t) * y p := by linear_combination -ht
      have hy : ∀ i ∈ P, min (y i) c = t * min (y i) (y q) + (1 - t) * min (y i) (y p) := fun i hi => by
        rcases le_or_gt (y i) c with h1 | h1
        · have h2 := hp1 i hi h1
          rw [min_eq_left h1, min_eq_left (h2.trans hpq.le), min_eq_left h2]; ring
        · have h2 := hq1 i hi h1
          rw [min_eq_right h1.le, min_eq_right h2, min_eq_right (hpq.le.trans h2)]; exact hc
      have hx : ∀ i, t * min (x i) (y q) + (1 - t) * min (x i) (y p) ≤ min (x i) c := fun i => by
        have ht2 := sub_nonneg.2 ht1
        refine le_min ?_ ?_
        · have h1 := mul_le_mul_of_nonneg_left (min_le_left (x i) (y q)) ht0
          have h2 := mul_le_mul_of_nonneg_left (min_le_left (x i) (y p)) ht2
          linarith
        · have h1 := mul_le_mul_of_nonneg_left (min_le_right (x i) (y q)) ht0
          have h2 := mul_le_mul_of_nonneg_left (min_le_right (x i) (y p)) ht2
          linarith
      have hsplit : ∀ z : ι → ℝ, ∑ i ∈ P, w i * (t * min (z i) (y q) + (1 - t) * min (z i) (y p)) =
          t * ∑ i ∈ P, w i * min (z i) (y q) + (1 - t) * ∑ i ∈ P, w i * min (z i) (y p) := fun z => by
        rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
      calc ∑ i ∈ P, w i * min (y i) c = ∑ i ∈ P, w i * (t * min (y i) (y q) + (1 - t) * min (y i) (y p)) :=
            sum_congr rfl fun i hi => by rw [hy i hi]
        _ ≤ ∑ i ∈ P, w i * (t * min (x i) (y q) + (1 - t) * min (x i) (y p)) := by
            rw [hsplit, hsplit]
            exact add_le_add (mul_le_mul_of_nonneg_left (h q hqP) ht0) (mul_le_mul_of_nonneg_left (h p hpP) (sub_nonneg.2 ht1))
        _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i) (hw i hi).le
    ·
      have hall : ∀ i ∈ P, y i ≤ c := fun i hi => not_lt.1 fun h' => hhi ⟨i, mem_filter.2 ⟨hi, h'⟩⟩
      calc ∑ i ∈ P, w i * min (y i) c = ∑ i ∈ P, w i * min (y i) (y p) :=
            sum_congr rfl fun i hi => by rw [min_eq_left (hall i hi), min_eq_left (hp1 i hi (hall i hi))]
        _ ≤ _ := h p hpP
        _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (min_le_min_left _ hpc) (hw i hi).le
  ·
    have hall : ∀ i ∈ P, c < y i := fun i hi => not_le.1 fun h' => hlo ⟨i, mem_filter.2 ⟨hi, h'⟩⟩
    obtain ⟨q, hqP, hqm⟩ := exists_min_image P y hne
    have hx : ∀ i ∈ P, y q ≤ x i := by
      by_contra hn
      push Not at hn
      obtain ⟨i, hi, hlt⟩ := hn
      refine absurd (h q hqP) (not_le.2 (sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left ?_ (hw j hj).le)
        ⟨i, hi, mul_lt_mul_of_pos_left ?_ (hw i hi)⟩))
      · rw [min_eq_right (hqm j hj)]; exact min_le_right _ _
      · rw [min_eq_right (hqm i hi), min_eq_left hlt.le]; exact hlt
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi).le
    rw [min_eq_right (hall i hi).le, min_eq_right ((hall q hqP).le.trans (hx i hi))]

theorem sup_iff_levels (hw : ∀ i ∈ P, 0 < w i) :
    Sup P w x y ↔ (∀ j ∈ P, ∑ i ∈ P, w i * min (y i) (y j) ≤ ∑ i ∈ P, w i * min (x i) (y j)) ∧
      ∃ j ∈ P, ∑ i ∈ P, w i * min (y i) (x j) < ∑ i ∈ P, w i * min (x i) (x j) := by
  rw [← weak_iff_levels hw]
  refine and_congr_right fun _ => ?_
  have h := not_congr (weak_iff_levels (x := y) (y := x) hw)
  unfold Weak at h
  push Not at h
  exact h

theorem chord {φ : ℝ → ℝ} (hφ : Chooser φ) (hH : 0 ≤ H) (a : ℝ) :
    ∃ s, 0 ≤ s ∧ φ (a - H) = φ a - s * H ∧ ∀ t, 0 ≤ t → t ≤ H → φ a - s * t ≤ φ (a - t) := by
  rcases hH.eq_or_lt with h | h
  · subst h
    exact ⟨0, le_rfl, by simp, fun t h0 h1 => by rw [le_antisymm h1 h0]; simp⟩
  · refine ⟨(φ a - φ (a - H)) / H, div_nonneg (sub_nonneg.2 (hφ.1 (by linarith))) h.le, by field_simp; ring, fun t h0 h1 => ?_⟩
    have hc := hφ.2.2 (Set.mem_univ (a - H)) (Set.mem_univ a) (div_nonneg h0 h.le) (sub_nonneg.2 ((div_le_one h).2 h1)) (by ring)
    simp only [smul_eq_mul] at hc
    rw [show t / H * (a - H) + (1 - t / H) * a = a - t by field_simp; ring] at hc
    refine le_trans (le_of_eq ?_) hc
    field_simp; ring

theorem sum_harm (φ : ℝ → ℝ) (P : Finset ι) (w : ι → ℝ) (a H : ℝ) (hit : ι → Prop) [DecidablePred hit] :
    ∑ i ∈ P, w i * φ (a - if hit i then H else 0) =
      ∑ i ∈ P, w i * φ a - (φ a - φ (a - H)) * ∑ i ∈ P, if hit i then w i else 0 := by
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs
  · ring
  · rw [sub_zero]; ring

theorem harms_weak_iff (hw : ∀ i ∈ P, 0 ≤ w i) (hH : 0 ≤ H) (hl : ∀ i ∈ P, 0 ≤ l i) :
    Weak P w (fun i => a - l i) (fun i => a - if hit i then H else 0) ↔
      (∀ i ∈ P, 0 < w i → l i ≤ H) ∧ ∑ i ∈ P, w i * l i ≤ H * ∑ i ∈ P, if hit i then w i else 0 := by
  constructor
  · intro hW
    constructor
    · intro j hj hwj
      by_contra hlt
      push Not at hlt
      refine absurd (weak_iff_caps.1 hW (a - H)) (not_le.2 (sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi))
        ⟨j, hj, mul_lt_mul_of_pos_left ?_ hwj⟩))
      · rw [min_eq_right (by split_ifs <;> linarith : a - H ≤ a - if hit i then H else 0)]; exact min_le_right _ _
      · rw [min_eq_right (by split_ifs <;> linarith : a - H ≤ a - if hit j then H else 0)]
        exact min_lt_of_left_lt (by linarith)
    · have h := hW id chooser_id
      rw [sum_harm] at h
      simp only [id, mul_sub, sum_sub_distrib] at h
      linarith
  · rintro ⟨h1, h2⟩ φ hφ
    obtain ⟨s, hs, hsH, hst⟩ := chord hφ hH a
    rw [sum_harm, hsH]
    have h3 : ∑ i ∈ P, w i * φ a - s * ∑ i ∈ P, w i * l i ≤ ∑ i ∈ P, w i * φ (a - l i) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun i hi => ?_
      rcases (hw i hi).eq_or_lt with h | h
      · rw [← h]; simp
      · have := mul_le_mul_of_nonneg_left (hst _ (hl i hi) (h1 i hi h)) h.le
        linarith
    have h4 := mul_le_mul_of_nonneg_left h2 hs
    linarith

theorem harms_sup_iff (hw : ∀ i ∈ P, 0 ≤ w i) (hH : 0 ≤ H) (hl : ∀ i ∈ P, 0 ≤ l i) :
    Sup P w (fun i => a - l i) (fun i => a - if hit i then H else 0) ↔
      ((∀ i ∈ P, 0 < w i → l i ≤ H) ∧ ∑ i ∈ P, w i * l i ≤ H * ∑ i ∈ P, if hit i then w i else 0) ∧
        (∑ i ∈ P, w i * l i < H * (∑ i ∈ P, if hit i then w i else 0) ∨ ∃ i ∈ P, 0 < w i ∧ 0 < l i ∧ l i < H) := by
  unfold Sup
  rw [harms_weak_iff hw hH hl]
  refine and_congr_right fun ⟨h1, h2⟩ => ⟨fun ⟨φ, hφ, hlt⟩ => ?_, fun h => ?_⟩
  · by_contra hno
    push Not at hno
    obtain ⟨hn1, hn2⟩ := hno
    obtain ⟨s, hs, hsH, hst⟩ := chord hφ hH a
    rw [sum_harm, hsH] at hlt
    have e : ∑ i ∈ P, w i * φ (a - l i) = ∑ i ∈ P, w i * φ a - s * ∑ i ∈ P, w i * l i := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      rcases (hw i hi).eq_or_lt with h | h
      · rw [← h]; simp
      · rcases (hl i hi).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · rw [le_antisymm (h1 i hi h) (hn2 i hi h h0), hsH]; ring
    have h4 := mul_le_mul_of_nonneg_left hn1 hs
    linarith
  · rcases h with h | ⟨j, hj, hwj, hj0, hjH⟩
    · refine ⟨id, chooser_id, ?_⟩
      rw [sum_harm]
      simp only [id, mul_sub, sum_sub_distrib]
      linarith
    · have hφ := chooser_min (a - l j)
      refine ⟨_, hφ, ?_⟩
      obtain ⟨s, hs, hsH, hst⟩ := chord hφ hH a
      have e1 := sum_harm (fun x => min x (a - l j)) P w a H hit
      dsimp only at e1 hsH hst ⊢
      rw [e1, hsH]
      have hs0 : 0 < s := by
        rw [min_eq_left (by linarith), min_eq_right (by linarith)] at hsH
        by_contra hn
        rw [le_antisymm (not_lt.1 hn) hs, zero_mul] at hsH
        linarith
      have h3 : ∑ i ∈ P, w i * min a (a - l j) - s * ∑ i ∈ P, w i * l i < ∑ i ∈ P, w i * min (a - l i) (a - l j) := by
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_lt_sum (fun i hi => ?_) ⟨j, hj, ?_⟩
        · rcases (hw i hi).eq_or_lt with h | h
          · rw [← h]; simp
          · have := mul_le_mul_of_nonneg_left (hst _ (hl i hi) (h1 i hi h)) h.le
            linarith
        · rw [min_self, min_eq_right (by linarith)]
          have := mul_pos hwj (mul_pos hs0 hj0)
          linarith
      have h4 := mul_le_mul_of_nonneg_left h2 hs
      linarith

theorem two_weak_iff (hw : ∀ i ∈ P, 0 ≤ w i) (hH : 0 ≤ H) (hD : 0 < D) (some : ∃ i ∈ P, 0 < w i ∧ hitD i) :
    Weak P w (fun i => a - if hitD i then D else 0) (fun i => a - if hit i then H else 0) ↔
      D ≤ H ∧ D * (∑ i ∈ P, if hitD i then w i else 0) ≤ H * ∑ i ∈ P, if hit i then w i else 0 := by
  rw [harms_weak_iff hw hH fun i _ => by split_ifs; exacts [hD.le, le_rfl]]
  have e : ∑ i ∈ P, w i * (if hitD i then D else 0) = D * ∑ i ∈ P, if hitD i then w i else 0 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [e]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h i _ _ => by split_ifs; exacts [h, hH]⟩
  obtain ⟨i, hi, hwi, hd⟩ := some
  have := h i hi hwi
  rwa [ite_eq_left hd] at this

theorem two_sup_iff (hw : ∀ i ∈ P, 0 ≤ w i) (hH : 0 ≤ H) (hD : 0 < D) (some : ∃ i ∈ P, 0 < w i ∧ hitD i) :
    Sup P w (fun i => a - if hitD i then D else 0) (fun i => a - if hit i then H else 0) ↔
      (D ≤ H ∧ D * (∑ i ∈ P, if hitD i then w i else 0) ≤ H * ∑ i ∈ P, if hit i then w i else 0) ∧
        (D < H ∨ D * (∑ i ∈ P, if hitD i then w i else 0) < H * ∑ i ∈ P, if hit i then w i else 0) := by
  have hl : ∀ i ∈ P, 0 ≤ if hitD i then D else 0 := fun i _ => by split_ifs; exacts [hD.le, le_rfl]
  have e : ∑ i ∈ P, w i * (if hitD i then D else 0) = D * ∑ i ∈ P, if hitD i then w i else 0 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [harms_sup_iff hw hH hl, ← harms_weak_iff (a := a) hw hH hl, two_weak_iff hw hH hD some, e]
  refine and_congr_right fun _ => ?_
  rw [or_comm]
  refine or_congr_left ⟨fun ⟨i, _, _, h0, h1⟩ => ?_, fun h => ?_⟩
  · split_ifs at h0 h1 with hd
    · exact h1
    · exact absurd h0 (lt_irrefl _)
  · obtain ⟨i, hi, hwi, hd⟩ := some
    exact ⟨i, hi, hwi, by rw [ite_eq_left hd]; exact hD, by rw [ite_eq_left hd]; exact h⟩

theorem from_levels_weak_iff (hw : ∀ i ∈ P, 0 ≤ w i) (hH : 0 ≤ H) (hl : ∀ i ∈ P, 0 ≤ l i) (at_ : ∀ i ∈ P, hit i → lev i = v)
    (up : ∀ i ∈ P, 0 < l i → v ≤ lev i ∧ v - H ≤ lev i - l i) :
    Weak P w (fun i => lev i - l i) (fun i => lev i - if hit i then H else 0) ↔
      ∑ i ∈ P, w i * l i ≤ H * ∑ i ∈ P, if hit i then w i else 0 := by
  have e : ∑ i ∈ P, w i * (if hit i then H else 0) = H * ∑ i ∈ P, if hit i then w i else 0 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by split_ifs <;> ring
  constructor
  · intro hW
    have h := hW.mean
    simp only [mul_sub, sum_sub_distrib] at h
    linarith
  · intro h
    refine ExchangeMoves.exchange_weak hw (fun i hi j hj hg hlo => ?_) ?_
    · have hii : hit i := by
        by_contra hn
        rw [ite_eq_right hn] at hg; linarith [hl i hi]
      have hj0 : 0 < l j := by
        have : (0 : ℝ) ≤ if hit j then H else 0 := by split_ifs; exacts [hH, le_rfl]
        linarith
      obtain ⟨u1, u2⟩ := up j hj hj0
      rw [ite_eq_left hii, at_ i hi hii]
      refine ⟨u2, ?_⟩
      by_cases hhj : hit j
      ·
        rw [ite_eq_left hhj, at_ j hj hhj] at hlo
        rw [at_ j hj hhj] at u2
        linarith
      · rw [ite_eq_right hhj]; linarith [hl i hi]
    · simp only [mul_sub, sum_sub_distrib]; linarith

theorem from_levels_sup (hw : ∀ i ∈ P, 0 ≤ w i) (hH : 0 ≤ H) (hl : ∀ i ∈ P, 0 ≤ l i) (at_ : ∀ i ∈ P, hit i → lev i = v)
    (up : ∀ i ∈ P, 0 < l i → v ≤ lev i ∧ v - H ≤ lev i - l i)
    (less : ∑ i ∈ P, w i * l i < H * ∑ i ∈ P, if hit i then w i else 0) :
    Sup P w (fun i => lev i - l i) (fun i => lev i - if hit i then H else 0) := by
  refine ⟨(from_levels_weak_iff hw hH hl at_ up).2 less.le, id, chooser_id, ?_⟩
  have e : ∑ i ∈ P, w i * (if hit i then H else 0) = H * ∑ i ∈ P, if hit i then w i else 0 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by split_ifs <;> ring
  simp only [id, mul_sub, sum_sub_distrib]
  linarith

theorem level_weak_iff (hw : ∀ i ∈ P, 0 ≤ w i) :
    Weak P w (fun _ => m) y ↔ ∑ i ∈ P, w i * y i ≤ m * ∑ i ∈ P, w i := by
  have e : m * ∑ i ∈ P, w i = ∑ i ∈ P, w i * m := by rw [mul_sum]; exact sum_congr rfl fun i _ => mul_comm _ _
  rw [e]
  refine ⟨fun h => h.mean, fun h => ExchangeMoves.exchange_weak hw (fun i _ j _ hg hlo => ?_) h⟩
  exact ⟨hg.le.trans le_rfl, hlo.le⟩

theorem level_sup_iff (hw : ∀ i ∈ P, 0 < w i) :
    Sup P w (fun _ => m) y ↔ ∑ i ∈ P, w i * y i ≤ m * ∑ i ∈ P, w i ∧ ∃ i ∈ P, y i ≠ m := by
  have hw' : ∀ i ∈ P, 0 ≤ w i := fun i hi => (hw i hi).le
  have e : m * ∑ i ∈ P, w i = ∑ i ∈ P, w i * m := by rw [mul_sum]; exact sum_congr rfl fun i _ => mul_comm _ _
  constructor
  · intro h
    refine ⟨(level_weak_iff hw').1 h.1, ?_⟩
    by_contra hn
    push Not at hn
    exact not_sup_of_same (fun i hi _ => (hn i hi).symm) h
  · rintro ⟨h, j, hj, hne⟩
    refine ⟨(level_weak_iff hw').2 h, ?_⟩
    rw [e] at h
    by_cases hlow : ∃ i ∈ P, y i < m
    · obtain ⟨i, hi, hlt⟩ := hlow
      refine ⟨_, chooser_min m, sum_lt_sum (fun k hk => mul_le_mul_of_nonneg_left ?_ (hw' k hk)) ⟨i, hi, mul_lt_mul_of_pos_left ?_ (hw i hi)⟩⟩
      · rw [min_self]; exact min_le_right _ _
      · rw [min_self, min_eq_left hlt.le]; exact hlt
    · push Not at hlow
      exact absurd h (not_le.2 (sum_lt_sum (fun k hk => mul_le_mul_of_nonneg_left (hlow k hk) (hw' k hk))
        ⟨j, hj, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hlow j hj) (Ne.symm hne)) (hw j hj)⟩))

section InContract

variable {W : World} {C : Contract W} {f g : C.State → W.Being → ℝ}

theorem onLots_of_group {G : Finset W.Being} (out : ∀ s b, b ∉ G → f s b = g s b) :
    OnLots C f g (C.states ×ˢ G) (fun q => C.prob q.1 * C.chance q.2) (fun q => f q.1 q.2) fun q => g q.1 q.2 := by
  classical
  refine ⟨fun _ => 1, fun T φ => ∑ s ∈ C.states, ∑ b ∈ W.upto T \ G, C.prob s * C.chance b * φ (g s b),
    Filter.eventually_atTop.2 ⟨G.sup W.gen, fun T hT => ⟨one_pos, fun φ => ?_⟩⟩⟩
  have hG : G ⊆ W.upto T := fun b hb => W.mem_upto.2 ((Finset.le_sup (f := W.gen) hb).trans hT)
  have key : ∀ u : C.State → W.Being → ℝ, valueP C T φ u = 1 * ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * φ (u q.1 q.2) +
      ∑ s ∈ C.states, ∑ b ∈ W.upto T \ G, C.prob s * C.chance b * φ (u s b) := fun u => by
    unfold valueP
    rw [one_mul, sum_product, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by rw [add_comm, sum_sdiff hG]
  refine ⟨?_, key g⟩
  rw [key f]
  congr 1
  exact sum_congr rfl fun s _ => sum_congr rfl fun b hb => by rw [out s b (mem_sdiff.1 hb).2]

theorem onLots_congr {w x y x' y' : ι → ℝ} (h : OnLots C f g P w x y) (hx : ∀ i ∈ P, x i = x' i) (hy : ∀ i ∈ P, y i = y' i) :
    OnLots C f g P w x' y' := by
  obtain ⟨k, r, h⟩ := h
  refine ⟨k, r, h.mono fun T hT => ⟨hT.1, fun φ => ⟨?_, ?_⟩⟩⟩
  · rw [(hT.2 φ).1, sum_congr rfl fun i hi => by rw [hx i hi]]
  · rw [(hT.2 φ).2, sum_congr rfl fun i hi => by rw [hy i hi]]

theorem group_superior_iff {G : Finset W.Being} {loss : C.State → W.Being → ℝ} {struck : C.State → W.Being → Prop} [∀ s, DecidablePred (struck s)]
    (out : ∀ s b, b ∉ G → f s b = g s b) (hf : ∀ s, ∀ b ∈ G, f s b = a - loss s b)
    (hg : ∀ s, ∀ b ∈ G, g s b = a - if struck s b then H else 0) (hH : 0 ≤ H) (hl : ∀ s, ∀ b ∈ G, 0 ≤ loss s b) :
    (PrefersP C f g ↔ (∀ s, ∀ b ∈ G, loss s b ≤ H) ∧ ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * loss q.1 q.2 ≤
      H * ∑ q ∈ C.states ×ˢ G, if struck q.1 q.2 then C.prob q.1 * C.chance q.2 else 0) ∧
    (SuperiorP C f g ↔ PrefersP C f g ∧ (∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * loss q.1 q.2 <
      H * (∑ q ∈ C.states ×ˢ G, if struck q.1 q.2 then C.prob q.1 * C.chance q.2 else 0) ∨ ∃ s, ∃ b ∈ G, 0 < loss s b ∧ loss s b < H)) := by
  have hon : OnLots C f g (C.states ×ˢ G) (fun q => C.prob q.1 * C.chance q.2) (fun q => a - loss q.1 q.2)
      fun q => a - if struck q.1 q.2 then H else 0 :=
    onLots_congr (onLots_of_group out) (fun q hq => hf _ _ (mem_product.1 hq).2) fun q hq => hg _ _ (mem_product.1 hq).2
  have hw : ∀ q ∈ C.states ×ˢ G, 0 < C.prob q.1 * C.chance q.2 := fun q _ => mul_pos (C.prob_pos _) (C.chance_pos _)
  have hw' : ∀ q ∈ C.states ×ˢ G, 0 ≤ C.prob q.1 * C.chance q.2 := fun q hq => (hw q hq).le
  have hl' : ∀ q ∈ C.states ×ˢ G, 0 ≤ loss q.1 q.2 := fun q hq => hl _ _ (mem_product.1 hq).2
  have h1 := harms_weak_iff (a := a) (hit := fun q : C.State × W.Being => struck q.1 q.2) hw' hH hl'
  have h2 := harms_sup_iff (a := a) (hit := fun q : C.State × W.Being => struck q.1 q.2) hw' hH hl'
  constructor
  · rw [prefersP_iff hon, h1]
    exact and_congr_left fun _ => ⟨fun h s b hb => h (s, b) (mem_product.2 ⟨C.mem_states s, hb⟩) (hw (s, b) (mem_product.2 ⟨C.mem_states s, hb⟩)),
      fun h q hq _ => h _ _ (mem_product.1 hq).2⟩
  · rw [superiorP_iff hon, prefersP_iff hon, h2, h1]
    refine and_congr_right fun _ => or_congr Iff.rfl ⟨fun ⟨q, hq, _, h3⟩ => ⟨q.1, q.2, (mem_product.1 hq).2, h3⟩, fun ⟨s, b, hb, h3⟩ =>
      ⟨(s, b), mem_product.2 ⟨C.mem_states s, hb⟩, hw (s, b) (mem_product.2 ⟨C.mem_states s, hb⟩), h3⟩⟩

noncomputable def eventMass (C : Contract W) (E : C.State → Prop) [DecidablePred E] : ℝ := ∑ s ∈ C.states, if E s then C.prob s else 0

structure Events (f g : C.State → W.Being → ℝ) (t v : W.Being) (a D H : ℝ) (E F : C.State → Prop) [DecidablePred E]
    [DecidablePred F] : Prop where
  ne : t ≠ v
  f_t : ∀ s, f s t = a - if E s then D else 0
  f_v : ∀ s, f s v = a
  g_t : ∀ s, g s t = a
  g_v : ∀ s, g s v = a - if F s then H else 0
  rest : ∀ s b, b ≠ t → b ≠ v → f s b = g s b

variable {t v : W.Being} {E F : C.State → Prop} [DecidablePred E] [DecidablePred F]

theorem Events.table [DecidableEq W.Being] (h : Events f g t v a D H E F) :
    OnLots C f g (C.states ×ˢ {t, v}) (fun q => C.prob q.1 * C.chance q.2)
      (fun q => a - if q.2 = t ∧ E q.1 then D else 0) fun q => a - if q.2 = v ∧ F q.1 then H else 0 := by
  have h0 := onLots_of_group (C := C) (f := f) (g := g) (G := {t, v}) fun s b hb => by
    simp only [mem_insert, mem_singleton, not_or] at hb
    exact h.rest s b hb.1 hb.2
  obtain ⟨k, r, hk⟩ := h0
  refine ⟨k, r, hk.mono fun T hT => ⟨hT.1, fun φ => ⟨(hT.2 φ).1.trans ?_, (hT.2 φ).2.trans ?_⟩⟩⟩ <;>
    refine congrArg (· + _) (congrArg _ (sum_congr rfl fun q hq => ?_)) <;>
    dsimp only <;> rcases mem_insert.1 (mem_product.1 hq).2 with e | e
  · rw [e, h.f_t]; simp
  · rw [mem_singleton.1 e, h.f_v]; simp [h.ne.symm]
  · rw [e, h.g_t]; simp [h.ne]
  · rw [mem_singleton.1 e, h.g_v]; simp

theorem mass_pair [DecidableEq W.Being] (hne : t ≠ v) (E : C.State → Prop) [DecidablePred E] :
    (∑ q ∈ C.states ×ˢ ({t, v} : Finset W.Being), if q.2 = t ∧ E q.1 then C.prob q.1 * C.chance q.2 else 0) =
      C.chance t * eventMass C E := by
  unfold eventMass
  rw [sum_product, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_pair hne]
  simp only [true_and, hne.symm, false_and, ite_false, add_zero]
  split_ifs <;> ring

theorem mass_pair' [DecidableEq W.Being] (hne : t ≠ v) (F : C.State → Prop) [DecidablePred F] :
    (∑ q ∈ C.states ×ˢ ({t, v} : Finset W.Being), if q.2 = v ∧ F q.1 then C.prob q.1 * C.chance q.2 else 0) =
      C.chance v * eventMass C F := by
  rw [pair_comm]; exact mass_pair hne.symm F

omit [DecidablePred E] in
theorem some_pair [DecidableEq W.Being] {s₀ : C.State} (h0 : E s₀) :
    ∃ q ∈ C.states ×ˢ ({t, v} : Finset W.Being), 0 < C.prob q.1 * C.chance q.2 ∧ q.2 = t ∧ E q.1 :=
  ⟨(s₀, t), mem_product.2 ⟨C.mem_states s₀, mem_insert_self _ _⟩, mul_pos (C.prob_pos s₀) (C.chance_pos t), rfl, h0⟩

theorem events_prefers_iff (h : Events f g t v a D H E F) (hH : 0 ≤ H) (hD : 0 < D) {s₀ : C.State} (h0 : E s₀) :
    PrefersP C f g ↔ D ≤ H ∧ D * (C.chance t * eventMass C E) ≤ H * (C.chance v * eventMass C F) := by
  classical
  rw [prefersP_iff h.table, two_weak_iff (fun q _ => (mul_pos (C.prob_pos _) (C.chance_pos _)).le) hH hD (some_pair h0),
    mass_pair h.ne, mass_pair' h.ne]

theorem events_superior_iff (h : Events f g t v a D H E F) (hH : 0 ≤ H) (hD : 0 < D) {s₀ : C.State} (h0 : E s₀) :
    SuperiorP C f g ↔ (D ≤ H ∧ D * (C.chance t * eventMass C E) ≤ H * (C.chance v * eventMass C F)) ∧
      (D < H ∨ D * (C.chance t * eventMass C E) < H * (C.chance v * eventMass C F)) := by
  classical
  rw [superiorP_iff h.table, two_sup_iff (fun q _ => (mul_pos (C.prob_pos _) (C.chance_pos _)).le) hH hD (some_pair h0),
    mass_pair h.ne, mass_pair' h.ne]

theorem Events.symm (h : Events f g t v a D H E F) : Events g f v t a H D F E :=
  ⟨h.ne.symm, h.g_v, h.g_t, h.f_v, h.f_t, fun s b h1 h2 => (h.rest s b h2 h1).symm⟩

end InContract

section Numbers

example : Sup univ (fun _ : Fin 3 => 1) (fun i => 10 - ![1, 2, 0] i) (fun i => 10 - if i = 2 then 3 else 0) := by
  rw [harms_sup_iff (fun _ _ => zero_le_one) (by norm_num) fun i _ => by fin_cases i <;> norm_num]
  refine ⟨⟨fun i _ _ => by fin_cases i <;> norm_num, ?_⟩, Or.inr ⟨0, mem_univ _, one_pos, by norm_num, by norm_num⟩⟩
  simp [Fin.sum_univ_three]; norm_num

example : Weak univ (fun _ : Fin 3 => 1) (fun i => ![12, 15, 10] i - ![1, 2, 0] i) fun i => ![12, 15, 10] i - if i = 2 then 3 else 0 := by
  refine (from_levels_weak_iff (v := 10) (fun _ _ => zero_le_one) (by norm_num) (fun i _ => by fin_cases i <;> norm_num) (fun i _ h => by rw [h]; rfl)
    (fun i _ _ => by fin_cases i <;> norm_num)).2 ?_
  simp [Fin.sum_univ_three]; norm_num

example : Weak univ (fun _ : Fin 2 => 1) ![5, 7] ![6, 3] := by
  rw [weak_iff_levels fun _ _ => one_pos]
  intro j _
  fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num

noncomputable def eventTab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 3 then 9 - (if l = true ∧ s = 0 then 3 else 0) else if b = 4 then 9 - (if l = false ∧ s ≠ 0 then 3 else 0) else 9

theorem eventTab_events : Events (C := SmallTable.mk eventTab) (eventTab true) (eventTab false) (3 : Fin 5) (4 : Fin 5) 9 3 3
    (fun s : Fin 3 => s = 0) fun s : Fin 3 => s ≠ 0 where
  ne := by decide
  f_t s := by simp [eventTab]
  f_v s := by simp [eventTab]
  g_t s := by simp [eventTab]
  g_v s := by simp [eventTab]
  rest s b h1 h2 := by simp [eventTab, h1, h2]

example : SuperiorP (SmallTable.mk eventTab) (eventTab true) (eventTab false) := by
  have h1 : eventMass (SmallTable.mk eventTab) (fun s : Fin 3 => s = 0) = 1 := by
    show ∑ s : Fin 3, (if s = 0 then (1 : ℝ) else 0) = 1
    simp
  have h2 : eventMass (SmallTable.mk eventTab) (fun s : Fin 3 => s ≠ 0) = 2 := by
    show ∑ s : Fin 3, (if s ≠ 0 then (1 : ℝ) else 0) = 2
    simp [Fin.sum_univ_three]; norm_num
  have c3 : (SmallTable.mk eventTab).chance (3 : Fin 5) = 1 := rfl
  rw [events_superior_iff eventTab_events (by norm_num) (by norm_num) (s₀ := (0 : Fin 3)) rfl, h1, h2, c3]
  norm_num

noncomputable def groupTab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  9 - if l = true then (if b = 3 ∧ s = 0 then 1 else if b = 2 ∧ s = 1 then 2 else 0) else if b = 4 ∧ s ≠ 1 then 3 else 0

example : SuperiorP (SmallTable.mk groupTab) (groupTab true) (groupTab false) := by
  have h := group_superior_iff (C := SmallTable.mk groupTab) (f := groupTab true) (g := groupTab false) (G := (univ : Finset (Fin 5))) (a := 9) (H := 3)
    (loss := fun (s : Fin 3) (b : Fin 5) => if b = 3 ∧ s = 0 then 1 else if b = 2 ∧ s = 1 then 2 else 0) (struck := fun (s : Fin 3) (b : Fin 5) => b = 4 ∧ s ≠ 1)
    (fun s b hb => absurd (mem_univ b) hb) (fun s b _ => by simp [groupTab]) (fun s b _ => by simp [groupTab]) (by norm_num)
    (fun s b _ => by split_ifs <;> norm_num)
  refine h.2.2 ⟨h.1.2 ⟨fun s b _ => by split_ifs <;> norm_num, ?_⟩, Or.inr ⟨(0 : Fin 3), (3 : Fin 5), mem_univ _, by simp, by simp⟩⟩
  show ∑ q ∈ (univ : Finset (Fin 3)) ×ˢ (univ : Finset (Fin 5)), (1 : ℝ) * 1 * (if q.2 = 3 ∧ q.1 = 0 then 1 else if q.2 = 2 ∧ q.1 = 1 then 2 else 0) ≤
    3 * ∑ q ∈ (univ : Finset (Fin 3)) ×ˢ (univ : Finset (Fin 5)), if q.2 = 4 ∧ q.1 ≠ 1 then (1 : ℝ) * 1 else 0
  rw [sum_product, sum_product]
  have e4 : (univ.filter fun x : Fin 5 => x = 4).card = 1 := by decide
  simp [Fin.sum_univ_three, Fin.sum_univ_five, e4]; norm_num

end Numbers

end Lex.OneHarm
