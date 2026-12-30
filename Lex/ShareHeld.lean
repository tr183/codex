import Lex.CopyDivision
import Lex.ExchangeMoves

namespace Lex.ShareHeld

open Finset FiniteLots EvenDivision CopyDivision
open Contract hiding bad

variable {k : ℕ} {P : Finset (Fin k) → ℝ} {σ τ : Fin k → ℝ} {H : ℝ → ℝ} {g : ℝ}

def Fair (P : Finset (Fin k) → ℝ) (σ : Fin k → ℝ) : Prop := ∀ (T : Finset (Fin k)) (i : Fin k),
  ∑ S : Finset (Fin k), (if bad σ S = bad σ T then (if i ∈ S then P S else 0) else 0)
    = bad σ T * ∑ S, if bad σ S = bad σ T then P S else 0

theorem sum_bad_group (A : Finset (Finset (Fin k))) : ∑ S ∈ A, P S * bad τ S = ∑ i, τ i * ∑ S ∈ A, if i ∈ S then P S else 0 := by
  classical
  have h1 : ∀ S : Finset (Fin k), P S * bad τ S = ∑ i, τ i * (if i ∈ S then P S else 0) := fun S => by
    unfold bad
    simp only [mul_ite, mul_zero]
    rw [sum_ite_mem, univ_inter, mul_sum]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [sum_congr rfl fun S _ => h1 S, sum_comm]
  exact sum_congr rfl fun i _ => by rw [mul_sum]

theorem fair_weak (hP : ∀ S, 0 ≤ P S) (hF : Fair P σ) (hτ : ∀ i, 0 ≤ τ i) (hτ1 : ∑ i, τ i = 1)
    (hH : ConvexOn ℝ (Set.Ici 0) H) : Weak univ P (held H g σ) (held H g τ) := by
  classical
  intro φ hφ
  have hmap : ∀ S ∈ (univ : Finset (Finset (Fin k))), bad σ S ∈ univ.image (bad σ) := fun S hS => mem_image_of_mem _ hS
  rw [← sum_fiberwise_of_maps_to hmap, ← sum_fiberwise_of_maps_to hmap]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨T, -, rfl⟩ := mem_image.1 hz

  obtain ⟨A, hA⟩ : ∃ A : Finset (Finset (Fin k)), A = univ.filter fun S => bad σ S = bad σ T := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ S ∈ A, P S := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ sum_nonneg fun S _ => hP S
  have hmean : ∑ S ∈ A, P S * bad τ S = bad σ T * M := by
    rw [sum_bad_group]
    have : ∀ i, ∑ S ∈ A, (if i ∈ S then P S else 0) = bad σ T * M := fun i => by
      rw [hM, hA, sum_filter, sum_filter]; exact hF T i
    simp only [this]
    rw [← sum_mul, hτ1, one_mul]
  have hright : ∑ S ∈ A, P S * φ (held H g σ S) = M * φ (g - H (bad σ T)) := by
    rw [hM, sum_mul]
    refine sum_congr rfl fun S hS => ?_
    rw [hA] at hS
    unfold held; rw [(mem_filter.1 hS).2]
  rw [← hA, hright]
  rcases hM0.eq_or_lt with h | h
  · have h0 : ∀ S ∈ A, P S = 0 := fun S hS =>
      (sum_eq_zero_iff_of_nonneg fun S _ => hP S).1 (hM ▸ h.symm) S hS
    rw [← h, zero_mul, sum_eq_zero fun S hS => by rw [h0 S hS, zero_mul]]
  · have hJ := (concave_comp (g := g) hH hφ).le_map_sum (t := A) (w := fun S => P S / M) (p := bad τ)
      (fun S _ => div_nonneg (hP S) h.le) (by rw [← sum_div, ← hM, div_self h.ne']) fun S _ => Set.mem_Ici.2 (bad_nonneg hτ S)
    simp only [smul_eq_mul] at hJ
    rw [show ∑ S ∈ A, P S / M * bad τ S = bad σ T by
      rw [show ∑ S ∈ A, P S / M * bad τ S = (∑ S ∈ A, P S * bad τ S) / M by
        rw [sum_div]; exact sum_congr rfl fun S _ => by ring, hmean]
      field_simp] at hJ
    have h2 := mul_le_mul_of_nonneg_left hJ h.le
    refine le_trans (le_of_eq ?_) h2
    rw [mul_sum]
    refine sum_congr rfl fun S _ => ?_
    unfold held; field_simp

theorem gap (f : Finset (Fin k) → ℝ) (z : ℝ) : ∃ δ > 0, ∀ S, f S ≠ z → δ ≤ |f S - z| := by
  classical
  by_cases hne : (univ.filter fun S => f S ≠ z).Nonempty
  · obtain ⟨S₀, h0, hmin⟩ := exists_min_image _ (fun S => |f S - z|) hne
    exact ⟨|f S₀ - z|, abs_pos.2 (sub_ne_zero.2 (mem_filter.1 h0).2), fun S hS => hmin S (mem_filter.2 ⟨mem_univ _, hS⟩)⟩
  · exact ⟨1, one_pos, fun S hS => absurd ⟨S, mem_filter.2 ⟨mem_univ _, hS⟩⟩ hne⟩

theorem tail_le (hσ : ∀ i, 0 < σ i) (hσ1 : ∑ i, σ i = 1)
    (best : ∀ τ : Fin k → ℝ, (∀ i, 0 ≤ τ i) → ∑ i, τ i = 1 → Weak univ P (held id g σ) (held id g τ)) {c : ℝ}
    (hc : ∀ S, bad σ S ≠ c) (i j : Fin k) : ∑ S : Finset (Fin k), (if c < bad σ S then (if j ∈ S then P S else 0) else 0) ≤
      ∑ S : Finset (Fin k), if c < bad σ S then (if i ∈ S then P S else 0) else 0 := by
  classical
  rcases eq_or_ne i j with rfl | hij
  · exact le_rfl
  obtain ⟨δ, hδ, hgap⟩ := gap (bad σ) c
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min δ (σ j) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min hδ (hσ j)
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin k → ℝ, τ = fun l => σ l + ((if l = i then ε else 0) - if l = j then ε else 0) := ⟨_, rfl⟩
  have hτ0 : ∀ l, 0 ≤ τ l := fun l => by
    rw [hτ]; dsimp only
    have h1 := (hσ l).le
    split_ifs with h2 h3 h3
    · linarith
    · linarith
    · rw [h3]; linarith [hε ▸ min_le_right δ (σ j)]
    · linarith
  have hbad : ∀ S, bad τ S = bad σ S + ((if i ∈ S then ε else 0) - if j ∈ S then ε else 0) := fun S => by
    unfold bad
    rw [hτ, sum_add_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq']
  have hτ1 : ∑ l, τ l = 1 := by
    have := hbad univ
    rw [bad_univ, bad_univ, ite_eq_left (mem_univ i), ite_eq_left (mem_univ j), sub_self, add_zero, hσ1] at this
    exact this
  have hW := best τ hτ0 hτ1 _ (chooser_min (g - c))
  have key : ∑ S, P S * min (held id g τ S) (g - c) = ∑ S, P S * min (held id g σ S) (g - c) -
      ε * (∑ S : Finset (Fin k), (if c < bad σ S then (if i ∈ S then P S else 0) else 0) -
        ∑ S : Finset (Fin k), if c < bad σ S then (if j ∈ S then P S else 0) else 0) := by
    rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    have h1 := hgap S (hc S)
    have h2 : ε ≤ δ := hε ▸ min_le_left _ _
    have h3 : |(if i ∈ S then ε else 0) - if j ∈ S then ε else 0| ≤ ε := by
      split_ifs <;> simp [abs_of_pos hε0, hε0.le]
    have h4 := abs_le.1 h3
    show P S * min (g - bad τ S) (g - c) = P S * min (g - bad σ S) (g - c) - _
    by_cases hlt : c < bad σ S
    · rw [abs_of_pos (sub_pos.2 hlt)] at h1
      rw [min_eq_left (by rw [hbad S]; linarith), min_eq_left (by linarith), ite_eq_left hlt, ite_eq_left hlt, hbad S]
      split_ifs <;> ring
    · have hle := lt_of_le_of_ne (not_lt.1 hlt) (hc S)
      rw [abs_of_neg (sub_neg.2 hle)] at h1
      rw [min_eq_right (by rw [hbad S]; linarith), min_eq_right (by linarith), ite_eq_right hlt, ite_eq_right hlt]
      ring
  rw [key] at hW
  exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_left hε0).1 (by linarith))

theorem fair_iff (hP : ∀ S, 0 ≤ P S) (hσ : ∀ i, 0 < σ i) (hσ1 : ∑ i, σ i = 1) :
    (∀ τ : Fin k → ℝ, (∀ i, 0 ≤ τ i) → ∑ i, τ i = 1 → Weak univ P (held id g σ) (held id g τ)) ↔ Fair P σ := by
  classical
  constructor
  · intro best T i
    obtain ⟨δ, hδ, hgap⟩ := gap (bad σ) (bad σ T)
    have hne1 : ∀ S, bad σ S ≠ bad σ T - δ / 2 := fun S h => by
      by_cases e : bad σ S = bad σ T
      · linarith
      · have := hgap S e
        rw [h, show bad σ T - δ / 2 - bad σ T = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith)] at this
        linarith
    have hne2 : ∀ S, bad σ S ≠ bad σ T + δ / 2 := fun S h => by
      by_cases e : bad σ S = bad σ T
      · linarith
      · have := hgap S e
        rw [h, add_sub_cancel_left, abs_of_pos (by linarith)] at this
        linarith

    have hdiff : ∀ l : Fin k, ∑ S : Finset (Fin k), (if bad σ S = bad σ T then (if l ∈ S then P S else 0) else 0) =
        ∑ S : Finset (Fin k), (if bad σ T - δ / 2 < bad σ S then (if l ∈ S then P S else 0) else 0) -
          ∑ S : Finset (Fin k), if bad σ T + δ / 2 < bad σ S then (if l ∈ S then P S else 0) else 0 := fun l => by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun S _ => ?_
      by_cases e : bad σ S = bad σ T
      · have a1 : bad σ T - δ / 2 < bad σ S := by linarith
        have a2 : ¬ bad σ T + δ / 2 < bad σ S := by push Not; linarith
        rw [ite_eq_left e, ite_eq_left a1, ite_eq_right a2, sub_zero]
      · have h1 := hgap S e
        rw [ite_eq_right e]
        rcases le_abs.1 h1 with h | h
        · have a1 : bad σ T - δ / 2 < bad σ S := by linarith
          have a2 : bad σ T + δ / 2 < bad σ S := by linarith
          rw [ite_eq_left a1, ite_eq_left a2, sub_self]
        · have a1 : ¬ bad σ T - δ / 2 < bad σ S := by push Not; linarith
          have a2 : ¬ bad σ T + δ / 2 < bad σ S := by push Not; linarith
          rw [ite_eq_right a1, ite_eq_right a2, sub_self]
    have hsame : ∀ l, ∑ S : Finset (Fin k), (if bad σ S = bad σ T then (if l ∈ S then P S else 0) else 0) =
        ∑ S : Finset (Fin k), if bad σ S = bad σ T then (if i ∈ S then P S else 0) else 0 := fun l => by
      rw [hdiff l, hdiff i, le_antisymm (tail_le hσ hσ1 best hne1 i l) (tail_le hσ hσ1 best hne1 l i),
        le_antisymm (tail_le hσ hσ1 best hne2 i l) (tail_le hσ hσ1 best hne2 l i)]
    have h1 := sum_bad_group (P := P) (τ := σ) (univ.filter fun S => bad σ S = bad σ T)
    simp only [sum_filter, hsame] at h1
    rw [← sum_mul, hσ1, one_mul] at h1
    rw [← h1, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    split_ifs with e
    · rw [e, mul_comm]
    · rw [mul_zero]
  · exact fun hF τ hτ hτ1 => fair_weak hP hF hτ hτ1 (convexOn_id (convex_Ici 0))

section Two

variable {P : Finset (Fin 2) → ℝ} {x y m : ℝ}

def pair (x : ℝ) : Fin 2 → ℝ := ![x, 1 - x]

theorem value_pair (φ : ℝ → ℝ) (x : ℝ) : ∑ S, P S * φ (held H g (pair x) S) =
    (P ∅ * φ (g - H 0) + P univ * φ (g - H 1)) + ∑ i, ![P {0}, P {1}] i * φ (![g - H x, g - H (1 - x)] i) := by
  rw [sum_two, Fin.sum_univ_two]
  have b0 : bad (pair x) {0} = x := by simp [bad, pair]
  have b1 : bad (pair x) {1} = 1 - x := by simp [bad, pair]
  have b2 : bad (pair x) univ = 1 := by simp [bad, pair, Fin.sum_univ_two]
  have b3 : bad (pair x) ∅ = 0 := by simp [bad]
  unfold held
  rw [b0, b1, b2, b3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem sup_pair : Sup univ P (held H g (pair y)) (held H g (pair x)) ↔
    Sup univ ![P {0}, P {1}] ![g - H y, g - H (1 - y)] ![g - H x, g - H (1 - x)] := by
  unfold Sup Weak
  simp only [value_pair, add_le_add_iff_left, add_lt_add_iff_left]

def harm (P : Finset (Fin 2) → ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ := P {0} * H x + P {1} * H (1 - x)

theorem half_less (hH : StrictMonoOn H (Set.Ici 0)) (hc : ConvexOn ℝ (Set.Ici 0) H) (ha : 0 < P {0}) (hab : P {0} < P {1})
    (h0 : 0 ≤ x) (hx : x < 1 / 2) : harm P H (1 / 2) < harm P H x := by
  have h1 := hc.2 (Set.mem_Ici.2 h0) (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ 1 - x)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h1
  rw [show 1 / 2 * x + 1 / 2 * (1 - x) = 1 / 2 by ring] at h1
  have h2 : H (1 / 2) < H (1 - x) := hH (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 (by linarith)) (by linarith)
  unfold harm
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  nlinarith [mul_pos (sub_pos.2 hab) (sub_pos.2 h2)]

theorem two_copies_iff (hH : StrictMonoOn H (Set.Ici 0)) (hc : ConvexOn ℝ (Set.Ici 0) H) (ha : 0 < P {0})
    (hab : P {0} < P {1}) (hm : m ∈ Set.Icc (0 : ℝ) 1) (least : ∀ y ∈ Set.Icc (0 : ℝ) 1, harm P H m ≤ harm P H y)
    (first : ∀ y ∈ Set.Icc (0 : ℝ) 1, y < m → harm P H m < harm P H y) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∀ y ∈ Set.Icc (0 : ℝ) 1, ¬ Sup univ P (held H g (pair y)) (held H g (pair x))) ↔ 1 / 2 ≤ x ∧ x ≤ m := by
  have hhalf : (1 : ℝ) / 2 ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hm2 : 1 / 2 ≤ m := by
    by_contra h
    exact absurd (least _ hhalf) (not_le.2 (half_less hH hc ha hab hm.1 (not_le.1 h)))
  have hw : ∀ i ∈ (univ : Finset (Fin 2)), 0 ≤ ![P {0}, P {1}] i := fun i _ => by
    fin_cases i
    · exact ha.le
    · exact (ha.trans hab).le
  constructor
  · intro hno
    constructor
    · by_contra h
      push Not at h
      refine hno _ hhalf (sup_pair.2 ?_)

      have h1 : H (1 / 2) < H (1 - x) := hH (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 (by linarith)) (by linarith)
      have h2 : H x < H (1 / 2) := hH (Set.mem_Ici.2 hx.1) (Set.mem_Ici.2 (by norm_num)) h
      have h3 := half_less hH hc ha hab hx.1 h
      unfold harm at h3
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h3 ⊢
      refine ExchangeMoves.exchange_sup hw ?_ ?_ (Or.inr ⟨1, mem_univ _, ha.trans hab, ?_, ?_⟩)
      · intro i _ j _ hi hj
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hi hj ⊢ <;>
          constructor <;> linarith
      · rw [Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      · show g - H (1 - x) < g - H (1 / 2)
        linarith
      · intro j _ hj
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hj ⊢ <;> linarith
    · by_contra h
      push Not at h
      refine hno _ hm (sup_pair.2 ?_)
      have h1 : H m < H x := hH (Set.mem_Ici.2 hm.1) (Set.mem_Ici.2 hx.1) h
      have h2 : H (1 - x) < H (1 - m) := hH (Set.mem_Ici.2 (by linarith [hx.2])) (Set.mem_Ici.2 (by linarith [hm.2])) (by linarith)
      have h3 : H (1 - m) ≤ H m := hH.monotoneOn (Set.mem_Ici.2 (by linarith [hm.2])) (Set.mem_Ici.2 hm.1) (by linarith)
      have h4 := least x hx
      unfold harm at h4
      refine ExchangeMoves.exchange_sup hw ?_ ?_ (Or.inr ⟨0, mem_univ _, ha, ?_, ?_⟩)
      · intro i _ j _ hi hj
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hi hj ⊢ <;>
          constructor <;> linarith
      · rw [Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      · simp only [Matrix.cons_val_zero]; linarith
      · intro j _ hj
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hj ⊢ <;> linarith
  · rintro ⟨h1, h2⟩ y hy hs
    have hs' := sup_pair.1 hs
    rcases lt_trichotomy x y with h | rfl | h
    ·
      have h3 : H x < H y := hH (Set.mem_Ici.2 hx.1) (Set.mem_Ici.2 hy.1) h
      have h4 : H (1 - x) ≤ H x := hH.monotoneOn (Set.mem_Ici.2 (by linarith [hx.2])) (Set.mem_Ici.2 hx.1) (by linarith)
      have h5 := weak_iff_caps.1 hs'.1 (g - H x)
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at h5
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, min_self] at h5
      rw [min_eq_right (by linarith : g - H x ≤ g - H (1 - x)), min_eq_left (by linarith : g - H y ≤ g - H x)] at h5
      have h6 := mul_le_mul_of_nonneg_left (min_le_right (g - H (1 - y)) (g - H x)) (ha.trans hab).le
      have h7 := mul_lt_mul_of_pos_left h3 ha
      linarith
    · exact not_sup_self hs'
    ·
      have h3 := hs'.1.mean
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at h3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h3
      have hym : y < m := h.trans_le h2
      have h4 := first y hy hym
      obtain ⟨t, ht⟩ : ∃ t, t * (m - y) = m - x := ⟨(m - x) / (m - y), div_mul_cancel₀ _ (sub_pos.2 hym).ne'⟩
      have ht0 : 0 ≤ t := by
        by_contra hn
        have := mul_neg_of_neg_of_pos (not_le.1 hn) (sub_pos.2 hym); linarith
      have ht1 : t < 1 := lt_of_mul_lt_mul_right (by linarith : t * (m - y) < 1 * (m - y)) (sub_pos.2 hym).le
      have c1 := hc.2 (Set.mem_Ici.2 hy.1) (Set.mem_Ici.2 hm.1) ht0 (sub_nonneg.2 ht1.le) (by ring)
      have c2 := hc.2 (Set.mem_Ici.2 (by linarith [hy.2] : (0 : ℝ) ≤ 1 - y)) (Set.mem_Ici.2 (by linarith [hm.2] : (0 : ℝ) ≤ 1 - m))
        ht0 (sub_nonneg.2 ht1.le) (by ring)
      simp only [smul_eq_mul] at c1 c2
      rw [show t * y + (1 - t) * m = x by linear_combination -ht] at c1
      rw [show t * (1 - y) + (1 - t) * (1 - m) = 1 - x by linear_combination ht] at c2
      unfold harm at h4
      have d1 := mul_le_mul_of_nonneg_left c1 ha.le
      have d2 := mul_le_mul_of_nonneg_left c2 (ha.trans hab).le
      have d3 := mul_pos (sub_pos.2 ht1) (sub_pos.2 h4)
      linarith

theorem two_copies_proportional (ha : 0 < P {0}) (hab : P {0} < P {1}) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∀ y ∈ Set.Icc (0 : ℝ) 1, ¬ Sup univ P (held id g (pair y)) (held id g (pair x))) ↔ 1 / 2 ≤ x := by
  have hf : ∀ y ∈ Set.Icc (0 : ℝ) 1, harm P id 1 ≤ harm P id y := fun y hy => by
    unfold harm; simp only [id]
    have := mul_nonneg (sub_nonneg.2 hab.le) (sub_nonneg.2 hy.2); linarith
  rw [two_copies_iff (strictMonoOn_id) (convexOn_id (convex_Ici 0)) ha hab ⟨zero_le_one, le_rfl⟩ hf (fun y _ hy1 => ?_) hx]
  · exact and_iff_left hx.2
  · unfold harm; simp only [id]
    have := mul_pos (sub_pos.2 hab) (sub_pos.2 hy1); linarith

end Two

theorem fair_not_beaten {W : World} {C : Contract W} {who : C.State → Finset (Fin k)} (b₀ : W.Being)
    (hF : Fair (chanceOf C who) σ) (hτ : ∀ i, 0 ≤ τ i) (hτ1 : ∑ i, τ i = 1)
    (hH : ConvexOn ℝ (Set.Ici 0) H) {lF lU : C.Law} (h : ∀ s b, C.welfare lF s b = held H g σ (who s))
    (h' : ∀ s b, C.welfare lU s b = held H g τ (who s)) : ¬ C.Superior lU lF := by
  rw [superior_iff (lots b₀ h' h)]
  rintro ⟨-, φ, hφ, hlt⟩
  exact absurd (fair_weak (chanceOf_nonneg who) hF hτ hτ1 hH φ hφ) (not_le.2 hlt)

section Numbers

noncomputable def P3 (S : Finset (Fin 3)) : ℝ :=
  if S = ∅ then 3 / 5 else if S = {0, 1} then 3 / 20 else if S = {2} then 3 / 20 else if S = univ then 1 / 10 else 0

theorem P3_sum (f : Finset (Fin 3) → ℝ) :
    ∑ S, P3 S * f S = 3 / 5 * f ∅ + 3 / 20 * f {0, 1} + 3 / 20 * f {2} + 1 / 10 * f univ := by
  have d1 : ({0, 1} : Finset (Fin 3)) ≠ ∅ := by decide
  have d2 : ({2} : Finset (Fin 3)) ≠ ∅ := by decide
  have d3 : (univ : Finset (Fin 3)) ≠ ∅ := by decide
  have d4 : ({2} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have d5 : (univ : Finset (Fin 3)) ≠ {0, 1} := by decide
  have d6 : (univ : Finset (Fin 3)) ≠ {2} := by decide
  have e : ∀ S : Finset (Fin 3), P3 S * f S = (if S = ∅ then 3 / 5 * f ∅ else 0) + (if S = {0, 1} then 3 / 20 * f {0, 1} else 0) +
      (if S = {2} then 3 / 20 * f {2} else 0) + if S = univ then 1 / 10 * f univ else 0 := fun S => by
    unfold P3
    by_cases h1 : S = ∅
    · subst h1; simp [d1.symm, d2.symm, d3.symm]
    by_cases h2 : S = {0, 1}
    · subst h2; simp [d1, d4.symm, d5.symm]
    by_cases h3 : S = {2}
    · subst h3; simp [d2, d4, d6.symm]
    by_cases h4 : S = univ
    · subst h4; simp [d3, d5, d6]
    · simp [h1, h2, h3, h4]
  simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

theorem P3_nonneg (S : Finset (Fin 3)) : 0 ≤ P3 S := by unfold P3; split_ifs <;> norm_num

noncomputable def q3 : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]

theorem q3_bad : bad q3 ∅ = 0 ∧ bad q3 {0, 1} = 1 / 2 ∧ bad q3 {2} = 1 / 2 ∧ bad q3 univ = 1 := by
  refine ⟨by simp [bad], ?_, by simp [bad, q3], ?_⟩
  · unfold bad; rw [sum_pair (by decide)]; norm_num [q3]
  · unfold bad; norm_num [q3, Fin.sum_univ_three]

theorem q3_fair : Fair P3 q3 := by
  intro T i
  obtain ⟨h0, h1, h2, h3⟩ := q3_bad
  have e1 : ∀ S : Finset (Fin 3), (if bad q3 S = bad q3 T then (if i ∈ S then P3 S else 0) else 0) =
      P3 S * (if bad q3 S = bad q3 T then (if i ∈ S then 1 else 0) else 0) := fun S => by split_ifs <;> simp
  have e2 : ∀ S : Finset (Fin 3), (if bad q3 S = bad q3 T then P3 S else 0) = P3 S * (if bad q3 S = bad q3 T then 1 else 0) :=
    fun S => by split_ifs <;> simp
  simp only [e1, e2]
  rw [P3_sum, P3_sum, h0, h1, h2, h3]
  generalize bad q3 T = z
  by_cases z0 : (0 : ℝ) = z
  · subst z0; norm_num
  by_cases z1 : (1 : ℝ) / 2 = z
  · subst z1; fin_cases i <;> norm_num
  by_cases z2 : (1 : ℝ) = z
  · subst z2; norm_num
  · simp only [z0, z1, z2, ite_false, mul_zero, add_zero]

theorem printed_example : Sup univ P3 (held id 0 q3) (held id 0 fun _ => 1 / 3) ∧
    ∀ (H : ℝ → ℝ) (g : ℝ) (τ : Fin 3 → ℝ), ConvexOn ℝ (Set.Ici 0) H → (∀ i, 0 ≤ τ i) → ∑ i, τ i = 1 →
      Weak univ P3 (held H g q3) (held H g τ) := by
  have hall : ∀ (H : ℝ → ℝ) (g : ℝ) (τ : Fin 3 → ℝ), ConvexOn ℝ (Set.Ici 0) H → (∀ i, 0 ≤ τ i) → ∑ i, τ i = 1 →
      Weak univ P3 (held H g q3) (held H g τ) := fun H g τ hH hτ hτ1 => fair_weak P3_nonneg q3_fair hτ hτ1 hH
  refine ⟨⟨hall id 0 _ (convexOn_id (convex_Ici 0)) (fun _ => by norm_num) (by norm_num), _, chooser_min (-1 / 2), ?_⟩, hall⟩
  obtain ⟨h0, h1, h2, h3⟩ := q3_bad
  have t : ∀ S : Finset (Fin 3), bad (fun _ : Fin 3 => (1 : ℝ) / 3) S = S.card * (1 / 3) := fun S => by simp [bad]
  have c1 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have a1 := P3_sum fun S => min (held id 0 (fun _ => 1 / 3) S) (-1 / 2)
  have a2 := P3_sum fun S => min (held id 0 q3 S) (-1 / 2)
  rw [a1, a2]
  unfold held
  rw [h0, h1, h2, h3, t, t, t, t, c1]
  simp only [id, card_empty, card_singleton, card_univ, Fintype.card_fin]
  norm_num [min_def]

example {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (P : Finset (Fin 2) → ℝ) (h0 : P {0} = 1 / 10) (h1 : P {1} = 3 / 10) :
    (∀ y ∈ Set.Icc (0 : ℝ) 1, ¬ Sup univ P (held (fun z => z ^ 2) 0 (pair y)) (held (fun z => z ^ 2) 0 (pair x))) ↔
      1 / 2 ≤ x ∧ x ≤ 3 / 4 := by
  have hf : ∀ y, harm P (fun z => z ^ 2) y = harm P (fun z => z ^ 2) (3 / 4) + 2 / 5 * (y - 3 / 4) ^ 2 := fun y => by
    unfold harm; rw [h0, h1]; ring
  refine two_copies_iff (fun a ha b hb h => by have := Set.mem_Ici.1 ha; show a ^ 2 < b ^ 2; nlinarith) (convexOn_pow 2) (by rw [h0]; norm_num)
    (by rw [h0, h1]; norm_num) (by norm_num) (fun y _ => by rw [hf y]; nlinarith [sq_nonneg (y - 3 / 4)]) (fun y _ hy => ?_) hx
  rw [hf y]
  have : 0 < (y - 3 / 4) ^ 2 := by have := sub_ne_zero.2 hy.ne; positivity
  linarith

end Numbers

end Lex.ShareHeld
