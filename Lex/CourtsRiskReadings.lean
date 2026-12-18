import Lex.Panels
import Lex.BurdenDraw
import Lex.ReviewInformation
import Lex.K13Ident
import Lex.PriceOfProof

noncomputable section

open Finset

namespace Lex.CourtsRiskReadings

section Calendar

open Lex.Panels

theorem mean_eq (r eb en e1 : ℚ) :
    EU id r eb en e1 = 110 - 100 * (r * eb + r * en + (1 - 2 * r) * e1) - 2 * r := by
  unfold EU; simp only [id]; ring

theorem meanH (r : ℚ) : EU id r (41 / 125) (34 / 125) (2 / 5) = 70 + 18 * r := by
  rw [mean_eq]; ring

theorem meanL (r : ℚ) : EU id r (54 / 125) (47 / 125) (124 / 375) = 1154 / 15 - 50 / 3 * r := by
  rw [mean_eq]; ring

theorem mean_slope {T : Table} (h : Admissible T) (r : ℚ) :
    EU id r (eBoth T) (eNeither T) (eOne T) - EU id 0 (eBoth T) (eNeither T) (eOne T)
      = r * (500 * (eOne T - 9 / 25) - 2) := by
  have hi := interpolation h r
  rw [mean_eq, mean_eq]
  linear_combination (-100) * hi

theorem slope_pos_iff (e : ℚ) : 0 < 500 * (e - 9 / 25) - 2 ↔ 91 / 250 < e := by
  constructor <;> intro h <;> linarith

theorem rows_H :
    EU (fun w => min w 9) 0 (41 / 125) (34 / 125) (2 / 5) = 9 ∧
      EU (fun w => min w 9) (1 / 2) (41 / 125) (34 / 125) (2 / 5) = 2209 / 250 ∧
      EU id 0 (41 / 125) (34 / 125) (2 / 5) = 70 ∧ EU id (1 / 2) (41 / 125) (34 / 125) (2 / 5) = 79 := by
  refine ⟨?_, ?_, by rw [meanH]; norm_num, by rw [meanH]; norm_num⟩ <;> norm_num [EU, min_def]

def cal : VertexSearch.Data (Fin 2) (Fin 2) Empty (fun _ => Fin 2) where
  a := fun _ _ => 1
  X := fun m _ => (![![1154 / 15, 1029 / 15], ![70, 79]] : Fin 2 → Fin 2 → ℝ) m
  R := fun r => r.elim

open VertexSearch BurdenDraw

theorem x_L (i : Fin 2) {p : Fin 2 → ℝ} (hp : p ∈ Simplex (Fin 2)) :
    cal.x 0 i p = 1154 / 15 - 50 / 3 * (p 1 / 2) := by
  obtain ⟨-, -, he⟩ := mem_simplex.1 hp
  have e0 : p 0 = 1 - p 1 := by rw [he]; rfl
  simp [Data.x, cal, Fin.sum_univ_two, e0]; ring

theorem x_H (i : Fin 2) {p : Fin 2 → ℝ} (hp : p ∈ Simplex (Fin 2)) :
    cal.x 1 i p = 70 + 18 * (p 1 / 2) := by
  obtain ⟨-, -, he⟩ := mem_simplex.1 hp
  have e0 : p 0 = 1 - p 1 := by rw [he]; rfl
  simp [Data.x, cal, Fin.sum_univ_two, e0]; ring

theorem cap_level {m : Fin 2} {p : Fin 2 → ℝ} {v : ℝ} (h : ∀ i, cal.x m i p = v) (t : ℝ) :
    cal.cap m p t = 2 * min v t := by
  simp only [Data.cap, Fin.sum_univ_two, h]
  simp [cal]; ring

theorem weak_iff {m : Fin 2} {p q : Fin 2 → ℝ} {v w : ℝ} (hp : ∀ i, cal.x m i p = v)
    (hq : ∀ i, cal.x m i q = w) : cal.Weak m q p ↔ v ≤ w := by
  unfold Data.Weak
  simp only [cap_level hp, cap_level hq]
  constructor
  · intro h
    have := h v
    rw [min_self] at this
    have := min_le_left w v
    linarith
  · intro h t
    have := min_le_min_right t h
    linarith

theorem strict_iff {m : Fin 2} {p q : Fin 2 → ℝ} {v w : ℝ} (hp : ∀ i, cal.x m i p = v)
    (hq : ∀ i, cal.x m i q = w) : cal.Strict m q p ↔ v < w := by
  unfold Data.Strict
  simp only [cap_level hp, cap_level hq]
  constructor
  · rintro ⟨t, ht⟩
    by_contra hc
    push Not at hc
    have := min_le_min_right t hc
    linarith
  · intro h
    refine ⟨w, ?_⟩
    rw [min_self, min_eq_left h.le]
    linarith

theorem justified_H (p : Fin 2 → ℝ) : cal.Justified {1} p ↔ p = draw 1 := by
  constructor
  · rintro ⟨hp, hj⟩
    obtain ⟨p0, p1, pe⟩ := mem_simplex.1 hp
    by_contra hne
    have hlt : p 1 < 1 := lt_of_le_of_ne p1 fun h => hne (by rw [pe, h])
    apply hj _ (draw_mem zero_le_one le_rfl)
    have hd := draw_mem (zero_le_one : (0 : ℝ) ≤ 1) le_rfl
    refine ⟨fun m hm => ?_, 1, mem_singleton_self _, ?_⟩
    · rw [mem_singleton.1 hm, weak_iff (fun i => x_H i hp) (fun i => x_H i hd)]
      simp only [draw1]; linarith
    · rw [strict_iff (fun i => x_H i hp) (fun i => x_H i hd)]
      simp only [draw1]; linarith
  · rintro rfl
    have hd := draw_mem (zero_le_one : (0 : ℝ) ≤ 1) le_rfl
    refine ⟨hd, fun q hq ⟨_, m, hm, hs⟩ => ?_⟩
    rw [mem_singleton.1 hm, strict_iff (fun i => x_H i hd) (fun i => x_H i hq)] at hs
    obtain ⟨-, q1, -⟩ := mem_simplex.1 hq
    simp only [draw1] at hs; linarith

theorem justified_L (p : Fin 2 → ℝ) : cal.Justified {0} p ↔ p = draw 0 := by
  constructor
  · rintro ⟨hp, hj⟩
    obtain ⟨p0, p1, pe⟩ := mem_simplex.1 hp
    by_contra hne
    have hlt : 0 < p 1 := lt_of_le_of_ne p0 fun h => hne (by rw [pe, ← h])
    apply hj _ (draw_mem le_rfl zero_le_one)
    have hd := draw_mem (le_rfl : (0 : ℝ) ≤ 0) zero_le_one
    refine ⟨fun m hm => ?_, 0, mem_singleton_self _, ?_⟩
    · rw [mem_singleton.1 hm, weak_iff (fun i => x_L i hp) (fun i => x_L i hd)]
      simp only [draw1]; linarith
    · rw [strict_iff (fun i => x_L i hp) (fun i => x_L i hd)]
      simp only [draw1]; linarith
  · rintro rfl
    have hd := draw_mem (le_rfl : (0 : ℝ) ≤ 0) zero_le_one
    refine ⟨hd, fun q hq ⟨_, m, hm, hs⟩ => ?_⟩
    rw [mem_singleton.1 hm, strict_iff (fun i => x_L i hd) (fun i => x_L i hq)] at hs
    obtain ⟨q0, -, -⟩ := mem_simplex.1 hq
    simp only [draw1] at hs; linarith

theorem justified_LH (p : Fin 2 → ℝ) : cal.Justified {0, 1} p ↔ p ∈ Simplex (Fin 2) := by
  refine ⟨fun h => h.1, fun hp => ⟨hp, fun q hq ⟨hw, m, hm, hs⟩ => ?_⟩⟩
  have wL := hw 0 (by simp)
  have wH := hw 1 (by simp)
  rw [weak_iff (fun i => x_L i hp) (fun i => x_L i hq)] at wL
  rw [weak_iff (fun i => x_H i hp) (fun i => x_H i hq)] at wH
  have heq : q 1 = p 1 := by linarith
  rcases mem_insert.1 hm with rfl | hm1
  · rw [strict_iff (fun i => x_L i hp) (fun i => x_L i hq), heq] at hs; linarith
  · rw [mem_singleton.1 hm1, strict_iff (fun i => x_H i hp) (fun i => x_H i hq), heq] at hs; linarith

theorem floor_H_half :
    EU (fun w => if w < 10 then 1 else 0) (1 / 2) (41 / 125) (34 / 125) (2 / 5) = 41 / 250 ∧
      EU (fun w => if w < 10 then 1 else 0) 0 (41 / 125) (34 / 125) (2 / 5) = 0 := by
  rw [below_ten, below_ten]; norm_num

end Calendar

section Tie

open VertexSearch BurdenDraw

theorem k68_balance_apart {p Hp Hd : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hHp : 0 < Hp) (hHd : 0 < Hd)
    (hbal : p * Hp = (1 - p) * Hd) (q : Fin 2 → ℝ) :
    (two p (1 - p) Hp Hd).Justified {()} q ↔ q = draw (Hp / (Hp + Hd)) :=
  justified_iff_eq hp0 (by linarith) hHp.le hHd.le (by linarith) hbal q

theorem k68_balance_pooled {p Hp Hd : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hHp : 0 < Hp) (hHd : 0 < Hd)
    (hbal : p * Hp = (1 - p) * Hd) (q : Fin 2 → ℝ) :
    (two 1 1 (p * Hp) ((1 - p) * Hd)).Justified {()} q ↔ q = draw (1 / 2) := by
  have h1 : 0 < 1 - p := by linarith
  have hb : 0 < (1 - p) * Hd := mul_pos h1 hHd
  have ha : 0 < p * Hp := mul_pos hp0 hHp
  rw [justified_iff_eq one_pos one_pos ha.le hb.le (by linarith) (by rw [hbal])]
  have : p * Hp / (p * Hp + (1 - p) * Hd) = 1 / 2 := by
    rw [hbal, div_eq_iff (by linarith : (0 : ℝ) < (1 - p) * Hd + (1 - p) * Hd).ne']; ring
  rw [this]

theorem even_apart_iff {p Hp Hd : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hHp : 0 < Hp) (hHd : 0 < Hd)
    (hbal : p * Hp = (1 - p) * Hd) :
    (two p (1 - p) Hp Hd).Justified {()} (draw (1 / 2)) ↔ Hp = Hd := by
  rw [k68_balance_apart hp0 hp1 hHp hHd hbal]
  have hs : 0 < Hp + Hd := by linarith
  constructor
  · intro h
    have := congrFun h 1
    simp only [draw1] at this
    rw [eq_div_iff hs.ne'] at this
    linarith
  · intro h
    rw [h, show Hd / (Hd + Hd) = 1 / 2 by
      rw [div_eq_iff (by linarith : (0 : ℝ) < Hd + Hd).ne']; ring]

theorem k68_example (q : Fin 2 → ℝ) : (two (1 / 3) (1 - 1 / 3) 2 1).Justified {()} q ↔ q = draw (2 / 3) := by
  rw [k68_balance_apart (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem k68_example_even_beaten : ¬ (two (1 / 3) (1 - 1 / 3) 2 1).Justified {()} (draw (1 / 2)) := by
  rw [even_apart_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

def base : Data (Fin 2) Unit Empty (fun _ => Fin 2) where
  a := fun _ => ![1, 1]
  X := fun _ => ![![1, 2], ![1, 0]]
  R := fun r => r.elim

theorem base_x0 (p : Fin 2 → ℝ) : base.x () 0 p = p 0 + 2 * p 1 := by
  simp [Data.x, base, Fin.sum_univ_two]; ring

theorem base_x1 (p : Fin 2 → ℝ) : base.x () 1 p = p 0 := by
  simp [Data.x, base, Fin.sum_univ_two]

theorem base_cap (p : Fin 2 → ℝ) (t : ℝ) :
    base.cap () p t = min (p 0 + 2 * p 1) t + min (p 0) t := by
  unfold Data.cap
  rw [Fin.sum_univ_two, base_x0, base_x1]
  simp [base]

theorem base_le {p : Fin 2 → ℝ} (hp : p ∈ Simplex (Fin 2)) (t : ℝ) :
    base.cap () p t ≤ base.cap () (draw 0) t := by
  obtain ⟨h0, h1, he⟩ := mem_simplex.1 hp
  have e0 : p 0 = 1 - p 1 := by rw [he]; rfl
  rw [base_cap, base_cap, e0]
  simp only [draw0, draw1, sub_zero, mul_zero, add_zero]
  rcases le_total t 1 with ht | ht
  · rw [min_eq_right ht]
    have := min_le_right (1 - p 1 + 2 * p 1) t
    have := min_le_right (1 - p 1) t
    linarith
  · rw [min_eq_left ht]
    rcases le_total t (1 + p 1) with ht2 | ht2
    · have := min_le_right (1 - p 1 + 2 * p 1) t
      have := min_le_left (1 - p 1) t
      linarith
    · have := min_le_left (1 - p 1 + 2 * p 1) t
      have := min_le_left (1 - p 1) t
      linarith

theorem base_justified (p : Fin 2 → ℝ) : base.Justified {()} p ↔ p = draw 0 := by
  have hd := draw_mem (le_rfl : (0 : ℝ) ≤ 0) zero_le_one
  constructor
  · rintro ⟨hp, hj⟩
    obtain ⟨p0, p1, pe⟩ := mem_simplex.1 hp
    by_contra hne
    have hpos : 0 < p 1 := lt_of_le_of_ne p0 fun h => hne (by rw [pe, ← h])
    apply hj _ hd
    refine ⟨fun k _ t => base_le hp t, (), mem_singleton_self _, 1, ?_⟩
    have e0 : p 0 = 1 - p 1 := by rw [pe]; rfl
    rw [base_cap, base_cap, e0]
    simp only [draw0, draw1, sub_zero, mul_zero, add_zero, min_self]
    rw [min_eq_right (by linarith : (1 : ℝ) ≤ 1 - p 1 + 2 * p 1), min_eq_left (by linarith : 1 - p 1 ≤ 1)]
    linarith
  · rintro rfl
    refine ⟨hd, fun q hq ⟨_, k, _, t, ht⟩ => ?_⟩
    have := base_le hq t
    linarith

theorem base_cap_one : base.cap () (draw 0) 1 = 2 ∧ base.cap () (draw (1 / 2)) 1 = 3 / 2 := by
  rw [base_cap, base_cap]; norm_num [draw, min_def]

theorem cap_half (z : ℝ) : min z (1 / 2) + min (1 - z) (1 / 2) = 1 - |z - 1 / 2| := by
  rcases le_total z (1 / 2) with h | h
  · rw [min_eq_left h, min_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, min_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring

theorem xor_split :
    (∀ c : Bool, (univ.filter fun d : Bool => xor c d = true).card = 1) ∧
      (∀ d : Bool, (univ.filter fun c : Bool => xor c d = true).card = 1) := by
  decide

end Tie

section AIJudges

open K13Ident

theorem pay_table (loc : Fin 10) :
    (pay true (some loc), pay false (some loc)) =
      if loc.val < 2 then ((15 : ℚ), (18 : ℚ)) else if loc.val = 2 then (19, 14) else (15, 14) := by
  have h := errs_table loc
  simp only [pay, ite_true, Bool.false_eq_true, ite_false]
  split_ifs at h ⊢ <;> simp only [Prod.mk.injEq] at h ⊢ <;> rw [h.1, h.2] <;> norm_num

theorem pay_A_ge (loc : Fin 10) : 15 ≤ pay true (some loc) := by
  have h := pay_table loc
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> linarith [h.1]

theorem pay_C_ge (loc : Fin 10) : 14 ≤ pay false (some loc) := by
  have h := pay_table loc
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> linarith [h.2]

theorem worst_attained : pay true (some 0) = 15 ∧ pay false (some 2) = 14 ∧ pay false (some 0) = 18 ∧
    pay true (some 2) = 19 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := pay_table 0; simp at h; exact h.1
  · have h := pay_table 2; simp at h; exact h.2
  · have h := pay_table 0; simp at h; exact h.2
  · have h := pay_table 2; simp at h; exact h.1

theorem panel_above (k : ℚ) : 15 < 20 - 2 * 1 - k ↔ k < 3 := by
  constructor <;> intro h <;> linarith

end AIJudges

section Grid

open ReviewInformation

theorem grid_feasible {N : ℕ} (hN : 2 ≤ N) : Feasible (1 - 1 / (N : ℚ)) 0 := by
  have hN' : (2 : ℚ) ≤ N := by exact_mod_cast hN
  have h1 : 1 / (N : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN'
  have h0 : 0 < 1 / (N : ℚ) := by positivity
  refine ⟨by linarith, by linarith, le_rfl, by norm_num, fun _ => by linarith, fun h => absurd h (lt_irrefl _)⟩

theorem grid_err (N : ℚ) : finalErr 1 (1 - 1 / N) 0 = (11 + 9 / N) / 128 := by
  rw [finalErr_eq]; ring

theorem grid_total (N : ℚ) : total 1 (1 - 1 / N) 0 = (443 + 153 / N) / 3200 := by
  rw [total_eq]; ring

theorem grid_below {N i : ℕ} (hN : 0 < N) (h : (i : ℚ) / N < 1) : (i : ℚ) / N ≤ 1 - 1 / N := by
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  rw [div_lt_one hN'] at h
  have hi : i < N := by exact_mod_cast h
  have hi' : (i : ℚ) + 1 ≤ N := by exact_mod_cast hi
  rw [div_le_iff₀ hN']
  have : (1 - 1 / (N : ℚ)) * N = N - 1 := by field_simp
  rw [this]; linarith

theorem grid_best {N : ℕ} (hN : 2 ≤ N) {a b : ℚ} (hF : Feasible a b) (hgrid : a < 1 → a ≤ 1 - 1 / N)
    (hne : (a, b) ≠ (1 - 1 / (N : ℚ), 0)) :
    finalErr 1 (1 - 1 / N) 0 < finalErr 1 a b ∧ total 1 (1 - 1 / N) 0 < total 1 a b := by
  obtain ⟨ha0, ha1, hb0, hb1, h1, h2⟩ := hF
  have hN' : (2 : ℚ) ≤ N := by exact_mod_cast hN
  have hinv : 1 / (N : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN'
  have hinv0 : 0 < 1 / (N : ℚ) := by positivity
  rw [finalErr_eq, finalErr_eq, total_eq, total_eq]
  rcases lt_or_eq_of_le ha1 with ha | ha
  · have hle := hgrid ha
    have hstrict : a < 1 - 1 / N ∨ 0 < b := by
      by_contra hc
      push Not at hc
      exact hne (by rw [le_antisymm hle hc.1, le_antisymm hc.2 hb0])
    constructor
    · rcases hstrict with h | h <;> nlinarith
    · rcases hstrict with h | h <;> nlinarith
  · subst ha
    have hb : b = 1 := by
      by_contra hc
      have := h1 (lt_of_le_of_ne hb1 hc)
      linarith
    subst hb
    constructor <;> nlinarith

theorem grid_vs_seq_err {N : ℕ} (hN : 4 ≤ N) : finalErr 1 (1 - 1 / N) 0 < finalErr 0 1 0 := by
  rw [grid_err, sequential_err]
  have hN' : (4 : ℚ) ≤ N := by exact_mod_cast hN
  have : 9 / (N : ℚ) ≤ 9 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN'
  linarith

theorem grid_vs_seq_total {N : ℕ} (hN : 5 ≤ N) : total 1 (1 - 1 / N) 0 < total 0 1 0 := by
  rw [grid_total, sequential_total]
  have hN' : (5 : ℚ) ≤ N := by exact_mod_cast hN
  have : 153 / (N : ℚ) ≤ 153 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN'
  linarith

theorem grid_four_total : total 0 1 0 < total 1 (1 - 1 / 4) 0 := by
  rw [grid_total, sequential_total]; norm_num

theorem grid_five : finalErr 1 (4 / 5) 0 = 1 / 10 ∧ total 1 (4 / 5) 0 = 37 / 250 ∧
    total 0 1 0 - total 1 (4 / 5) 0 = 1 / 8000 := by
  refine ⟨by rw [finalErr_eq]; norm_num, by rw [total_eq]; norm_num, by rw [sequential_total, total_eq]; norm_num⟩

end Grid

section Names

def Consistent (th : Fin 3) (v : Fin 3 → Bool) (d : Bool) : Prop :=
  (∀ i k, i ≠ th → k ≠ th → i ≠ k → v i ≠ v k) ∧ v th = d

instance (th : Fin 3) (v : Fin 3 → Bool) (d : Bool) : Decidable (Consistent th v d) := by
  unfold Consistent; infer_instance

theorem unordered_hides : ∀ d : Bool, ∀ j : Fin 3, ∃ th : Fin 3, ∃ v : Fin 3 → Bool, ∃ th' : Fin 3,
    ∃ v' : Fin 3 → Bool, Consistent th v d ∧ Consistent th' v' d ∧ v j ≠ v' j := by
  intro d j
  refine ⟨j, fun i => if i = j then d else decide (i = j + 1), j + 1,
    fun i => if i = j + 1 then d else if i = j then !d else d, ?_, ?_, ?_⟩ <;>
    fin_cases j <;> cases d <;> decide

theorem ordered_shows (th : Fin 3) (v : Fin 3 → Bool) (d : Bool) (h : Consistent th v d) : v th = d := h.2

end Names

section Event

open PriceOfProof

def successLot (t r : ℝ) : ℝ := r * t + (1 - r) * (if 1 / 2 < t then 1 else if t = 1 / 2 then 1 / 2 else 0)

theorem successLot_half (r : ℝ) : successLot (1 / 2) r = 1 / 2 := by
  unfold successLot; simp only [lt_irrefl, ↓reduceIte]; ring

theorem success_half : success (1 / 2) (3 / 5) = 3 / 10 := by
  unfold success; norm_num

theorem successLot_eq (t r : ℝ) (ht : t ≠ 1 / 2) : successLot t r = success t r := by
  unfold successLot success
  by_cases h : 1 / 2 < t
  · simp only [h, ↓reduceIte]
  · simp only [h, ht, ↓reduceIte]

theorem bond_example :
    4 * (9 / 20 : ℝ) - (1 - 9 / 20) - 23 / 20 = 1 / 10 ∧
      4 * (9 / 20 : ℝ) - (1 - success (9 / 20) (3 / 5)) - 23 / 20 = -2 / 25 := by
  unfold success; norm_num

theorem balance_aid_fails {p Hp Hd c : ℝ} (hs : 0 < Hp + Hd) (hbal : p * Hp = (1 - p) * Hd) (hc : 0 < c) :
    p < (Hd + c) / (Hp + Hd) := by
  have e : p * (Hp + Hd) = Hd := by linear_combination hbal
  rw [lt_div_iff₀ hs]; linarith

end Event

end Lex.CourtsRiskReadings
