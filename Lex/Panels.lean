import Lex.PanelsGeneral

open Finset

namespace Lex.Panels

def PAl : List ℕ := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56]

def PBl : List ℕ := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88]

def PZl : List ℕ := [224, 352, 416, 448, 608, 672, 704, 800, 832, 896, 1120, 1184, 1216, 1312, 1344, 1408, 1568,
  1600, 1664, 1792]

def pop (s : ℕ) : ℕ := ((List.range 11).filter (fun j => s.testBit j)).length

theorem lists_ok :
    PAl.Nodup ∧ PAl.length = 20 ∧ (∀ a ∈ PAl, pop a = 3 ∧ a &&& 63 = a) ∧
    PBl.Nodup ∧ PBl.length = 20 ∧ (∀ b ∈ PBl, pop b = 3 ∧ b &&& 95 = b) ∧
    PZl.Nodup ∧ PZl.length = 20 ∧ (∀ z ∈ PZl, pop z = 3 ∧ z &&& 2016 = z) ∧ Nat.choose 6 3 = 20 := by
  decide +kernel

def PA : Finset ℕ := PAl.toFinset

def PB : Finset ℕ := PBl.toFinset

def PZ : Finset ℕ := PZl.toFinset

abbrev Triple := ℕ × ℕ × ℕ

def Triples : Finset Triple := PA ×ˢ PB ×ˢ PZ

def Clash (t : Triple) : Prop := ¬ (t.1 &&& t.2.1 = 0 ∧ t.1 &&& t.2.2 = 0 ∧ t.2.1 &&& t.2.2 = 0)
instance : DecidablePred Clash := fun _ => by unfold Clash; infer_instance

def X (z : ℕ) : Prop := z.testBit 5 = true

def Y (z : ℕ) : Prop := z.testBit 6 = true
instance : DecidablePred X := fun _ => by unfold X; infer_instance
instance : DecidablePred Y := fun _ => by unfold Y; infer_instance

def One (z : ℕ) : Prop := (X z ∧ ¬ Y z) ∨ (¬ X z ∧ Y z)
instance : DecidablePred One := fun _ => by unfold One; infer_instance

theorem card_P : PA.card = 20 ∧ PB.card = 20 ∧ PZ.card = 20 := by decide +kernel
theorem card_Triples : Triples.card = 8000 := by
  rw [Triples, card_product, card_product, card_P.1, card_P.2.1, card_P.2.2]

theorem independent_free : (Triples.filter (fun t => ¬ Clash t)).card = 320 := by decide +kernel

theorem zTypes : (PZ.filter (fun z => X z ∧ Y z)).card = 4 ∧ (PZ.filter One).card = 12 ∧
    (PZ.filter (fun z => ¬ X z ∧ ¬ Y z)).card = 4 ∧ (PZ.filter (fun z => ¬ One z)).card = 8 ∧
    (PZ.filter (fun z => ¬ (X z ∧ Y z) ∧ (¬ X z ∧ ¬ Y z))).card = 4 := by
  decide +kernel

theorem clash_of_both : ∀ a ∈ PA, ∀ b ∈ PB, ∀ z ∈ PZ, X z ∧ Y z → Clash (a, b, z) := by decide +kernel

def zMass (μ : Triple → ℚ) (z : ℕ) : ℚ := ∑ a ∈ PA, ∑ b ∈ PB, μ (a, b, z)

def aMass (μ : Triple → ℚ) (a : ℕ) : ℚ := ∑ b ∈ PB, ∑ z ∈ PZ, μ (a, b, z)

def bMass (μ : Triple → ℚ) (b : ℕ) : ℚ := ∑ a ∈ PA, ∑ z ∈ PZ, μ (a, b, z)

def clashMass (μ : Triple → ℚ) : ℚ := ∑ t ∈ Triples.filter Clash, μ t

theorem clash_ge_fifth (μ : Triple → ℚ) (h0 : ∀ t, 0 ≤ μ t) (hZ : ∀ z ∈ PZ, zMass μ z = 1 / 20) :
    1 / 5 ≤ clashMass μ := by
  have h := clash_ge_gen (P := PA) (Q := PB) (R := PZ) μ h0 (fun z => X z ∧ Y z) Clash clash_of_both
  have hs : ∑ z ∈ PZ.filter (fun z => X z ∧ Y z), ∑ a ∈ PA, ∑ b ∈ PB, μ (a, b, z) = 1 / 5 := by
    show ∑ z ∈ PZ.filter (fun z => X z ∧ Y z), zMass μ z = 1 / 5
    rw [sum_congr rfl (fun z hz => hZ z (mem_filter.1 hz).1), sum_const, zTypes.1]
    norm_num
  unfold clashMass Triples
  linarith

def wEq (t : Triple) : ℕ :=
  if ((X t.2.2 ∧ ¬ Y t.2.2 ∧ ¬ t.1.testBit 5 ∧ t.2.1.testBit 6) ∨
      (¬ X t.2.2 ∧ Y t.2.2 ∧ t.1.testBit 5 ∧ ¬ t.2.1.testBit 6)) ∧ t.1 &&& t.2.1 = 0 then 1 else 0

def wCal (t : Triple) : ℕ :=
  if ¬ X t.2.2 ∧ ¬ Y t.2.2 then (if t.1.testBit 5 ∧ t.2.1.testBit 6 ∧ t.1 &&& t.2.1 = 0 then 1 else 0)
  else if X t.2.2 ∧ ¬ Y t.2.2 then (if ¬ t.1.testBit 5 ∧ t.2.1.testBit 6 ∧ t.1 &&& t.2.1 = 0 then 3 else 0)
  else if ¬ X t.2.2 ∧ Y t.2.2 then (if t.1.testBit 5 ∧ ¬ t.2.1.testBit 6 ∧ t.1 &&& t.2.1 = 0 then 3 else 0)
  else (if ¬ t.1.testBit 5 ∧ ¬ t.2.1.testBit 6 ∧ pop (t.1 &&& t.2.1) = 1 then 1 else 0)

def wBN (t : Triple) : ℕ :=
  if ¬ X t.2.2 ∧ ¬ Y t.2.2 then (if t.1.testBit 5 ∧ t.2.1.testBit 6 ∧ t.1 &&& t.2.1 = 0 then 1 else 0)
  else if X t.2.2 ∧ Y t.2.2 then (if ¬ t.1.testBit 5 ∧ ¬ t.2.1.testBit 6 ∧ pop (t.1 &&& t.2.1) = 1 then 1 else 0)
  else 0

theorem wEq_A : ∀ a ∈ PA, ∑ b ∈ PB, ∑ z ∈ PZ, wEq (a, b, z) = 6 := by decide +kernel
theorem wEq_B : ∀ b ∈ PB, ∑ a ∈ PA, ∑ z ∈ PZ, wEq (a, b, z) = 6 := by decide +kernel
theorem wEq_Z : ∀ z ∈ PZ, ∑ a ∈ PA, ∑ b ∈ PB, wEq (a, b, z) = if One z then 10 else 0 := by decide +kernel
theorem wEq_clash : ∑ t ∈ Triples.filter Clash, wEq t = 0 := by decide +kernel

theorem incl_counts :
    (∀ j ∈ [0, 1, 2, 3, 4, 5], (PA.filter (fun a => a.testBit j)).card = 10) ∧
    (∀ j ∈ [0, 1, 2, 3, 4, 6], (PB.filter (fun b => b.testBit j)).card = 10) ∧
    (∀ j ∈ [5, 6, 7, 8, 9, 10], ((PZ.filter One).filter (fun z => z.testBit j)).card = 6) := by
  decide +kernel

theorem wCal_A : ∀ a ∈ PA, ∑ b ∈ PB, ∑ z ∈ PZ, wCal (a, b, z) = 30 := by decide +kernel
theorem wCal_B : ∀ b ∈ PB, ∑ a ∈ PA, ∑ z ∈ PZ, wCal (a, b, z) = 30 := by decide +kernel
theorem wCal_Z : ∀ z ∈ PZ, ∑ a ∈ PA, ∑ b ∈ PB, wCal (a, b, z) = 30 := by decide +kernel
theorem wCal_clash : ∑ t ∈ Triples.filter Clash, wCal t = 120 := by decide +kernel

theorem wCal_only_both :
    ∀ a ∈ PA, ∀ b ∈ PB, ∀ z ∈ PZ, wCal (a, b, z) ≠ 0 → Clash (a, b, z) → X z ∧ Y z := by
  decide +kernel

theorem wBN_A : ∀ a ∈ PA, ∑ b ∈ PB, ∑ z ∈ PZ, wBN (a, b, z) = 12 := by decide +kernel
theorem wBN_B : ∀ b ∈ PB, ∑ a ∈ PA, ∑ z ∈ PZ, wBN (a, b, z) = 12 := by decide +kernel
theorem wBN_Z : ∀ z ∈ PZ, ∑ a ∈ PA, ∑ b ∈ PB, wBN (a, b, z) = if One z then 0 else 30 := by decide +kernel
theorem wBN_clash : ∑ t ∈ Triples.filter Clash, wBN t = 120 := by decide +kernel

def muEq (t : Triple) : ℚ := (wEq t : ℚ) / 120

def muCal (t : Triple) : ℚ := (wCal t : ℚ) / 600

def muBN (t : Triple) : ℚ := (wBN t : ℚ) / 240

theorem sum_div_cast {ι : Type*} (s : Finset ι) (w : ι → ℕ) (c : ℚ) :
    ∑ i ∈ s, (w i : ℚ) / c = ((∑ i ∈ s, w i : ℕ) : ℚ) / c := by
  rw [Nat.cast_sum, sum_div]

theorem sum2_div_cast {ι κ : Type*} (s : Finset ι) (s' : Finset κ) (w : ι → κ → ℕ) (c : ℚ) :
    ∑ i ∈ s, ∑ k ∈ s', (w i k : ℚ) / c = ((∑ i ∈ s, ∑ k ∈ s', w i k : ℕ) : ℚ) / c := by
  rw [Nat.cast_sum, sum_div]; refine sum_congr rfl fun i _ => ?_; rw [Nat.cast_sum, sum_div]

theorem eqIncl_A : ∀ a ∈ PA, aMass muEq a = 1 / 20 := by
  intro a ha; unfold aMass muEq
  rw [sum2_div_cast PB PZ (fun b z => wEq (a, b, z)), wEq_A a ha]; norm_num
theorem eqIncl_B : ∀ b ∈ PB, bMass muEq b = 1 / 20 := by
  intro b hb; unfold bMass muEq
  rw [sum2_div_cast PA PZ (fun a z => wEq (a, b, z)), wEq_B b hb]; norm_num

theorem eqIncl_Z : ∀ z ∈ PZ, zMass muEq z = if One z then 1 / 12 else 0 := by
  intro z hz; unfold zMass muEq
  rw [sum2_div_cast PA PB (fun a b => wEq (a, b, z)), wEq_Z z hz]; split_ifs <;> norm_num
theorem eqIncl_clash : clashMass muEq = 0 := by
  unfold clashMass muEq; rw [sum_div_cast, wEq_clash]; norm_num

theorem cal_A : ∀ a ∈ PA, aMass muCal a = 1 / 20 := by
  intro a ha; unfold aMass muCal
  rw [sum2_div_cast PB PZ (fun b z => wCal (a, b, z)), wCal_A a ha]; norm_num
theorem cal_B : ∀ b ∈ PB, bMass muCal b = 1 / 20 := by
  intro b hb; unfold bMass muCal
  rw [sum2_div_cast PA PZ (fun a z => wCal (a, b, z)), wCal_B b hb]; norm_num
theorem cal_Z : ∀ z ∈ PZ, zMass muCal z = 1 / 20 := by
  intro z hz; unfold zMass muCal
  rw [sum2_div_cast PA PB (fun a b => wCal (a, b, z)), wCal_Z z hz]; norm_num

theorem cal_clash : clashMass muCal = 1 / 5 := by
  unfold clashMass muCal; rw [sum_div_cast, wCal_clash]; norm_num

theorem cal_optimal (μ : Triple → ℚ) (h0 : ∀ t, 0 ≤ μ t) (hZ : ∀ z ∈ PZ, zMass μ z = 1 / 20) :
    clashMass muCal ≤ clashMass μ := by
  rw [cal_clash]; exact clash_ge_fifth μ h0 hZ

theorem bn_A : ∀ a ∈ PA, aMass muBN a = 1 / 20 := by
  intro a ha; unfold aMass muBN
  rw [sum2_div_cast PB PZ (fun b z => wBN (a, b, z)), wBN_A a ha]; norm_num
theorem bn_B : ∀ b ∈ PB, bMass muBN b = 1 / 20 := by
  intro b hb; unfold bMass muBN
  rw [sum2_div_cast PA PZ (fun a z => wBN (a, b, z)), wBN_B b hb]; norm_num
theorem bn_Z : ∀ z ∈ PZ, zMass muBN z = if One z then 0 else 1 / 8 := by
  intro z hz; unfold zMass muBN
  rw [sum2_div_cast PA PB (fun a b => wBN (a, b, z)), wBN_Z z hz]; split_ifs <;> norm_num
theorem bn_clash : clashMass muBN = 1 / 2 := by
  unfold clashMass muBN; rw [sum_div_cast, wBN_clash]; norm_num

def muR (r : ℚ) (t : Triple) : ℚ := (1 - 2 * r) * muEq t + 2 * r * muBN t

theorem muR_nonneg {r : ℚ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) (t : Triple) : 0 ≤ muR r t := by
  unfold muR muEq muBN
  have : (0 : ℚ) ≤ wEq t := Nat.cast_nonneg _
  have : (0 : ℚ) ≤ wBN t := Nat.cast_nonneg _
  have : 0 ≤ 1 - 2 * r := by linarith
  positivity

theorem muR_A (r : ℚ) : ∀ a ∈ PA, aMass (muR r) a = 1 / 20 := by
  intro a ha
  have e : aMass (muR r) a = (1 - 2 * r) * aMass muEq a + 2 * r * aMass muBN a := by
    unfold aMass muR; simp only [sum_add_distrib, mul_sum]
  rw [e, eqIncl_A a ha, bn_A a ha]; ring
theorem muR_B (r : ℚ) : ∀ b ∈ PB, bMass (muR r) b = 1 / 20 := by
  intro b hb
  have e : bMass (muR r) b = (1 - 2 * r) * bMass muEq b + 2 * r * bMass muBN b := by
    unfold bMass muR; simp only [sum_add_distrib, mul_sum]
  rw [e, eqIncl_B b hb, bn_B b hb]; ring
theorem muR_Z (r : ℚ) : ∀ z ∈ PZ, zMass (muR r) z = if One z then (1 - 2 * r) / 12 else r / 4 := by
  intro z hz
  have e : zMass (muR r) z = (1 - 2 * r) * zMass muEq z + 2 * r * zMass muBN z := by
    unfold zMass muR; simp only [sum_add_distrib, mul_sum]
  rw [e, eqIncl_Z z hz, bn_Z z hz]; split_ifs <;> ring
theorem muR_clash (r : ℚ) : clashMass (muR r) = r := by
  have e : clashMass (muR r) = (1 - 2 * r) * clashMass muEq + 2 * r * clashMass muBN := by
    unfold clashMass muR; simp only [sum_add_distrib, mul_sum]
  rw [e, eqIncl_clash, bn_clash]; ring

theorem least_clash_three (ε : ℚ) (hε : 0 ≤ ε) :
    (∀ μ : Triple → ℚ, (∀ t, 0 ≤ μ t) → ∑ z ∈ PZ, zMass μ z = 1 →
      ∑ z ∈ PZ.filter X, zMass μ z = 1 / 2 → ∑ z ∈ PZ.filter Y, zMass μ z = 1 / 2 →
      (∑ z ∈ PZ, |zMass μ z - 1 / 20|) / 2 ≤ ε → max 0 (1 / 5 - ε / 2) ≤ clashMass μ) ∧
    ((∀ t, 0 ≤ muR (max 0 (1 / 5 - ε / 2)) t) ∧
     (∀ a ∈ PA, aMass (muR (max 0 (1 / 5 - ε / 2))) a = 1 / 20) ∧
     (∀ b ∈ PB, bMass (muR (max 0 (1 / 5 - ε / 2))) b = 1 / 20) ∧
     (∑ z ∈ PZ, |zMass (muR (max 0 (1 / 5 - ε / 2))) z - 1 / 20|) / 2 ≤ ε ∧
     clashMass (muR (max 0 (1 / 5 - ε / 2))) = max 0 (1 / 5 - ε / 2)) := by
  have hb4 : ∑ z ∈ PZ.filter (fun z => X z ∧ Y z), (fun _ => (1 / 20 : ℚ)) z = 1 / 5 := by
    simp only [sum_const, zTypes.1]; norm_num
  have hn4 : ∑ z ∈ PZ.filter (fun z => ¬ (X z ∧ Y z) ∧ (¬ X z ∧ ¬ Y z)), (fun _ => (1 / 20 : ℚ)) z = 1 / 5 := by
    simp only [sum_const, zTypes.2.2.2.2]; norm_num
  have hU : ∑ z ∈ PZ, (fun _ => (1 / 20 : ℚ)) z = 1 := by
    simp only [sum_const, card_P.2.2]; norm_num
  refine ⟨fun μ h0 htot hx hy htv => ?_, ?_⟩
  · exact least_clash_lower (P := PA) (Q := PB) (R := PZ) μ h0 X Y (fun _ => 1 / 20) (1 / 5) ε Clash
      clash_of_both htot hx hy hU hb4 hn4 htv
  · set r := max 0 (1 / 5 - ε / 2) with hr
    have hr0 : 0 ≤ r := le_max_left _ _
    have hr2 : 1 / 5 - ε / 2 ≤ r := le_max_right _ _
    have hr1 : r ≤ 1 / 5 := max_le (by norm_num) (by linarith)
    refine ⟨muR_nonneg hr0 (by linarith), muR_A r, muR_B r, ?_, muR_clash r⟩
    have hsum : ∑ z ∈ PZ, |zMass (muR r) z - 1 / 20|
        = ∑ z ∈ PZ, (if One z then (1 / 5 - r) / 6 else (1 / 5 - r) / 4) := by
      refine sum_congr rfl fun z hz => ?_
      rw [muR_Z r z hz]
      split_ifs
      · rw [abs_of_nonneg (by linarith)]; ring
      · rw [abs_of_nonpos (by linarith)]; ring
    rw [hsum, sum_ite, sum_const, sum_const, zTypes.2.1, zTypes.2.2.2.1]
    simp only [nsmul_eq_mul]
    push_cast
    linarith

end Lex.Panels
